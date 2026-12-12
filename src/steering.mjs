// Agent steering (part 3): what helm reads from a running agent and how it answers. `stop` captures a Stop
// reply into incidents and HOLD; `judge` settles the shadow judge. Saves only judgments, HOLD and incident
// rows. Imports only core.
import { isDeepStrictEqual as same } from 'node:util';
import {
  canonical,
  checkedEvidence,
  digest,
  fields,
  incident,
  judgeBinding,
  locked,
  receive,
  reference,
  requireThat,
  scopeOf,
  sha256,
  text,
  unavailable,
  valid,
} from './core.mjs';
const operatorHold = /(?<![\p{L}\p{M}\p{N}])HOLD(?![\p{L}\p{M}\p{N}])/iu;
const signal =
  /\b(?:I will|I['’]ll|promise|fault|failure|error|workaround|incident|question|decision|decided|failed)\b|\?/i;
/** Returns the steering verbs over its scoped engine and the host calls steering makes. */
export function steering(e, { root, identity, checkedReply, native, permits }) {
  const { enter, edit, retry } = e.as('steering');
  return {
    /** Captures one Stop reply into incidents and HOLD, bound to the checked turn. */
    stop: (id, replyId, reply) =>
      enter('stop', context => {
        let checked;
        const capture = async (
          [id, replyId, reply],
          { rows, save, stageOnce },
          actor,
          live,
          { registered, rosterAt, judgeAt, importHeld },
        ) => {
          const task = rows.get(id),
            { grant, protocol } = actor,
            replyHash = typeof reply === 'string' && digest(reply);
          requireThat(
            id === actor.task &&
              task &&
              text(replyId) &&
              replyHash &&
              text(actor.turn) &&
              protocol === 'v1' &&
              protocol === registered &&
              same(actor.reply, [replyId, replyHash]),
            'unbound shadow reply',
          );
          const shadow = actor.enrollment === 'shadow',
            turnKey = [...scopeOf(actor), 'judge', actor.turn],
            key = [...turnKey, replyId];
          const turnEntries = task.judgments?.filter(item => same(item.key.slice(0, 5), turnKey)) ?? [];
          requireThat(
            shadow ||
              (!checked && actor.enrollment === 'legacy' && actor.cut === undefined && !turnEntries.length),
            'unbound shadow reply',
          );
          let proof;
          if (shadow) {
            requireThat(sha256(actor.roster) && actor.roster === rosterAt(actor.cut), 'unbound bootstrap');
            const judge = judgeAt(actor.cut),
              binding = judgeBinding(actor, replyId, actor.subject, judge);
            requireThat(text(grant), 'unbound shadow reply');
            proof = structuredClone(await checkedReply(structuredClone(actor)));
            await live();
            requireThat(checkedEvidence(proof, binding, replyHash), 'unbound shadow reply');
            const request = [actor, proof];
            requireThat(same((checked ??= request), request), 'Stop binding changed');
            const previous = turnEntries.find(item => same(item.key, key));
            requireThat(
              importHeld
                ? previous
                : turnEntries.every(item => valid(judge, item.proof) && item.proof.config === actor.cut),
              'judge binding changed',
            );
            if (previous) {
              requireThat(previous.grant === grant);
              requireThat(previous.digest === replyHash, 'reply changed');
              requireThat(same(previous.proof, proof), 'evidence changed');
              return {
                ...previous.result,
                hold: importHeld ? previous.result.hold || 'HOLD' : previous.result.hold,
                correction: null,
              };
            }
          }
          let hold = task.hold;
          const resolved = new Set(),
            entries = [];
          for (const { 0: sentence, index } of reply.matchAll(
            /[^;\r\n]+?(?:[.!?](?=["'”’\x60)\]]*(?:\s|$))|(?=[;\r\n]|$))/g,
          )) {
            const refs = sentence.match(reference) ?? [];
            const held = operatorHold.test(sentence);
            if (!refs.length && !held && !signal.test(sentence)) continue;
            const known = refs.filter(ref => rows.has(ref));
            for (const ref of known) resolved.add(ref);
            const state = known.length && known.length === refs.length ? 'resolved' : 'unresolved';
            if (
              stageOnce(
                entries,
                incident(task, proof ? [...key, index] : [replyId, index], { state, index, span: reply }),
              ) &&
              held
            )
              hold ||= 'HOLD';
          }
          const unresolved = entries.some(entry => entry.state === 'unresolved');
          const result = {
            resolved: [...resolved],
            hold,
            correction: unresolved ? 'Record a disposition for captured candidates.' : null,
          };
          if (proof)
            entries.push({
              ...task,
              hold,
              judgments: [...(task.judgments ?? []), { key, grant, digest: replyHash, proof, reply, result }],
            });
          else if (hold !== task.hold) entries.push({ ...task, hold });
          if (entries.length) await save(entries);
          return result;
        };
        return retry(
          context,
          () => edit('stop', [id, replyId, reply], capture, context),
          () => checked,
        );
      }),
    /** Claims, runs and settles the pinned shadow judge for one reply. */
    judge: (id, replyId) =>
      enter('judge', async context => {
        let release;
        const step = (finish, reader) =>
          edit(
            'judge',
            [id, replyId],
            async ([id, replyId], { rows, save }, actor, live, { rosterAt, judgeAt, barrier, condition }) => {
              requireThat(
                id === actor.task &&
                  actor.operation === 'judge' &&
                  actor.issuer === actor.worker &&
                  text(actor.grant) &&
                  sha256(actor.roster) &&
                  actor.roster === rosterAt(actor.cut),
              );
              const task = rows.get(id),
                key = [...scopeOf(actor), 'judge', actor.turn, replyId];
              const intent = task?.judgments?.find(item => same(item.key, key));
              requireThat(
                intent?.grant === actor.grant &&
                  same(actor.reply, [replyId, intent.digest]) &&
                  checkedEvidence(
                    intent.proof,
                    judgeBinding(actor, replyId, actor.issuer, judgeAt(actor.cut)),
                    intent.digest,
                  ),
              );
              const { reply, proof, grant, claim, outcome } = intent,
                binding = { key, digest: digest([key, reply, proof, grant], canonical), grant };
              requireThat(
                (claim === undefined || claim === binding.digest) &&
                  (!finish || (claim === finish.claim && same(actor, reader))),
              );
              if (outcome || (!finish && !(release = await locked(root, identity)))) return { outcome };
              const entry = { ...intent, claim: binding.digest, ...finish };
              if (finish || !claim)
                await save(
                  [{ ...task, judgments: task.judgments.map(item => (item === intent ? entry : item)) }],
                  Boolean(finish),
                );
              if (finish) return finish;
              await barrier();
              return { binding, reply, proof, actor, live, condition };
            },
            context,
          );
        try {
          const { binding, reply, proof, actor, live, condition, outcome } = await step();
          if (!binding) return outcome;
          const { config, model, policy } = proof,
            { timely, signal } = context;
          const bridge = native(structuredClone(actor));
          let value;
          try {
            timely();
            value = await receive(bridge.lookup(structuredClone(binding), signal), binding);
            if (value === null && (await permits(binding.grant, [...binding.key], binding.digest))) {
              await live();
              value = await receive(
                bridge.submitOnce(
                  structuredClone(binding),
                  structuredClone({ reply, proof }),
                  condition,
                  signal,
                ),
                binding,
              );
            }
          } catch {}
          timely();
          if (!fields(value, { config, model, policy, complete: value => typeof value === 'boolean' }))
            return unavailable;
          return (await retry(context, () => step({ outcome: value, claim: binding.digest }, actor))).outcome;
        } finally {
          release?.();
        }
      }),
  };
}
