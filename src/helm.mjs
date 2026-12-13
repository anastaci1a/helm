// Helm's public entry: one engine over the host. Each part gets its scoped engine and only the host calls
// it makes; `write` routes task rows to launch and every other row to the task list.
import { engine, tasks } from './tasks.mjs';
import { launch } from './launch.mjs';
import { steering } from './steering.mjs';
export { landingEvidence } from './launch.mjs';
/** Returns helm's verbs over one engine for one host and credential; each verb is one bounded transaction. */
export function helm(host, credential) {
  const e = engine(host, credential),
    { root, disk } = host,
    identity = structuredClone(host.identity);
  const native = (...args) => host.native(...args),
    permits = (...args) => host.permits(...args);
  const listed = tasks(e),
    launched = launch(e, { root, disk, observe: (...args) => host.observe(...args), native, permits });
  return {
    ...listed,
    ...launched,
    ...steering(e, {
      root,
      identity,
      checkedReply: (...args) => host.checkedReply?.(...args),
      native,
      permits,
      workspace: disk?.root,
    }),
    write: (expected, row, successor) =>
      (row?.kind === 'task' ? launched : listed).write(expected, row, successor),
  };
}
