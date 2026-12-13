# Helm

- Parts over `src/core.mjs`: `launch.mjs` (task rows, `check`, `act`), `tasks.mjs` (engine, `read`, `write`, `hold`, `release`, `expire`), `steering.mjs` (`stop`, `judge`, `file`). `helm.mjs` joins them; `stop.mjs` is LEAD's Stop hook entry.
- `host.mjs` is the live host and LEAD's launch entry.
- `helm` authenticates before locking. Provision roots and owners.
- `check` binds membership, head, policy and observations. Grants replay. Reset binds account, plan time, outcome and cycle.
- Sync staging before helm.lock. Fence head, versions, books and deadline at rename. Unlock before directory sync.
- Trace lateness, sync errors and retire intent.
- Budgets (ms). Write, expire, hold, release 300. Read, check, stop, file 500. Judge, act 1,000. Deadlines propagate.
- The 23 ms window opens once the lock is held. `check` holds late as `unknown-deadline`, contended as `unknown-book`, unreadable as `unknown-host`.
- `disk.read()` binds samples to registered root/source and current boot. Complete monotonic walks <45 s, age <180 s. Allocated bytes >50 GiB refuse. Unknown holds and wakes.
- Stop commits capture, HOLD and checked intent together. Enrolled turns pin bootstrap, model and judge policy digests. Re-bootstrap keeps their archives.
- Signed landing binds `expected`, `result` and declaration. Verify trees, Hull and `gate(result)`. Target moves require fresh approval. Close checks artifact hashes.
- Synchronous `version()` orders authority, roster, policy and evidence. Reclaim staging at quiescence.
- Keep the observe.lock directory stable per root. A pending roster observation holds it through provider settlement.
- Coalesce refreshes. Revoke walks and clear samples under lock on cleanup and restart.
- `submitOnce(binding, plan, condition, signal)` binds grant, digest and plan to durable keys. Fence authorization, intent, deadline and target.
- Lookup null is absent, undefined unknown. Stop assigned generation. Allocator seals fenced, preserved release.
- Cutover proves provider overlap/restart, deployment occupancy, peer progress and U-R4 receipt parity: a mismatched, ambiguous or foreign stop receipt reaches LEAD once, as the unknown result of LEAD's retire.
- Format: `npx prettier@3.10.1 --print-width 110 --single-quote --arrow-parens avoid --write src test`.
