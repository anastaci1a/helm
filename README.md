# Helm
Helm models coordination records, Stop capture and recovery in shadow. The Node proofs use isolated store and native fixtures.
Hull's checker and workflow come from commit `2b708a32672073466fbc6d58187aa431245379b2`.

`helm(store, lock)` uses one host lock and one authoritative store that commits against its expected revision.
Native lookup is scoped to the task and action ID. It returns null for absence and undefined for unknown.

`check(taskId, input)` reads cached usage and state plus a complete native event prefix. Missing boundaries hold transfers with unknown time. The frozen approval binds scope, trees, gates, windows and the reviewed rate bound.

Supply configured pacing bands, cycle budgets, deadlines and the plan and credit from `lead usage plan reset ACCOUNT TIME|off`.
The writer saves reservation, stop and reset intents. Confirm a reset with its account, plan time, native outcome and observed replacement cycle.

- Landing freezes `ref`, `sha`, `checker`, `paths`, `positive` caps and `checks`. Approval pins the full plan. The score baseline stays fixed.
- `propose(ref, sha)` prepares the actual merge and returns `ref`, `expected`, `result`, `candidate`, `base`, `tree`, successful Hull JSON and the result's gate receipt. Target movement needs new approval.
- Native `run` takes the persisted plan with `kind`. Landing compares the expected SHA atomically, returns the resulting SHA or `refused`, and Helm verifies via `target(ref)`.
- `close` records the reviewed SHA-256 artifact and state atomically for a no-code declaration. Action lookup handles interrupted native delivery.
- `preservation(task, owner)` confirms stop, reachable commits and clean or saved work. Helm persists this receipt. Cleanup validates task and owner at execution.
- Fixture callers cover landing, closure and retirement. Before restoring a former owner, freeze Helm and reconcile outstanding effects.
