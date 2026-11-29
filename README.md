# Helm
Helm models coordination records, Stop capture and recovery in shadow. The Node proofs use isolated store and native fixtures.
Hull's checker and workflow come from commit `2b708a32672073466fbc6d58187aa431245379b2`.

`helm(store, lock)` uses one host lock and one authoritative store that commits against its expected revision.
Native lookup is scoped to the task and action ID. It returns null for absence and undefined for unknown.

`check(taskId, input)` reads cached usage and state plus a complete native event prefix. Missing boundaries hold transfers with unknown time. The frozen approval binds scope, trees, gates, windows and the reviewed rate bound.

Supply configured pacing bands, cycle budgets, deadlines and the plan and credit from `lead usage plan reset ACCOUNT TIME|off`.
The writer saves reservation, stop and reset intents. Confirm a reset with its account, plan time, native outcome and observed replacement cycle.
