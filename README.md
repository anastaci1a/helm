# Helm

- `helm(store, lock)` keeps shadow coordination in one revisioned store. Native lookup is scoped to task and action ID. Null means absent and undefined means unknown. Use workflow-pinned Marked.
- `check(taskId, input)` uses cached usage, state and complete events. Missing boundaries hold transfers. Reset confirmation binds account, plan time, outcome and replacement cycle.
- Landing approval pins `expected` and `result`, and binds frozen `ref`, `sha`, `checker`, `paths`, `components`, `positive` and `checks`. Helm runs pinned Hull in stable native `cwd`.
- Helm verifies Git trees and `gate(result)`. Native `run` conditionally updates the ref. Helm checks `target(ref)`. A moved target needs fresh approval. `close` requires the reviewed artifact hash.
- `preservation(task, owner)` confirms stop, reachability and saved or clean work. Helm rechecks each owned resource. `remove(actionId, resource)` atomically matches ownership and stop before deletion.
