# Helm

Helm models coordination records and recovery in shadow. The Node proof table uses local storage and native receipt fixtures.
Hull's checker and workflow come from commit `2b708a32672073466fbc6d58187aa431245379b2`. The Helm map owns the model and proofs.

`helm(store, lock)` uses one persistent host lock path. The authoritative store reads the book and commits against its expected revision.
Keep approved deadline-stop intents in durable recovery storage. Native lookup, scoped to the task and action ID, returns null for absence and undefined for unknown.

Stop capture uses typed references such as `promise:1` and stores unresolved source spans. The judge attaches shadow labels and timing.
A caller can acknowledge a packet version after reading the linked record. Compaction takes a checkpoint, generation and continuation, and checks the live container inventory.
