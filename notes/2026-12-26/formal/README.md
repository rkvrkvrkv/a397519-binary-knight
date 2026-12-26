# Recurring masks and maximal extensions

[Maximal.lean](Maximal.lean) assumes the stated greedy conditions, proves exact realization for recurrent masks, and develops the diagonal and maximal extension arguments. The last theorem concerns the two-parity pattern forced by holes in a maximal extension. The file uses core Lean. It does not formalize the new range bound, positive density, or surjectivity.

Run `lean -j1 Maximal.lean`. The [excerpt](check-excerpt.txt) records eight checked statements, a linter warning and the frontend result from the Lean 4.28.0 WebAssembly run. See the [earlier construction and uniqueness proof](../../../formal/SingleZero.lean) for a separate account of the greedy sequence.
