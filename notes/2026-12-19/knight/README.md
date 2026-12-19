# A397519 in Lean · When does a power of two first appear?

Kirill Romashov research project · 19 December 2026 · Independent review draft

Scott R. Shannon’s [binary knight](https://oeis.org/A397519) chooses the smallest unused natural number whose displayed zeros do not make a knight move with any previous displayed zero. Indices start at 0. Bit 0 is the units bit. The expansion of 0 has one displayed zero. Empty space to the left of the leading bit never counts as a zero.

**The permutation conjecture remains open.** The proofs below determine the first possible witness at every scale, give finite restrictions on its index and two preceding rows, and identify an equivalent recurrence question.

## What the proof says

Call a row a witness of width $K$ when bits 1, 2 and 3 are displayed zeros, and for each $0\le j<K$ each of the pairs $\{j,j+2\}$ and $\{j,j+4\}$ contains a displayed zero. This condition comes from [@mohui666’s proposed reduction](https://github.com/lefttosolve2/open-math-agents/pull/263699). It allows gaps in the zeros.

**For every $K\ge4$, the first such witness occurs exactly at the term $2^K$.** Either both searches fail or they succeed at the same index. For example, the first witness of width 4 must be 16. The row 17 also satisfies the pattern, but could only occur later. This sharpens the interpretation of the proposed search. Allowing isolated gaps cannot produce an earlier first hit.

If $a(n)=2^K$ and $K\ge4$, the following finite inequalities and congruences hold.

$$
n\ge5\cdot2^{K-2}-2,\qquad
a(n-2)\equiv -1\pmod{2^{K+1}},\qquad
a(n-1)\equiv -1\pmod{2^{K+2}}.
$$

Thus before 16 the two preceding rows must end in at least five and six ones, respectively. The explicit estimate for the index is a finite packing bound. No claim of an optimal asymptotic constant is intended.

The permutation question is equivalent to asking whether **two consecutive terms can both end in arbitrarily many ones**. More precisely, for each $k$ one needs some index $t$ with both values $a(t),a(t+1)$ congruent to $-1$ modulo $2^k$. This statement about all $k$ is still unproved.

## Why the first hit is rigid

A possible attacker at distance $d$ from column $j$ can also attack the column on its opposite side. On the half-line, the only exceptions are attackers so near the edge that the second target would be negative. The forced sites at columns 1, 2 and 3 take care of those exceptions for $d=1,2$. Hence no attack reaches any column below $K$ on a witness row.

The pair starting at $K-1$ forces a displayed zero at or above $K-1$. The leading one must be higher still, so the row is at least $2^K$. Every smaller value would have been eligible there if unused. Greediness forces all of them to have appeared earlier. The value $2^K$ is itself eligible if unused, and satisfies the pattern. This gives the first-hit identity without assuming any witness exists.

## Why the finite delay holds

Set $M=2^K$. All values below $M$ occur before any width-$K$ witness. Exactly $3M/4-2$ such values have a displayed zero at column 0 or 2. In each block of eight, take the four even numbers and the two odd residues 1 and 3. Remove the values 1 and 3 themselves because their expansions lack column 2.

Shift their indices forward by two. They are still before the witness because an attacker on either of the preceding rows is impossible. At each shifted index, column 1 cannot be a displayed zero. These indices are therefore disjoint from the $M/2$ indices of values below $M$ with bit 1 equal to zero. This last set includes 0 and 1, already used at the first two turns. Counting the two disjoint sets gives $5M/4-2$.

The prior two rows have no displayed zeros in their lowest $K+1$ and $K+2$ positions. A shorter all-ones string could in principle explain this. Such a string must occur by its own value, with every earlier row smaller than it. The finite delay rules out the short case for the first predecessor in chronological order. Its size then rules out the short case for the next row.

## Files and provenance

- [SingleZero.lean](SingleZero.lean) is a byte-for-byte copy of the [original proof](https://github.com/rkvrkvrkv/a397519-binary-knight/blob/c6a2a42abbf491c2f10ffb29160d2461326106a2/formal/SingleZero.lean), Git blob `bed8b248471811c2c7e62e351cb5c9ee2b284f5d`. It includes the greedy construction, uniqueness and the earlier single-zero theorem.
- [Shield.lean](Shield.lean) proves `geometry`, the half-line incidence statement H2 of [the proposed reduction at its 12 December revision](https://github.com/mohui666/open-math-agents/blob/e8769fefa60d10b5c8486b894d771375977c89db/reductions/oeis-a397519.R1.H1.R2.lean), using the original project's distance function. It also proves `first_iff_power`, `windows_iff` and `witnesses_iff`. The open H1 is represented by `Witnesses` for each greedy trajectory.
- [Neighbours.lean](Neighbours.lean) proves the exact local condition `neighbours` and the global equivalence `shannon_adjacent`.
- [Packing.lean](Packing.lean) proves `packed_index`, `shannon_power_index` and `power_predecessors`. All new declarations are in `Knight.Shield`.

The isolated-gap condition, the H2 statement and the reduction strategy are due to @mohui666. ChatGPT developed these Lean proofs and the additional finite arguments for Kirill Romashov’s project. The statements are checked against the local `Knight` definitions. No compilation of the external pull request or formal comparison with the external Mathlib definitions is claimed.

## Reproduce

With Lean 4.19.0, Bash and GNU coreutils on the path, run `bash check.sh` in this directory. The script verifies the input hash, compiles all four modules from source in an empty temporary directory, checks the printed dependencies against the three standard axioms and confirms that Lean rejects a false equality. It needs no Mathlib or network access. The captured output is in [check-4.19.0.txt](check-4.19.0.txt).
