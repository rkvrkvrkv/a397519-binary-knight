# Shannon’s binary knight · 26 December 2026

**Working papers for independent review.** Kirill Romashov initiated and directed this project. OpenAI’s ChatGPT developed the mathematical arguments, programs and exposition. The results here have not been independently refereed. [По-русски](README-RU.md) · [Citation records](papers.bib) · [Checksums](SHA256SUMS.txt)

Scott R. Shannon’s [A397519](https://oeis.org/A397519) chooses the smallest unused nonnegative integer for which the displayed binary zeros avoid a knight attack. We count the single digit of zero. Earlier work established a [one-parity family](../../parity/) and [power bounds for prescribed pairs](../../power-bounds/). This release separates growth of the greedy range from a related coding problem.

## Start with one of two four-page notes

| Question | English paper | Scope |
|---|---|---|
| Can the range exceed the square-root scale by an unbounded factor? | [Beyond the square-root scale](greedy/Beyond-Square-Root.pdf) · [Typst](greedy/Beyond-Square-Root.typ) | Statements, proof guide and a self-contained transfer to odd residue classes. The full growth argument is in the Russian manuscripts. |
| How long can a list of distinct legal rows be at a given width? | [Capacity of distinct rows under finite exclusion rules](capacity/Distinct-Rows.pdf) · [Typst](capacity/Distinct-Rows.typ) | Complete variational proof, cyclic construction, [worked example](capacity/example.py) and [two finite certificates](capacity/). No greedy ordering is required for the capacity theorem. |

## The proposed range bound

Let $R_N$ be the first $N$ values and $D(X)$ the count of all attained integers below $X$. Logs are binary. The main manuscript claims absolute $c,\delta,\sigma>0$ such that for every sufficiently large $N$,

$$
\max_{c\log N\le j\le(2-\delta)\log N}
2^{-\lfloor j/2\rfloor}|R_N\cap[2^j,2^{j+1})|
\ge(\log\log N)^\sigma .
$$

Taking $X=2^{j+1}$ yields $D(X)\gg\sqrt X(\log\log X)^\sigma$ for arbitrarily large $X$. The contribution from words with zeros of only one parity is bounded after normalization. The excess comes from mixed words.

The quantifiers matter. A gain at every sufficiently large $X$, a fixed exponent larger than one half, positive density, density at least three quarters and the [permutation conjecture](https://lefttosolve.com/p/oeis-a397519) remain open here.

## Full manuscripts and dependencies

1. [Above the square-root scale](greedy/A397519-Above-Root.pdf), 41 pp. Read Part I for unboundedness, Part V for the power of a double logarithm, Part VI for congruences. The uniformity of the width selection in Part I §2 and the cost of the two edits in §7 are particularly useful places to audit.
2. [Two zeros three places apart](greedy/A397519-Greedy.pdf), 103 pp. Part VII suffices for the range proof. Part XV gives the stronger statement that outside $O(N^{1-\eta})$ exceptions each of the first $N$ rows contains at least $b\log N$ disjoint copies of 0110, for absolute $b,\eta>0$. Locations may vary. Part XXII studies pairs of rows one or two steps apart.
3. [A delayed word](greedy/A397519-Synchronization.pdf), 36 pp. Parts I–IV supply frequency and transfer lemmas for the range argument. Parts V–VI discuss delay and marker movement.
4. [Two thresholds for zero patterns](density/A397519-Thresholds.pdf), 49 pp. The simultaneous pattern results use **positive density as a hypothesis**. Sharpness examples lie in a larger class of fair sequences. For the natural-density result see the [argument by chronoai-shining](https://github.com/lean4human/L4H-20261223-200449-516C-ShannonGreedyBinaryRowsAvoidingKnightMovesBetweenZeros/issues/2#issuecomment-8043844741) and the [all-cutoffs Lean follow-up](https://github.com/lean4human/L4H-20261223-200449-516C-ShannonGreedyBinaryRowsAvoidingKnightMovesBetweenZeros/issues/2#issuecomment-8044323912).

## What can be checked

- [Proofs and checks](Proofs-and-checks.zip) contains the Russian Typst sources, mathematical notes, dependencies and finite checks. Extract to a fresh directory, verify its internal SHA256SUMS.txt, then run `python3 -B verify.py --full --geometry`. The geometry check needs g++ with C++17. [Replay record](checks/proof-checks.txt).
- [Maximal.lean](formal/Maximal.lean) treats recurrence and maximal extensions in core Lean. Its [check excerpt](formal/check-excerpt.txt) concerns these lemmas only. The growth estimate remains a written proof.
- [Capacity certificates](capacity/) give $0.8039<h\le0.860102$ for the exponential rate of the longest distinct list. Coverage of integers is a separate question.
- [Finite prefix data](checks/) cover the first 373,300,000 terms. The three-quarter inequality holds at every integer endpoint through 2,241,418 for this finite range. It first fails at 2,241,419 for this same snapshot.

Please report a suspected gap with a part, section and equation in [Issues](https://github.com/rkvrkvrkv/a397519-binary-knight/issues). For citation, use a permalink to the specific Git commit you inspected.
