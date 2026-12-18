# How to check the argument

This review records the computational checks and a second pass over the proof by ChatGPT. No outside referee has certified the argument. All section numbers refer to the English note.

## Points where the hypotheses matter

1. **Counting a collision.** Order the two distinct pairs as $XW=UV$ with $X>U\ge V>W$. Write $(X,U,V,W)=(pa,qa,pc,qc)$ with $p/q$ reduced. The two possible ratios are $p/q$ and $a/c$. The product of their reduced numerators is at most $X<b^k$. Each pair of solutions at a given ratio recovers one collision. When $U=V$ the two witnesses agree. Thus equation (1) is an inequality. For the sum over *all* reduced ratios the exact count is twice the collision count minus the number of collisions involving a square.
2. **Composite bases.** The digit gap cancels before any congruence is used. Each difference divided by the digit gap and by the appropriate power of the base is congruent to $1$ or $-1$ modulo $b$. These factors are units even for composite bases. In equation (2), after removing $b^i$, the difference on the right is multiplied by a unit. The argument does not assume additivity of a composite-base valuation on arbitrary products.
3. **Zero as a digit.** Equal lengths give $1<p/q<b$. The reduced cores $P,Q$ therefore cannot be equal. If a power of the base needs to be removed, zero is an allowed digit, so padding on the left preserves the alphabet. The original, unpadded $y$ is used in the denominator count.
4. **Forcing a digit.** Within either child the next first difference of $v$ is strictly later than $i$, so the value of $w_{i+s}$ is fixed. Across children it differs. At most one child can have the middle value. The other forces $v_{i+s}$. The labels of the two edges identify the chosen child. If a chain ends before the full word ends, its last encoded bit may be 1. This is why the truncated chain count uses $F_{\ell+2}$.
5. **Summation.** Fix the word $x$, a divisor $p$, the exponent $\beta$, the sign and the delay $s$. Distinct possible values of $y$ are spaced by more than $b^{k-t-2+s}$. The high prefix has length $t+2-s$. The count of prefixes cancels the factor $2^s$ from the truncated estimate. Expanding one copy of $M$ in $M^2$ is essential. The remaining possible numerators divide $x$, and the divisor bound is uniform for $x<b^k$ at fixed $b$.
6. **Application.** The digit sets are too sparse to invoke Theorem 1.1 of Soundararajan and Xu directly. Section 8 checks all three assumptions of their Corollary 3.2 with $S=A_k$. The largest-prime-factor condition follows by splitting at $\sqrt{k}$. This application is logically separate from the product theorem.

## Finite checks

[check.cpp](check.cpp) lists all solutions with odd reduced numerator and denominator and numerator below $2^k$. It bounds the suffix interval for each high prefix of the smaller word, checks the branching rule, and groups by reduced ratio. For $k\le 11$ it compares the results with the complete multiplication table and the full ratio list. It also reproduces every loss in the earlier computation through $k=16$.

[check_groups.cpp](check_groups.cpp) builds an inverted list of words for every divisor $g\ge 2^{k-1}$. In each list it takes all pairs for which the gcd is exactly $g$. If the reduced numerator is below $2^k$, both solutions of a witness appear in these lists since the larger word of each solution exceeds or equals $4^k/2$. The second program can retain additional ratios, imposes no parity or digit-prefix filter, and deduplicates by exact product and factor pair. Both programs use the small-ratio argument for completeness above length 11.

The programs emitted byte-identical lists of 62,406 ambiguous unordered pairs over lengths 1 through 21. Each line contains the length and two decimal factors in increasing order, separated by commas and terminated by LF. The sort order is length, product, first factor. The SHA-256 digest is `8fba19172eb6ff1ae459c84744eb7c31dec81fdddfb0fe54ce18b17b3e977248`.

[check_bases.py](check_bases.py) constructs full tables and ratio lists for every two-digit alphabet in bases 3 through 12 and every length from 1 through 8. The [transcript](bases.log) covers 2,280 parameter choices and 10,386,150 unordered pairs. The script checks the two ratio counts, shifts, branches, low-digit injection, chain bound, high-prefix uniqueness and the conversion to ordered energy.

Two useful edge cases occur at length 8 in base three. The following equalities are written in decimal.

- On digits 1 and 2, $3364\cdot5476=4292^2=18421264$. Both groupings give the same witness.
- On digits 0 and 1, $2214\cdot3240=2952\cdot2430=2460\cdot2916=3280\cdot2187=7173360$. The product contributes 3 to the loss and 6 to the collision count.

For the CSV files, `loss` and `collisions` denote $L_k$ and $C_k$. The column `small_ratio_witnesses` is the right side of (1). The last two columns of [counts21.csv](counts21.csv) report the maximum and sum of $M$ over the small odd ratios, taking zero for an empty list. [groups.csv](groups.csv) records the second program's counts.

## Prior work checked on 18 December 2026

The search covered digital and ellipsephic integers, restricted or missing digits, maximal product sets, multiplicative Sidon sets, multiplicative energy and multiplicative translates of Cantor sets. The closest connections found were the following.

- W. C. Abram, A. Bolshakov and J. C. Lagarias, [Intersections of multiplicative translates of 3-adic Cantor sets II. Two infinite families](https://arxiv.org/abs/1508.05967v2), proof of Theorem 6.2, pp. 28–29. Their encoding for a fixed integer multiplier uses the exclusion of two labels at a fixed separation. Our argument keeps the dependence on both the delay and the numerator of a finite rational ratio and then sums over those ratios.
- D. Mastrostefano, [On maximal product sets of random sets](https://arxiv.org/abs/2005.04663). The asymptotic for independently sampled sets concerns a different hypothesis from a fixed digital alphabet.
- K. Soundararajan and M. W. Xu, [Central limit theorems for random multiplicative functions](https://arxiv.org/abs/2212.06098v2), Lemma 3.4 and Corollary 3.2. The parametrization of equal products is standard. Their probabilistic criterion applies once the energy and largest-prime-factor estimates are supplied.
- The [three-set sum–product statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/logs/ErdosSzemeredi.lean) gives a near-quadratic exponent when applied to the base-four words with a sumset of size $3^k$. That statement alone does not give the asymptotic leading constant $1/2$ for the product set.

The search did not identify an earlier proof of the aggregate bound stated here. It cannot establish priority.
