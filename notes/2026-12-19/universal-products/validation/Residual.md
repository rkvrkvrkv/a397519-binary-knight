# How much is outside the family at finite lengths?

This finite test concerns equal-length words with digits 2 and 3 in base four. It uses no numerical value of a growth exponent. The [full table](residual.csv) records the first lengths of the sequence $E_k$ from [the dilation argument](Dilation.md). The columns partition the collisions without double counting.

- **C** counts the whole set of pairs of distinct representations of equal products.
- **slice61** counts collisions supported by $61/49$. This is a subset of D.
- **D** counts the union of the dilation slices, with no cutoff on their reduced numerators.
- **other_small** counts remaining collisions supported by a reduced ratio of numerator at most 4096.
- **E** counts everything left. Thus C = D + other_small + E.

## Completeness

Orient a collision as $XW=UV$ with $X$ largest and choose the order of the middle words so the reduced numerator of $X/U$ is as small as possible. Write $X=pa$, $U=qa$, $V=pc$, $W=qc$ with $\gcd(p,q)=1$. This gives $p\le a/\gcd(a,c)$, hence $p^2\le X<4^k$. Also $1<q<p$ since $p/q<3/2$. Both $p$ and $q$ are odd by the parity argument in [the finite ratio comparison](Ratios.md).

For each word $X$ generate all its odd divisors $1<p<2^k$ and group by the quotient $a=X/p$. Two such divisors $p>q$ in one group certify the two words $pa,qa$. Group again by reduced ratio. Two different quotients in this second grouping yield a collision. Every collision must occur by the preceding argument. Store its factors in descending order in a set. That order determines its two representations uniquely. Check the product equality on every output. Compute **both** supporting ratios from this sorted tuple before assigning the collision to a column.

## Reproduction

The [C++17 program](residual.cpp) uses unsigned 128-bit multiplication for product equality. The packed keys use at most $3k\le60$ bits. Compile with assertions enabled. Its own checks compare the complete sets with direct multiplication through length ten, then the counts with the previously published values through length fifteen.

~~~sh
g++ -O3 -std=c++17 residual.cpp -o residual
./residual 19 > reproduced.csv
diff residual.csv reproduced.csv
~~~

At length 16 the $61/49$ and $4081/3841$ slices give 45 and 28 collisions respectively. Together they account for 73 of the 832 collisions. At length 17 the total **falls** to 763 even as the first slice grows to 136. The residual count first becomes positive at length 13. Short runs of successive quotients can be misleading here. No asymptotic dominance is inferred from this experiment.

| Length | All collisions | Of which 61/49 | All dilations | Other small ratios | Residual |
|---:|---:|---:|---:|---:|---:|
| 13 | 68 | 0 | 0 | 65 | 3 |
| 14 | 239 | 1 | 1 | 204 | 34 |
| 15 | 273 | 6 | 6 | 177 | 90 |
| 16 | 832 | 45 | 73 | 537 | 222 |
| 17 | 763 | 136 | 146 | 376 | 241 |
| 18 | 2,216 | 378 | 456 | 1,193 | 567 |
| 19 | 2,818 | 666 | 732 | 1,309 | 777 |

At length 19 the decomposition is $2818=732+1309+777$, with 666 already included in 732.
