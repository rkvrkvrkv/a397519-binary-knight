## Verification of the simultaneous marker argument

I audited 38-lcm.tex including the weighted coefficient estimate.
The χ projection is local on both sides, so Schmidt rank does not
increase. In computing the leakage on η it is essential to split
first by the opposite projection. The two parts remain orthogonal
after applying a local measurement. Thus h+4v bounds the total
leakage for both parties. The three-vector estimate gives
Mχ ≤ 3M+6(h+4v). The five-vector estimate gives
Eχ ≤ 2E_D + 5b²(h+5v). Combining the two costs uses coefficients
(9,23,97) on (M,h,v), within twice the displayed allowance.

For χ no renormalization is required. Prefix cuts are finite rank
and all relevant series are nonnegative, so the two prefix formulas
of pure-state-exact.tex apply at arbitrary Schmidt rank. The cuts
that fail at least one test are precisely the internal cuts of
consecutive R-blocks. The unweighted tail summation coefficient is
R(R−1)/2. The weighted version uses one period of the reciprocal
sum for each tail separately. Centering at the block average only
improves the error. The marker ranges can be enlarged on each
side before blocking while the orthogonal marker complements use
distinct local flags. This also covers a pure input entirely outside
the marker ranges, where the subspace projection vanishes.

At S=1 all projected observables are consistent on the purification
and therefore commute with their reduced density matrices. Each
strictly positive eigenspace is finite dimensional and reducing.
Any irreducible block of the combined tuple realizes all the
weighted equations, hence its dimension is divisible by R by the
exact fixed-Φm minimum. In Schmidt coordinates, the vector matrices
on a fixed coordinate of the purifying space are intertwiners.
Matching irreducibles provide identity matrices, allowing coherent
extraction. No operation on the purifying space is required.

For α_n=n^{-4}, the first failing n contributes
β_j≥α_n t_n²/(n+1), with reciprocal O(n^7). The number of such
j in one period is exactly R/R_{n−1}−R/R_n. The elementary
binomial coefficient bound on the prefix lcm gives convergence
of the reciprocal sum divided by R. The coefficient sum is
O(R²) since ∑α_n b_n² is bounded. The linear-ramp rank R−1
example gives M≤96/[R(2R−1)]≤64/R², so ∑c_n b_n²≥R²/768 is
necessary in the stated class. The marker-marker coefficient is
1+∑c_n(260 b_n²−t_n²), establishing the same lower order in the
specified probability coordinates.

Optional further reduction in number of settings. Apply exactly the
same first-failure summation to any ordered list n_i, replacing
R_n by successive prefix lcms P_i. Use all 21 primes p in [101,199]
with product P and the thresholds p^{2^j} in rounds j=0,...,k.
Then R=P^{2^k} and the prefix lcm before round j≥1 is P^{2^{j−1}}.
The reciprocal coefficient factor H/R is bounded by an absolute
initial constant plus at most
42 ∑_{j≥1}(200^{14}/P)^{2^{j−1}}, which converges by
P>100^{21}>200^{14}. The number of binary inputs per party is
84(k+1)+1=O(log log R). The sequence starts very high. This is
an asymptotic comparison only.
The script lcm_chain_check.py checks the prime list, sparse prefix
bounds, the ramp inequality and the reciprocal count exactly.

The final 38-lcm.tex includes the sparse cascade. The updated
combine.py used in the release now accepts --weighted and preserves
the order of insertion. A separately implemented block emitter in
lcm_weighted.py was compared entry by entry with the full coefficient
matrices from combine.py on four lists, with and without reweighting,
including unordered lists with redundant divisors. All eight rational
matrix comparisons and absolute sums agree. See lcm_compare.py and
lcm_compare.log. The normalized gaps on the list 5,7,8,9,11,13
are 7.064387e−21 in the first version and 6.8059401e−20 after
reweighting.
