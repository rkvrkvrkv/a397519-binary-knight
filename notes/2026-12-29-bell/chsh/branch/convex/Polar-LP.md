# A finite polytope approximation at the zero-gain boundary

Working note. Convex-geometry branch, 29 December 2026. Prepared for Kirill Romashov by ChatGPT. This approach gives a constructive limit for the full single-copy threshold, with an explicit rate. It does not evaluate that limit in closed form or improve the current numerical bracket by direct computation.

## 1. Why the boundary is delicate

We use the angle reduction to labelled qubits of the earlier paper v6, §1. The target is a fixed maximally entangled projector and the fidelity means overlap. We maximize the CHSH score among arrays on which every pair of local channel lists has gain $G=4F-2\le0$. The supremal score is $z=\beta^*$. A pair of constant matching pure preparations always has zero gain. Consequently, a uniform additive error in the channel tests cannot simply be divided by an assumed strictly positive margin.

The geometric idea is to approximate all channel-list tests in the polar inequalities of the feasible cone, with error relative to a different functional, $\Xi=1-m\cdot n$. Here $m,n$ are the mean output translations in common coordinates using the two trace marginals. Uniformly small errors relative to $\Xi$ can be absorbed at score two by the result in Repair.md. The construction below does not use a bound on the supporting slope, a minimum marginal, an amplification of the original tests, or any of the curvature conditions.

## 2. One alphabet independent of the number of labels

**Theorem C.** For each integer $r\ge2$ there is an explicit alphabet $\mathcal A_r$ of qubit channels of size at most
$$
1+(128r+1)^8(2+\lceil\log_2(512r^2)\rceil)
$$
in fixed physical output axes with rational Bloch coefficients. For any spin-invariant finite qubit array with arbitrary numbers of labels, if every pair of lists from this alphabet has $G\le0$, then every pair of qubit-channel lists satisfies
$$
G\le r^{-2}(1-m\cdot n).
$$
Input spins are averaged, so the common target coordinates on Bob simply use the fixed orthogonal transformation $O$ on the output. For the chart below choose on each physical side the same Pauli axis as north pole, specifically the axis $Y$ fixed by $O$. Equivalently, on each side one first chooses physical Pauli axes with this north pole as the diagonal Pauli. The basis change can be a signed permutation of Pauli axes, so the alphabet retains rational Bloch entries.

**Reduction to rank at most two.** For fixed other channels the desired inequality is affine in a single channel. Every extreme channel has Choi rank at most two. Indeed on a support of dimension $k\ge3$ the real Hermitian variation space has dimension $k^2>4$, so there is a nonzero variation with partial trace zero and both signs are feasible for small steps. It suffices to approximate rank-at-most-two lists, as a bound for these implies the unrestricted bound by successive maximization. Each spin-invariant edge is a convex combination of maximally entangled states. In fact its Pauli expansion contains only the scalar and real two-body correlation terms, so proper local rotations diagonalize its correlation matrix in signed singular coordinates, yielding a positive Bell-diagonal density.

**Geometry of one edge.** For an individual Bell component with orthogonal correlation matrix $C$, use the two channel vectors $x=(d,M)$ and $y=(d',N C^T)$, after sending Bob's physical data to common output coordinates. The change on the right of $N$ is an isometry, fixing the origin of linear parts. Write $e$ for the unit north pole and $x_0=(e,0)$. A common output rotation allows $m+n$ to be a nonnegative multiple of $e$, including the case $m+n=0$. On Bob that rotation is implemented in physical axes by conjugation by $O$. Define $u=\|x-x_0\|$, $v=\|y-x_0\|$, $g(x)=\|x\|^2-1$. Then
$$
G=x\cdot y-1=\tfrac12(g(x)+g(y)-\|x-y\|^2).\tag{1}
$$

**An eight-real-parameter chart.** Represent the channel by an isometry $V=(A;B)$ to an output qubit tensored with a two-dimensional environment, in north/south output order. By an environment unitary arrange $A=\sqrt{I-B^\dagger B}$. This includes rank one by padding, and polar factors can be extended to unitaries. For a complex $2\times2$ matrix $D$ write
$$
K=\begin{pmatrix}0&-D^\dagger\\D&0\end{pmatrix},\qquad V_D=(I+K)(I-K)^{-1}\binom I0
=\binom{(I-D^\dagger D)(I+D^\dagger D)^{-1}}{2D(I+D^\dagger D)^{-1}} .
$$
Every isometry above occurs for some $\|D\|_{op}\le1$ by singular decomposition of $B$ and inversion of $t\mapsto2t/(1+t^2)$ on $[0,1]$. Conversely every $D$ without restriction yields a channel $T(D)$, where $T$ in this note denotes its Bloch vector of twelve entries. For a chosen representing $D$, put $\ell=\|B\|_F$. The following equalities hold exactly:
$$
\|D\|_F\le\ell,\qquad d\cdot e=1-\ell^2,\qquad g(T(D))=\|BB^\dagger-B^\dagger B\|_F^2,\qquad u^2=2\ell^2+g(T(D)).
$$
In the third identity the normalized Choi purity is $(1+\|T(D)\|^2)/4$ by Pauli expansion. It also equals the purity of the complementary environment density $(I+BB^\dagger-B^\dagger B)/2$ on the maximally entangled input. The commutator has squared norm at most $2\min(\ell^2,2-\ell^2)^2$, by writing the two products in their spectral projections with the same two eigenvalues in $[0,1]$. Thus $u\le2$, $u^2\le4\ell^2$, and the analogous bounds hold for $v$. Integrating over the array,
$$
\mathbb E(u^2+v^2)\le4(2-|m+n|)\le8\Xi.\tag{2}
$$
The last inequality uses $|m+n|\ge2m\cdot n$ in the unit ball.

Along any line of direction $E$ in matrix space, $\|T''\|\le32\|E\|_F^2$. Indeed the Cayley matrix equals $2(I-K)^{-1}-I$ and $\|(I-K)^{-1}\|_{op}\le1$. Its first two derivative norms are at most $2\|E\|_F,4\|E\|_F^2$. The same bounds hold for the derivatives of the normalized Choi purification vector. Differentiating its projector twice and taking a partial trace gives trace norm at most $16\|E\|_F^2$. Bloch differences have Euclidean norm twice the normalized Choi Frobenius norm. This proves the claimed bound on every line, also outside the representing ball.

### Soft threshold followed by a physical channel

Put $h=(512r^2)^{-1}$. On one channel take $s=(1-h/u)_+$, or zero when $u=0$. The map
$$
x\mapsto x_0+s(x-x_0)
$$
is nonexpansive. The radial function $(u-h)_+$ is 1-Lipschitz and the product of the two new radii is no larger than the old product, so this follows from the cosine law. Replace the transformed point by the physical channel $T(sD)$. Chord interpolation and the second derivative estimate show that the extra Euclidean error is at most
$$
16s(1-s)\|D\|_F^2\le8hu .
$$
This construction is used in the physical chart, so the same error bound holds after any of the orthogonal transformations in (1). The positive term $g$ in (1) costs only $16h u^2$. Indeed, along $tD$, $0\le t\le1$, we have $\|B(t)\|_F\le\ell$ and $\|B'(t)\|_F\le2\ell$ by the scalar singular-value formula. Differentiating the squared commutator norm bounds its derivative by $32\ell^4\le8u^4$. Multiply by $1-s\le h/u$ and use $u\le2$.

The distance on an edge increases by at most $8h(u+v)$, with original distance bounded by $u+v$. By (1) the gain loss on the edge is at most
$$
8h(u^2+v^2)+(8h+32h^2)(u+v)^2\le25h(u^2+v^2).\tag{3}
$$
The soft threshold is applied once to each channel based solely on its distance from the common preparation, which is independent of the partner and of the Bell component. This partner-independence is essential.

### Rounding on shells

Include $D=0$ in the alphabet. At dyadic scales $S=2,1,1/2,\dots,2^{-\lceil\log_2(1/h)\rceil}$ include every matrix whose eight real coordinates lie in $[-S,S]$ on the grid of step $S/(64r)$. Apply $T$ to these matrices. Cayley formulas give rational Bloch data, the denominator never vanishes, and all rounded points are physical. The count is as stated.

When $u\le h$ keep zero. Otherwise choose the smallest available $S\ge\max(h,\|sD\|_F)$, so $S\le2u$. Round each real coordinate of $sD$ independently to adjacent grid values with the probabilities giving its original mean. The expected squared Euclidean rounding error is at most $2(S/(64r))^2\le u^2/(512r^2)$. Taylor's inequality bounds the Bloch-vector bias by $16$ times this number, hence by $u^2/(32r^2)$. Draw the lists independently across parties. In (1) use the bilinear expression $x\cdot y-1$ and telescope the two errors **between the means**. Both original and rounded channels have norm at most two by Choi purity. The extra expected loss is at most $(u^2+v^2)/(16r^2)$.

Combining this with (2) and (3), total loss is at most
$$
8\left(\frac{25}{512}+\frac1{16}\right)\frac{\Xi}{r^2}=\frac{57}{64}\frac{\Xi}{r^2}.
$$
Every rounded realization is an allowed full pair of lists. Therefore $G\le (57/64)\Xi/r^2$ for the original channels, which proves the slightly stronger version of Theorem C. The proof passes to measurable qubit arrays using the same finite alphabets and Borel choices if desired, but only finite arrays are needed for the approximation below.

## 3. A finite linear program with two-sided convergence

Take $N\ge2$, $L\ge4$ even. Use angles $j\pi/(2N)$, $0\le j\le N$. On each angle pair use the two sectors $Y\otimes Y=\pm1$ of v6 §9.1. In each sector use the $L$ pure states with planar coordinates $(\langle XX\rangle,\langle ZX\rangle)=(\cos(2\pi k/L),\sin(2\pi k/L))$, $0\le k<L$, and zero third coordinate. Explicitly the density is $(I\pm YY)(I+\cos(2\pi k/L)XX+\sin(2\pi k/L)ZX)/4$. These are spin-invariant physical states. The variables are the nonnegative weights on all angle-pair/sector/vertex triples with sum one. For each pair of complete local lists from $\mathcal A_r$ impose the one linear inequality $G\le0$. Let $P=P(N,L,r)$ be the maximum linear CHSH score. This LP has real algebraic coefficients and a nonempty compact feasible polytope (white noise is available). Put $Q=\cos^2(\pi/(4N))\cos(\pi/L)$, $\varepsilon=57/(64r^2)$.

**Theorem D.** The following bounds hold without a slope, optimizer-support or chord assumption:
$$
\max\left(2,2+\frac{P-2}{1+\varepsilon/\kappa}\right)
\le z\le \frac{P}{Q}.
$$
The lower bound follows from Theorem C and Theorem A of Repair.md. For the upper bound, take any feasible angle array. Round each local unit vector $(\cos a,\sin a)$ to the surrounding vertices of the full circle grid of step $\pi/(2N)$ with mean equal to its original vector times $\cos(\pi/(4N))$. To see why this is possible, the regular polygon contains that disk. One can first interpolate to the boundary on the same ray and then mix with the zero mean from opposite vertices. Fold signs back by Pauli conjugations and forget the original local label. These are local operations, so no gain inequality is violated. By bilinearity and independent rounding the score is multiplied by $\cos^2(\pi/(4N))$. Spin average and simultaneous complex conjugation preserve the score and feasibility. Conjugation of the state is justified by conjugating both sides' channels and the real target, without physically implementing transposition. The resulting block density has only scalar, $YY$ and planar correlation terms. In each $YY$ sector its conditional coordinates lie in the closed disk. Dephase Alice's qubit about $Y$ with retained transverse factor $\cos(\pi/L)$. This preserves the two sector weights and multiplies both planar coordinates by that factor. They now lie in the regular $L$-gon, the convex hull of the stated vertices. The score is multiplied by the same factor. The resulting finite array obeys every alphabet constraint. Take a supremum over the original feasible scores.

In particular, $P(n,2n,n)\to z$ at rate $O(n^{-2})$. The same coefficients lead to finite polar certificates. For the maximum LP, let $s_t$ be the score of a vertex and $g_{at}$ its gain under list pair $a$. The dual seeks the least $p$ with nonnegative weights $y_a$ satisfying $s_t\le p+\sum_a y_a g_{at}$ for every vertex $t$. Either a primal feasible point or such a dual certificate can be used on its own side of the bracket.

The alphabet is not intended for brute-force enumeration at the accuracy of the current working bounds. In particular the convergence theorem and its constants do not imply that a feasible LP of that size was run here. The advantage over a uniform small additive error is the independence from the number of angles, even with arbitrarily small marginals.
