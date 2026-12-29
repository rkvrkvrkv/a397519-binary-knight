# A sharp score-two repair for the CHSH extraction problem

Independent convex-geometry branch, 29 December 2026. Working note for Kirill Romashov, produced by ChatGPT. This is an auxiliary optimization with its own exact solution. Neither constant below is the unrestricted threshold.

## 1. Statement

Adopt the labelled-qubit reduction and normalization of the earlier paper v6, §1. At angle $a$ the two Alice observables have axes $n_0=\cos a\,e_X+\sin a\,e_Z$, $n_1=\cos a\,e_X-\sin a\,e_Z$. The same convention applies to Bob. Use output coordinates on Bob transformed by the orthogonal target matrix $O$ of v6. Write $G=4F-2$ for the gain of a particular product list. If the two original trace marginals are $p_i,p'_j$, let $m,n$ be their mean output translations in these common coordinates. Our scale for errors is
$$
\Xi=1-m\cdot n.
$$
It equals the loss $-G$ on independent maximally mixed inputs with these marginals. The following construction gets a fraction of that loss at CHSH score two.

Add two distinct new labels to each side, the endpoint angles $0,\pi/2$ indexed by $0,1$. Even if an angle is already present, the new label can be distinguished from it. Let $q>0$ and $w=1/(2+q)$. A normalized separable array $S_q$ consists of three parts.

* With weight $w$ use an original Alice label $i$ drawn from $p_i$ and a uniform new Bob label $k$. Correlate the eigenstates of the observable $A_k(i)$ with the eigenstates of the marked endpoint Pauli $\sigma_k$, with two equiprobable matching signs.
* With weight $w$ exchange the roles and use $p'_j$.
* With weight $qw$ use a uniform pair of new labels $l,k$. Correlate the marked Pauli eigenstates with sign product $(-1)^{lk}$, again with unbiased individual signs.

All blocks have CHSH score two and zero local Bloch vectors. There is no flag distinguishing an original row of the first part from that row in the array to be repaired. The opponent's new label is private to the opponent.

**Theorem A.** For $q=\phi=(1+\sqrt5)/2$, every product list satisfies
$$
G(S_q)\le -\kappa\Xi,\qquad \kappa=1-2/\sqrt5=0.10557280900008\ldots .
$$
This is the largest possible uniform constant in the displayed family, even if the two outer parts are allowed unequal total weights. The optimization is uniform over the original angles and marginals. No claim is made about angle-dependent redesign of the individual edge weights in the general problem.

**Theorem B.** When every original label is central ($a=b=\pi/4$), the best constant for this inequality among **all separable score-two additions** using the same original qubit labels and any additional local qubit labels is
$$
\kappa_0=\frac{1+\sqrt2}{(5+\sqrt2)(2+\sqrt2)} .
$$
It is attained by $S_q$ with $q=(1+\sqrt2)/2$. The upper bound allows arbitrary extra angles, weights and local biases. This central variant does not assert that a score bigger than two can be hidden using only central labels.

**Repair.** Suppose a candidate original array has score $P$ and $G\le\epsilon\Xi$ for every list. The array
$$
(\rho+(\epsilon/\kappa) S_\phi)/(1+\epsilon/\kappa)
$$
then has overlap at most $1/2$ under all local extraction maps, and its score is $2+(P-2)/(1+\epsilon/\kappa)$. The gain formula on the combined classical blocks is linear for each fixed product list. Restricting a channel to each locally distinguishable block gives all the tests needed here. Constant pure output attains $1/2$. This repair loses less score than independent white noise at scores near the CHSH threshold.

## 2. Response geometry

For the proof of either lower bound on $-G$, it suffices to fix one pair of original labels and then average using **independent** original marginals. Indeed the only cross term between the two original sides is $m\cdot n$. Denote the two translations on those labels by $m,n$ too, with lengths $d,e$. Set
$$
f=2^{-1/2}(M n_0,M n_1),\qquad g=2^{-1/2}(N n'_0,N n'_1).
$$
Here $M,N$ are the linear parts of the channels, with Bob in the common output coordinates. The two-column arrays use the ordinary Frobenius norm. Let $a,b$ be the mean translations on Alice's and Bob's new labels and $u,v$ their arrays of marked columns divided by $\sqrt2$. Write $H=R\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$, $R=1/\sqrt2$. The unnormalized loss is exactly
$$
L=-G(S_q)/w=2+q-m\cdot b-n\cdot a-q a\cdot b-\langle f,v\rangle-\langle g,u\rangle-qR\langle u,vH\rangle.
$$
Antipodal inputs and Jensen give $|a|^2+\|u\|^2\le1$, $|b|^2+\|v\|^2\le1$, $\|f\|^2\le X=1-d^2$, $\|g\|^2\le Y=1-e^2$. The desired inequality is separately affine in the original channels, so we may test their extreme forms, with singular values $s,t,st$, $s\ge t\ge0$, and $d^2=(1-s^2)(1-t^2)$ as in v6 §1. We do not restrict the new channels.

Two bounds on the original channels will be used. At the center $\|f\|^2\le(s^2+t^2)/2\le1-d$ by orthogonality and arithmetic-geometric means. At arbitrary angles, put $E(d)=\max(0,\sqrt2(1-d)-(1-d^2))$. Then
$$
\langle f,gH\rangle\le\tfrac R2(X+Y+E(d)+E(e)). \tag{1}
$$
In fact the left side is $R/2$ times a CHSH expression on the correlation matrix $M^T N$. Taking the orthogonal sum and difference directions of Bob's two unit vectors and applying Cauchy bounds it by $R$ times the Euclidean norm of the top two singular values of $M^T N$. The square of that norm is $\operatorname{tr}[(M P M^T)(N Q N^T)]$, with the two rank-two projections onto the top left and right singular subspaces of $M^T N$. It is at most the product of the Frobenius norms, at most $\sqrt{s^4+t^4}\sqrt{(s')^4+(t')^4}$. For $h=s^2t^2\in[0,(1-d)^2]$ one has
$$
s^4+t^4=(X+h)^2-2h\le\max(X^2,2(1-d)^2),
$$
by convexity in $h$. This proves (1), including zero singular values.

## 3. Proof of Theorem A

Take $q=\phi$. Define
$$
D=(1+q)^2-q^2/2,\quad A=(1+q)/(1+2q),\quad B=q/(1+2q),\quad C=(1+q)/D,\quad V=qR/D .
$$
Complete squares in the translations and the signal columns after adding and subtracting $(1+q)(|a|^2+|b|^2+\|u\|^2+\|v\|^2)/2$. The unconstrained minimizers are
$$
a_*=A n+B m,\quad b_*=A m+B n,\qquad u_*=C g+V fH,\quad v_*=C f+V gH .
$$
The translation square has least eigenvalue $1$, and the column square has least eigenvalue $1+q(1-R)>1$, in the convention that a quadratic cost is half its Hessian. Thus
$$
L\ge \tfrac B2|m-n|^2+\tfrac12(X+Y)
-\tfrac C2(\|f\|^2+\|g\|^2)-V\langle f,gH\rangle +J,
$$
where
$$
2J=\sum_{(z,Z)=(a,u),(b,v)}
\big[|z-z_*|^2+\|Z-Z_*\|^2+(1+q)(1-|z|^2-\|Z\|^2)\big].
$$
The first two terms also follow by minimizing the path energy $|m-b|^2+q|b-a|^2+|a-n|^2$. Since $1-C-VR=B$ at $q=\phi$, (1) shows it suffices to prove $J\ge q(E(d)+E(e))/(4D)$.

The contribution to $2J$ from $(b,v)$ is at least $(1-\sqrt{|b_*|^2+\|v_*\|^2})^2$ by replacing $1+q$ by $1$ and applying Cauchy. It need only be bounded when $0\le d\le\sqrt2-1$. We have
$$
|b_*|^2+\|v_*\|^2
\le 3A^2d^2+\tfrac32 B^2e^2+(C+V)[C(1-d^2)+V(1-e^2)]
\le .54+.83d^2.
$$
For the last step the coefficient of $e^2$ is positive, $C(C+V)+3B^2/2<.54$ and $3A^2-C(C+V)<.83$. Hence the square root is at most $.736+.57d^2<1$ by squaring. Half the contribution is at least
$$
.264^2/2-.264\cdot .57d^2 > .073(\sqrt2-1-\sqrt2 d+d^2)\ge qE(d)/(4D).
$$
The strict inequality is a concave quadratic difference positive at both endpoints. All decimal constants here are terminating rationals. The other term uses $e$ in the same way. This proves $L\ge B\Xi$ and $wB=\kappa$.

### Sharpness within this family

For arbitrary $q>0$, set $B=q/(1+2q)$, $C=(1+q)/D$ and $V=qR/D$. Two limiting lists bound the best possible constant above by
$$
w\min\{B,\ T(q)\},\qquad T(q)=1-C-VR=\frac{q(1+q)}{2+4q+q^2}.
$$
For the first, use pure preparations at the original labels separated by angle $h$, and pure preparations at the successive new Bob and Alice labels along the arc, with angle increments proportional to $1,1/q,1$. Divide by $1-\cos h$ and pass to zero. For the second, take both original angles zero. On each original label use a measure-and-prepare channel with marked column $t e_1$ and translation $\sqrt{1-t^2}e_3$ for orthogonal output axes. Then $f=g=t(e_1,e_1)/\sqrt2$ and $\Xi=t^2$. Use $u=u_*,v=v_*$ above for the new labels, each individual marked column completed by a positive translation along $e_3$ to a pure output on the two signs. This is possible for small $t$. The new mean translations differ from the unconstrained optima by $O(t^2)$, and each lost variance is $O(t^4)$. Direct substitution gives $L=T(q)t^2+O(t^4)$.

The function $wT(q)$ is increasing up to $\phi$ since the derivative has numerator $4+8q+4q^2-2q^3-q^4>0$ there (use $q\le\phi$), while $wB$ decreases after $\phi$. They agree there. The best uniform constant as a function of the three weights is an infimum of linear functions, hence concave, and invariant under swapping the arm weights. Equalizing them cannot hurt. Zero boundary weights give zero by pure preparations on disconnected components. This proves sharpness.

## 4. Proof of Theorem B

Now $q=(1+\sqrt2)/2$, $k=q(1-R)=q/(1+2q)$ and $p=1+qR$. Since $\|f\|^2\le1-d$, $\|g\|^2\le1-e$, use $2\langle f,v\rangle\le1-d+\|v\|^2$ and its counterpart. Also $2\langle u,vH\rangle\le\|u\|^2+\|v\|^2$. The two anchor norm constraints reduce $L\ge k\Xi$ to
$$
(d+e)/2+p(|a|^2+|b|^2)/2-m\cdot b-n\cdot a-q a\cdot b+k m\cdot n\ge0.
$$
For fixed directions the expression is separately affine in $d,e$, so only four corners matter. At zero-zero use $p>q$. At one-zero or zero-one minimize the quadratic in the unconstrained $a,b$ to obtain $1/2-p/[2(p^2-q^2)]>0$. At one-one add the nonpositive term $k(|a|^2+|b|^2-2)/2$. The result is
$$
\tfrac12(|m-b|^2+q|a-b|^2+|n-a|^2-k|m-n|^2)\ge0
$$
by the weighted path inequality. This proves the claimed lower bound $wk=\kappa_0$.

For the converse, a normalized separable array of score two must attain two on every product component. Two noncommuting angles cannot do so. Indeed the two singular values of the planar CHSH coefficient matrix have squared sum four and are both nonzero for two interior angles. With a commuting endpoint, saturation forces the marked Pauli eigenstate and the matching eigenstate of the opposite observable, with the appropriate sign. In particular there are no edges between original central labels.

Let $u_0,v_0$ be the masses on edges incident to original Alice and original Bob, respectively, and $l=1-u_0-v_0$ the remaining mass. For all identity channels in physical axes, each incident edge has $G=0$, since the endpoint direction is carried by $O$ to exactly the required central axis. Each other product component has $G\ge R-1$ since $\cos(a-\pi/4)\ge R$ at every opposite angle, also when both ends commute. Now $\Xi=1$. The constant is at most $(1-R)l$.

Using pure preparations, assign just one output per side to all extra labels on that side. The same small-angle path argument gives a second upper bound
$$
(1/u_0+1/l+1/v_0)^{-1}\le \frac{l(1-l)}{1+3l},
$$
with zero for a missing link. The right side has its maximum at $l=1/3$. Its intersection with $(1-R)l$ at positive $l$ occurs beyond $1/3$, exactly at $l=q/(2+q)$. The smaller bound is largest there, proving the unrestricted separable-addition claim in this central model.
