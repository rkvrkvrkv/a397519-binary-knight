# Appendix L. The two-row lower certificate for CHSH extraction

Kirill Romashov, with ChatGPT assistance. English mathematical companion to the two-reflection-mode construction. The notation in this appendix is local. The numerical data are exactly those of the certified witness in Section 1 of the v9 paper.

## Statement and proof dependencies

There is a bipartite input of local dimensions 14 and 14 whose maximum overlap with the target maximally entangled pair under deterministic local channels is exactly $1/2$, and whose CHSH score satisfies

$$
2.07261682935828667562384430464955130994965
<\beta_{\rm ex}<
2.07261682935828667562384430464955130994967.
$$

Consequently $\beta_*\ge\beta_{\rm ex}$. The proof uses no assumption about a tangent at the ideal score, optimal channels for other inputs, or finiteness of the support of a threshold optimizer.

The block pattern, two orders, small-parameter regimes, signed trace bound and scalar relaxation build on the project's v4 Section 2 and its audit. The transverse estimate with the full center-plane difference and an initial last-column estimate come from v6 Section 8. This construction also uses the primary columns, an improved $4/3$ zero-mode estimate, a joint choice of three regimes for the two parties, and an integrated reserve in the speed bound. All necessary estimates for the present witness are given below. The numerical part uses the knot table in the lower directory, file "witness.json", and the v9 integer verifier in the same directory. Separate checks are described in Section 9.

## 1. Input and notation

Use the order $X,Z,Y$ for Pauli axes, with $e_0,e_1$ the first two coordinate vectors and $e_Y$ the last one. Write

$$
R=1/\sqrt2,\quad c=1-R,\quad H_{jk}=(-1)^{jk},\quad
L=RH,\quad O=L\oplus1.
$$

The target $T$ has zero marginal Bloch vectors and correlation matrix $O$. Each party has four scalar flags $(k,\epsilon)$, a center qubit and four row qubits $(i,j)$, for $i=1,2$ and $j=0,1$. On setting $j$ the flag outputs $\epsilon H_{kj}$. The two qubit observables at angle $a$ are $\cos a\,X\pm\sin a\,Z$. At the center take $a=\pi/4$. For row $i$ use $a_i$ on bit zero and $\pi/2-a_i$ on bit one.

Divide every numerical entry of the following table by $10^{12}$.

| Parameter | Integer | Parameter | Integer |
| --- | ---: | --- | ---: |
| $p$ | 625163760222 | $b$ | 90773451608 |
| $m_1$ | 56987415889 | $m_2$ | 31368582667 |
| $r_1$ | 116951481902 | $r_2$ | 103468229520 |
| $\tan(w_1/2)$ | 87081585776 | $\tan(w_2/2)$ | 207494934578 |
| $\tan(a_1/2)$ | 109147613385 | $\tan(a_2/2)$ | 232281744337 |
| $n_1$ | 53730839439 | $n_2$ | 0 |

Put $m=m_1$, $n=n_1$, $g=mn$, $M=m_1+m_2$, $E=\sum_i m_i r_i$, and $q=1-p-E-M-g$. Divide all masses below by $1+b$. All independently sampled bits and signs are uniform. Place unlike types in both orders with equal probability. A bar on a bit denotes the complementary bit.

- Mass $b$ on the two centers, state $T$.
- Mass $p$ on flags $(k,\epsilon),(j,\epsilon H_{kj})$.
- Mass $q$ on flag $(k,\epsilon)$ and a center qubit with Bloch vector $\epsilon Oe_k$.
- Mass $m_i$ on that flag and a row qubit $(i,j)$ of Bloch vector $\epsilon(H_{kj}\cos w_i\,e_j+H_{k\bar j}\sin w_i\,e_{\bar j})$.
- Mass $m_i r_i$ on the center and row qubit $(i,j)$, state $T$.
- Mass $g$ on the two row qubits $(1,j),(1,k)$ with zero marginal Bloch vectors and correlations
  $H_{jk}e_je_k^{\mathsf T}-H_{\bar j\bar k}e_{\bar j}e_{\bar k}^{\mathsf T}-e_Ye_Y^{\mathsf T}$.

The last four correlation matrices are orthogonal with determinant $-1$, hence represent Bell states. The score is

$$
\beta_{\rm ex}=\frac2{1+b}\left[\sqrt2\,b+p+q+
\sum_i m_i\{\cos(a_i-w_i)+r_i(\cos a_i+\sin a_i)+n_i\cos(2a_i)\}\right].
$$

Direct contraction of the four measurement pairs on the 61 components verifies this score. It remains to bound the maximum extraction overlap. Restrictions of a channel to the individual input blocks are channels, and conversely any list of such channels can be realized after local pinching. The payoff is separately affine, so it suffices to bound extreme channels. For these the qubit normal form of Ruskai, Szarek and Werner (arXiv quant-ph/0101003) gives the linear part $\operatorname{diag}(\sigma,\tau,\sigma\tau)$ in suitable oriented input and output axes, with $1\ge\sigma\ge\tau\ge0$. The translation has length $\sqrt{(1-\sigma^2)(1-\tau^2)}$. The linear part is a mean of proper rotations, since in the two singular frames the diagonal is obtained by taking two independent signs with means $\sigma,\tau$ and their product as the third sign. A flag can output any vector in the unit ball.

## 2. Two orders

Bound $G=(1+b)(4F-2)$ where $F$ is the overlap after the chosen channels. For a two-column array use the half Frobenius inner product and its induced norm. Use the ordinary Euclidean norm for vectors and the full Frobenius norm for three-column matrices. In order $A$ use Alice's center and rows and Bob's flags. In order $B$ interchange parties. Average over orders. Denote the current center channel by $(d_c,M_c)$, and set

$$
U=u^2=1-|d_c|,\qquad
\delta=2U+U^2-\|M_c\|_F^2\ge0.
$$

Indeed $\sigma^2+\tau^2\le2(1-\sqrt{(1-\sigma^2)(1-\tau^2)})$ and $\sigma\tau\le U$. The sum of squares of any two center columns is at most $2U$.

Write the two flag outputs for bit $k$ as $b_k\pm v_k$. Set $V=(v_0,v_1)$, $x=\|V\|$, $G_x=\sqrt{1-x^2}$ and $J=OVL/x$. For $x=0$ take any $J$ of norm one. The unit-ball constraints imply $|(b_0+b_1)/2|\le G_x$. Write $P=OM_{\rm opp}O$ for the opposite center in the current coordinates. For the linear part $N_j$ of a row channel write

$$
S_j=N_je_j,\quad T_j=N_je_{\bar j},\quad Y_j=N_je_Y.
$$

Store $S_j$ in slot $j$ of $S$ and $T_j$ in slot $\bar j$ of $T'$. For each such channel set

$$
t=\max(\tau,|T_j|),\qquad s=\sqrt{\sigma^2+\tau^2-t^2},\qquad
L_s=s^2-|S_j|^2,\quad L_t=t^2-|T_j|^2 .
$$

Then $s,t\le\sigma$, $s\ge |S_j|$ by the two-column singular-value bound, and $st\ge\sigma\tau$. The translation length is at most $\sqrt{(1-s^2)(1-t^2)}$. Also $|Y_j|^2=(\sigma\tau)^2+L_s+L_t$. With $C_i=R\cos w_i$, $D_i=R\sin w_i$ the following bounds apply.

**Flags and qubits.** The flag-center term is at most $q[(1-U)G_x-1+x\langle J,M_c\rangle]$, using the two planar columns of $M_c$. The flag-row term for row $i$ is at most

$$
m_i\left[G_x\mathbb E_j\sqrt{(1-s^2)(1-t^2)}-1+
x\langle J,C_i S+D_iT'\rangle\right].
$$

The center-row term is at most $m_i r_i\mathbb E_j[\langle N_j,P\rangle_F-U_{\rm opp}]$ by bounding the product of translations by $|d_{\rm opp}|$.

**Center pair and flag pairs.** Their sum is bounded by the order average of $2bU^2-pcx^2$ less

$$
\frac p2\{R(\Delta x)^2+(\Delta G_x)^2+R x_Ax_B\|\Delta J\|^2\}
+\frac b2\{\|\Delta M_c\|_F^2+\delta_A+\delta_B\}.
$$

In a difference use common frames. On side $B$ transform two-column arrays by $O(\cdot)L$, vectors by $O$ and full matrices by $O(\cdot)O$. The symbol $\Delta$ is the full difference $A-B$. The formulas follow by averaging the signs and using $2\langle u,v\rangle=|u|^2+|v|^2-|u-v|^2$. In particular the contrast term of the flag pair is $pRx_Ax_B\langle J_A,J_B\rangle$ in the common frame.

**Joint first-row term.** Its upper bound in the common frame is

$$
-g\,\mathbb E_{i,j}[cs^2+(1+R)t^2+(1+R)L_s+cL_t]
+\frac g2\{R\|\Delta T'\|^2+\mathbb E_{j,k}|Y_{Aj}-Y_{Bk}|^2\}. \tag{1}
$$

Here $i$ indexes the order, while $j,k$ are bits. The linear part per unit mass is
$R\langle S_A,S_B\rangle-R\langle T'_A,T'_B\rangle-\mathbb E_{j,k}Y_{Aj}\cdot Y_{Bk}$. Add the dot product of mean translations and subtract one. Bound the primary columns and translations by mean squares and expand the two negative products exactly. For example, the translation square equals $1-s^2-t^2+(\sigma\tau)^2$, which cancels the last-column singular-value term.

## 3. Small and mixed cases

Set $x_0=.474$, $u_0=.852$, $d=.456$. Call an order small if $x\le x_0$ or $u\le u_0$. If either order is small, replace (1) in both orders by the coarse bound $gR\mathbb E(s^2+t^2)$. This follows by mean-square bounds on all three column products and the translations, with $\sigma\tau\le st$ and $2s^2t^2\le s^2+t^2$. The nuclear norm of $N_j$ is at most $S_*=s+t+st$. With $v=\min(1,\sqrt{2U_{\rm opp}})$ we have

$$
\langle N_j,P\rangle_F\le vS_*\le d v^2+G_d(S_*),\quad
G_d(z)=z-d+[2d-z]_+^2/(4d),\qquad v^2\le3U_{\rm opp}-2U_{\rm opp}^2,
$$

where $[r]_+=\max(0,r)$. Move terms depending only on the opposite center to the other order. The resulting center terms are $L_0 U-B_0U(1-U)$, where $L_0=2b+(d-1)E$ and $B_0=2(b-dE)$. For every row,
$G_d(S_*)\le(1+1/d)(s^2+t^2)/2$, by $vst\le(s^2+t^2)/2$ and square completion in $v$.

Set

$$
a_i'=(1-r_i-r_i/d)/2-Rn_i,\quad
A=pc-\sum_i m_i/(8a_i'),\quad
A'=pc+M/2-\sum_i m_i/(8a_i'-2x_0^2).
$$

For $u\le u_0$ use $\langle J,M_c\rangle\le u$ and
$\|C_i S+D_i T'\|\le R\sqrt{\mathbb E_j(s^2+t^2)}$. Complete squares in the row variables to get

$$
-[A+q(1-U)/2]x^2+qux-[q-L_0+B_0(1-U)]u^2 .
$$

For $u>u_0$, $x\le x_0$ bound the center inner product by one. The maximum over $U$ is at one by convexity and $L_0+B_0u_0^2>q$. Using
$G_x\sqrt{(1-s^2)(1-t^2)}\le(1-x^2/2)(1-(s^2+t^2)/2)$ gives
$L_0+q(x-1)-A'x^2$. In both cases the result is bounded above by $-\gamma x^2$, with $T_0=1-u_0^2$ and

$$
\gamma=\min\{A+qT_0/2-q^2/[4(q-L_0+B_0T_0)],\
 A'+[q(1-x_0)-L_0]/x_0^2\}>.0369835.
$$

Here $2(q-L_0)>qx_0$. In the mixed case the other order has $x>x_0$ and $u>u_0$. Use $U=1$ there by $L_0-B_0+2B_0u_0^2>qG_{x_0}$. Its remaining test is in Section 8. Minimizing $\gamma x_{\rm small}^2+pR(x_{\rm small}-x)^2$ gives a credit of $\gamma pRx^2/(pR+\gamma)$ before division by two.

## 4. Two large orders and an angular cut

In the rest of the two-large-order argument $i=A,B$ indexes the order. Focus on the first row and abbreviate $r=r_1$, $C=C_1$, $D=D_1$. In the common frame $P_i$ is the opposite center and $P_{\bar i}$ the current one. Use an overline for the half-sum of two quantities and $\partial$ for the half-difference. Set

$$
\epsilon_Y=.043,\quad \epsilon_T=.037,\quad \mu=2n(1+\epsilon_Y),\quad
A_T=2nR(1+\epsilon_T),\quad C_Y=g(1+1/\epsilon_Y).
$$

The rows $(x,s_{01},s_{02},t_{01},t_{02},H_1,H_2)$ in the witness grid are divided by $10^{12}$. First define $\hat s,\hat t$ at knots. Up to $.848$ use $s_{01},t_{01}$, adding $.31(.6-x)_+/.126$ to the first coordinate. From $.848$ to $.952$ move from the pair at $.848$ towards $(1,1)$ by the fraction $z(1+.026(1-z)^4+.15z(1-z))$, where $z=(x-.848)/.104$. After this take $(1,1)$. Interpolate each column linearly between knots, then set $h=\hat s\hat t$.

In the last-column part of (1) split off the reference $h_iP_i e_Y$ by Young's inequality. This gives
$(m\mu/4)\mathbb E_{jk}|e_{Aj}-e_{Bk}|^2$ with $e_{ij}=Y_{ij}-h_iP_i e_Y$, plus $C_Y/2$ times the squared reference difference. For $\xi,\zeta\in[0,1]$ and vectors $p_1,p_2$ in the unit ball,

$$
|\xi p_1-\zeta p_2|^2\le
(\xi-\zeta)^2+|p_1-p_2|^2+
\tfrac14(2-|p_1|^2-|p_2|^2).
$$

Expand the square and use $\zeta(\xi-\zeta)\le1/4$ and the exchanged bound. In the transverse part write $E_i'=T'_i-\hat t_i P_i$ on the planar columns. Split off only $(\partial\hat t)\bar P$ from $\partial T'$ by Young's inequality. This leaves $m A_T\|\partial E'+\overline{\hat t}\partial P\|^2$ and a scalar cost. Together the scalar costs of the reference differences equal $g\|\Delta B\|^2/2$ with

$$
B(x)=(\sqrt{R(1+1/\epsilon_T)}\,\hat t,\ \sqrt{1+1/\epsilon_Y}\,h).
$$

Put $\psi(x)=(-G_x+.395x)/\sqrt{1.2209}$. Since $.395^2<.2209R$, we have $(\Delta\psi)^2\le(\Delta G_x)^2+R(\Delta x)^2$. For every grid cell $I=[l,v]$ compute

$$
L_I=\frac{1.2209}{(l/G_l+.395)^2}\left[
 R(1+1/\epsilon_T)\hat t'^2+
 (1+1/\epsilon_Y)\max_{x\in I}|h'(x)|^2\right].
$$

The derivative $h'$ is affine on the cell, so its endpoints suffice. We have $p-g\max_I L_I>.02362$ by the numerical checks.

**Integrated reserve.** Consider $x\le a_0<b_0\le y$ with $(a_0,b_0)$ equal to $(.904,.916)$ or $(.932,.940)$. For $I=[l,v]$ containing $x$ with $v\le a_0$, put

$$
\mathcal R=\sum_{J=[d,e]\subseteq[v,b_0]}
   (1-\sqrt{g L_J/p})(\psi(e)-\psi(d)).
$$

Integrating the derivative bound gives
$\sqrt{g/p}\|B(y)-B(x)\|\le\psi(y)-\psi(x)-\mathcal R$. Hence the remaining flag deduction after the scalar cost is at least

$$
\frac p2\mathcal R[2(\psi(b_0)-\psi(v))-\mathcal R]
\ \ge\ \frac{m\nu_*}2 (1-h(x))^2. \tag{2}
$$

Use $\nu_*=\mu(.088)(7/3)$ in the first cut and $\mu(.149)(8/3)$ in the second. Verify the last inequality cell by cell, using the product of the separate minima to lower bound $h$. The smallest margins before division by two exceed $.0001074$ and $.0001538$, respectively. The factor $1/2$ accounts for paying only one of the two orders. The two cuts are never used together.

## 5. Two reflection modes for the last column

In each order, only in the squared-error bound, replace $P_i e_Y$ by a random $r_i'$ drawn from an orthogonal frame with the given mean operator. Use independent draws across the orders. Before passing to the common frame choose a proper rotation $Q_i$ with mean $OM_{\rm opp}O$ as in Section 1. In the common frame let $R_i$ be $Q_i$ in order $A$ and $OQ_i$ in order $B$. Thus the frame vectors $R_i e_j,R_i e_Y=r_i'$ preserve the scalar products with the corresponding physical columns, and $\mathbb E r_i'=P_i e_Y$. Jensen's inequality allows this upper bound. Set

$$
e_{ij}=Y_{ij}-h_i r_i',\quad f_i=\mathbb E_j e_{ij},\quad
w_{ij}=e_{ij}\cdot r_i',\quad u_{ij}=e_{ij}-w_{ij}r_i'.
$$

For each choice of frames,

$$
\tfrac14\mathbb E_{jk}|e_{Aj}-e_{Bk}|^2
=\mathbb E_{ij}|e_{ij}|^2-|\bar f|^2
-\tfrac12\mathbb E_i\operatorname{Var}_j(e_{ij}). \tag{3}
$$

This separates the zero mode and the mode changing sign between reflected labels.

For $0<\theta<1/4$ let $\lambda(\theta)=\theta(1+1/(1-4\theta))$. For two real numbers,
$\theta(a^2+b^2)\le(a-b)^2/4+\lambda(\theta)a^2$ by completing the square in $b$. On each transverse axis of the frame take $a$ to be the component at the matching bit. Then

$$
\theta\mathbb E_j |u_{ij}|^2\le
 \tfrac12\operatorname{Var}_j(u_{ij})
 +\lambda(\theta)\mathbb E_j(Y_{ij}\cdot R_i e_j)^2.
$$

The norm of $N_j$ restricted to the plane $e_j,e_Y$ is at most $s$. For $t=\tau$ this follows from $s=\sigma$. Otherwise the sum of squares of the two singular values of this restriction is $s^2+\sigma^2\tau^2$, and the smaller singular value is at least $\sigma\tau$. Therefore

$$
(Y_{ij}\cdot R_i e_j)^2
 \le s^2-(S_{ij}\cdot R_i e_j)^2
 \le 2(s-S_{ij}\cdot R_i e_j).
$$

Averaging the right side gives $2(s-z_S)$, where $z_S,z_T,z_Y$ denote the corresponding column inner products of $N_j$ and $OM_{\rm opp}O$ in local order.

For the longitudinal components and any $A>2$,

$$
\tfrac12(a^2+b^2)\le A[(a+b)/2]^2+
 \tfrac{D_A}2(a_+^2+b_+^2),\qquad D_A=2(A-1)/(A-2).
$$

For opposite signs the determinant of the residual form vanishes, since $(A-2)(A-2+2D_A)=A^2$. For equal signs the mean term suffices. Apply this inequality to $a=\mathbb E_j w_{Aj}, b=\mathbb E_k w_{Bk}$ and use convexity of the squared positive part.

**Zero mode.** Let $d_r=|\partial r'|$ and $y_i=\mathbb E_j Y_{ij}$. By $\partial r'\perp\bar r'$ and $|\partial y|\le1$,

$$
\bar w=\bar f\cdot\bar r'+\partial y\cdot\partial r'
              -\bar h|\partial r'|^2,\qquad
|\bar w|^2\le \tfrac43(|\bar f|^2+|\Delta r'|^2),
$$

where $\bar w$ averages over both bits and orders. Indeed the Cauchy factor is $1-d_r^2+(1+d_r)^2/4=4/3-3(d_r-1/3)^2/4$.

Choose parameters according to $x_{\max}=\max(x_A,x_B)$.

| Range | $\theta_*$ | $A$ | $D_A$ | Cut on the smaller contrast |
| --- | ---: | ---: | ---: | --- |
| $x_{\max}\le .916$ | .027 | 10 | $9/4$ | none |
| $.916<x_{\max}\le .940$ | .088 | 8 | $7/3$ | $x<.904$ |
| $.940<x_{\max}$ | .149 | 5 | $8/3$ | $x<.932$ |

For the longitudinal part always use $\theta_*$ in both orders. Since $\frac43 A\theta_*\le20(.149)/3<1$, the zero mode in (3) covers the payment on $|\bar f|^2$. The variance term covers both the transverse bound and the longitudinal within-bit variance, the latter with multiplier $\theta_*<1/2$. The extra payment on $|\Delta r'|^2$ after frame averaging is at most

$$
H_c\left(|\Delta(M_c e_Y)|^2+\sum_i(1-|M_{c,i}e_Y|^2)\right),\qquad
 H_c=m\mu\,20(.149)/3 .
$$

Independence of the two frame draws is used here. Together with Section 4 this is covered by the center deductions and the secant to $U=1$ for $2bU^2-EU+q(1-U)G_x$. To see this, $1-|M_c e_Y|^2\le1-U^2+\delta$ by the two-column bound. The coefficient required on the last-column squared difference is $C_Y/2+H_c$ against $b/2$. For missing squared lengths the coefficient is $C_Y/8+H_c$ per order before averaging. Bound $1-U^2\le2(1-U)$, and use $U\ge u_0^2$ and $G_x\le G_{x_0}$ in the secant. The following verified conditions suffice:

$$
b>C_Y+2H_c,\qquad
2b(1+u_0^2)-E-qG_{x_0}>C_Y/2+4H_c .
$$

The second margin exceeds $.00007738$.

In an ordinary order use $\theta=\theta_*$, $\nu=\mu\theta_* D_A$. If the order falls under the cut in the last column, then $w_{ij}\le 1-h_i$ and (2) already covers the entire positive-part cost. Use $\nu=0,\ \theta=.058$ for this order. Since $.058\le\theta_*$ one can weaken the deduction on $w_{ij}^2$ to $.058$ and use $.058$ in the transverse bound in this order. The other order is unchanged.

After averaging the frames and dividing by $m$, the resulting addition to the order-and-bit average is

$$
\rho(|Y|^2+h^2-2h z_Y)+2\Lambda(s-z_S)
 +\nu\{(st-h)_+^2+(1-h)(L_s+L_t)\}, \tag{4}
$$

where $\rho=\mu(1-\theta)$ and $\Lambda=\mu\lambda(\theta)$. For the last term use $|Y|^2\le(st)^2+L_s+L_t$ and the derivative bound $1-h$ for $(\sqrt z-h)_+^2$ on the unit interval. Cap the upper argument at one first if necessary.

## 6. Transfers of the primary and secondary columns

Allocate $q_s=q_b=.040$ and $q_t=.128$. Here $q_b$ is part of the coefficient $b$ on the center-plane difference, while $q_s,q_t$ are parts of $q$. Keep $q'=q-q_s-q_t>M$ for Section 7 and $b-q_b$ on the planar center difference. In each order,

$$
x\langle J,P_{\bar i}\rangle
=x-\frac x2(\|J-P_{\bar i}\|^2+1-\|P_{\bar i}\|^2).
$$

In this section $P_i$ denotes the two planar columns of the opposite center in the common frame. For an array $Z$ and reference value $z_*\in[0,1]$ use

$$
\langle J,Z\rangle=\langle P_i,Z\rangle+
 \langle J-P_i,Z-z_*P_i\rangle+z_*\langle J-P_i,P_i\rangle .
$$

The last term is at most $(1-\|P_i\|^2)/2$. For the transfers $m x\alpha$ with $Z=S$ and $mx\ell$ with $Z=T'$ use $\alpha=.105,\ \ell=.122225$. The missing-norm terms are covered in the opposite orders since $q_sx_0>m\alpha$ and $q_tx_0>m\ell$.

**Primary column.** Use $s_*=s_{01}$ for $x<.84$ and $s_*=\hat s$ for $x\ge.84$. Write $J-P_i=(J-P_{\bar i})+(P_{\bar i}-P_i)$. After completing two squares, the cost per unit $m$ is at most

$$
m\alpha^2\left(\frac{x}{2q_s}+\frac{x^2}{4q_b}\right)
                 \|S-s_*P_i\|^2
 \le \mu_s x\|S-s_*P_i\|^2,\qquad
 \mu_s=.01178038. \tag{5}
$$

The deductions are $q_s x\|J-P_{\bar i}\|^2/2$ and $q_b\|P_{\bar i}-P_i\|^2$ in the order average. This explains the first power of $x$ in the first term of (5). The term $x\alpha z_S$ covers part of the primary-mode cost in (4).

**Secondary column.** Use $t_*=\hat t$. Put
$D_e=\partial E', E_e=\overline{E'}, u'=\partial P,\ v=\partial J,\ f=\bar J-\bar P$.
Here $f$ denotes a planar array, separate from Section 5. The average cross term in the transfer equals

$$
m\ell\{\langle v-u',\bar xD_e+(\partial x)E_e\rangle+
       \langle f,\bar xE_e+(\partial x)D_e\rangle\}.
$$

Apply the deductions $4(b-q_b)\|u'\|^2$, $2pRx_Ax_B\|v\|^2$ and $q_t x_Ax_B\|f\|^2/(2\bar x)$. The last is obtained by minimizing
$q_t[x_A\|f+(v+u')\|^2+x_B\|f-(v+u')\|^2]/4$
over $v+u'$. First combine the $u'$ term with the square left from Section 4. The resulting coefficient $2A_T\overline{\hat t}-\ell\bar x$ has modulus at most $a=.04125$ on all knots and between them.

For $P_*=\|D_e\|,\ Q_*=\|E_e\|,\ d_x=(1-x_0)/2,\ J_*=1+d_x^2/x_0$ the three square completions after division by $m$ give

$$
\begin{aligned}
 A_TP_*^2&+\frac{m(aP_*+\ell d_x Q_*)^2}{4(4(b-q_b)-mA_T)}
 +\frac{m\ell^2(\sqrt{J_*}P_*+\sqrt{J_*-1}Q_*)^2}{8pR}\\
 &+\frac{m\ell^2}{2q_t x_0}
 \left(\frac{1+x_0}{2}d_x^2P_*^2+2d_x P_*Q_*+Q_*^2\right)
 \le\mu_T(P_*^2+Q_*^2),\qquad \mu_T=A_T+.00094.
\end{aligned}
$$

Here $\bar x^2/(x_Ax_B)\le J_*$, $\bar x/(x_Ax_B)\le1/x_0$ and
$\bar x(\partial x)^2/(x_Ax_B)\le (1+x_0)d_x^2/(2x_0)$. The last bound follows from monotonicity of $(x-y)^2(1/x+1/y)$ for $x\ge y$ as $x$ increases and $y$ decreases. The difference matrix has determinant greater than $9.23\cdot10^{-6}$ and two positive diagonals. A separate check verifies positivity of the product of the comparison matrix with $(1,.04)^{\mathsf T}$. Finally $P_*^2+Q_*^2$ is the average of $\|E_i'\|^2$.

## 7. Signed trace and residual terms

Define

$$
A'=r-2\Lambda+\alpha x-2\mu_s x s_*,\quad
B'=r+\ell x-2\mu_T\hat t,\quad
C'=r-2\rho h,\quad
P_0=\rho+\nu(1-h).
$$

On all required intervals we check $A',B'\ge |C'|$ and $\rho+C'\ge0$. The numbers $A',B',C'$ are the coefficients of $z_S,z_T,z_Y$ from the center-row term, the transferred flag terms, (4), (5) and the secondary estimate. Use

$$
z_S+z_T+z_Y\le s+t+st,\qquad
z_S+z_T-z_Y\le\sigma+\tau-\sigma\tau
             \le s+t-st+st(st-\sigma\tau).
$$

The first estimate is the nuclear norm bound. In the second, the comparison rotation has its third column reversed. In oriented singular frames an orthogonal matrix of determinant $-1$ has trace at most one, so the loss is at least $2\sigma\tau$. For the last step the difference from $s+t-st$ equals
$(st-\sigma\tau)(1-2/(s+t+\sigma+\tau))$.
The factor in parentheses is at most $st$, since $\sigma+\tau\le s+t\le1+st$. A zero denominator is immediate. Multiply the appropriate bound by $|C'|$ and use $z_S\le a_s=|S_j|,\ z_T\le a_t=|T_j|$ on the remainder. For $C'<0$ the extra term is absorbed by $\rho((st)^2-(\sigma\tau)^2)$. In (5) we have dropped the additional nonpositive term $-\mu_s x L_s$.

For the remaining flag terms of the first row put $C_0=C-\alpha,\ D_0=D-\ell$. For the second row leave the original $C_i,D_i$. Allocate $q'm_i/M$ of the remaining center contrast to each row. Let $y=x|J_j|,\ z=x|J_{\bar j}|$, so $(y^2+z^2)/2=x^2$. Subtract the zero-mean term $(C_0s_*-D_0t_*)(y-z)/2$. The Cauchy bound is

$$
\tfrac12(y+z)A_1+\tfrac12(y-z)A_2\le x A_1+
                      \frac{xM}{2q'}A_2^2,\quad
 A_1=q'/M+C_0a_s+D_0a_t,\quad
 A_2=C_0(a_s-s_*)-D_0(a_t-t_*).
$$

Indeed $A_1\ge q'/M>0$. Since $|A_2|\le C_0+D_0\le1$, replacing $a_s,a_t$ by $s,t$ increases the right-hand side by at least
$x(1-M/q')[C_0(s-a_s)+D_0(t-a_t)]$ by the partial derivatives. This increase can pay for lost column lengths. In the first row test

$$
\begin{aligned}
 U_s&=x(1-M/q')C_0+A'-|C'|-2(P_0-(1+R)n)\ge0,\\
 U_t&=x(1-M/q')D_0+B'-|C'|-2(P_0-\mu_T-cn).
\end{aligned}
$$

The signs come from the remaining losses in (1). When a loss coefficient is positive use $L_s\le2(s-a_s)$ and $L_t\le2(t-a_t)$, and when it is negative the corresponding loss contribution can be dropped. For $x<.84$ we also check $U_t\ge0$. For $x\ge.84$ add $\omega(2-s^2-t^2)$ where $\omega=[-U_t/2]_+$. Indeed, the part of $U_t$ before the last subtraction is nonnegative, and
$L_t\le L_t+L_s=|Y_j|^2-\sigma^2\tau^2\le2-s^2-t^2$.

## 8. Scalar comparisons on the closed intervals

After these estimates we require strict negativity for $x\in[x_0,1]$ and independent $s,t\in[0,1]$ in the two rows. The row indices on $s,t$ are suppressed. The base expression is

$$
2b-pcx^2+q(x-1)+\sum_i m_i
 \left[x(C_i s+D_i t)+r_i(s+t+st-1)-1
 -n_i(cs^2+(1+R)t^2)+G_x\sqrt{(1-s^2)(1-t^2)}\right].
$$

Add $xM[C_0(s-s_*)-D_0(t-t_*)]^2/(2q')$ to each row before multiplication by $m_i$. In the second row use $s_{02},t_{02}$ and the original $C_2,D_2$.

**Two large orders.** Add to the first row

$$
\mu_s x(s-s_*)^2+\mu_T(t-\hat t)^2+
 \rho(st-h)^2+\nu(st-h)_+^2+\omega(2-s^2-t^2).
$$

Below $.894$ replace the squared positive part by $(st-h)^2$, from $.894$ onward by $(1-h)^2$. The four tests in the table suffice, including the cut payment from (2). The applicable test in each order follows from Section 5.

| Interval for $x$ | $\theta$ | $\nu/\mu$ |
| --- | ---: | ---: |
| $[.474,.916]$ | .027 | $.027\cdot9/4$ |
| $[.904,.940]$ | .088 | $.088\cdot7/3$ |
| $[.932,1]$ | .149 | $.149\cdot8/3$ |
| $[.474,.932]$ | .058 | 0 |

**Mixed case.** Use $q'=q$, the original $C_i,D_i$ and $s_{0i},t_{0i}$ in both rows. Instead of the additional first-row squares, add $r_i[2d-S_*]_+^2/(4d)$ to each row, and add
$[g(2+2R)-\gamma pR x^2/(pR+\gamma)]_+$
to the full expression. Here $g(2+2R)$ bounds the full cost of replacing the negative part of the joint term by the coarse estimate of Section 3.

**Eliminating the radical.** Use the upper bound
$[H_i(1-s^2)+K_i(1-t^2)]/2$
for the square root times $G_x$, where $H_i$ comes from the table and
$K_i=\max\{(1-x^2)/H_i,D_i x+2(r_i-(1+R)n_i)\}$. The exception is the first row with two large orders and $x\ge.84$, where we retain the exact radical.

The negative Hessian of the quadratic part in $s,t$ including the contrast cost is

$$
\begin{pmatrix}H_i+2cn_i&-r_i\\-r_i&K_i+2(1+R)n_i\end{pmatrix}
 -\frac{xM}{q'}\binom{C_0}{-D_0}(C_0,-D_0).
$$

Expand around $(s_{0i},t_{0i})$. For the mixed case subtract $r_i/d$ from both diagonal entries and add $r_i[2d-s_{0i}-t_{0i}]_+$ to the value. Indeed $S_*\ge s+t$, and $[2d-z]_+^2$ on $z\ge0$ has Lipschitz constant $4d$. Increasing $s+t$ by $[2d-s_{0i}-t_{0i}]_+$ bounds the shifted square above by $2((s-s_{0i})^2+(t-t_{0i})^2)$.

With two large orders below $.84$, set $K=\rho+\nu$ in the first row. Below $.6$ add $6K(\hat s-s_{01})^2 t_{01}^2$ to the value and then multiply $K$ by $6/5$ by Young's inequality. Use
$|st-s_{01}t_{01}|\le t_{01}|s-s_{01}|+|t-t_{01}|$.
Subtract $2\mu_s x+2Kt_{01}^2$ and $2\mu_T+2K$ from the two diagonal entries, respectively. Add $2Kt_{01}$ to the modulus of the off-diagonal entry. For lower bounds $a,d'$ on the two diagonal entries and an upper bound $v$ on the modulus of the off-diagonal, check $a,d',ad'-v^2>0$. With coordinatewise gradient magnitude bounds $g_s,g_t$, completing the squares gives an increase of at most

$$
(d'g_s^2+2vg_sg_t+ag_t^2)/(2(ad'-v^2)).
$$

With two large orders and $x\ge.84$ the second-row reference is $(1,1)$. Insert its upper bound and divide by $m_1$. For the first row we need
$Z>G_x\sqrt{(1-s^2)(1-t^2)}$,
where $Z$ is the negative of the entire non-radical expression, with upper constants on the second-row remainder and on $\omega$. The degrees of $Z$ in $x,s,t$ are at most $4,2,2$ since both references are affine on the cell. Check the sign of $Z$ separately from the squared comparison. The subdivisions include all cutoffs. At a shared boundary one can use either adjacent valid estimate.

## 9. Arithmetic and scope of the conclusion

Run the following in the lower directory under Python 3.9 or later with assertions enabled.

    python3 blocks.py
    python3 check.py
    python3 obstruction.py

The first program computes all four correlators and the trial overlap by explicit contraction. The second verifies the unrestricted witness. The third concerns the distinct counterrotation example in Section 1 of the paper. All three use the local interval library "rigorous.py". The unrestricted certificate depends only on the witness file and its proof, with the interval library and the second program. Its argument can be checked as follows.

1. Work with integer endpoints at scale $10^{54}$, rational half-angle substitution and outward square roots. Check the scalar costs, grid ordering, regime boundaries, transfer determinant and both integrated reserves. The verifier uses the conservative value $.0369835$ for $\gamma$.
2. On each cell write $x=x_m+h_x u$ for $-1\le u\le1$. In the entirely quadratic comparisons clear the positive denominator $H_1H_2$, retaining both polynomial choices for each maximum defining $K_i$. The constant coefficient plus the sum of absolute higher coefficients bounds the polynomial from above. Include the interval upper costs from the completed squares.
3. For the radical comparison, each coefficient of $Z$ in the nonnegative monomials $s^i t^j$ is bounded below by the constant and linear terms in $u$ less the absolute higher tail. Bound $\sqrt{1-x^2}$ above by its midpoint tangent $(1-xx_m)/\sqrt{1-x_m^2}$. The resulting comparison for fixed $s,t$ is affine in $u$, so check both endpoints before squaring. At each end verify positivity of the lower side and positivity of its square minus the squared upper radical.
4. For the bivariate positivity tests substitute $U/(U+V)$ in each variable using a separate nonnegative pair and clear denominators. Positive coefficients suffice on the unit square. Subdivide by the two substitutions $(U,V)\mapsto(U,U+2V)$ and $(2U+V,V)$ as needed. The four regimes took 402, 19, 44 and 366 final cells, with maximum cell depth eight and 22,988 homogeneous test nodes.

Earlier versions of the arithmetic independently checked the same analytic reduction using a $10^{-36}$ fixed-point scale with binary subdivision (827 final intervals), and directed decimal arithmetic with ternary subdivision (973 intervals, 159 three-variable tests, 66,276 two-variable calls). The mathematical arguments in Sections 1–8 are shared. The separate calculations check the arithmetic and do not constitute a formal verification of the analytic reduction.

The two-small-order bound in Section 3 is nonpositive. For a mixed pair the small order and the flag-difference cost pay the credit used above. For two large orders the joint choice of Section 5 gives the corresponding scalar estimate for each. Thus $G\le0$ for every list of local channels. Matched pure constant preparations give $F=1/2$, proving the statement for this input. The calculation does not establish optimality of the input among all CHSH realizations.
