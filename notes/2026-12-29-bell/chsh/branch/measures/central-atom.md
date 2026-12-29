# The central atom at the unrestricted threshold

Companion branch for Kirill Romashov, 29 December 2026. ChatGPT generated the derivation and checks. No external review or claim of priority. Model and starting results are those of CHSH-Threshold-v6 and CHSH-Curvature-v8. We use the v6 compact block model, its finite dual theorem, the v6 enclosure and the standard supporting-law extension. We do not assume any equality between slopes or a finite primal support.

## Theorem

Write \(t=2\sqrt2\), \(c=\pi/4\), \(z=\beta^*\), and let \(F\) be the unrestricted guaranteed overlap. For every \(z\le\beta<t\), every minimizing matrix measure in the block model has at the **exact** pair of central labels the block \(m_{cc}T\), where \(T\) is the target Bell projector, and
\[
m_{cc}\ge 1-1.32113(t-\beta)>.00146.
\]
This includes \(\beta=z\) without any assumption on \(F'_+(z)\). This is an assertion about the reduced blocks. Systems discarded in the reduction need not be uniquely determined.

There is also a support statement. In every occupied sector of \(YY\), almost everywhere for the corresponding trace measure, the sector block is proportional to a pure real maximally entangled projector and its conditional CHSH score is at least \(t/4\). On an arm with one central angle this improves to \(.40t\). These statements refer to the diagonal sector compressions. They do not force the original state to lack off-diagonal coherences between two occupied sectors.

The new step uses the factor \(w=|D||D'|\) to estimate the full integral of the least eigenvalue of an extraction generator. A large mass of near-preparation channels is allowed. The previous conditional mass proof in v8 controlled that integral by half the total dual mass and required a lower bound on the supporting slope. The last part below uses the v8 angle replacement with a different polynomial test.

## 1. Normalization of the supporting line

Fix a positive supporting slope \(p\) at \(\beta\). At \(z\) take the slope supplied by the finite dual theorem in v6. Write
\[
Z=\beta-\frac{F(\beta)-1/2}{p},
\qquad R(a,b)=ZI-W(a,b)+\int (K_X(a,b)-I/2)\,d\mu(X)\succeq0 .
\]
Here \(\mu\) has mass \(1/p\), \(K_X\) is spin averaged, and the law is symmetrized by the v6 projection including exchange. Each draw is a pair of legal local channel fields. The product payoff, or its spin average, is bounded by the optimum on the chosen input. Integrating \(R\) gives zero by the supporting inequality, so the score of the input is exactly \(\beta\). Each drawn pair is optimal almost surely, and \(R\) annihilates each occupied density almost everywhere. These assertions also work with the original input because the two effects averaged in a spin average are both legal. For a law after any of the stated symmetries one simply repeats this pairing argument.

Set \(U_0=2.072661312\), \(L_0=2.072612\). Then
\[
L_0<z\le Z<U_0 .
\]
Indeed at \(z\) the supporting line lies below \(1/2\). The v6 affine lower bound has slope \(k_U=.66158060\) and crossing \(U_6=t-2500000/3307903<U_0\). Convexity, equality at \(t\) and that lower bound give \(p\le k_U\). If \(\beta>U_6\), the inequality \(F(\beta)-1/2\ge k_U(\beta-U_6)\) gives \(Z\le U_6\). Otherwise it is immediate.

## 2. A weighted estimate from three test families

All integrals below use the same unnormalized finite law. Use common orthogonal Bloch coordinates on the outputs, absorbing the target reflection on Bob. For one draw write \(D,D'\) for the two central translations, \(u=1-|D|\), \(u'=1-|D'|\). Let \(e,e'\) be the average translations at the two endpoint labels on each side and put \(x^2=1-|e|^2\), \(x'^2=1-|e'|^2\). The endpoint main columns have root mean square length at most \(x\) by the antipodal output inequalities, and similarly on the other side. The law has exchange symmetry. All squared lengths, inner products and norms below are unchanged under the coordinate convention for exchange.

Use the constants
\[
N=1.51153<2(t-Z),\quad d=.29065>4(Z-2),\quad l=.81.
\]
Define
\[
A=\int u,\quad H=\int u(1-u),\quad s=A-N,\quad X=\int x^2 .
\]
For a qubit channel with translation \(D\) the linear part satisfies \(\|M\|_F^2\le2u+u^2\), and the sum of squared lengths on any orthonormal pair of input columns is at most \(2u\). These bounds follow from the extreme-channel normal form and the v6 antipodal and Frobenius bounds. More explicitly, on extreme channels the squared leading singular values sum to at most \(2u\) and their product is at most \(u^2\). For general channels the planar bound follows by convexity and concavity of \(1-|D|\). For the Frobenius bound, \(\sqrt{2u+u^2}\) is increasing and concave on the unit interval, so triangle and Jensen suffice.

**Ideal pair.** The quantity \(4\langle K_X-I/2,T\rangle\) is at most
\[
u^2+u'^2-\tfrac12|D-D'|^2 .
\]
Apply the arithmetic mean inequality to the linear parts and use \(|D|^2+\|M\|_F^2\le1+2u^2\). Testing the residual at the ideal pair yields
\[
H+\tfrac14\int|D-D'|^2\le s. \tag{1}
\]

**Four commuting corners.** Use the uniform marked signs realizing score two on each corner. In the units \(4K-2\), the translation term is \(e\cdot e'-1\), and the four main-column products with CHSH signs average to at most \(xx'/\sqrt2\). This follows from the operator norm \(\sqrt2\) of the two-by-two sign matrix. Hence
\[
(1-1/\sqrt2)X+\tfrac12\int |e-e'|^2\le 4(Z-2),\qquad X<.99233. \tag{2}
\]

**Endpoint against center.** Use the two equiprobable endpoint labels and the marked opposite Bloch directions \((e_X\pm e_Z)/\sqrt2\), with both common signs. These directions are orthogonal, so the same score-two test has translation term \(e\cdot D'-1\) and linear contribution at most \(x\sqrt{u'}\). Completing the square gives
\[
\int \left[\frac{(x-l\sqrt{u'})^2}{2l}+(1-u')-e\cdot D'\right]
\le d+X/(2l)-(1-l/2)A< E:=.00384-.595s . \tag{3}
\]
Thus \(0\le s<.00647\), \(A<1.518\). Also \(A-d\le\sqrt{AX}\), so \(X>(N-d)^2/N>.986\), and (2) gives \(\int|e-e'|^2<.004\). Since \(1-|e|\ge x^2/2\), the second summand of (3) implies
\[
\int(1-u')x^2\le2E,\qquad
\tfrac12\int w |D'-e|^2\le E+H/2\le.00384,\qquad
w=(1-u)(1-u').
\tag{4}
\]
For the middle inequality use \(|D'-e|^2\le2[(1-u')-e\cdot D']+u'^2\) and \(wu'^2\le u'(1-u')\). Finally
\[
\int(1-w)= A+H+\tfrac12\int (u-u')^2\le A+2s. \tag{5}
\]
This follows from (1) and the reverse triangle inequality. These bounds do not involve \(\int1\).

## 3. Control at an arbitrary opposite label

Fix any Bob label \(b\) and denote its translation and linear part by \(v,B\). Against each Alice endpoint use the uniformly marked input pair giving score two. Bob's directions are \((\cos b,\pm\sin b,0)\) in the planar convention. Each is a unit vector, and no orthogonality is needed. The average deficit \(2-4K_X\) on this probe is nonnegative for each draw because every block is a mixture of product states. Its integral is at most \(d\). Its linear term has modulus at most \(x\sqrt{1-|v|^2}\) by the antipodal output inequality. Since \(0\le w\le1\), (4) gives
\[
V_b=\int w(1-e\cdot v)
\le d+\sqrt{2E\int w(1-|v|^2)}
\le d+2\sqrt{E V_b},
\quad V_b\le(\sqrt E+\sqrt{E+d})^2=V<.366. \tag{6}
\]
The same argument works on the other side. The crucial point is that the weight is applied only after using nonnegativity on the separable probe.

For any pair set \(q_{ab}=\int\lambda_{\max}(2I-4K_X(a,b))\). The integrand is at most two because \(K_X\succeq0\). With translations \(v_a,v_b\) and matrices \(M_a,M_b\), it is also at most
\[
1-v_a\cdot v_b+\|M_a\|_F\|M_b\|_F
\]
by contraction of every two-qubit correlation matrix. Apply the first bound with weight \(1-w\) and the second with weight \(w\).

**One central angle.** In the weighted Hilbert space, append a coordinate to \(v\) to make \(\widehat v=(v,\sqrt{1-|v|^2})\) a unit vector. All other vectors acquire a zero last coordinate. Then
\[
\begin{aligned}
\int w(1-D\cdot v)&=\tfrac12\int w(1-|D|^2)+\tfrac12\int w|D-\widehat v|^2\\
&\le H+\left(\sqrt V+\sqrt{.00384}+\sqrt{2(s-H)}\right)^2 .
\end{aligned}
\]
Use the path from \(\widehat v\) to \(e\), then \(D'\), then \(D\), with (6), (4), (1). For the linear contribution, \(\int w\|M_c\|_F^2\le3H\) and \(\int w\|B\|_F^2\le3\int w(1-|v|^2)\le6V\). Putting \(P=(\sqrt V+\sqrt{.00384})^2\), and combining the two square roots by Cauchy, gives
\[
q_{cb}\le2A+6s+P+\sqrt{(8P+18V)s}<3.737. \tag{7}
\]
For \(s\le.005\) use \(V<.366, P<.445\), and otherwise \(V<.325, P<.400\). In particular
\[
R(c,b)\succeq .40t I-W(c,b).
\tag{8}
\]

**Two arbitrary angles.** On each side define \(r_i=\int w(1-|v_i|)\le V\), \(t_i=\int w(1-|v_i|^2)\ge r_i\), and let bars mean the two-side arithmetic mean. Then \(\int w\|M_i\|_F^2\le4r_i-t_i\) and, using the opposite endpoint mean, \(\int w|v_i-e_{\rm opp}|^2\le2V-t_i\). The path through both endpoint means and (2) give
\[
\begin{aligned}
q_{ab}&\le2(A+2s)+4\bar r+\tfrac12(2\sqrt{2V-\bar t}+\sqrt{.004})^2\\
&\le3.062+6V+.002+2\sqrt{.008V}<5.37 .
\end{aligned}
\]
Thus \(R(a,b)\succeq .25t I-W(a,b)\) everywhere. The sector compressions of \(W\) are real traceless two-by-two matrices. The residual is real and commutes with \(YY\) by symmetrization. Its restriction to a sector cannot have a two-dimensional kernel, since \(W\) has a nonpositive eigenvalue there. A real line in either \(YY\) sector is maximally entangled, because its real coefficient matrix is a scalar times an orthogonal matrix. This proves the claimed support statement. At the central pair the unique positive score line is \(T\). The symmetry exchanging the two planar axes at a central label makes \(R\) diagonal along that line. Therefore any mass there is entirely on \(T\).

## 4. A mass certificate

For clarity denote \(W/t\) by \(U\). Fold angles to the first quadrant as in v6 §9 and v8 §1. In the folded coordinates write \(x=c-a\), \(y=c-b\), \(v=2.4142\tan(x/2)\), \(w=2.4142\tan(y/2)\). Here \(v,w\) are scalar coordinates unrelated to the preceding vectors and weights, with \(0\le v,w\le1\). In the sector \(YY=\ell I\) use the anticommuting reflections \(P_0=(XX+ZX)/\sqrt2\), \(Q_0=(XX-ZX)/\sqrt2\). Then
\[
U=\cos x\,A P_0+\sin x\, B Q_0,
\quad
(A,B)=
\begin{cases}(\cos y,\sin y),&\ell=1,\\(\sin y,\cos y),&\ell=-1.
\end{cases}
\]
Exchange of parties exchanges \(P_0,Q_0\) only in the negative sector. Reflection at a central row interchanges \(XX\) and \(ZX\). It preserves the sector and leaves the center residual diagonal in \(P_0\). By (8) and positivity that residual divided by \(t\) dominates
\[
J_x=m_+(I+P_0)/2+m_-(I-P_0)/2,\quad m_-=.4+A ,
\]
where \(m_+=.4-A\) for \(\ell=-1,w\le.503\), and zero otherwise. The cutoff ensures \(m_+\ge0\).

At almost every noncentral row, replacing Alice's response by the same draw's center response cannot improve the mean optimal overlap. This is a legitimate replacement on any Borel set of rows. The conditional score derivative in the angle vanishes because any local angle change pulls every extraction test back to a test on the old state. At a commuting endpoint one can use signed angles with a local Pauli change. Hence with \(\mathbb E_x\) denoting the conditional trace pairing,
\[
\mathbb E_x J_x\le \mathbb E_x R(c,b)/t
\le\mathbb E_x[U(a,b)-U(c,b)]
=(1-\cos x)\mathbb E_x U .
\tag{9}
\]
The argument is made on original labels before folding. In particular no channel needs the opposite label. This is the v8 replacement argument with the estimate (8) in place of its slope condition.

Use the degree-five Bernstein controls, divided by \(10^5\),
\[
\begin{aligned}
\alpha&=(234833,159811,78606,21887,-111312,-1572),\\
r&=(132148,46218,29925,0,0,0).
\end{aligned}
\]
For \(x>0\) let
\[
B_x=\alpha(v)\cot x\,\partial_x U+r(v)(U-J_x/(1-\cos x)),\qquad B_x=0\quad(x=0).
\]
Define \(B_y\) by exchange. Then \(\langle B_x+B_y,\rho\rangle\ge0\). For integrability the positive term in (9) divided by \(1-\cos x\) is integrable. In each sector \(|\langle Q_0\rangle|^2\le2(1-\langle P_0\rangle)\) and \(m_-\ge.4\), so Cauchy controls the derivative term. This justifies taking the limit from strips away from the center.

Let \(K_f\) be the product effect obtained by dephasing with diagonal \((1,f(v),f(v))\) in the main, secondary and last-axis order, with
\[
f(v)=1-\frac{(1-s_v)^4}{(1+s_v^2)^2},\qquad s_v=\frac{1-v}{1+.1716v}.
\]
This is a channel with identity at the center. In the order \((I,P_0,Q_0)\) the effect has coefficients
\[
\left(\frac{1+\ell f(v) f(w)}4,\,
\frac{(1+f(v))(1+\ell f(w))}8,\,
\frac{(1-f(v))(1-\ell f(w))}8\right).
\]
Set \(L=.732778,\lambda=3.82874,\delta=.0015\). On every pair except \((c,c)\) there is the pointwise certificate
\[
11(LI-U)+\lambda(K_f-I/2)-B_x-B_y\succeq\delta I.
\tag{10}
\]
The file `check.py` proves (10) with exact integers and rationals. For a triple \((h,p,q)\) on the left after subtracting \(\delta I\), it verifies \(h\ge0\), \(h^2-p^2-q^2\ge0\). In each noncentral variable multiply the triple by the positive factor
\[
v^2(1+(5000v/12071)^2)\big[(1+.1716v)^2+(1-v)^2\big]^2.
\]
Use the appropriate formula on each side of the cutoff, checking both formulae at a shared boundary. Arms are checked separately, including the negative sector. Symmetry covers exchanged rectangles. A power-to-Bernstein transform on rational intervals followed by at most three bisection levels gives nonnegative coefficients on all 31 leaves. `scalars.py` checks the other numerical constants with directed rational square roots. The search scripts are not proof dependencies.

Let \(\sigma\) exclude the central block and \(m=\mathrm{Tr}\,\sigma\), \(h=t-\beta\). The chord upper bound from convexity is \(F(\beta)\le1-k_z h\), \(k_z=1/[2(t-z)]\). Because the central block is supported on \(T\) and the test fixes the centers,
\[
\langle K_f-I/2,\sigma\rangle\le m/2-k_z h,\qquad
\langle U,\sigma\rangle=m-h/t .
\]
Integrating (10) therefore gives
\[
\left[\delta+11(1-L)-\lambda/2\right]m\le (11/t-\lambda k_z) h.
\]
The left coefficient is positive and the ratio is less than \(1.32113\) even using only \(z>L_0\). This proves the theorem.

## 5. Consequence for the threshold game

The free-center scalar game of v8 Corollary 2 extends down to \(s=2k_z\) if the trace cap there is relaxed from \(1.318\) to \(1.32113\). Indeed for every \(s\ge2k_z\) drop the central pair from an optimizer at \(\beta=t-1/s\) and multiply the remainder by \(s\). The result is a spin-averaged measure after taking the allowed spin average, with deficit one, no central pair and trace \(n\le1.32113\). Conversely, every such measure \(\nu\) can be completed by \((s-n)\tau\), with \(\tau\) the central Bell atom. Thus
\[
\mathcal R(s)=\sup_\nu\inf_{X\,\mathrm{free}}
\left[\langle I-K_X,\nu\rangle+(s-n)(1-F_X(\tau))\right]
=s[1-F(t-1/s)] .
\]
In particular \(s_*=2k_z\) is the unique root of \(\mathcal R(s)=s/2\) on \([s_*,\infty)\), and the largest such root on the full domain \([1.32113,\infty)\). For \(s>s_*\), \(F(t-1/s)>1/2\) by the definition of the threshold. This does not evaluate that root or prove a straight chord.

To reproduce, run `python scalars.py` and `python check.py` in this directory. The supplied logs are `scalars.txt` and `verify.txt`.
