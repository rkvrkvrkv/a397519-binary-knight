# The exterior remains nonclassical and the two central labels stay connected

Research supplement to `central-atom.md`, using its notation and hypotheses. Angles and qubit axes use the conventions of CHSH-Threshold-v6 and CHSH-Curvature-v8. The proofs below concern every unrestricted minimizing block measure at every score \(z\le\beta<t\), including the exact threshold with no slope assumption.

Put \(h=t-\beta\), drop the central pair from the minimizing input and divide the remaining measure by \(h\) to get \(\nu\) of trace \(n\) and deficit one. Denote the trace law of \(\nu\) by \(\pi\). Its total mass is \(n\), not one. For **any** mean effect \(K\) formed from admissible local channels fixing the two centers, the chord upper bound and the central block theorem give
\[
\langle K-I,\nu\rangle\le-k_z,
\qquad k_z=1/[2(t-z)]>.6615374. \tag{1}
\]
Here and below matrix inequalities are integrated against positive matrix measures. No input symmetry is required. An optional simultaneous spin average of the input leaves all quantities in this supplement unchanged.

### Results

* \(1.20808<n<1.32113\), so **after removing the ideal pair the normalized remainder still violates CHSH**, with score \(t-1/n>2.00066\). At the threshold the ideal pair weighs strictly between \(.00146\) and \(.087\).
* The normalized-by-deficit mass of the positive sector on arms with exactly one central label and \(0<v_{\rm other}<.9999\) is greater than \(.000052\). The sector is supported on \(T\) in the folded frame. Multiply the bound by \(h\) for probability in the original input.
* Keep the two label copies disjoint. For any Borel partition separating the centers, let \(\partial S\) denote all edges crossing the partition. Then \(\pi(\partial S)>.0000248\). In particular each center still has an arm of positive total mass after the central pair is dropped. This estimate does not require the two sides to carry equal angle distributions.
* For terminal optimizers of v6 Theorem 16 the lower bound on \(n\) and the interior-arm bound apply as well, replacing \(k_z\) by \(k_e\) in (1). For their separating cuts the original v8 bound is stronger. The statements for unrestricted minimizers do not prove a spectral gap on graph components missing the centers.

### 1. A direct lower bound on exterior mass

The following certificate does not need the angle-replacement inequalities. At noncentral labels in the folded coordinates use the linear diagonal \((a,b,ab)\) and translation \(d e_Y\), with
\[
C(p)=\frac{1-p^2}{1+p^2},\quad S(p)=\frac{2p}{1+p^2},
\quad a=C(p),\quad b=C(q),\quad d=S(p)S(q).
\]
Use a common random sign on both translations to perform a spin average. The qubit Choi determinants vanish since \((1\pm ab)^2-(a\pm b)^2=d^2\), and the diagonal constraints follow. The main and secondary axes are those of the local reflected label. On each side take the degree-six Bernstein controls for \(p,q\) respectively, divided by \(10^7\),
\[
(479142,1283204,2424579,2880308,3682763,3253635,3253691),
\quad
(287502,863577,2523319,4733347,5919225,7788250,10000000).
\]
At the exact center use the identity independently of the polynomial limit. In a single sector of \(YY\), the triple in the \((I,P_0,Q_0)\) basis reads
\[
\left(\frac{1+dd'+\ell aba'b'}4,\,
\frac{(a+b)(a'+\ell b')}8,\,
\frac{(a-b)(a'-\ell b')}8\right).
\tag{2}
\]
This follows by inserting the two diagonal maps into the target projector and using \(ZZ=-\ell XX\), \(XZ=\ell ZX\). Under the independent angle folds the main and secondary axis signs in the CHSH expression match those in this effect, and both translation signs change together. The channels require only their own label.

The exact test `exterior.py` proves on the punctured square
\[
K-I+1.2(I-U)\succeq-.196405 I . \tag{3}
\]
Its four rectangles, the two sectors with and without a central arm, close in 15 Bernstein leaves. By (1),
\[
n\ge\frac{k_z-1.2/t}{.196405}>1.20808 .
\]
The strict inequality remains true with \(k_z\) replaced by \(.6615374\). Thus \(t-1/n>2.00066\) and \(1-(t-z)n<.087\), using \(z<2.072661312\).

### 2. Positive interior mass on an arm

For the rest of this note set \(\kappa=1.87110\), and let \(B_x,B_y\) denote the angle replacements of §4 in `central-atom.md`, with the particular controls specified here. All fields below use (2), and mix just two such products with a common index. The signed translations are averaged as before, and the centers are the identity whenever allowed.

Use the array `arm` of `check_fields.py`. Divide every integer by \(10^7\). The first two groups of six are Bernstein controls for \(\alpha,r\) of degree five. The next two integers give the probability of the first field and the lower margin \(\delta\). The final four groups of seven give the degree-six controls \(p_1,p_2,q_1,q_2\) on either side. Use the same lower estimate \(\eta=.40\) with cutoff \(.503\) in \(J_x,J_y\) as in the mass proof.

Let \(E\) project to the positive sector on the indicated interior arms and vanish elsewhere. Then the verified inequality is
\[
K-I+\kappa(I-U)-B_x-B_y\succeq .00001 I-.30 E . \tag{4}
\]
It holds everywhere off the central pair. The two branches at the arm cutoff are both checked at their shared endpoint. Integrating gives
\[
.30\langle E,\nu\rangle\ge .00001n+k_z-\kappa/t > .30\cdot .000052.
\]
The central-arm residual is diagonal in the score basis by reflection. Its nonpositive score line has strictly positive residual by the first note. In the positive sector the positive score line is precisely \(T\). In the terminal case the needed comparison on the arms holds because the fixed-center terminal residual divided by its slope is at least \((t-1/k_e)I-W\), with \(1-1/(tk_e)>.4\). The v6 terminal replacement and the v7 conditional test thus apply to the same fields.

### 3. Refining the residual near a commuting endpoint

We strengthen (8) of the first note. In this section \(y=c-b_{\rm folded}\) and \(v_b=2.4142\tan(y/2)\). Then
\[
R(c,b)\succeq t\eta(v_b)I-W(c,b),\qquad \eta(v)=.405+.042v^2. \tag{5}
\]
Here \(w=(1-u)(1-u')\) is again the weight from the first note, distinct from the scalar folded coordinates used in the other sections.

Repeat the score-two comparison of §3 in the first note, now averaging the two reflected Bob labels at the given folded angle. On Bob's side write \(v_0,v_1\) for the two translations, \(\bar v=(v_0+v_1)/2\) and \(V_2=(|v_0|^2+|v_1|^2)/2\). In a fixed draw, the mean deficit measured in units \(2-4K\) is nonnegative. It has constant part \(1-e\cdot\bar v\) and linear term of absolute value at most
\[
x\cos y\sqrt{1-V_2}.
\]
Indeed, if \(L_0,L_1\) are the two Alice main columns and \(S_0,S_1\), \(T_0,T_1\) the two Bob main and secondary columns, the main contribution is
\[
\frac{\cos b_{\rm folded}}4
\left[(L_0+L_1)\cdot S_0+(L_0-L_1)\cdot S_1\right].
\]
The secondary contribution is the analogous swapped expression with coefficient \(\sin b_{\rm folded}/4\). The marked signs are precisely the main and secondary CHSH signs. Cauchy and the two antipodal output inequalities give the bound because \((\cos b_{\rm folded}+\sin b_{\rm folded})/\sqrt2=\cos y\). The center tie may be implemented by duplicating the identical response for this test.

Since \(|e|^2=1-x^2\), \(|\bar v|^2\le V_2\), the deficit is at least \(1-\sqrt{1-x^2\sin^2 y}\). The portion charged with weight \(1-w\) has mass at most \(1.531\) by (5) in the first note, and its integral of \(x^2\) exceeds \(.986-.00768>.978\) by (4) there. Add mass at \(x=0\) if needed and use convexity in \(x^2\). This portion alone costs at least
\[
D_y=1.531\left(1-\sqrt{1-.978\sin^2 y/1.531}\right).
\]
Consequently in (6) of the first note the bound \(V\) may be replaced by \((\sqrt E+\sqrt{E+d-D_y})^2\). All estimates used there are unchanged on averaging the two Bob labels. Equivalently, append a uniform reflection bit to the space of draws. The two residuals are related by conjugation because the law was projected, so their smaller eigenvalue bounds apply at either member of the pair. In particular the averaged value of \(q_{cb}\) equals the individual value by invariance of the symmetrized law.

Inserting the improved \(V\) into (7) of the first note proves (5). The rational check `angle_bound.py` uses 120 subintervals for \(v_b\) and 20 for \(s=A-N\). On each rectangle it rounds \(D_y\) down using the left endpoint of \(v_b\), \(E\) up using the left endpoint of \(s\), and the explicit increasing terms in \(s\) and \(\eta(v_b)\) up using the right endpoints. The smallest certified margin in (5), divided by \(t\), exceeds .00114.

### 4. Every separating cut has positive mass

Use (5) in \(J_x\) with the other label's coordinate. In the negative sector include \(m_+=\eta(v_b)-\sin y\) for \(v_b\le.526\), and zero beyond. This is nonnegative, since \(2rv/(r^2+v^2)-.042v^2\), \(r=2.4142\), is increasing there and its value at \(.526\) is below \(.405\). Keep \(m_-=\eta(v_b)+A\) throughout. The conditional replacement proof still works with these functions.

The certificate now assigns two **different roles** to vertices. The first role allows the center and the second excludes it. In `link` in `check_fields.py` the first four groups of six integers give \(\alpha_1,r_1,\alpha_2,r_2\), then the probability and \(\delta=.0001\), followed by the four degree-six field control rows for each role, first role first. Divide by \(10^7\) throughout. When a role-one vertex meets a role-two vertex,
\[
K_{12}-I+\kappa(I-U)-B_{x,1}-B_{y,2}\succeq.0001I. \tag{6}
\]
The test covers all ordered pairs with the second label noncentral. Exchange gives the reverse orientation. This time the two replacement polynomials are different, which is why the crossing-edge estimate below is needed.

Both replacement operators satisfy \(B\preceq2I\). For \(v\ge1/8\) drop the negative term and use \(|\alpha|\le.181\), \(r\le.091\), \(\cot x\le9.657\). For \(v\le1/8\) set \(u_-=\langle(I-P_0)/2\rangle\), so \(|\langle Q_0\rangle|\le2\sqrt{u_-}\). Completing a square and using \((1-\cos x)\cot^2x\le1\) gives \(\langle B\rangle\le |\alpha|+r+\alpha^2/(.4r)\). For role one, \(|\alpha_1|<.058\) by bounding the Bernstein tail of order at least three by \(10v^3+5v^4+v^5\), and \(r_1\ge .01778(7/8)^5\). For role two, \(r_2\ge .09(7/8)^4\) by its first two controls and \(|\alpha_2|\le .181\). Both bounds give the stated result. At the center take zero.

For a cut separating the centers, assign role one to Alice and role two to Bob on the side containing Alice's center. Reverse these roles across the cut. In each draw use just one common mixture index for all vertices. On internal edges (6) applies. On crossing edges \(K\succeq0\), \(I-U\succeq0\) and the two replacement bounds give at least \(-5I\) on the left of (6) with the assigned roles. The integral of each replacement field is nonnegative because the choice of role uses only the local vertex. Therefore
\[
5.0001\pi(\partial S)\ge.0001n+k_z-\kappa/t,
\qquad \pi(\partial S)>.0000248 .
\]
This proves the assertion without invoking the sign of the curvature or equality of the two slopes.

### 5. Reproduction

The field data use only rational numbers. The proof programs are `angle_bound.py`, `exterior.py`, `check_fields.py`, `fast.py` and `bern.cpp`. Run the following in this directory.

```sh
python angle_bound.py
g++ -O3 -std=c++17 bern.cpp -lgmpxx -lgmp -o bern_packed
python fast.py
python exterior.py
```

The Python implementation needs NumPy. The C++ implementation needs GMP headers and libraries. The programs use exact arithmetic until formatting the reported margins. At each noncentral variable the field checker multiplies the triple by a positive factor proportional to
\[
v^2(1+(5000v/12071)^2)\prod_{i=1}^{2}(1+p_i(v)^2)(1+q_i(v)^2).
\]
After clearing denominators it works in the basis \(u^i(1-u)^{n-i}\) on each rational interval. Nonnegative coefficients of the scalar part and its squared determinant criterion suffice. The packed checker computes the three polynomial squares by integer multiplication, using a radix larger than twice each coefficient bound. It then uses exact dyadic subdivision. The uncompressed convolution is available by compiling the same C++ file as `bern` and invoking the helper `fast` without its packing option. An independent pure Python convolution and subdivision can also be run with `python -c 'from check_fields import *; proof(arm); proof(link,True)'`. The two-field certificates (4) and (6) use 38 and 9 leaves respectively. Search programs in the exploratory subdirectory use floating point and are not dependencies of these proofs.
