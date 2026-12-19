# Staggered digits in equal products

**Kirill Romashov research project · 19 December 2026 · Written proof for review**

Kirill Romashov directed this project. ChatGPT developed the proof and code. We use the original base-four alphabet $\{2,3\}$ of [question 3](https://github.com/rkvrkvrkv/a397519-binary-knight/issues/3). The method extends [the joint-prefix bound](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/360720f6da7df79c945e802f8a7a1f15301acf3b/notes/2026-12-19/joint-products). The improved upper bound in this note is a written argument with a small integer certificate. Formalization of the lower estimate is separate.

Let $C_k$ count pairs of different unordered representations of a product by $k$-digit words, allowing squares. Thus an integer represented $r$ times contributes $\binom r2$. Write $T_k=\max_{1\le x<4^k}\tau(x)$, where $\tau$ counts divisors. We prove, with $\varphi=(1+\sqrt5)/2$ and $\gamma=200/41$,

$$
\boxed{C_k\ll (k+1)^3 T_k^{152/157} R^k,\qquad
 R=\big((2\varphi)^{147}\gamma^5\big)^{1/157}=3.15828343\ldots .}
$$

In particular $\limsup C_k^{1/k}\le R$. This does not identify the true rate or assume a limit exists.

## 1. Orientation

Orient a collision as $XW=UV$ with $X$ the largest word. Distinct representations cannot share a factor, so $X>U,V>W$. Choose the order of $U,V$ minimizing the numerator of $X/U$ in lowest terms. Then
$$
 X=pa,\qquad U=qa,\qquad V=pc,\qquad W=qc,\qquad (p,q)=1,\quad q<p.
$$
Indeed $p\mid V$. Also $p\le a/\gcd(a,c)\le a$, giving $p^2\le X<4^k$. For $4^{n-1}\le p<4^n$ we have $1\le n\le(k+1)/2$.

Work in the ring of rationals with odd denominator. Congruences and divisibility by powers of four are defined by clearing odd denominators. Each nonzero difference of two words is $4^i$ times an odd integer, where $i$ is the first differing position from the right, numbered from zero. The ratios
$$
 \alpha=U/X=(U-W)/(X-V),\qquad \beta=V/X=(V-W)/(X-U)
$$
therefore have odd numerator and denominator after reduction. Indeed different powers of four in the numerator and denominator of either difference quotient would make the reduced numerator or denominator divisible by four, impossible for a divisor of a word. In particular $p$ and $q$ are odd.

Choose signs $\sigma,\eta$ such that $\sigma\alpha,\eta\beta\equiv1\pmod4$. Define 
$$
 P=\sigma\alpha-1,\qquad Q=\eta\beta-1,\qquad
 s=\nu_4(P),\qquad t=\nu_4(Q),
$$
where $\nu_4$ denotes the largest exponent of four dividing a nonzero element. Both delays are positive. We have $s\le n$ since $0<|\sigma q-p|<2\cdot4^n$, and similarly $t\le k$. Write $\lambda=P/4^s\bmod 4$, $\mu=Q/4^t\bmod 4$, so each is one of $1,2,3$. These residues need not be invertible. Fix $n,s,t,\sigma,\eta,\lambda,\mu$. The words and $p,q$ remain free.

## 2. Staggered disclosure

Use
$$
 F=\sigma U-X=PX,\qquad G=\eta V-X=QX,\qquad
 Z=\sigma\eta W-\sigma U-\eta V+X=PQX.
$$
Write each digit as $2+$ a bit. Use the original bit $x_i$ for $X$, and the bits $u_i,v_i,w_i$ for $U,V,W$ after complementing the corresponding bit when its coefficient sign $\sigma,\eta,\sigma\eta$ is negative. Put
$$
 f_i=u_i-x_i,\qquad g_i=v_i-x_i,\qquad z_i=w_i-u_i-v_i+x_i .
$$
Each of $F,G,Z$ is the sum of its corresponding digits times powers of four, plus a translation depending just on signs and length. Translations cancel between two rows. A local tuple $(z,g,f,x)$ determines all four original digits. It is allowed exactly when
$$
 x,\quad x+f,\quad x+g,\quad x+f+g+z\ \in\{0,1\}.
$$

We bound the number of possible prefixes of $n$ low columns. The same proof will apply to any larger prefix. For this prefix count only, interchange the two middle streams (and their signs, delays and coefficients) if necessary so the shorter delay comes first. In this section and Section 3, call the delays $s\le t$ in that order. Write $L=s+t$.

The $f_i$ for $i<s$ are fixed except possibly one position. For positive sign this follows from $4^s\mid U-X$. For negative sign, divisibility of $U+X$ by four requires both bottom digits to be 2, and $16$ cannot divide that sum since the next two digits together with the carry add to 5, 6 or 7. The same argument applies to $g_i$ for $i<t$. The $z_i$ for $i<L$ are zero except possibly when both signs are negative. Indeed otherwise the translation for $Z$ is zero, $4^L\mid Z$, and $|z_i|\le2$. If both signs are negative, $L=2$. Fixing the exceptional digits costs at most an absolute constant. Only indices within the $n$ columns are needed.

Suppose first $n\ge L$. At time $j$ for $L\le j<n$, disclose
$$
 z_j,\qquad g_{j-s},\qquad f_{j-t},\qquad x_{j-s-t}
$$
together. All earlier entries of those four streams have been disclosed. For two continuations write $\Delta$ for unprimed minus primed quantities. The exact identity
$$
 \Delta Z=Q\,\Delta F+P'\,\Delta G-QP'\,\Delta X
$$
follows by substitution. Dividing by $4^j$ and reducing modulo four yields
$$
 z_j-\lambda g_{j-s}-\mu f_{j-t}+\lambda\mu x_{j-s-t}
 \equiv r\pmod 4 \tag{1}
$$
for a residue $r$ common to all continuations of a given history. The calculation does not divide by $X$ modulo four. In particular it works for even words.

## 3. A finite local estimate and its boundary terms

A column receives a weight according to how much has been disclosed. Its weight is 1 before it starts and after it finishes. Its intermediate weights are
$$
 A(z)=\begin{cases}1&z=0,\\a_1&|z|=1,\\a_2&|z|=2,\end{cases}
 \qquad B(z,g)=\begin{cases}b_0&z=g=0,\\b_1&|z|=1,\\1&\text{otherwise},\end{cases}
$$
and $D(z,g,f)=c_2$ if both values of $x$ are allowed, 1 if only one is allowed. Discard infeasible tuples at every step. Only $(z,g,f)=(0,0,0)$ admits two values of $x$. If $s=t$, the two middle digits are disclosed together and the intermediate $B$ stage is omitted.

The following entries are exact multiples of one thousandth.

| Case | $1000a_1$ | $1000a_2$ | $1000b_0$ | $1000b_1$ | $1000c_2$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $\lambda=\mu=2$ | 700 | 207 | 3500 | 1800 | 2000 |
| Other cases | 696 | 205 | 3484 | 1869 | 1912 |

Let the potential of a partial disclosure be the product of its column weights. For each history, the **sum of potentials of the next histories is at most $\gamma=200/41$ times the present potential**.

Here is the complete finite test. In the case $s<t$, take any feasible state $z_1$ in the column about to disclose $g$, any feasible pair $z_2,g_2$ in the column about to disclose $f$, and a last column with $h\in\{1,2\}$ possibilities left for $x$. For each of the four residues $r$, check
$$
 \sum_{z,g,f,x\text{ satisfying }(1)}
 A(z) B(z_1,g) D(z_2,g_2,f)
 \le \gamma A(z_1) B(z_2,g_2) c_2^{h-1}.
$$
Require feasible partial tuples. Use $0\le x<h$, since a singleton $x=1$ instead of $x=0$ only translates the residue. When $s=t$, omit the $B$ factors and use $D(z_1,g,f)$ on the left. The standalone [integer verifier](check_async.py) checks all 3,240 inequalities for different times and 360 for equal times. The maximum ratio in both sets is $200/41$. No decimals enter the test.

Initially, just before time $L$, there are $s$ columns with $z,g,f$ known, $t-s$ with $z,g$ known, and $s$ with just $z$ known. Their total potential is at most $c_2^s b_0^{t-s}$. At the end there are the same numbers of unfinished columns in each state type. The number of completions divided by the current column weight is at most $2/c_2$, $4/b_0$, and $6$, respectively, by the local tuple condition. The verifier checks these inequalities as well. Hence, up to the absolute initial factor, the total number of prefixes is at most
$$
 c_2^s b_0^{t-s}\gamma^{n-L}(2/c_2)^s(4/b_0)^{t-s}6^s
 =\gamma^{n-s-t}12^s4^{t-s}. \tag{2}
$$

For $n<L$ replace $t$ by $t'=\min(t,n)$ in (2). The same estimate follows directly. With $z$ already fixed the first $s$ positions have at most two choices each, the next $t'-s$ at most four, and the remaining $n-t'$ at most six. Their product is at most $\gamma^{n-s-t'}12^s4^{t'-s}$ because $n-t'\le s$ and $\gamma<6$.

Return to the original order of $U,V$ and original $s=\nu_4(P)$. Writing $d=\min(s,t)$ and $a_*=\min(n,\max(s,t))$, the estimate is
$$
 \gamma^n(4/\gamma)^{a_*}(3/\gamma)^d
 \le \gamma^n(4/\gamma)^s . \tag{3}
$$

## 4. A fixed-ratio bound

Let $p,q$ be fixed. For a solution $V=pc,W=qc$ with $k$ digits, $c<4^l$ where $l=k+1-n$. The first $l$ low digits of $V$ determine $c$, since $p$ is odd. Suppose the first $h\le l$ low digits of $V$ have already been fixed. The number of continuations is at most
$$
 \varphi^{l-h}(2/\varphi)^s. \tag{4}
$$
To see this, write $v_i,w_i$ for the **uncomplemented** bits. Set $e_i=w_i-\sigma v_i$. For two solutions,
$$
 p\sum_i(e_i-e'_i)4^i=(q-\sigma p)\sum_i(v_i-v'_i)4^i .
$$
If the first difference of $v$ is at $i$, the first difference of $e$ is precisely at $i+s$. Indeed $p$ is odd, $\nu_4(q-\sigma p)=s$, the first nonzero bit difference is odd, and each $|e_i-e'_i|\le2$. In the tree of extendible prefixes read from the right, at a split at $i$ each child fixes a different $e_{i+s}$. Only the middle of the three possible values of $e$ permits both values of $v$ at that later position. Label one child forcing that later digit by 1, the other by 0. For a split whose target is beyond the $l$ positions label the children arbitrarily by different bits. Label sole children 0. No two 1s in a path are at distance $s$, and labels reconstruct the path. On a residue chain of $m$ positions modulo $s$, there are at most $F_{m+2}\le (2/\varphi)\varphi^m$ such labelings by the Fibonacci recurrence, with $F_0=0,F_1=1$. Multiplication over the $s$ chains proves (4).

## 5. Fixing a divisor after the first $n$ columns

After (3) complete $X$ in at most $2^{k-n}$ ways. Choose $p\mid X$ in at most $T_k$ ways and recover $a=X/p$. We know $U$ modulo $4^n$. Thus $pU=Xq$ determines $q$ modulo $4^n/\gcd(X,4^n)$. There are at most **two** choices since $X$ ends in 2 or 3 and $0<q<4^n$. Apply (4) with $h=n$ to the remaining digits of $V$. The stratum size $N$ satisfies
$$
 N\ll T_k(2\varphi)^k
 \left(\frac\gamma{2\varphi^2}\right)^n
 \left(\frac8{\varphi\gamma}\right)^s . \tag{5}
$$
We can also bound the same continuation by $2^{l-n}$, simply specifying the missing bits that determine $c$. This gives
$$
 N\ll T_k\,4^k
 \left(\frac\gamma8\right)^n
 \left(\frac4\gamma\right)^s . \tag{6}
$$

## 6. Separating ratios with longer low prefixes

For every $h$ with $n\le h\le k$, the number of prefixes of $h$ low columns is
$$
 \ll \gamma^h(4/\gamma)^s. \tag{7}
$$
This is (3) with the length of the disclosed prefix changed to $h$, leaving the stratum unchanged. The only required size condition on the prefix there is $s\le h$ in the original order.

Given such a prefix, the ratios $q/p$ that occur have separation at least $4^{h-2n}/2$. Indeed, if $q'/p'$ also occurs, then
$$
 X(qp'-q'p)\equiv 0\pmod {4^h}
$$
since $X,U$ are fixed modulo $4^h$. Thus the integer $qp'-q'p$ is divisible by $4^h/\gcd(X,4^h)\ge 4^h/2$. For distinct ratios divide the lower bound on its absolute value by $pp'<4^{2n}$.

**Short numerators, $2n\le l$.** Take $h=2n$. At most a constant number of ratios occur for each prefix by separation in $(0,1)$. For each ratio use (4) twice, for $(X,U)$ and $(V,W)$. The resulting bound is
$$
 N\ll \varphi^{2k}\left(\frac{\gamma^2}{\varphi^6}\right)^n
 \left(\frac{16}{\gamma\varphi^2}\right)^s
 \ll \left(\frac{16\gamma}{\varphi^2}\right)^{k/3}.
 \tag{8}
$$
Both parenthesized factors in the middle exceed one, and $s\le n\le(k+1)/3$. This last rate is below $3.101$.

**Long numerators, $2n>l$.** Use $h=l$ in (7). All ratios belong to $(0,1)$ and have separation at least $4^{l-2n}/2$. Their number is therefore at most $1+2\cdot 4^{2n-l}\ll 4^{2n-l}$. Each ratio determines the reduced $p,q$. Since $p$ is odd, the known lowest $l$ digits of $X,V$ determine $a,c$ exactly. We obtain
$$
 N\ll \gamma^l(4/\gamma)^s4^{2n-l}
 \ll (\gamma/4)^k(64/\gamma)^n(4/\gamma)^s .
 \tag{9}
$$

## 7. Combining the estimates

For long numerators multiply the bounds (6) and (9), obtaining
$$
 N^2\ll T_k\gamma^k8^n(4/\gamma)^{2s}.
$$
Raise this to the fifth power and multiply by the 147th power of (5). The resulting factors per unit of $n$ and $s$ are respectively
$$
 \left(\frac\gamma{2\varphi^2}\right)^{147} 8^5 <1,
 \qquad \left(\frac8{\varphi\gamma}\right)^{147}(4/\gamma)^{10}<1.
$$
This gives $N^{157}\ll T_k^{152}((2\varphi)^{147}\gamma^5)^k$. By (8) the same holds for short numerators. The comparisons and $3.158283<R<3.158284$ are checked with rational interval bounds in [the verifier](check_async.py). Taking the 157th root and summing over the $O((k+1)^3)$ strata gives the claimed bound. The standard estimate $T_k=\exp(o(k))$ follows by bounding $j+1\le p^{\epsilon j}$ for primes $p\ge2^{1/\epsilon}$ and absorbing the finitely many remaining primes into an $\epsilon$-dependent constant.

Run `python3 check_async.py` from this directory. The script uses only the Python standard library. Its certificate concerns local inequalities and the final constant comparisons. The algebra, reconstruction, and choice of the disclosure times are proved above.
