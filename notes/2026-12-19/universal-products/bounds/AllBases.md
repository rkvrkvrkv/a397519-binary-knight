# Staggered digits for arbitrary bases and pairs of digits

**Kirill Romashov research project · 19 December 2026 · Written proof for review**

Kirill Romashov directed the project. ChatGPT developed the proof and code. This is a companion to [Staggered digits in equal products](Staggered.md). We use its definitions of collisions, its disclosure strategy, its fixed-ratio lemma and its final interpolation. The new ingredients here are a uniform local test in all bases, a way to account for common divisors in composite bases and an estimate for the number of possible ratios using the leading digits.

Let $b\ge3$ be an integer and $0\le d<e<b$. Count positive integers with exactly $k$ base-$b$ digits, each in $\{d,e\}$, without leading zeros. If a product has $r$ unordered representations by two such integers, including squares, it contributes $\binom r2$ to $C_k$. Put $T_k=\max_{1\le x<b^k}\tau(x)$, with $\tau$ the divisor function. Write $\varphi=(1+\sqrt5)/2$. We obtain

$$
 C_k\ll_b (k+1)^3 T_k^{152/157} R^k,\qquad
 R=\big((2\varphi)^{147}(200/41)^5\big)^{1/157}<3.158284
 \quad (b\ge4),
$$

and

$$
 C_k\ll (k+1)^3 T_k\,(37006/3347)^{k/2}\qquad(b=3).
$$

Thus $\limsup C_k^{1/k}$ is at most $R$ for $b\ge4$ and at most $3.325127$ for $b=3$. The subexponential estimate for $T_k$ is recalled in the companion note. These are upper bounds. The true growth rate remains open.

## 1. Normalization and orientation

For positive $d$, divide every word and both digits by $\gcd(d,e)$. For $d=0$, divide every word by $e$ and remove its trailing base-$b$ zeros. The resulting digits are 0 and 1 and every word is 1 modulo $b$. Hence the total powers removed from the two sides of an equality coincide. Each trimmed word has a unique inverse at the original length. We therefore have an injection of collisions. In either case let $K$ be the actual length of the largest new word $X$. If lengths vary, pad the other words on the left with zeros to length $K$. Write the normalized digits as $d_0,d_0+\delta$, with $\gcd(d_0,\delta)=1$. No word is divisible by $b$.

Choose $XW=UV$ as in the companion note, with $X$ largest and the reduced numerator of $X/U$ minimal among the two choices of middle word. Then
$$
 X=pa,\quad U=qa,\quad V=pc,\quad W=qc,\qquad
 (p,q)=1,\quad 0<q<p,\quad p^2\le X.
$$
Write $b^{n-1}\le p<b^n$ and $l=K+1-n$, so $n\le l$.

A nonzero difference between words equals $\delta b^i u$ for an integer $u\equiv\pm1\bmod b$. Here $i$ is the first differing position counted from the right, starting at 0. In
$$
 \alpha=U/X=(U-W)/(X-V),\qquad \beta=V/X=(V-W)/(X-U)
$$
the two such powers in each quotient must agree. Otherwise a reduced numerator or denominator would be divisible by $b$, although it divides a word. It follows that the reduced numerators and denominators are coprime to $b$, and each ratio is $\pm1\bmod b$.

Use rational numbers with denominator coprime to $b$ and congruences defined by clearing these denominators. Select signs $\sigma,\eta$ so that
$$
 P=\sigma\alpha-1,\qquad Q=\eta\beta-1
$$
are zero modulo $b$. Let $s,t$ be the largest exponents with $b^s\mid P,\ b^t\mid Q$, respectively. Both are positive, $s\le n$ and $t\le K$ by numerator size. Fix $K,n,s,t$, the signs and
$$
 \lambda=P/b^s\bmod b,\qquad \mu=Q/b^t\bmod b .
$$
These two nonzero residues need not be units.

Finally fix $J=\gcd(X,b^K)$ and let $h$ be least with $J\mid b^h$. Since all ratios to $X$ have denominators coprime to $b$, every word is divisible by $J$. No prime dividing $J$ divides $\delta$, since such a prime would divide $b$ and neither digit. Two possible words differing first at $i$ therefore satisfy $J\mid b^i$ by the difference formula. In particular all words have their first $h$ low digits fixed by this class.

## 2. A local estimate independent of the base

Use the signs, complemented bits, local coordinates $z,g,f,x$ and disclosure times of Sections 2–3 of the companion note. In particular
$$
 f_i=u_i-x_i,\quad g_i=v_i-x_i,\quad z_i=w_i-u_i-v_i+x_i.
$$
For $F=PX,\ G=QX,\ Z=PQX$, the differences between two rows are $\delta$ times the differences of the base-$b$ sums with digits $f,g,z$ respectively. The same holds for $X$ with digits $x$. The exact identity
$$
 \Delta Z=Q\Delta F+P'\Delta G-QP'\Delta X
$$
thus permits **exact cancellation** of $\delta$ before any modular reductions. Disclosing $z_j,g_{j-s},f_{j-t},x_{j-s-t}$ together again gives
$$
 z-\lambda g-\mu f+\lambda\mu x\equiv r\pmod b
$$
with $r$ fixed by the history.

Retain the weights $A,B,D$ of the companion note. The following table lists their parameters multiplied by $10000$.

| Case | $a_1$ | $a_2$ | $b_0$ | $b_1$ | $c_2$ | $\gamma$ (unscaled) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $b=3$ | 6694 | 1809 | 38273 | 19426 | 19804 | $18503/3347$ |
| $b\ge4,\ \lambda\mu\equiv0\bmod b$ | 7000 | 2070 | 35000 | 18000 | 20000 | $200/41$ |
| $b\ge4,\ \lambda\mu\not\equiv0\bmod b$ | 6960 | 2050 | 34840 | 18690 | 19120 | $200/41$ |

The sum of potentials after each step is at most $\gamma$ times the initial potential. The [integer certificate](check_global.py) verifies the same local tests and terminal bounds as in Section 3 of the companion note. Here is why the test is finite even as $b$ varies.

For $b=3,4$ enumerate directly. For $b\ge5$ extend $A$ by zero to the other residues. For a fixed local state, summing over $z$ and the possible $x$ reduces the numerator to a weighted sum over a $3\times3$ grid indexed by $g,f\in\{-1,0,1\}$. The kernel at $y=r+\lambda g+\mu f$ is $A(y)$ for a singleton $x$ after a possible translation, or $A(y)+A(y-\lambda\mu)$ for two choices. All grid weights are nonnegative.

* If $\lambda,\mu\in\{\pm1\}$, enumerate bases 5 through 10. For any $b\ge10$ the integer $z-\lambda g-\mu f+\lambda\mu x$ varies over an interval of width at most 9, so the residue groups are identical to those for 10.
* For a single $A$, a row or column has the form $(A(y-v),A(y),A(y+v))$, with nonzero step $v$. When $v=\pm1$ it is bounded componentwise by one of
  $$
  (a_1,1,a_1),\quad (1,a_1,a_2),\quad(a_2,a_1,1).
  $$
  When $v\ne\pm1$, use
  $$
  (a_2,1,a_2),\quad(a_1,a_1,a_2),\quad(a_2,a_1,a_1),\quad(1,a_2,1).
  $$
  Indeed, if the center equals $a_1$, neither neighbor equals 1 and both cannot equal $a_1$. That would require $v\equiv2\equiv-2\bmod b$. The cases with center 1 or at most $a_2$ are immediate. For $\lambda\mu=0$ in the residue ring, neither step equals $\pm1$, and the doubled kernel is canceled by $c_2=2$.
* For two choices and $\lambda\mu\notin\{0,\pm1\}$, each kernel value is at most $2a_1$ since $1+a_2\le2a_1$.
* For two choices and $\lambda\mu=\pm1$, the two largest entries $p_*=1+a_1$ occur at adjacent residues. All other entries are at most $q_*=a_1+a_2$. Unless both steps equal $\pm1$, neither does. Thus any row or column is bounded by $(q_*,p_*,q_*)$ or $(p_*,q_*,p_*)$.

For each grid the verifier takes the best upper bound separately for each row and adds the bounds. It also does this for the columns and takes the smaller of the two totals. This proves the claimed finite reduction.

## 3. Prefixes and fixed low digits

For any $n\le m\le K$ we claim the number of low prefixes of length $m$ in our class is
$$
 \ll \gamma^m(4/\gamma)^s 3^{-\min(h,m)}. \tag{A}
$$
Within this section only, interchange the two middle streams if necessary to put their delays in order $s\le t$. Write $L=s+t,\ H=\min(h,m)$. Our bound will include $(4/\gamma)^{\min(t,m)}$, which is at most $(4/\gamma)^{s_{\rm orig}}$ for the original delay $s_{\rm orig}\le n$.

Let $r_b=\lceil\log_2 b\rceil$. For all $a\ge0$, $\gcd(\delta,b^a)\mid b^{r_b}$ since $0<\delta<b$. Consequently $b^s\mid\Delta F$ implies
$$
 b^{\max(0,s-r_b)}\mid\sum_i\Delta f_i b^i .
$$
Since $|\Delta f_i|\le2<b$, the $f_i$ for $i<s$ are fixed except at most $r_b$ positions. The same applies to the $g_i$ for $i<t$. By $b^L\mid\Delta Z$, the sum of the $z_i$ times powers of $b$ is fixed modulo $b^{\max(0,L-r_b)}$. Thus for $i<L$ each $z_i$ has a prescribed residue once the preceding $z$ digits are chosen, except at most $r_b$ positions. Fix all exceptional entries that lie within the $m$ columns in advance, at cost $O_b(1)$.

When $g_i$ is fixed, $z_i=w_i-u_i-g_i$ lies in three successive integers and is determined by its residue. When only the residue is fixed, the possible $A(z_i)$ sum to at most 1, using $a_1+a_2\le1$ and $2a_2\le1$. Also the number of complete local tuples for such a residue is at most 6, since the counts at $z=0,\pm1,\pm2$ are $6,4,1$ respectively for each sign. These facts cover possible coincidences of signed digits in bases 3 and 4.

For $m<L$ the first $s$ positions cost at most 2 each, the next $\min(t,m)-s$ at most 4 each, and all later positions at most 6 each. As in the companion note this is at most
$$
 \gamma^m(4/\gamma)^{\min(t,m)}(3/\gamma)^s .
$$
The first $H$ columns are fixed. Dropping their bounds saves at least 2 per column up to $s$ and 4 thereafter. Using $3/(2\gamma)\le1/3$ proves (A) in this case.

For $m\ge L$ start with the companion estimate before deleting the fixed columns,
$$
 c_2^s b_0^{t-s}\gamma^{m-L}
 (2/c_2)^s(4/b_0)^{t-s}6^s
 =\gamma^m(4/\gamma)^t(3/\gamma)^s.
$$
This remains the bound before deletion even when initial $z$ digits have multiple possible representatives, because their $A$ weights sum to at most 1 at each such step. Now omit the first $H$ columns entirely, since they are known.

* The starting factors removed are $c_2^{\min(H,s)}$ and $b_0^{\min(H,t)-\min(H,s)}$.
* For $L\le j<m$ with $j<H+s$ at most a new $z$ is unknown, with cost at most 1. This saves a factor $\gamma$ at each of $\min((H-t)_+,m-L)$ steps, where $a_+=\max(a,0)$.
* Subsequent steps still cost at most $\gamma$. An already known $x$ uses the singleton test. If $f$ is also known while $g$ is new, use the test with the $f$ column in state $(z,g)=(2,-1)$, where only one $f$ is possible and both relevant weights are 1. Its value changes only the residue. When $s=t$, the two middle entries occur together and this latter case does not arise.
* At the end, dropping fixed columns can only reduce the terminal bound. In particular if $H>m-s$, the last $s$ columns, normally charged 6 each, include $H-(m-s)$ fixed columns.

The last two sources of guaranteed savings, $\gamma$ and 6, together account for $(H-t)_+$ columns. For the other columns use $3/(\gamma c_2)\le1/3$ and $1/b_0\le1/3$, spending a factor $(3/\gamma)$ for each removed starting $c_2$ weight. This gives (A).

## 4. Reconstruction

Return to the original order of delays. The fixed-ratio lemma of Section 4 of the companion note is unchanged. The digit gap cancels exactly, the reduced numerator and denominator are coprime to $b$, and each nonzero difference of the auxiliary digits has magnitude at most $2<b$. Thus, after $j\le l$ low digits of the first word of a pair are known, the number of completions at that ratio is at most $\varphi^{l-j}(2/\varphi)^s$.

Use (A) with $m=n$. Finishing $X$ costs at most $2^{K-\max(n,h)}$ choices. Choose $p\mid X$ in at most $T_K$ ways. To recover $q$, read $U$ up to length $\min(K,n+h)$. This costs at most $\min(n,h)$ further bits since its first $\max(n,h)$ digits are known. If $n+h\le K$, the identity $pU=Xq$ fixes $q$ modulo $b^{n+h}/\gcd(X,b^{n+h})$, which is a multiple of $b^n$. This suffices since $q<b^n$. If $n+h>K$, the whole word suffices.

Applying the fixed-ratio lemma to the remaining pair, or using the trivial cost $2^{l-n}$, respectively, gives the two bounds for the size $N$ of the class
$$
 \begin{aligned}
 N&\ll_b T_K(2\varphi)^K
 \left(\frac{\gamma}{2\varphi^2}\right)^n
 \left(\frac8{\gamma\varphi}\right)^s(2/3)^h, \tag{B}\\
 N&\ll_b T_K4^K
 \left(\frac{\gamma}{8}\right)^n
 \left(\frac4\gamma\right)^s(2/3)^h. \tag{C}
 \end{aligned}
$$
Indeed $3^{-\min(n,h)}2^{\min(n,h)}2^{-(h-n)_+}\le(2/3)^h$.

For $b=3$ the factor in $s$ in (B) is below 1 and the factor in $n$ exceeds 1. Using $n\le(K+1)/2$ gives $N\ll T_K(2\gamma)^{K/2}(2/3)^h$.

## 5. Ratio spacing using high digits

Suppose now that $b\ge4$. For a low prefix of length $m\ge n$, the equality $pU=Xq$ implies that distinct reduced ratios occurring above it have separation at least
$$
 b^{m-2n-\min(h,m)}.
$$
Indeed $b^m\mid X(qp'-q'p)$, so $b^{m-\min(h,m)}\mid qp'-q'p$. The denominator $pp'$ is smaller than $b^{2n}$.

Set $E=\max(0,2n-m+\min(h,m))$. The leading $E+2$ digits of each of $X,U$ distinguish the ratios, using all digits if needed. If those leading digits agree, both word differences have absolute value below $b^{K-E-2}$. Since $X,X'\ge b^{K-1}$ and $0<U'/X'<1$, we obtain
$$
 |U/X-U'/X'|<2b^{-E-1}<b^{-E}.
$$
Hence there are $O(4^E)$ ratios for this prefix, independent of how large the base is.

If $2n\le l$, take $m=2n$. Apply (A), this ratio count and the fixed-ratio lemma twice as in (8) of the companion note. This gives
$$
 N\ll_b \varphi^{2K}
 \left(\frac{\gamma^2}{\varphi^6}\right)^n
 \left(\frac{16}{\gamma\varphi^2}\right)^s (4/3)^{\min(h,2n)}.
$$
Multiply this bound by (B) to obtain
$$
 N^2\ll_b T_K(2\varphi^3)^K
 \left(\frac{\gamma^3}{2\varphi^8}\right)^n
 \left(\frac{128}{\gamma^2\varphi^3}\right)^s(8/9)^h.
$$
Since $128/(\gamma^2\varphi^3)>1$ and $64\gamma/\varphi^{11}>1$, use $s\le n\le(K+1)/3$ in this product. Taking square roots gives a rate $(512\gamma/\varphi^2)^{1/6}<3.138<R$ and a factor $(8/9)^{h/2}$.

If $2n>l$, take $m=l$. A ratio and this prefix determine $a,c$ since $p$ is invertible modulo $b^l$ and $a,c<b^l$. Equation (A) and the ratio count give
$$
 N\ll_b(\gamma/4)^K(64/\gamma)^n(4/\gamma)^s(4/3)^{\min(h,l)}.
$$
Multiplying by (C) gives the bound used in Section 7 of the companion note, with an additional factor at most $(8/9)^h$. Take the fifth power of the result, multiply by (B) to power 147, and use the same verified constant comparisons. Hence
$$
 N\ll_b T_K^{152/157}R^K(8/9)^{h/2}.
$$

## 6. Summation

For fixed $h$ there are at most $\tau(b^h)\ll_b (h+1)^{\omega(b)}$ possibilities for $J$, where $\omega(b)$ counts distinct prime factors. The geometric savings in $h$ absorb this polynomial in all cases. For each fixed $K$ the choices of signs and residues cost $O_b(1)$ and the choices of $n,s,t$ cost $O((K+1)^3)$. Finally $K\le k$, $T_K\le T_k$, and summing the exponential factor over all $K$ costs a constant times its value at $k$. This proves both estimates.
