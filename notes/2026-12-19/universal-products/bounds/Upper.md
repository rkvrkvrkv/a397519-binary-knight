# A delayed constraint on four simultaneous digits

**Kirill Romashov research project · 19 December 2026 · Written proof for independent review**

This note extends [Counting two digits at once in a multiplication table](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/360720f6da7df79c945e802f8a7a1f15301acf3b/notes/2026-12-19/joint-products). Kirill Romashov directed the project. ChatGPT developed the argument and computations. The estimates below have a mathematical proof on paper. The Lean proof of the earlier rate is a separate result.

## Theorem

Fix an integer base $b\ge3$ and two digits $0\le d<e<b$. Let $A_k$ consist of all positive integers whose base-$b$ expansion has **exactly** $k$ digits, each in $\{d,e\}$. Leading zeros are forbidden. Let $r(z)$ count unordered pairs from $A_k$ with product $z$, allowing squares. Define

$$
 C_k=\sum_z\binom{r(z)}2,\qquad
 T_k=\max_{1\le x<b^k}\tau(x),\qquad \varphi=(1+\sqrt5)/2,
$$

where $\tau$ is the number of positive divisors. We prove

$$
 C_k\ll_b (k+1)\,T_k\, R_b^k,
 \qquad
 R_b=\begin{cases}
  2\varphi=1+\sqrt5 & b\ge4,\\
  \sqrt{6+2\sqrt7} & b=3 .
 \end{cases}
$$

In particular $\limsup_{k\to\infty} C_k^{1/k}\le R_b$. The same exponential upper bound holds for loss $L_k=\binom{|A_k|+1}2-|A_kA_k|$ and for the number of ambiguous unordered pairs, since these are at most $C_k$ and $2C_k$ respectively. This does not determine the true rate, or prove that a limit exists.

The idea is to postpone fixing the largest word $X$ and its divisor $p$. Reading all four words together admits six choices at some levels, but the choice predicts a constraint several levels later. A weighted tree count accounts for this delay without losing an exponential factor.

## 1. Orientation and normalized words

If $d>0$, divide both digits and all the words by $\gcd(d,e)$. This preserves the complete collision set up to relabeling, and the new digits are coprime. If $d=0$, divide each word by $e$ and remove its trailing base-$b$ zeros. The resulting digits are 0 and 1, with low digit 1. In a product equality the total trailing powers on the two sides agree because the remaining factors are 1 modulo $b$. Each trimmed word has a unique inverse at the original length. We may pad the trimmed words on the **left** to length $k$ for counting, then sort them again in the new order. Thus the original collisions inject into the collisions of the normalized, padded words.

Write the new digits as $d_0,d_0+g$, with $\gcd(d_0,g)=1$. No word is divisible by $b$. For one collision let $X$ be the largest factor. The product identity is $XW=UV$ where $X>U,V>W$ (the middle words may coincide). Choose the ordering of $U,V$ that minimizes the reduced numerator of $X/U$, breaking ties deterministically. Write

$$
 X=pa,\quad U=qa,\quad V=pc,\quad W=qc,\qquad (p,q)=1.
$$

Indeed $p\mid V$ by the product identity. We have $q<p$, $c<a$ and $p\le a/\gcd(a,c)$ by the orientation. Thus $p^2\le X<b^k$. For $b^{n-1}\le p<b^n$, this gives $1\le n\le(k+1)/2$.

Use the ring of rationals with denominator coprime to $b$. Reduction modulo $b^i$ is defined there, even for composite $b$. Two different words first differing at position $i$ from the right, with positions numbered from zero, have difference $g b^i u$ for an integer $u\equiv\pm1\bmod b$. Apply this fact to

$$
 \alpha=\frac{U}{X}=\frac{U-W}{X-V},\qquad
 \beta=\frac{V}{X}=\frac{V-W}{X-U}.
$$

In each quotient the two powers of $b$ must agree. Otherwise the reduced numerator or denominator is divisible by $b$, which is impossible since it divides a word. Therefore both ratios have numerator and denominator coprime to $b$ after reduction, and

$$
 \alpha\equiv\sigma,\quad \beta\equiv\eta \pmod b,\qquad \sigma,\eta\in\{1,-1\}.
$$

For a nonzero element $u$ of this ring write $\nu_b(u)$ for the largest $t$ with $u\equiv0\bmod b^t$. We use no additivity of this function for composite bases. Set

$$
 s=\nu_b(\alpha-\sigma),\qquad
 m=\min\{s,\nu_b(\beta-\eta)\},\qquad 1\le m\le s\le n .
$$

Indeed $0<|q-\sigma p|<2b^n$. Fix the parameters $n,s,m,\sigma,\eta$ and also the two residues

$$
 \lambda=\eta\,(\beta-\eta)/b^m\bmod b,\qquad
 \mu=\sigma\,(\alpha-\sigma)/b^m\bmod b .
$$

At least one is nonzero. Finally fix $D=\gcd(X,b^k)$ and let $h$ be least with $D\mid b^h$, so $0\le h\le k$. For each fixed $h$ there are at most $\tau(b^h)$ choices of $D$. These are all the parameters fixed before reading the digits. In particular **neither $X$ nor $p$ has been fixed**.

## 2. A prediction at distance m

Denote a word's bit at position $i$ by the corresponding lower-case letter with subscript $i$, replacing $d_0,d_0+g$ by 0,1. For a sign $\epsilon$ let $[t]_\epsilon=t$ if $\epsilon=1$ and $1-t$ if $\epsilon=-1$. Use

$$
 \hat x_i=[x_i]_{\sigma\eta},\quad
 \hat u_i=[u_i]_\eta,\quad
 \hat v_i=[v_i]_\sigma,\quad
 \hat w_i=w_i,\qquad
 z_i=\hat w_i-\hat u_i-\hat v_i+\hat x_i .
$$

Let $Z=\sum_{i=0}^{k-1}z_i b^i$ and $P=W-\eta U-\sigma V+\sigma\eta X$. The difference of $P$ between two rows is $g$ times the difference of $Z$, since all translation constants cancel. Write $\Delta$ for unprimed minus primed quantities and set $A=\alpha-\sigma$, $B=\beta-\eta$. Since $P=ABX$,

$$
 \Delta P=B\Delta(U-\sigma X)+A'\Delta(V-\eta X)-BA'\Delta X .
$$

Suppose the first $i$ low digits of all four words agree. Each difference of words is divisible by $g b^i$. Also $A',B$ are divisible by $b^m$ in our ring. Hence $b^{i+m}\mid\Delta Z$, and since $m\ge1$,

$$
 \frac{\Delta Z}{b^{i+m}}\equiv
 \Delta\bigl(\lambda(\hat u_i-\hat x_i)+\mu(\hat v_i-\hat x_i)\bigr)
 \pmod b. \tag{1}
$$

This division cancels the integer factor $g$ exactly before any modular reduction. It needs no assumption that $g$ is a unit.

At a node obtained by fixing the first $i$ simultaneous digits, every child has the same $z_i\bmod b$. In particular any choice of three specified bits determines the fourth if allowed. To deal with ambiguous representatives such as $2,-2$ modulo four, let $c_{-1}=0$ and use the signed expansion

$$
 z_i+c_{i-1}=r_i+b c_i,\qquad
 -\lfloor(b-1)/2\rfloor\le r_i\le\lfloor b/2\rfloor .
$$

The first $j$ signed digits $r_0,\dots,r_{j-1}$ are uniquely determined by $Z\bmod b^j$, by successive reduction and division. The carries satisfy $|c_i|\le1$. A nonzero carry can start from zero only at $|z_i|=2$, and a step with $z_i=0$ resets it to zero.

For $j=i+m<k$, equation (1) shows that the signed digit $r_j$ is fixed by the child chosen at $i$. Across all children of the node, its residue equals a constant plus the functional

$$
 F_i=\lambda(\hat u_i-\hat x_i)+\mu(\hat v_i-\hat x_i) \pmod b .
$$

Indeed all continuations have the same signed digits below $j$ and their differences at $j$ are given by (1). Mark an edge precisely when $r_j\ne0$. All unmarked edges therefore lie in one residue class of $F_i$. This remains valid if just a subset of possible children can be extended.

## 3. Weighted branching

Call a digit central, medium, or extreme according as $|z_i|=0,1,2$. On any interval of consecutive positions, the number of nonzero $r_i$ is at most

$$
 \#\text{medium}+2\,\#\text{extreme}+1 . \tag{2}
$$

Each central position having $r_i\ne0$ must end a run of nonzero carries. Such a run starts at an extreme digit, or was already present at the start of the interval. This proves (2), counting each noncentral position once to begin with.

Take any interval of positions with $i+m<k$. For a parameter $0<y<1$, give each edge at $i$ the weight

$$
 y^{\mathbf{1}_{\text{marked}}-|z_i|}.
$$

The following bounds apply at each node, for all fixed preceding digits.

**Bases $b\ge4$.** Put $y=1/\varphi$ and $\gamma=2\varphi^2$. The six central patterns give the multiset of functional values

$$
 0,0,\lambda,-\lambda,\mu,-\mu .
$$

No residue occurs more than four times, since at least one of $\lambda,\mu$ is nonzero. The four medium patterns of one sign give, up to simultaneous sign change,

$$
 0,\lambda,\mu,\lambda+\mu .
$$

No residue occurs more than twice, by pairing values that differ by a nonzero coefficient. An extreme digit gives one pattern for each sign. Since $z_i\bmod b$ is fixed, a node permits only central digits, only medium digits of one sign, or only extreme digits. At $b=4$ the two extreme signs can coexist. Consequently each node has total outgoing weight at most

$$
 \max\{4+2y,\ (2+2y)/y,\ 2/y^2\}=2\varphi^2=\gamma .
$$

**Base $b=3$.** A noncentral node permits four medium patterns of one sign and one extreme pattern of the opposite sign. Take $\gamma=3+\sqrt7$.

- If just one coefficient is nonzero, use $y=(\sqrt7-1)/2$. The six central patterns give residue classes of sizes $4,1,1$. At a noncentral node the two pairs of medium patterns give two residue classes, while the extreme pattern gives the third. The outgoing weight is at most
  $$
  \max\{4+2y,\ (2+2y)/y+1/y,\ 4+1/y^2\}\le\gamma .
  $$
  Indeed $2y^2+2y=3$, so $2+3/y=4+2y=\gamma$. Also $y>4/5$ gives $2y^3>1$, whence $4+1/y^2<\gamma$.
- If both coefficients are nonzero, use $y=9/10$. The central classes have sizes $2,2,2$, and any class contains at most two medium patterns. The outgoing weight is at most
  $$
  \max\{2+4y,\ (2+2y)/y+1/y^2\}=\max\{28/5,442/81\}<\gamma .
  $$

In all cases $y$ is fixed within the parameter class. At any final positions where no mark is made but the factor $y^{-|z_i|}$ is retained, the outgoing weight is at most $8$ by the same pattern counts. This includes the mixed ternary case.

## 4. Prefixes and reconstruction

All four words are divisible by $D$, since $U/X$, $V/X$, $W/X$ have reduced denominators coprime to $b$. We have $\gcd(D,g)=1$: a prime dividing both $b$ and $g$ divides neither digit and hence cannot divide $X$. If two possible words in the parameter class differ first at $i$, their difference $gb^i u$ is divisible by $D$, with $\gcd(u,b)=1$. Thus $D\mid b^i$ and $i\ge h$. The first $h$ low digits of **all** words are consequently fixed by the class.

Set $H=\min(n,h)$ and $P_0=\max(s,H)$. Read the first $n$ low positions simultaneously. For $i<H$ there is no choice. For $i<s$, the corresponding digit of $U$ is determined once the digits through $i$ of $X$ are known, since $U\equiv\sigma X\bmod b^s$. For $i<m$ the same holds for $V$ since $V\equiv\eta X\bmod b^m$. At every node, three bits determine the fourth. We will need at most $2^H$ extra choices below to recover $q$. Charging one extra bit to each $i<H$, the first $P_0$ positions therefore cost at most

$$
 2^m\,4^{P_0-m}\,2^{-\max(0,H-m)} . \tag{3}
$$

The saving for $m\le i<H$ comes from the fixed digits, with only the recovery bit charged.

For $P_0\le i<n$, mark only when $i+m<n$. Use the weights of Section 3, including $y^{-|z_i|}$ on the last $L=\min(m,n-P_0)$ positions. All mark targets are distinct and in $[P_0,n)$. Equation (2) ensures that each prefix has product of weights at least $y$. Multiplying the branching bounds down the tree bounds the total weight by $\gamma^{n-P_0-L}8^L$ per initial prefix. Combining with (3), including the $2^H$ recovery budget, gives at most

$$
 y^{-1}2^m4^{P_0-m}\gamma^{n-P_0-L}8^L 2^{-\max(0,H-m)}
 \le y^{-1}\gamma^n(4/\gamma)^{s+m} 2^{-\max(0,H-m)} .
 \tag{4}
$$

Indeed $L\le m\le s\le P_0$ and $4<\gamma<8$.

Now finish $X$ in at most $2^{k-n-\max(0,h-n)}$ ways since its first $h$ digits were fixed. Together with (4) this saves the factor $2^{-\max(0,h-m)}$ as $m\le n$. Choose $p\mid X$ in at most $T_k$ ways and recover $a=X/p$. Reading $U$ through length $\min(k,n+h)$ recovers $q$. If $n+h\le k$, two choices with these digits equal would satisfy $b^{n+h}\mid X(q-q')$ because $pU=Xq$. As $\gcd(X,b^{n+h})\mid D\mid b^h$, this forces $b^n\mid q-q'$ and then $q=q'$ since $q,q'<b^n$. If $n+h>k$, the entire word suffices. We already know $U$ through length $\max(n,h)$, so at most $H$ extra bits are required, as charged in (3).

## 5. The remaining stream

For clarity, we include the delayed-bit argument for one fixed multiplier. Set $l=k+1-n$, $t=l-n\ge0$. Since $p\ge b^{n-1}$, the factor $c$ in $V=pc$ satisfies $c<b^l$. The bottom $l$ digits of $V$ determine $c$, since $p$ is invertible modulo $b^l$. The bottom $n$ digits are already known. We must encode just $t$ remaining digits.

Let $a_j=w_j-\sigma v_j$ in the original binary labels of Section 2 (without hats). For two continuations of $V,W$,

$$
 p\sum_j(a_j-a_j')b^j=(q-\sigma p)\sum_j(v_j-v_j')b^j .
$$

Suppose the first differing position of $v$ is $i$. The sum on the right, before multiplication, is $b^i$ times a unit. Thus the right side is divisible by exactly $b^{i+s}$ in the sense of $\nu_b$. Every nonzero difference $a_j-a_j'$ has magnitude at most two, strictly below $b$. Hence the first differing position of $a$ is $i+s$.

Consider the tree of extendible prefixes for the $t$ positions. At a split at $i$ with $i+s<l$, the two children determine distinct values of $a_{i+s}$, since any two continuations in the same child agree through digit $i$. Only the middle of the three possible values permits both digits $v_{i+s}$. Label a child forcing the later digit by 1 and the other by 0. For a split with $i+s\ge l$, label the two children arbitrarily by different bits. Give any single child label 0. The sequence of labels determines the path, and no two 1s can occur $s$ apart.

Within each residue class modulo $s$, a list of $j$ positions has at most $F_{j+2}$ labelings, by the Fibonacci recurrence, with $F_0=0,F_1=1$. For $j\ge0$, $F_{j+2}\le(2/\varphi)\varphi^j$ by induction from $j=0,1$. Multiplying gives the bound

$$
 \varphi^{k+1-2n}(2/\varphi)^s.
 \tag{5}
$$

## 6. Summation

For fixed parameters, the product of (4), the costs of completing $X$ and selecting $p$, and (5) is at most

$$
 \frac{\varphi}{y}\,T_k\,(2\varphi)^k
 \left(\frac{\gamma}{2\varphi^2}\right)^n
 \left(\frac{8}{\varphi\gamma}\right)^s
 \left(\frac4\gamma\right)^m 2^{-\max(0,h-m)} .
$$

For $\omega$ distinct prime divisors of $b$, $\tau(b^h)\ll_b(h+1)^\omega$. Thus summing over all possible $D$ costs at most

$$
 \sum_{h\ge0} \tau(b^h) 2^{-\max(0,h-m)} \ll_b (m+1)^{\omega+1},
$$

by splitting at $m$ and using $m+j+1\le (m+1)(j+1)$ for $j>0$. Both $8/(\varphi\gamma)$ and $4/\gamma$ are strictly below 1. Hence the two geometric series in $s,m$ converge even with this polynomial factor. There are at most $4b^2$ choices of signs and residues. For $b\ge4$ the $n$ factor is 1. For $b=3$, use $n\le(k+1)/2$ to absorb it into a constant times $(\sqrt{2\gamma})^k/(2\varphi)^k$. Summing over the remaining $O(k)$ widths proves the theorem.

For fixed $b$ we have $T_k=\exp(o(k))$. Indeed, for each $\epsilon>0$ and primes $p\ge 2^{1/\epsilon}$ one has $j+1\le p^{\epsilon j}$ for all $j\ge0$. The finitely many smaller primes contribute only a fixed factor via the finite suprema of $(j+1)/p^{\epsilon j}$. Thus $\tau(x)\ll_\epsilon x^\epsilon$ and taking $k$th roots gives the asserted upper limit.

