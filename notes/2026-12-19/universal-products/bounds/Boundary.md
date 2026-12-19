# Counting the last unfinished columns exactly

**Kirill Romashov research project · 19 December 2026 · Written proof for independent review**

This addendum sharpens the estimate in [Staggered digits in equal products](Staggered.md). Kirill Romashov directed the project. ChatGPT developed the proof and code. We use the notation and equations (1)–(9) of that note. The argument here is a written proof with an integer certificate, separate from the Lean results.

Let $C_k$ count pairs of distinct unordered representations of a product by base-four words of length $k$ with digits 2 and 3, allowing squares. Let $T_k=\max_{1\le x<4^k}\tau(x)$, $\varphi=(1+\sqrt5)/2$, and $\gamma=200/41$. Then

$$
\boxed{C_k\ll (k+1)^3 T_k^{727/747} R^k,\qquad
 R=\left((2\varphi)^{727}(\gamma/4)^{20}\right)^{1/747}
 =3.15260872\ldots .}
$$

In particular $\limsup C_k^{1/k}\le R$ since $T_k=\exp(o(k))$. The true exponential rate and the existence of a limit remain undetermined here.

## 1. A smaller potential near the end

Use the **sorted** delays $d=\min(s,t)$ and $a=\max(s,t)$ for this section, with the corresponding streams and coefficients interchanged when needed. First assume $d<a$ and $n\ge d+a$. At each time $d+a\le j<n$, the staggered process discloses

$$
 z_j,\qquad g_{j-d},\qquad f_{j-a},\qquad x_{j-d-a}.
$$

In column $i=j-d$, the next disclosure after $g_i$ would be $f_i$ at time $i+a=j-d+a$. When $j\ge n-a+d$ that time is outside the process. This happens at the last

$$
 M=\min(a-d,n-d-a)
$$

steps. The columns in question will end with only $z,g$ disclosed. In this case we can set their weights at the moment of disclosing $g$ to

$$
 B_*(z,g)=\frac{b_0}4\,H(z,g),
 \qquad
 H(z,g)=\#\{(f,x):x,x+g,x+f,x+g+f+z\in\{0,1\}\}.
$$

The terminal bound from Section 3 of the main note gives $B_*(z,g)\le B(z,g)$, with equality at $(0,0)$. Every feasible column with weight $B_*$ still costs exactly $4/b_0$ times this weight to complete locally, so the terminal estimate is unchanged. Initial weights also remain unchanged. Any column about to disclose $f$ in the process necessarily has the ordinary weight $B$, since the new weight is used only when $f$ will never be disclosed in these steps.

For each of those $M$ steps the local inequality improves to

$$
 \sum_{z,g,f,x} A(z) B_*(z_1,g) D(z_2,g_2,f)
 \le \frac{47}{10}\, A(z_1)B(z_2,g_2)c_2^{h-1}.
$$

The sum uses the same feasible partial tuples and congruence (1) as in the main note. Here $z_1$ is fixed in the column disclosing $g$, and $z_2,g_2$ in the column disclosing $f$. As before the possible $x$ values may be taken to be $0\le x<h$ for $h=1,2$ since translating a singleton just permutes the four residues.

The [integer certificate](check_boundary.py) tests this inequality for all $9$ coefficient pairs, $5$ values of $z_1$, $9$ feasible pairs $(z_2,g_2)$, $2$ values of $h$ and $4$ residues. All 3,240 inequalities hold with maximum ratio $293527/62500=4.696432$. It enumerates the sixteen bit tuples to compute $H$, keeping the weights in thousandths. Both possible scaled values of $b_0$ are divisible by four.

## 2. A saving in the prefix count

Write

$$
 \kappa=\frac{47}{10\gamma},\qquad
 M=\max(0,\min(a-d,n-d-a)).
$$

This extends the previous definition by zero when $a=d$ or $n<d+a$, where we use the main note unchanged. Multiplying the local estimates, the sharper factor $\kappa^M$ carries through (2) to (3). Thus the number of prefixes of $n$ low columns is

$$
 \ll \gamma^n (4/\gamma)^{\min(n,a)} (3/\gamma)^d \kappa^M .
$$

Return to the **original** delay $s$ of $\sigma q/p-1$, with $s\le n$. Then $\min(n,a)\ge s$ and

$$
 M+d\ge\min(s,n-s).
$$

Indeed if $s=d$ the last inequality is immediate. If $s=a$, the left side equals $\max(d,\min(a,n-a))$. Since $0<3/\gamma<\kappa<1$ and $4/\gamma<1$, the prefix bound becomes

$$
 \ll\gamma^n(4/\gamma)^s\kappa^{\min(s,n-s)}. \tag{10}
$$

## 3. Combining the counts

Let $N$ be the number of rows for the parameters fixed in Section 1 of the main note. Set

$$
 A_0=\frac{\gamma}{2\varphi^2},\qquad B_0=\frac8{\varphi\gamma},
 \qquad u=k-2n,\qquad r=2/\varphi.
$$

Substituting (10) in (5) and (6) and taking the lesser of the two bounds gives

$$
 N\ll T_k(2\varphi)^k A_0^n
 \left[B_0^s\kappa^{\min(s,n-s)}\min(1,r^{u-s})\right]. \tag{11}
$$

The factor $r^{u-s}$ is the quotient of the expressions in (6) and (5). This comparison also applies when $u=-1$, since the extra digit in $l=k+1-n$ is included in their absolute constants.

Suppose $n\ge11k/30$. We claim that the bracket in (11) is at most one.

- For $0\le s\le u$, we have $8n\ge11u\ge11s$, hence $\min(s,n-s)\ge3s/8$. The claim follows from $B_0^8\kappa^3<1$.
- For $s\ge\max(0,u)$ the bracket is nonincreasing. Increasing $s$ by one multiplies it by at most $B_0/(r\kappa)=(4/\gamma)/\kappa<1$. At $s=u\ge0$ use the previous case, and for $u<0$ start at $s=0$, where the bracket is $r^u<1$.

For short numerators $2n\le l$, (8) already gives a rate below $3.101$. For $2n>l$ and $n<11k/30$, (9) gives

$$
 N\ll\left((\gamma/4)(64/\gamma)^{11/30}\right)^k
 \le 3.134^k.
$$

For the remaining case $2n>l$ and $n\ge11k/30$, raise (11) with the bracket removed to the 727th power and multiply by the 20th power of (9). The factor $(4/\gamma)^{20s}$ is at most one, and

$$
 A_0^{727}(64/\gamma)^{20}<1 .
$$

This proves $N^{747}\ll T_k^{727}((2\varphi)^{727}(\gamma/4)^{20})^k$. Taking roots and summing over the $O((k+1)^3)$ parameter choices proves the theorem.

Run `python3 check_boundary.py` in this directory to verify the new local inequality and all final comparisons, including $3.152608<R<3.152609$. The verifier uses only the Python standard library and rational arithmetic.
