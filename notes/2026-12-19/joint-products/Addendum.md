# A uniform finite bound by charging forced digits

Kirill Romashov research project · 19 December 2026 · Written addendum for review

Use the notation of [Sections 1–5](README.md). One can drop the divisor factor $\tau(b^k)$, obtaining for every allowed alphabet and every $k\ge1$

$$
 C_k \le \frac{96}{(3\sqrt3-4)(2\sqrt3-1)} T_k(2\sqrt3)^k
 < 33 T_k(2\sqrt3)^k .
$$

This does not change the exponential rate for fixed $b$. It is a written refinement, separate from the formal proof for base four.

**Normalize.** When both digits are positive, divide them and every word by their greatest common divisor. The resulting digits are coprime. This operation preserves the equality of products in both directions. When one digit is zero use the trimming of Section 1. In either case $\gcd(d_0,g)=1$, where $g$ is the digit gap. Every largest word $X$ satisfies $\gcd(D,g)=1$ for $D=\gcd(X,b^l)$. Indeed a prime dividing both $b$ and $g$ cannot divide either low digit.

**The four words share a prefix from the right.** Each ratio $U/X,V/X,W/X$ has reduced denominator coprime to $b$, by Section 1 and $W/X=(U/X)(V/X)$. Hence $D$ divides all four words. If any two first differ at position $i$, their difference is $g b^i u$ with $u$ coprime to $b$. Thus $D\mid b^i$. For the least $h$ such that $D\mid b^h$, the bottom $h$ digits of each of the words are fixed by $X$.

**Pay for recovering the numerator.** Set $L=\min(n,h)$. The first $L$ levels in the joint tree now have one choice each. Each previously cost at least two in the upper bound, so the bound in Section 2 gains a factor $2^{-L}$. Reading $U$ up to length $\min(l,n+h)$ recovers $q$ by Section 3. We already know $\max(n,h)$ digits, so at most $n+h-\max(n,h)=L$ further digits are needed. The cost at most $2^L$ cancels the entire loss, for every $X$ individually.

**Sum.** There are at most $2^l$ choices of $X$ at length $l$ and at most $T_k$ choices of $p$ for each. The four sign pairs, the delay series of Section 5, and the sum over lengths give the constant
$$
4\sqrt3\cdot\frac4{3\sqrt3-4}\cdot\frac{2\sqrt3}{2\sqrt3-1}
=\frac{96}{(3\sqrt3-4)(2\sqrt3-1)}<33 .
$$
No sum over $D$ is needed.

## A consequence for longer progressions

The maximum possible length of a nonconstant geometric progression in any one of these equal-length alphabets is **three**, attained by the ternary example. The additional upper bound below is a written corollary.

It suffices by the [classification](formal/ZeroAlpha.lean) to consider base three with digits 1 and 2. If four words form an increasing geometric progression of ratio $t>1$, their successive gaps are $a,ta,t^2a$. Equal lengths give $t^3<3$, whence $t<3/2$ and $t^2<t+1$.

At the highest digit where the four words differ, say position $i$, they split into two nonempty consecutive groups. Each group has diameter at most $S=(3^i-1)/2$. The gap between groups is at least $3^i-S=S+1$, so it must be the last and largest gap. The first three words therefore span $(1+t)a\le S<t^2a$, contradicting $t^2<t+1$. The argument uses equal length and positivity throughout.
