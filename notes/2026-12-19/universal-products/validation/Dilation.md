# An infinite family with a computable leading constant

**Kirill Romashov research project · 19 December 2026 · Written proof for review**

Kirill Romashov directed the project. ChatGPT developed the proof and accompanying checks. This note uses only a 12-state graph and an elementary matrix argument. The [Lean project](../formal/) includes the single-ratio theorem at $s=1$ and the general formula for a collision slice. The dilation identity, summation and leading constant below are written results.

## 1. Statement

For $k\ge1$ use all length-$k$ words with digits 2 and 3 in base four. For $s\ge1$ put

$$
 T=4^s,\qquad p_s=T^3-T+1,\qquad q_s=T^3-T^2+1.
$$

These fractions $p_s/q_s$ start with $61/49,4081/3841,262081/258049$. They are in lowest terms since $p_s-q_s=T(T-1)$ and $p_s$ is 1 modulo both factors. Their strictly increasing reduced numerators make them distinct. Let $M_s(k)$ be the number of ordered solutions $(x,y)$ of $q_s x=p_s y$ in our words. A collision is two different unordered factorizations $XW=UV$, with $X>U\ge V>W$. Call it supported by a ratio $r$ if $X/U=r$ or $X/V=r$. Let $D_k$ count the union supported by **at least one** of these infinitely many ratios.

Let $\lambda$ be the unique root greater than one of

$$
 t^6-t^5-t^3-t+1=0.
$$

Indeed after division by $t^3$ the left side becomes $z^3-z^2-3z+1$ for $z=t+t^{-1}$, strictly increasing for $z\ge2$ and negative at 2. Thus $\lambda=1.5061356795538388\ldots$ and $\lambda^2=2.2684446852251038\ldots$.

We prove the following two asymptotic equivalents. The constants $\pi_i$ are specified by a fixed matrix below.

$$
 M_s(k)\sim \pi_0\pi_{12}^{s-1}\lambda^k\quad(s\text{ fixed}),\qquad
 \boxed{D_k\sim\frac{\pi_0^2}{2(1-\pi_{12}^2)}\lambda^{2k}.}
$$

The prefactor in the box is approximately $0.00009004729643$. This is an asymptotic for the entire indicated family. The contribution from outside the family remains open. In particular $C_k\ge D_k$ for the unrestricted count $C_k$.

## 2. A small graph

From state $a$ the digit pair $(x,y)$ gives the new state $4a+49x-61y$. The digits are read from the left. A pair of length $m$ has final state $c$ starting from $a$ exactly when its word values satisfy $49x-61y=c-4^m a$. All paths from state 0 to state 0 lie in the following graph. The second column lists the destinations and there are no parallel edges.

| State | Destinations | Positive weight $v$ |
|---:|:---|:---|
| $-5$ | 5 | $\lambda$ |
| $-4$ | 9 | $\lambda^3$ |
| 0 | 25 | $1$ |
| 5 | $-4$ | $\lambda^2$ |
| 8 | $8,-4$ | $\lambda^3/(\lambda-1)$ |
| 9 | $12,0$ | $\lambda^4$ |
| 11 | $20,8$ | $\lambda^4$ |
| 12 | $24,12$ | $\lambda^3/(\lambda-1)$ |
| 15 | 24 | $\lambda^2$ |
| 20 | $-5$ | $1$ |
| 24 | 11 | $\lambda^3$ |
| 25 | 15 | $\lambda$ |

To check completeness, every state with a continuation returning to zero belongs to $[-8,28]$ by summing the remaining digit contributions of size between $-85$ and $25$, divided by successive powers of four. Intersect the states reachable from 0 inside this interval with the states that can reach 0. This gives exactly the table, as checked by [dilation.py](dilation.py). Both 0 and 12 are in this intersection. Thus every path between any two of these two states is also covered, by extending it on both ends to a return at 0.

Write $A$ for the adjacency matrix with rows indexed by starting states. Direct substitution gives $Av=\lambda v$. In particular the matrix $P_{ac}=A_{ac}v_c/(\lambda v_a)$ has row sums 1. Every entry of $A^{13}$ is positive. For a fixed column of $P^m$ the minimum increases weakly and the maximum decreases weakly. After 13 more steps the difference contracts by a factor at most $1-2\min_{a,c}(P^{13})_{ac}<1$, since each new value takes at least that minimum weight from both extremes. Thus $(P^m)_{ac}\to\pi_c$ independently of $a$, with $\pi_c>0$ and $\sum_c\pi_c=1$. Equivalently $\pi P=\pi$. One can check the stationary vector directly. Its entries, before normalizing, are 1 at $-5,0,5,15,20,25$, $\lambda^5$ at $-4,9,11,24$ and $\lambda^4/(\lambda-1)^2$ at $8,12$. Substitution uses $\lambda^5=1+\lambda^3/(\lambda-1)$. In particular

$$
 \pi_0=(6+4\lambda^5+2\lambda^4/(\lambda-1)^2)^{-1},
 \qquad \pi_{12}=\pi_0\lambda^4/(\lambda-1)^2 .
$$

Also

$$
 \theta=\max_{a,\ c\in\{0,12\}}(P^3)_{ac}<1
$$

because from every vertex there is a three-step path avoiding any specified terminal state in $\{0,12\}$ at the last step. Consequently $(P^m)_{ac}\le\theta$ for these two targets whenever $m\ge3$.

## 3. Exact factorization by residue classes

If $k<3s$ there is no solution since $p_s>4^k$ and $p_s\mid x$. Suppose $k\ge3s$. Write $B(z),C(z)$ for the polynomials of the bits obtained by subtracting 2 from each digit of $x,y$ respectively, with constant term the low bit. Put

$$
 Q(z)=z^{3s}-z^{2s}+1,\quad H(z)=z^{3s}-z^s+1,\quad
 E(z)=-2z^s-\sum_{i=s+1}^{2s-1}z^i+z^{2s}.
$$

Since $E(4)=2\sum_{i=s}^{2s-1}4^i$, the desired equality is equivalent to the vanishing at $z=4$ of

$$
 Q(z)B(z)-H(z)C(z)+E(z)(1-z^k). \tag{1}
$$

In fact (1) must vanish **as a polynomial**. Extend bits by zero outside $[0,k)$. The coefficient before adding the last term is

$$
 (B_i-C_i)+C_{i-s}-B_{i-2s}+(B_{i-3s}-C_{i-3s}).
$$

Its absolute value is at most 3. At $s\le i<2s$ it lies in $[-1,2]$, and at $i=2s$ in $[-2,2]$. At $k+s\le i<k+2s$ it lies in $[-2,1]$, and at $i=k+2s$ in $[-1,1]$. After the correction every coefficient is still in $[-3,3]$. A first nonzero coefficient would stay nonzero modulo four after removing its power of four, a contradiction.

Split (1) according to $i\bmod s$. For $0\le j<s$ write

$$
 m_j=\#\{0\le i<k:i\equiv j\bmod s\},\quad
 j'=(j-k)\bmod s,\quad
 E_0(t)=-2t+t^2,\quad E_j(t)=-t\;(j>0).
$$

For the polynomials $B_j^*(t),C_j^*(t)$ formed by extracting that residue class in increasing order and renumbering from zero, the equation is

$$
 (t^3-t^2+1)B_j^*(t)-(t^3-t+1)C_j^*(t)+E_j(t)-t^{m_j}E_{j'}(t)=0.
$$

Here $k+j'=j+s m_j$. The same coefficient bound makes this equivalent to evaluation at $t=4$. Restore the constant digit 2 in each extracted word, now of length $m_j$. This adds $-8(4^{m_j}-1)$ to the difference $49B_j^*(4)-61C_j^*(4)$. Put $h_j=8-E_j(4)$, so $h_0=0$ and $h_j=12$ for $j>0$. The restored words then satisfy $49x_j-61y_j=h_j-4^{m_j}h_{j'}$. These are exactly the paths from $h_{j'}$ to $h_j$. The extracted bits are disjoint and can be interleaved freely. Hence

$$
 \boxed{M_s(k)=\prod_{j=0}^{s-1}(A^{m_j})_{h_{j'},h_j}
 =\lambda^k\prod_{j=0}^{s-1}(P^{m_j})_{h_{j'},h_j}.} \tag{2}
$$

The weights telescope because $j\mapsto j'$ is a permutation. As a check at $k=16,s=2$, the two diagonal counts are 1 and 8, giving eight ratio pairs. The permutation in (2) matters when $k$ is not a multiple of $s$.

## 4. Summing without double counting

For fixed $s$ all $m_j$ tend to infinity. The column limits prove the first equivalent, regardless of the residue of $k$. Moreover every $m_j\ge3$ in the nonempty case, so $M_s(k)\le\lambda^k\theta^s$ uniformly.

Each pair of distinct ratio solutions yields one collision by crossing their two coordinates. Conversely a collision supported by the ratio recovers both solutions, by matching the largest factor with the inner factor dictated by the ratio and then matching the other two. Thus the size of one slice is $\binom{M_s(k)}2$. Distinct supported ratios for the same collision specify the two inner factors once $X$ is known, and $W$ follows. At most $2^k$ collisions belong to the intersection of two specified different slices. Only $s\le k/3$ can occur. Therefore

$$
 0\le\sum_{s\ge1}\binom{M_s(k)}2-D_k\le k^2 2^k=o(\lambda^{2k}).
$$

After division by $\lambda^{2k}$ the contribution of indices $s>S$ is bounded by $\frac12\sum_{s>S}\theta^{2s}$, independently of $k$. Taking the limit for the first $S$ terms and then sending $S$ to infinity gives the second equivalent. In particular this growing family changes the leading constant from the single-ratio value by the factor $1/(1-\pi_{12}^2)$, about 1.073.

## 5. Error term and the remaining ratios

In fact for some $\delta>0$ the equivalent has an error of stretched exponential size,

$$
 D_k=\lambda^{2k}\left(\frac{\pi_0^2}{2(1-\pi_{12}^2)}
             +O(e^{-\delta\sqrt{k}})\right).
$$

For $s\le\lfloor\sqrt{k}\rfloor$ all track lengths are at least $\lfloor\sqrt{k}\rfloor$. The 13-step contraction gives a uniform column error $O(e^{-c\sqrt{k}})$ for some $c>0$. Each of the other factors in a telescoping difference of products is at most $\theta$, including its limiting value. Thus the normalized error per product is $O(s\theta^{s-1}e^{-c\sqrt{k}})$. Its sum converges with the same bound after removing the factor $s\theta^{s-1}$. Squaring costs at most a factor two. The linear terms of the binomials contribute $O(\lambda^{-k})$ after normalization. The geometric tails beyond $\sqrt{k}$ and the overlap bound also have the required decay.

Let $E_k$ count collisions for which **neither** supporting ratio is a dilation or has reduced numerator at most 4096. The [finite comparison](Ratios.md) gives, with a possibly smaller $\delta>0$,

$$
 C_k=\lambda^{2k}\left(\frac{\pi_0^2}{2(1-\pi_{12}^2)}
             +O(e^{-\delta\sqrt{k}})\right)+E_k .
$$

Indeed the finitely many additional ratios together contribute $O((9/4)^k)$. To prove the full root limit $\lambda^2$ it now suffices to show $\limsup E_k^{1/k}\le\lambda^2$. The stronger statement $E_k=o(\lambda^{2k})$ would also prove that the leading constant above is the one for the full count. Neither estimate for $E_k$ is asserted here.
