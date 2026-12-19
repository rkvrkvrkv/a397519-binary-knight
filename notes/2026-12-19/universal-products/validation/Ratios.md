# A finite comparison of base-four ratios

Let $N_{p,q}(k)$ count pairs $x,y$ of length-$k$ words on the base-four digits
$2,3$ with $qx=py$. We take $1\le q<p$ and $\gcd(p,q)=1$.

For **every** such ratio with $p\le4096$ except $61/49$ and $4081/3841$,
the integer checks below give

$$
N_{p,q}(k)\le(3/2)^k\qquad(k\ge1).
$$

The two exceptions have the same exponential rate
$\rho=1.5061356795538388\ldots$, the root above $1$ of
$t^6-t^5-t^3-t+1$. See [Dilation.md](Dilation.md) for the general dilation
argument. The numerator cutoff matters. This finite comparison gives no
uniform bound on all ratios as the word length grows.

## How to reproduce the check

Run `python3 ratios.py` from this directory. The script uses Python's
standard library and integer arithmetic. It builds and verifies the
certificates again on every run. The default output is in
[ratios.log](ratios.log). This computation is independent of Lean.

| Class | Reduced ratios |
|---|---:|
| $2p\ge3q$ | 3,400,015 |
| $2p<3q$, at least one of $p,q$ even | 1,133,521 |
| Remaining ratios with no positive-length return | 550,965 |
| Positive integer upper certificates | 15,516 |
| Exceptional ratios | 2 |
| Total | 5,100,019 |

Each word lies between $2(4^k-1)/3$ and $4^k-1$. Thus the first class
admits at most the single pair of extremal words. In the second class any
even numerator or denominator must have exactly one factor of $2$, since
a word ends in $2$ or $3$. Two distinct solutions would give
$q(x-x')=p(y-y')$ with both differences nonzero. Each difference has
even $2$-adic valuation, by looking at the first differing low digit.
The two sides therefore have opposite valuation parity.

## Graph and certificate

Read the words from the most significant end. The balance $s=qX-pY$
of prefixes $X,Y$ starts at zero and changes to $4s+qa-pb$ on digits
$a,b$. A solution ends at zero. With $m$ digits still to come,
the bounds on their two values force

$$
-(3q-2p)/3\le s\le(3p-2q)/3.
$$

Indeed the two endpoints may even be multiplied by $1-4^{-m}$.
Inside this interval the script explores from zero and then backwards
to zero. Every returning walk survives both steps. Keeping digit
multiplicities, let $A_{t,s}$ count edges from $s$ to $t$. Then
$N_{p,q}(k)=(A^k)_{0,0}$.

Starting at the all-ones vector, the script raises any deficient entry
$w_i$ to $\lceil 2(Aw)_i/3\rceil$. It verifies $w>0$ and $2Aw\le3w$
entry by entry after the search. Failure to find a certificate within
the iteration budget stops the check. Across 547,456 certified states,
the largest weight was 48. Since the initial unit vector at zero is
bounded above by $w/w_0$, nonnegativity of $A$ gives the stated bound with
no prefactor.

As an additional check for $61/49$, the script verifies positive counts
at every state after 13 steps and the reverse inequality
$1000Aw\ge1506w$ for a positive integer vector. This already separates its
rate from $3/2$. For $4081/3841$ it checks all 144 states and all digit
labels against the interleaving of two copies of the 12-state graph.
The initial pair of balances is $(12,0)$ and each edge replaces
$(a,b)$ by $(b,a')$ along a labelled edge $a\to a'$ in the first graph.

## Collision count under this cutoff

Use the support convention of [Dilation.md](Dilation.md). A collision counts
once if one of its two ratios has reduced numerator at most 4096.
Writing $F_k$ for this count and using that note's stationary probabilities,

$$
F_k \sim \tfrac12\pi_0^2(1+\pi_{12}^2)\rho^{2k}.
$$

Indeed the two exceptional slices have sizes
$\binom{N_{61,49}(k)}2$ and $\binom{N_{4081,3841}(k)}2$. Their intersection
has at most $2^k$ members. All other slices together contribute
$O((9/4)^k)$, since their number is fixed and each contributes at most
$\tfrac12(3/2)^{2k}$. Both error terms are smaller in exponential rate
than $\rho^{2k}$.
