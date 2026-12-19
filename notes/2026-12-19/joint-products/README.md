# Counting two digits at once in a multiplication table

**Kirill Romashov research project · 19 December 2026 · Working note for independent review**

Kirill Romashov posed and directed the project. OpenAI’s ChatGPT developed the arguments, code and exposition. The note extends the [18 December manuscript](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/c6a2a42abbf491c2f10ffb29160d2461326106a2/notes/2026-12-18/digit-products). The base-four collision bound for digits 2 and 3 is formalized separately in Lean 4. The proof for all bases below is a written argument. It does not depend on the finite checks. No priority claim is made.

[Paper · PDF](Digit-Products-III.pdf) · [Lean 4 proofs and build](formal/) · [Uniform finite bound](Addendum.md) · [Length-15 certificate](sidon15.json) · [Review question #3](https://github.com/rkvrkvrkv/a397519-binary-knight/issues/3)

## Result

Fix a base $b\ge 3$ and two digits $0\le d<e<b$. Let $A_k$ consist of positive integers with exactly $k$ base-$b$ digits drawn from $\{d,e\}$, with no leading zero. Write $N=|A_k|$, either $2^k$ or $2^{k-1}$. Let $r(z)$ count **unordered** pairs with product $z$, including squares. Put

$$
C_k=\sum_z\binom{r(z)}2,\qquad T_k=\max_{1\le x<b^k}\tau(x),
$$

where $\tau$ counts the positive divisors. We obtain the following bound.

$$
\boxed{C_k \ll_b T_k\,\tau(b^k)\,(2\sqrt 3)^k=(2\sqrt 3)^k\exp(o(k)).}
$$

The implied constant depends only on the base. The [written addendum](Addendum.md) further gives $C_k<33 T_k(2\sqrt 3)^k$ uniformly, by using the common low digits of the four words. This reduces the earlier exponential base $2\sqrt{2\varphi}=3.59781\ldots$, with $\varphi=(1+\sqrt5)/2$, to $2\sqrt 3=3.46410\ldots$. The proportion of pairs with a second representation is at most $(\sqrt3/2)^k\exp(o(k))$. Indeed, at most $2C_k$ pairs have this property. Also $0\le\binom{N+1}{2}-|A_kA_k|\le C_k$.

The key is to count two choices together. After grouping by the largest word and two signs, two free digits offer four combinations. The product identity allows at most **three**. A separate delayed constraint controls the positions left over when one word has already been determined.

## 1. Normalization and orientation

For $d>0$ leave the words unchanged. If $d=0$, divide each word by $e$ and remove its trailing base-$b$ zeros. The resulting word uses digits $0,1$ and ends in 1. Knowing $k$ and the new length recovers the original. In an equality of two products, the total number of stripped zeros on both sides agrees since the trimmed factors are units modulo $b$. Thus every original collision maps injectively to a collision among the new words.

Let $l\le k$ be the length of the largest resulting word, and pad the other words on the left with zeros when trimming was necessary. We now have four length-$l$ strings in the same alphabet $\{d_0,d_0+g\}$, with $d_0=d,g=e-d$ for $d>0$ and $d_0=0,g=1$ in the trimmed case. None is divisible by $b$.

Write the equality as $XW=UV$, where $X$ is largest. Distinct representations cannot share a factor, so $X>\max(U,V)\ge\min(U,V)>W$. The middle words can be equal. Orient them to minimize the reduced numerator of $X/U$, breaking ties deterministically. Write

$$
X=pa,\qquad U=qa,\qquad V=pc,\qquad W=qc,\qquad (p,q)=1.
$$

Here $p>q$ and $a>c$. The other numerator is $a/\gcd(a,c)$, so $p\le a$ and $p^2\le X<b^l$. Let $n$ be the number of digits of $p$ and $m=l+1-n$. Then $1\le n\le m$.

Two different words differ by $g b^i u$ with $u\equiv\pm1\pmod b$, where $i$ is the first differing position from the right, numbered from zero. Use this fact in

$$
\frac{q}{p}=\frac{U-W}{X-V},\qquad \frac ca=\frac{V-W}{X-U}.
$$

In either fraction a nonzero difference between the two powers of $b$ would make the reduced numerator or denominator divisible by $b$, which is impossible since it divides a word. The remaining factors are units modulo $b$. Consequently $p,q$ and both terms of the **reduced** fraction $c/a$ are units modulo $b$. Their ratios satisfy $q/p\equiv\sigma$ and $c/a\equiv\tau_0\pmod b$ with $\sigma,\tau_0\in\{-1,1\}$. This argument works for composite bases.

Fix $X,p,\sigma,\tau_0$ and the largest $s$ with $b^s\mid q-\sigma p$. We have $1\le s\le n$, since $0<|q-\sigma p|<2b^n$. We count the remaining choices in this group.

## 2. At most three children

Read the bottom $n$ positions of $U,V$ together. Their first $s$ positions give at most $2^s$ possibilities since $U\equiv\sigma X\pmod{b^s}$. At any position $i$, compare two continuations of a common lower prefix, using primes for the second continuation. Exactly

$$
W-W'=(V/X)(U-U')+(U'/X)(V-V').
$$

Both fractional coefficients have denominators coprime to $b$ after reduction. Divide by $g$ and clear these denominators. This shows that $(W-W')/g$ is divisible by $b^i$, so the lower $i$ digits of $W,W'$ agree. For a word $Y$ write $y_i$ for its digit normalized to 0 or 1 by subtracting $d_0$ and dividing by $g$. Reducing the divided identity one position further gives

$$
w_i-w_i'\equiv\tau_0(u_i-u_i')+\sigma(v_i-v_i')\pmod b.
$$

Thus $w_i$ is an affine function modulo $b$ of the two new bits. On the full binary square the right side, up to translation, assumes three distinct residues since $b\ge3$. Only two residues are available for $w_i$. Hence at most three children occur. There are at most $2^s3^{n-s}$ joint prefixes.

**A sharp local example.** In the trimmed alphabet $\{0,1\}$ with $b=4$, set $p=257$, $a=65537$, $q\in\{5,21\}$, $c\in\{1,17\}$. The first two low positions of $U,V$ are fixed. At position 2 three combinations work. The fourth gives $W=21\cdot17=357$, whose digit at position 2 is 2. Padding the *right* of each trimmed word to length 13 recovers valid original equalities for all three choices.

## 3. The possible cost of a nonunit

Set $D=\gcd(X,b^l)$ and let $h$ be least with $D\mid b^h$, so $0\le h\le l$. For one joint prefix there are at most $2^h$ choices of $q$. In fact, a further $h$ digits of $U$ determine it. If $n+h\le l$ and two such longer prefixes agree, then $b^{n+h}\mid X(q-q')$ because $pU=Xq$. As $\gcd(X,b^{n+h})\mid D\mid b^h$, we get $b^n\mid q-q'$ and hence $q=q'$. When $n+h>l$, reading the entire word suffices.

This cost cancels on summing over $X$. Choose $J=0$ if $g=1$, and $J=g$ otherwise. For any fixed $D$, two distinct possible $X$ first differing at $i$ satisfy $D\mid g b^i$, by the difference property and $D\mid b^l$. Now $\gcd(D,g)\mid b^J$ since all its prime factors divide $b$ and each exponent is at most $g$. Therefore $D\mid b^{i+J}$ and $i\ge h-J$. The words share the bottom $\max(0,h-J)$ digits. Thus

$$
\sum_{X:\gcd(X,b^l)=D} 2^h\le 2^{l+J}.
$$

There are at most $\tau(b^l)$ choices of $D$. For base four with digits 2 and 3 only $D=1,2$ occur.

**Why the correction matters.** Take base six, digits 1 and 3, $X=992205$, $p=85$, $a=11673$. Both $q=29$ and $q=77$ give valid words $U=aq$ with identical bottom three digits. Here $D=9$ and $h=2$. Five digits distinguish them. This tests the prefix implication in isolation, without requiring the existence of $V,W$.

## 4. The remaining digits

Fix a joint prefix and one $q$. The bottom $m$ digits of $V$ determine $c$, since $p$ is a unit modulo $b$ and $0<c<b^{l+1-n}=b^m$. We only have to encode $r=m-n$ more positions.

Put $z_j=w_j-\sigma v_j$. For any two different continuations,

$$
p\sum_j(z_j-z_j') b^j=(q-\sigma p)\sum_j(v_j-v_j')b^j .
$$

If the first difference of $v$ is at $i$, the first difference of $z$ is exactly at $i+s$. Indeed, after removing $b^i$ the last sum is a unit modulo $b$, and each nonzero coefficient difference on the left has magnitude at most 2, strictly below $b$.

Consider the tree of extendible prefixes of these $r$ digits. At a split at $i$ each child has a fixed value of $z_{i+s}$, and the two values differ. Only the middle of the three possible values permits both digits $v_{i+s}$. Choose a child which forces the later digit and assign that edge label 1. Assign the other edge label 0. Label any sole child 0. These labels reconstruct a path and no two 1s can be $s$ apart.

Within each residue class modulo $s$, pair consecutive positions disjointly from the beginning. There are $j\le s$ unmatched positions in total. Each pair allows at most three patterns. Thus the tail has at most

$$
3^{(r-j)/2}2^j\le (\sqrt3)^r(2/\sqrt3)^s
$$

possibilities. This deliberately uses only disjoint pairs of constraints, avoiding any asymptotic estimate for Fibonacci numbers.

## 5. Summation

For fixed $X,p,\sigma,\tau_0,s$ the preceding three counts multiply to at most

$$
2^s3^{n-s}\,2^h\,(\sqrt3)^{m-n}(2/\sqrt3)^s
=2^h(\sqrt3)^{l+1}\left(\frac{4}{3\sqrt3}\right)^s.
$$

The delay weights sum to a constant. There are four sign choices and at most $T_k$ divisors $p$ of $X$. By Section 3, the contribution for each $l$ is bounded by

$$
4\sqrt3\cdot 2^J\cdot\frac{4}{3\sqrt3-4}
\;T_k\,\tau(b^l)\,(2\sqrt3)^l.
$$

Sum the geometric series over $1\le l\le k$ and use $\tau(b^l)\le\tau(b^k)$. Finally $\tau(b^k)$ grows at most polynomially in $k$ for fixed $b$, and $T_k=\exp(o(k))$. For the latter, for any $\epsilon>0$ and prime $P\ge2^{1/\epsilon}$ we have $j+1\le P^{\epsilon j}$. The finitely many smaller primes contribute a bounded product of suprema of $(j+1)/P^{\epsilon j}$. This gives $\tau(x)\ll_\epsilon x^\epsilon$ and completes the proof.

## 6. Which alphabets admit a square collision?

**Proposition.** Among all bases $b\ge3$ and two-digit alphabets, only base three with digits 1 and 2 admits a nonconstant geometric progression of three words of the same length. In that alphabet such progressions occur for infinitely many lengths.

The [classification](formal/ZeroAlpha.lean) and [infinite family](formal/Ternary.lean) are also verified in Lean 4 for the indicated full range of alphabets.

**Bases at least four.** Suppose $X>Y>Z$ belong to the original $A_k$ and $XZ=Y^2$. The ratio of their gaps is

$$
\frac{X-Y}{Y-Z}=\frac YZ=\sqrt{X/Z}>1.
$$

This time use the **highest** differing position. For a difference of two words with highest differing position $t$, its absolute value $\Delta$ satisfies

$$
\frac{(e-d)(b-2)b^t}{b-1}<\Delta<\frac{(e-d)b^{t+1}}{b-1}.
$$

Indeed the leading contribution is $(e-d)b^t$ and the remaining digits contribute at most $(e-d)(b^t-1)/(b-1)$ in absolute value. Let $t$ be this position for $X,Y$ and $u$ for $Y,Z$. They cannot coincide, as the same digit of $Y$ would have to be $d$ in $X>Y$ and $e$ in $Y>Z$. The bounds and $X-Y>Y-Z$ therefore imply $t>u$. Dividing the lower bound for $X-Y$ by the upper bound for $Y-Z$ gives a ratio strictly greater than $(b-2)b^{t-u-1}\ge b-2$. But $X/Z<b$ by equal length, and $\sqrt b\le b-2$ for $b\ge4$. This is a contradiction.

**Any alphabet containing zero.** Apply Section 1 to $XZ=Y^2$. The three trimmed factors, still distinct, use bits 0 and 1 and are all 1 modulo $b$. Retain the names $X,Y,Z$ for them. Let $i$ be the lowest position where their bits are not all equal, padding on the left if necessary. Divide $Z(X-Y)=Y(Y-Z)$ by $b^i$ and reduce modulo $b$. This gives $x_i+z_i\equiv 2y_i\pmod b$. Since these are binary digits and $b\ge3$, the equality is exact and all three bits agree. This is impossible.

**The exception.** In base three,

$$
(11121121)_3\,(21111211)_3=(12212222)_3^2,
\qquad 3364\cdot5476=4292^2=18{,}421{,}264.
$$

Repeating each eight-digit block $j$ times multiplies each factor by the same $\sum_{a=0}^{j-1}3^{8a}$. This gives a collision at every length $8j$ for $j\ge1$.

**Energy identity.** Let $C^{(3)}$ count collisions using three distinct words and $C^{(4)}$ those using four, so $C_k=C^{(3)}+C^{(4)}$. The ordered count $E_\times=\#\{(x,y,u,v)\in A_k^4:xy=uv\}$ satisfies

$$
E_\times=2N^2-N+8C_k-4C^{(3)}.
$$

Equal unordered pairs contribute $2N^2-N$. Two different representations give eight ordered comparisons, or four if one representation is a square. Thus outside the exceptional alphabet we have the exact identity $E_\times=2N^2-N+8C_k$.

## 7. Extracting a large multiplicative Sidon subset

A multiplicative Sidon set has distinct products for all unordered pairs, including squares. Select each word independently with probability $\theta$. A collision uses four different words unless one pair is a square. We have $C^{(3)}\le N T_{2k}$, by fixing the squared word and counting possible divisors of its square. Delete a word from each surviving conflict, as necessary. The expected number left is at least

$$
N\theta-C^{(3)}\theta^3-C^{(4)}\theta^4.
$$

Take $\theta=\min(1,(N/(4C^{(3)}))^{1/2},(N/(4C^{(4)}))^{1/3})$, ignoring zero denominators. At least one choice leaves $N\theta/2$ or more words. Outside the exceptional alphabet one can omit the square term and use $N\theta-C_k\theta^4\ge 3N\theta/4$. In particular for these alphabets the maximum size $S_k$ satisfies

$$
S_k\ge \frac{3N}{4}\min\left(1,\left(\frac{N}{4C_k}\right)^{1/3}\right)
\qquad (C_k>0),
$$

and $S_k=N$ when $C_k=0$. In **every** alphabet we have $N^{1/k}\to2$, $T_{2k}^{1/k}\to1$, and $\limsup C_k^{1/k}\le 2\sqrt3$. Taking roots in the general deletion bound therefore gives

$$
\liminf_{k\to\infty} S_k^{1/k}\ \ge\ (8/\sqrt3)^{1/3}=1.66536\ldots .
$$

This is a consequence of a standard random deletion argument. It does not assert that a positive fraction of the full alphabet survives.

**A complementary obstruction for digits 2 and 3 in base four.** The [15 December construction](https://github.com/rkvrkvrkv/a397519-binary-knight/blob/c6a2a42abbf491c2f10ffb29160d2461326106a2/formal/Collision.lean#L351-L365) supplies at least $5(3/2)^{k-16}$ distinct pairs $(x_i,y_i)$ with $49x_i=61y_i$ for $k\ge16$. The pairs share no words. Indeed the largest to smallest word ratio is $3/2<(61/49)^2$, so an upper endpoint can never be a lower endpoint. If two whole pairs survive, then $x_i y_j=x_j y_i$ contradicts the Sidon property. Hence

$$
2^k-S_k\ge 5(3/2)^{k-16}-1.
$$

### Exact finite example

For the base-four digits 2 and 3, form one hyperedge from the distinct words involved in each collision. A deletion set must meet every hyperedge, and that condition is sufficient. Split the hypergraph into connected components, which admit independent optima. In a component, choose one edge and branch on which of its words is removed. If one word meets all the remaining edges met by another, the former can replace the latter. The recursion ends with cost zero when no edges remain.

| Length | Words | Collisions | Nonempty components | Minimum deletions | Maximum Sidon size |
|---:|---:|---:|---:|---:|---:|
| 7 | 128 | 1 | 1 | 1 | 127 |
| 8 | 256 | 3 | 2 | 2 | 254 |
| 9 | 512 | 4 | 2 | 3 | 509 |
| 10 | 1,024 | 19 | 7 | 13 | 1,011 |
| 11 | 2,048 | 21 | 7 | 12 | 2,036 |
| 12 | 4,096 | 58 | 10 | 29 | 4,067 |
| 13 | 8,192 | 68 | 14 | 30 | 8,162 |
| 14 | 16,384 | 239 | 26 | 79 | 16,305 |
| 15 | 32,768 | 273 | 45 | 107 | 32,661 |

**Why 106 deletions cannot work at length 15.** The [certificate](sidon15.json) contains 51 grids using disjoint words. Each rectangle has equal diagonal products. For an $r$-row, $n$-column grid, two rows may both survive in at most one common column. A column retaining $u$ cells uses $\binom u2\ge u-1$ such row pairs. Hence at most $n+\binom r2$ cells survive. Fifty two-row grids force 100 deletions altogether. A $3\times5$ grid forces seven more. This lower bound needs no optimization or assumption about completeness of enumeration. For sufficiency, the [checker](certify.py) in full mode verifies all 273 equalities by sparse enumeration and checks that the listed 107 deletions hit them all.

**What survives the transfer from computational optimization.** Counting conflicts alone can mislead. At length 11 there are two more collisions than at length 10, yet one fewer deletion suffices. The common technique in both parts of this note is to group dependent choices before counting, then certify what each group can achieve. Kirill’s experiments with constrained optimization during ICPC 2026 motivated this transfer. All examples here are standalone arithmetic examples.

## Reproduction and limits

Run these commands from this directory using Python 3.10 or later. No third-party packages are required.

```sh
python3 check.py
python3 check.py --extended
python3 sidon.py --stop 15
python3 sidon.py --stop 10 --list
python3 certify.py --full
python3 products.py --grid --branches
```

The standalone program `products.py` provides another comparison of product and ratio counts. Run `python3 certify.py` to check just the short lower-bound certificate.

The extended grid covers 2,280 choices of base, alphabet and length for $3\le b\le12$ and $1\le k\le8$. It enumerates 10,386,150 pairs with repetition, finds 20,908 collisions and compares the *sets* of collisions against an independent enumeration by equal ratios. It also checks the prefix and tail claims, the square restriction, and the ordered energy identity. Separate fixtures exercise the three-child example and the composite-base correction, neither of which is triggered by the small grid. Each reported collision counts two different unordered representations of one product, even when the same product gives several collisions.

For the Sidon table, the sparse enumeration uses the small numerator argument from Section 1. It is checked against full multiplication tables through length 10. For every component involving at most 15 words the minimum deletion count is independently checked by enumerating subsets. Larger components use the exact recursion above. A separate numerical check, `python3 sidon.py --stop 15 --milp`, needs SciPy with HiGHS. It uses the same collision list and solves a single integer program at each length. Its objective and dual bound agree with the exact recursion through length 15. Finite tests leave open the optimal exponential base for $C_k$, the true order of $S_k$, and whether one product ever has three representations in the specific base-four alphabet.

## Background and attribution

- [Romashov project, 18 December draft](https://github.com/rkvrkvrkv/a397519-binary-knight/blob/c6a2a42abbf491c2f10ffb29160d2461326106a2/notes/2026-12-18/digit-products/Digit-Products-Proof-EN.pdf), §§1–6. Supplies the earlier bound and the fixed-ratio delay argument. This note combines joint prefix counting, a divisor-class correction for nonunits, and a disjoint pairing of tail constraints.
- W. C. Abram, A. Bolshakov and J. C. Lagarias, [Intersections of multiplicative translates of 3-adic Cantor sets II](https://arxiv.org/abs/1508.05967), proof of Theorem 6.2. A related binary encoding is used for a fixed multiplier in a 3-adic setting.
- K. Soundararajan and M. W. Xu, [Central limit theorems for random multiplicative functions](https://arxiv.org/abs/2212.06098), Lemma 3.4. The parametrization of an equality of products by reduced ratios is classical.
- Y. Jing and A. Mudgal, [Finding large additive and multiplicative Sidon sets in sets of integers](https://doi.org/10.1007/s00208-024-02932-7), §6. Related random deletion methods. We count only nontrivial conflicts and charge repeated factors separately.
- N. McNew, [On sets of integers which contain no three terms in geometric progression](https://arxiv.org/abs/1310.2277), studies density questions for integer sets. K. Cui, W. Ma and K. Jiang, [Geometric progressions meet Cantor sets](https://doi.org/10.1016/j.chaos.2022.112567), study intersections of progressions with Cantor sets. Section 6 concerns equal-length words in a fixed alphabet.
- H. Liu and P. P. Pach, [The number of multiplicative Sidon sets of integers](https://arxiv.org/abs/1808.06182). Background for the unrestricted interval problem. The restriction here to fixed-length two-digit words is essential to the proof.
