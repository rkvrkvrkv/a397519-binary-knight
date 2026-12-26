# Many factorizations with base-four digits 2 and 3

**Working paper · 26 December 2026 · Not peer reviewed**

Kirill Romashov set the research question and directed the project. ChatGPT developed the proof, code and exposition.

## Abstract

Consider the multiplication table of the $2^k$ integers whose base-four expansions have length $k$ and use only the digits 2 and 3. We construct entries with at least $k^{\rho-o(1)}$ distinct unordered representations for every sufficiently large $k$. The exponent $\rho=1.728647\ldots$ is the solution of $\zeta(\rho)=2$ in $(1,2)$. We give an explicit error term and a lower bound on the number of distinct entries that attain a given multiplicity. The construction uses ordered factorizations of an auxiliary integer to distribute two geometric sums between the two factors. Short overlaps between shifted copies control the base-four carries. A counting argument keeps the two output lengths equal.

## 1. Statements

For positive integers $k$ and $j$, write

$$
D_k=\left\{\sum_{i=0}^{k-1}x_i4^i:\ x_i\in\{2,3\}\right\},
\qquad
r_k(P)=\#\{(X,Y)\in D_k^2:\ X\le Y,\ XY=P\}.
$$

Thus a square contributes one representation from its equal factors. We study

$$
M(k)=\max_P r_k(P),\qquad P_j(k)=\#\{P:\ r_k(P)\ge j\}.
$$

All logarithms are natural. The symbols $\ll$ and $\gg$ denote one-sided bounds up to positive constants, and $\asymp$ denotes a two-sided bound. Subscripts indicate dependence on fixed parameters. Let $\rho$ be the unique real number greater than 1 such that

$$
\sum_{b=2}^{\infty}b^{-\rho}=1 .
$$

The sum is continuous and strictly decreasing for real exponents greater than 1. It diverges as the exponent decreases to 1 and is strictly less than $\sum_{b\ge2}1/(b(b-1))=1$ at 2. In particular $1<\rho<2$. The integer checks in Section 8 give $1.728647<\rho<1.728648$. For $y>1$ set

$$
\gamma=\frac{\rho}{2\rho-1},
\qquad F(y)=\left(\frac{y}{\ln y}\right)^\gamma .
$$

**Theorem 1.** There are absolute constants $C,c>0$ such that for every sufficiently large integer $k$, with $j_*=\lceil k^\rho\exp(-CF(\ln k))\rceil$, we have

$$
\boxed{\ M(k)\ge j_*,\qquad \ln P_{j_*}(k)\ge \exp(cF(\ln k)).\ }
\tag{1}
$$

**Theorem 2.** There are absolute constants $C_0,C_1>0$ such that for all sufficiently large integers $j$ and every integer $k\ge j^{1/\rho}\exp(C_0 F(\ln j))$,

$$
\boxed{\ \ln P_j(k)\ge \frac{k}{j^{1/\rho}}\exp(-C_1 F(\ln j)).\ }
\tag{2}
$$

For example, if $0<s<\rho$ is fixed and $j=\lceil k^s\rceil$, then $\ln P_j(k)\ge k^{1-s/\rho}\exp(-O_s(F(\ln k)))$. Also, removing duplicate entries from the unordered table costs at least $(j-1)P_j(k)$ entries, since each product counted by $P_j$ occurs at least $j$ times.

The construction with two copies per step gives $M(k)\gg k/\ln k$. We derive this benchmark below from the same finite bound that gives Theorems 1 and 2. Twelve copies already give a power strictly greater than one, up to a logarithmic factor. The exponent $\rho$ comes from allowing the number of copies to grow.

The interval decomposition in Section 2 is related to the construction of fair sums of dice in [1]. The arithmetic of ordered factorizations is studied in [2, 3]. The question here is how to turn those factorizations into different pairs in the restricted multiplication table while preserving the product and prescribing the exact length. We provide all the arguments needed for the lower bounds and make no claim of priority.

## 2. A product identity with many choices

Fix $m\ge2$ and put $q=m-1$. Let $a(m)$ be the number of ordered factorizations $m=b_1\cdots b_\ell$ with all $b_\nu\ge2$. Include the one-term factorization. Put $H_m=2a(m)$.

An ordered factorization gives a unique mixed-radix expansion of each integer $0\le j\le q$,

$$
j=\sum_{\nu=1}^{\ell}x_\nu r_\nu,\qquad
r_\nu=\prod_{\mu<\nu}b_\mu,\qquad 0\le x_\nu<b_\nu .
$$

Existence and uniqueness follow by successive division with remainder. Color the positions alternately $A$ and $B$, with either color first. Write $A$ and $B$ also for the sets of sums using only the positions of the respective colors, with zero allowed. Every $j$ has a unique decomposition $j=a_j+\delta_j$ with $a_j\in A$ and $\delta_j\in B$. Conversely every choice of one term from each set gives such a $j$, since the positions are disjoint.

This produces exactly $H_m$ different ordered pairs of sets. Indeed, the set containing 1 gives the first color. The least positive element of the other set, if it exists, is $b_1$. Otherwise $b_1=m$. Taking the image of both sets under $x\mapsto\lfloor x/b_1\rfloor$ removes the first position and leaves the same problem for $m/b_1$. Iteration recovers the factorization and coloring. We call one of these ordered pairs a choice at a step of the construction.

Write $S_m(x)=1+x+\cdots+x^{m-1}$. For an integer $d>q$ define

$$
\begin{aligned}
F_d(A,B)
 &=\left(\sum_{a\in A}4^{ad}\right)
   \left(\sum_{b\in B}4^{b(d+1)}\right)
   =\sum_{j=0}^q 4^{jd+\delta_j},\\
G_d(A,B)&=F_d(B,A)
   =\sum_{j=0}^q 4^{jd+j-\delta_j}.
\end{aligned}
\tag{3}
$$

In either sum, the exponents start at zero and all consecutive gaps lie in $[d-q,d+q]$. In particular the exponents are strictly increasing. The nonzero base-four digits of $F_d$ are all ones. Their positions recover $\delta_j$ in order, hence $A=\{j:\delta_j=0\}$ and $B=\{j:\delta_j=j\}$.

Multiplying the sums with step $d$ together, and doing the same for step $d+1$, gives

$$
\boxed{\ F_d(A,B)G_d(A,B)=S_m(4^d)S_m(4^{d+1}).\ }
\tag{4}
$$

The product is independent of the choice. The largest exponents in (3) are $qd+w$ and $qd+q-w$, respectively, where $w=\delta_q$. Interchanging the colors replaces $w$ by $q-w$.

**Example.** For $m=12$ there are eight ordered factorizations,

$$
(12),\ (2,6),\ (3,4),\ (4,3),\ (6,2),\
(2,2,3),\ (2,3,2),\ (3,2,2).
$$

Thus there are 16 choices. For $(2,3,2)$ with color $A$ first the place values are $1,2,6$, so $A=\{0,1,6,7\}$ and $B=\{0,2,4\}$. The sequence of $\delta_j$ is $(0,0,2,2,4,4,0,0,2,2,4,4)$ and $w=4$.

## 3. Carries and the ends of a word

We read an ordinary digit string with its most significant digit on the left. Multiplication by a sum of powers of 4 adds shifted copies of the original string. The following condition allows us to do this repeatedly.

**Lemma 1.** Take integers $h\ge0$ and $L\ge2h+2$. Let $X\in D_L$ start with $h$ threes and end with $h$ twos followed by a three. Let $e_0=0$ and $L-h\le e_{j+1}-e_j\le L$ for $0\le j<q$. Then

$$
X\sum_{j=0}^q4^{e_j}\ \in D_{L+e_q}.
$$

Its first $h+1$ digits and its last $h+1$ digits agree with the respective ends of $X$.

**Proof.** Number positions upwards from the least significant digit, starting at zero. Consecutive copies start at least $L-h\ge h+2$ positions apart, so no position belongs to three copies. A gap of $L$ gives adjacent copies without overlap. For a gap of $L-s$ with $1\le s\le h$, the first common position gives $3+3=6$, a digit 2 and carry 1. The next $s-1$ common positions each give $3+2+1=6$. At position $s$ of the higher copy, a single digit 2 absorbs the carry and becomes 3.

This last position precedes any overlap with the next copy. Hence the calculation applies successively from bottom to top. In the highest copy the changed positions are all at most $h$, strictly below its leading $h+1$ digits because $L-h-1\ge h+1$. The lowest copy keeps its last $h+1$ digits. No carry escapes the top. $\square$

## 4. Prescribing the length

We will use the identity (4) exactly $t$ times. The main point of the next calculation is to achieve **every** sufficiently large length, including lengths between consecutive powers of $m$. The shift at each step must work for many different sequences of choices.

Take $m\ge2$ and an even $t=2u\ge2$. For a target integer $k$ put $Q=m^t$, $K=k/Q$, and assume

$$
W=q\lceil\sqrt u\rceil,\qquad
h_0=2W+3q+2,\qquad K\ge8h_0 .
\tag{5}
$$

The parameter $W$ will bound the fluctuations of the two lengths. Define

$$
J=\left\lfloor\frac{K}{32m}\right\rfloor,\qquad
B_*=W+q+J+1,\qquad
h=h_0+(m+1)J .
$$

Here $K\ge56$ and $(m+1)J\le3K/64$, so $h\le 11K/64$. The parameter $J$ allows additional shifts that will yield distinct products. Setting $J=0$ throughout the construction would suffice for the two main theorems.

### 4.1. A base-$m$ correction

Define

$$
C_t=q\sum_{i=0}^{t-1}\lfloor iq/2\rfloor m^{t-1-i}+tq/2 .
$$

This is a nonnegative multiple of $q$ because $t$ is even. We have $C_t\le(Q-1)/2$. To see this, replace the floor by its argument and use

$$
q^2\sum_{i=0}^{t-1} i m^{t-1-i}=Q-1-tq .
$$

In fact multiplying the sum by $m-1$ gives $\sum_{r=1}^{t-1}m^r-(t-1)$, and multiplying once more gives the identity.

Choose the least integer $n_0\equiv k\pmod q$ satisfying

$$
 n_0\ge\frac{k+(Q-1)B_*-C_t}{Q}.
$$

Then $n_0\ge K$ and $n_0-2h-2\ge K/2$ by the bounds on $h,K$. Since $Q\equiv1\pmod q$, the number

$$
\Delta=\frac{Qn_0-(Q-1)B_*+C_t-k}{q}
$$

is an integer. The choice of $n_0$ gives $0\le\Delta<Q$ by comparison with $n_0-q$. Write $\Delta=\sum_{i=0}^{t-1}\beta_i m^{t-1-i}$ with $0\le\beta_i\le q$, allowing leading zeros. Put

$$
D_i=n_i+\lfloor iq/2\rfloor-B_*-\beta_i,\qquad
n_{i+1}=n_i+qD_i \qquad(0\le i<t).
\tag{6}
$$

Substituting $D_i$ makes the coefficient of $n_i$ equal to $m$. Iterating therefore gives

$$
n_t+tq/2=Qn_0-(Q-1)B_*+C_t-q\Delta=k.
$$

### 4.2. Keeping the exponents of successive steps apart

Set $z_0=z_t=0$ and independently choose integers $0\le z_i\le J$ for $0<i<t$. The actual shift parameter for (3) at step $i$ will be

$$
d_i=D_i+z_{i+1}-z_i .
\tag{7}
$$

First, $D_0\ge K-W-2q-J-1>mJ+2q$. The strict inequality follows from $W+4q+1\le2h_0\le K/4$ and $(m+1)J\le3K/64$. Next, (6) gives

$$
D_{i+1}-mD_i
=\lfloor(i+1)q/2\rfloor-\lfloor iq/2\rfloor+\beta_i-\beta_{i+1}
\ge-q .
$$

Thus every $D_i>mJ+2q$ by induction, and $d_i>q$. Moreover,

$$
D_{i+1}-J>q(D_i+J+1)\qquad(0\le i<t-1),
\tag{8}
$$

since the difference between the two sides is at least $D_i-mJ-2q$. All positive exponents in (3) at step $i$ lie in $[D_i-J,q(D_i+J+1)]$. These intervals are disjoint and occur in the order of the steps, uniformly in the allowed shifts.

## 5. Many representations and many products

Start with two words $X_0,Y_0$ of length $n_0$ satisfying the hypotheses of Lemma 1 with the chosen $h$. In the $(h+1)$st position from the left put 2 in $X_0$ and 3 in $Y_0$. In each word the other $n_0-2h-2$ positions are free.

At step $i$ choose a pair $(A_i,B_i)$ from Section 2. Write $w_i$ for its weight, and $R_i=\sum_{\nu<i}w_\nu$ for the accumulated weight before step $i$. Retain just the sequences of choices satisfying

$$
R_t=tq/2,\qquad |R_i-iq/2|\le W\qquad (0\le i\le t).
\tag{9}
$$

For each such sequence form

$$
X_{i+1}=X_i F_{d_i}(A_i,B_i),\qquad
Y_{i+1}=Y_i G_{d_i}(A_i,B_i).
$$

### 5.1. One sequence gives a valid pair

We claim that the lengths before step $i$ are

$$
n_i+qz_i+R_i,\qquad n_i+qz_i+iq-R_i,
$$

and all prescribed end digits are preserved. This holds at $i=0$. For the induction step put $T_i=R_i$ or $T_i=iq-R_i$ as appropriate. Each gap in (3) is $d_i+\varepsilon$ with $|\varepsilon|\le q$. Subtracting it from the current length gives the overlap

$$
 T_i-\lfloor iq/2\rfloor+B_*+\beta_i+mz_i-z_{i+1}-\varepsilon .
$$

By (9) this is at least $-W+B_*-J-q=1$ and at most

$$
W+1+B_*+q+mJ+q=h .
$$

Both current lengths are at least $n_0\ge2h+2$, since the $D_i$ are positive and $0\le R_i\le iq$. Lemma 1 applies. The lengths increase by $qd_i+w_i$ and $qd_i+q-w_i$, respectively. Substitution of (6) and (7) proves the induction. At step $t$ both lengths are $k$ by (9) and $z_t=0$. The prescribed digits in position $h+1$ from the left give $X_t<Y_t$.

### 5.2. Different sequences give different pairs for one product

For fixed $X_0,Y_0$ and $z=(z_0,\ldots,z_t)$, equation (4) gives the common product

$$
P=X_0Y_0\prod_{i=0}^{t-1} S_m(4^{d_i})S_m(4^{d_i+1}).
$$

Suppose two sequences satisfying (9) first differ at step $i$ and give the same unordered pair. Their smaller factors $X_t$ are equal. Cancel $X_0$ and the factors at all earlier steps in this integer equality. The two factors $F_{d_i}$ differ by Section 2. Take the least exponent $e$ where their base-four digits differ. By (8) all subsequent factors are 1 modulo $4^{e+1}$. Reduction modulo $4^{e+1}$ now contradicts the equality.

### 5.3. Different starting words and shifts give different products

Fix $Y_0$. If two products are equal, cancel $Y_0$ and reduce modulo $4^{D_0-J}$. All geometric sums are 1 modulo this power. Since

$$
D_0-J\ge n_0-W-2q-2J-1\ge n_0-h-1 ,
$$

we recover all digits of $X_0$ except possibly its already prescribed leading $h+1$ digits. Thus the two starting words $X_0$ are equal.

Cancel $X_0$. If the shift sequences differ, take the first difference at $z_{i+1}$. The earlier steps can be canceled, and the two values of $d_i$ differ. For the smaller value $d$, the product of the two geometric sums at that step is $1+4^d$ modulo $4^{d+1}$. For the larger value it is 1. Later steps contribute 1 on both sides by (8). This contradiction proves injectivity in $(X_0,z)$.

### 5.4. Counting sequences with equal final lengths

Choose $u=t/2$ independent uniform choices among the $H_m$ possibilities. The centered increments $w_i-q/2$ have mean zero by color symmetry and variance at most $q^2/4$. For $V_i=R_i-iq/2$,

$$
W^2\Pr\!\left(\max_{0\le i\le u}|V_i|>W\right)
\le \mathbb E V_u^2 \le uq^2/4 .
$$

Indeed, condition on the first $i$ increments on the event of first exit at $i$. The conditional second moment at $u$ is $V_i^2$ plus the variance of the remaining sum. Summing over these disjoint events gives the first inequality. By (5) at least three quarters of the sequences stay in the strip.

Let $N_s$ count those sequences that stay in the strip and end at $R_u=s$. There are at most $2W+1\le3W$ possible integer values of $s$. Choose two such sequences ending at the same $s$. Append to the first the reversal of the second with the colors exchanged at each step. The centered sums in the second half now trace those of the second sequence backwards to zero. This gives (9), and both original sequences can be recovered uniquely. By Cauchy–Schwarz the number obtained is at least

$$
 \sum_s N_s^2\ge\frac{(3H_m^u/4)^2}{3W}=\frac{3H_m^t}{16W}.
$$

Combining this count with Sections 5.1–5.3 gives the following **finite bound** for all parameters in (5).

$$
\boxed{\displaystyle
P_{\lceil 3H_m^t/(16W)\rceil}(k)
\ \ge\ 2^{n_0-2h-2}(J+1)^{t-1}
\ \ge\ 2^{K/2}(J+1)^{t-1}.}
\tag{10}
$$

The subscript counts representations guaranteed for each product. The right side counts distinct products, with one factor for the free digits of $X_0$ and one for the choices of $z$.

### 5.5. Fixed numbers of copies

For fixed $m$ let $\alpha_m=\ln H_m/\ln m$. For sufficiently large $k$ take the largest positive even $t$ satisfying (5). Then $K\asymp_m\sqrt t$ by (5) and its failure at $t+2$, since $h_0\asymp_m\sqrt t$. Consequently $t\asymp_m\ln k$ and $H_m^t=(k/K)^{\alpha_m}$. The threshold in (10) yields

$$
 M(k)\gg_m \frac{k^{\alpha_m}}{(\ln k)^{(\alpha_m+1)/2}} .
$$

For $m=2$ this gives $M(k)\gg k/\ln k$. For $m=12$ the exponent is $\ln16/\ln12>1$. The next step is to choose $m$ on a scale that depends on the desired multiplicity.

## 6. Finding integers with many ordered factorizations

The relevant large values of the ordered factorization function are classical. See in particular Theorem 3 of Deléglise, Hernane and Nicolas [3]. For completeness we prove the precise existence statement used here by a probability argument.

Write $E(y)=y^{1/\rho}/\ln y$ for $y>1$.

**Lemma 2.** There are absolute constants $c_2,C_2,C_3>0$ such that for every sufficiently large real $R$ there is an integer $m$ with

$$
 c_2 R\le\ln m\le C_2 R,\qquad
 \ln H_m\ge \rho\ln m-C_3E(R).
\tag{11}
$$

**Proof.** We use the elementary bound $\pi(x)\ll x/\ln x$ for the number of primes up to $x$. For an integer $n\ge2$, the product of the primes in $(n,2n]$ divides $\binom{2n}{n}\le4^n$. Thus the number in that interval is $O(n/\ln n)$. Summing over intervals with endpoints powers of two down to $\sqrt x$ and counting at most $\sqrt x$ smaller primes gives the stated bound.

Set $N=\lfloor R\rfloor$ and take independent random integers $B_1,\ldots,B_N$ with $\Pr(B_i=b)=b^{-\rho}$ for $b\ge2$. The defining equation for $\rho$ makes this a probability distribution. Let $Z=\prod_i B_i$. We have $\ln Z\ge N\ln2$ and

$$
 \mathbb E\ln Z=N\sum_{b\ge2} b^{-\rho}\ln b=O(N).
$$

For a prime $p$ let $v_p(z)$ be its exponent in $z$. Each prime power $p^i$ with $i\ge1$ divides $B_1$ with probability $p^{-i\rho}\zeta(\rho)=2p^{-i\rho}$. Hence

$$
 \mu_p=\mathbb E v_p(Z)=\frac{2N}{p^\rho-1}.
$$

We bound the number of likely values of $Z$ by using auxiliary geometric distributions of means $\mu_p$. For an integer $z\ge1$ define the weight

$$
 \omega(z)=\prod_p \frac{1}{1+\mu_p}
       \left(\frac{\mu_p}{1+\mu_p}\right)^{v_p(z)} .
$$

This product is positive since $\sum_p\mu_p<\infty$ and $z$ has finite prime support. Also $\sum_z\omega(z)\le1$. Indeed, summing over integers supported on a finite set of primes gives one geometric series of mass 1 for each prime in the set, and factors at most 1 for the other primes. Enlarge the finite set to exhaust the primes. We need no independence between the actual exponents in $Z$. By linearity and monotone convergence,

$$
 \mathbb E[-\ln\omega(Z)]
 =\sum_p\left[\ln(1+\mu_p)+\mu_p\ln(1+1/\mu_p)\right].
\tag{12}
$$

To estimate this sum put $x=N^{1/\rho}$. The bracket with argument $\mu$ is $O(1+\ln\mu)$ for $\mu\ge1$ and $O(\mu(1+|\ln\mu|))$ for $0<\mu\le1$, by $\ln(1+t)\le t$. Also $\mu_p\asymp(x/p)^\rho$.

* The primes up to $\sqrt x$ contribute $O(\sqrt x\ln N)$.
* In $(2^{-l-1}x,2^{-l}x]$ restricted to $p>\sqrt x$, the bracket is $O(1+l)$ and the number of primes is $O(2^{-l}x/\ln x)$.
* In $(2^l x,2^{l+1}x]$, the bracket is $O((1+l)2^{-\rho l})$ and the number of primes is $O(2^l x/\ln x)$.

Summing both families for integers $l\ge0$ gives $O(x/\ln x)=O(E(R))$ in (12), since $\rho>1$.

By Markov's inequality, with probability at least $1/2$ both $\ln Z\le C_2R$ and $-\ln\omega(Z)\le C_3E(R)$ hold, on taking the constants large enough to make each failure probability at most $1/4$. There are at most $\exp(C_3E(R))$ integers with weight at least $\exp(-C_3E(R))$. Thus some $m$ in the required size range has probability at least $\tfrac12\exp(-C_3E(R))$, where the lower size bound follows from $\ln Z\ge N\ln2$.

Each ordered factorization of $m$ with exactly $N$ factors occurs with probability $m^{-\rho}$. Since $H_m$ counts twice the number of factorizations of all lengths, $H_m m^{-\rho}\ge2\Pr(Z=m)$. This proves (11). $\square$

## 7. Proofs of the main theorems

**Proof of Theorem 2.** Put $y=\ln j$ and $R=F(y)$. The reason for this choice is that $R^{2-1/\rho}=y/\ln y$, so

$$
 \frac{y}{R}E(R)=R\frac{\ln y}{\ln R}\asymp R .
\tag{13}
$$

In particular $R=o(y)$ and $\ln y=o(R)$. Apply Lemma 2 at this $R$ and let $D>0$ be a fixed constant to be chosen. For the resulting $m$ take the least positive even integer $t$ with $t\ln m\ge y/\rho+DR$. Then

$$
 y/\rho+DR\le \ln Q=t\ln m<y/\rho+(D+2C_2)R .
\tag{14}
$$

For every fixed $D$ and all sufficiently large $y$ we have $t\le 2y/(c_2R)$ by (11) and (14). Thus the constants in the next estimates can be taken independently of $D$, though the starting value of $y$ may depend on it. From (5),

$$
 \ln W\le C_2R+O(\ln y),\qquad
 \ln h_0\le C_2R+O(\ln y).
$$

Now (11), (13) and (14) give an absolute $C_4$ such that

$$
\begin{aligned}
 \ln\left(\frac{3H_m^t}{16W}\right)
 &\ge \rho t\ln m-C_3tE(R)-\ln(16W/3)\\
 &\ge y+\rho D R-C_4R .
\end{aligned}
$$

Fix $D>C_4/\rho$, then choose $C_0>D+3C_2+2$. For every $k$ in Theorem 2, (14) gives $\ln K\ge (C_0-D-2C_2)R$. This implies $K\ge8h_0$ for large $y$, as required by (5). The threshold in (10) is at least $j$. Since $P_j(k)$ is nonincreasing in $j$, we obtain

$$
 \ln P_j(k)\ge \tfrac12(\ln2)K
 \ge \frac{\ln2}{2}\frac{k}{j^{1/\rho}}
             \exp(-(D+2C_2)F(y)).
$$

Increasing the constant in the exponent gives (2). $\square$

**Proof of Theorem 1.** Put $Y=\ln k$ and choose $j_*$ as in Theorem 1. For any fixed $C>0$, as $k$ tends to infinity,

$$
 \ln j_*=\rho Y-CF(Y)+o(1),\qquad
 \frac{F(\ln j_*)}{F(Y)}\longrightarrow\rho^\gamma .
$$

Indeed $F(Y)=o(Y)$, so the unrounded threshold tends to infinity and $\ln j_*/Y\to\rho$. Choose $C$ so large that

$$
        C/\rho>(\max(C_0,C_1)+1)\rho^\gamma .
$$

Then $Y-(\ln j_*)/\rho\ge C_0F(\ln j_*)$ for all sufficiently large $k$, and Theorem 2 applies. Moreover

$$
 Y-(\ln j_*)/\rho-C_1F(\ln j_*)\ge cF(Y)
$$

for some absolute $c>0$. Equation (2) now gives the second assertion in (1). In particular at least one such product exists, proving the first assertion. $\square$

## 8. Examples and reproducibility

The proof is independent of the numerical checks. The accompanying [Python program](radices.py) uses the standard library of Python 3.9 or later. Run it from this directory with

~~~sh
python3 -B radices.py
~~~

It reconstructs the data and compares them with [radices.json](radices.json). An optional `--write` argument replaces the reference file with a new computation.

### 8.1. A certificate with 24 pairs per product

The last record of `tests` uses $m=12$, $t=2$ and $k=65681$. The initial length is 484, $h=70$, $W=11$, $(D_0,D_1)=(456,5470)$ and $z_1$ is either 0 or 1. Each starting word has 342 free digits. The check uses all twos for the free digits of $Y_0$ and, separately, all twos or all threes for those of $X_0$.

The field `letters12` lists the 16 choices in (3). Each of the 24 rows in `paths` specifies two zero-based indices into that list. Use shifts $456+z_1$ and $5470-z_1$ in order. This recovers 24 different unordered factor pairs for each of four different products. Additional representations could exist. One can also check the count of 24 from the 16 weights alone, by counting ordered pairs of weights adding to 11 with their multiplicities.

### 8.2. What the program checks

To compute $H_m$ when $m=\prod_p p^{e_p}$ is large, let $f_i$ count ordered factorizations into exactly $i$ factors greater than one. Distributing the prime exponents among $l$ slots, with ones allowed, and then classifying by the nonunit slots gives the triangular system

$$
\prod_{p\mid m}\binom{e_p+l-1}{e_p}
     =\sum_{i=1}^l\binom{l}{i} f_i,\qquad
H_m=2\sum_{i=1}^{\sum_p e_p} f_i.
$$

* The field `rho` bounds $\sum_{b\ge2} b^{-s}$ at two dyadic exponents $s$ strictly between 1.728647 and 1.728648. Both are written over the common denominator $2^{24}$. Up to $N=8192$ the program uses repeated square roots of $1/b$, multiplication according to the binary digits of $s-1$, and outward rounding on the grid of mesh $10^{-24}$. Integrals starting at $N+1$ and $N$ bound the tail from below and above. At the smaller exponent the lower bound exceeds 1, and at the larger the upper bound is less than 1.
* The program checks 13,230 instances of Lemma 1 with four copies and 11,160 parameter sets for the length calculation. It counts the sequences in (9) by dynamic programming for several $m$ at $t=2,14,50$, with direct enumeration for small cases.
* Across 11 complete examples the program verifies 2,368 representations in integer arithmetic. It checks the digits and both ends at each step, the final lengths and products, distinct pairs for fixed parameters, and distinct products as the tested starting words and shifts vary within each example.

### 8.3. Scope of the Lean checks

The formal files use Lean 4.19.0 and its standard library. The axiom reports for the checked theorems list only `propext`, `Quot.sound` and `Classical.choice`. From the directory containing this paper, a POSIX shell can run

~~~sh
set -e
cd formal
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
LEAN_PATH="$tmp" lean -j1 -o "$tmp/Overlap.olean" Overlap.lean
LEAN_PATH="$tmp" lean -j1 Radices.lean
LEAN_PATH="$tmp" lean -j1 Weights.lean
~~~

[Radices.lean](formal/Radices.lean) imports [Overlap.lean](formal/Overlap.lean). Its recursive product `mix` alternates the two shift parameters as the list of radices is processed. Theorems `exchange` and `recover` verify (4) and recovery of the colored factorization. Theorems `glue_many`, `expand` and `radix_step` treat the carries, gap bounds and the passage from one word to the next. Theorem `schedule_injective` proves injectivity of the first multiplier for a fixed sequence of separated steps. The choice of parameters, the count of distinct products, the probability arguments and the asymptotic estimates are proved in this paper.

[Weights.lean](formal/Weights.lean) verifies a separate property of the weights in (3). For an ordered factorization starting with color $A$ and radices $b,c$, the first two positions give $w=b(c-1)+bcw'$ with $w'$ the tail weight. Thus $(2,2)$ requires $w\equiv2\pmod4$ and $(4,2)$ requires $w\equiv4\pmod8$. These two starts cannot occur at the same weight. The file proves the resulting discrete induction bound `MixedWeights.concentration` subject to its explicit `Potential` hypothesis. The lower bounds in this paper do not use that hypothesis. The Python program independently compares the recursion with direct enumeration for all 48,613 ordered factorizations with $2\le m\le1000$.

## 9. Limits and open questions

Theorem 1 implies $\liminf_{k\to\infty} \ln M(k)/\ln k\ge\rho$. The construction gives no matching upper bound on the full multiplication table. An elementary upper bound is $M(k)\le\exp(O(k/\ln k))$. Indeed every product is below $16^k$, and its divisor count bounds the number of possible first factors. Primes at most $\sqrt k$ contribute at most $(1+k\ln16/\ln2)^{\sqrt k}$ to that count. The sum of the exponents of larger primes is at most $2k\ln16/\ln k$, and each exponent $e$ contributes a factor $e+1\le 2^e$.

Three questions remain open in this analysis.

1. Is $M(k)$ bounded above by a polynomial in $k$?
2. Can the exponent $\rho$ be exceeded, or can the term $CF(\ln k)$ in (1) be reduced?
3. For fixed $0<s<\rho$, what is the growth rate of $\ln P_{\lceil k^s\rceil}(k)$ when all representations in the table are allowed?

## References

1. Ian Morrison, [Sacks of Dice with Fair Totals](https://doi.org/10.1080/00029890.2018.1473699), *The American Mathematical Monthly* **125** (2018), 579–592. The ordered factorization construction for uniform sums is related to the interval decomposition in Section 2.
2. Martin Klazar and Florian Luca, [On the maximal order of numbers in the “factorisatio numerorum” problem](https://arxiv.org/abs/math/0505352), arXiv:math/0505352. This paper studies the maximal order of the number of ordered factorizations.
3. M. Deléglise, M. O. Hernane and J.-L. Nicolas, [Grandes valeurs et nombres champions de la fonction arithmétique de Kálmar](https://arxiv.org/abs/math/0702222), arXiv:math/0702222, [Theorem 3](https://arxiv.org/pdf/math/0702222#page=17). This gives sharp order estimates for the logarithmic deficit of large values of the ordered factorization function.
