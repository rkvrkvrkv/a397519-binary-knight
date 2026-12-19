# Product collisions across bases and a family with exact growth

**Digit products IV · Kirill Romashov research project · 19 December 2026**

[Paper (PDF)](Digit-Products-IV.pdf) · [Lean 4](formal/) · [Verification log](formal/check.log) · [Exact family](validation/Dilation.md) · [Finite comparison](validation/Ratios.md) · [Written upper bounds](bounds/AllBasesBoundary.md) · [По-русски](README-RU.md)

Kirill Romashov posed and directed this project. OpenAI’s ChatGPT developed the arguments, code and exposition. This working note extends [Digit products III](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/360720f6da7df79c945e802f8a7a1f15301acf3b/notes/2026-12-19/joint-products) and the [original question](https://github.com/rkvrkvrkv/a397519-binary-knight/issues/3). Independent review is welcome. No priority claim is made.

## The question

Choose all positive integers whose base-$b$ expansion has exactly $k$ digits in a fixed alphabet $\{d,e\}$, $0\le d<e<b$. There are no leading zeros. Each unordered pair has one place in the table, including pairs of equal words. For the number $r(z)$ of representations of $z$, define

$$
 C_k=\sum_z\binom{r(z)}2,\qquad
 L_k=\sum_{r(z)>0}(r(z)-1),\qquad
 M_k=\sum_{r(z)>1} r(z).
$$

They count pairs of distinct representations, loss after deduplication and ambiguous input pairs. These counts have the same upper root limits and the same lower root limits. We do not assume convergence.

## Results and verification status

| Scope | Result | Evidence |
|---|---|---|
| All $b\ge3$, every alphabet, $k\ge1$ | $C_k\le 12T_k(2\sqrt3)^k$. The fraction of ambiguous pairs tends to zero for each fixed base, uniformly in the digits. | [Lean, finite](formal/UBound.lean) · [Lean, asymptotic](formal/UMain.lean) |
| $b=2$, digits 0 and 1 | The root limits are 4. At least $1/136$ of the pairs are ambiguous for every $k\ge5$. | [Lean](formal/UBinary.lean) |
| $b\ge3$, digits $0,e$ | The full lower root limit is at least $\varphi^2$. The rate is exactly $\varphi^2$ on the ratio $(b+1)/b$ and for the restricted families below. | [Lean](formal/UVarying.lean) |
| $b=4$, digits 2 and 3 | $C_k\ge\lambda^{2(k-15)}$ for $k\ge15$. The $61/49$ slice has root limit $\lambda^2$. | [Lean, rational brackets](formal/U61SliceRate.lean) · [transfer to all counts](formal/UBridge.lean) |
| $b=4$, digits 2 and 3 | An infinite family contributes $(0.00009004729643\ldots+o(1))\lambda^{2k}$. | [Written proof](validation/Dilation.md) · [Checks](validation/dilation.log) |
| Same alphabet, reduced numerator $\le4096$ | Exactly two ratios have pair rate above $3/2$. Both belong to the family. | [Exhaustive integer certificates](validation/Ratios.md) |
| Every alphabet | Upper root limit below $3.152609$ for $b\ge4$ and below $3.325127$ for $b=3$. | Written proof with local integer certificates, linked below |

Here $T_k=\max_{1\le x<b^k}\tau(x)=\exp(o(k))$ for each fixed base, $\varphi=(1+\sqrt5)/2$, and $\lambda$ is the unique root greater than one of $t^6-t^5-t^3-t+1$. The formal development uses integer comparisons with rational bases. The conversion from arbitrarily close rational brackets to the displayed real numbers uses ordinary real analysis.

A collision has the form $XW=UV$ with $X>U\ge V>W$. It is supported by $X/U$ and $X/V$. The restricted count includes the collision once if either ratio occurs in a specified family $R_k$. When $\limsup(\sum_{p/q\in R_k}(p+q)^2)^{1/k}\le 1$ for reduced ratios $p/q>1$, the restricted upper root limit is at most $\varphi^2$. For the zero alphabet it equals $\varphi^2$ and the limit exists if $(b+1)/b$ is eventually present.

## What remains open

For the unrestricted base-four problem with digits 2 and 3 the present interval is

$$
 2.2684446852251038\ldots=\lambda^2
 \le\liminf C_k^{1/k}\le\limsup C_k^{1/k}
 \le\left((2\varphi)^{727}(50/41)^{20}\right)^{1/747}<3.152609.
$$

Put $T=4^s$ for $s=1,2,\ldots$. The family $(T^3-T+1)/(T^3-T^2+1)$ begins with $61/49$ and $4081/3841$. Remove collisions supported by any ratio in that family or any reduced ratio of numerator at most 4096. Write $E_k$ for the remaining count. An upper root bound $\lambda^2$ for $E_k$ would prove the conjectural full root limit. Even one other ratio with faster growth would rule it out. No assertion about global optimality or existence of the unrestricted limit is made.

The [finite decomposition](validation/Residual.md) gives $C_{19}=2818$, of which 732 belong to the dilation family, 1309 more have a small supporting ratio, and $E_{19}=777$. The [C++17 checker](validation/residual.cpp) reproduces the [table](validation/residual.csv) through length 19.

## Guide to the written upper estimates

1. [Delayed simultaneous digits](bounds/Upper.md) gives an independent route to $2\varphi$ in bases at least four and $\sqrt{6+2\sqrt7}$ in base three. [Finite checks](bounds/signed.log).
2. [Staggered disclosures](bounds/Staggered.md) and [terminal weights](bounds/Boundary.md) sharpen the original base-four estimate. [Local checks](bounds/async.log) and [terminal checks](bounds/boundary.log).
3. [General bases](bounds/AllBases.md) and the [terminal refinement](bounds/AllBasesBoundary.md) extend the sharper bound, treating composite bases and zero. [Grid checks](bounds/global.log).

The certificates verify the stated finite inequalities. The surrounding counting and reconstruction arguments in these appendices are mathematical proofs for review. The version in Lean establishes the separate upper bound $2\sqrt3$.

## Reproduction

Run from the root of this note with Python 3.10+ and Lean 4.19.0 on PATH. The checks use no external Python packages. Run without Python optimization flags. The exhaustive certificate is the slowest Python check.

~~~sh
python3 formal/check.py
python3 validation/dilation.py
python3 validation/ratios.py
python3 bounds/check_async.py
python3 bounds/check_boundary.py
python3 bounds/check_global.py
python3 bounds/signed.py
~~~

The [TeX source](Digit-Products-IV.tex) builds with a standard TeX Live installation and the command below. The PDF is a nine-page exposition. Links in it lead to the full proofs in this directory.

~~~sh
sh build.sh
~~~
