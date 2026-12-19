# The terminal improvement in all bases at least four

**Kirill Romashov research project · 19 December 2026 · Written proof for review**

Kirill Romashov directed the project. ChatGPT developed the proof and code. Combine the arguments of [Staggered digits for arbitrary bases and pairs of digits](AllBases.md) and [Counting the last unfinished columns exactly](Boundary.md). We use their notation, including the actual length $K$ after normalization. For **every** $b\ge4$ and $0\le d<e<b$ we obtain
$$
 C_k\ll_b (k+1)^3 T_k^{727/747}
 \left((2\varphi)^{727}(\gamma/4)^{20}\right)^{k/747},
 \qquad \gamma=200/41.
$$
Thus the upper rate $3.15260872\ldots$ holds in this full range. The ternary estimate from the all-bases note remains unchanged.

## 1. Terminal weights

Use the sorted delays $d_*\le a_*$ and the last
$$
 M=\max(0,\min(a_*-d_*,n-d_*-a_*))
$$
steps from the terminal improvement. At those steps change the weight produced for the column receiving its $g$ digit to $B_*(z,g)=b_0 H(z,g)/4$, where $H(z,g)$ is the number of feasible completions of that column. The local growth bound $\gamma_*=47/10$ continues to hold in every base $b\ge4$. Indeed the proof by grids in Section 2 of the all-bases note uses only nonnegative weights. Use the same grid test with this one modified factor, omitting coincident delays because $M=0$ in that case. The [integer verifier](check_global.py) checks 19,710 such additional inequalities. Their maximum ratio is $293527/62500<47/10$.

Write $\kappa=\gamma_*/\gamma$ and $v=299/100$. We claim that the prefix bound (A) at $m=n$ can be sharpened to
$$
 \ll_b \gamma^n(4/\gamma)^s
 \kappa^{\min(s,n-s)} v^{-\min(h,n)} ,
$$
where $s$ is the original delay associated to $q/p$.

In the proof of (A), before deleting any fixed low columns, the factor
$$
 (3/\gamma)^{d_*}\kappa^M
$$
is available. A fixed column in the first $d_*$ positions saves $c_2$ if $n\ge d_*+a_*$, or 2 in the direct shorter-prefix count. In either case it can retain one factor $\kappa$ per such position and still save $v$, because
$$
 \frac{3}{\gamma c_2}\le\frac{\kappa}{v},
 \qquad 3v=8.97\le(47/10)\cdot1.912\le\gamma_*c_2 .
$$
Each remaining fixed low column saves at least $v$. Indeed the direct costs there are 4 or 6. In the longer-prefix proof the initial $B$ weights removed save $b_0$, the steps with only $z$ left to disclose save at least $\gamma_*$, and the final $A$ columns removed save 6. A step with $g$ still to disclose but $f$ already known is handled by the singleton test exactly as before, with the modified output weight if that step is terminal. Thus $\kappa^{M+d_*}$ remains after all deletions. Since $M+d_*\ge\min(s,n-s)$, the claim follows.

## 2. Interpolation

The short case $2n\le l=K+1-n$ already has rate below $3.138$ with a factor $T_K^{1/2}(8/9)^{h/2}$ by Section 5 of the all-bases note. In the long case $2n>l$, retain the ratio estimate there,
$$
 N\ll_b(\gamma/4)^K(64/\gamma)^n(4/\gamma)^s(4/3)^h. \tag{1}
$$

For $n<11K/30$, (1) gives at most $3.134^K(4/3)^h$ up to a constant by the terminal improvement. In (B) of the all-bases note, use $s\le n$, $8/(\gamma\varphi)>1$, $4/\varphi^3<1$ and $n>K/3$ to obtain
$$
 N\ll_b T_K(2\varphi)^K(4/\varphi^3)^n(2/3)^h
 \le T_K32^{K/3}(2/3)^h .
$$
Take the fourth power of the former bound and the third power of the latter. The seventh root has rate at most $(3.134^4\cdot32)^{1/7}<3.1526$ with a factor $T_K^{3/7}(2048/2187)^{h/7}$.

For $n\ge11K/30$ insert the improved prefix estimate into (B) and (C). The recovery cost leaves a factor at most $(2/v)^h$ in each. After taking the lesser of the two bounds, the same bracket estimate as in (11) of the terminal improvement gives
$$
 N\ll_b T_K(2\varphi)^K
 \left(\frac{\gamma}{2\varphi^2}\right)^n (2/v)^h.
$$
Take the 727th power here and the 20th power of (1). The factors in $n,s$ are at most 1 by the terminal improvement. The remaining divisor factor is at most $(8/9)^{747h}$ since $(2/v)^{727}(4/3)^{20}<(8/9)^{747}$. Taking the 747th root and summing as in Section 6 of the all-bases note proves the result.

The new comparisons are included in [check_global.py](check_global.py). The shared comparisons are in [check_boundary.py](check_boundary.py) and [check_async.py](check_async.py).
