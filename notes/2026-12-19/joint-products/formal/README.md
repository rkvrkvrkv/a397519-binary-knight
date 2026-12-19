# Product collisions in Lean 4

[Main theorem](Main.lean) · [Classification](ZeroAlpha.lean) · [Audit](Audit.lean) · [Recorded build](check.log) · [Mathematical argument](../README.md)

Kirill Romashov research project, 19 December 2026. ChatGPT developed these arguments and sources under Kirill’s direction. This directory is self-contained. Use the local toolchain pin, independently of any older Lean files in this repository.

## Verification

Run the following command **from this directory** with Python 3 and Lean 4.19.0 available. The proof modules import only Lean's Init and one another. No Mathlib, Lake project, or network access is required once the toolchain is installed.

```sh
python3 check.py
```

The runner copies source into a new temporary directory, builds the modules with one Lean thread, checks the named results’ axiom reports, and tests that a deliberately invalid equality fails. Finally [Replay.lean](Replay.lean) replays the safe declarations in a fresh environment starting with Init. This is a second pass of the **same Lean kernel**. The allowed axioms are propositional extensionality, classical choice and quotient soundness. The axiom report and the examples in Audit.lean matter more than a search for strings in source.

## Translate the statements

For positive length $k$, [Word](Base.lean) means $x<4^k$ and each of the $k$ digits is 2 or 3. Thus there are no leading zeros. [Pairs](Pairs.lean) constructs every unordered pair exactly once, including squares. The list has $2^k(2^k+1)/2$ elements. [Loss](Loss.lean) defines the actual deduplicated product list and identifies pairs having an alternative. [CollisionCount](CollisionCount.lean) constructs a duplicate-free list of collisions. If a product occurs $r$ times it contributes $r-1$ to the loss, $r$ ambiguous pairs when $r>1$, and $r(r-1)/2$ collisions.

| Lean declaration | Mathematical statement |
| --- | --- |
| `DP.collision_rate` | For any rational $u/v>\sqrt{12}$ with $v>0$ and any natural $A$, eventually $A C_k v^k\le u^k$. This gives the upper limit of the $k$th roots at most $2\sqrt3$. |
| `DP.loss_rate` | The same bound for the loss and the number of ambiguous pairs. |
| `DP.little_o` | For every $A$, eventually $A L_k\le 4^k$, i.e. $L_k=o(4^k)$. |
| `DP.almost_all` | For every $A$, eventually $A$ times the number of ambiguous pairs is at most the table size. |
| `DP.Digital.square_classification` | Of all bases $b\ge3$ and two-digit alphabets, precisely ternary $\{1,2\}$ admits distinct positive words $x>y>z$ of one length with $xz=y^2$. |
| `DP.Digital.ternary_family` | The exception has witnesses at every positive multiple of length eight. |

The **rate** in this directory is proved for the base-four digits 2 and 3. The **classification** ranges over every admissible base and digit pair. The arbitrary-base rate and the Sidon bounds in the paper have not been formalized here.

## Proof map

1. [Ratio](Ratio.lean), [Reduction](Reduction.lean) and [Encode](Encode.lean) orient a collision using a small numerator dividing the largest word. [Divisors](Divisors.lean) supplies a uniform subexponential divisor estimate by induction.
2. [Joint](Joint.lean) and [Prefix](Prefix.lean) exclude a corner of the two-bit square at a time. [Shift](Shift.lean), [Tree](Tree.lean) and [Tail](Tail.lean) control later forced digits. The counting objects are injections into finite intervals of natural numbers.
3. [Bound](Bound.lean) combines the encoders. In [Main](Main.lean), for every positive $D$ there is $B_D$ so that for each $k>0$ some $T$ satisfies $T^D\le B_D 4^k$ and $C_k^2\le12288(k+1)^2 T^2 12^k$. [Asymptotic](Asymptotic.lean) absorbs the slack using integer inequalities. The proof does not assume a limiting exponential growth rate exists.
4. [NoSquare](NoSquare.lean) uses separation of gaps for bases at least four. [ZeroAlpha](ZeroAlpha.lean) handles ternary alphabets containing zero and proves the classification. [Ternary](Ternary.lean) repeats the eight-digit example. [Square](Square.lean) applies the general result to the original table.
