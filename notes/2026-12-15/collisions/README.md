# Product collisions in a two-digit Cantor set

Kirill Romashov research project · 15 December 2026 · Research note for review

[Paper, 3 pages](Digit-Products.pdf) · [LaTeX](Digit-Products.tex) · [Lean 4 proof of Theorem 1](../../../formal/Collision.lean) · [Finite checker](check_ratios.py) · [All 16 exact counts](../products.csv)

Take all length-$k$ base-four words with digits 2 and 3. Equivalently, concatenate $k$ binary blocks 10 or 11. Write $N=2^k$ and count products of unordered pairs, including squares. Let $L_k$ be the number of such pairs minus the number of different products. A product with three representations contributes two to $L_k$.

**Theorem 1.** For every integer $k\ge16$,

$$
L_k\ge4(9/4)^{k-16}.
$$

In particular the absolute loss eventually exceeds any fixed multiple of the number of words. The proof uses the ratio $61/49$. Each solution $49x=61y$ is a path through pairs of digits. A twelve-state graph provides enough paths, and an integer weight vector proves that the count grows at least as fast as $(3/2)^k$ up to a constant. For distinct solutions $(x_i,y_i)$ and $(x_j,y_j)$, the cross-products $x_i y_j$ and $x_j y_i$ coincide. The proof checks that the charged representations are all distinct. At 16 blocks the construction gives ten solutions and 45 disjoint pairs of representations.

**Theorem 2.** For any rational $r>1$, let $M_k(r)$ count solutions of $x=ry$ in the digit set. Then $M_k(r)^4\le 10^k$. Page 3 gives a proof by two weighted counts and Hölder’s inequality. For example, all reduced ratios with numerator at most $c^k$ together can account for only $o(4^k)$ equalities when $1<c<2/10^{1/4}$. This second theorem has a human-readable proof only.

**Follow-up to the question of 15 December.** The [18 December working paper](../../2026-12-18/digit-products/) gives a proof of $L_k=o(4^k)$ for independent review. It controls the aggregate contribution of rational ratios and extends the argument to any two digits in a fixed base of at least three.

## Review and reproduction

The key Lean statement uses integer arithmetic to avoid rounding.

```lean
theorem loss_lower_bound (r : Nat) : 4 * 9^r ≤ 4^r * loss (16+r)
```

[Word](../../../formal/Collision.lean#L13) appends base-four digits. [Paths](../../../formal/Collision.lean#L131) construct distinct words. [Growth](../../../formal/Collision.lean#L175) proves the certificate inequalities for every length. [Pair and loss](../../../formal/Collision.lean#L194-L209) use ordinary integer counts below $4^k\cdot4^k$. Division and remainder encode each unordered pair with the larger number first. [The last step](../../../formal/Collision.lean#L351) uses disjoint groups of solutions. The proof imports the counting lemmas of SingleZero and is independent of the mathematical conjectures about A397519.

Run the following from the repository root with the pinned Lean toolchain and Python 3.10+.

```sh
(cd formal && python3 check.py)
cd notes/2026-12-15/collisions
python3 check_ratios.py > local.txt
diff -u checks.txt local.txt
sha256sum -c SHA256SUMS
```

The Python program reconstructs the transitions from the digits, checks the certificate, compares the ratio construction with direct enumeration for $1\le k\le16$, and checks both weighted inequalities for every realized ratio above one through $k=9$. See the [finite transcript](checks.txt) and the [formal verification instructions](../../../formal/). The PDF builds with Tectonic and Latin Modern fonts.

Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the arguments, code and text. Independent review and identification of prior work are welcome. No claim of priority is made.
