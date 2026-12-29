# The setting count 13 opposite (2,3,3) is sharp

A separate elementary consequence concerns the classical facet structure alone. Fix one party's outcome counts $b_j$ and write $q=\prod_j b_j$ and $m=\sum_j(b_j-1)$. In any nontrivial facet, the number $k$ of settings of the other party with at least two distinct answers after merging duplicates is bounded by
\[
                       k\le q-m.
\]
To see this, write the loss as a sum of row contributions $f_{i,s_i}(t)$, including all single-party prices. These $k$ Bell forms, together with the $m+1$ global affine terms of the other party, are linearly independent on all deterministic assignments. Indeed, varying the answer at a single retained row makes only its own row form change, and some such change is nonzero since the answers are distinct. On tight pairs each row contribution is a function only of $t$, namely its minimum over the row's answers. The restriction therefore has rank at most $q$. The kernel has dimension at most one by the facet property. This gives the bound.

For $(2,3,3)$ it gives $k\le18-5=13$. It is attained. The file examples233/binary13.json has thirteen genuine binary settings, with the following integer matrix in the coordinates of the example README.

~~~text
160   82 -100 -121  -36  -27
-72  -72   72   72   72    0
 -4    4   -8   -4    8    4
 -3    3   -3   -6    6    3
 -1    1   -1    1    2    1
 -2    2    0   -2    4    2
-57   57   57   57    0   57
-21   21   21   42   21  -21
  0  -18  -36  -18   18   36
  0   -1   -1    0    1    1
  0   -1   -1    1   -1    1
  0  -19   19   19  -19  -19
  0  -47   47   47  -47   47
  0  -12   12   12   12    0
~~~

Every row after the leading one has some nonzero interaction entry, and the five columns after the leading one are distinct and nonzero. The verifier obtains minimum zero, 600 tight pairs, tight rank $83=14\cdot6-1$, and tight extensions of every event. Thus it verifies a reduced nontrivial facet. It additionally checks a rational projective violation of $-35464/162425$. The sharp claim here is about the number of genuine settings. We do not optimize the violation or claim historical priority.

Run from the examples233 folder with Python 3.10 or later and assertions enabled.

~~~sh
python3 -B construct.py verify binary13.json
~~~

