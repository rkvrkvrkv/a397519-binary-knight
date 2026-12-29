# Upper audit and rigidity

Run in this directory with Python 3, NumPy, assertions enabled.
The data file final.json is unchanged from the independent branch.
No binary or previously generated table is needed as input.

For the exact operator check, run either the faster path

```sh
g++ -O3 -std=c++17 -shared -fPIC fast_exact.cpp -o exact.so -lgmpxx -lgmp
python accelerated.py
```

or the portable, substantially slower path

```sh
python check.py
```

Both paths use check.py to generate the same unrounded field and operator coefficients. The accelerated path needs a 64-bit unsigned long and GMP, including development headers. It replaces only the Bernstein transformation and bisection. There are 650 sectors and 6878 leaves.

Run python3 rounding.py to reconstruct the old table digest and python3 refute.py to reject the earlier smaller slope for these polynomials. Read main.tex for the analytic reductions and scope.
