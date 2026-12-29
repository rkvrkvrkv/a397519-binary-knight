# Interior certificate

Run `python3 verify.py` from this folder. This is the new result, with data in repaired.txt. The proof uses no floating point or external packages. The separate `sh audit/replay.sh` repeats inherited certificates from the independent branch. It needs Python with NumPy and SymPy, C++17 and GMP headers.

The full proof uses the table in repaired.txt. The exploratory searches are omitted.

Run `python3 crosscheck.py` for direct rational comparisons against interpolation and sector formulas. These sample tests complement the continuum proof.
