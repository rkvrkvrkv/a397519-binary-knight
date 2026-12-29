# Constrained CHSH probe

The proof is in obstruction.tex. In this directory run python3 verify.py and python3 crosscheck.py, with assertions enabled. Both paths use only the Python standard library. The two sets of output are replay.log and directed.log. The authoritative state, angle parameters and scalar reference table are in tuned.json. verify.py also needs arith.py.

The score 2.07263711522814210 is a probe value. The extraction upper bound against this probe assumes equality at both the ideal and commuting endpoints. It therefore constrains the budget t_c of the exact line, not by itself the unrestricted threshold.

The experiments folder preserves the numerical design path. Optional SciPy and NumPy are used only there. In a temporary copy of that folder, python3 tune.py .207 trial gives a nearby state by scalar stationarity and three competing maxima. The analytic idea was to permit a small loss at the high-contrast scalar corner. Independent reference lengths for the secondary and last columns minimize this loss subject to a linear orientation margin. The optimization is a heuristic. The saved rational candidate is checked without running the optimization.
