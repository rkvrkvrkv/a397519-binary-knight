# Diagonal dual obstruction

The theorem, assumptions and proofs are in diagonal.tex. Run python3 replay.py from this directory or give the absolute path to the script. It needs Python 3.10 or later and g++ with C++17 support. Verification writes the coefficient tables and compiler output inside a temporary directory. It requires no internet access and no third-party Python package. replay.log contains a completed run.

The numerical scores are strictly lower rounded probe scores against the specified class of diagonal extraction lists. They are not lower bounds on the unrestricted CHSH threshold. The unrestricted upper bound in v5 proves that these probe states do admit better extraction by some nondiagonal lists.

Files needed for replay are replay.py, candidates.py, check.py, certify.cpp and the three setup.py files, one here and one in each of left and right. The search scripts relax.py, outer.py, fixed.py use optional NumPy and SciPy. They approximate candidate states and do not establish feasibility. Generated coefficient tables, binaries and caches can be omitted when archiving.

The proof uses the single-row state from the v4 audit, the common finite dual in v5 and the earlier low-center argument in Section 5 of v4. There is no claim of a fully formal proof or classification of every possible optimizer.
