# Conditional identity replacement

The analytic proof is in main.tex. The two exact, stand-alone arithmetic tests are

    python3 check.py
    python3 independent.py

The first requires NumPy and uses integer power coefficients. The second uses the Python 3.10+ standard library and rational interpolation on another partition. Their logs are verified.log and independent.log. Both test the polynomial inequality only. The analytic passage to the integral and its assumptions are in main.tex.

Search scratch for reproducibility is preserved in try.py, basic.py, explore.py, fit.py, tune.py and numerical.py. These include unsuccessful trial constants. They require NumPy and SciPy and are not used in either exact verifier. The final candidate came from tune.py using 60 grid points and degree 5, followed by rounding and small rational replacements of the rescaled parameters. Earlier files use the unnormalized CHSH score and tune a separate slope, which explains the different numerical multipliers.
