# Verification record

Use a fresh copy. The external reviewer needs no account or research table to run the public checks. No Lean compilation or finite experiment here certifies Theorem 20. The machine-readable list of included modules is in [index.json](index.json).

## Formal arguments

Lean 4.33.1 on Linux x86-64, release commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Init only. In the complete research edition 24 proof modules built and replayed jointly and individually with leanchecker --fresh. An interrupted individual pass was completed by module. The separate audit script was excluded from that count. An additional audit of 211 public theorem and lemma declarations found only propext, Classical.choice and Quot.sound, or no axioms. The supplementary projection module passed its own fresh replay.

This selection provides 19 of those proof modules plus AuditProjection.lean. Sources in this selection match the tested files. SingleZero constructs the sequence. Records and Diagonal include first-hit and recurrence implications. Amplify handles local counting under explicit hypotheses. It does not construct every admissible family used in the proof proposal. Closure21, Joint22 and Gap23 address local steps. AuditProjection checks the projection, quotient labels, reconstruction and a finite inequality. A build command is provided in [formal/verify.sh](formal/verify.sh).

## Arithmetic and finite models

The full reference run compared 30 outputs byte for byte, including checks dependent on the historical table. Those table measurements are outside this release. The maintained public subset supports these commands from this directory, with standard CPython 3, assertions enabled, and a C++17 compiler.

```bash
sha256sum -c SHA256SUMS
bash formal/verify.sh
for name in all_x local round72 strip76 sparse proposal landmarks endpoint switch closure joint gap23 length24 interior25 counters26 upper26 jumps27 optimal28
do
  python3 -B "checks/$name.py" || exit 1
done
g++ -std=c++17 -O3 checks/prefix.cpp -o /tmp/knight-prefix
/tmp/knight-prefix
bash papers/build.sh
```

The public generator stops after the prefix and local tests. The original implementation also compared the run against archived values. The first 200,000 rows gave 3,836,763 projection checks and 1,869,993 edits. The public closure checker omits its optional table reader. The exact length certificates are the reference integer certificates. The optional discover scripts can write new files and require SciPy. Run them in a separate directory. A different LP basis can lead to different certificates. The exact optimum for program 24 was reproduced as 18708/53795.

The [audit output extracts](verification/) record tests of the one-parity count, local configurations, relative tests and dense strips. Failed simplifications are deliberately shown. For example, testing omissions eight columns apart instead of four loses a necessary exclusion. Finite tests cannot establish the uniform bounds as the layer index tends to infinity.

The papers use Pandoc, XeLaTeX, Noto Serif, Noto Sans, DejaVu Sans Mono, Latin Modern Math and pdfinfo. Typesetting metadata can differ across installations.

