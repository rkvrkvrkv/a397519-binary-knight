# Uniform first-occurrence bounds and mixed zero pairs in A397519

Kirill Romashov research project · 12 December 2026 · Draft for independent review

Open A397519-uniform-bounds.pdf for the 12-page argument. The LaTeX source is included. Kirill Romashov initiated and directed the project. OpenAI's ChatGPT developed the proofs, code and exposition. The conjecture that every nonnegative integer occurs remains open. This package makes no claim of external peer review or formal verification in Lean.

## Reproduce the checks

Use a normal Python 3.10+ interpreter in the extracted directory. The scripts use only the standard library and require no network connection. Do not use optimization flags that disable assertions.

```sh
python3 verify.py --proof-only
python3 verify.py
```

The first invocation runs the local finite tests, graph enumeration and auxiliary tree checks. The second also generates 1,000,000 terms, so it can take longer and use more memory. CHECKS.txt records the expected output. Run a smaller numerical check with `python3 checks/prefix.py 10001`. The paper can be typeset using a standard TeX Live installation by running `pdflatex A397519-uniform-bounds.tex` twice.

## Where to start reviewing

1. Sections 2–5 show that any distance-two pair is free with a lower frequency bounded uniformly in its starting position. Inspect the 8-before-5 step in Lemma 6, the two disconnected windows for all later gaps, and the independence of the separate fair-bit indicators in Lemma 7. The actual rows do not have to be independent.
2. Sections 6–7 give the downward transfer in a binary tree. Pay attention to the earlier occurrence of a shortened word. The tree levels are proof steps and do not have to be successive rows of the actual sequence.
3. Sections 8–11 prove a lower rate for the union of eight mixed pairs. Inspect the classification of the constant runs, the extra odd counter 7 and the charge to earlier skipped words. We do not obtain this rate for a preassigned single pair.
4. Two finite results are used in the proof. The counts in the gap table are computed in checks/gaps.py and the directed graph in checks/mixed.py. Checking the code alone leaves the mathematical implications for human review.

## Data

Two generators agree with the SHA-256 digest of the 10,001 canonical index/value lines from Scott R. Shannon's [OEIS b-file](https://oeis.org/A397519/b397519.txt). The digest is stored in checks/prefix.py. One generator sieves all candidate integers below 2^19 and checks that a legal one exists at every tested step. The other searches by length and required bits with no such ceiling. Only the latter is used beyond the first 10,001 terms. All indices start at zero.

The first million rows give 334,792 rows with one of the specified mixed pairs and 81,517 rows displaying zeros at both 0 and 1. These are sample counts. The finite computations do not settle the limit for any particular mixed pair.

[Earlier preprints](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/cf933c86e8ebef2f829652de55bb6454a9d892a1/parity) · [Problem](https://lefttosolve.com/p/oeis-a397519) · [Open step H1](https://lefttosolve.com/p/oeis-a397519.R1.H1)

