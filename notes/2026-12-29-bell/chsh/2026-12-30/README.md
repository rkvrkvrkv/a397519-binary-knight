# CHSH extraction on one copy · 30 December 2026

**Kirill Romashov** · Research manuscripts for independent review  
[Русское резюме](README-RU.md) · [Changes and dependencies](CHANGES.md) · [Bibliography](papers.bib) · [File digests](SHA256SUMS)

How much entanglement can be recovered from a pair of systems compatible with a given CHSH score? We use the overlap with a fixed maximally entangled two-qubit projector (squared fidelity). Preparing a product already gives 1/2. For each realization optimize the channels, then take the infimum over realizations scoring at least the specified value. The local bound is 2. There is one premeasurement copy, binary observables and no discarded outcomes or auxiliary entanglement. A forward message, when allowed, is sent during extraction from Alice to Bob.

## Papers and reading order

| Manuscript | Main conclusion under review | Where to check |
|---|---|---|
| [Two qutrits without communication](CHSH-Two-Qutrits.pdf) · 9 pp. | Threshold 2.02071485676204649… and an exact implicit curve through overlap 0.502. The initial right slope is about 0.98951 and the curvature is negative. | §§2–4 for arbitrary channels, §5 for contact, §7 for the envelope and extension. [Source](tex/CHSH-Qutrit-Curve.tex) |
| [One forward bit for a qutrit receiver](CHSH-One-Bit.pdf) · 4 pp. | For Bob of dimension at most three and unrestricted Alice, two symbols attain the unlimited-message line. One symbol fails in the worst case at every interior score in this class. | §§2–3 give analytic filters. §4 proves strictness. [Source](tex/CHSH-Qutrit.tex) |
| [The unrestricted threshold](CHSH-Threshold.pdf) · 36 pp. | Without communication, 2.07263217770165 < β* < 2.07266119708916. The supporting measure argument gives a right slope of at least 1/131. | §§4–5 and Appendix L for the certificates, §§6–10 for mass and slope. [Source](tex/CHSH-Threshold-K7F.tex) |
| [One-way communication and dimension](CHSH-One-Way.pdf) · 76 pp. | For one bit and unrestricted dimensions the excess at 2+δ has leading term 1.9364604525… δ^(3/2) and positive remainder of order δ^(7/3). Six is the first receiver dimension permitting this power law. | Parts I–VI, X, XVI, starting at PDF pages 1, 14, 25, 33, 42, 52, 58, 68. [First source](tex/CHSH-Communication.tex) |
| [The endpoint game](CHSH-Endpoint-Game.pdf) · 57 pp. | **Provisional.** The variation problem is bounded by finite certificates. Its identification with the second coefficient still needs an independent check of VII §§3–4. This qualification applies to all later conversions to a physical coefficient. | Parts VII–IX, XI–XV, pages 1, 13, 18, 26, 35, 38, 44, 51. [First source](tex/CHSH-Coefficient.tex) |

The two short papers are independent of the endpoint limit. The dimension-free threshold is still unknown. No reduction to qutrits is claimed. Pagination and numbering inside each collected paper restart locally. The source list and grouping are in [build.py](build.py).

## Reproduce the checks

Use a fresh checkout of this directory. The scripts use assertions. Do not set PYTHONOPTIMIZE or use -O. The checks were run on Linux with CPython 3.12, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0, mpmath 1.3.0, G++ 14 and GMP 6.3. The compiled checks require GMP development headers. No network service is needed.

```bash
sha256sum -c SHA256SUMS
python3 -B trio/b3.py
python3 -B trio/curve3.py
python3 -B checks/identities.py
python3 -B checks/angle.py
python3 -B checks/exterior.py
python3 -B checks/bit.py
```

[angle.py](checks/angle.py) uses outward-rounded integer intervals on a dyadic grid. [exterior.py](checks/exterior.py) uses a second expression and mpmath intervals for the exterior comparison and stationarity brackets. The earlier curve3 check ends at 0.5005. The old check17 and cross17 programs use a shared partition method and are optional for the new analytic proof. [attack.py](checks/attack.py) tests channels numerically. A failed search for a counterexample is only a diagnostic.

The larger witness tables and the original verification code are in a three-part xz archive. Concatenate in numeric order. After unpacking, code/trio is identical to [trio](trio) here. Use the repository root of this release as the working directory for the following commands.

```bash
cat verification.tar.xz.part-0[012] | tar -xJf -
sha256sum -c evidence.sha256
bash verify.sh full
bash checkpoint/verify-all.sh gmp
python3 -B code/B/constant.py
python3 -B checks/constants.py .
python3 -B checks/limits.py .
python3 -B checks/numeric.py
```

The two shell drivers cover different generations of certificates. See [the evidence inventory](evidence.sha256) for all paths. The current lower witness is code/B/witness.json. The ten-field upper certificate is code/upper/finalS.json. The older tables in checkpoint are comparison data. Replays test finite inequalities conditional on the mathematical reductions. They do not prove compactness, limiting arguments or unrestricted channel reductions.

To rebuild the PDFs with TeX Live (XeLaTeX) and PyMuPDF 1.26.6, run `python3 build.py` in a separate copy. It writes intermediate files to build. PDF metadata and identifiers can change on rebuild.

Kirill Romashov initiated and directed this research. OpenAI ChatGPT developed substantial parts of the proofs, software, computations, internal review and writing. The papers have not undergone external peer review or end-to-end formal verification. No priority claim is made.
