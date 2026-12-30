# CHSH checks of 30 December 2026

[Reproduction commands and scope](chsh/2026-12-30/README.md) · [Comparison](chsh/2026-12-30/CHANGES.md)

The full and checkpoint drivers passed on the revision inputs. The two-qutrit extension uses a dyadic test and an interval cross-check. The one-bit proof now avoids the finite filter cover. Endpoint feasibility checks do not certify the limiting reduction. All checks are internal.

# What was checked on 29 December 2026

All statements are proposed research results. A pass refers to the listed computations and the premises encoded by their authors. A wrong reduction, a missing hypothesis or a coding error can survive a pass. These are internal AI-assisted audits. No external referee or proof assistant is said to have verified the whole argument.

## CHSH

The complete current replay was run on an extraction of v9 and again on the curated CHSH directory, including inherited checks. The four commands in [the guide](chsh/README.md) passed. This includes the new rational envelope check. The input matrices were independently contracted using the Pauli basis and SymPy. The upper calculation evaluated exact integer coefficient pairs in the quadratic field with square root of two. It audited the old directed rounding of 268,950 values, but the main all-angle calculation does not use a rounded lookup table.

* Lower side. The three scalar implementations use a common reduction and different subdivisions. The released homogeneous proof has 831 intervals and 22,988 nodes. The density check also detects the explicit counterrotations on the rejected candidate.
* Upper side. The accelerated verifier used 800 single-angle conditions, 826 single-angle leaves and 650 sectors on 6,878 leaves. The separate sample test of 650 physical channel comparisons supplements the continuum certificate. A proposed smaller slope with the same polynomials fails in four sectors.
* Interior and structural tests. 2,082 main leaves and 67 collar leaves. Further inherited tests used 31, 38, 9, 15 and 25,422 leaves. The full structural chain also uses analytic compactness and duality results.
* One-way paper. The window construction, determinant estimate, shared message constraints and limiting argument were read separately. The two stated one-bit roundings were checked. No finite computation verifies the full converse.
* Earlier versions. The v7 finite algebra and all 11 v8 checks passed. For v6 the quick and legacy selection was run, omitting the large superseded sector trees. Archived source excerpts referring to old exploratory logs and searches are preserved as history. Only the current replay is meant to provide the main certificate.

## Bell

* Foundations. All 20 test programs in the earlier combined run passed, including numerical diagnostics. After splitting the largest proof stream for distribution, its checker was run again. It verified 577 contradictions with 180,198 RUP additions and 11,916,474 hints. The remaining single-column case 960 is handled separately for the two-column result. The public manifest reflects the split and omits old logs.
* Extensions. The full wrapper with numerical checks passed, including the two integer implementations for (2,3,3). For the five-settings binary result the second implementation counted 204,097,644 masks, of which 171,590,962 were eligible. It verified 70,291 certificates and 5,612 distinct box tests on 5,702,528 subboxes. Tests include model-generated trial counts. Run from bell/extensions with python3 -B review.py --full --numeric.
* Continuations. The four checks for the four-by-three branch and all fifteen for the profile and dimension branches passed. The two lists of 142 and 430 masks overlap. The full prism check reached 59,532 orbits with maxima 9 and 15 and no five-clique. Frontier and FourFour checked 24,444 and 16,717 certificates respectively. See [the commands](bell/continuations/README.md).
* The late research chain on seven and eight row answers at D=2 was not fully reverified. It is not relied on here. Neither the general four-by-three question nor 26.B has been settled by these tests.

The component runs were made before removing historical logs and duplicate drafts. The verifier for the subdivided stream checks the original compressed bytes by SHA-256. The release-wide manifest and document catalog can be checked with python3 -B verify_release.py from this directory. This is a separate integrity check.
