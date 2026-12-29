# Reproducing or challenging this release

Read README.md, VERIFICATION.md and the relevant paper before using a number. The file index.json contains relative paths, page counts, SHA-256 digests and evidence directories. No credentials, web service or model API is needed to run the finite checks. Work in a fresh copy. Use python3 -B verify_release.py first. Keep assertions enabled. Check scripts before running them.

## Minimal review tasks

1. **Lower witness.** In chsh, run python3 -B density_check.py v9/lower and read Appendix L of CHSH-Threshold-v9.1.pdf. Re-derive the large-order reduction for arbitrary qubit channels including the last-column terms. A response above 1/2 on witness.json falsifies the obstruction. The similarly named proposal.json is a known negative control.
2. **Upper law.** Run python3 -B review_upper.py v9/upper then python3 -B v9/recheck.py --hashes --inherited. Reconstruct the reflection signs using the declared axis order. Test one-sided choices on seams and the exact central pair. A consistent negative principal minor or illegal channel is a refutation. A mesh alone gives no proof.
3. **One-way converse.** In the nine-page paper, check whether a general sender instrument could evade the common-message ray geometry in §3. In §4 fix the distinct angles before taking the small-violation limit. Track fallback symbols and odd sender dimensions.
4. **Optimality.** Seek a single measure satisfying the global reconstruction inequality for all central and exterior deviations in §10. A separate input for every direction will not do. Strict positivity of the curvature test and a finite support bound remain open.
5. **Facets.** Read bell/chronology.md. Reconstruct the fixed extensions of positive events in Bell-Five-Row and test the transition to six representatives. Separate settings, outcomes, primitive width and Schmidt number. Try to identify which clauses rely on each assumption.

An actionable issue names the paper, commit, location, assumptions, command and expected versus observed result. Include the smallest witness and exact arithmetic where possible. Identify prior work by a stable identifier and an explicit matching statement. Do not mix external review, internal audits and formal verification.
