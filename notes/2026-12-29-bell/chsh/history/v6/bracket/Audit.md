# Independent audit of the v4 referee's pages 2–5

All references below use the original audit page numbers. The proof of the new v5 witness is in anisotropic.tex. Previous files remain unchanged.

## State and both order conventions

The tabulated weights before division sum to 1+b. The joint row correlation is a signed permutation with determinant −1 for all four pairs of indices. It is a pure maximally entangled two-qubit correlation. Expanding the CHSH score gives the equivalent expression

    2 + 2[(sqrt(2)-1)b + sum m_i (cos(a_i-w_i)-1
        + r_i(cos a_i + sin a_i - 1) - 2 n_i sin² a_i)]/(1+b).

The state does not change under the indicated modification of the intermediate measurement angles. This checks a useful separation between the overlap argument and the evaluation of CHSH.

## Normalization and direction checks

- The ordered flag sum is pR x_A x_B times the plane inner product of J_A and J_B. The retained angular penalty pR x_A x_B times half their squared difference is disjoint from the radial contrast penalty. The scalar derivative bound integrates across the knots, with continuity at x=1. The factor 0.395² is below 0.2209R.
- In the common frame the centers P_A and P_B are opposite to the current center. This matters for the sign of the central difference. Subtracting the opposite center yields v−u′. Subtracting the current one yields v+u′. Expanding the order mean gives the coefficients shown on page 4. In particular the cross term involving D and u′ has coefficient 2A mean(t̂)−ℓ mean(x), so there is genuine cancellation.
- A conservative normalization issue on page 4 does not invalidate the bound. The full plane term is b/2 times the ordinary squared Frobenius norm, or b times the squared plane norm. Since P_A−P_B=2u′ this equals 4b times the squared plane norm of u′. The referee uses 2b and calls it the full subtraction. That inequality is valid with slack. The v5 computation uses the full 4b.
- The last-column cost leaves the plane budget untouched. The deficiency comparison follows from the identity for δ and the bound on the two plane columns. The secant argument is a bound above for a convex quadratic in U. Each deficiency enters with the stated order-averaging factor.
- In the mixed case multiplying the two-order inequality by 2 is necessary before minimizing the small contrast. Using only x0 would produce a negative reserve. Both arithmetic verifiers use the actual large x in the positive-part test.
- The determinant comparison on page 5 follows from the monotone contrast ratio. There is also a stronger weighted bound for the f component, obtained by minimizing the mean square in v+u′. This is used in anisotropic.tex.

## Arithmetic and limits

I inspected the reference fixed-point and directed-decimal routines, including both branches of the scalar maximum, the nonnegative unsquared majorant required before squaring, and the loss term above the cutoff. The adjusted upper certificate depends on the v4 channel data and the reused positivity verifiers. No contradiction was found. The parent process handled the unmodified replays. The new scripts are two adaptations of the two referee arithmetic paths and share the same analytic reduction. They do not constitute an independent mechanization of the entire proof.

Run python3 verify.py and python3 crosscheck.py from this directory. The witness is witness.json. replay.txt and decimal.txt are the outputs. The exact score lies strictly between 2.07261202678387644 and 2.07261202678387645. The witness tests the unrestricted problem from below. It proves neither dimension optimality nor finite support for an optimal dual.

## Exploration

The exploration directory preserves candidate scripts, rejected parameter tables and search traces. Most are intentionally unsuccessful trials and some scripts overwrite intermediate files. Run only on a temporary copy. These experiments have no role in the certificate. The scipy root search in search.py was adapted from the referee. The active orientation constraint was modified to include the factor 1−θ for the last column. A near-final trial uses

    python3 anisV.py .066 .0363 .037 .00002 .00067 .157 0 -.026 .848 gamma66 .15

Its provisional checker fails. The final proof also raises the early reference for s by .25 times (.6−x)/.126 and uses the corresponding new scalar matrix estimate. The final checker verify.py incorporates these changes. Early saturated interpolation improves the high-contrast scalar inequality. A flat unmodified low-contrast reference leaves too little room for the principal-column charge. Trying to extend the small-order cutoff instead causes the mixed reserve to fail. The next limitation is the signed trace comparison near x=1 when θ approaches .067.
