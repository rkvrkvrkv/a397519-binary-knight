# Adversarial check of the continuum argument in A4

I used the manuscript in audit4/CHSH-Audit-v4.tex and the spin and probe conventions in v4/saddle. No counterexample or failed implication was found on pages 6–9, conditional on the block reduction, finite dual and probe inequalities of V. This is a second internal reading.

## Page 6

* The scalar part of H is exactly −D. The real two-body correlation operator is bounded by the nuclear norm of the correlation matrix divided by four. A singular value decomposition expresses it as a sum of products of unit Pauli directions. The Frobenius product bound therefore has no missing factor three.
* The extreme-map bound extends to all channels because the function g(u)=sqrt(u²+2u) is increasing and continuous from zero with g″=−1/g³ on (0,1]. It is the Frobenius norm itself which is compared to a concave majorant, before squaring.
* Arithmetic averaging of squared Frobenius norms yields λmax ≤ (U+V)²/8 ≤ (U²+V²)/4. From U,V ≤ 4D and U,V ≤ 1 one gets λmax ≤ 2D. Three eigenvalues bounded above by 2D and the trace −4D give λmin ≥ −10D.
* The trace must be used after normalizing the ordinary matrix trace by 4. Summing only the N diagonal inequalities detects every retained list. The discarded cost uses UV ≤ ε(U+V)/2. The interpolation loss affects W alone and cannot be multiplied by the retained mass. The score gain (1−4/11−1/5)h=24h/55 is positive. Division by total weight is legal and a single product can be selected. The stated constant 1/600 follows.

## Page 7

* Repeating label one controls every trace moment despite the lack of an operator inequality on the added labels. Weak compactness applies to the bounded reweighted measures, never to the original unbounded weights.
* On the zero set, D_ij/d* may jump upwards along approaching sequences. Its extension by zero is **lower** semicontinuous. The positive part of any normalized scalar H test vanishes uniformly as d* tends to zero for that fixed pair. Its extension by zero is **upper** semicontinuous, including the case of negative directional limits. Portmanteau therefore gives the two inequalities in the required directions. A single measure subsequence suffices for every fixed test.
* Scalar Borel quotients restricted to d*>0 are integrable due to the pair-dependent bound 10·2^(i+j). The resulting uniform integrated norm bound follows from the trace estimate. No subtraction of two infinite masses is used.

## Page 8

* The shifted translations are essential. Unshifted translations need not belong to L². The inequality for the squared L² norm of one translated response gives (16+16+12)z=44z.
* The channel constraint defines a convex norm-closed set of shifted variables. Passing to an almost everywhere convergent subsequence of an L² convergent sequence justifies closedness. On the finite-measure exhaustion the functional D is continuous affine in one weak variable. Its increasing limit is lower semicontinuous. A full integral of H is an L² pairing minus the trace deficit on the trace sublevel. Hence the operator inequality is closed after fixing the opposite side.
* Separate weak continuity would not justify simultaneous limits. The manuscript avoids that error by imposing all original Bob indices before selecting Alice. Bob's later graph is an intersection of closed sets even for uncountably many fixed Alice constraints. The dense Bob responses remain feasible for every selected Alice angle.
* Measurable selection via finite closed covers requires intersection of each proposed closed cell with all previously chosen cells and the fiber together. That is what A4 states. A Borel sequence of approximants in norm has summable squared errors at every angle. Successive differences then have summable norms in L² and converge absolutely pointwise off a null set by Minkowski and monotone convergence. Equivalently compare to any representative of the target at the fixed angle. The failure set and default channel can be chosen jointly Borel. No uniform exceptional set across angles is needed.

## Page 9

* The convex reconstruction uses 13 terms on a real affine channel space of dimension at most 12. One independent seed per party is sufficient. Reusing the same seed across a party's labels is harmless since a block test uses exactly one label on that party. Positivity permits integrating D first by Tonelli.
* The operator integral against the primal measure is absolutely integrable using the trace probability and the pointwise uniform integrated bound. Feasibility at every Borel list follows by norm projection of continuous approximations on each marginal. An average of two nonpositive numbers can vanish only if they both vanish. The exceptional set can depend on the optimizing primal.
* A high central response forces Dcenter ≥ 1/8, hence total central high mass ≤ 8z. In the probe inequality both spin members have identical linear parts, central lengths and high indicator. On the high set the two penalties sum to at least one, producing the factor 8 after dividing by 4(1+b). The low contribution can be omitted from this upper estimate. The endpoint flags are different eigenstates of the same endpoint channels, which is an allowed restriction of V's more general bound. Positivity of the probe score gaps makes the common restriction nonzero. The 8z mass upper bound has the correct direction after dividing by mass, because the excess over the reference penalty is positive.
