## Independent audit of 30-qutrit and 31-qutrit

The polarization uses K=76 with binary disagreement normalized once
per setting. At L=31/10, the remaining coefficient is
76−(3·5.2²+6.3²)/2=15.595. Local binary spectral decompositions are
convex mixtures of sharp projections and permit the Schmidt-support
argument without increasing rank. The commutator term is half the
sum of the two one-sided terms after pairing off-diagonal entries.

In the Pauli formula the trace contribution is h²+|r|²+2h p r_z.
For the diagonal Schmidt parameter p, the commutator sum equals
S(1−sqrt(1−p²))/2. Optimizing over p gives exactly the displayed
square-root test. For all ranks m=0,...,6, k=0,1,2, the exceptional
case with H<1 is (1,0) and the cases with H<3/2 but H≥1 are
(2,1) and (4,2). At H≥3/2 the constant b(1+3/sqrt(5)) is
strictly below 15. In the first exception (2,1) the pole residual is
at least H+1. The factor (1-H+x)(1+2H/x) ≤2+2H follows since
1-H+x≤x and x<H+1. The second exception uses c<2/5 and the
perpendicular decomposition, giving 15S≥30(1-c²)e_z²≥4e_z².
The losses of matching deterministic words were independently
rechecked. No failing branch was found.

For the optimal realization the first three Gram eigenvalues are
1+2α and 1−α twice. The sum vector is the eigenvector with the
larger value, so the signed cancellation and all probabilities
agree. The two-sum algebra with offset o, half-sum A and half-gap e
follows by expanding T=pP+qQ and D=pP−qQ. At e=0 the center is
not a stop and the reflection is allowed to be fixed there.
The survived qutrit chain 0,3L−2,L has two stopping endpoints. At
L=3 the four-label chain 4,6,1,9 also survives. Along any chain
two reflections advance by L or −L, including when a reflection
is at its fixed point. Thus there are no hidden periodic orbits.
At L=31/10 all extra paths terminate in a forbidden band or
outside the spectral interval. At L=3 the trace relation on the
four-dimensional chain is 20=12+6r_4−5r_3, giving ranks 3,2
for the fourth and third measurements. This separates its behavior
from the qutrit one.

The scalar pruning recurrence correctly uses f², which is Lipschitz.
Fixed products can be moved through a state-dependent equivalence
by opposite-party consistency in reverse order. To avoid a
square-root loss at the stops, first move the polynomial p(H)
past U and multiply by the rounded projector on the right, using
p(r_H(l)) nonzero. This is valid for L>3 at both stops. At L=3
the zero-error projector argument suffices and no uniformity across
L=3 is implied. Along an active edge, the transfer uses U first,
then divides by its strictly positive scalar magnitude at the
relevant label. No continuity of the sign involution is assumed.
The isometries store all labels unitarily and send equal labels
back along their chains. Projection estimates commute through
opposite-party contractions. The local embedding argument controls
Naimark compression without an additional square-root loss.

Conclusion: the stated qubit exclusion, qutrit robust extraction
for fixed L>3, and extra four-dimensional exact optimum at L=3
survive this audit. This is an internal mathematical check and
carries no claim of external peer review or priority.
