# Terminal curvature. Checkpoint for continuation

Read main.tex with v6 Sections 3, 9 and 16. The exact unrestricted threshold remains open.

The section proves a second-order formula for the optimized curve, including a minimax identity. Its sign has not been evaluated. Positive curvature excludes the straight terminal chord. Vanishing curvature would imply simultaneous zero torque under every optimal universal law for at least one optimizer. It would leave the uniform near-contact estimate and all nonunitary large center deviations to control. The v6 reconstruction test still has to hold to conclude a straight chord.

## Independent finite algebra

Run python -B check_identities.py with SymPy. This verifies the sector signs, angular multipliers, center symmetries and orientation-independent quaternion quadratic factors. The program does not verify the measure theory. check/algebra.log records its output. check/check.tex compiles the section in isolation using the parent preamble. The second pass of Tectonic produced the section PDF with cross references resolved.

## Points requiring the most scrutiny in external review

1. The supporting law at each near-terminal score can have nonidentity centers. The mean-square bound has the extra h term. Dropping that term would invalidate the proof of compression.
2. On the merged square the kernel deviates from the top Bell ray by O(h²) in amplitude. Reflection averaging removes the linear coherence. Without this averaging the claimed O(h⁴) trace error need not hold.
3. Conditional stationarity of the score is invoked only for exact optimizing inputs. Fixed-center channel stationarity concerns a different optimization. Those rotations change the output, not the measurement angles.
4. A law can be discontinuous in its label. Passing to the weak graph on one side works because the opposite response is held fixed. The switching argument applies to two *jointly* maximizing pairs sharing the same opposite response. Two arbitrary maximizers cannot be compared that way.
5. The extra Bob bit isolates a possible limit of originally noncentral labels now sitting at c. These labels remain free. Their derivative vanishes separately. The conditional matrix on Alice preserves the central-strip correlation under weak limits. Merely lifting the central bit would not justify convergence of its paired coefficient against a variable random mark.
6. The limiting law in marked compactness dominates the limiting mean square through the square inequality. Equality of those two mean squares is unnecessary. The compact convex hull argument needs domination in exactly this direction.

## Main new route left to try

At an exact terminal law use the finite auxiliary-list formula in the final corollary to look for one marked affine test producing strict positive separation. A positive result would disprove the proposed chord route to the threshold. In particular approximate laws alone cannot determine this sign without control of the defect from the exact terminal optimum. For a zero result find a symmetric optimizing state annihilating the torque pairing under every optimal law and then address the v6 uniform estimate along lists outside all optimal-law supports.

No external services for computation or publication were used. All calculations were local.
