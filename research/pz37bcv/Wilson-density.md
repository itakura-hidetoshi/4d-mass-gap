# BCV research derivation after BCU R2

Base 9c513a23434b3a8998b680ccea0410cfe07c99ad. Mathematical argument for review, not Lean certified. The accompanying BCU evidence index records only the preceding certified leaf.

## Wilson loops separate full gauge orbits

Use the connected nearest-neighbour graph on the integer lattice, allowing reverse traversal. Fix a root o and a finite path r_x from o to each site x. Such paths follow the four coordinates in order, taking absolute coordinate lengths with the indicated signs. No finite-support restriction is placed on the gauge.

Suppose configurations U and V have equal normalized Wilson characters on every finite closed walk. For an oriented positive edge e from x to y write A_e and B_e for their holonomies along r_x e reverse(r_y). The trace of every finite word in the A_e and their inverses agrees with the corresponding trace for B_e. Indeed concatenate the based walks, reversing walks for inverses. This uses BCO_character and the fact that the trace in SU(2) is real.

Write the SU(2) elements as unit quaternions (a_e,u_e) and (b_e,v_e) with scalar part half the trace. Multiplication has scalar part ab minus the dot product and vector part av + bu + u cross v, with one consistent orientation. Single letters give a_e=b_e. Products of two give equal Gram entries. Products of three give equal oriented volumes since

    Re(A_i A_j A_k) = a_i a_j a_k − a_k (u_i·u_j) − a_i (u_j·u_k)
                      − a_j (u_i·u_k) − (u_i × u_j)·u_k.

The linear map taking each u_e to v_e is well-defined on their span. For any finite relation the squared norm of the image is the same Gram quadratic form, hence zero. The map is an isometry onto the other span. Extend it to an orthogonal transformation in dimension three. In full rank the triple identity forces determinant +1. In lower rank a reflection fixing the target span corrects a negative determinant. This handles empty, collinear and coplanar vector families.

Lift this rotation to a unit quaternion q by the axis-angle formula. Then B_e = q A_e q⁻¹ for every e with the same q. If P_x and Q_x are the U and V transports along r_x, put h_x = Q_x⁻¹ q P_x. Multiplication gives V_e = h_x U_e h_y⁻¹. The converse is BCO_closed. Only products of up to three rooted loops are needed in the argument. The supporting paths need not be uniformly bounded.

Lean work remaining includes path concatenation and reversal, the matrix/quaternion equivalence with trace normalization, the Gram extension and orientation argument, and the rotation lift. An alternative finite-subfamily proof must supply compactness of the intersection of all conjugator constraints.

## Uniform closure followed by L² closure

Map the compact configuration space into the product of real intervals indexed by finite closed walks using all Wilson coordinates. Its image Y is compact Hausdorff. The surjection onto Y is closed and is a quotient map. By the preceding argument every continuous invariant real function is constant on each fibre and descends continuously to Y. On Y the unital real coordinate algebra separates points. Apply the real Stone–Weierstrass theorem there and pull back. The resulting uniform closure is precisely the continuous invariant functions. Direct application of point separation on configuration space would fail on non-singleton orbits.

For a continuous real f define Pf(U) by integrating f(Gauge h U) over normalized Haar probability on the compact site group SU(2)^Site. Joint continuity on the compact product gives continuity of Pf. Right invariance gives gauge invariance. To prove density in the fixed L² space K without selecting a common conull set for uncountably many h, take x in K and approximate x by continuous f in L². For every h the L² distance from f composed with Gauge h to x equals the distance from f to x by BCQ and membership in K. Use a measurable representative of x. Apply Jensen in h and Tonelli to the jointly measurable nonnegative square, obtaining

    ‖Pf − x‖₂² ≤ ∫ ‖f ∘ Gauge h − x‖₂² dh = ‖f − x‖₂².

The site and edge index sets are countable, so the Borel product identification can be made explicitly. BCT supplies dense local continuous approximants. For a local approximant only endpoint gauges occur, so finite product Haar integration suffices as well. Uniform error bounds L² error for probability μ. Conversely every Wilson polynomial belongs to K by pointwise invariance and BCQ_pull, and K is closed by BCR. This proves the proposed closure equality on paper. For centered approximants subtract their μ-means. BCU supplies a nonzero example but is not a density argument.

## Symmetries and physical-time obligations

For translation a choose τ_a U(x,i)=U(x−a,i). Transport patch variables by e ↦ e+a, preserving product Haar, and reindex the incident plaquettes in the action. The identity to prove is γ_D(f ∘ τ_a)(A) = γ_(D+a) f(τ_a A). BBZ uniqueness then gives invariance of μ. Reuse BCQ's finite intertwining with translated volumes and boundaries before taking limits. Coordinate reflections also require edge inversion and a shifted origin for each reversed edge.

Existing source checks at the stated base

- [#7200](../../MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalAnchorAverageQuotientKernelV5_PZ37ATD.lean)
- [#6862](../../MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonFullPeriodicTimeOneOSReflectionFormV5_PZ37ANF.lean)
- [#6809](../../MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2RealizablePeriodicTimeGapObstructionV5_PZ37AMN.lean)
- [#6820](../../MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2CompletedOSAbstractOneStepIdentityControlV5_PZ37AMR.lean)

ATD_averageL2_norm_le concerns a specific pair Haar kernel. ANF_originalTimeOneWilsonOSQuadratic_nonneg concerns the indicated two-mode boundary observable with β ≥ 0. AMR treats an identity-semigroup control. AMN_everyVacuumOrthogonalPhysicalState_eq_zero requires the exact periodic one-step gap certificate. None gives unrestricted infinite-volume reflection positivity or a physical spectral gap.

A route for site reflection at time zero is to take reflection-symmetric finite regions and reflection-fixed boundary configurations. Split crossing links at the level of edge sets by assigning links on the fixed plane to the common variables. Every elementary plaquette is contained in one closed half. Conditional on the common variables the two sides factor, and reflected weights match if the action is reflection invariant. The reflected quadratic form for a positive-side cylinder becomes an integral of an absolute square with positive plane weight. Establish the precise finite-volume splitting for the incident-plaquette specification before applying BBY weak convergence. Site reflection alone does not certify positivity of the one-step transfer. Link reflection and its coupling restrictions, quotient null vectors, boundedness of the descended shift, nonzero physical excitations and physical-time decay each require separate checks. BCU's positive L² variance does not imply a positive OS norm.
