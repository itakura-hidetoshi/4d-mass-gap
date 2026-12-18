# BCW working proof of the orbit-separation input to BCV

Status: mathematical derivation for Lean implementation. No independent Lean certificate for BCW. BCV uses the premise Separ explicitly.

## Target

For any configurations U and V on the integer lattice, if their normalized Wilson characters agree along every finite closed walk, find a single site field h with Gauge h U = V. The field need not have finite support.

## A compact subgroup of paired transports

Fix the origin o. Consider the set of pairs (A,B) = (Hol U p, Hol V p) for finite walks p from o back to o. It is a subgroup by the empty walk, concatenation and reversal. The same walk must be used in both factors. Let H be its closure in SU(2) × SU(2). It is a compact subgroup. Since χ is continuous, χ(A)=χ(B) throughout H. Write ν for normalized Haar measure on H. Only left invariance, open-set positivity and probability normalization are needed.

## A nonzero intertwiner without a choice of frame

For the four matrices Q_j = I,J,K,L of p4Q2PZ35B_quaternionFamily let

    X_j = ∫_H B Q_j A⁻¹ dν(A,B).

These are integrals of complex 2 × 2 matrices, equivalently of each entry separately. All integrands are continuous on a compact space. For every (C,D) in H, left translation by (C,D) gives

    D X_j C⁻¹ = ∫_H (D B) Q_j (C A)⁻¹ dν(A,B) = X_j.

Use the elementary matrix identity

    Σ_j Q_j⁻¹ B Q_j = 2 tr(B) I.

It follows by multiplying the four explicit matrices and adding entries for an arbitrary complex B. This is a conjugation sum. The trace-pair formula in PZ35D3 has a different left side. For the displayed identity one can use PZ35B_quaternionFamily_coe and PZ35D3_quaternionInverse_coe followed by Fin.sum_univ_four and matrix entry simplification.

Consequently

    Σ_j Re tr(Q_j⁻¹ X_j) = 2 ∫_H Re(tr(B) tr(A⁻¹)) dν
                          = 8 ∫_H χ(A)² dν > 0.

The second equality uses p4Q2PZ35D_trace_inverse_eq, p4Q2PZ35D2_originalCharacter_complex_coe and equality of the two characters. At the identity the integrand χ(A)² is one. Continuity and positivity of Haar measure on nonempty opens give strict positivity using integral_pos_of_integrable_nonneg_nonzero. Hence at least one X_j is nonzero. This argument covers trivial, abelian and nonabelian H uniformly.

## Normalization inside SU(2)

For any SU(2) element M, the inverse equals both the conjugate transpose and the adjugate. In dimension two this yields M₁₁ = conj(M₀₀) and M₁₀ = −conj(M₀₁). Every B Q_j A⁻¹ is in SU(2), so these two real-linear relations pass to the integral by entrywise integration and conjugation. The nonzero X obtained above therefore has rows (z,w) and (−conj(w),conj(z)). Direct calculation gives

    X* X = d I,     det X = d,     d = |z|² + |w|² > 0.

Put q = X / √d. Then q is unitary with determinant one, and D q = q C for every (C,D) in H. Using a general complex intertwiner without proving this real-linear constraint would leave invertibility unjustified.

## Return to all edges

Choose a finite walk r_x from o to each vertex x by changing the four integer coordinates one at a time. Put P_x = Hol U r_x and S_x = Hol V r_x. For a positive edge e from x to y, the loop r_x ++ [e] ++ reverse(r_y) gives

    S_x V_e S_y⁻¹ = q P_x U_e P_y⁻¹ q⁻¹.

Define h_x = S_x⁻¹ q P_x. Then V_e = h_x U_e h_y⁻¹, as required in the BCV convention. Only existence of one path to each vertex enters. No simultaneous spanning tree or finite-support gauge restriction is necessary.

## Lean boundaries and independent checks

1. Prove Joins and Hol append/reversal laws for BCO walks, with reversed edge order and flipped Bool. Prove integer-lattice reachability by coordinate induction.
2. Check the four-conjugation identity and the nonzero quaternion-matrix normalization independently. Retain the order Q_j⁻¹ B Q_j.
3. Construct H with subgroup closure and its own Haar measure. Integrate the four matrix orbits and prove left invariance and nonvanishing.
4. Use the resulting q in the based-loop argument. Apply the implication in p4Q2PZ37BCV_joint to the same μ and K. No spectral or physical-time conclusion follows from separation alone.

Base commit abda2a0b3dff9692e1760ca90eaaa22f3c6552f5. The accompanying SymPy script checks the finite matrix polynomial identities only.
