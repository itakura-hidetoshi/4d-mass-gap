# BCX research plan for integer-lattice translations

Research derivation pending Lean certification. See the adjacent BCW evidence index for the canonical base.

## Finite-volume covariance with the correct direction

For a site a let E_a(x,i) = (x+a,i) and τ_a U(e) = U(E_{−a} e). Thus a cylinder depending on F pulls back to one depending on E_{−a} F. For an oriented path p translate each edge and leave the Boolean orientation unchanged. Then W_p(τ_a U) = W_{E_{−a}p}(U). The inverse on edges is E_{−a}. The inverse on configurations is τ_{−a}.

The prior spatial one-slab calculations in PRs #5981, #5983 and #5986 have different domains. On the four-dimensional integer lattice, prove the shift law at each of the four boundary slots of a plaquette. Use p4Q2PZ37AYE_incident_mem to transport the existential edge and slot witness in both directions. It follows that the plaquettes incident to E_a D are precisely the translates of those incident to D. Reindex the finite Wilson action over that bijection.

For x in SU(2)^D transport x to x' on E_a D by x'(E_a e)=x(e). This is measure preserving by the iIndepFun_pi and iIndepFun.precomp proof of p4Q2PZ37AYF_restrict_preserving, replacing periodic reduction by the inverse edge bijection. Verify pointwise

    τ_a(Patch_D(A,x)) = Patch_{E_a D}(τ_a A,x').

With the action identity this transports both the numerator and the positive normalizer in AYF_conditional. AYY_single_expectation then gives

    γ_D(f ∘ τ_a)(A) = γ_{E_a D} f(τ_a A),
    (τ_a)_* μ_{D,A} = μ_{E_a D, τ_a A}.

This step should hold for arbitrary real β. It does not require uniqueness.

## Infinite volume and heat-bath time

At strong coupling take the common exhaustion of BBV_exhaust. Its translates are exhaustive since every finite test set F has finite inverse image E_{−a} F. Use BCE_static on f ∘ τ_a with the original exhaustion and on f with the translated exhaustion and translated boundary conditions. The scalar expectations agree termwise, so BCP_invariant's limit argument proves translation invariance on the same μ. Alternatively, transport the Gibbs invariance, apply BBZ_dlr to both measures, then BBZ_unique.

To prove semigroup covariance reindex the finite heat-bath sum in BAA_generator_split by e ↦ E_a e. Apply BAA_exp_intertwine and use the paired limits in BCQ_commute with the two exhaustions. The gauge field translates too, by h'(x)=h(x−a). This yields τ_a Γ_h = Γ_{h'} τ_a. The pullback consequently preserves K and its centered subspace. A separate check via BCW is that the pullback permutes the Wilson generators and is an isometry.

## Connecting spatial mixing to a physical-time question

Fix a coordinate direction and two local observables. Bound the displacement of one interaction-neighbour step using a common plaquette and AYE_incident_mem. If its coordinate displacement is at most one, the radius-r ball expands the coordinate support interval by at most r at either end. For supports J,F with translated F to the right, let k = min(F)+n−max(J) in this coordinate. For positive k this gives disjointness of J from the radius-(k−1) ball around F+n. Handle empty supports separately. At heat-bath time zero the existing joint bound gives static connected decay with exponent 7k/23040 and fixed local prefactors. The convention above requires pullback by τ_{−n} when the desired support is F+n.

Density and Cauchy–Schwarz would then extend convergence of connected correlations to arbitrary fixed invariant L² pairs. The exponential prefactor depends on support and bounds, so density alone gives no uniform exponential rate on all L² pairs. An invertible translation on raw L² has norm one. It must not be identified with a contracting transfer operator. A physical Hilbert space still needs reflection positivity on the appropriate half-space, a null quotient, a well-defined transfer, and nonzero physical vectors.
