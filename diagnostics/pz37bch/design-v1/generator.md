# PZ37BCH — right generator of the BCG heat-bath semigroup

Research design only. No BCH declaration has been Lean-certified. Parent 51b86d2fb1ac5d7d42dd3f1e645c09bec189a3d8 on formal/real-hilbert-uniform-coercive-strong-limit, PR #7948. Import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeCenteredL2DecayV5_PZ37BCG. Use the same witnesses of p4Q2PZ37BCG_gap throughout. The time parameter is heat-bath time on the fixed lattice.

## Graph and domain

Let H be real L²(μ) and T the strongly continuous self-adjoint contraction semigroup. Define G(x,y) by the norm limit of (T(h)x − x)/h to y as h ↓ 0 through positive reals. In Lean use nhdsWithin 0 (Set.Ioi 0) and Real.toNNReal for orbit evaluation. Uniqueness uses a nontrivial filter. Linearity gives a graph submodule. Its first projection is Dom L and the unique second component is Lx. Preserve the graph predicate as the primary interface.

For t > 0 let A(t,x) = ∫₀ᵗ T(s)x ds. The orbit is continuous, hence Bochner integrable on compact intervals. For h > 0, the semigroup identity and commuting a bounded map with integration give

    (T(h) − I) A(t,x) = A(h,T(t)x) − A(h,x).

Since A(h,z)/h tends in norm to z by continuity, G(A(t,x), T(t)x − x). Thus A(t,x)/t lies in Dom L and converges to x. This proves density without differentiability of every local orbit.

## Closedness and self-adjointness

Prove G(x,y) iff T(t)x − x = A(t,y) for every t ≥ 0. For the forward direction, pair the averaged graph element above with (x,y). Symmetry of G follows by taking limits of self-adjoint difference quotients. Therefore for every z,

    ⟨T(t)z − z, x⟩ = ⟨A(t,z), y⟩ = ⟨z, A(t,y)⟩.

Use self-adjointness of T(t) and separation. The reverse direction follows by dividing by t and taking the right limit. Each equality defines a closed set since ‖A(t,y)‖ ≤ t‖y‖. Intersect over t to prove the graph closed.

The same test proves maximality. If ⟨Lu,x⟩ = ⟨u,y⟩ for every u in Dom L, substitute u=A(t,z) to recover the integrated identity, hence G(x,y). Along with symmetry and density this identifies the adjoint graph on the real Hilbert space. A complex spectral statement still needs an explicit complexification or a separate spectrum convention.

## Quantitative consequences

Constants have derivative zero. Mean preservation implies ⟨1,Lx⟩=0 for every x in Dom L. For centered x, λ=1−72|β|, h>0, BCG and Cauchy–Schwarz give

    ⟨x,(T(h)x − x)/h⟩ ≤ ((exp(−λh) − 1)/h) ‖x‖².

Pass to the limit to get −⟨x,Lx⟩ ≥ λ‖x‖². For arbitrary domain elements apply this to x−⟨1,x⟩1. On the centered domain, for real a<λ, Cauchy–Schwarz gives ‖(−L−aI)x‖ ≥ (λ−a)‖x‖. Prove closed range using graph closedness and density of range via the adjoint kernel, after proving the restriction is self-adjoint. This would give a real resolvent bound. No physical transfer operator is inferred.

For the form stage, distinguish the operator domain from the closed form domain. Prove closability and identify the energy before extending Poincaré. A spectral gap by itself does not yield MLSI. A separate entropy and dissipation argument is required.
