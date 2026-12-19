# Two-step logarithm on the OS excitation space

Analytical argument for the BDK continuation. This note is separate from the machine-checked declaration inventory.

Take the same witnesses of BDJ for nonzero real coupling with |β| ≤ 1/6912. Write E = (ker B²)⊥ in the vacuum orthogonal space and T = B² restricted to E. Put c = 7/23040, q = exp(−2c), R = I − T and r = 1 − q. Thus T is injective, positive and self-adjoint, with dense range and norm at most q. In particular rI ≤ R ≤ I. Transfer time is two lattice steps. No identification with the heat-bath semigroup is used.

## Exact domain and quadratic bound

Use the unordered norm sum with terms aₙ(x) = Rⁿx/(2n) for n ≥ 1. Its domain D contains ran T by the dissipation estimate and the square-summable weights of BDH. Let H be this sum on D. Each term is symmetric, so H is symmetric by continuity of inner products. The following argument uses the same D throughout.

For each z, r‖z‖² ≤ ⟨z,Rz⟩ ≤ ‖z‖‖Rz‖ implies ‖Rz‖ ≥ r‖z‖, including z = 0. For even powers use ⟨x,R²ᵏx⟩ = ‖Rᵏx‖². For odd powers apply the first inequality to Rᵏx. Consequently ⟨x,Rⁿx⟩ ≥ rⁿ‖x‖². Summation gives

    ⟨x,Hx⟩ ≥ −log(1−r)‖x‖²/2 = c‖x‖².

The scalar series is Real.hasSum_pow_div_log_of_abs_lt_one in the pinned Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean. This even/odd proof avoids any operator monotonicity assumption on powers.

## Closedness on the unordered summability domain

For any positive indices i,j one has ⟨aᵢ(x),aⱼ(x)⟩ = ⟨x,Rⁱ⁺ʲx⟩/(4ij) ≥ 0. Write S_F x for the finite sum over F. If F ⊆ G then

    ‖S_G x − S_F x‖² ≤ ‖S_G x‖² − ‖S_F x‖².

Thus bounded finite subsums imply convergence of the finite-subset net. Indeed, take an F with squared norm within ε²/4 of the supremum and compare each extension with F. Completeness gives the sum. Conversely on D the same inequality implies ‖S_F x‖ ≤ ‖Hx‖ for every F.

Suppose xₖ → x and Hxₖ → y. For each F, continuity of S_F gives ‖S_F x‖ ≤ ‖y‖. The criterion yields x ∈ D. For u ∈ D, symmetry gives ⟨u,y⟩ = ⟨Hu,x⟩ = ⟨u,Hx⟩. Density gives y = Hx. This proves closedness without enlarging D.

## Equality of adjoint domains

Assume ⟨Hu,x⟩ = ⟨u,y⟩ for every u ∈ D. The operators R and T preserve D and commute with H there, by termwise application of a bounded map. Set Uₘ = I − Rᵐ. It has range in ran T by the finite geometric identity. For every u ∈ D,

    ⟨u,H Uₘx⟩ = ⟨Hu,Uₘx⟩ = ⟨H Uₘu,x⟩ = ⟨Uₘu,y⟩ = ⟨u,Uₘy⟩.

Density gives H Uₘx = Uₘy. For z = Tw, the identity RᵐTw = TRᵐw and summability of ‖TRᵐw‖² from BDH imply Rᵐz → 0. Contractivity and density of ran T extend this to every z. Hence (Uₘx,H Uₘx) → (x,y). Closedness gives x ∈ D and Hx = y. Symmetry gives the reverse inclusion. This identifies the adjoint on the full domain.

## Real resolvent and interpretation

Use W = {(x,−Hx) | x ∈ D} for the sign convention of p4Q2PZ37BCJ_inverse. The adjoint graph criterion for W follows by negating both second coordinates. For every a < c the lemma gives the everywhere-defined inverse of H − aI with norm ≤ 1/(c−a). Thus the real resolvent complement lies in [c,∞). In particular the inverse for a = −1 gives G with G(x+y) = x exactly on the graph of H.

For comparison with the spectral logarithm, apply the real spectral theorem to T. The projection at zero vanishes by injectivity. The nonnegative scalar partial sums increase on (0,q] to −log(λ)/2. Monotone convergence for their squares shows that bounded squared norms of the initial partial sums are equivalent to integrability of |log λ|² against the vector spectral measure. Every finite subsum has norm bounded by an initial partial sum by the inequality above. Dominated convergence in the spectral representation then identifies H with −log(T)/2 and gives exp(−2H) = T. This last paragraph uses the spectral theorem separately from the graph proof.

Nonzero vectors in ran T now provide finite-energy vectors. No eigenvector, spectral exclusion of zero for T, one-step positivity, or continuum limit is assumed or deduced.

## Formal boundary at BDL R2

The actual Lean proof proves equality of the adjoint domains by applying the finite-subsum estimate to the regularized graph pairs and passing to the limit for each fixed finite set. Closedness then follows as an intersection of closed inner-product equalities. The argument above derives closedness first and is equivalent at the level of the analytical proof.

The formal declarations BDK_joint and BDL_joint apply to the same witnesses through direct elimination of the preceding existential theorem. BDL_joint constructs the series operator, a nonzero domain vector, the exact adjoint graph, closedness, the form bound, and inverses below the bound. The spectral-measure comparison, exp(−2H) = T, and the vacuum direct sum are not asserted as Lean results. The inverse theorem uses the real graph convention. It gives no normalizable eigenstate or exact lowest energy.
