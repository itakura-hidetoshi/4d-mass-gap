# BAR — genuine Wilson random-refresh path terminal entropy convergence
Status: mathematical design, no Lean candidate certification. Parent BAQ merged e9427ff8d7752e273e207f0056fa72743a7810b8; publication run 49085590783 is not yet observed successful. Do not certify or start a parent-cache-dependent Sandbox until exact BAQ publication receipt is verified.

## Fixed mathematical scope
Nonempty finite S, continuous g bounded below by a>0; |beta|<=1/6912 for the final energy–entropy bound. The intermediate variance estimate only requires |beta|<1/72. Preserve the genuine Wilson Single beta S A, actual R beta {e}, and the exact BAQ Step/Path (Nat.iterate scalar observable averaging) rather than replacing a path average by entropy of the averaged density.

## Source-grounded route
- AZJ total_variance (blob b52734a688dd1476ccd76c363a30fd81120b8ffb): Var(g)=integrated block variance + Var(R_e g). Summing this identity over e gives exact one-step expected variance loss = Dir(g)/|S|.
- AZQ variance_agreement and dirichlet_agreement (blob 20b14fc0ad05033ec79d897e313b142c4a58c23a) and AZR volume_uniform_poincare (blob 7f013b28e94a1bcac3da0a45fab74315dbce37e0): apply L2 theorem to the continuous-map embedding of g; transport back to the genuine AZJ variance and Dirichlet forms. Thus Dir(g)>=(1-72|beta|)Var(g). This is the continuous trace of the genuine projection/energy structure; no abstract mixing assumption.
- Set r=1-(1-72|beta|)/|S|. For nonempty S and |beta|<1/72, 0<=r<1. Iterating the variance bound with positivity of the finite average and continuity preserved by AZF gives Path_n(Var)(g)<=r^n Var(g). Prefer explicit congrFun (Function.iterate_succ_apply' ...) as in BAQ R4, not rewriting through lambda-hidden notation.
- BAB remainder_bounds and entropy_bounds (blob 2ae44d6f89629a9ac19e12ff719f5e67b051dbf4): for a>0 and g>=a, 0<=Ent(g)<=(1/(2*a))*Var(g). Transfer the L2 bound using ContinuousMap.coeFn_toLp and integral congruence, or integrate the same proved pointwise remainder. The mean of a positive-lower-bounded g is at least a. AZY refresh_lower and AZF refresh_cont preserve the hypotheses at every refresh.
- Lift the entropy-versus-variance comparison through the same Path by induction using nonnegative weights. Then 0<=Path_n(Ent)(g)<=(1/(2*a))*r^n Var(g) -> 0. Use the pinned mathlib geometric convergence lemma after exact API verification.
- Combine with the already certified BAQ finite budget and q=1-7/(20|S|), 0<=q<1. Taking n->infinity gives Ent(g)<=(20/7)*sum_e E_mu[conditional entropy_e(g)]. This is a proposed next formal theorem, not yet certified. No lower-bound-dependent constant remains in the final inequality. Extension to arbitrary nonnegative measurable densities is a separate task.
- Separate terminal convergence from the subsequent tensorization integration theorem if needed. Do not conflate L2 heat-bath coercivity or entropy mixing with the physical Yang–Mills mass gap. No unqualified weak-coupling or continuum extrapolation.

## Verification
Preserve append-only, tighten-only, same-root, pinned Lean/mathlib/CodeAI, all historical evidence, no sorry/admit/native_decide/new axioms or disabled gates. Real Lean MCP then direct Lean then separate runner and artifact/tree audit. No promotion of this design to a certified theorem.
