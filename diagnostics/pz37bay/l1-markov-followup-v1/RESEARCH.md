# Conditional research plan: genuine Wilson L1 Markov semigroup and finite entropy

Date: 2026-12-15 JST. Status: mathematical derivation and pinned source API review only; NOT Lean-certified. No new theorem or canonical edit. No BAY success assumed.

## Fixed lineage and gates

- Canonical BAX merge: 7b450308a4b5f9e2afff5c74d608c97de1ef8891, tree 164d1f47e0d235f88ce9828fb8d0837d88a70b99, PR 7809.
- Publication run 49408484663: relay failure retained (artifact 16816866575, SHA-256 8dc8bac1aab987bea4d935a45c4a3aa759367f7ffdad972d8cae9864761f2548); fallback job 152079523375 still running at observation. Do not infer publication from merge.
- BAY fixed source blob 666550ec2c1d09c17d1736383d28338ac37765d2, not yet evaluated. First require exact canonical publication and BAY real MCP, direct Lean, separate runner, formal merge and publication. Bind actual future canonical rather than this research plan.
- Use real Wilson probability measure mu, nonnegative times; no extra strong-coupling restriction needed for Markov extension itself. Entropy decay retains nonempty finite S and |beta| <= 1/6912. No infinite-volume or continuum claim.

## Proposed dependency order (not declaration names yet)

1. For probability measure, J : L2 -> L1 has norm at most 1 and is continuous. Use BAY_toL1_ae, Lp norm definition, a.e. invariance of eLpNorm, and eLpNorm_le_eLpNorm_of_exponent_le with p=1, q=2. Derive Lipschitz estimate from linearity. For a general finite measure the factor is sqrt(mu(univ)); probability normalization is used only for the constant 1.
2. Mass preservation on all L1. Use BAY_semigroupL1_agrees and BAB_mean_integral, BAB_mean_mass to get equality on range J by integral_congr_ae. Both functions x -> integral(T1_t x) and x -> integral(x) are continuous by continuous_integral and continuity of T1_t. Their equality set is closed; BAY_inclusion_dense extends equality. No positivity or positive-density approximation is required at this stage.
3. Positivity from mass and contraction alone (shorter alternative to positive cone density). For x >= 0 a.e., let g=T1_t x. Then integral(g)=integral(x)=norm(x,1), while integral(g)<=integral(abs(g))=norm(g,1)<=norm(x,1). Thus equality holds. All integrands are integrable (Lp 1 and its norm); use integral_eq_iff_of_ae_le for g <= abs(g), or integral_eq_zero_iff_of_nonneg_ae for abs(g)-g. Hence g=abs(g) a.e. and g>=0 a.e. Translate with Lp.coeFn_nonneg. This proof needs mass equality, not a stronger positivity assumption. Preserve positive simple-function density as a fallback proof path, not a required assumption.
4. Order preservation follows by linearity and positivity applied to y-x. Absolute domination for arbitrary L1 input follows from -|x|<=x<=|x| and positivity. Keep these separate from entropy.
5. Semigroup identity and composition: BAY_semigroupL1_unique or closed equality on dense J. For t=0 use BAA_semigroup_zero. For s,t>=0, T1_s(T1_t(J x))=J(T2_s(T2_t x))=J(T2_(s+t) x). Use BAA_semigroup_add; track NNReal-to-real addition and continuous-linear-map composition, with no new semigroup hypothesis.
6. Strong continuity: approximate x in L1 by J y. For s,t>=0, norm(T1_t x-T1_s x,1)<=2*norm(x-J y,1)+norm(J(T2_t y-T2_s y),1). Use the J norm bound and continuity from BAA_semigroup_derivative for the last term. Choose y first, then t near s. This gives strong continuity at every nonnegative time without uniform generator-norm assumptions across volumes.

## Crucial entropy normalization correction

The actual AZY entropy used by BAW is H_mu(v)=integral(phi(v))-phi(integral(v)), phi(x)=x log x. It is not simply integral(Psi(v)) except when the mass is one. For a probability measure and Psi(x)=x log x-x+1 (x>=0), write H_mu(v)=integral(Psi(v))-Psi(m), m=integral(v). This identity and integrability must be proved before any Bochner-integral limit.

For x>=0 a.e. in L1 with finite integral(Psi(x)), set x_n=min(x,n+1). These are nonnegative bounded L2 representatives; convergence in L1 follows by dominated convergence. Let m_n=integral(x_n) -> m. Psi(x_n) increases pointwise to Psi(x): when x<=1 truncation is unchanged, and on [1,infinity) Psi is nondecreasing. Nonnegative lintegral monotone convergence, then finite-integral conversion, gives integral(Psi(x_n))->integral(Psi(x)). Continuity of Psi at zero must be retained, using continuous_mul_log. Thus H_mu(x_n)->H_mu(x); the masses m_n need not equal one.

For v_n=T1_t(J x_n), v=T1_t x, contraction gives L1 convergence, positivity gives nonnegative outputs, and mass preservation gives masses m_n and m. BAW_initial_decay gives H_mu(v_n)<=c H_mu(x_n), c=exp(-7*t/20). Hence integral(Psi(v_n))<=c H_mu(x_n)+Psi(m_n). Extract an a.e.-convergent subsequence from L1 convergence; use Fatou on ENNReal.ofReal(Psi(v_n)), taking an appropriate subsequence (the displayed upper bound converges). This yields a finite upper bound on the lintegral of Psi(v), proves integrability of Psi(v), and only then converts to Bochner integral. Since v is L1, phi(v)=Psi(v)+v-1 is integrable. Subtract Psi(m) to conclude H_mu(v)<=c H_mu(x). No use of default-zero Bochner integrals for nonintegrable outputs. Apply the resulting initial estimate at T1_r x using the semigroup law and proven finite entropy to get interval decay. Mass-zero case is covered (or separate via nonnegativity and integral zero); no division by m is required.

For probability densities, a future Pinsker step could translate entropy decay into TV decay with exponent 7/40 and initial-entropy factor; this is temporal mixing only, not yet spatial mixing, nor a physical Yang-Mills mass gap. Keep energy-entropy competition / Yoshida-type conditional mixing as main research direction.

## Pinned source observations

Repository sources at canonical root:
- BAA blob 7f15d0edeefa6b1072e9727f06d9ce551ff2cc18: semigroup_zero, semigroup_add, semigroup_derivative, semigroup_nonnegative, semigroup_mass (lines 252-318).
- BAB blob 2ae44d6f89629a9ac19e12ff719f5e67b051dbf4: mean_integral and mean_mass (lines 52-65).
- BAW blob 980402ff17909032559383db5e8187459521e670: dominated_entropy_tendsto explicitly uses integral(phi) minus phi(mean); interval_decay and initial_decay retain exact strong-coupling assumptions (lines 141-185, 203-252).

mathlib pin 5450b53e5ddc75d46418fabb605edbf36bd0beb6:
- Mathlib/MeasureTheory/Function/LpSeminorm/CompareExp.lean blob 8680d36fda8b27a0c4969b14c177e4b31257fb0d: eLpNorm_le_eLpNorm_mul_rpow_measure_univ (66), eLpNorm_le_eLpNorm_of_exponent_le (99).
- Mathlib/MeasureTheory/Integral/Bochner/Basic.lean blob 87ab61928e7dcbb769618fa20a5aa1c27774a035: integral_congr_ae (307), continuous_integral (334), integral_eq_zero_iff_of_nonneg_ae (742), integral_eq_iff_of_ae_le (755).
- Mathlib/MeasureTheory/Function/LpOrder.lean blob 5212b7ef885ea086cbb730c6d013eee10462b658: Lp.coeFn_le (47), Lp.coeFn_nonneg (50), OrderClosedTopology (69).
- Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean blob 96154ab299529646b7fde2144095304885614dba: denseRange_coeSimpleFuncNonnegToLpNonneg (735), fallback.
- Mathlib/Analysis/Normed/Operator/Extend.lean blob 647e36ecb281b3a81a1404f9dfd9e20fd7b8fe01: extendOfNorm_unique (213).
API names and statement fragments observed from fixed source; actual Lean elaboration, full import and coercion requirements, Fatou/lintegral API selection, and axiom sets remain unverified.
