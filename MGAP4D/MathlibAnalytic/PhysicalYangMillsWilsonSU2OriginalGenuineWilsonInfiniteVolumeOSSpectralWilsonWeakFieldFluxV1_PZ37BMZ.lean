import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedMotionV1_PZ37BMY
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Module
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Quotient.Basic
import MGAP4D.MathlibAnalytic.NormalizedCompactHaarInversion
import MGAP4D.MathlibAnalytic.SpecialUnitaryWilsonPlaquetteEnergyInversion
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2ThreeModeKrylovAdjacentPairHaarQuaternionOrbitComplexV5_PZ35D3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ComplexOrder Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 600000

set_option maxRecDepth 6000

theorem p4Q2PZ37BMZ_weak (a g k u U V Y : ℝ) :
    a*g*U+(V-k*u*Y)/3-(a*U+V)/3 = (g-1/3)*(a*U)-k*(u*Y/3) := by
  ring

theorem p4Q2PZ37BMZ_bound (g m k P Q : ℝ) (lo : (1-m)/3 ≤ g) (hi : g ≤ (1+m)/3)
    (small : m ≤ k) (hk : 0 ≤ k) (hp : |P| ≤ 1) (hq : |Q| ≤ 1) :
    |(g-1/3)*P-k*Q| ≤ 4*k/3 := by
  have h : |g-1/3| ≤ k/3 := abs_le.mpr ⟨by linarith, by linarith⟩
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hk]
  nlinarith [mul_le_mul h hp (abs_nonneg P) (by positivity : 0 ≤ k/3)]

theorem p4Q2PZ37BMZ_zero {E : Type} [NormedAddCommGroup E] (H : E → ℝ) (c : ℝ)
    (err : ∀ x, |H x-c| ≤ 4*‖x‖/3) : H 0 = c ∧ ContinuousAt H 0 := by
  have h0 : H 0 = c := by
    have h := err 0
    rw [norm_zero, mul_zero, zero_div] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  refine ⟨h0, Metric.continuousAt_iff.mpr ?_⟩
  intro ε he
  refine ⟨ε/2, by positivity, ?_⟩
  intro x hx
  rw [dist_zero_right] at hx
  rw [h0,Real.dist_eq]
  linarith [err x]

theorem p4Q2PZ37BMZ_divergence (y u k θ : ℝ) :
    (1-θ)*y+θ*((3*y+k*u*y)-k*u*y)/3 = y := by
  ring

theorem p4Q2PZ37BMZ_ibp (ρ : ℝ → ℝ) (m k : ℝ) (j : ℕ) (r : Continuous ρ)
    (center : (∫ x in (-1:ℝ)..1, (m-x)*ρ x) = 0)
    (F T : ℝ → ℝ) (hf : F = fun t => ∫ x in (-1:ℝ)..t, (m-x)*ρ x)
    (ht : T = fun x => 1+k*(1-x)) :
    (∫ x in (-1:ℝ)..1, k*((m-x)*ρ x)*T x^j -
      (j:ℝ)*k^2*F x*T x^(j-1)) = 0 := by
  have df (x : ℝ) : HasDerivAt F ((m-x)*ρ x) x := by
    rw [hf]
    exact p4Q2PZ37BMX_flux ρ m x r
  have dt (x : ℝ) : HasDerivAt T (-k) x := by
    rw [ht]
    convert (((hasDerivAt_id' x).const_sub (1:ℝ)).const_mul k).const_add (1:ℝ) using 1
    ring
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have ct : Continuous T := continuous_iff_continuousAt.mpr fun x => (dt x).continuousAt
  have d (x : ℝ) : HasDerivAt (fun t => k*F t*T t^j)
      (k*((m-x)*ρ x)*T x^j - (j:ℝ)*k^2*F x*T x^(j-1)) x := by
    convert ((df x).const_mul k).mul ((dt x).pow j) using 1
    simp only [Pi.pow_apply]
    ring
  have l : F (-1) = 0 := by simp [hf]
  have h : F 1 = 0 := by rw [hf]; exact center
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => k*F t*T t^j)
    (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [l,h]

theorem p4Q2PZ37BMZ_moments (ρ F T : ℝ → ℝ) (m k : ℝ) (r : Continuous ρ)
    (center : (∫ x in (-1:ℝ)..1, (m-x)*ρ x) = 0)
    (hf : F = fun t => ∫ x in (-1:ℝ)..t, (m-x)*ρ x)
    (ht : T = fun x => 1+k*(1-x)) (hk : 0 ≤ k)
    (pos : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ ρ x)
    (mean : k*(1-m) ≤ 3/2)
    (flux : ∀ x ∈ Icc (-1:ℝ) 1, k*F x ≤ (1-x)*ρ x)
    (mass : (∫ x in (-1:ℝ)..1, ρ x) = 1) :
    (∫ x in (-1:ℝ)..1, T x^6*ρ x) ≤ 675675/64 := by
  have cf : Continuous F := by
    rw [hf]
    exact continuous_iff_continuousAt.mpr fun x => (p4Q2PZ37BMX_flux ρ m x r).continuousAt
  have ct : Continuous T := by rw [ht]; fun_prop
  apply p4Q2PZ37BMY_six (fun j => ∫ x in (-1:ℝ)..1, T x^j*ρ x)
  · simpa using mass
  intro j _
  have h := p4Q2PZ37BMZ_ibp ρ m k j r center F T hf ht
  change (∫ x in (-1:ℝ)..1, T x^(j+1)*ρ x) ≤ (5/2+(j:ℝ))*(∫ x in (-1:ℝ)..1, T x^j*ρ x)
  rw [← intervalIntegral.integral_const_mul, ← sub_nonpos,
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), ← h]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  have e : T x = 1+k*(1-x) := by rw [ht]
  have hx' := pos x hx
  have ht' : 0 < T x := by nlinarith [hx.2]
  have a : (j:ℝ)*k^2*F x*T x^(j-1) ≤ (j:ℝ)*T x^j*ρ x := by
    have b : k^2*F x ≤ T x*ρ x := by nlinarith [congrArg (fun z : ℝ => z*ρ x) e, mul_le_mul_of_nonneg_left (flux x hx) hk]
    cases j with
    | zero => simp
    | succ i =>
      rw [Nat.succ_sub_one, pow_succ (T x) i]
      nlinarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ ((i.succ:ℝ)*T x^i) by positivity)]
  rw [pow_succ]
  have b : T x - 5/2 ≤ k*(m-x) := by linarith
  nlinarith only [a, mul_le_mul_of_nonneg_right b (show 0 ≤ T x^j*ρ x by positivity)]

theorem p4Q2PZ37BMZ_cross (s D U V W L : ℝ) (hs : 0 < s)
    (h : |U| * s + |V| * |W| ≤ L*s^2) (eq : D = (U*s-V*W)/s^2) :
    |D| ≤ L := by
  rw [eq, abs_div, abs_of_pos (sq_pos_of_pos hs), div_le_iff₀ (sq_pos_of_pos hs)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hs]
  exact h

theorem p4Q2PZ37BMZ_rows (S T : Finset ℕ) (d : ℕ → ℝ) (e : ℕ → ℕ → ℝ)
    (N : ℕ → Finset ℕ) (L : ℝ) (hl : 0 ≤ L) (hd : ∀ i ∈ S, 0 ≤ d i)
    (size : ∀ i ∈ S, (N i).card ≤ 18)
    (locality : ∀ i ∈ S, ∀ j ∈ T, j ∉ N i → e i j = 0)
    (bound : ∀ i ∈ S, ∀ j ∈ T, j ∈ N i → |e i j| ≤ L*d i) :
    |∑ i ∈ S, ∑ j ∈ T, e i j| ≤ (18*L)*∑ i ∈ S, |d i| := by
  apply p4Q2PZ37BMY_coupled S T d e (18*L) hd
  intro i hi
  calc
    _ = ∑ j ∈ T ∩ N i, |e i j| := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro j hj hn
      rw [locality i hi j hj (fun h => hn (Finset.mem_inter.mpr ⟨hj,h⟩)), abs_zero]
    _ ≤ ∑ _j ∈ T ∩ N i, L*d i := Finset.sum_le_sum fun j hj =>
      bound i hi j (Finset.mem_inter.mp hj).1 (Finset.mem_inter.mp hj).2
    _ ≤ _ := by
      have hh : ((T ∩ N i).card:ℝ) ≤ 18 := by
        exact_mod_cast (Finset.card_le_card (show T ∩ N i ⊆ N i from Finset.inter_subset_right)).trans (size i hi)
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (18:ℝ)]
      exact mul_le_mul_of_nonneg_right hh (mul_nonneg hl (hd i hi))

theorem p4Q2PZ37BMZ_variance (D C R V «λ₀» : ℝ) (h : V = D+C+R) (r : 0 ≤ R)
    (c : |C| ≤ «λ₀»*D) : (1-«λ₀»)*D ≤ V := by
  linarith [(abs_le.mp c).1]

theorem p4Q2PZ37BMZ_budget (δ m W E : ℕ → ℝ) (n : ℕ) (X B M K : ℝ)
    (total : (∑ i ∈ Finset.range n, δ i) = X-1)
    (pos : ∀ i < n, 0 < δ i) (mesh : ∀ i < n, δ i ≤ K)
    (hm : 0 ≤ M) (charge : ∀ i < n, 0 ≤ E i)
    (cases' : ∀ i < n, m i ≤ M ∨ W i ≤ E i)
    (ex : (∑ i ∈ Finset.range n, E i) ≤ B)
    (scale : B+M*K*(X-1) ≤ 38) :
    (∑ i ∈ Finset.range n, min ((δ i)^2*m i) (W i)) ≤ 38 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (E i + M*K*δ i) := by
      apply Finset.sum_le_sum
      intro i hi
      have q := Finset.mem_range.mp hi
      have p := pos i q
      have t := mesh i q
      rcases cases' i q with h|h
      · refine (min_le_left _ _).trans ?_
        nlinarith only [charge i q,mul_le_mul_of_nonneg_left h (sq_nonneg (δ i)),
          mul_le_mul_of_nonneg_right t (mul_nonneg hm p.le)]
      · refine (min_le_right _ _).trans ?_
        exact h.trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hm (p.le.trans t)) p.le))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, total]
      linarith

theorem p4Q2PZ37BMZ_joint (δ m b τ : ℕ → ℝ) (n : ℕ) (a X : ℝ)
    (ha : a ≤ 1) (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (total : (∑ i ∈ Finset.range n, δ i) = X-1)
    (pos : ∀ i < n, 0 < δ i) (hm : ∀ i < n, 0 < m i)
    (ht : ∀ i < n, 0 < τ i) (hb : ∀ i < n, 0 ≤ b i)
    (E : ℕ → ℝ) (B M K : ℝ) (mesh : ∀ i < n, δ i ≤ K)
    (hM : 0 ≤ M) (charge : ∀ i < n, 0 ≤ E i)
    (split : ∀ i < n, m i ≤ M ∨ 2704*(b i/τ i) ≤ E i)
    (ex : (∑ i ∈ Finset.range n, E i) ≤ B)
    (cost : B+M*K*(X-1) ≤ 38) :
    ∃ t α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧
      (∑ i ∈ Finset.range n, ((δ i)⁻¹+(1+t i)^2*m i)*(α i-α (i+1))^2) +
      (∑ i ∈ Finset.range n, (t i)^2*(b i/τ i)*(α (i+1))^2) ≤ 1/30 := by
  exact p4Q2PZ37BMY_trial δ m b τ n a X ha time scale total pos hm ht hb
    (p4Q2PZ37BMZ_budget δ m (fun i => 2704*(b i/τ i)) E n X B M K total pos mesh hM charge split ex cost)

theorem p4Q2PZ37BMZ_limit (G D : Fin 4 → ℕ → ℝ) (g d : Fin 4 → ℝ) (c ε : ℝ)
    (hg : ∀ i, Tendsto (G i) atTop (𝓝 (g i)))
    (hd : ∀ i, Tendsto (D i) atTop (𝓝 (d i)))
    (gram : ∀ i n, ε ≤ G i n)
    (gap : ∀ i n, c*G i n ≤ D i n) :
    ∀ i, ε ≤ g i ∧ c*g i ≤ d i := by
  intro i
  exact ⟨ge_of_tendsto (hg i) (Eventually.of_forall (gram i)),
    le_of_tendsto_of_tendsto ((tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).mul (hg i))
      (hd i) (Eventually.of_forall (gap i))⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_weak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_divergence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_ibp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMZ_limit
