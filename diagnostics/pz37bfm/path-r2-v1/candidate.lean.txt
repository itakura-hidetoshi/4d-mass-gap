import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSStrongCouplingScalingL2SpectralRayV5_PZ37BFL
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

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
local notation "EvenRate(" n ")" => Real.exp (-(7/11520 : ℝ) * (n : ℝ))

theorem p4Q2PZ37BFM_bound (ρ : Measure ℝ) [IsFiniteMeasure ρ] (m t : ℝ)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hρ : ∀ᵐ x ∂ρ, m ≤ x) :
    Integrable (fun x => Real.exp (-t*x)) ρ ∧
    (∫ x, Real.exp (-t*x) ∂ρ) ≤ ρ.real univ := by
  have h : ∀ᵐ x ∂ρ, Real.exp (-t*x) ≤ 1 := by
    filter_upwards [hρ] with x hx
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hm.trans hx))
  have hi : Integrable (fun x => Real.exp (-t*x)) ρ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [h] with x hx
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hx
  refine ⟨hi,?_⟩
  simpa only [integral_const, smul_eq_mul, mul_one] using
    integral_mono_ae hi (integrable_const (1 : ℝ)) h

theorem p4Q2PZ37BFM_tail (ρ : Measure ℝ) [IsFiniteMeasure ρ] (m t M B : ℝ)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (hρ : ∀ᵐ x ∂ρ, m ≤ x) (hb : ρ.real univ ≤ B) :
    (∫ x, Real.exp (-t*x) ∂ρ) - B * Real.exp (-t*M) ≤ ρ.real (Icc m M) := by
  have hi := (p4Q2PZ37BFM_bound ρ m t hm ht hρ).1
  have hj := (integrable_const (μ := ρ) (1 : ℝ)).indicator (show MeasurableSet (Icc m M) from measurableSet_Icc)
  have hk := integrable_const (μ := ρ) (Real.exp (-t*M))
  apply sub_le_iff_le_add.mpr
  refine (integral_mono_ae hi (hj.add hk) ?_).trans ?_
  · filter_upwards [hρ] with x hx
    change Real.exp (-t*x) ≤ (Icc m M).indicator (fun _ => (1 : ℝ)) x + Real.exp (-t*M)
    by_cases h : x ≤ M
    · rw [indicator_of_mem (show x ∈ Icc m M from ⟨hx,h⟩)]
      exact le_add_of_le_of_nonneg (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hm.trans hx))) (Real.exp_pos _).le
    · rw [indicator_of_notMem (show x ∉ Icc m M from fun u => h u.2), zero_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge h) (neg_nonpos.mpr ht))
  · simp only [Pi.add_apply]
    rw [integral_add hj hk, integral_indicator measurableSet_Icc, setIntegral_const,
      integral_const, smul_eq_mul, smul_eq_mul, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)

theorem p4Q2PZ37BFM_cutoff (ρ : Measure ℝ) [IsFiniteMeasure ρ] (m s t B ε : ℝ)
    (hm : 0 ≤ m) (hs : 0 < s) (ht : s ≤ t) (he : 0 < ε)
    (hρ : ∀ᵐ x ∂ρ, m ≤ x) (hb : ρ.real univ ≤ B)
    (hc : ε ≤ ∫ x, Real.exp (-t*x) ∂ρ) :
    ε/2 ≤ ρ.real (Icc m (Real.log (2*B/ε)/s)) := by
  have ht' := hs.le.trans ht
  have eb := hc.trans ((p4Q2PZ37BFM_bound ρ m t hm ht' hρ).2.trans hb)
  have b := he.trans_le eb
  have pos : 0 ≤ Real.log (2*B/ε)/s :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith))) hs.le
  have eq : B * Real.exp (-s*(Real.log (2*B/ε)/s)) = ε/2 := by
    rw [neg_mul, show s*(Real.log (2*B/ε)/s) = Real.log (2*B/ε) by field_simp, Real.exp_neg, Real.exp_log (by positivity : 0 < 2*B/ε)]
    field_simp
  have ub := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg ht) pos)) b.le
  rw [eq] at ub
  exact le_trans (by linarith : ε/2 ≤ (∫ x, Real.exp (-t*x) ∂ρ) -
    B * Real.exp (-t*(Real.log (2*B/ε)/s))) (p4Q2PZ37BFM_tail ρ m t _ B hm ht' hρ hb)

theorem p4Q2PZ37BFM_sequence (ρ : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ρ n)]
    (τ : ℕ → ℝ) (m t B ε : ℝ) (hm : 0 ≤ m) (ht : 0 < t) (he : 0 < ε)
    (tk : Tendsto τ atTop (𝓝 t)) (hρ : ∀ᶠ n in atTop, ∀ᵐ x ∂ρ n, m ≤ x)
    (hb : ∀ᶠ n in atTop, (ρ n).real univ ≤ B)
    (hc : ∀ᶠ n in atTop, ε ≤ ∫ x, Real.exp (-(τ n)*x) ∂ρ n) :
    ∀ᶠ n in atTop, ε/2 ≤ (ρ n).real (Icc m (2*Real.log (2*B/ε)/t)) := by
  filter_upwards [tk.eventually_const_lt (show t/2 < t by linarith), hρ, hb, hc] with n hn hr h c
  rw [show 2*Real.log (2*B/ε)/t = Real.log (2*B/ε)/(t/2) by ring]
  exact p4Q2PZ37BFM_cutoff (ρ n) m _ _ B ε hm (by positivity) hn.le he hr h c

theorem p4Q2PZ37BFM_limit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) (S : H →L[ℝ] H) (ρ : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ρ n)]
    (τ : ℕ → ℝ) (m t B ε : ℝ) (hm : 0 ≤ m) (ht : 0 < t) (he : 0 < ε)
    (tk : Tendsto τ atTop (𝓝 t)) (hρ : ∀ᶠ n in atTop, ∀ᵐ y ∂ρ n, m ≤ y)
    (hb : ∀ᶠ n in atTop, (ρ n).real univ ≤ B)
    (hc : ∀ᶠ n in atTop, ε ≤ ∫ y, Real.exp (-(τ n)*y) ∂ρ n)
    (conv : Tendsto (fun n => ∫ y, Real.exp (-(τ n)*y) ∂ρ n) atTop (𝓝 ⟪x,S x⟫_ℝ)) :
    ε ≤ ⟪x,S x⟫_ℝ ∧ x ≠ 0 ∧
    ∀ᶠ n in atTop, ε/2 ≤ (ρ n).real (Icc m (2*Real.log (2*B/ε)/t)) := by
  have lo := ge_of_tendsto conv hc
  refine ⟨lo,?_,p4Q2PZ37BFM_sequence ρ τ m t B ε hm ht he tk hρ hb hc⟩
  intro h
  subst x
  exact (not_le_of_gt he) (by simpa using lo)

theorem p4Q2PZ37BFM_obstruction (a : ℕ → ℝ) (k : ℕ → ℕ) (t : ℝ)
    (ha : ∀ n, 0 < a n) (az : Tendsto a atTop (𝓝 0)) (ht : 0 < t)
    (tk : Tendsto (fun n => 2*a n*(k n:ℝ)) atTop (𝓝 t))
    (R : ℕ → ℝ → ℝ → Prop)
    (bound : ∀ n q c, R n q c → 0 ≤ c ∧ c ≤ q * EvenRate((k n)))
    (q : ℕ → ℝ) (B : ℝ) (hb : ∀ n, q n ≤ B) (ρ : ℕ → Measure ℝ)
    (same : ∀ n, R n (q n) (∫ y, Real.exp (-(2*a n*(k n:ℝ))*y) ∂ρ n)) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ ∫ y, Real.exp (-(2*a n*(k n:ℝ))*y) ∂ρ n := by
  have rate := (p4Q2PZ37BFL_clock a k t ha az ht tk).2
  exact (p4Q2PZ37BFL_vanish k R rate bound q
    (fun n => ∫ y, Real.exp (-(2*a n*(k n:ℝ))*y) ∂ρ n) B same hb).2.2

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFM_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFM_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFM_cutoff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFM_sequence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFM_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFM_obstruction
