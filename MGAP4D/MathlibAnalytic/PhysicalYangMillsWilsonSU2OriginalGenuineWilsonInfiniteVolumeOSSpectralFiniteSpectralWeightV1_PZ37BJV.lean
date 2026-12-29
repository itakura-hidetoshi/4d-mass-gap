import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralPositiveTimeScalingCriterionV1_PZ37BJU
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

theorem p4Q2PZ37BJV_kernel (e s δ τ M : ℝ) (he : 0 ≤ e) (hd : 0 ≤ δ)
    (hs : δ ≤ s) (ht : s ≤ τ) :
    Real.exp (-τ*M) * (if e ≤ M then (1:ℝ) else 0) ≤ Real.exp (-s*e) ∧
    Real.exp (-s*e) ≤ (if e ≤ M then (1:ℝ) else 0) + Real.exp (-δ*M) := by
  by_cases h : e ≤ M
  · rw [if_pos h, mul_one]
    have h₁ := mul_le_mul_of_nonneg_right ht he
    have h₂ := mul_le_mul_of_nonneg_left h (hd.trans (hs.trans ht))
    exact ⟨Real.exp_le_exp.mpr (by linarith only [h₁,h₂]),
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hd.trans hs)) he)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
  · rw [if_neg h, mul_zero, zero_add]
    have h₁ := mul_le_mul_of_nonneg_right hs he
    have h₂ := mul_le_mul_of_nonneg_left ((not_le.mp h).le) hd
    exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (by linarith only [h₁,h₂])⟩

theorem p4Q2PZ37BJV_band {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (E : Ω → ℝ) (s δ τ M B : ℝ) (he : ∀ x, 0 ≤ E x)
    (hd : 0 ≤ δ) (hs : δ ≤ s) (ht : s ≤ τ)
    (cap : (∫ _ : Ω, (1:ℝ) ∂μ) ≤ B)
    (hf : Integrable (fun x => Real.exp (-s * E x)) μ)
    (hg : Integrable (fun x => if E x ≤ M then (1:ℝ) else 0) μ) :
    Real.exp (-τ*M) * (∫ x, (if E x ≤ M then (1:ℝ) else 0) ∂μ) ≤
      (∫ x, Real.exp (-s * E x) ∂μ) ∧
    (∫ x, Real.exp (-s * E x) ∂μ) ≤
      (∫ x, (if E x ≤ M then (1:ℝ) else 0) ∂μ) + Real.exp (-δ*M) * B := by
  have h := fun x => p4Q2PZ37BJV_kernel (E x) s δ τ M (he x) hd hs ht
  constructor
  · rw [← integral_const_mul]
    exact integral_mono (hg.const_mul _) hf (fun x => (h x).1)
  · have hc : Integrable (fun _ : Ω => Real.exp (-δ*M) * (1:ℝ)) μ := integrable_const _
    have hu := integral_mono hf (hg.add hc) (fun x => by
      change Real.exp (-s * E x) ≤ (if E x ≤ M then (1:ℝ) else 0) + Real.exp (-δ*M) * 1
      rw [mul_one]
      exact (h x).2)
    simp only [Pi.add_apply] at hu
    rw [integral_add hg hc, integral_const_mul] at hu
    exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left cap (Real.exp_pos _).le))

theorem p4Q2PZ37BJV_cut (B b δ : ℝ) (hB : 0 < B) (hb : 0 < b) (hd : 0 < δ)
    (hle : b ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ Real.exp (-δ*M)*B ≤ b/2 := by
  refine ⟨Real.log (2*B/b)/δ, div_nonneg (Real.log_nonneg
    ((le_div_iff₀ hb).mpr (by linarith))) hd.le, ?_⟩
  rw [neg_mul, show δ * (Real.log (2*B/b)/δ) = Real.log (2*B/b) by field_simp, Real.exp_neg, Real.exp_log (by positivity)]
  exact le_of_eq (by field_simp)

theorem p4Q2PZ37BJV_survival (C : ℕ → ℝ) (W : ℕ → ℝ → ℝ) (B δ τ : ℝ)
    (hB : 0 < B) (hd : 0 < δ)
    (bounds : ∀ M : ℝ, 0 ≤ M → ∀ᶠ n in atTop,
      Real.exp (-τ*M)*W n M ≤ C n ∧ C n ≤ W n M + Real.exp (-δ*M)*B) :
    (∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ C n) ↔
    (∃ M w : ℝ, 0 ≤ M ∧ 0 < w ∧ ∀ᶠ n in atTop, w ≤ W n M) := by
  constructor
  · rintro ⟨b,hb,h⟩
    have hp : 0 < min b B := lt_min hb hB
    obtain ⟨M,hM,tail⟩ := p4Q2PZ37BJV_cut B (min b B) δ hB hp hd (min_le_right _ _)
    refine ⟨M,min b B/2,hM,half_pos hp,?_⟩
    filter_upwards [h,bounds M hM] with n hn hu
    linarith only [tail,hu.2,(min_le_left b B).trans hn]
  · rintro ⟨M,w,hM,hw,h⟩
    refine ⟨Real.exp (-τ*M)*w,by positivity,?_⟩
    filter_upwards [h,bounds M hM] with n hn hu
    exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans hu.1

theorem p4Q2PZ37BJV_loss {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E →L[ℝ] E) (ad : U.adjoint = U) (x : E) (C : ℕ → ℝ)
    (curve : ∀ j, C j = ‖(U^j) x‖^2) (j k : ℕ) (a L τ M δ B : ℝ)
    (ha : 0 < a) (hL : 0 ≤ L) (small : 4*a*L ≤ 1) (span : 4*a*k ≤ τ)
    (pos : 0 < C j) (loss : C j - C (j+1) ≤ 2*a*L*C j)
    (upper : C (j+k) ≤ B + Real.exp (-δ*M)*C j)
    (tail : Real.exp (-δ*M) ≤ Real.exp (-L*τ)/2) :
    Real.exp (-L*τ)/2 ≤ B / C j := by
  have lo := p4Q2PZ37BJU_extend U ad x C curve j k a L (C j) τ ha pos hL small span
    le_rfl loss
  rw [le_div_iff₀ pos]
  linarith only [lo,upper,mul_le_mul_of_nonneg_right tail pos.le]

theorem p4Q2PZ37BJV_rate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (U : E →L[ℝ] E) (x : E) (C : ℕ → ℝ)
    (curve : ∀ j, C j = ‖(U^j) x‖^2) (j : ℕ) (a D : ℝ)
    (hu : ‖U‖ ≤ 1) (pos : 0 < C j) (loss : C j - C (j+1) ≤ D*a*C j) :
    1 - ‖U‖ ≤ D*a := by
  have h := p4Q2PZ37BJU_envelope U x C curve j 1 ‖U‖ (C j) le_rfl le_rfl
  rw [pow_one] at h
  have hsq : ‖U‖^2 ≤ ‖U‖ := by nlinarith [norm_nonneg U]
  apply le_of_mul_le_mul_right _ pos
  linarith only [h,loss,mul_le_mul_of_nonneg_right hsq pos.le]

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJV_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJV_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJV_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJV_survival
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJV_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJV_rate
