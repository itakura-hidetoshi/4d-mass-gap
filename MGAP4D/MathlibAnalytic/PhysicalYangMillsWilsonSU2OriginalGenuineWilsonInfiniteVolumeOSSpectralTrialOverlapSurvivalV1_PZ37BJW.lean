import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralFiniteSpectralWeightV1_PZ37BJV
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

theorem p4Q2PZ37BJW_overlap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (y z u v w : E) (h : ℝ) (hp : 0 < h) (hit : h ≤ |⟪y,z⟫_ℝ|)
    (split : ⟪y,z⟫_ℝ = ⟪u,v⟫_ℝ + ⟪y,w⟫_ℝ) (hv : ‖v‖ ≤ 1)
    (small : ‖y‖^2 * ‖w‖^2 ≤ (h/2)^2) : (h/2)^2 ≤ ‖u‖^2 := by
  have err : ‖y‖ * ‖w‖ ≤ h/2 := by
    rw [← mul_pow] at small
    by_contra! bad
    linarith only [small,mul_pos (sub_pos.mpr bad) (show 0 < ‖y‖*‖w‖+h/2 by positivity)]
  rw [split] at hit
  have a := hit.trans (abs_add_le _ _)
  have b := (abs_real_inner_le_norm u v).trans
    (mul_le_of_le_one_right (norm_nonneg _) hv)
  have c := (abs_real_inner_le_norm y w).trans err
  exact pow_le_pow_left₀ (by positivity) (by linarith only [a,b,c] : h/2 ≤ ‖u‖) 2

theorem p4Q2PZ37BJW_tail (a M : ℝ) (ha : 0 < a) (hm : 0 < M)
    (small : 4*a*M ≤ 1) : 2*a*M ≤ 1 - Real.exp (-(4*a*M)) := by
  rw [Real.exp_neg,← one_div,le_sub_comm,div_le_iff₀ (Real.exp_pos _)]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*a*M))
    (show 0 ≤ 1-2*a*M by linarith)
  linarith only [h,mul_nonneg (show 0 ≤ 4*a*M by positivity)
    (show 0 ≤ 1-4*a*M by linarith)]

theorem p4Q2PZ37BJW_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P : E →L[ℝ] E) (y z : E) (a M D B h : ℝ)
    (ha : 0 < a) (hm : 0 < M) (hp : 0 < h) (small : 4*a*M ≤ 1)
    (hit : h ≤ |⟪y,z⟫_ℝ|) (cap : ‖y‖^2 ≤ B) (hz : ‖z‖ ≤ 1)
    (sym : ⟪P y,z⟫_ℝ = ⟪y,P z⟫_ℝ)
    (cost : (1 - Real.exp (-(4*a*M))) * ‖z-P z‖^2 ≤ D*a)
    (cut : 2*B*D ≤ M*h^2) : (h/2)^2 ≤ ‖P y‖^2 := by
  refine p4Q2PZ37BJW_overlap y z (P y) z (z-P z) h hp hit ?_ hz ?_
  · rw [sym,inner_sub_right]
    ring
  · have ht := (mul_le_mul_of_nonneg_right (p4Q2PZ37BJW_tail a M ha hm small)
      (sq_nonneg ‖z-P z‖)).trans cost
    have b : 0 ≤ B := (sq_nonneg _).trans cap
    apply le_trans (mul_le_mul_of_nonneg_right cap (sq_nonneg _))
    apply le_of_mul_le_mul_left _ (show 0 < a*M by positivity)
    linarith only [mul_le_mul_of_nonneg_left ht b,mul_le_mul_of_nonneg_left cut ha.le]

theorem p4Q2PZ37BJW_move {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (y z : E) (k : ℕ) :
    ⟪(U^k) y,(U^k) z⟫_ℝ = ⟪y,(U^(k+k)) z⟫_ℝ := by
  have aux (n : ℕ) (v : E) : ⟪(U^n) y,v⟫_ℝ = ⟪y,(U^n) v⟫_ℝ := by
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      have e := ContinuousLinearMap.adjoint_inner_left U v ((U^n) y)
      rw [ad] at e
      calc
        _ = ⟪U ((U^n) y),v⟫_ℝ := by rw [pow_succ',ContinuousLinearMap.mul_apply]
        _ = ⟪y,(U^n) (U v)⟫_ℝ := e.trans (ih (U v))
        _ = _ := by rw [pow_succ,ContinuousLinearMap.mul_apply]
  rw [aux,pow_add,ContinuousLinearMap.mul_apply]

theorem p4Q2PZ37BJW_drift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (hn : ‖U‖ ≤ 1)
    (z : E) (k : ℕ) (a L τ : ℝ) (ha : 0 < a) (hl : 0 ≤ L)
    (unit : ‖z‖ = 1) (loss : 1 - ‖U z‖^2 ≤ 2*a*L)
    (small : 4*a*L ≤ 1) (span : 4*a*k ≤ τ) :
    ‖z - (U^(k+k)) z‖^2 ≤ L*τ := by
  let C := fun i : ℕ => ‖(U^i) z‖^2
  have h0 : C 0 = 1 := by simp [C,unit]
  have h1 : C 1 = ‖U z‖^2 := by simp [C]
  have low := p4Q2PZ37BJU_extend U ad z C (fun _ => rfl) 0 k a L 1 τ ha
    one_pos hl small span h0.ge (by rw [h0,h1,mul_one]; exact loss)
  rw [zero_add,mul_one] at low
  have dec := (p4Q2PZ37BGC_time U ad hn z C (fun _ => rfl)).1
    (Nat.le_add_right k k)
  have eq : C k = ⟪z,(U^(k+k)) z⟫_ℝ := by
    exact (real_inner_self_eq_norm_sq ((U^k) z)).symm.trans (p4Q2PZ37BJW_move U ad z z k)
  rw [norm_sub_sq_real,unit,← eq]
  change 1^2 - 2*C k + C (k+k) ≤ L*τ
  linarith only [dec,low,Real.add_one_le_exp (-L*τ)]

theorem p4Q2PZ37BJW_trial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (hn : ‖U‖ ≤ 1)
    (y z : E) (k : ℕ) (a L τ h : ℝ) (ha : 0 < a) (hl : 0 ≤ L)
    (hp : 0 < h) (unit : ‖z‖ = 1) (loss : 1 - ‖U z‖^2 ≤ 2*a*L)
    (small : 4*a*L ≤ 1) (span : 4*a*k ≤ τ) (hit : h ≤ |⟪y,z⟫_ℝ|)
    (budget : ‖y‖^2 * (L*τ) ≤ (h/2)^2) : (h/2)^2 ≤ ‖(U^k) y‖^2 := by
  have dec := (p4Q2PZ37BGC_time U ad hn z (fun i => ‖(U^i) z‖^2) (fun _ => rfl)).1
    (Nat.zero_le k)
  simp only [pow_zero,ContinuousLinearMap.one_apply,unit,one_pow] at dec
  have hv : ‖(U^k) z‖ ≤ 1 := by
    by_contra! bad
    linarith only [dec,mul_pos (sub_pos.mpr bad) (show 0 < ‖(U^k) z‖+1 by positivity)]
  have eq : ⟪y,z⟫_ℝ = ⟪(U^k) y,(U^k) z⟫_ℝ + ⟪y,z-(U^(k+k)) z⟫_ℝ := by
    rw [p4Q2PZ37BJW_move U ad,inner_sub_right]
    ring
  exact p4Q2PZ37BJW_overlap y z _ _ _ h hp hit eq hv
    ((mul_le_mul_of_nonneg_left (p4Q2PZ37BJW_drift U ad hn z k a L τ ha hl unit loss
      small span) (sq_nonneg _)).trans budget)

theorem p4Q2PZ37BJW_window {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (hn : ‖U‖ ≤ 1)
    (y z : E) (k l : ℕ) (a L τ h δ B t : ℝ) (ha : 0 < a) (hl : 0 ≤ L)
    (hp : 0 < h) (unit : ‖z‖ = 1) (loss : 1 - ‖U z‖^2 ≤ 2*a*L)
    (small : 4*a*L ≤ 1) (span : 4*a*k ≤ τ) (hit : h ≤ |⟪y,z⟫_ℝ|)
    (budget : ‖y‖^2 * (L*τ) ≤ (h/2)^2) (hd : 0 < δ) (hb : 0 < B)
    (cap : ‖y‖^2 ≤ B) (first : δ ≤ 4*a*k) (last : 4*a*l ≤ t)
    (fine : 4*a*(2*B/(δ*(h/2)^2)) ≤ 1) :
    Real.exp (-(2*B/(δ*(h/2)^2))*t)*(h/2)^2 ≤ ‖(U^(k+l)) y‖^2 := by
  have mid := p4Q2PZ37BJW_trial U ad hn y z k a L τ h ha hl hp unit loss small span hit budget
  have e := p4Q2PZ37BJU_window U ad hn y (fun i => ‖(U^i) y‖^2) (fun _ => rfl)
    0 k l a δ B ((h/2)^2) t ha hd (by positivity) hb fine first last
    (by simpa only [pow_zero,ContinuousLinearMap.one_apply] using cap)
    (by simpa only [zero_add] using mid)
  simpa only [zero_add] using e

theorem p4Q2PZ37BJW_scale {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (z : E) (a c D : ℝ)
    (unit : ‖z‖ = 1) (loss : 1 - ‖U z‖^2 ≤ D*a) (tiny : c*a ≤ 1)
    (all : ∀ v : E, c*a*‖v‖^2 ≤ ‖v‖^2 - ‖U v‖^2) :
    c*a/2 ≤ 1 - ‖U‖ ∧ 1 - ‖U‖ ≤ D*a := by
  constructor
  · have bound : ‖U‖ ≤ 1-c*a/2 := by
      apply U.opNorm_le_bound (by linarith)
      intro v
      have pos := mul_nonneg (show 0 ≤ 1-c*a/2 by linarith) (norm_nonneg v)
      have sq : ‖U v‖^2 ≤ ((1-c*a/2)*‖v‖)^2 := by
        linarith only [all v,sq_nonneg (c*a*‖v‖)]
      by_contra! bad
      have p := add_pos_of_pos_of_nonneg (pos.trans_lt bad) pos
      linarith only [sq,mul_pos (sub_pos.mpr bad) p]
    linarith
  · apply p4Q2PZ37BJV_rate U z (fun i => ‖(U^i) z‖^2) (fun _ => rfl) 0 a D hn
    · simp [unit]
    · simpa [unit] using loss

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJW_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJW_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJW_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJW_move
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJW_drift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJW_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJW_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJW_scale
