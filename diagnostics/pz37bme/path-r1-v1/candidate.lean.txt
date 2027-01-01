import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveResidualV1_PZ37BMD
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

theorem p4Q2PZ37BME_weak {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (l : E →L[ℝ] ℝ) :
    ∃! v : E, ∀ y : E, ⟪v,y⟫_ℝ = l y := by
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ E).surjective l
  have h : ∀ y : E, ⟪v,y⟫_ℝ = l y := fun y => DFunLike.congr_fun hv y
  refine ⟨v,h,?_⟩
  intro w hw
  have z : ⟪w-v,w-v⟫_ℝ = 0 := by rw [inner_sub_left,hw,h,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp z)

theorem p4Q2PZ37BME_project {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (sym : ∀ u v, ⟪P u,v⟫_ℝ = ⟪u,P v⟫_ℝ)
    (idem : ∀ u, P (P u) = P u) (s y : E) (keep : P y = y) :
    ⟪P s,y⟫_ℝ = ⟪s,y⟫_ℝ ∧ ‖P s‖^2 + ‖s-P s‖^2 = ‖s‖^2 := by
  exact ⟨by rw [sym,keep],p4Q2PZ37BMD_gauge P sym idem s⟩

theorem p4Q2PZ37BME_reach {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : E →ₗ[ℝ] E) (Q : F →ₗ[ℝ] F) (B : E →ₗ[ℝ] F)
    (sym : ∀ u v, ⟪Q u,v⟫_ℝ = ⟪u,Q v⟫_ℝ) (idem : ∀ u, Q (Q u) = Q u)
    (comm : ∀ u, B (P u) = Q (B u)) (w y : E) (h : F) (keep : Q h = h)
    (g : ℝ) (gain : ‖B w‖^2 ≤ g*‖B y‖^2 + ‖B (w-P w)‖^2) :
    ⟪B (P w),h⟫_ℝ = ⟪B w,h⟫_ℝ ∧ ‖B (P w)‖^2 ≤ g*‖B y‖^2 := by
  obtain ⟨t,e⟩ := p4Q2PZ37BME_project Q sym idem (B w) h keep
  rw [map_sub,comm] at gain
  rw [comm]
  exact ⟨t,by linarith⟩

theorem p4Q2PZ37BME_chain {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z y : ℕ → E) (h : E) (n : ℕ)
    (link : ∀ i < n, ⟪z i,y i⟫_ℝ = ⟪z (i+1),y (i+1)⟫_ℝ)
    (first : ⟪z 0,y 0⟫_ℝ = ‖h‖^2) (tower : ∀ i < n, ⟪z i,h⟫_ℝ = ⟪z i,y i⟫_ℝ) :
    ∀ i < n, ⟪z i,h⟫_ℝ = ‖h‖^2 := by
  intro i hi
  rw [tower i hi]
  induction i with
  | zero => exact first
  | succ i ih => exact (link i (by omega)).symm.trans (ih (by omega))

theorem p4Q2PZ37BME_weight {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (h : E) (d : ℕ → ℝ) (n : ℕ) (start : x 0 = 0)
    (step : ∀ i, x (i+1) = x i+d i • z i)
    (test : ∀ i < n, ⟪z i,h⟫_ℝ = ‖h‖^2) :
    ⟪x n,h⟫_ℝ = (∑ i ∈ Finset.range n, d i)*‖h‖^2 := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [step,inner_add_left,real_inner_smul_left,test n (by omega),
      ih (fun i hi => test i (by omega)),Finset.sum_range_succ,add_mul]

theorem p4Q2PZ37BME_information {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (h : E) (n : ℕ) (start : x 0 = 0)
    (step : ∀ i, x (i+1) = x i+(1/‖z i‖^2) • z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (test : ∀ i < n, ⟪z i,h⟫_ℝ = ‖h‖^2)
    (pos : ∀ i < n, 0 < ‖z i‖^2)
    (R : ℝ) (total : (∑ i ∈ Finset.range n, 1/‖z i‖^2) = R) :
    ‖x n-R • h‖^2 + R^2*‖h‖^2 = R := by
  have w := p4Q2PZ37BME_weight x z h (fun i => 1/‖z i‖^2) n start step test
  have e := p4Q2PZ37BMB_energy x z (fun i => 1/‖z i‖^2) start step orth n
  have t : ∀ i ∈ Finset.range n, ‖z i‖^2*(1/‖z i‖^2)^2 = 1/‖z i‖^2 := by
    intro i hi
    have hp := pos i (Finset.mem_range.mp hi)
    have hn : ‖z i‖ ≠ 0 := by intro hz; rw [hz] at hp; norm_num at hp
    field_simp
  rw [Finset.sum_congr rfl t,total] at e
  rw [total] at w
  rw [norm_sub_sq_real,real_inner_smul_right,w,e,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem p4Q2PZ37BME_budget {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (h : E) (n : ℕ) (start : x 0 = 0)
    (step : ∀ i, x (i+1) = x i+(1/‖z i‖^2) • z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (test : ∀ i < n, ⟪z i,h⟫_ℝ = ‖h‖^2)
    (target : 30 ≤ ∑ i ∈ Finset.range n, 1/‖z i‖^2) :
    30*‖h‖^2 ≤ 1 := by
  by_cases pos : ∀ i < n, 0 < ‖z i‖^2
  · let R := ∑ i ∈ Finset.range n, 1/‖z i‖^2
    have e := p4Q2PZ37BME_information x z h n start step orth test pos R rfl
    have b : 30 ≤ R := target
    have u : R*‖h‖^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < R by linarith)
      linarith [sq_nonneg ‖x n-R • h‖]
    exact (mul_le_mul_of_nonneg_right b (sq_nonneg ‖h‖)).trans u
  · obtain ⟨i,hi⟩ := not_forall.mp pos
    have hi₀ : i < n := by by_contra h; exact hi (fun t => (h t).elim)
    have he : ‖z i‖^2 ≤ 0 := le_of_not_gt (fun t => hi (fun _ => t))
    have hz : z i = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (z i)])
    have t := test i hi₀
    rw [hz,inner_zero_left] at t
    linarith

theorem p4Q2PZ37BME_envelope (J C g : ℕ → ℝ) (n : ℕ)
    (start : J 0 ≤ C 0) (step : ∀ i < n, J (i+1) ≤ g i*J i)
    (nonneg : ∀ i < n, 0 ≤ g i) (scale : ∀ i < n, C (i+1) = g i*C i) :
    ∀ i ≤ n, J i ≤ C i := by
  intro i hi
  induction i with
  | zero => exact start
  | succ i ih =>
    have h : i < n := by omega
    rw [scale i h]
    exact (step i h).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (nonneg i h))

theorem p4Q2PZ37BME_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (h f y : E) (n : ℕ) (start : x 0 = 0)
    (step : ∀ i, x (i+1) = x i+(1/‖z i‖^2) • z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (test : ∀ i < n, ⟪z i,h⟫_ℝ = ‖h‖^2)
    (pos : ∀ i < n, 0 < ‖z i‖^2) (C g : ℕ → ℝ) (first : ‖z 0‖^2 ≤ C 0)
    (gain : ∀ i < n, ‖z (i+1)‖^2 ≤ g i*‖z i‖^2)
    (nonneg : ∀ i < n, 0 ≤ g i) (scale : ∀ i < n, C (i+1) = g i*C i)
    (target : 30 ≤ ∑ i ∈ Finset.range n, 1/C i)
    (a k : ℝ) (uf : ‖f‖ = 1) (uy : ‖y‖ = 1)
    (flux : ⟪f,y⟫_ℝ = -⟪z 0,y⟫_ℝ) (localTest : ⟪z 0,y⟫_ℝ ≤ a-1)
    (time : 5*k*(n*a) ≤ 1) :
    ‖f-y‖^2 ≤ 2*a ∧ 30*‖h‖^2 ≤ 1 ∧ 5*k*(n*a) ≤ 1 := by
  have u := p4Q2PZ37BME_envelope (fun i => ‖z i‖^2) C g n first gain nonneg scale
  refine ⟨?_,p4Q2PZ37BME_budget x z h n start step orth test ?_,time⟩
  · rw [norm_sub_sq_real,uf,uy,flux]
    linarith
  · apply target.trans
    apply Finset.sum_le_sum
    intro i hi
    have t := Finset.mem_range.mp hi
    exact one_div_le_one_div_of_le (pos i t) (u i t.le)

theorem p4Q2PZ37BME_order {X : Type} (K : ℕ → X → ℝ) (T : (X → ℝ) → X → ℝ)
    (mono : ∀ f g, (∀ x, f x ≤ g x) → ∀ x, T f x ≤ T g x)
    (step : ∀ n, K (n+1) = T (K n)) (stop : ∀ x, T (K 0) x ≤ K 0 x) :
    ∀ n x, K (n+1) x ≤ K n x := by
  intro n
  induction n with
  | zero => rw [step]; exact stop
  | succ n ih =>
    have h := mono (K (n+1)) (K n) ih
    rw [← step,← step] at h
    exact h

theorem p4Q2PZ37BME_inverse (b g q r : ℝ) (hb : 0 < b) (hg : 0 < g) (hq : 0 < q)
    (hr : 0 < r) (trial : ∀ t : ℝ, r ≤ (1-t)^2*b+t^2*(g*q)) :
    1/b+(1/q)/g ≤ 1/r := by
  have t := (p4Q2PZ37BMD_discount b (g*q) 0 r hb (by positivity) trial).1
  apply le_trans _ (one_div_le_one_div_of_le hr t)
  exact le_of_eq (by field_simp; ring)

theorem p4Q2PZ37BME_moment {X : Type} [MeasurableSpace X] (μ : Measure X)
    (u w : X → ℝ) (hu : Integrable (fun x => u x^4) μ)
    (hw : Integrable (fun x => w x^4) μ) (ht : Integrable (fun x => u x^3*w x) μ)
    (test : (∫ x, u x^3*w x ∂μ) = ∫ x, u x^4 ∂μ) :
    (∫ x, u x^4 ∂μ) ≤ ∫ x, w x^4 ∂μ := by
  have h : (∫ x, 4*(u x^3*w x) ∂μ) ≤ ∫ x, 3*u x^4+w x^4 ∂μ := by
    apply integral_mono (ht.const_mul (4:ℝ)) ((hu.const_mul (3:ℝ)).add hw)
    intro x
    change 4*(u x^3*w x) ≤ 3*u x^4+w x^4
    linarith only [mul_nonneg (sq_nonneg (w x-u x))
      (add_nonneg (sq_nonneg (w x+u x)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg (u x))))]
  rw [integral_const_mul,integral_add (hu.const_mul (3:ℝ)) hw,integral_const_mul,test] at h
  linarith

theorem p4Q2PZ37BME_overlap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w z : E) (C D δ ε m : ℝ) (hm : 0 ≤ m)
    (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) (hw : ‖w‖ ≤ D) (hz : ‖z‖ ≤ D)
    (a : ‖u-v‖ ≤ δ) (b : ‖w-z‖ ≤ ε) (coerc : m*‖u‖^2 ≤ ‖w‖^2) :
    m*‖v‖^2 ≤ ‖z‖^2 + (2*m*C*δ+2*D*ε) := by
  have t := (abs_le.mp (p4Q2PZ37BMD_compare u v C δ hu hv a)).1
  have s := (abs_le.mp (p4Q2PZ37BMD_compare w z D ε hw hz b)).2
  linarith [mul_le_mul_of_nonneg_left t hm]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_weak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_reach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_information
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_envelope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_order
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BME_overlap
