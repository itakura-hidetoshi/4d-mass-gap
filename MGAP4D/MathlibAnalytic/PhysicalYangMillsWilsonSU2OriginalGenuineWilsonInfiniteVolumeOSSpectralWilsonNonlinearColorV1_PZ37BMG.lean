import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeSweepV1_PZ37BMF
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

theorem p4Q2PZ37BMG_axis (κ z v : ℝ) (hk : 0 ≤ κ)
    (transverse : 1 ≤ (4+κ)*z) (axial : 3*z ≤ (3+2*κ)*v) :
    3/((4+κ)*(3+2*κ)) ≤ v ∧ 3/((4+κ)*(3+2*κ)) ≤ z := by
  have hz : 0 ≤ z := by
    by_contra h
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4+κ) (lt_of_not_ge h).le]
  have ht : 3*z ≤ (3+2*κ)*z := by nlinarith
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < (4+κ)*(3+2*κ))]
    linarith [mul_le_mul_of_nonneg_left axial (by linarith : 0 ≤ 4+κ)]
  · rw [div_le_iff₀ (by positivity : 0 < (4+κ)*(3+2*κ))]
    linarith [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ 4+κ)]

theorem p4Q2PZ37BMG_defect (β R D A J : ℝ) (hb : 0 ≤ β) (hr : 0 < R)
    (defect : 2*D ≤ R) (tangent : R-2*D ≤ A)
    (test : β^2*A^2 ≤ J*((3+6*β)*R)) :
    β^2*(R-2*D)^2/((3+6*β)*R) ≤ J := by
  rw [div_le_iff₀ (by positivity : 0 < (3+6*β)*R)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) tangent 2)
    (sq_nonneg β)).trans test

theorem p4Q2PZ37BMG_local {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (s b : E) (t : ℝ) (center : ⟪P s,b⟫_ℝ = 0) :
    2*t*⟪s,b⟫_ℝ-t^2*‖b‖^2 ≤ ‖s-P s‖^2 := by
  have u := p4Q2PZ37BMF_local P s (t • b) (by rw [real_inner_smul_right,center,mul_zero])
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at u
  linarith

theorem p4Q2PZ37BMG_select {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ℕ → E →ₗ[ℝ] E) (s : E) (b : ℕ → E) (m : ℕ) (hm : 0 < m)
    (center : ∀ i < m, ⟪P i s,b i⟫_ℝ = 0) :
    ∃ j < m, ∀ t : ℝ, 2*t*(∑ i ∈ Finset.range m, ⟪s,b i⟫_ℝ) -
      t^2*(∑ i ∈ Finset.range m, ‖b i‖^2) ≤ m*‖s-P j s‖^2 := by
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.range m)
    (fun i => ‖s-P i s‖^2) ⟨0,Finset.mem_range.mpr hm⟩
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  intro t
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ Finset.range m, ‖s-P j s‖^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact (p4Q2PZ37BMG_local (P i) s (b i) t
        (center i (Finset.mem_range.mp hi))).trans (hmax i hi)
    _ = _ := by simp

theorem p4Q2PZ37BMG_nonlinear (A B H K M J : ℝ) (hm : 0 < M)
    (hp : 0 < H+K*A) (bound : B ≤ H+K*A)
    (dual : ∀ t : ℝ, 2*t*A-t^2*B ≤ M*J) :
    A^2/(M*(H+K*A)) ≤ J := by
  let t := A/(H+K*A)
  have e : t*(H+K*A) = A := div_mul_cancel₀ _ hp.ne'
  have u : t*A ≤ M*J := by
    linarith only [dual t,mul_le_mul_of_nonneg_left bound (sq_nonneg t),
      congrArg (fun x : ℝ => t*x) e]
  rw [div_le_iff₀ (mul_pos hm hp)]
  linarith only [mul_le_mul_of_nonneg_right u hp.le,congrArg (fun x : ℝ => A*x) e]

theorem p4Q2PZ37BMG_collect (A B J : ℕ → ℝ) (M : ℝ) (n : ℕ)
    (hm : 0 < M) (hp : 0 < ∑ i ∈ Finset.range n, B i)
    (dual : ∀ i < n, ∀ t : ℝ, 2*t*A i-t^2*B i ≤ M*J i) :
    (∑ i ∈ Finset.range n, A i)^2/(M*(∑ i ∈ Finset.range n, B i)) ≤
      ∑ i ∈ Finset.range n, J i := by
  have allTests : ∀ t : ℝ, 2*t*(∑ i ∈ Finset.range n, A i) -
      t^2*(∑ i ∈ Finset.range n, B i) ≤ M*(∑ i ∈ Finset.range n, J i) := by
    intro t
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i hi => dual i (Finset.mem_range.mp hi) t
  have q := p4Q2PZ37BMG_nonlinear (∑ i ∈ Finset.range n, A i)
    (∑ i ∈ Finset.range n, B i) (∑ i ∈ Finset.range n, B i) 0 M
    (∑ i ∈ Finset.range n, J i) hm (by simpa using hp) (by simp) allTests
  simpa only [zero_mul,add_zero] using q

theorem p4Q2PZ37BMG_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ℕ → E →ₗ[ℝ] E) (s : ℕ → E) (h f y : E)
    (sym : ∀ i u v, ⟪P i u,v⟫_ℝ = ⟪u,P i v⟫_ℝ)
    (idem : ∀ i u, P i (P i u) = P i u) (keep : ∀ i, P i h = h)
    (step : ∀ i, s (i+1) = P i (s i)) (m : ℕ)
    (A B : ℕ → ℝ) (M c a k σ W : ℝ) (n : ℕ)
    (hm : 0 < M) (hp : 0 < ∑ i ∈ Finset.range m, B i)
    (dual : ∀ i < m, ∀ t : ℝ, 2*t*A i-t^2*B i ≤ M*‖s i-s (i+1)‖^2)
    (test : ⟪s 0,h⟫_ℝ = c*‖h‖^2)
    (cert : 30 ≤ 2*c-‖s 0‖^2+
      (∑ i ∈ Finset.range m, A i)^2/(M*(∑ i ∈ Finset.range m, B i)))
    (hs : 0 < σ) (path : σ*‖f-y‖^2 ≤ 2*W) (face : W ≤ a*σ)
    (time : 5*k*(n*a) ≤ 1) :
    ‖f-y‖^2 ≤ 2*a ∧ 30*‖h‖^2 ≤ 1 ∧ 5*k*(n*a) ≤ 1 := by
  obtain ⟨t,e⟩ := p4Q2PZ37BMF_sweep P s h sym idem keep step m
  have u := p4Q2PZ37BMG_collect A B (fun i => ‖s i-s (i+1)‖^2) M m hm hp dual
  refine ⟨?_,p4Q2PZ37BMF_dual (s m) h c (t.trans test) ?_,time⟩
  · apply le_of_mul_le_mul_left _ hs
    linarith
  · linarith only [u,e,cert]

theorem p4Q2PZ37BMG_update {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s b h : E) (t : ℝ) (center : ⟪b,h⟫_ℝ = 0) :
    ⟪s-t • b,h⟫_ℝ = ⟪s,h⟫_ℝ ∧
    ‖s-t • b‖^2 + (2*t*⟪s,b⟫_ℝ-t^2*‖b‖^2) = ‖s‖^2 := by
  constructor
  · rw [inner_sub_left,real_inner_smul_left,center,mul_zero,sub_zero]
  · rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring

theorem p4Q2PZ37BMG_implicit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s r b h : E) (t : ℝ) (eq : s = r+t • b) (center : ⟪b,h⟫_ℝ = 0) :
    ⟪r,h⟫_ℝ = ⟪s,h⟫_ℝ ∧
    ‖r‖^2+2*t*⟪r,b⟫_ℝ+t^2*‖b‖^2 = ‖s‖^2 := by
  rw [eq,inner_add_left,real_inner_smul_left,center,mul_zero,add_zero,norm_add_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  exact ⟨rfl,by ring⟩

theorem p4Q2PZ37BMG_cost (A B H K t : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (bochner : H ≤ B+K*A) :
    t^2*(H+A) ≤ (1+t*(K+1)/2)*(2*t*A+t^2*B) := by
  linarith only [mul_le_mul_of_nonneg_left bochner (sq_nonneg t),mul_nonneg ht ha,
    mul_nonneg (show 0 ≤ t^3*(K+1) by positivity) hb]

theorem p4Q2PZ37BMG_block (J R H X B T C : ℝ)
    (bochner : J = H+X+2*R+B) (parts : 3*B = T+2*C)
    (square : 0 ≤ H+T+2*C) :
    2*H+3*X+6*R ≤ 3*J := by
  linarith

theorem p4Q2PZ37BMG_mixed (R A D K : ℝ) (hr : 0 ≤ R)
    (energy : 2*R^2 ≤ A*R+K*D*R)
    (positive : 0 ≤ A+K*D) : 2*R ≤ A+K*D := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact positive
  · apply le_of_mul_le_mul_right _ h
    linarith

theorem p4Q2PZ37BMG_sum {E : Type} [NormedAddCommGroup E]
    (v : ℕ → E) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, v i‖^2 ≤ n*(∑ i ∈ Finset.range n, ‖v i‖^2) := by
  apply p4Q2PZ37BMF_loop (fun i => ‖v i‖) n
  rw [abs_norm]
  exact norm_sum_le _ _

theorem p4Q2PZ37BMG_absolute {X : Type} [MeasurableSpace X] (μ : Measure X)
    (s w u : X → ℝ) (hs : Integrable (fun x => s x^2) μ)
    (hw : Integrable (fun x => w x^2) μ) (hu : Integrable (fun x => u x^2) μ)
    (hl : Integrable (fun x => |w x*u x|) μ)
    (ha : Integrable (fun x => |s x^2-w x*u x|) μ) (C : ℝ)
    (small : 30*(∫ x, s x^2 ∂μ) ≤ 1)
    (cost : (∫ x, w x^2 ∂μ)+(∫ x, u x^2 ∂μ) ≤ 2*C) :
    (∫ x, |s x^2-w x*u x| ∂μ) ≤ C+1/30 := by
  have t := p4Q2PZ37BMC_cost μ s (fun x => w x*u x) (fun x => s x^2-w x*u x)
    w u (fun _ => rfl) ha hs hl hw hu small (fun _ => rfl)
  linarith

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_axis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_defect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_select
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_nonlinear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_collect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_update
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_implicit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMG_absolute
