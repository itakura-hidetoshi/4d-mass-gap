import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalVelocityV1_PZ37BME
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

theorem p4Q2PZ37BMF_sweep {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ℕ → E →ₗ[ℝ] E) (s : ℕ → E) (h : E)
    (sym : ∀ i u v, ⟪P i u,v⟫_ℝ = ⟪u,P i v⟫_ℝ)
    (idem : ∀ i u, P i (P i u) = P i u) (keep : ∀ i, P i h = h)
    (step : ∀ i, s (i+1) = P i (s i)) (m : ℕ) :
    ⟪s m,h⟫_ℝ = ⟪s 0,h⟫_ℝ ∧
    ‖s m‖^2 + (∑ i ∈ Finset.range m, ‖s i-s (i+1)‖^2) = ‖s 0‖^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨t,e⟩ := p4Q2PZ37BME_project (P m) (sym m) (idem m) (s m) h (keep m)
    rw [Finset.sum_range_succ,step]
    exact ⟨t.trans ih.1,by linarith [ih.2]⟩

theorem p4Q2PZ37BMF_local {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (s d : E) (zero : ⟪P s,d⟫_ℝ = 0) :
    2*⟪s,d⟫_ℝ-‖d‖^2 ≤ ‖s-P s‖^2 := by
  have t := sq_nonneg ‖(s-P s)-d‖
  rw [norm_sub_sq_real,inner_sub_left,zero] at t
  linarith

theorem p4Q2PZ37BMF_cross {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s d e : E) :
    ‖s-(d+e)‖^2 = ‖s‖^2-(2*⟪s,d⟫_ℝ-‖d‖^2)-(2*⟪s,e⟫_ℝ-‖e‖^2)+2*⟪d,e⟫_ℝ := by
  rw [norm_sub_sq_real,inner_add_right,norm_add_sq_real]
  ring

theorem p4Q2PZ37BMF_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s h : E) (c : ℝ) (test : ⟪s,h⟫_ℝ = c*‖h‖^2)
    (gain : 30 ≤ 2*c-‖s‖^2) :
    30*‖h‖^2 ≤ 1 := by
  by_cases hz : h = 0
  · simp [hz]
  have hp : 0 < ‖h‖^2 := pow_pos (norm_pos_iff.mpr hz) 2
  have t := sq_nonneg ‖(‖h‖^2) • s-h‖
  rw [norm_sub_sq_real,real_inner_smul_left,test,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at t
  apply le_of_mul_le_mul_left _ hp
  linarith only [t,mul_le_mul_of_nonneg_right gain (sq_nonneg (‖h‖^2))]

theorem p4Q2PZ37BMF_endpoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (d : ℕ → ℝ) (n : ℕ) (h : E) (start : x 0 = 0)
    (walk : ∀ i, x (i+1) = x i+d i • z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (test : ∀ i < n, ⟪z i,h⟫_ℝ = ‖h‖^2)
    (P : ℕ → E →ₗ[ℝ] E) (s : ℕ → E) (init : s 0 = x n)
    (sym : ∀ i u v, ⟪P i u,v⟫_ℝ = ⟪u,P i v⟫_ℝ)
    (idem : ∀ i u, P i (P i u) = P i u) (keep : ∀ i, P i h = h)
    (step : ∀ i, s (i+1) = P i (s i)) (m : ℕ)
    (cert : 30 ≤ (∑ i ∈ Finset.range n, (2*d i-‖z i‖^2*d i^2)) +
      ∑ j ∈ Finset.range m, ‖s j-s (j+1)‖^2) :
    30*‖h‖^2 ≤ 1 := by
  obtain ⟨t,e⟩ := p4Q2PZ37BMF_sweep P s h sym idem keep step m
  rw [init,p4Q2PZ37BME_weight x z h d n start walk test] at t
  rw [init,p4Q2PZ37BMB_energy x z d start walk orth n] at e
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at cert
  exact p4Q2PZ37BMF_dual (s m) h _ t (by linarith)

theorem p4Q2PZ37BMF_bochner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H T : E) (J R B : ℝ) (bochner : J = ‖H‖^2+2*R+B)
    (parts : 3*B = ‖T‖^2+2*⟪H,T⟫_ℝ) :
    3*J = 2*‖H‖^2+6*R+‖H+T‖^2 ∧
    9*J = ‖(3:ℝ) • H+T‖^2+18*R+2*‖T‖^2 := by
  constructor
  · rw [norm_add_sq_real]
    linarith
  · rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left]
    linarith

theorem p4Q2PZ37BMF_uniform {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H T : E) (J R B : ℝ) (hr : 0 ≤ R) (bochner : J = ‖H‖^2+2*R+B)
    (parts : 3*B = ‖T‖^2+2*⟪H,T⟫_ℝ) :
    2*R ≤ J ∧ 2*‖H‖^2 ≤ 3*J ∧ 2*‖T‖^2 ≤ 9*J := by
  obtain ⟨a,b⟩ := p4Q2PZ37BMF_bochner H T J R B bochner parts
  have u := sq_nonneg ‖H+T‖
  have v := sq_nonneg ‖(3:ℝ) • H+T‖
  exact ⟨by linarith [sq_nonneg ‖H‖],by linarith,by linarith⟩

theorem p4Q2PZ37BMF_lift (J R H : ℕ → ℝ) (m : ℕ) (A Z : ℝ)
    (energy : Z + (∑ j ∈ Finset.range m, J j) = A)
    (cost : ∀ j < m, 2*H j+6*R j ≤ 3*J j) :
    2*(∑ j ∈ Finset.range m, H j)+6*(∑ j ∈ Finset.range m, R j) ≤ 3*(A-Z) := by
  have t : (∑ j ∈ Finset.range m, (2*H j+6*R j)) ≤ ∑ j ∈ Finset.range m, 3*J j :=
    Finset.sum_le_sum fun j hj => cost j (Finset.mem_range.mp hj)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at t
  linarith

theorem p4Q2PZ37BMF_pair (a b x y : ℝ)
    (cross : b^2 ≤ a*y) (gain : x = 2*b-y) (ha : 0 < a) :
    x ≤ a := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith [sq_nonneg (a-b)]

theorem p4Q2PZ37BMF_product {G : Type} [Group G] [MetricSpace G]
    (left : ∀ g x y : G, dist (g*x) (g*y) = dist x y)
    (right : ∀ g x y : G, dist (x*g) (y*g) = dist x y)
    (x y : ℕ → G) (n : ℕ) :
    dist ((List.range n).map x).prod ((List.range n).map y).prod ≤
      ∑ i ∈ Finset.range n, dist (x i) (y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one,Finset.sum_range_succ]
    apply le_trans (dist_triangle _ (((List.range n).map y).prod * x n) _)
    rw [right,left]
    exact add_le_add ih le_rfl

theorem p4Q2PZ37BMF_loop (d : ℕ → ℝ) (n : ℕ) (v : ℝ)
    (path : |v| ≤ ∑ i ∈ Finset.range n, d i) :
    v^2 ≤ (n:ℝ)*(∑ i ∈ Finset.range n, (d i)^2) := by
  have h := pow_le_pow_left₀ (abs_nonneg v) path 2
  rw [sq_abs] at h
  apply h.trans
  have c := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) d
  simpa using c

theorem p4Q2PZ37BMF_loss {X : Type} [MeasurableSpace X] (μ : Measure X)
    (u v D : X → ℝ) (a L S : ℝ) (hs : 0 < S)
    (hu : Integrable (fun x => (u x-v x)^2) μ) (hd : Integrable D μ)
    (path : ∀ x, S*(u x-v x)^2 ≤ L*D x) (localBound : L*(∫ x, D x ∂μ) ≤ 2*a*S) :
    (∫ x, (u x-v x)^2 ∂μ) ≤ 2*a := by
  have t : (∫ x, S*(u x-v x)^2 ∂μ) ≤ ∫ x, L*D x ∂μ :=
    integral_mono (hu.const_mul S) (hd.const_mul L) path
  rw [integral_const_mul,integral_const_mul] at t
  apply le_of_mul_le_mul_left _ hs
  linarith

theorem p4Q2PZ37BMF_response {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u b c : E) (K : ℝ) (hk : 0 ≤ K)
    (test : ‖u‖^2 ≤ ⟪u,b⟫_ℝ+K*‖u‖*‖c‖) :
    ‖u‖ ≤ ‖b‖+K*‖c‖ := by
  by_cases hz : u = 0
  · rw [hz,norm_zero]
    positivity
  have t := (le_abs_self ⟪u,b⟫_ℝ).trans (abs_real_inner_le_norm u b)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  linarith

theorem p4Q2PZ37BMF_restore {E : Type} [NormedAddCommGroup E]
    (s v : ℕ → E) (D : ℕ → E → E) (m : ℕ)
    (step : ∀ j < m, D j (v j) = s j-s (j+1)) :
    s m + (∑ j ∈ Finset.range m, D j (v j)) = s 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,step m (by omega)]
    have e := ih (fun i hi => step i (by omega))
    calc
      _ = s m + ∑ j ∈ Finset.range m, D j (v j) := by abel
      _ = s 0 := e

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_sweep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_bochner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_loop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMF_restore
