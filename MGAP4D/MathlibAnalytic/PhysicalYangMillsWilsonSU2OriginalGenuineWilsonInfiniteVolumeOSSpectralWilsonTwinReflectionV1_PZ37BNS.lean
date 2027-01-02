import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStableResponseV1_PZ37BNR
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

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem p4Q2PZ37BNS_project (P R : E →ₗ[ℝ] E)
    (idem : ∀ x, P (P x) = P x) (form : ∀ x, R x = (2 : ℝ) • P x - x)
    (x : E) : P (R x) = P x := by
  rw [form, map_sub, map_smul, idem, two_smul, add_sub_cancel_right]

theorem p4Q2PZ37BNS_involution (P R : E →ₗ[ℝ] E)
    (idem : ∀ x, P (P x) = P x) (form : ∀ x, R x = (2 : ℝ) • P x - x)
    (x : E) : R (R x) = x := by
  rw [form (R x), p4Q2PZ37BNS_project P R idem form, form x, sub_sub_cancel]

theorem p4Q2PZ37BNS_fixed (P R : E →ₗ[ℝ] E)
    (form : ∀ x, R x = (2 : ℝ) • P x - x) (x : E) (hx : P x = x) :
    R x = x := by
  rw [form, hx, two_smul, add_sub_cancel_right]

theorem p4Q2PZ37BNS_norm (P R : E →ₗ[ℝ] E)
    (form : ∀ x, R x = (2 : ℝ) • P x - x)
    (orth : ∀ x, ⟪P x, x - P x⟫_ℝ = 0) (x : E) : ‖R x‖ = ‖x‖ := by
  have h := orth x
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
  have h₂ : ‖R x‖^2 = ‖x‖^2 := by
    rw [form, norm_sub_sq_real, real_inner_smul_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  nlinarith [norm_nonneg (R x), norm_nonneg x]

theorem p4Q2PZ37BNS_isometry (R S : E →ₗ[ℝ] E)
    (hr : ∀ x, ‖R x‖ = ‖x‖) (hs : ∀ x, ‖S x‖ = ‖x‖) (x y : E) :
    ‖R (S x) - R (S y)‖ = ‖x-y‖ := by
  rw [← map_sub, hr, ← map_sub, hs]

theorem p4Q2PZ37BNS_seed (P Q R S : E →ₗ[ℝ] E)
    (pr : ∀ x, P (R x) = P x) (sq : ∀ x, S x = (2 : ℝ) • Q x - x)
    (x : E) (hx : P x = x) :
    P (R (S x)) = (2 : ℝ) • P (Q x) - x := by
  rw [pr, sq, map_sub, map_smul, hx]

theorem p4Q2PZ37BNS_double (P R S : E →ₗ[ℝ] E)
    (pr : ∀ x, P (R x) = P x) (form : ∀ x, R x = (2 : ℝ) • P x - x)
    (ss : ∀ x, S (S x) = x) (x : E) :
    P (R (S (R (S x)))) = (2 : ℝ) • P (S (P (R (S x)))) - P x := by
  rw [pr (S (R (S x))), pr (S x), form (S x), map_sub, map_smul, ss, map_sub, map_smul]

theorem p4Q2PZ37BNS_compress (P R S : E →ₗ[ℝ] E)
    (pr : ∀ x, P (R x) = P x) (form : ∀ x, R x = (2 : ℝ) • P x - x)
    (ss : ∀ x, S (S x) = x) (v : ℕ → E)
    (step : ∀ i, v (i+1) = R (S (v i))) (k : ℕ) :
    P (v (k+2)) = (2 : ℝ) • P (S (P (v (k+1)))) - P (v k) := by
  rw [step (k+1), step k]
  exact p4Q2PZ37BNS_double P R S pr form ss (v k)

theorem p4Q2PZ37BNS_unique (A : E →ₗ[ℝ] E) (v w : ℕ → E)
    (h0 : v 0 = w 0) (h1 : v 1 = w 1)
    (sv : ∀ j, v (j+2) = (2 : ℝ) • A (v (j+1)) - v j)
    (sw : ∀ j, w (j+2) = (2 : ℝ) • A (w (j+1)) - w j) (k : ℕ) :
    v k = w k ∧ v (k+1) = w (k+1) := by
  induction k with
  | zero => exact ⟨h0,h1⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change v (k+2) = w (k+2)
    rw [sv k, sw k, ih.1, ih.2]

theorem p4Q2PZ37BNS_error (R : E →ₗ[ℝ] E) (h : ∀ x, ‖R x‖ = ‖x‖)
    (x y z : E) : ‖z - R x‖ ≤ ‖z - R y‖ + ‖y-x‖ := by
  have hs := dist_triangle z (R y) (R x)
  simp only [dist_eq_norm] at hs
  rw [← map_sub R y x, h] at hs
  exact hs

theorem p4Q2PZ37BNS_accum (e : ℕ → ℝ) (δ : ℝ)
    (h0 : e 0 = 0) (hs : ∀ j, e (j+1) ≤ e j+4*δ) (k : ℕ) :
    e k ≤ (k : ℝ)*(4*δ) := by
  exact p4Q2PZ37BNN_comm k e (4*δ) h0 hs

theorem p4Q2PZ37BNS_replica (v u a : ℝ) (h : v = u^2) :
    v-2*a*u+a^2 = (u-a)^2 := by
  rw [h]
  ring

theorem p4Q2PZ37BNS_check (e q η : ℝ) (he : e^2 ≤ q) (hq : q ≤ η^2)
    (hp : 0 ≤ η) : e ≤ η := by
  nlinarith

theorem p4Q2PZ37BNS_boundary (a r : ℝ) (ha : 0 < a)
    (hr : 0 ≤ r) : r/(a+r) ≤ r/a := by
  exact div_le_div_of_nonneg_left hr ha (by linarith)

theorem p4Q2PZ37BNS_transfer (x y b e : ℝ)
    (err : |x-y| ≤ e) (cap : x+e ≤ b) : y ≤ b := by
  linarith [(abs_le.mp err).1]

theorem p4Q2PZ37BNS_exact (p q j w c ε A B : ℝ) (hc : 0 < c)
    (err : |q-p| ≤ ε) (good : c+ε ≤ q) (hi : p ≤ 4/3*j)
    (tail : j ≤ w+(3*c/4)/2)
    (ha : w*Real.exp (-(2*(16/(6*c)))) ≤ A)
    (hb : B ≤ Real.exp (-1/2)*A) : 0 < A-B := by
  exact p4Q2PZ37BNR_detect p q j w c ε A B hc err good hi tail ha hb

theorem p4Q2PZ37BNS_scale (n m η : ℝ) (size : n^2 ≤ 4*m) : (4*n*η)^2 ≤ 64*m*η^2 := by
  linarith [mul_le_mul_of_nonneg_right size (sq_nonneg η)]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_involution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_seed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_double
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_compress
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_accum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_replica
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_check
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNS_scale
