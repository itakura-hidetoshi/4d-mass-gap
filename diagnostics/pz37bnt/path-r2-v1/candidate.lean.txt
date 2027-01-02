import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTwinReflectionV1_PZ37BNS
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

theorem p4Q2PZ37BNT_map (x r : ℝ) (hr : 0 < r) (hx : 0 ≤ x) (hu : x ≤ r) :
    -1 ≤ 2*(x/r)-1 ∧ 2*(x/r)-1 ≤ 1 := by
  constructor
  · linarith [div_nonneg hx hr.le]
  · linarith [(div_le_iff₀ hr).mpr (show x ≤ 1*r by linarith)]

theorem p4Q2PZ37BNT_edge (m r : ℝ) (hr : 0 < r)
    (h : r*(2*m+1) ≤ 2*m) : 1 ≤ m*((2*(1/r)-1)-1) := by
  have h₁ : 2*m+1 ≤ 2*m*(1/r) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hr).mpr
    linarith
  linarith

theorem p4Q2PZ37BNT_gain (y : ℕ → ℝ) (m : ℝ) (hm : 0 < m)
    (init : 1 ≤ m*(y 0-1)) (step : ∀ i, y (i+1) = 2*(y i)^2-1) (k : ℕ) :
    4^k ≤ m*(y k-1) := by
  induction k with
  | zero => simpa using init
  | succ k ih =>
    rw [step, pow_succ]
    linarith [mul_nonneg hm.le (sq_nonneg (y k-1))]

theorem p4Q2PZ37BNT_stop (m y : ℝ) (k : ℕ) (hm : 0 < m)
    (size : m ≤ 4^k) (gain : 4^k ≤ m*(y-1)) : 2 ≤ y := by
  apply le_of_mul_le_mul_left _ hm
  linarith

theorem p4Q2PZ37BNT_filter (x y : ℝ) (hx : |x| ≤ 1) (hy : 2 ≤ y) (l : ℕ) :
    |(x/y)^l| ≤ (1/2 : ℝ)^l := by
  rw [abs_pow, abs_div, abs_of_pos (by linarith : 0 < y)]
  apply pow_le_pow_left₀ (div_nonneg (abs_nonneg x) (by linarith))
  apply (div_le_iff₀ (by linarith : 0 < y)).mpr
  linarith

theorem p4Q2PZ37BNT_overlap (a b e t : ℝ) (ha : 0 < a)
    (he : 0 ≤ e) (err : e ≤ a*t) :
    e^2 ≤ (a^2+e^2)*t^2 := by
  have h := pow_le_pow_left₀ he err 2
  rw [mul_pow] at h
  have pos : 0 < a^2+b^2 := by positivity
  apply le_of_mul_le_mul_left _ pos
  apply mul_le_mul_of_nonneg_left _ pos.le
  linarith [mul_nonneg (sq_nonneg e) (sq_nonneg t)]

theorem p4Q2PZ37BNT_candidate (a e t : ℝ) (ha : 0 < a)
    (small : e^2 ≤ (a^2+e^2)*t^2) : 1-t^2 ≤ a^2/(a^2+e^2) := by
  apply (le_div_iff₀ (by positivity : 0 < a^2+e^2)).mpr
  linarith

theorem p4Q2PZ37BNT_ritz (r s t w δ : ℝ)
    (trial : 1-t^2 ≤ s) (opt : s ≤ r+δ)
    (cap : r ≤ 1-w+(2/3)*w) : w ≤ 3*(t^2+δ) := by
  linarith

theorem p4Q2PZ37BNT_gap (x : ℝ) (h : x ≤ Real.exp (-1/2)) : x ≤ 2/3 := by
  have he := Real.add_one_le_exp (1/2)
  rw [show (-1:ℝ)/2 = -(1/2) by ring, Real.exp_neg, inv_eq_one_div] at h
  have hp := Real.exp_pos (1/2)
  exact h.trans ((div_le_iff₀ hp).mpr (by linarith))

theorem p4Q2PZ37BNT_distance (a w : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1)
    (norm : a^2+w = 1) : 2-2*a ≤ 2*w := by
  nlinarith

theorem p4Q2PZ37BNT_den (d w : ℝ) (hw : w ≤ 1/2) (bound : 1-w ≤ d) :
    1/2 ≤ d := by
  linarith

theorem p4Q2PZ37BNT_ratio (x y d M e w : ℝ)
    (hd : 1/2 ≤ d) (hm : 0 ≤ M) (hy : |y| ≤ M)
    (loss : |1-d| ≤ w) (err : |x-y| ≤ e) :
    |x/d-y| ≤ 2*(e+M*w) := by
  have hp : 0 < d := by linarith
  have h : |x-y*d| ≤ e+M*w := by
    rw [show x-y*d = (x-y)+y*(1-d) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add err (mul_le_mul hy loss (abs_nonneg _) hm)
  rw [show x/d-y = (x-y*d)/d by symm; apply (div_eq_iff hp.ne').mpr; rw [sub_mul, div_mul_cancel₀ _ hp.ne'], abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hd ((abs_nonneg _).trans h)]

theorem p4Q2PZ37BNT_residual (q v s : ℝ) (h : v = s^2) :
    v-2*q*s+q^2 = (s-q)^2 := by
  exact p4Q2PZ37BNS_replica v s q h

theorem p4Q2PZ37BNT_regress (a b c : ℝ) (ha : 0 < a) (z : ℝ) :
    c-b^2/a ≤ c-2*b*z+a*z^2 := by
  linarith [p4Q2PZ37BNO_dual a b z ha]

theorem p4Q2PZ37BNT_repair (q p η δ : ℝ) (e : ℝ)
    (bound : |q-p| ≤ δ) (eval : q+δ ≤ η^2) (sq : e^2 = p)
    (pos : 0 ≤ η) : e ≤ η := by
  exact p4Q2PZ37BNS_check e p η sq.le (p4Q2PZ37BNS_transfer q p _ _ bound eval) pos

theorem p4Q2PZ37BNT_sum (n m t : ℝ) (ht : 0 ≤ t)
    (cost : n ≤ m) : n*t ≤ m*t := by
  exact mul_le_mul_of_nonneg_right cost ht

theorem p4Q2PZ37BNT_detect (p q j w c ε A B : ℝ) (hc : 0 < c)
    (err : |q-p| ≤ ε) (good : c+ε ≤ q) (hi : p ≤ 4/3*j)
    (tail : j ≤ w+(3*c/4)/2)
    (ha : w*Real.exp (-(2*(16/(6*c)))) ≤ A)
    (hb : B ≤ Real.exp (-1/2)*A) : 0 < A-B := by
  exact p4Q2PZ37BNS_exact p q j w c ε A B hc err good hi tail ha hb

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_stop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_filter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_candidate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_ritz
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_distance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_den
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_regress
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_repair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNT_detect
