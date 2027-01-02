import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonPlaquetteResponseV1_PZ37BNP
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

theorem p4Q2PZ37BNQ_interval (x : ℝ) (hx : -1 ≤ x) (hu : x ≤ 1) :
    -1 ≤ 2*x^2-1 ∧ 2*x^2-1 ≤ 1 := by
  constructor <;> nlinarith

theorem p4Q2PZ37BNQ_orbit (x : ℕ → ℝ) (l : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1)
    (init : x 0 = 2*l-1) (step : ∀ i, x (i+1) = 2*(x i)^2-1) (k : ℕ) :
    -1 ≤ x k ∧ x k ≤ 1 := by
  induction k with
  | zero => constructor <;> linarith
  | succ k ih =>
    rw [step]
    exact p4Q2PZ37BNQ_interval _ ih.1 ih.2

theorem p4Q2PZ37BNQ_growth (y : ℕ → ℝ) (m : ℝ) (hm : 0 < m)
    (init : m*(y 0-1) = 2) (step : ∀ i, y (i+1) = 2*(y i)^2-1) (k : ℕ) :
    2*4^k ≤ m*(y k-1) := by
  induction k with
  | zero => simpa using init.ge
  | succ k ih =>
    rw [step, pow_succ]
    linarith [mul_nonneg hm.le (sq_nonneg (y k-1))]

theorem p4Q2PZ37BNQ_scale (m y : ℝ) (k : ℕ) (hm : 0 < m)
    (stop : m ≤ 4^k) (gain : 2*4^k ≤ m*(y-1)) : 3 ≤ y := by
  apply le_of_mul_le_mul_left _ hm
  linarith

theorem p4Q2PZ37BNQ_seed (l m y : ℝ) (h : m*(y-1) = 2) :
    (1+m*(1-l))*(y-1) = y-(2*l-1) := by
  linarith [congrArg (fun t : ℝ => t*l) h]

theorem p4Q2PZ37BNQ_divide (x y p : ℕ → ℝ) (d : ℝ)
    (init : d*p 0 = y 0-x 0)
    (sx : ∀ i, x (i+1) = 2*(x i)^2-1)
    (sy : ∀ i, y (i+1) = 2*(y i)^2-1)
    (sp : ∀ i, p (i+1) = 2*(y i+x i)*p i) (k : ℕ) :
    d*p k = y k-x k := by
  induction k with
  | zero => exact init
  | succ k ih =>
    rw [sp, sy, sx]
    calc
      _ = 2*(y k+x k)*(d*p k) := by ring
      _ = _ := by rw [ih]; ring

theorem p4Q2PZ37BNQ_relative (x y p d : ℝ) (hd : 0 < d) (hy : 3 ≤ y)
    (lo : -1 ≤ x) (hi : x ≤ 1) (eq : d*p = y-x) :
    (2/3)*(1/d) ≤ p/y ∧ p/y ≤ (4/3)*(1/d) := by
  have hp : 0 < y := by linarith
  rw [← mul_div_assoc, ← mul_div_assoc]
  constructor
  · apply (div_le_div_iff₀ hd hp).mpr
    linarith
  · apply (div_le_div_iff₀ hp hd).mpr
    linarith

theorem p4Q2PZ37BNQ_average {ι : Type} (S : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (h : ∀ i ∈ S, 2*f i ≤ 3*g i) :
    2*(∑ i ∈ S, w i*f i) ≤ 3*(∑ i ∈ S, w i*g i) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith [mul_le_mul_of_nonneg_left (h i hi) (hw i hi)]

theorem p4Q2PZ37BNQ_trial (d p : ℝ) (hd : 0 < d)
    (lo : 2/3 ≤ d*p) (hi : d*p ≤ 4/3) :
    8/9*(1/d) ≤ 2*p-d*p^2 := by
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

theorem p4Q2PZ37BNQ_response (t x p : ℝ) (ht : 1/3 ≤ t)
    (hx : 0 ≤ x) (hu : x ≤ 1)
    (lo : 2/3*(1/(1+t)) ≤ p) (hi : p ≤ 4/3*(1/(1+t))) :
    3/4*p ≤ (1+x)/t ∧ (1+x)/t ≤ 12*p := by
  obtain ⟨a,b⟩ := p4Q2PZ37BNP_response t x ht hx hu
  constructor <;> linarith

theorem p4Q2PZ37BNQ_cut (p J w c : ℝ) (test : c ≤ p)
    (hi : p ≤ 4/3*J) (tail : J ≤ w+(3*c/4)/2) : 3*c/8 ≤ w := by
  have h := p4Q2PZ37BNO_cut J w (3*c/4) (by linarith) tail
  linarith

theorem p4Q2PZ37BNQ_decay (w A B c : ℝ) (hc : 0 < c)
    (hw : 3*c/8 ≤ w) (ha : w*Real.exp (-(2*(16/(6*c)))) ≤ A)
    (hb : B ≤ Real.exp (-1/2)*A) : 0 < A-B := by
  exact p4Q2PZ37BNP_detect (6*c) w A B (by linarith) (by linarith) ha hb

theorem p4Q2PZ37BNQ_coeff (a b : ℝ) (ha : 3 ≤ a) (hb : 1 ≤ b) :
    5*b ≤ (2*a-1/b)*b := by
  have hp : 0 < b := by linarith
  rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  nlinarith

theorem p4Q2PZ37BNQ_error {ι : Type} (S : Finset ι) (a e : ι → ℝ) (δ : ℝ)
    (err : ∀ i ∈ S, |e i| ≤ δ) :
    |∑ i ∈ S, a i*e i| ≤ (∑ i ∈ S, |a i|)*δ := by
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (err i hi) (abs_nonneg _)

theorem p4Q2PZ37BNQ_margin (p q e c : ℝ) (h : |q-p| ≤ e)
    (good : c+e ≤ q) : c ≤ p := by
  linarith [(abs_le.mp h).2]

theorem p4Q2PZ37BNQ_short (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1)
    (h : x ≤ y) (k : ℕ) : y^k-x^k ≤ k*(y-x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    push_cast
    have hk : y^k ≤ 1 := pow_le_one₀ (hx.trans h) hy
    linarith [mul_le_mul_of_nonneg_right ih hx,
      mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr h),
      mul_nonneg (show 0 ≤ (k : ℝ)*(y-x) by exact mul_nonneg (by positivity) (sub_nonneg.mpr h))
        (show 0 ≤ 1-x by linarith)]

theorem p4Q2PZ37BNQ_resolution (n m L : ℝ) (hm : 0 < m)
    (sep : 1/4 ≤ L*(n/m)) : m ≤ 4*L*n := by
  rw [← mul_div_assoc] at sep
  linarith [(le_div_iff₀ hm).mp sep]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_interval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_growth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_seed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_divide
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_relative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_margin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_short
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNQ_resolution
