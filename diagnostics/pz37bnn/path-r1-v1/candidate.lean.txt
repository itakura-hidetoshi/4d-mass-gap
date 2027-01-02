import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNeutralTrialsV1_PZ37BNM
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

theorem p4Q2PZ37BNN_factor (s b : ℝ) (h : b^2 = s+s^2/4) :
    (1+s/2+b)*(1+s/2-b) = 1 := by
  nlinarith

theorem p4Q2PZ37BNN_kernel (s b q x y : ℝ)
    (inv : (1+s/2+b)*q = 1) (ric : q = 1+s/2-b) :
    (x-y)^2/2+s*(x^2+y^2)/4+b*y^2/2 =
      b*x^2/2+(1+s/2+b)*(y-q*x)^2/2 := by
  have h₁ := congrArg (· * (x*y)) inv
  have h₂ := congrArg (· * (q*x^2)) inv
  have h₃ := congrArg (· * x^2) ric
  linarith

theorem p4Q2PZ37BNN_step (s b q : ℝ) (hs : 0 < s) (hb : 0 ≤ b)
    (inv : (1+s/2+b)*q = 1) : 0 < q ∧ q < 1 := by
  constructor
  · by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1+s/2+b by linarith) h
    linarith
  · by_contra! h
    nlinarith

theorem p4Q2PZ37BNN_variance (b q : ℝ) (hb : 0 < b)
    (h : 1-q^2 = 2*b*q) : q^2*(1/(2*b))+q = 1/(2*b) := by
  have e : 2*b ≠ 0 := by positivity
  apply mul_right_cancel₀ e
  rw [add_mul, mul_assoc (q^2), div_mul_cancel₀ _ e]
  linarith

theorem p4Q2PZ37BNN_iter (q : ℝ) (C : ℕ → ℝ) (h : C 0 = 1)
    (step : ∀ j, C (j+1) = q * C j) (k : ℕ) : C k = q^k :=
  p4Q2PZ37BNL_iterate C q h step k

theorem p4Q2PZ37BNN_twist {ι : Type} (S : Finset ι) (w c : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hc : ∀ i ∈ S, c i ≤ 1) :
    ∑ i ∈ S, w i * c i ≤ ∑ i ∈ S, w i := by
  exact Finset.sum_le_sum fun i hi => mul_le_of_le_one_right (hw i hi) (hc i hi)

theorem p4Q2PZ37BNN_peak (L a b : ℝ) (ha : a < L) (hb : b ≤ L) :
    a + 2*b < 3*L := by linarith

theorem p4Q2PZ37BNN_tail (L M v c e : ℝ) (h : M < L)
    (near : L*v-e ≤ L*c+M*(v-c)) : v-c ≤ e/(L-M) := by
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  linarith

theorem p4Q2PZ37BNN_comm (k : ℕ) (d : ℕ → ℝ) (e : ℝ)
    (h : d 0 = 0) (step : ∀ j, d (j+1) ≤ d j + e) : d k ≤ k*e := by
  induction k with
  | zero => simp [h]
  | succ j ih =>
    push_cast
    linarith [step j]

theorem p4Q2PZ37BNN_root (x r : ℝ) (hx : 0 ≤ x) (hr : r^2 ≤ 1)
    (sq : x^2 = 4-r^2) : 1 ≤ x ∧ x ≤ 2 := by
  constructor <;> nlinarith [sq_nonneg r]

theorem p4Q2PZ37BNN_lower (x r : ℝ) (hx : 1 ≤ x) (hu : x ≤ 2)
    (sq : x^2 = 4-r^2) : r^2/32 ≤ 1/x^3-1/8 := by
  have hp : 0 < x := by linarith
  have h : x^3 ≤ 2*x^2 := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg x)]
  have h' : (r^2+4)*x^3 ≤ (r^2+4)*(2*x^2) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  rw [sq] at h'
  apply le_sub_iff_add_le.mpr
  apply (le_div_iff₀ (by positivity : 0 < x^3)).mpr
  linarith [sq_nonneg (r^2)]

theorem p4Q2PZ37BNN_upper (x r : ℝ) (hx : 1 ≤ x) (hu : x ≤ 2)
    (sq : x^2 = 4-r^2) : 1/x^3-1/8 ≤ r^2 := by
  have hp : 0 < x := by linarith
  have h : 2-x ≤ r^2/2 := by nlinarith
  have hc : 8-x^3 ≤ 6*r^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 12-(4+2*x+x^2) by nlinarith)]
  have hl : 1 ≤ x^3 := by nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  apply sub_le_iff_le_add.mpr
  apply (div_le_iff₀ (by positivity : 0 < x^3)).mpr
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg r), sq_nonneg r]

theorem p4Q2PZ37BNN_drop (x y r s : ℝ) (hx : 0 < x) (hy : 0 < y)
    (a : x^2 = 4-r^2) (b : y^2 = 4-s^2) (h : s^2 < r^2) :
    1/y^3-1/8 < 1/x^3-1/8 := by
  have hxy : x < y := by nlinarith
  have h3 : x^3 < y^3 := pow_lt_pow_left₀ hxy hx.le (by decide)
  linarith [one_div_lt_one_div_of_lt (by positivity : 0 < x^3) h3]

theorem p4Q2PZ37BNN_double (a b r s c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (high : a ≤ r^2) (low : s^2/32 ≤ b) (slow : c*r ≤ s) :
    c^2*a ≤ 32*b := by
  have h := pow_le_pow_left₀ (mul_nonneg hc hr) slow 2
  rw [mul_pow] at h
  linarith [mul_le_mul_of_nonneg_left high (sq_nonneg c)]

theorem p4Q2PZ37BNN_nogap (a b q c : ℝ) (ha : 0 < a)
    (slow : c^2*a ≤ 32*b) (fast : b ≤ q*a) : c^2 ≤ 32*q := by
  apply le_of_mul_le_mul_right _ ha
  linarith

theorem p4Q2PZ37BNN_band (B w z : ℝ) (upper : B ≤ w+z)
    (small : z ≤ B/2) : B/2 ≤ w := by linarith

theorem p4Q2PZ37BNN_diagonal (n : ℝ) (hn : 2 ≤ n) (R : ℝ)
    (hr : 1-1/n^2 ≤ R) : n*(1-R) ≤ 1/n := by
  have hp : 0 < n := by linarith
  apply (le_div_iff₀ hp).mpr
  have h : 1-R ≤ 1/n^2 := by linarith
  linarith [(le_div_iff₀ (by positivity : 0 < n^2)).mp h]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_iter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_twist
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_peak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_comm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_double
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_nogap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNN_diagonal
