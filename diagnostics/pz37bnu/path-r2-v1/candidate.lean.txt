import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBoundaryRitzV1_PZ37BNT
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

theorem p4Q2PZ37BNU_ratio (a b l u : ℝ) (hl : 0 < l) (hb : l ≤ b)
    (ha : a ≤ u) (h : 0 ≤ u) : a/b ≤ u/l := by
  exact (div_le_div_of_nonneg_right ha (by linarith : 0 ≤ b)).trans
    (div_le_div_of_nonneg_left h hl hb)

theorem p4Q2PZ37BNU_osc (s r : ℝ) (hs : 0 ≤ s) (h : |r-1| ≤ s) :
    (r-1)^2 ≤ s^2 := by
  have h₁ : |r-1| * |r-1| ≤ s*s := mul_le_mul h h (abs_nonneg _) hs
  rw [← pow_two, sq_abs, ← pow_two] at h₁
  exact h₁

theorem p4Q2PZ37BNU_cov {ι : Type} (S : Finset ι) (p f r : ι → ℝ)
    (a : ℝ) (ha : 0 ≤ a) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hr : ∀ i ∈ S, |r i-1| ≤ a) :
    ∑ i ∈ S, p i*((r i-1)^2*f i^2) ≤ a^2*∑ i ∈ S, p i*f i^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := p4Q2PZ37BNU_osc a (r i) ha (hr i hi)
  linarith [mul_le_mul_of_nonneg_right h (mul_nonneg (hp i hi) (sq_nonneg (f i)))]

theorem p4Q2PZ37BNU_center (v a b : ℝ) :
    v-a^2 ≤ v-2*a*b+b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem p4Q2PZ37BNU_noise (u v w : ℝ) (cs : 2*v ≤ u+w) :
    u-w ≤ 2*(u-v) := by
  linarith

theorem p4Q2PZ37BNU_budget (m v d j : ℝ) (hv : 0 ≤ v)
    (eq : j = v+m*d) : m*d ≤ j := by
  linarith

theorem p4Q2PZ37BNU_error (m a d e : ℝ) (hm : 0 < m) (hd : 0 ≤ d)
    (bound : e ≤ a^2*d) :
    (1+m)*((m/(1+m))^2*e) ≤ a^2*(m*d) := by
  have hp : 0 < 1+m := by positivity
  have h₁ : (1+m)*((m/(1+m))^2*e) = (m^2*e)/(1+m) := by
    apply (eq_div_iff hp.ne').mpr
    calc
      _ = ((m/(1+m))*(1+m))^2*e := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hp.ne']
  rw [h₁]
  apply (div_le_iff₀ hp).mpr
  linarith [mul_le_mul_of_nonneg_left bound (sq_nonneg m),
    mul_nonneg (sq_nonneg a) (mul_nonneg hm.le hd)]

theorem p4Q2PZ37BNU_relative (a m d j e v : ℝ)
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hv : 0 ≤ v)
    (eq : j = v+m*d) (bound : e ≤ 2*a^2*(m*d)) (small : a^2 ≤ 1/16) :
    e ≤ j/8 := by
  linarith [mul_le_mul_of_nonneg_right small (mul_nonneg hm hd)]

theorem p4Q2PZ37BNU_primal (j a b e : ℝ)
    (err : j-2*a+b ≤ e) (small : e ≤ j/8) : 7*j/8 ≤ 2*a-b := by
  linarith [p4Q2PZ37BNR_residual j a b e err]

theorem p4Q2PZ37BNU_complete (v a w z : ℝ) (hw : 0 < w) :
    2*a*z-w*z^2-v ≤ a^2/w-v := by
  linarith [p4Q2PZ37BNO_dual w a z hw]

theorem p4Q2PZ37BNU_bound (m M f g : ℝ) (hm : 0 ≤ m)
    (hf : |f| ≤ M) (hg : |g| ≤ M) :
    |(f+m*g)/(1+m)| ≤ M := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 1+m)]
  apply (div_le_iff₀ (by positivity : 0 < 1+m)).mpr
  have h := abs_add_le f (m*g)
  rw [abs_mul, abs_of_nonneg hm] at h
  linarith [mul_le_mul_of_nonneg_left hg hm]

theorem p4Q2PZ37BNU_net (x y f M η : ℝ)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hf : |f| ≤ M)
    (h : |x-y| ≤ η) :
    |2*f*x-x^2-(2*f*y-y^2)| ≤ 4*M*η := by
  rw [show 2*f*x-x^2-(2*f*y-y^2) = (2*f-x-y)*(x-y) by ring, abs_mul]
  apply mul_le_mul _ h (abs_nonneg _) (by linarith [abs_nonneg f])
  obtain ⟨a,b⟩ := abs_le.mp hx
  obtain ⟨c,d⟩ := abs_le.mp hy
  obtain ⟨e,g⟩ := abs_le.mp hf
  exact abs_le.mpr (by constructor <;> linarith)

theorem p4Q2PZ37BNU_pair (m M x y : ℝ) (hm : 0 ≤ m)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    m*(x-y)^2/2 ≤ 2*m*M^2 := by
  have h : |x-y| ≤ 2*M := by
    rw [sub_eq_add_neg]
    linarith [abs_add_le x (-y), abs_neg y]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  linarith [mul_le_mul_of_nonneg_left hs hm]

theorem p4Q2PZ37BNU_estimate (j z c e : ℝ)
    (trial : z ≤ j+e) (test : c+e ≤ z) : c ≤ j := by
  linarith

theorem p4Q2PZ37BNU_reverse (j z c e : ℝ)
    (near : 7*j/8 ≤ z+e) (low : c ≤ j) : 7*c/8-e ≤ z := by
  linarith

theorem p4Q2PZ37BNU_band (c j w : ℝ)
    (low : c ≤ j) (tail : j ≤ w+c/2) : c/2 ≤ w := by
  exact p4Q2PZ37BNO_cut j w c low tail

theorem p4Q2PZ37BNU_detect (c j w A B : ℝ) (hc : 0 < c)
    (low : c ≤ j) (tail : j ≤ w+c/2)
    (ha : w*Real.exp (-(2*(16/(8*c)))) ≤ A)
    (hb : B ≤ Real.exp (-1/2)*A) : 0 < A-B := by
  have hw := p4Q2PZ37BNU_band c j w low tail
  exact p4Q2PZ37BNP_detect (8*c) w A B (by linarith) (by linarith) ha hb

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_osc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_cov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_noise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_relative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_primal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_net
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_estimate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_reverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNU_detect
