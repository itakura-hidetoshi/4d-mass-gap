import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonMidpointPredictionV1_PZ37BNO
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

theorem p4Q2PZ37BNP_latent (x y z t : ℝ) :
    -z^2/2+t*z*(x+y)-t^2*(x^2+y^2)/2 =
      -(z-t*(x+y))^2/2+t^2*x*y := by
  ring

theorem p4Q2PZ37BNP_noise (p v : ℝ) (moment : 9*(1-p) ≤ v)
    (cap : v ≤ 4) : 1/2 ≤ p := by
  linarith

theorem p4Q2PZ37BNP_field (t k : ℝ) (bound : k ≤ 7*t^2+3*t) :
    4+k ≤ 9*(1+t^2) := by
  nlinarith [sq_nonneg (t-1)]

theorem p4Q2PZ37BNP_transverse (k u v : ℝ) (hk : 0 ≤ k)
    (ward : 4*u = 1+k*v) (cap : v ≤ 1-u) :
    1/(4+k) ≤ (1-u)/3 := by
  apply (div_le_iff₀ (by positivity : 0 < 4+k)).mpr
  nlinarith

theorem p4Q2PZ37BNP_axes (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (pa : t ≤ a) (pb : t ≤ b) (ht : 0 ≤ t) (c : ℝ) :
    2*t^2 ≤ a*b*(2+c^2) := by
  have h := mul_le_mul pa pb ht ha
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg c)]

theorem p4Q2PZ37BNP_interaction {ι : Type} (S : Finset ι) (p u v : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (orth : ∑ i ∈ S, p i*(u i*v i) = 0) :
    ∑ i ∈ S, p i*(u i)^2 ≤ ∑ i ∈ S, p i*(u i+v i)^2 := by
  have h : ∑ i ∈ S, p i*(u i)^2 + 2 * (∑ i ∈ S, p i*(u i*v i)) ≤
      ∑ i ∈ S, p i*(u i+v i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    linarith [mul_nonneg (hp i hi) (sq_nonneg (v i))]
  simpa only [orth, mul_zero, add_zero] using h

theorem p4Q2PZ37BNP_block (p a c t : ℝ) (hp : 1/2 ≤ p)
    (ha : 2*t^2 ≤ a) : (c*t)^2 ≤ p*(c^2*a) := by
  have h := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (sq_nonneg c) (show 0 ≤ a by nlinarith))
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg c)]

theorem p4Q2PZ37BNP_color {ι : Type} (S : Finset ι) (v : ι → ℝ)
    (W : ℝ) (hs : S.Nonempty) (ht : 104*W ≤ ∑ i ∈ S, v i)
    (hc : S.card = 104) : ∃ i ∈ S, W ≤ v i := by
  by_contra! h
  have hl : ∑ i ∈ S, v i < ∑ _i ∈ S, W :=
    Finset.sum_lt_sum_of_nonempty hs h
  rw [Finset.sum_const, nsmul_eq_mul, hc] at hl
  norm_num at hl
  linarith

theorem p4Q2PZ37BNP_lower (d s w b : ℝ) (hb : 0 ≤ b)
    (heavy : s ≤ 104*w) (block : w/(9*(1+b))^2 ≤ 2*d) :
    s ≤ 16848*(1+b)^2*d := by
  have h := (div_le_iff₀ (by positivity : 0 < (9*(1+b))^2)).mp block
  linarith

theorem p4Q2PZ37BNP_necessity (m d v b c : ℝ) (hm : 0 < m)
    (hc : 0 ≤ c) (lower : 1 ≤ 16848*(1+b)^2*d)
    (live : c*(v+m*d) ≤ v) :
    c*m ≤ 16848*(1+b)^2*(1-c)*v := by
  have h := mul_le_mul_of_nonneg_left lower (mul_nonneg hc hm.le)
  linarith [mul_le_mul_of_nonneg_left live (show 0 ≤ 16848*(1+b)^2 by positivity)]

theorem p4Q2PZ37BNP_sufficient (m v d H : ℝ) (hv : 0 < v) (hd : 0 ≤ m*d)
    (cost : m*d ≤ H*v) : 1/(1+H) ≤ v/(v+m*d) := by
  have hh : 0 ≤ H := by nlinarith
  apply (div_le_div_iff₀ (by positivity : 0 < 1+H) (by linarith : 0 < v+m*d)).mpr
  linarith

theorem p4Q2PZ37BNP_gap (m x : ℝ) (hm : 1 ≤ m)
    (h : x*(2*m+1) ≤ 2*m) : 1/3 ≤ m*(1-x) := by
  by_contra! hbad
  have hx : 2/3 < x := by
    by_contra! hle
    nlinarith
  linarith

theorem p4Q2PZ37BNP_response (t x : ℝ) (ht : 1/3 ≤ t)
    (hx : 0 ≤ x) (hu : x ≤ 1) :
    1/(1+t) ≤ (1+x)/t ∧ (1+x)/t ≤ 8*(1/(1+t)) := by
  have hp : 0 < t := by linarith
  constructor
  · apply (div_le_div_iff₀ (by positivity : 0 < 1+t) hp).mpr
    nlinarith
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hp (by positivity : 0 < 1+t)).mpr
    nlinarith

theorem p4Q2PZ37BNP_hessian (x : ℝ) (hx : x < 1) :
    (1+x)/2 + (1+x)^2/(2*(1-x)) = (1+x)/(1-x) := by
  have hp : 0 < 1-x := by linarith
  field_simp
  ring

theorem p4Q2PZ37BNP_weight (J H c w : ℝ) (h : c ≤ H) (upper : H ≤ 8*J)
    (tail : J ≤ w+(c/8)/2) : c/16 ≤ w := by
  have hh := p4Q2PZ37BNO_cut J w (c/8) (by linarith) tail
  linarith

theorem p4Q2PZ37BNP_detect (c w A B : ℝ) (hc : 0 < c)
    (hw : c/16 ≤ w) (low : w*Real.exp (-(2*(16/c))) ≤ A)
    (decay : B ≤ Real.exp (-1/2)*A) :
    0 < A-B := by
  have hq : Real.exp (-1/2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h := p4Q2PZ37BNO_detect w (c/8) A B _ (16/c) (by linarith) low hq.le decay
  have hpos : 0 < 1-Real.exp (-1/2) := by linarith
  exact lt_of_lt_of_le (by positivity) h

theorem p4Q2PZ37BNP_mixture (m : ℕ) (r q : ℝ) (k : ℕ)
    (hr : r^m = q) (hk : 0 < k) :
    (r^(m*k)+(0 : ℝ)^k)/2 = q^k/2 := by
  rw [pow_mul, hr, zero_pow hk.ne', add_zero]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_latent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_noise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_field
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_transverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_axes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_interaction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_color
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_necessity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_sufficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_hessian
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNP_mixture
