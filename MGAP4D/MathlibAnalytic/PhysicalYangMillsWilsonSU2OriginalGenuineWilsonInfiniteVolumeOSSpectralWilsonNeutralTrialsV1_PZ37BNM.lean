import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonIsotropicOddV1_PZ37BNL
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

theorem p4Q2PZ37BNM_rms (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cs : c^2 ≤ a^2 * b^2) : c ≤ a*b := by
  have hp := mul_nonneg ha hb
  rw [← mul_pow] at cs
  nlinarith

theorem p4Q2PZ37BNM_orbit {ι : Type} (S : Finset ι) (K a b c : ι → ℝ)
    (hk : ∀ i ∈ S, 0 ≤ K i) (ha : ∀ i ∈ S, 0 ≤ a i)
    (hb : ∀ i ∈ S, 0 ≤ b i) (cs : ∀ i ∈ S, c i ^ 2 ≤ a i ^ 2 * b i ^ 2) :
    ∑ i ∈ S, K i * c i ≤ ∑ i ∈ S, K i * (a i * b i) := by
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (p4Q2PZ37BNM_rms _ _ _ (ha i hi) (hb i hi) (cs i hi)) (hk i hi)

theorem p4Q2PZ37BNM_localize (a b k c : ℝ) (hk : 0 ≤ k) (hc : c ≤ 1) :
    k*a*b - k*c*a*b ≤ k*(1-c)*(a^2+b^2)/2 := by
  linarith [mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hc)) (sq_nonneg (a-b))]

theorem p4Q2PZ37BNM_affine (x y d : ℝ) (hd : 0 ≤ d) :
    Real.exp (-((x+y)^2+d)) ≤ Real.exp (-((x+y)^2)) := by
  apply Real.exp_le_exp.mpr
  linarith

theorem p4Q2PZ37BNM_cross (A B C L e : ℝ)
    (ha : L-e ≤ A) (hb : L-e ≤ B)
    (plus : A+B+2*C ≤ 2*L) (minus : A+B-2*C ≤ 2*L) :
    -e ≤ C ∧ C ≤ e := by
  constructor <;> linarith

theorem p4Q2PZ37BNM_span (A B C L e x y : ℝ)
    (ha : L-e ≤ A) (hb : L-e ≤ B)
    (plus : A+B+2*C ≤ 2*L) (minus : A+B-2*C ≤ 2*L) :
    (L-2*e)*(x^2+y^2) ≤ x^2*A+y^2*B+2*x*y*C := by
  obtain ⟨lo, hi⟩ := p4Q2PZ37BNM_cross A B C L e ha hb plus minus
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg x),
    mul_le_mul_of_nonneg_left hb (sq_nonneg y),
    mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (x-y)),
    mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg (x+y))]

theorem p4Q2PZ37BNM_cancel (p q : ℝ) :
    ∃ x y : ℝ, x*p+y*q = 0 ∧ 0 < x^2+y^2 := by
  by_cases h : p = 0
  · exact ⟨1, 0, by simp [h], by norm_num⟩
  exact ⟨q, -p, by ring, by nlinarith [sq_pos_of_ne_zero h]⟩

theorem p4Q2PZ37BNM_minmax (A B C L e p q R : ℝ)
    (ha : L-e ≤ A) (hb : L-e ≤ B)
    (plus : A+B+2*C ≤ 2*L) (minus : A+B-2*C ≤ 2*L)
    (bound : ∀ x y : ℝ, x*p+y*q = 0 →
      x^2*A+y^2*B+2*x*y*C ≤ R*(x^2+y^2)) : L-2*e ≤ R := by
  obtain ⟨x, y, h, hp⟩ := p4Q2PZ37BNM_cancel p q
  exact le_of_mul_le_mul_right
    ((p4Q2PZ37BNM_span A B C L e x y ha hb plus minus).trans (bound x y h)) hp

theorem p4Q2PZ37BNM_ratio (L e R n : ℝ) (hl : 0 < L) (hn : 0 < n)
    (small : 16*n*e ≤ L) (trial : L-2*e ≤ R) :
    8*n*(1-R/L) ≤ 1 := by
  have h : 1-R/L = (L-R)/L := by rw [sub_div, div_self hl.ne']
  rw [h, ← mul_div_assoc]
  exact (div_le_iff₀ hl).mpr (by nlinarith)

theorem p4Q2PZ37BNM_tune (r : ℝ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (hc : Continuous r) (hz : r 0 = 0)
    (lim : Tendsto r atTop (𝓝 1)) :
    ∃ b : ℝ, 0 < b ∧ -n * Real.log (r b) = 1 / 2 := by
  have hp : 0 < n := by linarith
  have h : 1 - 1/(8*n) < 1 := sub_lt_self _ (by positivity)
  obtain ⟨B, hb, he⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (lim.eventually (Ioi_mem_nhds h))).exists
  change 1 - 1/(8*n) < r B at he
  have hh : 8*n*(1-r B) ≤ 1 := by
    have hn' : 0 < 8*n := by positivity
    have hx : 1 - r B < 1/(8*n) := by linarith
    linarith [(lt_div_iff₀ hn').mp hx]
  obtain ⟨b, hmem, eq⟩ := p4Q2PZ37BNL_tune r n B hn hb hc.continuousOn hz hh
  refine ⟨b, lt_of_le_of_ne hmem.1 ?_, p4Q2PZ37BNL_energy n (r b) hp eq⟩
  intro eqb
  subst b
  rw [hz] at eq
  exact (Real.exp_pos _).ne eq

theorem p4Q2PZ37BNM_sign (c : ℝ) (flip : c = -c) : c = 0 := by
  linarith

theorem p4Q2PZ37BNM_trace (a b u v : ℝ) (fusion : 2*a*b = u+v) :
    a*b = (u+v)/2 := by linarith

theorem p4Q2PZ37BNM_kernel (a b : ℝ) (ha : a^2 = 1) (hb : b^2 = 1) :
    (a*b)^2 = 1 := by rw [mul_pow, ha, hb, one_mul]

theorem p4Q2PZ37BNM_detect (v f d : ℝ) (err : d ≤ 1 / 4)
    (dist : d = 1+v-2*f)
    (cs : f^2 ≤ v) : 1/2 ≤ f := by
  nlinarith [sq_nonneg (f-1/2)]

theorem p4Q2PZ37BNM_weight (v f : ℝ) (det : 1 / 2 ≤ f)
    (size : v ≤ 9 / 4) : v / 9 ≤ f^2 := by
  nlinarith

theorem p4Q2PZ37BNM_band (s t A B : ℝ) (h : s < t)
    (low : 1/9 * Real.exp (-s/2) ≤ A)
    (high : B ≤ Real.exp (-(t-s)/2)*A) :
    0 < A-B := by
  have hp := p4Q2PZ37BNL_separate s t h
  have hq : Real.exp (-(t-s)/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hh := p4Q2PZ37BNL_survival A B _ _ hq low high
  have he : Real.exp (-t/2) = Real.exp (-(t-s)/2) * Real.exp (-s/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hp
  linarith

theorem p4Q2PZ37BNM_cost (v c d : ℝ) (loss : d = 1+v-2*c)
    (cs : c^2 ≤ v) : (1-c)^2 ≤ d := by nlinarith

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_rms
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_localize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_affine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_span
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_minmax
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_tune
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_sign
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNM_cost
