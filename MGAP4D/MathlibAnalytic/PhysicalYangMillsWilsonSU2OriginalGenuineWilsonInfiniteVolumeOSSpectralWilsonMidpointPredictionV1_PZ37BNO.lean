import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonLocalCurvatureV1_PZ37BNN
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

theorem p4Q2PZ37BNO_mid (x y z : ℝ) :
    (x-z)^2+(y-z)^2 = (x-y)^2/2+2*(z-(x+y)/2)^2 := by ring

theorem p4Q2PZ37BNO_square (v u a : ℝ) :
    v-2*a*u+a^2 = v-u^2+(u-a)^2 := by ring

theorem p4Q2PZ37BNO_predict {ι : Type} (S : Finset ι) (p v u a : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) :
    ∑ i ∈ S, p i*(v i-u i^2) ≤
      ∑ i ∈ S, p i*(v i-2*a i*u i+a i^2) := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hp i hi)
  rw [p4Q2PZ37BNO_square]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem p4Q2PZ37BNO_commutator (v u w c : ℝ)
    (square : 0 ≤ w+u-2*v) (comm : w-u = c) :
    v-u ≤ c/2 := by linarith

theorem p4Q2PZ37BNO_score (b V I g : ℝ) (hb : 0 < b)
    (info : I = 4*b*g-8*b^2*V) (hi : 0 ≤ I) :
    V ≤ g/(2*b) := by
  apply (le_div_iff₀ (by positivity : 0 < 2*b)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 4*b by positivity)
  linarith

theorem p4Q2PZ37BNO_discount (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (m : ℕ) :
    x^m * (1 + (m : ℝ)*(1-x)) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have h : x*(1+((m : ℝ)+1)*(1-x)) ≤ 1+(m : ℝ)*(1-x) := by
      linarith [mul_nonneg (show 0 ≤ (m : ℝ)+1 by positivity) (pow_nonneg (sub_nonneg.mpr hu) 2)]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg hx m)).trans ih

theorem p4Q2PZ37BNO_resolvent (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (m : ℕ) :
    x^m ≤ 1/(1 + (m : ℝ)*(1-x)) := by
  have h : 0 ≤ 1-x := by linarith
  exact (le_div_iff₀ (by positivity)).mpr (p4Q2PZ37BNO_discount x hx hu m)

theorem p4Q2PZ37BNO_dual (a c x : ℝ) (ha : 0 < a) :
    2*c*x-a*x^2 ≤ c^2/a := by
  apply (le_div_iff₀ ha).mpr
  linarith [sq_nonneg (a*x-c)]

theorem p4Q2PZ37BNO_attain (a c : ℝ) (ha : 0 < a) :
    2*c*(c/a)-a*(c/a)^2 = c^2/a := by
  rw [pow_two (c/a), ← mul_assoc a, show a*(c/a) = c by field_simp]
  ring

theorem p4Q2PZ37BNO_floor (x : ℝ) (h : 1/2 ≤ x) (hu : x ≤ 1) :
    Real.exp (-(2*(1-x))) ≤ x := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have h₁ := Real.add_one_le_exp (2*(1-x))
  nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ x by linarith)]

theorem p4Q2PZ37BNO_window (x K : ℝ) (m : ℕ) (hx : 1/2 ≤ x)
    (hu : x ≤ 1) (cost : (m : ℝ)*(1-x) ≤ K) :
    Real.exp (-(2*K)) ≤ x^m := by
  have h := pow_le_pow_left₀ (Real.exp_pos _).le (p4Q2PZ37BNO_floor x hx hu) m
  rw [← Real.exp_nat_mul] at h
  exact (Real.exp_le_exp.mpr (by linarith)).trans h

theorem p4Q2PZ37BNO_cut (r w b : ℝ) (low : b ≤ r)
    (bound : r ≤ w+b/2) : b/2 ≤ w := by linarith

theorem p4Q2PZ37BNO_witness (a c b H : ℝ) (ha : 0 < a)
    (size : a ≤ H) (hb : 0 ≤ b) (overlap : b*H ≤ c^2) :
    b ≤ c^2/a := by
  apply (le_div_iff₀ ha).mpr
  exact (mul_le_mul_of_nonneg_left size hb).trans overlap

theorem p4Q2PZ37BNO_budget (v d m D : ℝ) (hm : 0 ≤ m)
    (unit : v ≤ 1) (err : d ≤ D) : v + m*d ≤ 1 + m*D := by
  exact add_le_add unit (mul_le_mul_of_nonneg_left err hm)

theorem p4Q2PZ37BNO_detect (w b A B q K : ℝ) (hw : b/2 ≤ w)
    (low : w*Real.exp (-(2*K)) ≤ A) (hq : q ≤ 1) (decay : B ≤ q*A) :
    (1-q)*(b/2)*Real.exp (-(2*K)) ≤ A-B := by
  exact p4Q2PZ37BNL_overlap _ _ _ _ _ _ (Real.exp_pos _).le hq hw low decay

theorem p4Q2PZ37BNO_perturb (c d v e : ℝ) (he : 0 ≤ e)
    (loss : (c-d)^2 ≤ e^2) (good : v+e ≤ c) : v ≤ d := by
  nlinarith

theorem p4Q2PZ37BNO_local (G V H m b : ℝ) (hb : 0 < b)
    (hv : 0 < V) (cost : m*G ≤ 2*b*H*V) :
    m*(G/(2*b))/V ≤ H := by
  apply (div_le_iff₀ hv).mpr
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < 2*b)).mpr
  linarith

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_mid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_predict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_commutator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_score
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_discount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_resolvent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_attain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_witness
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_perturb
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNO_local
