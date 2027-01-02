import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialBoundsV1_PZ37BNK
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

theorem p4Q2PZ37BNL_charged (Z Q V : ℝ) (hz : 0 < Z) (hq : 0 ≤ Q)
    (fusion : 4 * V * Z = Z + Q / 3) : 1 / 4 ≤ V := by
  apply le_of_mul_le_mul_right _ hz
  linarith

theorem p4Q2PZ37BNL_strip (S D n : ℝ) (hn : 1 ≤ n)
    (area : D ≤ n^2 * S) (cost : 4096 * n^5 * S ≤ 52 + 10 * n) :
    32 * n * D ≤ 1 := by
  have hp : 0 < n := by linarith
  have he : 0 < n^2 := by positivity
  apply le_of_mul_le_mul_left _ he
  have h := mul_le_mul_of_nonneg_left area (show 0 ≤ n^3 by positivity)
  nlinarith [sq_nonneg (n - 1)]

theorem p4Q2PZ37BNL_rayleigh (V C r n : ℝ) (hn : 1 ≤ n)
    (hv : 1 / 4 ≤ V) (hr : r ≤ 1) (bound : C ≤ r * V)
    (strip : 32 * n * (V - C) ≤ 1) : 8 * n * (1 - r) ≤ 1 := by
  have h : (1 - r) / 4 ≤ V - C := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ n by linarith)]

theorem p4Q2PZ37BNL_target (n : ℝ) (hn : 1 ≤ n) :
    Real.exp (-(1 / (2*n))) * (2*n + 1) ≤ 2*n := by
  have hp : 0 < n := by linarith
  rw [Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (2*n)))
    (show 0 ≤ 2*n by positivity)
  have e : 2*n*(1/(2*n)) = 1 := by field_simp
  linarith

theorem p4Q2PZ37BNL_cross (n r : ℝ) (hn : 1 ≤ n)
    (h : 8 * n * (1-r) ≤ 1) : Real.exp (-(1/(2*n))) < r := by
  have h₂ : 1 - r ≤ 1 / 8 := by
    by_contra! hbad
    nlinarith
  by_contra! hbad
  have hh := mul_le_mul_of_nonneg_right hbad (show 0 ≤ 2*n+1 by linarith)
  linarith [p4Q2PZ37BNL_target n hn]

theorem p4Q2PZ37BNL_tune (r : ℝ → ℝ) (n B : ℝ) (hn : 1 ≤ n)
    (hb : 0 ≤ B) (hc : ContinuousOn r (Icc 0 B)) (hz : r 0 = 0)
    (high : 8*n*(1-r B) ≤ 1) :
    ∃ b ∈ Icc (0 : ℝ) B, r b = Real.exp (-(1/(2*n))) := by
  apply intermediate_value_Icc hb hc
  exact ⟨by rw [hz]; exact (Real.exp_pos _).le, (p4Q2PZ37BNL_cross n (r B) hn high).le⟩

theorem p4Q2PZ37BNL_energy (n r : ℝ) (hn : 0 < n)
    (tune : r = Real.exp (-(1/(2*n)))) : -n * Real.log r = 1 / 2 := by
  rw [tune, Real.log_exp]
  field_simp

theorem p4Q2PZ37BNL_iterate (C : ℕ → ℝ) (r : ℝ)
    (unit : C 0 = 1) (step : ∀ j, C (j+1) = r * C j) (k : ℕ) :
    C k = r^k := by
  induction k with
  | zero => simpa using unit
  | succ j ih => rw [step, ih, pow_succ, mul_comm]

theorem p4Q2PZ37BNL_grid (r n t : ℝ) (k : ℕ) (hn : 0 < n)
    (grid : (k : ℝ) = t*n) (tune : r = Real.exp (-(1/(2*n)))) :
    r^k = Real.exp (-t/2) := by
  rw [tune, ← Real.exp_nat_mul, grid]
  congr 1
  field_simp

theorem p4Q2PZ37BNL_separate (s t : ℝ) (h : s < t) :
    0 < Real.exp (-s/2) - Real.exp (-t/2) := by
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

theorem p4Q2PZ37BNL_odd_bound (C : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (step : ∀ j, C (j+1) ≤ r * C j) (j k : ℕ) :
    C (j+k) ≤ r^k * C j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ', mul_assoc]
    exact (step (j+k)).trans (mul_le_mul_of_nonneg_left ih hr)

theorem p4Q2PZ37BNL_survival (A B q w : ℝ) (hq : q ≤ 1)
    (live : w ≤ A) (decay : B ≤ q * A) : (1-q)*w ≤ A-B := by
  nlinarith

theorem p4Q2PZ37BNL_overlap (a b v w A B : ℝ) (ha : 0 ≤ a)
    (hb : b ≤ 1) (hv : w ≤ v)
    (ground : v*a ≤ A) (decay : B ≤ b*A) : (1-b)*w*a ≤ A-B := by
  have h := p4Q2PZ37BNL_survival A B b (w*a) hb
    ((mul_le_mul_of_nonneg_right hv ha).trans ground) decay
  linarith

theorem p4Q2PZ37BNL_filter (s t : ℝ) :
    Real.exp (-(s+t)/2) = Real.exp (-s/2) * Real.exp (-t/2) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem p4Q2PZ37BNL_reflect {ι : Type} (S : Finset ι) (c t : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * Real.exp (-(t i + t j)/2) := by
  have h := sq_nonneg (∑ i ∈ S, c i * Real.exp (-t i/2))
  rw [pow_two, Finset.sum_mul] at h
  simp only [Finset.mul_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [p4Q2PZ37BNL_filter]
  ring

theorem p4Q2PZ37BNL_nozero (w : ℝ) (hw : 0 ≤ w)
    (fixed : w ≤ Real.exp (-1/2) * w) : w = 0 := by
  have h : Real.exp (-1/2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  nlinarith

theorem p4Q2PZ37BNL_escape (r : ℝ) (hr : 0 < r) (k : ℕ) (hk : 0 < k) :
    ∃ q : ℝ, 0 ≤ q ∧ q < r ∧ (1 / 4 : ℝ) * q^k = 0 := by
  exact ⟨0, le_rfl, hr, by rw [zero_pow hk.ne', mul_zero]⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_charged
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_strip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_rayleigh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_target
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_tune
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_grid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_separate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_odd_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_survival
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_filter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_nozero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNL_escape
