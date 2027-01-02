import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonShortResponseV1_PZ37BNQ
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

theorem p4Q2PZ37BNR_energy (x a b : ℝ) :
    (2*x*b-a)^2+b^2-2*x*(2*x*b-a)*b = b^2+a^2-2*x*b*a := by
  ring

theorem p4Q2PZ37BNR_invariant (x : ℝ) (u : ℕ → ℝ)
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (rec : ∀ j, u (j+2) = 2*x*u (j+1)-u j) (k : ℕ) :
    u (k+1)^2+u k^2-2*x*u (k+1)*u k = 1 := by
  induction k with
  | zero => simp [h0, h1]
  | succ k ih =>
    rw [show u (k.succ+1) = 2*x*u (k+1)-u k from rec k]
    exact (p4Q2PZ37BNR_energy x (u k) (u (k+1))).trans ih

theorem p4Q2PZ37BNR_increment (x a b : ℝ) (hx : |x| ≤ 1)
    (h : b^2+a^2-2*x*b*a = 1) : |b| ≤ |a|+1 := by
  have h₁ : 0 ≤ 1-x^2 := by
    obtain ⟨l,r⟩ := abs_le.mp hx
    nlinarith
  have h₂ : |b-x*a| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg h₁ (sq_nonneg a)]
  have h₃ := abs_add_le (b-x*a) (x*a)
  rw [sub_add_cancel, abs_mul] at h₃
  linarith [mul_le_mul_of_nonneg_right hx (abs_nonneg a)]

theorem p4Q2PZ37BNR_impulse (x : ℝ) (u : ℕ → ℝ) (hx : |x| ≤ 1)
    (h0 : u 0 = 0) (h1 : u 1 = 1)
    (rec : ∀ j, u (j+2) = 2*x*u (j+1)-u j) (k : ℕ) :
    |u k| ≤ (k : ℝ) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have h := p4Q2PZ37BNR_increment x (u k) (u (k+1)) hx
      (p4Q2PZ37BNR_invariant x u h0 h1 rec k)
    push_cast
    exact h.trans (add_le_add ih le_rfl)

theorem p4Q2PZ37BNR_triangle (k : ℕ) :
    2*(∑ j ∈ Finset.range k, ((j : ℝ)+1)) = (k : ℝ)*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast
    linarith

theorem p4Q2PZ37BNR_forcing (k : ℕ) (e : ℕ → ℝ) (δ : ℝ)
    (h : ∀ j < k, e j ≤ ((j : ℝ)+1)*δ) :
    ∑ j ∈ Finset.range k, e j ≤ (k : ℝ)*(k+1)*δ/2 := by
  have ht := Finset.sum_le_sum (s := Finset.range k)
    (fun j hj => h j (Finset.mem_range.mp hj))
  rw [← Finset.sum_mul] at ht
  linarith [congrArg (fun t : ℝ => t*δ) (p4Q2PZ37BNR_triangle k)]

theorem p4Q2PZ37BNR_mix {ι : Type} (S : Finset ι) (w e : ι → ℝ) (E : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (he : ∀ i ∈ S, |e i| ≤ E)
    (mass : ∑ i ∈ S, w i ≤ 1) (hp : 0 ≤ E) :
    |∑ i ∈ S, w i*e i| ≤ E := by
  have h := p4Q2PZ37BNQ_error S w e E he
  have h' : ∑ i ∈ S, |w i| = ∑ i ∈ S, w i :=
    Finset.sum_congr rfl fun i hi => abs_of_nonneg (hw i hi)
  rw [h'] at h
  exact h.trans (mul_le_of_le_one_left hp mass)

theorem p4Q2PZ37BNR_product (a b : ℝ) :
    Real.cos a * Real.cos b = (Real.cos (a+b)+Real.cos (a-b))/2 := by
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem p4Q2PZ37BNR_mass (p y : ℝ) (hy : 3 ≤ y)
    (eq : p = y-1) : 0 ≤ p/y ∧ p/y ≤ 1 := by
  have h : 0 < y := by linarith
  exact ⟨div_nonneg (by linarith) h.le, (div_le_iff₀ h).mpr (by linarith)⟩

theorem p4Q2PZ37BNR_budget (n m δ : ℝ) (hd : 0 ≤ δ) (hn : 0 ≤ n)
    (size : n^2 ≤ 4*m) : (n-1)*n*δ/2 ≤ 2*m*δ := by
  linarith [mul_le_mul_of_nonneg_right size hd, mul_nonneg hn hd]

theorem p4Q2PZ37BNR_sharp (δ : ℝ) (e : ℕ → ℝ)
    (h0 : e 0 = 0) (h1 : e 1 = δ)
    (step : ∀ j, e (j+2) = 2*e (j+1)-e j+δ) (k : ℕ) :
    e (k+1)-e k = ((k : ℝ)+1)*δ := by
  induction k with
  | zero => simp [h0,h1]
  | succ k ih =>
    rw [show e (k.succ+1) = 2*e (k+1)-e k+δ from step k]
    push_cast
    linarith

theorem p4Q2PZ37BNR_primal (j v a : ℝ) (square : 0 ≤ j-2*v+a) :
    2*v-a ≤ j := by
  linarith

theorem p4Q2PZ37BNR_residual (j v a r : ℝ) (err : j-2*v+a ≤ r) :
    j ≤ 2*v-a+r := by
  linarith

theorem p4Q2PZ37BNR_ratio (j v a c : ℝ) (ha : 0 < a)
    (cs : v^2 ≤ j*a) (test : c*a ≤ v^2) : c ≤ j := by
  exact le_of_mul_le_mul_right (test.trans cs) ha

theorem p4Q2PZ37BNR_window (p q j w c ε : ℝ) (err : |q-p| ≤ ε)
    (good : c+ε ≤ q) (hi : p ≤ 4/3*j)
    (tail : j ≤ w+(3*c/4)/2) : 3*c/8 ≤ w := by
  exact p4Q2PZ37BNQ_cut p j w c (p4Q2PZ37BNQ_margin p q ε c err good) hi tail

theorem p4Q2PZ37BNR_detect (p q j w c ε A B : ℝ) (hc : 0 < c)
    (err : |q-p| ≤ ε) (good : c+ε ≤ q) (hi : p ≤ 4/3*j)
    (tail : j ≤ w+(3*c/4)/2)
    (ha : w*Real.exp (-(2*(16/(6*c)))) ≤ A)
    (hb : B ≤ Real.exp (-1/2)*A) : 0 < A-B := by
  exact p4Q2PZ37BNQ_decay w A B c hc
    (p4Q2PZ37BNR_window p q j w c ε err good hi tail) ha hb

theorem p4Q2PZ37BNR_perturb (m t e : ℝ) (hm : 0 ≤ m) (ht : |t| ≤ e) :
    |m*t| ≤ m*e := by
  rw [abs_mul, abs_of_nonneg hm]
  exact mul_le_mul_of_nonneg_left ht hm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_increment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_impulse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_triangle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_forcing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_sharp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_primal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNR_perturb
