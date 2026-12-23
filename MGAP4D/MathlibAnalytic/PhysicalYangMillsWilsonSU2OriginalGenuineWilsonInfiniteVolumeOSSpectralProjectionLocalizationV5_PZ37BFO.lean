import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSOneTimeGapTransferV5_PZ37BFN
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

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000

/-- If the lower projection vanished, every observed support would lie in
the same closed upper half-line. No individual cyclic vector is required. -/
theorem p4Q2PZ37BFO_cut {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : D → H) (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ)
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (z b : ℝ) (hz : z ∈ closure (⋃ f, (μ (X f)).support)) (hb : z < b) :
    ∃ f, P (Iio b) (X f) ≠ 0 := by
  by_contra! h
  have sub : (⋃ f, (μ (X f)).support) ⊆ Ici b := by
    apply iUnion_subset
    intro f
    apply Measure.support_subset_of_isClosed isClosed_Ici
    have zero : μ (X f) (Iio b) = 0 := by
      rw [mass _ _ measurableSet_Iio, h f]
      simp
    change ∀ᵐ y ∂μ (X f), y ∈ Ici b
    rw [ae_iff]
    have eq : {y : ℝ | ¬ y ∈ Ici b} = Iio b := by ext y; simp
    rw [eq, zero]
  exact (not_le_of_gt hb) (closure_minimal sub isClosed_Ici hz)

/-- Normalize inside the range of an idempotent lower projection. -/
theorem p4Q2PZ37BFO_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : H →L[ℂ] H) (idem : ∀ x, Q (Q x) = Q x) (v : H) (hv : Q v ≠ 0) :
    ∃ x, ‖x‖ = 1 ∧ Q x = x := by
  refine ⟨((‖Q v‖⁻¹ : ℝ) : ℂ) • Q v, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)
  · rw [map_smul, idem]

/-- The projection law gives the probability and both support bounds.
The Laplace integrability estimate is inherited from BFM. -/
theorem p4Q2PZ37BFO_law {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ)
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (one : ∀ x, P univ x = x) (zero : ∀ x, P ∅ x = 0)
    (pos : ∀ x, P (Iio 0) x = 0)
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (t b : ℝ) (ht : 0 < t) (x : H) (hx : ‖x‖ = 1) (hfix : P (Iio b) x = x) :
    IsProbabilityMeasure (μ x) ∧ (∀ᵐ y ∂μ x, y ≤ b) ∧
    Integrable (fun y => Real.exp (-y * t)) (μ x) := by
  have prob : IsProbabilityMeasure (μ x) := by
    constructor
    rw [mass _ _ MeasurableSet.univ, one, hx]
    simp
  letI : IsProbabilityMeasure (μ x) := prob
  have lo : ∀ᵐ y ∂μ x, 0 ≤ y := by
    rw [ae_iff]
    have eq : {y : ℝ | ¬ 0 ≤ y} = Iio 0 := by ext y; simp
    rw [eq, mass _ _ measurableSet_Iio, pos]
    simp
  have hi : ∀ᵐ y ∂μ x, y ≤ b := by
    have disj : Ioi b ∩ Iio b = (∅ : Set ℝ) := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Iio, notMem_empty, iff_false]
      exact fun h => (lt_asymm h.1 h.2)
    have kill : P (Ioi b) x = 0 := by
      calc
        _ = P (Ioi b) (P (Iio b) x) := by rw [hfix]
        _ = 0 := by rw [mul _ _ measurableSet_Ioi measurableSet_Iio, disj, zero]
    rw [ae_iff]
    have eq : {y : ℝ | ¬ y ≤ b} = Ioi b := by ext y; simp
    rw [eq, mass _ _ measurableSet_Ioi, kill]
    simp
  refine ⟨prob,hi,?_⟩
  have hi' := (p4Q2PZ37BFM_bound (μ x) 0 t le_rfl ht.le lo).1
  have eq : (fun y : ℝ => Real.exp (-y * t)) = (fun y => Real.exp (-t * y)) := by
    funext y
    rw [neg_mul, neg_mul, mul_comm y t]
  rw [eq]
  exact hi'

/-- Dense centered test convergence and the scalar laws of one projection
family imply exclusion on the closure of all observed supports. -/
theorem p4Q2PZ37BFO_transfer {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (hd : DenseRange X)
    (S : H →L[ℂ] H) (τ : ℕ → ℝ) (N C : D → ℕ → ℝ) (t m : ℝ)
    (ht : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (N f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,S (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * N f n ^ 2)
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ)
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (one : ∀ x, P univ x = x) (zero : ∀ x, P ∅ x = 0)
    (pos : ∀ x, P (Iio 0) x = 0)
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (lap : ∀ x, (⟪x,S x⟫_ℂ).re = ∫ y, Real.exp (-y * t) ∂μ x) :
    closure (⋃ x, (μ x).support) ⊆ Ici m := by
  have bd := p4Q2PZ37BFN_dense X hd S τ N C t m tk hn hc h
  refine p4Q2PZ37BFN_gap S t m ht _ bd ?_
  intro z hz b hb
  obtain ⟨v,hv⟩ := p4Q2PZ37BFO_cut (fun x : H => x) P μ mass z b hz hb
  have idem (x : H) : P (Iio b) (P (Iio b) x) = P (Iio b) x := by
    rw [mul _ _ measurableSet_Iio measurableSet_Iio, inter_self]
  obtain ⟨x,hx,hfix⟩ := p4Q2PZ37BFO_unit _ idem v hv
  obtain ⟨prob,hi,hi'⟩ := p4Q2PZ37BFO_law P μ mass one zero pos mul t b ht x hx hfix
  exact ⟨x,hx,μ x,prob,hi,hi',lap x⟩

/-- A finite spatial average of centered OS vectors, with real weights
including the volume element and field normalization. -/
theorem p4Q2PZ37BFO_average {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) (w : ι → ℝ) (p : ι → H) (Ω : H) (T : H →L[ℝ] H)
    (center : ∀ i ∈ s, ⟪Ω,p i⟫_ℝ = 0) :
    let v := ∑ i ∈ s, w i • p i
    ⟪Ω,v⟫_ℝ = 0 ∧ ∀ j : ℕ, ⟪v,(T^j) v⟫_ℝ =
      ∑ i ∈ s, ∑ k ∈ s, w i * (w k * ⟪p i,(T^j) (p k)⟫_ℝ) := by
  dsimp only
  constructor
  · rw [inner_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [real_inner_smul_right, center i hi, mul_zero]
  · intro j
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, map_sum, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, real_inner_smul_right]

/-- Absolute control of the off-diagonal sum and a single time difference
suffice for uniform upper and propagated lower estimates. -/
theorem p4Q2PZ37BFO_variance (A : ℕ → ℝ) (D R a L b B : ℝ)
    (off : |A 0 - D| ≤ R) (lo : b ≤ D - R) (hi : D + R ≤ B)
    (loss : A 0 - A 1 ≤ (1 - Real.exp (-L*(2*a))) * A 0)
    (hp : ∀ j, 0 < A j) (ratio : ∀ j, A (j+1) / A j ≤ A (j+2) / A (j+1)) :
    (b ≤ A 0 ∧ A 0 ≤ B) ∧ ∀ k : ℕ, Real.exp (-L*(2*a*k)) * b ≤ A k := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp off
  have hb : b ≤ A 0 := by linarith
  have step : Real.exp (-L*(2*a)) * A 0 ≤ A 1 := by linarith
  exact ⟨⟨hb,by linarith⟩,p4Q2PZ37BFN_lower A a L b hb hp step ratio⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFO_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFO_unit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFO_law
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFO_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFO_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFO_variance
