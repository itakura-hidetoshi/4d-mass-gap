import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralReflectionResolventSymmetryV5_PZ37BFT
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

theorem p4Q2PZ37BFU_meas (n : ℕ) :
    MeasurableSet ((fun s : ℝ => |s|) ⁻¹' Ico (n : ℝ) ((n : ℝ) + 1)) := by
  exact measurableSet_Ico.preimage (by fun_prop)

theorem p4Q2PZ37BFU_disjoint :
    Pairwise (fun i j : ℕ => Disjoint
      ((fun s : ℝ => |s|) ⁻¹' Ico (i : ℝ) ((i : ℝ) + 1))
      ((fun s : ℝ => |s|) ⁻¹' Ico (j : ℝ) ((j : ℝ) + 1))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro s hi hj
  have ei : ⌊|s|⌋₊ = i := (Nat.floor_eq_iff (abs_nonneg s)).mpr hi
  have ej : ⌊|s|⌋₊ = j := (Nat.floor_eq_iff (abs_nonneg s)).mpr hj
  exact hij (ei.symm.trans ej)

theorem p4Q2PZ37BFU_cover :
    (⋃ n : ℕ, (fun s : ℝ => |s|) ⁻¹' Ico (n : ℝ) ((n : ℝ) + 1)) = univ := by
  apply Set.eq_univ_of_forall
  intro s
  exact mem_iUnion.mpr ⟨⌊|s|⌋₊,Nat.floor_le (abs_nonneg s),Nat.lt_floor_add_one _⟩

theorem p4Q2PZ37BFU_bounded (n : ℕ) :
    (fun s : ℝ => |s|) ⁻¹' Ico (n : ℝ) ((n : ℝ) + 1) ⊆
      Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
  intro s hs
  have h : |s| < (n : ℝ) + 1 := hs.2
  exact abs_le.mp h.le

theorem p4Q2PZ37BFU_weight :
    ∃ g : ContinuousMap ℝ ℝ, (∀ s : ℝ, g s = (1 + max s 0)⁻¹) ∧
      ∀ s : ℝ, 0 ≤ s → g s * (1+s) = 1 := by
  have hn (s : ℝ) : 1 + max s 0 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (le_max_right s 0)).ne'
  refine ⟨⟨fun s => (1 + max s 0)⁻¹,
    (show Continuous (fun s : ℝ => 1 + max s 0) by fun_prop).inv₀ hn⟩,fun _ => rfl,?_⟩
  intro s hs
  change (1 + max s 0)⁻¹ * (1+s) = 1
  rw [max_eq_left hs,inv_mul_cancel₀ (by positivity)]

theorem p4Q2PZ37BFU_integral (ν : Measure ℝ) (pos : ν (Iio 0) = 0)
    (g : ContinuousMap ℝ ℝ) (weight : ∀ s : ℝ, 0 ≤ s → g s * (1+s) = 1) :
    (∫ s, g s ∂ν) = ∫ s, (1+s)⁻¹ ∂ν := by
  have h : ∀ᵐ s ∂ν, 0 ≤ s := by
    rw [ae_iff]
    simpa only [not_le,Iio_def] using pos
  apply integral_congr_ae
  filter_upwards [h] with s hs
  have e := congrArg (fun z : ℝ => z * (1+s)⁻¹) (weight s hs)
  simpa only [mul_assoc,mul_inv_cancel₀ (show 1+s ≠ 0 by positivity),mul_one,one_mul] using e

theorem p4Q2PZ37BFU_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (dense : DenseRange X)
    (S : H →L[ℂ] H) (τ : ℕ → ℝ) (Ntest C : D → ℕ → ℝ) (t m : ℝ)
    (ht0 : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (Ntest f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,S (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * Ntest f n ^ 2)
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (one : ∀ x, P univ x = x) (zero : ∀ x, P ∅ x = 0)
    (pos : ∀ x, P (Iio 0) x = 0)
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (lap : ∀ x, (⟪x,S x⟫_ℂ).re = ∫ y, Real.exp (-y * t) ∂μ x)
    (Q : Submodule ℂ (H × H)) (hcQ : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q)
    (sa : ∀ A, MeasurableSet A → (P A).adjoint = P A)
    (sigma : ∀ {ι : Type} [Countable ι] (U : ι → Set ℝ), (∀ i, MeasurableSet (U i)) →
      Pairwise (fun i j => Disjoint (U i) (U j)) → ∀ x, HasSum (fun i => P (U i) x) (P (⋃ i, U i) x))
    (R : H →L[ℂ] H)
    (inv : ∀ f x : H, R f = x ↔ (x,f + (-1 : ℂ) • x) ∈ Q)
    (diag : ∀ x, (⟪x,R x⟫_ℂ).re = ∫ s, (1+s)⁻¹ ∂μ x) :
    {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  obtain ⟨g,_formula,weight⟩ := p4Q2PZ37BFU_weight
  refine p4Q2PZ37BFT_gap X dense S τ Ntest C t m ht0 tk hn hc h P μ mass one zero pos mul lap
    Q hcQ ha sa sigma (fun n : ℕ => (fun s : ℝ => |s|) ⁻¹' Ico (n : ℝ) ((n : ℝ) + 1))
    p4Q2PZ37BFU_meas p4Q2PZ37BFU_disjoint p4Q2PZ37BFU_cover
    (fun n => ⟨_,_,p4Q2PZ37BFU_bounded n⟩) R inv g weight ?_
  intro x
  have nonneg : μ x (Iio 0) = 0 := by
    rw [mass _ _ measurableSet_Iio,pos]
    simp
  exact (diag x).trans (p4Q2PZ37BFU_integral (μ x) nonneg g weight).symm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFU_meas
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFU_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFU_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFU_bounded
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFU_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFU_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFU_gap
