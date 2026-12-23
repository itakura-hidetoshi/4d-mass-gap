import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralResolventMeshScalingV5_PZ37BFS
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

theorem p4Q2PZ37BFT_symmetric {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (sym : Q ≤ Q.adjoint)
    (R : H →L[ℂ] H) (graph : ∀ f, (R f,f + (-1 : ℂ) • R f) ∈ Q) :
    R.adjoint = R := by
  ext y
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := (Submodule.mem_adjoint_iff Q _).mp (sym (graph y)) _ _ (graph x)
  change ⟪x + (-1 : ℂ) • R x,R y⟫_ℂ - ⟪R x,y + (-1 : ℂ) • R y⟫_ℂ = 0 at h
  rw [neg_one_smul,neg_one_smul,← sub_eq_add_neg,← sub_eq_add_neg,
    inner_sub_left,inner_sub_right] at h
  have e := congrArg (fun z : ℂ => z + ⟪R x,R y⟫_ℂ) (sub_eq_zero.mp h).symm
  simpa only [sub_add_cancel] using e

theorem p4Q2PZ37BFT_reflection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : H →L[ℂ] H) (sa : E.adjoint = E) (sq : E * E = E) :
    (E + E - 1).adjoint = E + E - 1 ∧ (E + E - 1) * (E + E - 1) = 1 := by
  constructor
  · rw [map_sub,map_add,sa,← ContinuousLinearMap.star_eq_adjoint,star_one]
  · simp only [sub_mul,mul_sub,add_mul,mul_add,sq,mul_one,one_mul]
    abel

theorem p4Q2PZ37BFT_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H →L[ℂ] H) (sa : U.adjoint = U) (sq : U * U = 1) (x : H) :
    ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := ContinuousLinearMap.adjoint_inner_left U (U x) x
  rw [sa,← ContinuousLinearMap.mul_apply,sq,ContinuousLinearMap.one_apply] at h
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ),h]

theorem p4Q2PZ37BFT_invariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ)
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (A : Set ℝ) (ma : MeasurableSet A) (sa : (P A).adjoint = P A) (x : H) :
    μ ((P A + P A - 1) x) = μ x := by
  have sq : P A * P A = P A := by
    ext y
    simpa only [inter_self] using mul A A ma ma y
  obtain ⟨sym,inv⟩ := p4Q2PZ37BFT_reflection _ sa sq
  ext D md
  have comm : P D ((P A + P A - 1) x) = (P A + P A - 1) (P D x) := by
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,map_sub,map_add,mul D A md ma,mul A D ma md,inter_comm D A]
  rw [mass _ _ md,mass _ _ md,comm,p4Q2PZ37BFT_norm _ sym inv]

theorem p4Q2PZ37BFT_conjugate {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U R : H →L[ℂ] H) (sa : U.adjoint = U) (sq : U * U = 1) (rs : R.adjoint = R)
    (eq : ∀ x, (⟪U x,R (U x)⟫_ℂ).re = (⟪x,R x⟫_ℂ).re) :
    U * R = R * U := by
  have h : U * (R * U) = R := by
    refine p4Q2PZ37BFS_unique _ _ ?_ rs ?_
    · rw [← ContinuousLinearMap.star_eq_adjoint,star_mul,star_mul,
        ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,sa,rs,mul_assoc]
    · intro x
      have he := ContinuousLinearMap.adjoint_inner_left U (R (U x)) x
      rw [sa] at he
      change (⟪x,U (R (U x))⟫_ℂ).re = _
      rw [← he,eq]
  calc
    U * R = U * (U * (R * U)) := congrArg (fun V => U * V) h.symm
    _ = R * U := by rw [← mul_assoc,sq,one_mul]

theorem p4Q2PZ37BFT_commute {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ)
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (A : Set ℝ) (ma : MeasurableSet A) (sa : (P A).adjoint = P A)
    (R : H →L[ℂ] H) (rs : R.adjoint = R)
    (g : ContinuousMap ℝ ℝ) (diag : ∀ x, (⟪x,R x⟫_ℂ).re = ∫ s, g s ∂μ x) :
    P A * R = R * P A := by
  have sq : P A * P A = P A := by
    ext y
    simpa only [inter_self] using mul A A ma ma y
  obtain ⟨sym,inv⟩ := p4Q2PZ37BFT_reflection _ sa sq
  have h := p4Q2PZ37BFT_conjugate _ R sym inv rs (fun x => by
    rw [diag,diag,p4Q2PZ37BFT_invariant P μ mass mul A ma sa])
  rw [sub_mul,add_mul,one_mul,mul_sub,mul_add,mul_one] at h
  have e : P A * R + P A * R = R * P A + R * P A := by
    simpa only [sub_add_cancel] using congrArg (fun V => V + R) h
  rw [← two_smul ℂ,← two_smul ℂ] at e
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using
    congrArg (fun V : H →L[ℂ] H => (2 : ℂ)⁻¹ • V) e

theorem p4Q2PZ37BFT_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
    (B : ℕ → Set ℝ) (meas : ∀ i, MeasurableSet (B i))
    (disj : Pairwise (fun i j => Disjoint (B i) (B j))) (cover : (⋃ i, B i) = univ)
    (bd : ∀ i, ∃ l r, B i ⊆ Icc l r)
    (R : H →L[ℂ] H)
    (inv : ∀ f x : H, R f = x ↔ (x,f + (-1 : ℂ) • x) ∈ Q)
    (g : ContinuousMap ℝ ℝ) (weight : ∀ s : ℝ, 0 ≤ s → g s * (1+s) = 1)
    (diag : ∀ x, (⟪x,R x⟫_ℂ).re = ∫ s, g s ∂μ x) :
    {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  have rs := p4Q2PZ37BFT_symmetric Q ha.ge R (fun f => (inv f (R f)).mp rfl)
  exact p4Q2PZ37BFS_gap X dense S τ Ntest C t m ht0 tk hn hc h P μ mass one zero pos mul lap
    Q hcQ ha sa sigma B meas disj cover bd R rs inv
    (fun i => p4Q2PZ37BFT_commute P μ mass mul (B i) (meas i) (sa _ (meas i)) R rs g diag)
    g weight diag

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFT_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFT_reflection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFT_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFT_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFT_conjugate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFT_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFT_gap
