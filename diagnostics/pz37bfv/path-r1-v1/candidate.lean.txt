import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCanonicalBandsResolventWeightV5_PZ37BFU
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

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000

theorem p4Q2PZ37BFV_kernel (s : ℝ) (hs : 0 ≤ s) :
    (∫ u : ℝ in Ioi 0, Real.exp (-u) * Real.exp (-s * u)) = (1+s)⁻¹ := by
  have h : -(1+s) < 0 := by linarith
  have eq (u : ℝ) : Real.exp (-u) * Real.exp (-s * u) = Real.exp (-(1+s)*u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [eq,integral_exp_mul_Ioi h,mul_zero,Real.exp_zero]
  rw [neg_div_neg_eq,one_div]

theorem p4Q2PZ37BFV_swap (ν : Measure ℝ) [IsFiniteMeasure ν] (pos : ν (Iio 0) = 0) :
    (∫ u : ℝ in Ioi 0, Real.exp (-u) * ∫ s, Real.exp (-s*u) ∂ν) =
      ∫ s, (1+s)⁻¹ ∂ν := by
  have hn : ∀ᵐ s ∂ν, 0 ≤ s := by
    rw [ae_iff]
    simpa only [not_le,Iio_def] using pos
  let ρ : Measure ℝ := volume.restrict (Ioi 0)
  have ht : ∀ᵐ u ∂ρ, 0 < u := ae_restrict_mem measurableSet_Ioi
  have hpair : ∀ᵐ z ∂ρ.prod ν, 0 < z.1 ∧ 0 ≤ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (μ := ρ) (ν := ν) (p := fun z => 0 < z.1 ∧ 0 ≤ z.2)
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_const measurable_snd))).mpr
    filter_upwards [ht] with u hu
    filter_upwards [hn] with s hs
    exact ⟨hu,hs⟩
  have hi : Integrable (fun u : ℝ => Real.exp (-u)) ρ := integrableOn_exp_neg_Ioi 0
  have h : Integrable (fun z : ℝ × ℝ => Real.exp (-z.1) * Real.exp (-z.2*z.1)) (ρ.prod ν) := by
    refine (hi.comp_fst ν).mono' (by fun_prop) ?_
    filter_upwards [hpair] with z hz
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.2) hz.1.le))
  simp_rw [← integral_const_mul]
  refine (integral_integral_swap (μ := ρ) (ν := ν)
    (f := fun u s : ℝ => Real.exp (-u) * Real.exp (-s*u)) h).trans ?_
  apply integral_congr_ae
  filter_upwards [hn] with s hs
  exact p4Q2PZ37BFV_kernel s hs

theorem p4Q2PZ37BFV_decay (F : ℝ → ℝ) (bd : ∃ M : ℝ, ∀ u : ℝ, 0 < u → |F u| ≤ M) :
    Tendsto (fun u => -(Real.exp (-u) * F u)) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := bd
  have lim : Tendsto (fun u : ℝ => Real.exp (-u) * M) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const M
  have h : ∀ᶠ u in atTop, |-(Real.exp (-u) * F u)| ≤ Real.exp (-u) * M := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [abs_neg,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hM u hu) (Real.exp_pos _).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using lim.neg) lim
    (h.mono fun _ hu => (abs_le.mp hu).1) (h.mono fun _ hu => (abs_le.mp hu).2)

theorem p4Q2PZ37BFV_primitive (F C : ℝ → ℝ)
    (cont : ContinuousWithinAt F (Ici 0) 0)
    (bd : ∃ M : ℝ, ∀ u : ℝ, 0 < u → |F u| ≤ M)
    (der : ∀ u, 0 < u → HasDerivAt F (F u - C u) u)
    (pos : ∀ u, 0 < u → 0 ≤ C u) :
    (∫ u : ℝ in Ioi 0, Real.exp (-u) * C u) = F 0 := by
  have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun v => -(Real.exp (-v) * F v)) (Real.exp (-u) * C u) u := by
    have he : HasDerivAt (fun v : ℝ => Real.exp (-v)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id' u).neg.exp
    convert (he.mul (der u hu)).neg using 1
    ring
  have hc : ContinuousWithinAt (fun v => -(Real.exp (-v) * F v)) (Ici 0) 0 :=
    (((continuous_id.neg.rexp).continuousWithinAt).mul cont).neg
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hc hd
    (fun u hu => mul_nonneg (Real.exp_pos _).le (pos u hu)) (p4Q2PZ37BFV_decay F bd)
  simpa only [neg_zero,Real.exp_zero,one_mul,zero_sub,neg_neg] using h

theorem p4Q2PZ37BFV_diag {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (R : H →L[ℂ] H)
    (graph : ∀ x, (R x,x + (-1 : ℂ) • R x) ∈ Q)
    (T : ℝ → H →L[ℂ] H)
    (init : ∀ x, T 0 x = x)
    (cont : ∀ x y, ContinuousWithinAt (fun u => (⟪x,T u y⟫_ℂ).re) (Ici 0) 0)
    (bd : ∀ x y, ∃ M : ℝ, ∀ u : ℝ, 0 < u → |(⟪x,T u y⟫_ℂ).re| ≤ M)
    (gen : ∀ x y z, (y,z) ∈ Q → ∀ u : ℝ, 0 < u →
      HasDerivAt (fun v => (⟪x,T v y⟫_ℂ).re) (-(⟪x,T u z⟫_ℂ).re) u)
    (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (pos : ∀ x, μ x (Iio 0) = 0)
    (lap : ∀ x, ∀ u : ℝ, 0 < u → (⟪x,T u x⟫_ℂ).re = ∫ s, Real.exp (-s * u) ∂μ x) (x : H) :
    (⟪x,R x⟫_ℂ).re = ∫ s, (1+s)⁻¹ ∂μ x := by
  let F := fun u => (⟪x,T u (R x)⟫_ℂ).re
  let C := fun u => (⟪x,T u x⟫_ℂ).re
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt F (F u - C u) u := by
    have h := gen x _ _ (graph x) u hu
    rw [neg_one_smul,← sub_eq_add_neg,map_sub,inner_sub_right,Complex.sub_re,neg_sub] at h
    exact h
  have hp (u : ℝ) (hu : 0 < u) : 0 ≤ C u := by
    unfold C
    rw [lap x u hu]
    exact integral_nonneg fun _ => (Real.exp_pos _).le
  have e := p4Q2PZ37BFV_primitive F C (cont x (R x)) (bd x (R x)) hd hp
  have h0 : F 0 = (⟪x,R x⟫_ℂ).re := by unfold F; rw [init]
  rw [← h0,← e,← p4Q2PZ37BFV_swap (μ x) (pos x)]
  apply integral_congr_ae
  have ht : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 < u := ae_restrict_mem measurableSet_Ioi
  filter_upwards [ht] with u hu
  exact congrArg (fun z : ℝ => Real.exp (-u) * z) (lap x u hu)

theorem p4Q2PZ37BFV_complex {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (R : H →L[ℂ] H)
    (graph : ∀ x, (R x,x + (-1 : ℂ) • R x) ∈ Q)
    (T : ℝ → H →L[ℂ] H)
    (init : ∀ x, T 0 x = x)
    (cont : ∀ x y, ContinuousWithinAt (fun u => (⟪x,T u y⟫_ℂ).re) (Ici 0) 0)
    (bd : ∀ x y, ∃ M : ℝ, ∀ u : ℝ, 0 < u → |(⟪x,T u y⟫_ℂ).re| ≤ M)
    (gen : ∀ x y z, (y,z) ∈ Q → ∀ u : ℝ, 0 < u →
      HasDerivAt (fun v => (⟪x,T v y⟫_ℂ).re) (-(⟪x,T u z⟫_ℂ).re) u)
    (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (pos : ∀ x, μ x (Iio 0) = 0)
    (lap : ∀ x, ∀ u : ℝ, 0 < u → (⟪x,T u x⟫_ℂ).re = ∫ s, Real.exp (-s * u) ∂μ x) (sym : Q ≤ Q.adjoint) (x : H) :
    ⟪x,R x⟫_ℂ = ((∫ s, (1+s)⁻¹ ∂μ x : ℝ) : ℂ) := by
  have rs := p4Q2PZ37BFT_symmetric Q sym R graph
  have h := ContinuousLinearMap.adjoint_inner_left R x x
  rw [rs] at h
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact p4Q2PZ37BFV_diag Q R graph T init cont bd gen μ pos lap x
  · have hi := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (R x) x)
    rw [h] at hi
    rw [Complex.ofReal_im]
    change (starRingEnd ℂ (⟪x,R x⟫_ℂ)).im = _ at hi
    rw [Complex.conj_im] at hi
    linarith

theorem p4Q2PZ37BFV_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (dense : DenseRange X)
    (T : ℝ → H →L[ℂ] H) (τ : ℕ → ℝ) (Ntest C : D → ℕ → ℝ) (t m : ℝ)
    (ht0 : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (Ntest f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,T t (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * Ntest f n ^ 2)
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (one : ∀ x, P univ x = x) (zero : ∀ x, P ∅ x = 0)
    (pos : ∀ x, P (Iio 0) x = 0)
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (Q : Submodule ℂ (H × H)) (hcQ : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q)
    (sa : ∀ A, MeasurableSet A → (P A).adjoint = P A)
    (sigma : ∀ {ι : Type} [Countable ι] (U : ι → Set ℝ), (∀ i, MeasurableSet (U i)) →
      Pairwise (fun i j => Disjoint (U i) (U j)) → ∀ x, HasSum (fun i => P (U i) x) (P (⋃ i, U i) x))
    (R : H →L[ℂ] H)
    (inv : ∀ f x : H, R f = x ↔ (x,f + (-1 : ℂ) • x) ∈ Q)
    (init : ∀ x, T 0 x = x)
    (cont : ∀ x y, ContinuousWithinAt (fun u => (⟪x,T u y⟫_ℂ).re) (Ici 0) 0)
    (bd : ∀ x y, ∃ M : ℝ, ∀ u : ℝ, 0 < u → |(⟪x,T u y⟫_ℂ).re| ≤ M)
    (gen : ∀ x y z, (y,z) ∈ Q → ∀ u : ℝ, 0 < u →
      HasDerivAt (fun v => (⟪x,T v y⟫_ℂ).re) (-(⟪x,T u z⟫_ℂ).re) u)
    (lap : ∀ x, ∀ u : ℝ, 0 < u → (⟪x,T u x⟫_ℂ).re = ∫ s, Real.exp (-s * u) ∂μ x) :
    {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  refine p4Q2PZ37BFU_gap X dense (T t) τ Ntest C t m ht0 tk hn hc h P μ mass one zero pos mul
    (fun x => lap x t ht0) Q hcQ ha sa sigma R inv ?_
  have nn (x : H) : μ x (Iio 0) = 0 := by
    rw [mass _ _ measurableSet_Iio,pos]
    simp
  exact p4Q2PZ37BFV_diag Q R (fun x => (inv x (R x)).mp rfl) T init cont bd gen μ nn lap

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFV_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFV_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFV_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFV_primitive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFV_diag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFV_complex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFV_gap
