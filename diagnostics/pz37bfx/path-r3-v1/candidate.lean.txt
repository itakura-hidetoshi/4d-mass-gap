import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralContractionSemigroupGeneratorV5_PZ37BFW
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

theorem p4Q2PZ37BFX_integrable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0)) (x : H) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) • T u x) (Ioi 0) ∧
    ‖∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x‖ ≤ ‖x‖ := by
  have hc : ContinuousOn (fun u : ℝ => Real.exp (-u) • T u x) (Ioi 0) :=
    continuous_id.neg.rexp.continuousOn.smul ((sc x).mono Ioi_subset_Ici_self)
  have hi := (integrableOn_exp_neg_Ioi 0).integrable.mul_const ‖x‖
  have h : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)),
      ‖Real.exp (-u) • T u x‖ ≤ Real.exp (-u) * ‖x‖ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi)] with u hu
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (contract u (le_of_lt hu) x) (Real.exp_pos _).le
  refine ⟨hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi) h,?_⟩
  exact (norm_integral_le_of_norm_le hi h).trans_eq (by
    rw [integral_mul_const,integral_exp_neg_Ioi_zero,one_mul])

theorem p4Q2PZ37BFX_construct {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0)) :
    ∃ R : H →L[ℂ] H, ‖R‖ ≤ 1 ∧ ∀ x, R x = ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x := by
  letI : IsScalarTower ℝ ℂ H := ⟨fun r c x => by
    rw [Complex.real_smul]
    exact mul_smul (r : ℂ) c x⟩
  have hi := fun x => (p4Q2PZ37BFX_integrable T contract sc x).1
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x
      map_add' := fun x y => by
        simp only [map_add,smul_add]
        exact integral_add (hi x) (hi y)
      map_smul' := fun c x => by
        change (∫ u : ℝ in Ioi 0, Real.exp (-u) • T u (c • x)) =
          c • ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x
        rw [← integral_smul]
        apply integral_congr_ae
        exact Eventually.of_forall fun u => by
          change Real.exp (-u) • T u (c • x) = c • Real.exp (-u) • T u x
          rw [map_smul,smul_comm] }
  have hb (x : H) : ‖L x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact (p4Q2PZ37BFX_integrable T contract sc x).2
  exact ⟨L.mkContinuous 1 hb,ContinuousLinearMap.opNorm_le_bound _ zero_le_one hb,fun _ => rfl⟩

theorem p4Q2PZ37BFX_left {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (R : H →L[ℂ] H) (rep : ∀ x, R x = ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x)
    (y z : H) (der : HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0) :
    R (y+z) = y := by
  let F := fun u : ℝ => -(Real.exp (-u) • T u y)
  have hc : ContinuousWithinAt F (Ici 0) 0 :=
    (continuous_id.neg.rexp.continuousWithinAt.smul (sc y 0 (mem_Ici.mpr le_rfl))).neg
  have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
      HasDerivAt F (Real.exp (-u) • T u (y+z)) u := by
    have he : HasDerivAt (fun v : ℝ => Real.exp (-v)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id' u).neg.exp
    have h := (he.smul (p4Q2PZ37BFW_strong T law contract sc y z der u hu)).neg
    simpa only [F,map_add,smul_add,mul_neg_one,neg_smul,smul_neg,neg_add,neg_neg,add_comm] using h
  have ht : Tendsto F atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have lim : Tendsto (fun u : ℝ => Real.exp (-u) * ‖y‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def,zero_mul] using
        (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const ‖y‖
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    unfold F
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (contract u hu y) (Real.exp_pos _).le
  rw [rep]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd
    (p4Q2PZ37BFX_integrable T contract sc (y+z)).1 ht
  simpa only [F,init,neg_zero,Real.exp_zero,one_smul,zero_sub,neg_neg] using h

theorem p4Q2PZ37BFX_shift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (R : H →L[ℂ] H) (rep : ∀ x, R x = ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x) (f : H) (h : ℝ) (hh : 0 ≤ h) :
    T h (R f) = Real.exp h • (R f - ∫ u in (0 : ℝ)..h, Real.exp (-u) • T u f) := by
  letI : IsScalarTower ℝ ℂ H := ⟨fun r c x => by
    rw [Complex.real_smul]
    exact mul_smul (r : ℂ) c x⟩
  let F := fun u : ℝ => Real.exp (-u) • T u f
  have hi : IntegrableOn F (Ioi 0) := (p4Q2PZ37BFX_integrable T contract sc f).1
  have he : (fun u => F (h+u)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun u => Real.exp (-h) • T h (F u)) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioi (0 : ℝ)) from measurableSet_Ioi)] with u hu
    unfold F
    rw [neg_add,Real.exp_add,law h u hh (le_of_lt hu),mul_smul]
    congr 1
    change (((Real.exp (-u)) : ℂ) • T h (T u f)) = T h ((Real.exp (-u) : ℂ) • T u f)
    rw [map_smul]
  have hj : IntegrableOn (fun u => F (h+u)) (Ioi 0) :=
    ((Real.exp (-h) • T h).integrable_comp hi.integrable).congr (Filter.EventuallyEq.symm he)
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hj (tendsto_id : Tendsto (fun u : ℝ => u) atTop atTop)
  have hlim' := intervalIntegral_tendsto_integral_Ioi h (hi.mono_set (Ioi_subset_Ioi hh))
    (tendsto_atTop_mono (fun u : ℝ => le_add_of_nonneg_left hh) tendsto_id : Tendsto (fun u : ℝ => h+u) atTop atTop)
  simp only [intervalIntegral.integral_comp_add_left,add_zero] at hlim
  have eq := tendsto_nhds_unique hlim hlim'
  rw [integral_congr_ae he,integral_smul,ContinuousLinearMap.integral_comp_comm _ hi.integrable] at eq
  rw [rep]
  change T h (∫ u in Ioi (0 : ℝ), F u) =
    Real.exp h • ((∫ u in Ioi (0 : ℝ), F u) - ∫ u in (0 : ℝ)..h, F u)
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hh,sub_sub_cancel,← eq,← mul_smul,
    ← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem p4Q2PZ37BFX_inverse {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (R : H →L[ℂ] H) (rep : ∀ x, R x = ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x) (f x : H) :
    R f = x ↔ HasDerivWithinAt (fun a => T a x) (x-f) (Ici 0) 0 := by
  constructor
  · rintro rfl
    let G := fun u : ℝ => Real.exp (-u) • T (max u 0) f
    have hc : Continuous G := continuous_id.neg.rexp.smul
      ((sc f).comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u 0))
    have hd := (hc.integral_hasStrictDerivAt 0 0).hasDerivAt
    have g0 : G 0 = f := by simp [G,init]
    rw [g0] at hd
    have hp : HasDerivAt (fun h => Real.exp h • (R f - ∫ u in (0 : ℝ)..h, G u)) (R f - f) 0 := by
      have h := (Real.hasDerivAt_exp 0).smul ((hasDerivAt_const (0 : ℝ) (R f)).sub hd)
      simp only [Pi.sub_apply,Real.exp_zero,one_smul,intervalIntegral.integral_same,
        sub_zero,zero_sub] at h
      simpa only [sub_eq_add_neg,add_comm] using h
    apply hp.hasDerivWithinAt.congr
    · intro h hh
      rw [p4Q2PZ37BFX_shift T law contract sc R rep f h hh]
      have e : (∫ u in (0 : ℝ)..h, G u) = ∫ u in (0 : ℝ)..h, Real.exp (-u) • T u f := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le hh] at hu
        unfold G
        rw [max_eq_left hu.1]
      rw [e]
    · simp [init]
  · intro hd
    have h := p4Q2PZ37BFX_left T init law contract sc R rep x (f-x) (by rw [neg_sub]; exact hd)
    rwa [show x + (f - x) = f by abel] at h

theorem p4Q2PZ37BFX_graph {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (R : H →L[ℂ] H) (rep : ∀ x, R x = ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x)
    (Q : Submodule ℂ (H × H)) (ha : Q.adjoint = Q)
    (origin : ∀ y z, (y,z) ∈ Q →
      HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0) (f x : H) :
    R f = x ↔ (x,f + (-1 : ℂ) • x) ∈ Q := by
  have left (y z : H) (h : (y,z) ∈ Q) : R (y+z) = y :=
    p4Q2PZ37BFX_left T init law contract sc R rep y z (origin y z h)
  have adj : (R.adjoint f,f - R.adjoint f) ∈ Q := by
    rw [← ha,Submodule.mem_adjoint_iff]
    intro y z h
    have e := ContinuousLinearMap.adjoint_inner_right R (y+z) f
    rw [left y z h,inner_add_left] at e
    change ⟪z,R.adjoint f⟫_ℂ - ⟪y,f - R.adjoint f⟫_ℂ = 0
    rw [inner_sub_right,← e]
    abel
  have e := left _ _ adj
  rw [show R.adjoint f + (f - R.adjoint f) = f by abel] at e
  rw [neg_one_smul,← sub_eq_add_neg]
  constructor
  · intro h
    rw [← h,e]
    exact adj
  · intro h
    simpa only [show x + (f - x) = f by abel] using left _ _ h

theorem p4Q2PZ37BFX_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
    (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (origin : ∀ y z, (y,z) ∈ Q →
      HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0)
    (lap : ∀ x, ∀ u : ℝ, 0 < u → (⟪x,T u x⟫_ℂ).re = ∫ s, Real.exp (-s * u) ∂μ x) :
    {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  obtain ⟨R,_bound,rep⟩ := p4Q2PZ37BFX_construct T contract sc
  exact p4Q2PZ37BFW_gap X dense T τ Ntest C t m ht0 tk hn hc h P μ mass one zero pos mul
    Q hcQ ha sa sigma R (p4Q2PZ37BFX_graph T init law contract sc R rep Q ha origin)
    init law contract sc origin lap

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFX_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFX_construct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFX_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFX_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFX_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFX_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFX_gap
