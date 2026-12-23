import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLaplaceResolventDiagonalV5_PZ37BFV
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

theorem p4Q2PZ37BFW_slope {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (y : H) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    slope (fun a => T a y) u v =
      T (min u v) (slope (fun a => T a y) 0 |v-u|) := by
  have forward (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      slope (fun t => T t y) a b = T a (slope (fun t => T t y) 0 (b-a)) := by
    have hb := law a (b-a) ha (sub_nonneg.mpr hab) y
    rw [show a + (b-a) = b by ring] at hb
    have h0 := law a 0 ha le_rfl y
    rw [add_zero] at h0
    rw [slope_def_module,slope_def_module,sub_zero]
    change (((b-a)⁻¹ : ℝ) : ℂ) • (T b y - T a y) =
      T a ((((b-a)⁻¹ : ℝ) : ℂ) • (T (b-a) y - T 0 y))
    rw [map_smul,map_sub,← hb,← h0]
  rcases le_total u v with h|h
  · rw [min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    exact forward u v hu h
  · rw [min_eq_right h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),slope_comm]
    exact forward v u hv h

theorem p4Q2PZ37BFW_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    {ι : Type} {l : Filter ι} {a : ι → ℝ} {w : ι → H} {u : ℝ} {z : H}
    (hu : 0 ≤ u) (ha : Tendsto a l (𝓝[Ici 0] u)) (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun i => T (a i) (w i)) l (𝓝 (T u z)) := by
  have h : Tendsto (fun i => T (a i) z) l (𝓝 (T u z)) :=
    (sc z u hu).tendsto.comp ha
  have hd : Tendsto (fun i => T (a i) (w i) - T (a i) z) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hw)
    filter_upwards [ha.eventually self_mem_nhdsWithin] with i hi
    rw [← map_sub]
    exact contract _ hi _
  simpa only [sub_add_cancel,zero_add] using hd.add h

theorem p4Q2PZ37BFW_strong {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (y z : H) (der : HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0)
    (u : ℝ) (hu : 0 < u) : HasDerivAt (fun a => T a y) (-(T u z)) u := by
  have hv : ∀ᶠ v in 𝓝[≠] u, 0 < v :=
    (Ioi_mem_nhds hu : Ioi (0 : ℝ) ∈ 𝓝 u) |> mem_nhdsWithin_of_mem_nhds
  have hid : Tendsto (fun v : ℝ => v) (𝓝[≠] u) (𝓝 u) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm : Tendsto (fun v => min u v) (𝓝[≠] u) (𝓝[Ici 0] u) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa only [min_self] using (show Tendsto (fun _ : ℝ => u) (𝓝[≠] u) (𝓝 u) from tendsto_const_nhds).min hid,
      hv.mono fun _ h => le_min hu.le h.le⟩
  have ha : Tendsto (fun v => |v-u|) (𝓝[≠] u) (𝓝[Ici 0 \ {(0 : ℝ)}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [sub_self,abs_zero] using (hid.sub_const u).abs,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v h
    exact ⟨mem_Ici.mpr (abs_nonneg (v-u)),show |v-u| ≠ 0 from
      (abs_pos.mpr (sub_ne_zero.mpr (show v ≠ u from h))).ne'⟩
  have ht := p4Q2PZ37BFW_joint T contract sc hu.le hm
    ((hasDerivWithinAt_iff_tendsto_slope.mp der).comp ha)
  rw [hasDerivAt_iff_tendsto_slope,← map_neg]
  exact ht.congr' (hv.mono fun v h => (p4Q2PZ37BFW_slope T law y u v hu.le h.le).symm)

theorem p4Q2PZ37BFW_weak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (T : ℝ → H →L[ℂ] H) (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (origin : ∀ y z, (y,z) ∈ Q →
      HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0)
    (x y z : H) (hy : (y,z) ∈ Q) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v => (⟪x,T v y⟫_ℂ).re) (-(⟪x,T u z⟫_ℂ).re) u := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  let L : H →L[ℝ] ℝ := innerSL ℝ x
  have h := (show HasFDerivAt L L (T u y) from L.hasFDerivAt).comp_hasDerivAt u
    (p4Q2PZ37BFW_strong T law contract sc y z (origin y z hy) u hu)
  rw [map_neg] at h
  exact h

theorem p4Q2PZ37BFW_bounds {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0)) (x y : H) :
    ContinuousWithinAt (fun u => (⟪x,T u y⟫_ℂ).re) (Ici 0) 0 ∧
    ∀ u : ℝ, 0 < u → |(⟪x,T u y⟫_ℂ).re| ≤ ‖x‖ * ‖y‖ := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  let L : H →L[ℝ] ℝ := innerSL ℝ x
  refine ⟨L.continuous.continuousAt.comp_continuousWithinAt (sc y 0 (mem_Ici.mpr le_rfl)),?_⟩
  intro u hu
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (contract u hu.le y) (norm_nonneg x)))

theorem p4Q2PZ37BFW_complex {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (R : H →L[ℂ] H)
    (graph : ∀ x, (R x,x + (-1 : ℂ) • R x) ∈ Q)
    (T : ℝ → H →L[ℂ] H)
    (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (origin : ∀ y z, (y,z) ∈ Q →
      HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0)
    (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (pos : ∀ x, μ x (Iio 0) = 0)
    (lap : ∀ x, ∀ u : ℝ, 0 < u → (⟪x,T u x⟫_ℂ).re = ∫ s, Real.exp (-s * u) ∂μ x) (sym : Q ≤ Q.adjoint) (x : H) :
    ⟪x,R x⟫_ℂ = ((∫ s, (1+s)⁻¹ ∂μ x : ℝ) : ℂ) := by
  exact p4Q2PZ37BFV_complex Q R graph T init
    (fun a b => (p4Q2PZ37BFW_bounds T contract sc a b).1)
    (fun a b => ⟨_,(p4Q2PZ37BFW_bounds T contract sc a b).2⟩)
    (p4Q2PZ37BFW_weak Q T law contract sc origin) μ pos lap sym x

theorem p4Q2PZ37BFW_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (origin : ∀ y z, (y,z) ∈ Q →
      HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0)
    (lap : ∀ x, ∀ u : ℝ, 0 < u → (⟪x,T u x⟫_ℂ).re = ∫ s, Real.exp (-s * u) ∂μ x) :
    {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  exact p4Q2PZ37BFV_gap X dense T τ Ntest C t m ht0 tk hn hc h P μ mass one zero pos mul
    Q hcQ ha sa sigma R inv init
    (fun a b => (p4Q2PZ37BFW_bounds T contract sc a b).1)
    (fun a b => ⟨_,(p4Q2PZ37BFW_bounds T contract sc a b).2⟩)
    (p4Q2PZ37BFW_weak Q T law contract sc origin) lap

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFW_slope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFW_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFW_strong
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFW_weak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFW_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFW_complex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFW_gap
