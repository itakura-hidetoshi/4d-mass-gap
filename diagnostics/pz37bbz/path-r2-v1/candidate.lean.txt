import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonRegularProbabilityWeakLimitV5_PZ37BBY
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bbzProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball


local notation "Obs" => C(Cfg, ℝ)

local notation "Test" => CompactlySupportedContinuousMap Cfg ℝ

local notation "R" => p4Q2PZ37AZF_refresh
local notation "K" => p4Q2PZ37AYY_singleKernel
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Mask" => (fun D : Finset IE => fun A : Cfg => Patch D A (fun _ => 1))
local notation "Ext" => (fun D : Finset IE => MeasurableSpace.comap (Mask D) (inferInstance : MeasurableSpace Cfg))
local instance bbzMarkov (beta : ℝ) (D : Finset IE) :
    IsMarkovKernel (K beta D) := p4Q2PZ37AYY_single_markov beta D

theorem p4Q2PZ37BBZ_integrate (beta : ℝ) (D : Finset IE) (μ : Measure Cfg)
    [IsProbabilityMeasure μ] (f : Cfg → ℝ) (hf : Integrable f (K beta D ∘ₘ μ)) :
    Integrable (R beta D f) μ ∧
    (∫ U, f U ∂(K beta D ∘ₘ μ)) = ∫ A, R beta D f A ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  exact ⟨hf.integral_comp, Kernel.integral_comp hf⟩

theorem p4Q2PZ37BBZ_invariant (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) :
    K beta D ∘ₘ μ = μ ↔ ∀ f : Obs, (∫ A, R beta D f A ∂μ) = ∫ U, f U ∂μ := by
  have hi (f : Obs) := (p4Q2PZ37BBZ_integrate beta D μ f
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2
  constructor
  · intro h f
    exact (hi f).symm.trans (by rw [h])
  · intro h
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    exact (hi f.toContinuousMap).trans (h f.toContinuousMap)

theorem p4Q2PZ37BBZ_limit (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ μ : Measure Cfg, μ.Regular ∧ IsProbabilityMeasure μ ∧
      (∀ D : Finset IE, K beta D ∘ₘ μ = μ) ∧
      ∀ (f : Obs) (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ F : Finset IE, ∀ᶠ n in atTop, F ⊆ S n) →
      Tendsto (fun n => ∫ U, f U ∂Single beta (S n) (A n)) atTop
        (𝓝 (∫ U, f U ∂μ)) := by
  obtain ⟨μ,_,hr,hp,_,_,_,_,ht⟩ := p4Q2PZ37BBY_state beta hb
  letI : IsProbabilityMeasure μ := hp
  refine ⟨μ,hr,hp,?_,ht⟩
  intro D
  apply (p4Q2PZ37BBZ_invariant beta μ D).mpr
  intro f
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  let g : Obs := ⟨R beta D f,p4Q2PZ37AZF_refresh_cont beta D f f.continuous⟩
  apply tendsto_nhds_unique (ht g S A hs)
  apply (ht f S A hs).congr'
  filter_upwards [hs D] with n hn
  exact (p4Q2PZ37AZF_refresh_invariance beta D (S n) hn (A n) f f.continuous).symm

theorem p4Q2PZ37BBZ_exterior (beta : ℝ) (D : Finset IE) :
    Ext D ≤ (inferInstance : MeasurableSpace Cfg) ∧
    Measurable[Ext D] (Single beta D) := by
  have hc : Continuous (fun A : Cfg => (A, fun _ : D => (1 : G))) :=
    continuous_id.prodMk continuous_const
  have hm : Continuous (Mask D) := (p4Q2PZ37AYF_patch_cont D).comp hc
  have he : Single beta D = Single beta D ∘ Mask D := by
    funext A
    change Single beta D A = Single beta D (Mask D A)
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let g := f.toContinuousMap
    change (∫ U, g U ∂Single beta D A) = ∫ U, g U ∂Single beta D (Mask D A)
    rw [p4Q2PZ37AYY_single_expectation beta D A g g.continuous,
      p4Q2PZ37AYY_single_expectation beta D (Mask D A) g g.continuous]
    exact (p4Q2PZ37AYY_conditional_patch beta D A g (fun _ => 1)).symm
  refine ⟨hm.measurable.comap_le,?_⟩
  rw [he]
  exact (p4Q2PZ37AYY_single_measurable beta D).comp (Measurable.of_comap_le le_rfl)

theorem p4Q2PZ37BBZ_proper (beta : ℝ) (D : Finset IE) (f : Cfg → ℝ)
    (hf : Measurable f) (s : Set Cfg) (hs : MeasurableSet[Ext D] s) :
    R beta D (s.indicator f) = s.indicator (R beta D f) := by
  have h := (p4Q2PZ37BBZ_exterior beta D).1 s hs
  funext A
  have hp : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have he (x : D → G) : Patch D A x ∈ s ↔ A ∈ s := by
    obtain ⟨t,_,rfl⟩ := hs
    change Mask D (Patch D A x) ∈ t ↔ Mask D A ∈ t
    exact iff_of_eq (congrArg (fun B => B ∈ t) (p4Q2PZ37AYY_patch_absorb D A x (fun _ => 1)))
  unfold p4Q2PZ37AZF_refresh p4Q2PZ37AYY_single
  rw [integral_map_of_stronglyMeasurable hp.measurable (hf.indicator h).stronglyMeasurable]
  by_cases ha : A ∈ s
  · rw [Set.indicator_of_mem ha, integral_map_of_stronglyMeasurable hp.measurable hf.stronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => Set.indicator_of_mem ((he x).mpr ha) f)
  · rw [Set.indicator_of_notMem ha]
    have hz (x : D → G) : s.indicator f (Patch D A x) = 0 :=
      Set.indicator_of_notMem (mt (he x).mp ha) f
    simp only [hz, integral_zero]

theorem p4Q2PZ37BBZ_dlr (beta : ℝ) (D : Finset IE) (μ : Measure Cfg)
    [IsProbabilityMeasure μ] (hi : K beta D ∘ₘ μ = μ)
    (f : Cfg → ℝ) (hf : Measurable f) (hfi : Integrable f μ) :
    R beta D f =ᵐ[μ] μ[f | Ext D] := by
  obtain ⟨hle,hk⟩ := p4Q2PZ37BBZ_exterior beta D
  let k : Kernel (Measure Cfg) Cfg :=
    { toFun := id, measurable' := measurable_id }
  have hm : StronglyMeasurable[Ext D] (R beta D f) :=
    (hf.stronglyMeasurable.integral_kernel (κ := k)).comp_measurable hk
  have hg := (p4Q2PZ37BBZ_integrate beta D μ f (by rw [hi]; exact hfi)).1
  apply ae_eq_condExp_of_forall_setIntegral_eq hle hfi (fun _ _ _ => hg.integrableOn) _ hm.aestronglyMeasurable
  intro s hs _
  have he := (p4Q2PZ37BBZ_integrate beta D μ (s.indicator f)
    (by rw [hi]; exact hfi.indicator (hle s hs))).2
  rw [hi, p4Q2PZ37BBZ_proper beta D f hf s hs, integral_indicator (hle s hs),
    integral_indicator (hle s hs)] at he
  exact he.symm

theorem p4Q2PZ37BBZ_unique (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ μ : Measure Cfg, μ.Regular ∧ IsProbabilityMeasure μ ∧
      (∀ D : Finset IE, K beta D ∘ₘ μ = μ) ∧
      (∀ (D : Finset IE) (f : Cfg → ℝ), Measurable f → Integrable f μ →
        R beta D f =ᵐ[μ] μ[f | Ext D]) ∧
      ∀ ν : Measure Cfg, IsProbabilityMeasure ν →
        (∀ (D : Finset IE) (f : Obs), R beta D f =ᵐ[ν] ν[(fun U => f U) | Ext D]) →
        ν = μ := by
  obtain ⟨μ,hr,hp,hi,ht⟩ := p4Q2PZ37BBZ_limit beta hb
  letI : IsProbabilityMeasure μ := hp
  refine ⟨μ,hr,hp,hi,fun D => p4Q2PZ37BBZ_dlr beta D μ (hi D),?_⟩
  intro ν hn hd
  letI : IsProbabilityMeasure ν := hn
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f : Obs := g.toContinuousMap
  let F : ℕ → Cfg → ℝ := fun n => R beta (S n) f
  have he (n : ℕ) : (∫ A, F n A ∂ν) = ∫ U, f U ∂ν :=
    (integral_congr_ae (hd (S n) f)).trans (integral_condExp (p4Q2PZ37BBZ_exterior beta (S n)).1)
  have hl : Tendsto (fun n => ∫ A, F n A ∂ν) atTop (𝓝 (∫ U, f U ∂μ)) := by
    have t := tendsto_integral_of_dominated_convergence (μ := ν) (F := F)
      (f := fun _ => ∫ U, f U ∂μ) (fun _ => ‖f‖)
      (fun n => (p4Q2PZ37AZF_refresh_cont beta (S n) f f.continuous).aestronglyMeasurable)
      (integrable_const ‖f‖)
      (fun n => Eventually.of_forall fun A => by
        rw [Real.norm_eq_abs]
        exact p4Q2PZ37BBX_bound (Single beta (S n) A) f)
      (Eventually.of_forall fun A => ht f S (fun _ => A) hs)
    simpa only [integral_const, probReal_univ, one_smul] using t
  simp_rw [he] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBZ_integrate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBZ_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBZ_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBZ_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBZ_proper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBZ_dlr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBZ_unique
