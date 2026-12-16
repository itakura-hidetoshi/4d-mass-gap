import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonContinuousPositiveExpectationV5_PZ37BBX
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
local instance bbyProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball


local notation "Obs" => C(Cfg, ℝ)

local notation "Test" => CompactlySupportedContinuousMap Cfg ℝ

theorem p4Q2PZ37BBY_borel :
    (inferInstance : MeasurableSpace Cfg) = borel Cfg := by
  exact BorelSpace.measurable_eq

theorem p4Q2PZ37BBY_positive (w : Obs →L[ℝ] ℝ)
    (hm : ∀ f g : Obs, (∀ U, f U ≤ g U) → w f ≤ w g) :
    ∃ Λ : Test →ₚ[ℝ] ℝ, ∀ f : Test, Λ f = w f.toContinuousMap := by
  let Λ : Test →ₚ[ℝ] ℝ := {
    toFun := fun f => w f.toContinuousMap
    map_add' := fun f g => map_add w f.toContinuousMap g.toContinuousMap
    map_smul' := fun c f => map_smul w c f.toContinuousMap
    monotone' := fun f g h => hm f.toContinuousMap g.toContinuousMap (fun U => h U) }
  exact ⟨Λ,fun _ => rfl⟩

theorem p4Q2PZ37BBY_represent (w : Obs →L[ℝ] ℝ)
    (hm : ∀ f g : Obs, (∀ U, f U ≤ g U) → w f ≤ w g) :
    ∃ μ : Measure Cfg, μ.Regular ∧ IsFiniteMeasure μ ∧
      ∀ f : Obs, (∫ U, f U ∂μ) = w f := by
  obtain ⟨Λ,hΛ⟩ := p4Q2PZ37BBY_positive w hm
  refine ⟨RealRMK.rieszMeasure Λ,by infer_instance,by infer_instance,?_⟩
  intro f
  let g : Test := ⟨f,HasCompactSupport.of_compactSpace _⟩
  exact (RealRMK.integral_rieszMeasure Λ g).trans (hΛ g)

theorem p4Q2PZ37BBY_probability (μ : Measure Cfg) [IsFiniteMeasure μ]
    (h : (∫ _ : Cfg, (1 : ℝ) ∂μ) = 1) : IsProbabilityMeasure μ := by
  have ht : (μ Set.univ).toReal = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def] at h
    exact h
  constructor
  exact (ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)).symm.trans
    (by rw [ht, ENNReal.ofReal_one])

theorem p4Q2PZ37BBY_state (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (w : Obs →L[ℝ] ℝ),
      μ.Regular ∧ IsProbabilityMeasure μ ∧ w 1 = 1 ∧ ‖w‖ = 1 ∧
      (∀ f : Obs, (∀ U, 0 ≤ f U) → 0 ≤ w f) ∧
      (∀ f : Obs, (∫ U, f U ∂μ) = w f) ∧
      ∀ (f : Obs) (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ F : Finset IE, ∀ᶠ n in atTop, F ⊆ S n) →
      Tendsto (fun n => ∫ U, f U ∂Single beta (S n) (A n)) atTop
        (𝓝 (∫ U, f U ∂μ)) := by
  obtain ⟨w,hu,hn,hp,hm,hw⟩ := p4Q2PZ37BBX_state beta hb
  obtain ⟨μ,hr,hfin,hi⟩ := p4Q2PZ37BBY_represent w hm
  letI : IsFiniteMeasure μ := hfin
  have hprob := p4Q2PZ37BBY_probability μ ((hi 1).trans hu)
  refine ⟨μ,w,hr,hprob,hu,hn,hp,hi,?_⟩
  intro f S A hs
  rw [hi f]
  exact hw f S A hs

theorem p4Q2PZ37BBY_unique (beta : ℝ) (μ ν : Measure Cfg)
    [μ.Regular] [ν.Regular] (S : ℕ → Finset IE) (A : ℕ → Cfg)
    (hμ : ∀ f : Obs, Tendsto (fun n => ∫ U, f U ∂Single beta (S n) (A n))
      atTop (𝓝 (∫ U, f U ∂μ)))
    (hν : ∀ f : Obs, Tendsto (fun n => ∫ U, f U ∂Single beta (S n) (A n))
      atTop (𝓝 (∫ U, f U ∂ν))) :
    μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact tendsto_nhds_unique (hμ f.toContinuousMap) (hν f.toContinuousMap)

theorem p4Q2PZ37BBY_weak (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ μ : ProbabilityMeasure Cfg, (μ : Measure Cfg).Regular ∧
      ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ F : Finset IE, ∀ᶠ n in atTop, F ⊆ S n) →
      Tendsto (fun n => (⟨Single beta (S n) (A n),by infer_instance⟩ :
        ProbabilityMeasure Cfg)) atTop (@nhds (ProbabilityMeasure Cfg) _ μ) := by
  obtain ⟨μ,_,hr,hp,_,_,_,_,ht⟩ := p4Q2PZ37BBY_state beta hb
  refine ⟨⟨μ,hp⟩,hr,?_⟩
  intro S A hs
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  exact ht f.toContinuousMap S A hs

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBY_borel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBY_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBY_represent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBY_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBY_state
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBY_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBY_weak
