import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonVolumeUniformMLSIV5_PZ37BAT
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonIntegratedHeatBathEntropyDissipationV5_PZ37BAE
import Mathlib.Tactic

/-! Genuine Wilson volume-uniform entropy tensorization and MLSI on a bounded
strictly positive L2 density interval. A pointwise clipping contraction of
continuous approximants gives density of the bounded continuous core.
BAS, BAD and BAE are composed on the actual Wilson measure and refresh.
No unrestricted measurable-density or continuum claim. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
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
local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "Box" => p4Q2PZ37BAC_box
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Pot" => p4Q2PZ37BAC_potential
local notation "Mean" => p4Q2PZ37BAB_mean
local notation "One" => p4Q2PZ37AZT_oneL2
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "Drop" => p4Q2PZ37BAD_drop
local notation "LocalSum" => p4Q2PZ37BAE_localSum
local notation "Diss" => p4Q2PZ37BAC_dissipation
local notation "T" => p4Q2PZ37BAA_semigroup
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bauProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAU_clamp_abs (a b x y : ℝ) (hab : a ≤ b)
    (hlo : a ≤ y) (hhi : y ≤ b) :
    |max a (min x b)-y| ≤ |x-y| := by
  by_cases hx : x ≤ a
  · rw [min_eq_left (hx.trans hab), max_eq_left hx,
      abs_of_nonpos (sub_nonpos.mpr hlo),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hlo))]
    linarith only [hx]
  · by_cases hxb : b ≤ x
    · rw [min_eq_right hxb, max_eq_right hab,
        abs_of_nonneg (sub_nonneg.mpr hhi),
        abs_of_nonneg (sub_nonneg.mpr (hhi.trans hxb))]
      linarith only [hxb]
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hxb)),
        max_eq_right (le_of_lt (lt_of_not_ge hx))]

theorem p4Q2PZ37BAU_box_closure (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (hab : a ≤ b) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) :
    u ∈ closure {v : H (Single beta S A) |
      ∃ f : C(Cfg,ℝ), (∀ U, a ≤ f U) ∧ (∀ U, f U ≤ b) ∧
        v = ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f} := by
  let mu := Single beta S A
  have hd : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ :
      C(Cfg,ℝ) →L[ℝ] H mu) :=
    ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) (E := ℝ)
      (μ := mu) (𝕜 := ℝ) (by norm_num)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f,hf⟩ := hd.exists_dist_lt u hε
  let g : C(Cfg,ℝ) :=
    ⟨fun U => max a (min (f U) b),
      continuous_const.max (f.continuous.min continuous_const)⟩
  have hgl (U : Cfg) : a ≤ g U := le_max_left _ _
  have hgu (U : Cfg) : g U ≤ b := max_le hab (min_le_right _ _)
  let v := ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ g
  let w := ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f
  have hn : ‖v-u‖ ≤ ‖w-u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub v u, Lp.coeFn_sub w u,
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) g,
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) f,
      hu.1,hu.2] with U hv hw hvg hwf hl hh
    change (v-u) U = v U-u U at hv
    change (w-u) U = w U-u U at hw
    change v U = g U at hvg
    change w U = f U at hwf
    simp only [hv,hw,hvg,hwf,Real.norm_eq_abs]
    exact p4Q2PZ37BAU_clamp_abs a b (f U) (u U) hab hl hh
  refine ⟨v,⟨g,hgl,hgu,rfl⟩,?_⟩
  rw [dist_comm,dist_eq_norm]
  apply hn.trans_lt
  rw [dist_comm,dist_eq_norm] at hf
  exact hf

theorem p4Q2PZ37BAU_entropy_continuous (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun u : H (Single beta S A) =>
      Ent (Single beta S A) (fun U => u U)) (Box (Single beta S A) a b) := by
  have heq : (fun u : H (Single beta S A) => Ent (Single beta S A) (fun U => u U)) =
      (fun u => Pot (Single beta S A) u-Phi (Mean beta S A u)) := by
    funext u
    rw [p4Q2PZ37BAB_mean_integral]
    rfl
  have hm : Continuous (fun u : H (Single beta S A) => Mean beta S A u) := by
    unfold p4Q2PZ37BAB_mean
    exact continuous_const.inner continuous_id
  have hp : Continuous (fun u : H (Single beta S A) => Phi (Mean beta S A u)) :=
    Real.continuous_mul_log.comp hm
  rw [heq]
  exact (p4Q2PZ37BAE_potential_continuous beta S A a b ha).sub hp.continuousOn

theorem p4Q2PZ37BAU_core_tensorization (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912)
    (f : C(Cfg,ℝ)) (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ f U) :
    Ent (Single beta S A)
      (fun U => ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f U) ≤
        (20 / 7 : ℝ)*LocalSum beta S A
          (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) := by
  rw [p4Q2PZ37BAD_entropy_toLp]
  have hloc : LocalSum beta S A
      (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) =
        ∑ e ∈ S, ∫ U, p4Q2PZ37AZY_blockEntropy beta {e} f U ∂Single beta S A := by
    unfold p4Q2PZ37BAE_localSum
    calc
      _ = ∑ e : S, ∫ U, p4Q2PZ37AZY_blockEntropy beta {(e : IE)} f U ∂Single beta S A := by
        apply Finset.sum_congr rfl
        intro e _
        exact p4Q2PZ37BAD_drop_continuous beta {(e : IE)} S
          (Finset.singleton_subset_iff.mpr e.property) A f a ha hlo
      _ = _ := Finset.sum_coe_sort S (fun e : IE =>
        ∫ U, p4Q2PZ37AZY_blockEntropy beta {e} f U ∂Single beta S A)
  rw [hloc]
  exact p4Q2PZ37BAS_volume_uniform_entropy_tensorization beta S A hS hb
    f f.continuous a ha hlo

theorem p4Q2PZ37BAU_box_tensorization (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    Ent (Single beta S A) (fun U => u U) ≤ (20 / 7 : ℝ)*LocalSum beta S A u := by
  let mu := Single beta S A
  let K : Set (H mu) := {v | ∃ f : C(Cfg,ℝ),
    (∀ U, a ≤ f U) ∧ (∀ U, f U ≤ b) ∧ v = ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f}
  have hc : u ∈ closure K := p4Q2PZ37BAU_box_closure beta S A a b hab u hu
  have hK : K ⊆ Box mu a b := by
    rintro v ⟨f,hl,hh,rfl⟩
    constructor
    · filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) f] with U hU
      exact hU.symm ▸ hl U
    · filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) f] with U hU
      exact hU.symm ▸ hh U
  letI : NeBot (𝓝[K] u) := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hL : Tendsto (fun v : H mu => Ent mu (fun U => v U)) (𝓝[K] u)
      (𝓝 (Ent mu (fun U => u U))) :=
    ((p4Q2PZ37BAU_entropy_continuous beta S A a b ha) u hu).mono hK
  have hr : ContinuousOn (fun v : H mu => (20 / 7 : ℝ)*LocalSum beta S A v)
      (Box mu a b) :=
    continuousOn_const.mul (p4Q2PZ37BAE_localSum_continuous beta S A a b ha)
  have hR : Tendsto (fun v : H mu => (20 / 7 : ℝ)*LocalSum beta S A v)
      (𝓝[K] u) (𝓝 ((20 / 7 : ℝ)*LocalSum beta S A u)) :=
    (hr u hu).mono hK
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [show K ∈ 𝓝[K] u from self_mem_nhdsWithin] with v hv
  rcases hv with ⟨f,hl,_,rfl⟩
  exact p4Q2PZ37BAU_core_tensorization beta S A hS hb f a ha hl

theorem p4Q2PZ37BAU_box_dissipation (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    (7 / 20 : ℝ)*Ent (Single beta S A) (fun U => u U) ≤ Diss beta S A u := by
  have he := p4Q2PZ37BAU_box_tensorization beta S A hS hb a b ha hab u hu
  have hd : LocalSum beta S A u ≤ Diss beta S A u :=
    (p4Q2PZ37BAD_dissipation_ge_localEntropy beta S A a b ha u hu).2
  linarith only [he,hd]

theorem p4Q2PZ37BAU_box_time_dissipation (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b)
    (t : ℝ) (ht : 0 ≤ t) :
    (7 / 20 : ℝ)*Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      Diss beta S A (T beta S A t u) :=
  p4Q2PZ37BAU_box_dissipation beta S A hS hb a b ha hab _
    (p4Q2PZ37BAE_orbit_box beta S A a b u hu ht)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAU_clamp_abs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAU_box_closure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAU_entropy_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAU_core_tensorization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAU_box_tensorization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAU_box_dissipation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAU_box_time_dissipation
