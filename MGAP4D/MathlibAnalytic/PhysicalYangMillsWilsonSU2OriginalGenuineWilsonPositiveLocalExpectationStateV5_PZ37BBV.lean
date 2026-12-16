import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonLimitingDynamicalCovarianceV5_PZ37BBU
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
local instance bbvProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball


local notation "Obs" => C(Cfg, ℝ)

theorem p4Q2PZ37BBV_exhaust :
    ∃ S : ℕ → Finset IE, Monotone S ∧ ∀ F : Finset IE, ∀ᶠ n in atTop, F ⊆ S n := by
  obtain ⟨u, hu⟩ := exists_surjective_nat (Finset IE)
  refine ⟨fun n => (Finset.range (n+1)).biUnion u, ?_, ?_⟩
  · intro m n h e he
    obtain ⟨i,hi,hie⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i,Finset.range_mono (Nat.succ_le_succ h) hi,hie⟩
  · intro F
    obtain ⟨i,rfl⟩ := hu F
    filter_upwards [eventually_ge_atTop i] with n hn
    intro e he
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),he⟩

theorem p4Q2PZ37BBV_enlarge (F J : Finset IE) (h : F ⊆ J)
    (f : Obs) (hf : Local F f) : Local J f := by
  intro U V huv
  have e : (fun i : {i // i ∈ F} => U i.val) = (fun i => V i.val) :=
    funext fun i => huv i.val (h i.property)
  exact hf U V (fun i hi => congrFun e ⟨i,hi⟩)

theorem p4Q2PZ37BBV_closed (F J : Finset IE) (f g : Obs)
    (hf : Local F f) (hg : Local J g) (a : ℝ) :
    Local (F ∪ J) (f + g : Obs) ∧ Local (F ∪ J) (f * g : Obs) ∧
    Local F (a • f : Obs) ∧ Local ∅ (fun _ : Cfg => a) := by
  have h := p4Q2PZ37BBV_enlarge F (F ∪ J) Finset.subset_union_left f hf
  have k := p4Q2PZ37BBV_enlarge J (F ∪ J) Finset.subset_union_right g hg
  refine ⟨?_,?_,?_,fun _ _ _ => rfl⟩
  · intro U V huv
    exact congrArg₂ (· + ·) (h U V huv) (k U V huv)
  · intro U V huv
    exact congrArg₂ (· * ·) (h U V huv) (k U V huv)
  · intro U V huv
    exact congrArg (fun x : ℝ => a * x) (hf U V huv)

theorem p4Q2PZ37BBV_algebra :
    ∃ D : Subalgebra ℝ Obs, ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f := by
  let D : Subalgebra ℝ Obs := {
    carrier := {f : Obs | ∃ F : Finset IE, Local F f}
    add_mem' := by
      rintro f g ⟨F,hf⟩ ⟨J,hg⟩
      exact ⟨F ∪ J,(p4Q2PZ37BBV_closed F J f g hf hg 0).1⟩
    mul_mem' := by
      rintro f g ⟨F,hf⟩ ⟨J,hg⟩
      exact ⟨F ∪ J,(p4Q2PZ37BBV_closed F J f g hf hg 0).2.1⟩
    zero_mem' := ⟨∅,fun _ _ _ => rfl⟩
    one_mem' := ⟨∅,fun _ _ _ => rfl⟩
    algebraMap_mem' := fun _ => ⟨∅,fun _ _ _ => rfl⟩ }
  exact ⟨D,fun _ => Iff.rfl⟩

theorem p4Q2PZ37BBV_unique (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (f : Obs) (hf : ∃ F : Finset IE, Local F f) :
    ∃! x : ℝ, ∀ (F : Finset IE), Local F f →
      ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ d : ℕ, ∀ᶠ n in atTop, Ball F d ⊆ S n) →
      Tendsto (fun n => ∫ U, f U ∂Single beta (S n) (A n)) atTop (𝓝 x) := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  obtain ⟨J,hj⟩ := hf
  have b : ∀ U, |f U| ≤ ‖f‖ := fun U => by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm U
  obtain ⟨x,hx⟩ := p4Q2PZ37BBS_limit beta hb J f f.continuous ‖f‖ (norm_nonneg _) b hj
  have t := hx S (fun _ => 1) (fun d => hs (Ball J d))
  refine ⟨x,?_,?_⟩
  · intro F hF
    obtain ⟨y,hy⟩ := p4Q2PZ37BBS_limit beta hb F f f.continuous ‖f‖ (norm_nonneg _) b hF
    have e := tendsto_nhds_unique t (hy S (fun _ => 1) (fun d => hs (Ball F d)))
    rw [e]
    exact hy
  · intro y hy
    exact tendsto_nhds_unique (hy J hj S (fun _ => 1) (fun d => hs (Ball J d))) t

theorem p4Q2PZ37BBV_linear (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (D : Subalgebra ℝ Obs) (hd : ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) :
    ∃ w : D →ₗ[ℝ] ℝ, ∀ (f : D) (F : Finset IE), Local F (f : Obs) →
      ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ d : ℕ, ∀ᶠ n in atTop, Ball F d ⊆ S n) →
      Tendsto (fun n => ∫ U, (f : Obs) U ∂Single beta (S n) (A n)) atTop (𝓝 (w f)) := by
  choose w hw using fun f : D =>
    (p4Q2PZ37BBV_unique beta hb f.val ((hd _).mp f.property)).exists
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let μ := fun n => Single beta (S n) 1
  have t (f : D) : Tendsto (fun n => ∫ U, f.val U ∂μ n) atTop (𝓝 (w f)) := by
    obtain ⟨F,hF⟩ := (hd _).mp f.property
    exact hw f F hF S (fun _ => 1) (fun d => hs (Ball F d))
  have hi (f : D) (n : ℕ) : Integrable f.val (μ n) :=
    f.val.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨{ toFun := w, map_add' := ?_, map_smul' := ?_ },hw⟩
  · intro f g
    apply tendsto_nhds_unique (t (f + g))
    apply ((t f).add (t g)).congr'
    filter_upwards with n
    exact (integral_add (hi f n) (hi g n)).symm
  · intro a f
    change w (a • f) = a * w f
    apply tendsto_nhds_unique (t (a • f))
    apply ((t f).const_mul a).congr'
    filter_upwards with n
    exact (integral_const_mul a (fun U => f.val U) (μ := μ n)).symm

theorem p4Q2PZ37BBV_state (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ D : Subalgebra ℝ Obs, (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧
    ∃ w : D →ₗ[ℝ] ℝ, w 1 = 1 ∧
      (∀ (a b : ℝ) (f g : D), w (a • f + b • g) = a * w f + b * w g) ∧
      (∀ f : D, (∀ U, 0 ≤ f.val U) → 0 ≤ w f) ∧
      (∀ f g : D, (∀ U, f.val U ≤ g.val U) → w f ≤ w g) ∧
      (∀ f : D, |w f| ≤ ‖f.val‖) ∧
      (∀ f g : D, |w f - w g| ≤ ‖f.val - g.val‖) ∧
      ∀ (f : D) (F : Finset IE), Local F f.val →
      ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ d : ℕ, ∀ᶠ n in atTop, Ball F d ⊆ S n) →
      Tendsto (fun n => ∫ U, f.val U ∂Single beta (S n) (A n)) atTop (𝓝 (w f)) := by
  obtain ⟨D,hd⟩ := p4Q2PZ37BBV_algebra
  obtain ⟨w,hw⟩ := p4Q2PZ37BBV_linear beta hb D hd
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let μ := fun n => Single beta (S n) 1
  have t (f : D) : Tendsto (fun n => ∫ U, f.val U ∂μ n) atTop (𝓝 (w f)) := by
    obtain ⟨F,hF⟩ := (hd _).mp f.property
    exact hw f F hF S (fun _ => 1) (fun d => hs (Ball F d))
  have hi (f : D) (n : ℕ) : Integrable f.val (μ n) :=
    f.val.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mono (f g : D) (h : ∀ U, f.val U ≤ g.val U) : w f ≤ w g :=
    le_of_tendsto_of_tendsto (t f) (t g) (Eventually.of_forall fun n =>
      integral_mono (hi f n) (hi g n) h)
  have bound (f : D) : |w f| ≤ ‖f.val‖ := by
    apply le_of_tendsto (t f).abs
    filter_upwards with n
    have b : ∀ U, |f.val U| ≤ ‖f.val‖ := fun U => by
      rw [← Real.norm_eq_abs]
      exact f.val.norm_coe_le_norm U
    have h := integral_mono (hi f n).abs (integrable_const ‖f.val‖) b
    exact (abs_integral_le_integral_abs).trans (by simpa [μ] using h)
  refine ⟨D,hd,w,?_,?_,?_,mono,bound,?_,hw⟩
  · apply tendsto_nhds_unique (t 1)
    change Tendsto (fun n => ∫ _ : Cfg, (1 : ℝ) ∂Single beta (S n) 1) atTop (𝓝 1)
    simp
  · intro a b f g
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · intro f h
    exact (map_zero w).symm.le.trans (mono 0 f h)
  · intro f g
    rw [← map_sub]
    exact bound (f - g)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBV_exhaust
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBV_enlarge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBV_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBV_algebra
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBV_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBV_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBV_state
