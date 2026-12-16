import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonLocalObservableUniformDensityV5_PZ37BBW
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
local instance bbxProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball


local notation "Obs" => C(Cfg, ℝ)

theorem p4Q2PZ37BBX_bound (μ : Measure Cfg) [IsProbabilityMeasure μ] (f : Obs) :
    |∫ U, f U ∂μ| ≤ ‖f‖ := by
  have hi : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have b : ∀ U, |f U| ≤ ‖f‖ := fun U => by
    rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm U
  have h := integral_mono hi.abs (integrable_const ‖f‖) b
  exact abs_integral_le_integral_abs.trans (by simpa using h)

theorem p4Q2PZ37BBX_near (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (f : Obs) (ε : ℝ) (he : 0 < ε) :
    ∃ y : ℝ, ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ F : Finset IE, ∀ᶠ n in atTop, F ⊆ S n) →
      ∀ᶠ n in atTop, dist (∫ U, f U ∂Single beta (S n) (A n)) y < ε := by
  obtain ⟨F,g,hl,hg,_⟩ := p4Q2PZ37BBW_uniform f (ε/2) (half_pos he)
  obtain ⟨y,hy,_⟩ := p4Q2PZ37BBV_unique beta hb g ⟨F,hl⟩
  refine ⟨y,?_⟩
  intro S A hs
  have t := hy F hl S A (fun d => hs (Ball F d))
  filter_upwards [Metric.tendsto_nhds.mp t (ε/2) (half_pos he)] with n hn
  let μ := Single beta (S n) (A n)
  have hi (u : Obs) : Integrable u μ :=
    u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : dist (∫ U, f U ∂μ) (∫ U, g U ∂μ) < ε/2 := by
    rw [dist_comm, Real.dist_eq, ← integral_sub (hi g) (hi f)]
    exact lt_of_le_of_lt (p4Q2PZ37BBX_bound μ (g - f)) hg
  exact (dist_triangle _ (∫ U, g U ∂μ) y).trans_lt
    ((add_lt_add h hn).trans_eq (add_halves ε))

theorem p4Q2PZ37BBX_limit (beta : ℝ) (hb : |beta| ≤ 1/6912) (f : Obs) :
    ∃ x : ℝ, ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ F : Finset IE, ∀ᶠ n in atTop, F ⊆ S n) →
      Tendsto (fun n => ∫ U, f U ∂Single beta (S n) (A n)) atTop (𝓝 x) := by
  obtain ⟨T,_,ht⟩ := p4Q2PZ37BBV_exhaust
  let a := fun n => ∫ U, f U ∂Single beta (T n) 1
  have hc : CauchySeq a := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨y,hy⟩ := p4Q2PZ37BBX_near beta hb f (ε/2) (half_pos he)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hy T (fun _ => 1) ht)
    refine ⟨N,?_⟩
    intro i hi j hj
    exact (dist_triangle_right (a i) (a j) y).trans_lt
      ((add_lt_add (hN i hi) (hN j hj)).trans_eq (add_halves ε))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x,?_⟩
  intro S A hs
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy⟩ := p4Q2PZ37BBX_near beta hb f (ε/2) (half_pos he)
  have hxy : dist x y ≤ ε/2 :=
    le_of_tendsto (hx.dist tendsto_const_nhds) ((hy T (fun _ => 1) ht).mono fun _ h => h.le)
  filter_upwards [hy S A hs] with n hn
  exact (dist_triangle_right _ x y).trans_lt
    ((add_lt_add_of_lt_of_le hn hxy).trans_eq (add_halves ε))

theorem p4Q2PZ37BBX_linear (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ w : Obs →L[ℝ] ℝ, ‖w‖ ≤ 1 ∧ ∀ (f : Obs) (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ F : Finset IE, ∀ᶠ n in atTop, F ⊆ S n) →
      Tendsto (fun n => ∫ U, f U ∂Single beta (S n) (A n)) atTop (𝓝 (w f)) := by
  choose w hw using p4Q2PZ37BBX_limit beta hb
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let μ := fun n => Single beta (S n) 1
  have t (f : Obs) : Tendsto (fun n => ∫ U, f U ∂μ n) atTop (𝓝 (w f)) :=
    hw f S (fun _ => 1) hs
  have hi (f : Obs) (n : ℕ) : Integrable f (μ n) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : Obs →ₗ[ℝ] ℝ := {
    toFun := w
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (t (f + g))
      apply ((t f).add (t g)).congr'
      filter_upwards with n
      exact (integral_add (hi f n) (hi g n)).symm
    map_smul' := by
      intro a f
      change w (a • f) = a * w f
      apply tendsto_nhds_unique (t (a • f))
      apply ((t f).const_mul a).congr'
      filter_upwards with n
      exact (integral_const_mul a (fun U => f U) (μ := μ n)).symm }
  have b (f : Obs) : ‖L f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul, Real.norm_eq_abs]
    exact le_of_tendsto (t f).abs (Eventually.of_forall fun n => p4Q2PZ37BBX_bound (μ n) f)
  exact ⟨L.mkContinuous 1 b, ContinuousLinearMap.opNorm_le_bound _ zero_le_one b, hw⟩

theorem p4Q2PZ37BBX_norm (w : Obs →L[ℝ] ℝ) (h : ‖w‖ ≤ 1) (hu : w 1 = 1) :
    ‖w‖ = 1 := by
  apply le_antisymm h
  have b := w.le_opNorm (1 : Obs)
  rw [hu, norm_one, norm_one, mul_one] at b
  exact b

theorem p4Q2PZ37BBX_state (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ w : Obs →L[ℝ] ℝ, w 1 = 1 ∧ ‖w‖ = 1 ∧
      (∀ f : Obs, (∀ U, 0 ≤ f U) → 0 ≤ w f) ∧
      (∀ f g : Obs, (∀ U, f U ≤ g U) → w f ≤ w g) ∧
      ∀ (f : Obs) (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ F : Finset IE, ∀ᶠ n in atTop, F ⊆ S n) →
      Tendsto (fun n => ∫ U, f U ∂Single beta (S n) (A n)) atTop (𝓝 (w f)) := by
  obtain ⟨w,b,hw⟩ := p4Q2PZ37BBX_linear beta hb
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let μ := fun n => Single beta (S n) 1
  have t (f : Obs) : Tendsto (fun n => ∫ U, f U ∂μ n) atTop (𝓝 (w f)) :=
    hw f S (fun _ => 1) hs
  have hi (f : Obs) (n : ℕ) : Integrable f (μ n) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : w 1 = 1 := by
    apply tendsto_nhds_unique (t 1)
    change Tendsto (fun n => ∫ _ : Cfg, (1 : ℝ) ∂Single beta (S n) 1) atTop (𝓝 1)
    simp
  have mono (f g : Obs) (h : ∀ U, f U ≤ g U) : w f ≤ w g :=
    le_of_tendsto_of_tendsto (t f) (t g) (Eventually.of_forall fun n =>
      integral_mono (hi f n) (hi g n) h)
  exact ⟨w,hu,p4Q2PZ37BBX_norm w b hu,fun f h =>
    (map_zero w).symm.le.trans (mono 0 f h),mono,hw⟩

theorem p4Q2PZ37BBX_extension (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ D : Subalgebra ℝ Obs, (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧
    ∃ v : D →ₗ[ℝ] ℝ,
      (∀ (f : D) (F : Finset IE), Local F f.val →
        ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ d : ℕ, ∀ᶠ n in atTop, Ball F d ⊆ S n) →
        Tendsto (fun n => ∫ U, f.val U ∂Single beta (S n) (A n)) atTop (𝓝 (v f))) ∧
    ∃ w : Obs →L[ℝ] ℝ, (∀ f : D, w f.val = v f) ∧
      w 1 = 1 ∧ ‖w‖ = 1 ∧ (∀ f : Obs, (∀ U, 0 ≤ f U) → 0 ≤ w f) ∧
      ∀ u : Obs → ℝ, Continuous u → (∀ f : D, u f.val = v f) → u = ⇑w := by
  obtain ⟨D,hd,v,_,_,_,_,_,_,hv⟩ := p4Q2PZ37BBV_state beta hb
  obtain ⟨w,hu,hn,hp,_,hw⟩ := p4Q2PZ37BBX_state beta hb
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  have he (f : D) : w f.val = v f := by
    obtain ⟨F,hF⟩ := (hd _).mp f.property
    exact tendsto_nhds_unique (hw f.val S (fun _ => 1) hs)
      (hv f F hF S (fun _ => 1) (fun d => hs (Ball F d)))
  refine ⟨D,hd,v,hv,w,he,hu,hn,hp,?_⟩
  intro u hc ha
  apply p4Q2PZ37BBW_unique u w hc w.continuous
  intro F g hg
  let f : D := ⟨g,(hd g).mpr ⟨F,hg⟩⟩
  exact (ha f).trans (he f).symm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBX_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBX_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBX_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBX_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBX_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBX_state
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBX_extension
