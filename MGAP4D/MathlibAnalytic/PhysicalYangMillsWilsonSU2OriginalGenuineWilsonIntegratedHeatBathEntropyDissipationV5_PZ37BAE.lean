import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonL2LocalEntropyDissipationV5_PZ37BAD
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Genuine Wilson integrated heat-bath entropy dissipation on the positive
bounded L2 order interval. No approximate tensorization or MLSI is assumed. -/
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
local notation "One" => p4Q2PZ37AZT_oneL2
local notation "RL2" => p4Q2PZ37AZS_refreshL2
local notation "Box" => p4Q2PZ37BAC_box
local notation "Log" => p4Q2PZ37BAC_logL2
local notation "Pot" => p4Q2PZ37BAC_potential
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Diss" => p4Q2PZ37BAC_dissipation
local notation "Drop" => p4Q2PZ37BAD_drop
local notation "Gen" => p4Q2PZ37AZU_generator
local notation "T" => p4Q2PZ37BAA_semigroup
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance baeProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAE_log_scalar_le (a x y : ℝ) (ha : 0 < a)
    (hx : a ≤ x) (hy : a ≤ y) (hxy : y ≤ x) :
    Real.log x - Real.log y ≤ a⁻¹ * (x-y) := by
  have hx' : 0 < x := ha.trans_le hx
  have hy' : 0 < y := ha.trans_le hy
  have h := Real.log_le_sub_one_of_pos (div_pos hx' hy')
  rw [Real.log_div hx'.ne' hy'.ne'] at h
  calc
    Real.log x - Real.log y ≤ x/y-1 := h
    _ = (x-y)/y := by field_simp
    _ ≤ (x-y)/a := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) ha hy
    _ = a⁻¹ * (x-y) := by rw [div_eq_mul_inv,mul_comm]

theorem p4Q2PZ37BAE_log_scalar_abs (a x y : ℝ) (ha : 0 < a)
    (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x-Real.log y| ≤ a⁻¹*|x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hy) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact p4Q2PZ37BAE_log_scalar_le a x y ha hx hy h
  · rw [abs_sub_comm (Real.log x) (Real.log y),abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hx) h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact p4Q2PZ37BAE_log_scalar_le a y x ha hy hx h

theorem p4Q2PZ37BAE_log_norm (mu : Measure Cfg) (a b : ℝ) (ha : 0 < a)
    (u v : H mu) (hu : u ∈ Box mu a b) (hv : v ∈ Box mu a b)
    (huL : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) mu)
    (hvL : MemLp (fun U => Real.log (v U)) (2 : ℝ≥0∞) mu) :
    ‖Log mu v hvL-Log mu u huL‖ ≤ a⁻¹*‖v-u‖ := by
  let lu := Log mu u huL
  let lv := Log mu v hvL
  have hsq (w z : H mu) : Integrable (fun U => (z U-w U)^2) mu := by
    apply (Lp.memLp (z-w)).integrable_sq.congr
    filter_upwards [p4Q2PZ37BAC_sub_ae mu w z] with U hU
    rw [hU]
  have hi := integral_mono_ae (hsq lu lv) ((hsq u v).const_mul (a⁻¹^2)) (by
    filter_upwards [hu.1,hv.1,p4Q2PZ37BAC_log_ae mu u huL,
      p4Q2PZ37BAC_log_ae mu v hvL] with U h1 h2 h3 h4
    change lu U = Real.log (u U) at h3
    change lv U = Real.log (v U) at h4
    rw [h3,h4]
    have hh := p4Q2PZ37BAE_log_scalar_abs a (v U) (u U) ha h2 h1
    have hn : 0 ≤ a⁻¹*|v U-u U| := mul_nonneg (inv_nonneg.mpr ha.le) (abs_nonneg _)
    have hs := mul_le_mul hh hh (abs_nonneg _) hn
    rw [← sq_abs,← sq_abs (v U-u U)]
    nlinarith)
  rw [integral_const_mul,← p4Q2PZ37BAC_sub_square mu lu lv,
    ← p4Q2PZ37BAC_sub_square mu u v] at hi
  have hnn : 0 ≤ a⁻¹*‖v-u‖ := mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg _)
  change ‖lv-lu‖ ≤ a⁻¹*‖v-u‖
  nlinarith [norm_nonneg (lv-lu)]

def p4Q2PZ37BAE_boxLog (mu : Measure Cfg) [IsFiniteMeasure mu]
    (a b : ℝ) (ha : 0 < a) (u : H mu) : H mu :=
  if h : u ∈ Box mu a b then Log mu u (p4Q2PZ37BAC_log_memLp mu a b ha u h) else 0

theorem p4Q2PZ37BAE_boxLog_continuous (mu : Measure Cfg) [IsFiniteMeasure mu]
    (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (p4Q2PZ37BAE_boxLog mu a b ha) (Box mu a b) := by
  let F := p4Q2PZ37BAE_boxLog mu a b ha
  intro u hu
  apply Metric.continuousWithinAt_iff.mpr
  intro eps he
  have hc : 0 < a⁻¹+1 := by positivity
  refine ⟨eps/(a⁻¹+1),div_pos he hc,?_⟩
  intro v hv hdist
  change dist (F v) (F u) < eps
  rw [dist_eq_norm] at hdist ⊢
  have h := p4Q2PZ37BAE_log_norm mu a b ha u v hu hv
    (p4Q2PZ37BAC_log_memLp mu a b ha u hu)
    (p4Q2PZ37BAC_log_memLp mu a b ha v hv)
  have h' : ‖F v-F u‖ ≤ a⁻¹*‖v-u‖ := by
    simpa only [F,p4Q2PZ37BAE_boxLog,dif_pos hu,dif_pos hv] using h
  have hh := (lt_div_iff₀ hc).mp hdist
  nlinarith [norm_nonneg (v-u)]

theorem p4Q2PZ37BAE_potential_continuous (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (Pot (Single beta S A)) (Box (Single beta S A) a b) := by
  intro u hu
  exact (p4Q2PZ37BAC_potential_fderiv beta S A a b ha u hu
    (p4Q2PZ37BAC_log_memLp (Single beta S A) a b ha u hu)).continuousWithinAt

theorem p4Q2PZ37BAE_dissipation_continuous (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (Diss beta S A) (Box (Single beta S A) a b) := by
  let mu := Single beta S A
  let F := p4Q2PZ37BAE_boxLog mu a b ha
  have hf := p4Q2PZ37BAE_boxLog_continuous mu a b ha
  have hg : Continuous (fun u : H mu => Gen beta S A u) := (Gen beta S A).continuous
  have hh : ContinuousOn (fun u : H mu => -⟪F u,Gen beta S A u⟫_ℝ) (Box mu a b) :=
    (hf.inner hg.continuousOn).neg
  apply hh.congr
  intro u hu
  have hp := (p4Q2PZ37BAC_log_pairing mu u (Gen beta S A u)
    (p4Q2PZ37BAC_log_memLp mu a b ha u hu)).2
  change Diss beta S A u = -⟪F u,Gen beta S A u⟫_ℝ
  simp only [F,p4Q2PZ37BAE_boxLog,dif_pos hu,p4Q2PZ37BAC_dissipation,hp]
  rfl

theorem p4Q2PZ37BAE_drop_continuous (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (Drop beta D S hDS A) (Box (Single beta S A) a b) := by
  let mu := Single beta S A
  let P := RL2 beta D S hDS A
  have hp : Continuous (fun u : H mu => P u) := P.continuous
  have hm : MapsTo (fun u : H mu => P u) (Box mu a b) (Box mu a b) :=
    fun u hu => p4Q2PZ37BAD_refresh_box beta D S hDS A a b u hu
  have hf := p4Q2PZ37BAE_potential_continuous beta S A a b ha
  apply (hf.sub (hf.comp hp.continuousOn hm)).congr
  intro u _
  exact p4Q2PZ37BAD_drop_potential beta D S hDS A u

def p4Q2PZ37BAE_localSum (beta : ℝ) (S : Finset IE) (A : Cfg) (u : H (Single beta S A)) : ℝ :=
  ∑ e : S, Drop beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A u
local notation "LocalSum" => p4Q2PZ37BAE_localSum

theorem p4Q2PZ37BAE_localSum_continuous (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) :
    ContinuousOn (LocalSum beta S A) (Box (Single beta S A) a b) := by
  unfold p4Q2PZ37BAE_localSum
  exact continuousOn_finset_sum _ (fun e _ =>
    p4Q2PZ37BAE_drop_continuous beta {(e : IE)} S
      (Finset.singleton_subset_iff.mpr e.property) A a b ha)

theorem p4Q2PZ37BAE_orbit_continuous (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) : Continuous (fun t : ℝ => T beta S A t u) :=
  continuous_iff_continuousAt.mpr (fun t => (p4Q2PZ37BAA_semigroup_derivative beta S A u t).continuousAt)

theorem p4Q2PZ37BAE_orbit_box (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    MapsTo (fun t : ℝ => T beta S A t u) (Ici 0) (Box (Single beta S A) a b) :=
  fun t ht => p4Q2PZ37BAB_bounds_preserved beta S A t a b ht u hu.1 hu.2

theorem p4Q2PZ37BAE_time_dissipation_continuous (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) :
    ContinuousOn (fun t : ℝ => Diss beta S A (T beta S A t u)) (Ici 0) :=
  (p4Q2PZ37BAE_dissipation_continuous beta S A a b ha).comp
    (p4Q2PZ37BAE_orbit_continuous beta S A u).continuousOn
    (p4Q2PZ37BAE_orbit_box beta S A a b u hu)

theorem p4Q2PZ37BAE_time_localSum_continuous (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) :
    ContinuousOn (fun t : ℝ => LocalSum beta S A (T beta S A t u)) (Ici 0) :=
  (p4Q2PZ37BAE_localSum_continuous beta S A a b ha).comp
    (p4Q2PZ37BAE_orbit_continuous beta S A u).continuousOn
    (p4Q2PZ37BAE_orbit_box beta S A a b u hu)

theorem p4Q2PZ37BAE_time_integrable (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    IntervalIntegrable (fun s : ℝ => Diss beta S A (T beta S A s u)) volume r t ∧
    IntervalIntegrable (fun s : ℝ => LocalSum beta S A (T beta S A s u)) volume r t := by
  have hsub : uIcc r t ⊆ Ici (0 : ℝ) := by
    rw [uIcc_of_le hrt]
    exact fun x hx => hr.trans hx.1
  exact ⟨((p4Q2PZ37BAE_time_dissipation_continuous beta S A a b ha u hu).mono hsub).intervalIntegrable,
    ((p4Q2PZ37BAE_time_localSum_continuous beta S A a b ha u hu).mono hsub).intervalIntegrable⟩

theorem p4Q2PZ37BAE_integrated_balance (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    Ent (Single beta S A) (fun U => T beta S A t u U) +
      (∫ s in r..t, Diss beta S A (T beta S A s u)) =
      Ent (Single beta S A) (fun U => T beta S A r u U) := by
  let E : ℝ → ℝ := fun s => Ent (Single beta S A) (fun U => T beta S A s u U)
  let F : ℝ → ℝ := fun s => Diss beta S A (T beta S A s u)
  have hc : ContinuousOn E (Icc r t) := by
    intro s hs
    exact (p4Q2PZ37BAC_entropy_deriv_within beta S A a b ha u hu s
      (hr.trans hs.1)).continuousWithinAt.mono (fun x hx => hr.trans hx.1)
  have hd : ∀ s ∈ Ioo r t, HasDerivAt E (-F s) s := by
    intro s hs
    exact p4Q2PZ37BAC_entropy_deriv beta S A a b ha u hu s (hr.trans_lt hs.1)
  have hi : IntervalIntegrable F volume r t :=
    (p4Q2PZ37BAE_time_integrable beta S A a b ha u hu r t hr hrt).1
  have hf : (∫ s in r..t, -F s) = E t-E r :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrt hc hd hi.neg
  rw [intervalIntegral.integral_neg] at hf
  change E t+(∫ s in r..t, F s)=E r
  linarith

theorem p4Q2PZ37BAE_integrated_local_bound (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    0 ≤ (∫ s in r..t, LocalSum beta S A (T beta S A s u)) ∧
    Ent (Single beta S A) (fun U => T beta S A t u U) +
      (∫ s in r..t, LocalSum beta S A (T beta S A s u)) ≤
      Ent (Single beta S A) (fun U => T beta S A r u U) := by
  have hi := p4Q2PZ37BAE_time_integrable beta S A a b ha u hu r t hr hrt
  have hb := p4Q2PZ37BAE_integrated_balance beta S A a b ha u hu r t hr hrt
  have hcmp (s : ℝ) (hs : s ∈ Icc r t) :=
    p4Q2PZ37BAD_dissipation_ge_localEntropy beta S A a b ha (T beta S A s u)
      (p4Q2PZ37BAE_orbit_box beta S A a b u hu (hr.trans hs.1))
  constructor
  · apply intervalIntegral.integral_nonneg hrt
    intro s hs
    exact (hcmp s hs).1
  · have hh := intervalIntegral.integral_mono_on hrt hi.2 hi.1 (fun s hs => (hcmp s hs).2)
    linarith

theorem p4Q2PZ37BAE_entropy_antitone (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) :
    AntitoneOn (fun s : ℝ => Ent (Single beta S A) (fun U => T beta S A s u U)) (Ici 0) := by
  intro r hr t _ hrt
  have h := p4Q2PZ37BAE_integrated_local_bound beta S A a b ha u hu r t hr hrt
  linarith

theorem p4Q2PZ37BAE_entropy_balance_zero (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) (t : ℝ) (ht : 0 ≤ t) :
    Ent (Single beta S A) (fun U => T beta S A t u U) +
      (∫ s in 0..t, Diss beta S A (T beta S A s u)) =
      Ent (Single beta S A) (fun U => u U) := by
  have h := p4Q2PZ37BAE_integrated_balance beta S A a b ha u hu 0 t le_rfl ht
  simpa only [p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply] using h

theorem p4Q2PZ37BAE_local_bound_zero (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) (t : ℝ) (ht : 0 ≤ t) :
    Ent (Single beta S A) (fun U => T beta S A t u U) +
      (∫ s in 0..t, LocalSum beta S A (T beta S A s u)) ≤
      Ent (Single beta S A) (fun U => u U) := by
  have h := (p4Q2PZ37BAE_integrated_local_bound beta S A a b ha u hu 0 t le_rfl ht).2
  simpa only [p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_log_scalar_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_log_scalar_abs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_log_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_boxLog
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_boxLog_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_potential_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_dissipation_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_drop_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_localSum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_localSum_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_orbit_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_orbit_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_time_dissipation_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_time_localSum_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_time_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_integrated_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_integrated_local_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_entropy_antitone
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_entropy_balance_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAE_local_bound_zero
