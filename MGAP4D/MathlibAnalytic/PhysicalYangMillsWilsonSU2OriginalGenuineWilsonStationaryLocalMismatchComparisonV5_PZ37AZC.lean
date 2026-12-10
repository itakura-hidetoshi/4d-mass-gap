import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonStationaryCouplingV5_PZ37AZB
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic

/-! Local mismatch comparison for the actual stationary Wilson coupling.
Finite support of the Wilson action localizes arbitrary infinite boundary
configurations; random scan stationarity supplies the one-edge balance.
No finite global disagreement assumption, small-beta assumption, or
stationary coupling hypothesis is used in the final existence theorem. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "P" => (Cfg × Cfg)
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Supp" => p4Q2PZ37AYE_support
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "W" => p4Q2PZ37AYF_weight
local notation "Av" => p4Q2PZ37AYF_average
local notation "Rho" => p4Q2PZ37AYT_density
local notation "Mass" => p4Q2PZ37AYW_mass
local notation "C" => p4Q2PZ37AYU_influence
local notation "Coupling" => p4Q2PZ37AYW_coupling
local notation "PP" => p4Q2PZ37AYY_patchPair
local notation "Joint" => p4Q2PZ37AYY_joint
local notation "Scan" => p4Q2PZ37AZA_scan
local notation "Single" => p4Q2PZ37AYY_single
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AZC_neighbors (e : IE) : Finset IE :=
  (Supp (Inc {e})).erase e
local notation "Nbr" => p4Q2PZ37AZC_neighbors

def p4Q2PZ37AZC_bad (e : IE) : Set P := {p | p.1 e ≠ p.2 e}
local notation "Bad" => p4Q2PZ37AZC_bad

theorem p4Q2PZ37AZC_bad_measurable (e : IE) : MeasurableSet (Bad e) := by
  have h1 : Continuous (fun p : P => p.1 e) := (continuous_apply e).comp continuous_fst
  have h2 : Continuous (fun p : P => p.2 e) := (continuous_apply e).comp continuous_snd
  exact (isClosed_eq h1 h2).isOpen_compl.measurableSet

theorem p4Q2PZ37AZC_density_local (beta : ℝ) (e : IE) (A B : Cfg)
    (h : ∀ f ∈ Nbr e, A f = B f) (x : ({e} : Finset IE) → G) :
    Rho beta {e} A x = Rho beta {e} B x := by
  have hw : W beta {e} (Patch {e} A x) = W beta {e} (Patch {e} B x) := by
    apply p4Q2PZ37AYF_weight_local beta {e}
    intro f hf
    by_cases he : f ∈ ({e} : Finset IE)
    · simp only [p4Q2PZ37AYF_patch,dif_pos he]
    · have hn : f ∈ Nbr e := Finset.mem_erase.mpr
        ⟨fun hfe => he (Finset.mem_singleton.mpr hfe),hf⟩
      simp only [p4Q2PZ37AYF_patch,dif_neg he,h f hn]
  have ha : Av {e} (W beta {e}) A = Av {e} (W beta {e}) B := by
    apply p4Q2PZ37AYF_average_local {e} (Supp (Inc {e})) _ (p4Q2PZ37AYF_weight_local beta {e})
    intro f hf
    have h' := Finset.mem_sdiff.mp hf
    exact h f (Finset.mem_erase.mpr ⟨fun hfe => h'.2 (Finset.mem_singleton.mpr hfe),h'.1⟩)
  unfold p4Q2PZ37AYT_density
  rw [hw,ha]

theorem p4Q2PZ37AZC_mass_local_right (beta : ℝ) (e : IE) (A B Z : Cfg)
    (h : ∀ f ∈ Nbr e, B f = Z f) :
    Mass beta {e} A B = Mass beta {e} A Z := by
  unfold p4Q2PZ37AYW_mass p4Q2PZ37AYW_overlap
  apply integral_congr_ae
  filter_upwards [] with x
  rw [p4Q2PZ37AZC_density_local beta e B Z h x]

theorem p4Q2PZ37AZC_local_gap (beta : ℝ) (e : IE) (A B : Cfg) :
    1 - Mass beta {e} A B ≤ ∑ f ∈ (Nbr e).filter (fun f => A f ≠ B f), C beta e f := by
  let F := (Nbr e).filter (fun f => A f ≠ B f)
  let Z : Cfg := fun f => if f ∈ F then B f else A f
  have hAZ : ∀ f, f ∉ F → A f = Z f := by
    intro f hf
    simp [Z,hf]
  have hBZ : ∀ f ∈ Nbr e, B f = Z f := by
    intro f hf
    by_cases hm : A f = B f
    · simp [Z,hm]
    · have hF : f ∈ F := Finset.mem_filter.mpr ⟨hf,hm⟩
      simp [Z,hF]
  rw [p4Q2PZ37AZC_mass_local_right beta e A B Z hBZ]
  exact p4Q2PZ37AYW_gap_telescope beta e F A Z hAZ

theorem p4Q2PZ37AZC_joint_self_event (beta : ℝ) (e : IE) (p : P) :
    Joint beta {e} p (Bad e) =
      Coupling beta {e} p.1 p.2 {z | z.1 ≠ z.2} := by
  let D : Finset IE := {e}
  let T := fun z : (D → G) × (D → G) => PP D (p,z)
  have hm : Measurable T :=
    (p4Q2PZ37AYY_patchPair_measurable D).comp (measurable_const.prodMk measurable_id)
  change Joint beta D p (Bad e) = Coupling beta D p.1 p.2 _
  rw [p4Q2PZ37AYY_joint_apply,Measure.map_apply hm (p4Q2PZ37AZC_bad_measurable e)]
  congr 1
  ext z
  have he : e ∈ D := Finset.mem_singleton_self e
  have hx : T z ∈ Bad e ↔ z.1 ⟨e,he⟩ ≠ z.2 ⟨e,he⟩ := by
    simp only [T,p4Q2PZ37AZC_bad,Set.mem_setOf_eq,p4Q2PZ37AYY_patchPair,
      p4Q2PZ37AYF_patch,dif_pos he]
  have hEq : z.1 ⟨e,he⟩ = z.2 ⟨e,he⟩ ↔ z.1 = z.2 := by
    constructor
    · intro h
      funext f
      have hf : f = ⟨e,he⟩ := Subtype.ext (Finset.mem_singleton.mp f.property)
      simpa only [hf] using h
    · intro h
      exact congrFun h _
  change (T z ∈ Bad e) ↔ z.1 ≠ z.2
  exact hx.trans (not_congr hEq)

theorem p4Q2PZ37AZC_joint_other_event (beta : ℝ) (e f : IE) (h : e ≠ f) (p : P) :
    Joint beta {f} p (Bad e) = (Bad e).indicator (fun _ => (1 : ℝ≥0∞)) p := by
  let D : Finset IE := {f}
  let T := fun z : (D → G) × (D → G) => PP D (p,z)
  have hm : Measurable T :=
    (p4Q2PZ37AYY_patchPair_measurable D).comp (measurable_const.prodMk measurable_id)
  have hn : e ∉ D := fun he => h (Finset.mem_singleton.mp he)
  have hp (z : (D → G) × (D → G)) : T z ∈ Bad e ↔ p ∈ Bad e := by
    simp only [T,p4Q2PZ37AZC_bad,Set.mem_setOf_eq,p4Q2PZ37AYY_patchPair,
      p4Q2PZ37AYF_patch,dif_neg hn]
  letI := p4Q2PZ37AYW_coupling_probability beta D p.1 p.2
  change Joint beta D p (Bad e) = _
  rw [p4Q2PZ37AYY_joint_apply,Measure.map_apply hm (p4Q2PZ37AZC_bad_measurable e)]
  by_cases hb : p ∈ Bad e
  · have ht : T ⁻¹' Bad e = Set.univ := by
      ext z
      simp [Set.mem_preimage,hp z,hb]
    rw [ht,Set.indicator_of_mem hb]
    exact measure_univ
  · have ht : T ⁻¹' Bad e = ∅ := by
      ext z
      simp [Set.mem_preimage,hp z,hb]
    rw [ht,measure_empty,Set.indicator_of_notMem hb]

theorem p4Q2PZ37AZC_point_bound (beta : ℝ) (e : IE) (p : P) :
    Joint beta {e} p (Bad e) ≤
      ∑ f ∈ Nbr e, (Bad f).indicator (fun _ => ENNReal.ofReal (C beta e f)) p := by
  rw [p4Q2PZ37AZC_joint_self_event]
  have h := (p4Q2PZ37AYW_mismatch beta {e} p.1 p.2).trans
    (ENNReal.ofReal_le_ofReal (p4Q2PZ37AZC_local_gap beta e p.1 p.2))
  rw [ENNReal.ofReal_sum_of_nonneg (fun f _ => (p4Q2PZ37AYU_influence_bound beta e f).1),
    Finset.sum_filter] at h
  refine h.trans_eq ?_
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : p.1 f ≠ p.2 f
  · simp [p4Q2PZ37AZC_bad,hf]
  · simp [p4Q2PZ37AZC_bad,hf]

theorem p4Q2PZ37AZC_bind_other_event (beta : ℝ) (e f : IE) (h : e ≠ f)
    (gamma : Measure P) :
    (gamma.bind (Joint beta {f})) (Bad e) = gamma (Bad e) := by
  rw [Measure.bind_apply (p4Q2PZ37AZC_bad_measurable e) (Kernel.aemeasurable _)]
  simp_rw [p4Q2PZ37AZC_joint_other_event beta e f h]
  rw [lintegral_indicator_const (p4Q2PZ37AZC_bad_measurable e),one_mul]

theorem p4Q2PZ37AZC_bind_local_bound (beta : ℝ) (e : IE) (gamma : Measure P) :
    (gamma.bind (Joint beta {e})) (Bad e) ≤
      ∑ f ∈ Nbr e, ENNReal.ofReal (C beta e f) * gamma (Bad f) := by
  rw [Measure.bind_apply (p4Q2PZ37AZC_bad_measurable e) (Kernel.aemeasurable _)]
  calc
    _ ≤ ∫⁻ p, ∑ f ∈ Nbr e, (Bad f).indicator (fun _ => ENNReal.ofReal (C beta e f)) p ∂gamma :=
      lintegral_mono (p4Q2PZ37AZC_point_bound beta e)
    _ = _ := by
      rw [lintegral_finset_sum (Nbr e) (fun f _ =>
        measurable_const.indicator (p4Q2PZ37AZC_bad_measurable f))]
      exact Finset.sum_congr rfl (fun f _ =>
        lintegral_indicator_const (p4Q2PZ37AZC_bad_measurable f) _)

theorem p4Q2PZ37AZC_stationary_edge (beta : ℝ) (S : Finset IE) (e : IE) (he : e ∈ S)
    (gamma : Measure P) [IsProbabilityMeasure gamma]
    (hstat : gamma.bind (Scan beta S) = gamma) :
    (gamma.bind (Joint beta {e})) (Bad e) = gamma (Bad e) := by
  have hS : S.Nonempty := ⟨e,he⟩
  let v := gamma (Bad e)
  let u := fun f : IE => (gamma.bind (Joint beta {f})) (Bad e)
  have h := congrArg (fun m : Measure P => m (Bad e)) hstat
  change (gamma.bind (Scan beta S)) (Bad e) = v at h
  rw [p4Q2PZ37AZA_scan,if_pos hS,p4Q2PZ37AZA_mean_bind_right,p4Q2PZ37AZA_mean_apply] at h
  change (S.card : ℝ≥0∞)⁻¹ * (∑ f ∈ S, u f) = v at h
  have hn : (S.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have ht : (S.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hmul := congrArg (fun z : ℝ≥0∞ => (S.card : ℝ≥0∞) * z) h
  change (S.card : ℝ≥0∞) * ((S.card : ℝ≥0∞)⁻¹ * (∑ f ∈ S,u f)) =
    (S.card : ℝ≥0∞) * v at hmul
  rw [← mul_assoc, ENNReal.mul_inv_cancel hn ht,one_mul] at hmul
  have hc : (∑ f ∈ S, v) = (S.card : ℝ≥0∞) * v := by
    rw [Finset.sum_const,nsmul_eq_mul]
  have htotal : (∑ f ∈ S, u f) = ∑ f ∈ S, v := hmul.trans hc.symm
  have hothers : (∑ f ∈ S.erase e, u f) = ∑ f ∈ S.erase e, v := by
    apply Finset.sum_congr rfl
    intro f hf
    exact p4Q2PZ37AZC_bind_other_event beta e f (Finset.mem_erase.mp hf).1.symm gamma
  rw [← Finset.sum_erase_add S u he, ← Finset.sum_erase_add S (fun _ => v) he,hothers] at htotal
  have hfin : (∑ f ∈ S.erase e, v) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr (fun _ _ => measure_ne_top gamma _)
  exact (ENNReal.add_right_inj hfin).mp htotal

theorem p4Q2PZ37AZC_stationary_local_bound (beta : ℝ) (S : Finset IE) (e : IE) (he : e ∈ S)
    (gamma : ProbabilityMeasure P)
    (hstat : (gamma : Measure P).bind (Scan beta S) = (gamma : Measure P)) :
    (gamma : Measure P) (Bad e) ≤
      ∑ f ∈ Nbr e, ENNReal.ofReal (C beta e f) * (gamma : Measure P) (Bad f) := by
  rw [← p4Q2PZ37AZC_stationary_edge beta S e he (gamma : Measure P) hstat]
  exact p4Q2PZ37AZC_bind_local_bound beta e (gamma : Measure P)

theorem p4Q2PZ37AZC_genuine_coupling_comparison (beta : ℝ) (S : Finset IE) (A B : Cfg) :
    ∃ gamma : ProbabilityMeasure P,
      (gamma : Measure P).bind (Scan beta S) = (gamma : Measure P) ∧
      Measure.map Prod.fst (gamma : Measure P) = Single beta S A ∧
      Measure.map Prod.snd (gamma : Measure P) = Single beta S B ∧
      ∀ e ∈ S, (gamma : Measure P) (Bad e) ≤
        ∑ f ∈ Nbr e, ENNReal.ofReal (C beta e f) * (gamma : Measure P) (Bad f) := by
  obtain ⟨gamma,hstat,hA,hB⟩ := p4Q2PZ37AZB_stationary_coupling beta S A B
  exact ⟨gamma,hstat,hA,hB,fun e he => p4Q2PZ37AZC_stationary_local_bound beta S e he gamma hstat⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_neighbors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_bad
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_bad_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_density_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_mass_local_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_local_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_joint_self_event
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_joint_other_event
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_point_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_bind_other_event
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_bind_local_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_stationary_edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_stationary_local_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZC_genuine_coupling_comparison
