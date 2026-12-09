import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonConditionalMinorizationV5_PZ37AYT
import Mathlib.Tactic

/-! Boundary influence of the actual integer Wilson one-link conditional.
Count shared plaquettes rather than the whole incident action. Compare
the unnormalized weights, normalizers and normalized laws, then bound
each event influence and every finite row sum. This proves a candidate
Dobrushin row criterion, not global Gibbs mixing or a continuum gap. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "IP" => IntegerHypercubicPlaquette
local notation "Cfg" => (IE → G)
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Bd" => p4Q2PZ37AXY_boundary
local notation "Act" => p4Q2PZ37AYE_action
local notation "Hol" => p4Q2PZ37AYE_holonomy
local notation "En" => specialUnitaryWilsonPlaquetteEnergy 2
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "H" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "W" => p4Q2PZ37AYF_weight
local notation "Rho" => p4Q2PZ37AYT_density
local notation "Law" => p4Q2PZ37AYT_law
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AYU_shared (e f : IE) : Finset IP :=
  (Inc {e}).filter (fun p => f ∈ Bd p)
local notation "Shared" => p4Q2PZ37AYU_shared

def p4Q2PZ37AYU_count (e f : IE) : ℕ := (Shared e f).card
local notation "Count" => p4Q2PZ37AYU_count

theorem p4Q2PZ37AYU_single_incident_bound (e : IE) : (Inc {e}).card ≤ 6 := by
  unfold p4Q2PZ37AYE_incident
  rw [Finset.singleton_biUnion]
  exact Finset.card_image_le.trans (p4Q2PZ37AWT_slot_count e.2).le

theorem p4Q2PZ37AYU_other_boundary_bound (e : IE) (p : IP)
    (hp : p ∈ Inc {e}) : ((Bd p).erase e).card ≤ 3 := by
  obtain ⟨g,hg,j,hj⟩ := (p4Q2PZ37AYE_incident_mem {e} p).mp hp
  have hge : g = e := Finset.mem_singleton.mp hg
  have he : e ∈ Bd p := by
    rw [← hge, ← hj]
    exact p4Q2PZ37AXY_boundary_mem p j
  have hcard : (Bd p).card ≤ 4 := by
    unfold p4Q2PZ37AXY_boundary
    calc
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 4 := by simp
  rw [Finset.card_erase_of_mem he]
  omega

theorem p4Q2PZ37AYU_row_count (e : IE) (S : Finset IE) :
    (∑ f ∈ S.erase e, Count e f) ≤ 18 := by
  have hsum (f : IE) : Count e f =
      ∑ p ∈ Inc {e}, if f ∈ Bd p then 1 else 0 := by
    unfold p4Q2PZ37AYU_count p4Q2PZ37AYU_shared
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  calc
    _ = ∑ f ∈ S.erase e, ∑ p ∈ Inc {e}, if f ∈ Bd p then 1 else 0 :=
      Finset.sum_congr rfl (fun f _ => hsum f)
    _ = ∑ p ∈ Inc {e}, ∑ f ∈ S.erase e, if f ∈ Bd p then 1 else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _p ∈ Inc {e}, 3 := by
      apply Finset.sum_le_sum
      intro p hp
      have hsub : ((S.erase e).filter (fun f => f ∈ Bd p)) ⊆ (Bd p).erase e := by
        intro f hf
        have h := Finset.mem_filter.mp hf
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h.1).1,h.2⟩
      rw [← Finset.sum_filter,← Finset.card_eq_sum_ones]
      exact (Finset.card_le_card hsub).trans (p4Q2PZ37AYU_other_boundary_bound e p hp)
    _ = (Inc {e}).card * 3 := by simp
    _ ≤ 18 := by have h := p4Q2PZ37AYU_single_incident_bound e; omega

theorem p4Q2PZ37AYU_patch_agreement (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) (x : ({e} : Finset IE) → G)
    (g : IE) (hg : g ≠ f) : Patch {e} A x g = Patch {e} B x g := by
  by_cases he : g ∈ ({e} : Finset IE)
  · simp only [p4Q2PZ37AYF_patch,dif_pos he]
  · simp only [p4Q2PZ37AYF_patch,dif_neg he,hAB g hg]

theorem p4Q2PZ37AYU_action_cancel (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) :
    Act (Inc {e}) A - Act (Inc {e}) B =
      Act (Shared e f) A - Act (Shared e f) B := by
  unfold p4Q2PZ37AYE_action
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro p hp hn
  have hf : f ∉ Bd p := fun h =>
    hn (Finset.mem_filter.mpr ⟨hp,h⟩)
  have he (j : Fin 4) : A (IR p j) = B (IR p j) :=
    hAB _ (fun h => hf (h ▸ p4Q2PZ37AXY_boundary_mem p j))
  have hh : Hol A p = Hol B p := by
    unfold p4Q2PZ37AYE_holonomy
    rw [he 0,he 1,he 2,he 3]
  rw [hh,sub_self]

theorem p4Q2PZ37AYU_action_difference (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) (x : ({e} : Finset IE) → G) :
    |Act (Inc {e}) (Patch {e} A x) - Act (Inc {e}) (Patch {e} B x)| ≤
      2 * (Count e f : ℝ) := by
  rw [p4Q2PZ37AYU_action_cancel e f _ _
    (p4Q2PZ37AYU_patch_agreement e f A B hAB x)]
  exact p4Q2PZ37AYT_action_difference (Shared e f) _ _

def p4Q2PZ37AYU_small (beta : ℝ) (e f : IE) : ℝ :=
  Real.exp (-(2 * |beta| * (Count e f : ℝ)))
local notation "Small" => p4Q2PZ37AYU_small

theorem p4Q2PZ37AYU_weight_compare (beta : ℝ) (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) (x : ({e} : Finset IE) → G) :
    Small beta e f * W beta {e} (Patch {e} B x) ≤ W beta {e} (Patch {e} A x) := by
  have h := p4Q2PZ37AYU_action_difference e f A B hAB x
  have hh : |beta * (Act (Inc {e}) (Patch {e} A x) -
      Act (Inc {e}) (Patch {e} B x))| ≤ 2 * |beta| * (Count e f : ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ |beta| * (2 * (Count e f : ℝ)) := mul_le_mul_of_nonneg_left h (abs_nonneg beta)
      _ = _ := by ring
  have hu := (abs_le.mp hh).2
  unfold p4Q2PZ37AYU_small p4Q2PZ37AYF_weight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hu]

theorem p4Q2PZ37AYU_normalizer_compare (beta : ℝ) (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) :
    Small beta e f * Av {e} (W beta {e}) B ≤ Av {e} (W beta {e}) A := by
  let D : Finset IE := {e}
  letI := p4Q2PZ37AYF_haar_probability D
  have hcont (C : Cfg) : Continuous (fun y : D → G => W beta D (Patch D C y)) :=
    (p4Q2PZ37AYF_weight_cont beta D).comp
      ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
  have hint (C : Cfg) : Integrable (fun y : D → G => W beta D (Patch D C y)) (H D) :=
    (hcont C).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono ((hint B).const_mul (Small beta e f)) (hint A)
    (fun y => p4Q2PZ37AYU_weight_compare beta e f A B hAB y)
  rw [integral_const_mul] at h
  exact h

def p4Q2PZ37AYU_floor (beta : ℝ) (e f : IE) : ℝ :=
  Real.exp (-(4 * |beta| * (Count e f : ℝ)))
local notation "Floor" => p4Q2PZ37AYU_floor

theorem p4Q2PZ37AYU_floor_bounds (beta : ℝ) (e f : IE) :
    0 < Floor beta e f ∧ Floor beta e f ≤ 1 := by
  unfold p4Q2PZ37AYU_floor
  refine ⟨Real.exp_pos _,?_⟩
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by positivity))

theorem p4Q2PZ37AYU_density_compare (beta : ℝ) (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) (x : ({e} : Finset IE) → G) :
    Floor beta e f * Rho beta {e} B x ≤ Rho beta {e} A x := by
  let d := Small beta e f
  let wA := W beta {e} (Patch {e} A x)
  let wB := W beta {e} (Patch {e} B x)
  let zA := Av {e} (W beta {e}) A
  let zB := Av {e} (W beta {e}) B
  have hd : 0 < d := Real.exp_pos _
  have hwA : 0 < wA := Real.exp_pos _
  have hwB : 0 < wB := Real.exp_pos _
  have hzA : 0 < zA := p4Q2PZ37AYF_normalizer_pos beta {e} A
  have hzB : 0 < zB := p4Q2PZ37AYF_normalizer_pos beta {e} B
  have h1 : d*wB ≤ wA := p4Q2PZ37AYU_weight_compare beta e f A B hAB x
  have h2 : d*zA ≤ zB := p4Q2PZ37AYU_normalizer_compare beta e f B A
    (fun g hg => (hAB g hg).symm)
  have hfloor : Floor beta e f = d*d := by
    unfold d p4Q2PZ37AYU_floor p4Q2PZ37AYU_small
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfloor]
  change d*d*(wB/zB) ≤ wA/zA
  apply (le_div_iff₀ hzA).2
  calc
    _ = (d*d*wB*zA)/zB := by ring
    _ ≤ wA := (div_le_iff₀ hzB).2 (by
      calc
        _ = (d*wB)*(d*zA) := by ring
        _ ≤ wA*zB := mul_le_mul h1 h2 (mul_nonneg hd.le hzA.le) hwA.le)

theorem p4Q2PZ37AYU_law_compare (beta : ℝ) (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) :
    ENNReal.ofReal (Floor beta e f) • Law beta {e} B ≤ Law beta {e} A := by
  unfold p4Q2PZ37AYT_law p4Q2PZ37AYJ_weighted
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  apply ae_of_all
  intro x
  change ENNReal.ofReal (Floor beta e f) * ENNReal.ofReal (Rho beta {e} B x) ≤
    ENNReal.ofReal (Rho beta {e} A x)
  rw [← ENNReal.ofReal_mul (p4Q2PZ37AYU_floor_bounds beta e f).1.le]
  exact ENNReal.ofReal_le_ofReal (p4Q2PZ37AYU_density_compare beta e f A B hAB x)

def p4Q2PZ37AYU_influence (beta : ℝ) (e f : IE) : ℝ :=
  1 - Floor beta e f
local notation "C" => p4Q2PZ37AYU_influence

theorem p4Q2PZ37AYU_event_influence (beta : ℝ) (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) (s : Set (({e} : Finset IE) → G)) :
    |(Law beta {e} A s).toReal - (Law beta {e} B s).toReal| ≤ C beta e f := by
  letI := p4Q2PZ37AYT_law_probability beta {e} A
  letI := p4Q2PZ37AYT_law_probability beta {e} B
  have hd := p4Q2PZ37AYU_floor_bounds beta e f
  have h1 := ENNReal.toReal_mono (measure_ne_top (Law beta {e} A) s)
    (Measure.le_iff'.mp (p4Q2PZ37AYU_law_compare beta e f A B hAB) s)
  have h2 := ENNReal.toReal_mono (measure_ne_top (Law beta {e} B) s)
    (Measure.le_iff'.mp (p4Q2PZ37AYU_law_compare beta e f B A (fun g hg => (hAB g hg).symm)) s)
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.1.le] at h1 h2
  have ha : (Law beta {e} A s).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono (measure_ne_top (Law beta {e} A) Set.univ)
      (measure_mono (Set.subset_univ s))
    simpa only [measure_univ,ENNReal.toReal_one] using h
  have hb : (Law beta {e} B s).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono (measure_ne_top (Law beta {e} B) Set.univ)
      (measure_mono (Set.subset_univ s))
    simpa only [measure_univ,ENNReal.toReal_one] using h
  unfold p4Q2PZ37AYU_influence
  have hpa := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr ha)
  have hpb := mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hb)
  exact abs_le.mpr ⟨by nlinarith only [h1,hpb],by nlinarith only [h2,hpa]⟩

theorem p4Q2PZ37AYU_influence_bound (beta : ℝ) (e f : IE) :
    0 ≤ C beta e f ∧ C beta e f ≤ 4 * |beta| * (Count e f : ℝ) := by
  refine ⟨sub_nonneg.mpr (p4Q2PZ37AYU_floor_bounds beta e f).2,?_⟩
  unfold p4Q2PZ37AYU_influence p4Q2PZ37AYU_floor
  linarith only [Real.add_one_le_exp (-(4 * |beta| * (Count e f : ℝ)))]

theorem p4Q2PZ37AYU_nonadjacent_zero (beta : ℝ) (e f : IE)
    (h : Count e f = 0) : C beta e f = 0 := by
  simp [p4Q2PZ37AYU_influence,p4Q2PZ37AYU_floor,h]

theorem p4Q2PZ37AYU_row_bound (beta : ℝ) (e : IE) (S : Finset IE) :
    (∑ f ∈ S.erase e, C beta e f) ≤ 72 * |beta| := by
  have hN := p4Q2PZ37AYU_row_count e S
  have hR : (∑ f ∈ S.erase e, (Count e f : ℝ)) ≤ 18 := by
    exact_mod_cast hN
  calc
    _ ≤ ∑ f ∈ S.erase e, 4 * |beta| * (Count e f : ℝ) :=
      Finset.sum_le_sum (fun f _ => (p4Q2PZ37AYU_influence_bound beta e f).2)
    _ = 4 * |beta| * (∑ f ∈ S.erase e, (Count e f : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ 4 * |beta| * 18 := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = 72 * |beta| := by ring

theorem p4Q2PZ37AYU_dobrushin (beta : ℝ) (hbeta : |beta| < 1/72) (e : IE) (S : Finset IE) :
    (∑ f ∈ S.erase e, C beta e f) < 1 :=
  (p4Q2PZ37AYU_row_bound beta e S).trans_lt (by linarith only [hbeta])

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_shared
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_single_incident_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_other_boundary_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_row_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_patch_agreement
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_action_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_action_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_small
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_weight_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_normalizer_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_floor_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_density_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_law_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_influence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_event_influence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_influence_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_nonadjacent_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_row_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYU_dobrushin
