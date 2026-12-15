import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonExteriorResidualMixingV5_PZ37BBF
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
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Nbr" => p4Q2PZ37AZC_neighbors
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Law" => p4Q2PZ37AYT_law

theorem p4Q2PZ37BBG_outside (beta : ℝ) (e : IE) (J : Finset IE)
    (he : e ∉ J) (H : Cfg → ℝ) (hc : Continuous H) (hl : Local J H) :
    R beta {e} H = H := by
  funext A
  have hd : Disjoint ({e} : Finset IE) J := Finset.disjoint_singleton_left.mpr he
  have hp := p4Q2PZ37AZF_refresh_product beta {e} J hd (fun _ => 1) H
    continuous_const hc hl A
  letI := p4Q2PZ37AYY_single_probability beta {e} A
  simpa [p4Q2PZ37AZF_refresh] using hp

theorem p4Q2PZ37BBG_single_support (beta : ℝ) (e : IE) (J : Finset IE)
    (H : Cfg → ℝ) (hc : Continuous H) (hl : Local J H) :
    Local (J.erase e ∪ Nbr e) (R beta {e} H) := by
  intro A B h
  have hn : ∀ f ∈ Nbr e, A f = B f := fun f hf => h f (Finset.mem_union_right _ hf)
  have hw : Law beta {e} A = Law beta {e} B := by
    have hr := funext (p4Q2PZ37AZC_density_local beta e A B hn)
    unfold p4Q2PZ37AYT_law
    rw [hr]
  have hp (Z : Cfg) : Continuous (Patch {e} Z) := by
    have hm : Continuous (fun x : ({e} : Finset IE) → G => (Z,x)) :=
      continuous_const.prodMk continuous_id
    exact (p4Q2PZ37AYF_patch_cont {e}).comp hm
  unfold p4Q2PZ37AZF_refresh p4Q2PZ37AYY_single
  rw [integral_map_of_stronglyMeasurable (hp A).measurable hc.stronglyMeasurable,
      integral_map_of_stronglyMeasurable (hp B).measurable hc.stronglyMeasurable, hw]
  apply integral_congr_ae
  filter_upwards [] with x
  apply hl
  intro f hf
  by_cases he : f ∈ ({e} : Finset IE)
  · simp only [p4Q2PZ37AYF_patch, dif_pos he]
  · have hne : f ≠ e := fun hfe => he (Finset.mem_singleton.mpr hfe)
    have heq := h f (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne,hf⟩))
    simp only [p4Q2PZ37AYF_patch, dif_neg he, heq]

theorem p4Q2PZ37BBG_ball_step (beta : ℝ) (e : IE) (J : Finset IE) (n : ℕ)
    (H : Cfg → ℝ) (hc : Continuous H) (hl : Local (Ball J n) H) :
    Local (Ball J (n+1)) (R beta {e} H) := by
  by_cases he : e ∈ Ball J n
  · intro A B h
    apply p4Q2PZ37BBG_single_support beta e (Ball J n) H hc hl A B
    intro f hf
    rcases Finset.mem_union.mp hf with ha | hb
    · exact h f (p4Q2PZ37AZG_ball_step J n (Finset.mem_erase.mp ha).2)
    · exact h f (p4Q2PZ37AZG_neighbor_step J n e f he hb)
  · rw [p4Q2PZ37BBG_outside beta e (Ball J n) he H hc hl]
    exact fun A B h => hl A B (fun f hf => h f (p4Q2PZ37AZG_ball_step J n hf))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBG_outside
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBG_single_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBG_ball_step
