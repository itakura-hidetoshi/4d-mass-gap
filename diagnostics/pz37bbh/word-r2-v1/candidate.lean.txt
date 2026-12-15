import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonSingleEdgeLocalityV5_PZ37BBG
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
local notation "Single" => p4Q2PZ37AYY_single
local notation "Step" => (fun (b : ℝ) (K : Cfg → ℝ) (e : IE) => R b (Singleton.singleton e : Finset IE) K)

/-- Apply the listed single-edge refreshes from left to right. -/
theorem p4Q2PZ37BBH_word (beta : ℝ) (J : Finset IE) (w : List IE)
    (n : ℕ) (H : Cfg → ℝ) (hc : Continuous H) (hl : Local (Ball J n) H) :
    Continuous (w.foldl (Step beta) H) ∧
      Local (Ball J (n + w.length)) (w.foldl (Step beta) H) := by
  induction w generalizing n H with
  | nil => exact ⟨hc, hl⟩
  | cons e w ih =>
    have h := ih (n+1) (R beta {e} H) (p4Q2PZ37AZF_refresh_cont beta {e} H hc)
      (p4Q2PZ37BBG_ball_step beta e J n H hc hl)
    rw [List.foldl_cons, List.length_cons, show n + (w.length + 1) = n + 1 + w.length by omega]
    exact h

/-- A separated update word gives exact cancellation of the refresh residual. -/
theorem p4Q2PZ37BBH_cancel (beta : ℝ) (D S J : Finset IE) (hDS : D ⊆ S)
    (A : Cfg) (w : List IE) (hd : Disjoint D (Ball J w.length))
    (H O : Cfg → ℝ) (hc : Continuous H) (hl : Local J H) (ho : Continuous O) :
    (∫ U, w.foldl (Step beta) H U * O U ∂Single beta S A) =
      ∫ U, w.foldl (Step beta) H U * R beta D O U ∂Single beta S A := by
  obtain ⟨hK,hJ⟩ := p4Q2PZ37BBH_word beta J w 0 H hc hl
  rw [Nat.zero_add] at hJ
  let K := w.foldl (Step beta) H
  have h := p4Q2PZ37AZF_refresh_invariance beta D S hDS A
    (fun U => K U * O U) (hK.mul ho)
  have eq : R beta D (fun U => K U * O U) = (fun U => K U * R beta D O U) :=
    funext (p4Q2PZ37AZF_refresh_product beta D (Ball J w.length) hd O K ho hK hJ)
  rw [eq] at h
  exact h.symm

/-- A nonzero residual requires more than n updates if the n-ball misses D. -/
theorem p4Q2PZ37BBH_min_updates (beta : ℝ) (D S J : Finset IE) (hDS : D ⊆ S)
    (A : Cfg) (w : List IE) (n : ℕ) (hd : Disjoint D (Ball J n))
    (H O : Cfg → ℝ) (hc : Continuous H) (hl : Local J H) (ho : Continuous O)
    (hne : (∫ U, w.foldl (Step beta) H U * O U ∂Single beta S A) ≠
      ∫ U, w.foldl (Step beta) H U * R beta D O U ∂Single beta S A) :
    n < w.length := by
  by_contra! hw
  exact hne (p4Q2PZ37BBH_cancel beta D S J hDS A w
    (hd.mono_right (p4Q2PZ37AZG_ball_mono J w.length n hw)) H O hc hl ho)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBH_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBH_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBH_min_updates
