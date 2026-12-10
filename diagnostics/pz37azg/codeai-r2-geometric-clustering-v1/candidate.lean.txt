import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonConditionalExpectationCovarianceDecayV5_PZ37AZF
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Construct finite neighborhoods of the actual shared-plaquette interaction
graph. Derive the boundary non-reach condition from the construction, and
transport covariance decay to integer coordinate support separation.
No continuum or weak-coupling limit is asserted. -/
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
local notation "IP" => IntegerHypercubicPlaquette
local notation "Cfg" => (IE → G)
local notation "Nbr" => p4Q2PZ37AZC_neighbors
local notation "Count" => p4Q2PZ37AYU_count
local notation "Reach" => p4Q2PZ37AYV_reach
local notation "E" => p4Q2PZ37AZE_envelope
local notation "Single" => p4Q2PZ37AYY_single
local notation "Local" => p4Q2PZ37AZE_local
local notation "Q" => p4Q2PZ37AYV_rate
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Bd" => p4Q2PZ37AXY_boundary
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AZG_ball (F : Finset IE) : ℕ → Finset IE
  | 0 => F
  | n+1 => p4Q2PZ37AZG_ball F n ∪ (p4Q2PZ37AZG_ball F n).biUnion Nbr
local notation "Ball" => p4Q2PZ37AZG_ball

theorem p4Q2PZ37AZG_ball_step (F : Finset IE) (n : ℕ) :
    Ball F n ⊆ Ball F (n+1) := by
  change Ball F n ⊆ Ball F n ∪ (Ball F n).biUnion Nbr
  exact Finset.subset_union_left

theorem p4Q2PZ37AZG_ball_mono (F : Finset IE) (m n : ℕ) (h : m ≤ n) :
    Ball F m ⊆ Ball F n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact fun _ he => he
  | succ k ih =>
    exact (ih (by omega)).trans (p4Q2PZ37AZG_ball_step F (m+k))

theorem p4Q2PZ37AZG_neighbor_step (F : Finset IE) (n : ℕ) (e f : IE)
    (he : e ∈ Ball F n) (hf : f ∈ Nbr e) : f ∈ Ball F (n+1) := by
  change f ∈ Ball F n ∪ (Ball F n).biUnion Nbr
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,hf⟩)

theorem p4Q2PZ37AZG_count_neighbor (e f : IE) (hne : f ≠ e)
    (hc : Count e f ≠ 0) : f ∈ Nbr e := by
  change (p4Q2PZ37AYU_shared e f).card ≠ 0 at hc
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
  have h := Finset.mem_filter.mp hp
  change f ∈ (p4Q2PZ37AYE_support (Inc {e})).erase e
  exact Finset.mem_erase.mpr ⟨hne,Finset.mem_biUnion.mpr ⟨p,h.1,h.2⟩⟩

theorem p4Q2PZ37AZG_reach_ball (F D B : Finset IE) (k m : ℕ) (e : IE)
    (he : e ∈ Ball F m) (hr : Reach D B k e) :
    ∃ b ∈ B, b ∈ Ball F (m+k) := by
  induction k generalizing m e with
  | zero =>
    change e ∈ B at hr
    exact ⟨e,hr,he⟩
  | succ k ih =>
    obtain ⟨f,hf,hc,hr⟩ := hr
    have hnb := p4Q2PZ37AZG_count_neighbor e f (Finset.mem_erase.mp hf).1 hc
    have hstep := p4Q2PZ37AZG_neighbor_step F m e f he hnb
    obtain ⟨b,hb,hball⟩ := ih (m+1) f hstep hr
    have hi : m+1+k = m+(k+1) := by omega
    rw [hi] at hball
    exact ⟨b,hb,hball⟩

theorem p4Q2PZ37AZG_ball_boundary_nonreach (F : Finset IE) (d : ℕ)
    (e : IE) (he : e ∈ F) (k : ℕ) (hk : k < d) :
    ¬ Reach (Ball F d) (E (Ball F d)) k e := by
  intro hr
  have h0 : e ∈ Ball F 0 := he
  obtain ⟨b,hb,hball⟩ := p4Q2PZ37AZG_reach_ball F (Ball F d) (E (Ball F d)) k 0 e h0 hr
  have hb' : b ∈ Ball F k := by simpa only [Nat.zero_add] using hball
  obtain ⟨_,f,hf,hout⟩ := Finset.mem_filter.mp hb
  have hin := p4Q2PZ37AZG_neighbor_step F k b f hb' hf
  exact hout (p4Q2PZ37AZG_ball_mono F (k+1) d (by omega) hin)

theorem p4Q2PZ37AZG_shift_coordinate (x : IntegerHypercubicVertex) (a i : Fin 4) :
    x i ≤ integerHypercubicShift x a i ∧ integerHypercubicShift x a i ≤ x i + 1 := by
  change x i ≤ x i + (if i = a then 1 else 0) ∧
    x i + (if i = a then 1 else 0) ≤ x i + 1
  by_cases h : i = a
  · rw [if_pos h]
    omega
  · rw [if_neg h]
    omega

theorem p4Q2PZ37AZG_boundary_coordinate (p : IP) (j i : Fin 4) :
    p.1 i ≤ (IR p j).1 i ∧ (IR p j).1 i ≤ p.1 i + 1 := by
  fin_cases j
  · change p.1 i ≤ p.1 i ∧ p.1 i ≤ p.1 i + 1
    omega
  · exact p4Q2PZ37AZG_shift_coordinate p.1 (integerHypercubicPlaquetteFirstAxis p) i
  · exact p4Q2PZ37AZG_shift_coordinate p.1 (integerHypercubicPlaquetteSecondAxis p) i
  · change p.1 i ≤ p.1 i ∧ p.1 i ≤ p.1 i + 1
    omega

theorem p4Q2PZ37AZG_neighbor_coordinate (e f : IE) (hf : f ∈ Nbr e) (i : Fin 4) :
    |f.1 i - e.1 i| ≤ 1 := by
  change f ∈ (p4Q2PZ37AYE_support (Inc {e})).erase e at hf
  obtain ⟨_,hf⟩ := Finset.mem_erase.mp hf
  obtain ⟨p,hp,hf⟩ := Finset.mem_biUnion.mp hf
  obtain ⟨g,hg,j,hj⟩ := (p4Q2PZ37AYE_incident_mem {e} p).mp hp
  have hge : g = e := Finset.mem_singleton.mp hg
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hf
  have h1 := p4Q2PZ37AZG_boundary_coordinate p j i
  have h2 := p4Q2PZ37AZG_boundary_coordinate p k i
  rw [hj,hge] at h1
  rw [hk] at h2
  exact abs_le.mpr ⟨by omega,by omega⟩

theorem p4Q2PZ37AZG_ball_coordinate (F : Finset IE) (n : ℕ) (f : IE)
    (hf : f ∈ Ball F n) :
    ∃ e ∈ F, ∀ i : Fin 4, |f.1 i - e.1 i| ≤ (n : ℤ) := by
  induction n generalizing f with
  | zero =>
    change f ∈ F at hf
    exact ⟨f,hf,fun i => by simp⟩
  | succ n ih =>
    change f ∈ Ball F n ∪ (Ball F n).biUnion Nbr at hf
    rcases Finset.mem_union.mp hf with h | h
    · obtain ⟨e,he,hi⟩ := ih f h
      exact ⟨e,he,fun i => (hi i).trans (by omega)⟩
    · obtain ⟨g,hg,hfg⟩ := Finset.mem_biUnion.mp h
      obtain ⟨e,he,hi⟩ := ih g hg
      refine ⟨e,he,fun i => ?_⟩
      have h1 := abs_le.mp (hi i)
      have h2 := abs_le.mp (p4Q2PZ37AZG_neighbor_coordinate g f hfg i)
      exact abs_le.mpr ⟨by omega,by omega⟩

theorem p4Q2PZ37AZG_ball_subset_coordinate (F S : Finset IE) (d : ℕ)
    (hS : ∀ e ∈ F, ∀ f : IE, (∀ i : Fin 4, |f.1 i - e.1 i| ≤ (d : ℤ)) → f ∈ S) :
    Ball F d ⊆ S := by
  intro f hf
  obtain ⟨e,he,hc⟩ := p4Q2PZ37AZG_ball_coordinate F d f hf
  exact hS e he f hc

theorem p4Q2PZ37AZG_ball_disjoint_coordinate (F J : Finset IE) (d : ℕ)
    (hsep : ∀ e ∈ F, ∀ f ∈ J, ∃ i : Fin 4, (d : ℤ) < |f.1 i - e.1 i|) :
    Disjoint (Ball F d) J := by
  rw [Finset.disjoint_left]
  intro f hf hj
  obtain ⟨e,he,hc⟩ := p4Q2PZ37AZG_ball_coordinate F d f hf
  obtain ⟨i,hi⟩ := hsep e he f hj
  exact (not_lt_of_ge (hc i)) hi

theorem p4Q2PZ37AZG_ball_covariance (beta : ℝ) (S F J : Finset IE) (d : ℕ)
    (hS : Ball F d ⊆ S) (hJ : Disjoint (Ball F d) J) (A : Cfg)
    (hq : Q beta < 1) (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (MO MH : ℝ) (hMO : 0 ≤ MO) (hMH : 0 ≤ MH)
    (hO : ∀ U, |O U| ≤ MO) (hH : ∀ U, |H U| ≤ MH)
    (hlocO : Local F O) (hlocH : Local J H) :
    |(∫ U, H U * O U ∂Single beta S A) -
      (∫ U, H U ∂Single beta S A) * (∫ U, O U ∂Single beta S A)| ≤
      (2*MO*MH*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta)) := by
  have hF : F ⊆ Ball F d := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  exact p4Q2PZ37AZF_uniform_distance_covariance beta (Ball F d) S F J hS hF hJ A hq O H hOc hHc
    MO MH hMO hMH hO hH hlocO hlocH d (p4Q2PZ37AZG_ball_boundary_nonreach F d)

theorem p4Q2PZ37AZG_coordinate_covariance (beta : ℝ) (S F J : Finset IE) (d : ℕ)
    (hS : ∀ e ∈ F, ∀ f : IE, (∀ i : Fin 4, |f.1 i - e.1 i| ≤ (d : ℤ)) → f ∈ S)
    (hsep : ∀ e ∈ F, ∀ f ∈ J, ∃ i : Fin 4, (d : ℤ) < |f.1 i - e.1 i|)
    (A : Cfg) (hq : Q beta < 1) (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (MO MH : ℝ) (hMO : 0 ≤ MO) (hMH : 0 ≤ MH)
    (hO : ∀ U, |O U| ≤ MO) (hH : ∀ U, |H U| ≤ MH)
    (hlocO : Local F O) (hlocH : Local J H) :
    |(∫ U, H U * O U ∂Single beta S A) -
      (∫ U, H U ∂Single beta S A) * (∫ U, O U ∂Single beta S A)| ≤
      (2*MO*MH*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta)) := by
  exact p4Q2PZ37AZG_ball_covariance beta S F J d
    (p4Q2PZ37AZG_ball_subset_coordinate F S d hS)
    (p4Q2PZ37AZG_ball_disjoint_coordinate F J d hsep)
    A hq O H hOc hHc MO MH hMO hMH hO hH hlocO hlocH

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_ball
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_ball_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_ball_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_neighbor_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_count_neighbor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_reach_ball
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_ball_boundary_nonreach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_shift_coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_boundary_coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_neighbor_coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_ball_coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_ball_subset_coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_ball_disjoint_coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_ball_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZG_coordinate_covariance
