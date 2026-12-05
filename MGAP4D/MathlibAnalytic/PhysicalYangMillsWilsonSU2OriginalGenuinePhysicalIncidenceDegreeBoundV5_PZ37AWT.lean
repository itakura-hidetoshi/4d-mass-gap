import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuinePolymerLocalActivityBoundV5_PZ37AWS
import Mathlib.Tactic

/-! Volume-independent incidence bounds in the original periodic geometry.
Use all four actual boundary slots, reconstruct the based plaquette from
a physical edge, axis pair and slot, and count only distinct plaquettes.
No assumption that the periodic boundary slots are distinct is needed. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "Axis" => PeriodicHypercubicAxis
local notation "Pair" => PeriodicHypercubicAxisPair
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Step" => periodicHypercubicBoundaryStep
local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity

variable {n : ℕ}

def p4Q2PZ37AWT_slotAxis (a : Pair) (j : Fin 4) : Axis :=
  if j = 0 ∨ j = 2 then a.1.1 else a.1.2

local notation "SA" => p4Q2PZ37AWT_slotAxis

def p4Q2PZ37AWT_slots (mu : Axis) : Finset (Pair × Fin 4) :=
  Finset.univ.filter (fun aj => SA aj.1 aj.2 = mu)

local notation "Slots" => p4Q2PZ37AWT_slots

def p4Q2PZ37AWT_decode (e : Edge n) (aj : Pair × Fin 4) : Plaquette n :=
  (if aj.2 = 1 then e.1 - periodicHypercubicUnit n aj.1.1.1
    else if aj.2 = 2 then e.1 - periodicHypercubicUnit n aj.1.1.2
    else e.1, aj.1)

local notation "Decode" => p4Q2PZ37AWT_decode

def p4Q2PZ37AWT_incident [NeZero n] (e : Edge n) : Finset (Plaquette n) :=
  Finset.univ.filter (fun p => 0 < BM p e)

local notation "Inc" => p4Q2PZ37AWT_incident

def p4Q2PZ37AWT_neighbors [NeZero n] (p : Plaquette n) : Finset (Plaquette n) :=
  (Finset.univ : Finset (Fin 4)).biUnion (fun j => (Inc (Step n p j).edge).erase p)

local notation "Neighbors" => p4Q2PZ37AWT_neighbors

theorem p4Q2PZ37AWT_slot_direction (p : Plaquette n) (j : Fin 4) :
    (Step n p j).edge.2 = SA p.2 j := by
  fin_cases j <;> rfl

theorem p4Q2PZ37AWT_decode_slot (p : Plaquette n) (j : Fin 4) :
    Decode (Step n p j).edge (p.2, j) = p := by
  apply Prod.ext
  · fin_cases j <;>
      simp [p4Q2PZ37AWT_decode, periodicHypercubicShift,
        periodicHypercubicPlaquetteFirstAxis, periodicHypercubicPlaquetteSecondAxis]
  · rfl

theorem p4Q2PZ37AWT_slot_count (mu : Axis) : (Slots mu).card = 6 := by
  fin_cases mu <;> decide

theorem p4Q2PZ37AWT_incident_mem [NeZero n] (e : Edge n) (p : Plaquette n) :
    p ∈ Inc e ↔ 0 < BM p e := by
  simp [p4Q2PZ37AWT_incident]

theorem p4Q2PZ37AWT_positive_slot (p : Plaquette n) (e : Edge n)
    (h : 0 < BM p e) : ∃ j : Fin 4, (Step n p j).edge = e := by
  unfold p4Q2PZ37AWK_boundaryMultiplicity at h
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp h
  exact ⟨a.1, a.2⟩

theorem p4Q2PZ37AWT_incident_bound [NeZero n] (e : Edge n) :
    (Inc e).card ≤ 6 := by
  have hs : Inc e ⊆ (Slots e.2).image (Decode e) := by
    intro p hp
    obtain ⟨j, hj⟩ := p4Q2PZ37AWT_positive_slot p e
      ((p4Q2PZ37AWT_incident_mem e p).1 hp)
    refine Finset.mem_image.mpr ⟨(p.2, j), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (p4Q2PZ37AWT_slot_direction p j).symm.trans
        (congrArg Prod.snd hj)⟩
    · rw [← hj]
      exact p4Q2PZ37AWT_decode_slot p j
  calc
    _ ≤ ((Slots e.2).image (Decode e)).card := Finset.card_le_card hs
    _ ≤ (Slots e.2).card := Finset.card_image_le
    _ = 6 := p4Q2PZ37AWT_slot_count e.2

theorem p4Q2PZ37AWT_slot_other_bound [NeZero n] (p : Plaquette n) (j : Fin 4) :
    ((Inc (Step n p j).edge).erase p).card ≤ 5 := by
  have hp : p ∈ Inc (Step n p j).edge :=
    (p4Q2PZ37AWT_incident_mem _ _).2 (p4Q2PZ37AWO_slot_positive p j)
  have hb := p4Q2PZ37AWT_incident_bound (Step n p j).edge
  rw [Finset.card_erase_of_mem hp]
  omega

theorem p4Q2PZ37AWT_neighbor_mem [NeZero n] (p q : Plaquette n) :
    q ∈ Neighbors p ↔ q ≠ p ∧ ∃ e : Edge n, 0 < BM p e ∧ 0 < BM q e := by
  unfold p4Q2PZ37AWT_neighbors
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hj
    exact ⟨hne, (Step n p j).edge, p4Q2PZ37AWO_slot_positive p j,
      (p4Q2PZ37AWT_incident_mem _ _).1 hq⟩
  · rintro ⟨hne, e, hpe, hqe⟩
    obtain ⟨j, hj⟩ := p4Q2PZ37AWT_positive_slot p e hpe
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_erase.mpr ⟨hne, ?_⟩⟩
    exact (p4Q2PZ37AWT_incident_mem _ _).2 (by rw [hj]; exact hqe)

theorem p4Q2PZ37AWT_neighbor_bound [NeZero n] (p : Plaquette n) :
    (Neighbors p).card ≤ 20 := by
  unfold p4Q2PZ37AWT_neighbors
  calc
    _ ≤ ∑ j : Fin 4, ((Inc (Step n p j).edge).erase p).card := by
      apply Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin 4, 5 := Finset.sum_le_sum
      (fun j _ => p4Q2PZ37AWT_slot_other_bound p j)
    _ = 20 := by decide

theorem p4Q2PZ37AWT_adjacent_neighbor [NeZero n] (m : Plaquette n → ℕ)
    (p q : Plaquette n) (hne : q ≠ p) (h : p4Q2PZ37AWN_adjacent m p q) :
    q ∈ Neighbors p := by
  exact (p4Q2PZ37AWT_neighbor_mem p q).2 ⟨hne, h.2.2⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_slotAxis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_slots
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_incident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_neighbors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_slot_direction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_decode_slot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_slot_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_incident_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_positive_slot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_incident_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_slot_other_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_neighbor_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_neighbor_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWT_adjacent_neighbor
