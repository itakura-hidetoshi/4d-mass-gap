import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineFullClusterAbsoluteSumV5_PZ37AXL
import Mathlib.Tactic

/-! Exact finite connected-component decomposition of AWY ordered edge sets.
Blocks contain all vertices, including isolated vertices. Local edge families
retain the original labels, not just sizes or polymer profiles. Both
reconstruction directions and signed-weight factorization are the first
combinatorial step towards the exponential formula; no series identity yet. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

variable {k : ℕ}
local notation "V" => Fin k
local notation "EType" => (V × V)
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "OE" => p4Q2PZ37AWY_orderedEdges

def p4Q2PZ37AXM_block (E : Finset EType) (i : V) : Finset V :=
  Finset.univ.filter (fun j => (EG E).Reachable i j)
local notation "Block" => p4Q2PZ37AXM_block

def p4Q2PZ37AXM_blocks (E : Finset EType) : Finset (Finset V) :=
  Finset.univ.image (Block E)
local notation "Blocks" => p4Q2PZ37AXM_blocks

theorem p4Q2PZ37AXM_mem_block (E : Finset EType) (i j : V) :
    j ∈ Block E i ↔ (EG E).Reachable i j := by
  simp [p4Q2PZ37AXM_block]

theorem p4Q2PZ37AXM_self_mem (E : Finset EType) (i : V) : i ∈ Block E i := by
  exact (p4Q2PZ37AXM_mem_block E i i).2 ⟨SimpleGraph.Walk.nil⟩

theorem p4Q2PZ37AXM_block_eq (E : Finset EType) {i j : V}
    (h : (EG E).Reachable i j) : Block E i = Block E j := by
  ext v
  rw [p4Q2PZ37AXM_mem_block, p4Q2PZ37AXM_mem_block]
  exact ⟨fun hv => h.symm.trans hv, fun hv => h.trans hv⟩

theorem p4Q2PZ37AXM_block_member (E : Finset EType) (i : V) :
    Block E i ∈ Blocks E := by
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem p4Q2PZ37AXM_block_nonempty (E : Finset EType) (B : Finset V)
    (hB : B ∈ Blocks E) : B.Nonempty := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
  exact ⟨i,p4Q2PZ37AXM_self_mem E i⟩

theorem p4Q2PZ37AXM_unique_block (E : Finset EType) {B : Finset V}
    (hB : B ∈ Blocks E) {i : V} (hi : i ∈ B) : B = Block E i := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hB
  exact p4Q2PZ37AXM_block_eq E ((p4Q2PZ37AXM_mem_block E j i).1 hi)

theorem p4Q2PZ37AXM_block_disjoint (E : Finset EType) {B C : Finset V}
    (hB : B ∈ Blocks E) (hC : C ∈ Blocks E) (hne : B ≠ C) :
    Disjoint B C := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact hne ((p4Q2PZ37AXM_unique_block E hB hi).trans
    (p4Q2PZ37AXM_unique_block E hC hj).symm)

theorem p4Q2PZ37AXM_edge_reach (H : SimpleGraph V) (E : Finset EType)
    (hE : E ⊆ OE H) {e : EType} (he : e ∈ E) :
    (EG E).Reachable e.1 e.2 := by
  have hlt := ((p4Q2PZ37AWY_ordered_mem H e).1 (hE he)).1
  have ha : (EG E).Adj e.1 e.2 := by
    change e.1 ≠ e.2 ∧ ((e.1,e.2) ∈ E ∨ (e.2,e.1) ∈ E)
    exact ⟨ne_of_lt hlt,Or.inl he⟩
  exact ha.reachable

def p4Q2PZ37AXM_piece (E : Finset EType) (B : Finset V) : Finset EType :=
  E.filter (fun e => e.1 ∈ B)
local notation "Piece" => p4Q2PZ37AXM_piece

theorem p4Q2PZ37AXM_piece_endpoints (H : SimpleGraph V) (E : Finset EType)
    (hE : E ⊆ OE H) {B : Finset V} (hB : B ∈ Blocks E)
    {e : EType} (he : e ∈ Piece E B) :
    e ∈ OE H ∧ e.1 ∈ B ∧ e.2 ∈ B := by
  obtain ⟨heE,heB⟩ := Finset.mem_filter.mp he
  have hb := p4Q2PZ37AXM_unique_block E hB heB
  refine ⟨hE heE,heB,?_⟩
  rw [hb]
  exact (p4Q2PZ37AXM_mem_block E e.1 e.2).2
    (p4Q2PZ37AXM_edge_reach H E hE heE)

theorem p4Q2PZ37AXM_piece_adj (E : Finset EType) (B : Finset V)
    {i j : V} (hi : i ∈ B) (hj : j ∈ B) (h : (EG E).Adj i j) :
    (EG (Piece E B)).Adj i j := by
  change i ≠ j ∧ ((i,j) ∈ E ∨ (j,i) ∈ E) at h
  change i ≠ j ∧ ((i,j) ∈ Piece E B ∨ (j,i) ∈ Piece E B)
  refine ⟨h.1,?_⟩
  rcases h.2 with he | he
  · exact Or.inl (Finset.mem_filter.mpr ⟨he,hi⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨he,hj⟩)

theorem p4Q2PZ37AXM_walk_piece (E : Finset EType) (r : V)
    {i j : V} (p : (EG E).Walk i j) :
    i ∈ Block E r → (EG (Piece E (Block E r))).Reachable i j := by
  induction p with
  | nil => intro _; exact ⟨SimpleGraph.Walk.nil⟩
  | @cons u v w h p ih =>
    intro hu
    have hv : v ∈ Block E r := (p4Q2PZ37AXM_mem_block E r v).2
      (((p4Q2PZ37AXM_mem_block E r u).1 hu).trans h.reachable)
    exact (p4Q2PZ37AXM_piece_adj E (Block E r) hu hv h).reachable.trans (ih hv)

theorem p4Q2PZ37AXM_piece_connected (E : Finset EType) {B : Finset V}
    (hB : B ∈ Blocks E) {i j : V} (hi : i ∈ B) (hj : j ∈ B) :
    (EG (Piece E B)).Reachable i j := by
  have hb := p4Q2PZ37AXM_unique_block E hB hi
  rw [hb] at hj ⊢
  obtain ⟨p⟩ := (p4Q2PZ37AXM_mem_block E i j).1 hj
  exact p4Q2PZ37AXM_walk_piece E i p (p4Q2PZ37AXM_self_mem E i)

def p4Q2PZ37AXM_join (F : Finset (Finset V)) (D : Finset V → Finset EType) :
    Finset EType := F.biUnion D
local notation "Join" => p4Q2PZ37AXM_join

theorem p4Q2PZ37AXM_join_split (E : Finset EType) :
    Join (Blocks E) (Piece E) = E := by
  ext e
  change e ∈ (Blocks E).biUnion (Piece E) ↔ e ∈ E
  constructor
  · intro he
    obtain ⟨B,_,h⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp h).1
  · intro he
    exact Finset.mem_biUnion.mpr ⟨Block E e.1,p4Q2PZ37AXM_block_member E e.1,
      Finset.mem_filter.mpr ⟨he,p4Q2PZ37AXM_self_mem E e.1⟩⟩

theorem p4Q2PZ37AXM_piece_disjoint (E : Finset EType) :
    (↑(Blocks E) : Set (Finset V)).PairwiseDisjoint (Piece E) := by
  intro B hB C hC hne
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact Finset.disjoint_left.mp (p4Q2PZ37AXM_block_disjoint E hB hC hne)
    (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2

theorem p4Q2PZ37AXM_card_split (E : Finset EType) :
    E.card = ∑ B ∈ Blocks E, (Piece E B).card := by
  calc
    E.card = (Join (Blocks E) (Piece E)).card :=
      congrArg Finset.card (p4Q2PZ37AXM_join_split E).symm
    _ = _ := Finset.card_biUnion (p4Q2PZ37AXM_piece_disjoint E)

theorem p4Q2PZ37AXM_sign_sum {A : Type} (F : Finset A) (d : A → ℕ) :
    (-1 : ℝ) ^ (∑ a ∈ F, d a) = ∏ a ∈ F, (-1 : ℝ) ^ d a := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

theorem p4Q2PZ37AXM_sign_split (E : Finset EType) :
    (-1 : ℝ) ^ E.card = ∏ B ∈ Blocks E, (-1 : ℝ) ^ (Piece E B).card := by
  rw [p4Q2PZ37AXM_card_split E]
  exact p4Q2PZ37AXM_sign_sum (Blocks E) (fun B => (Piece E B).card)

def p4Q2PZ37AXM_partition (F : Finset (Finset V)) : Prop :=
  (∀ i : V, ∃ B ∈ F, i ∈ B) ∧
  (∀ B ∈ F, B.Nonempty) ∧
  (∀ B ∈ F, ∀ C ∈ F, ∀ i ∈ B, i ∈ C → B = C)
local notation "Partition" => p4Q2PZ37AXM_partition

theorem p4Q2PZ37AXM_blocks_partition (E : Finset EType) : Partition (Blocks E) := by
  refine ⟨fun i => ⟨Block E i,p4Q2PZ37AXM_block_member E i,p4Q2PZ37AXM_self_mem E i⟩,
    p4Q2PZ37AXM_block_nonempty E,?_⟩
  intro B hB C hC i hi hj
  exact (p4Q2PZ37AXM_unique_block E hB hi).trans (p4Q2PZ37AXM_unique_block E hC hj).symm

def p4Q2PZ37AXM_decoration (H : SimpleGraph V) (F : Finset (Finset V))
    (D : Finset V → Finset EType) : Prop :=
  (∀ B ∈ F, ∀ e ∈ D B, e ∈ OE H ∧ e.1 ∈ B ∧ e.2 ∈ B) ∧
  (∀ B ∈ F, ∀ i ∈ B, ∀ j ∈ B, (EG (D B)).Reachable i j)
local notation "Decoration" => p4Q2PZ37AXM_decoration

theorem p4Q2PZ37AXM_split_decoration (H : SimpleGraph V) (E : Finset EType)
    (hE : E ⊆ OE H) : Decoration H (Blocks E) (Piece E) := by
  refine ⟨?_,?_⟩
  · intro B hB e he
    exact p4Q2PZ37AXM_piece_endpoints H E hE hB he
  · intro B hB i hi j hj
    exact p4Q2PZ37AXM_piece_connected E hB hi hj

theorem p4Q2PZ37AXM_join_subset (H : SimpleGraph V) (F : Finset (Finset V))
    (D : Finset V → Finset EType) (hD : Decoration H F D) : Join F D ⊆ OE H := by
  intro e he
  obtain ⟨B,hB,h⟩ := Finset.mem_biUnion.mp he
  exact (hD.1 B hB e h).1

theorem p4Q2PZ37AXM_join_closed (H : SimpleGraph V) (F : Finset (Finset V))
    (D : Finset V → Finset EType) (hF : Partition F) (hD : Decoration H F D)
    {B : Finset V} (hB : B ∈ F) {i j : V}
    (hi : i ∈ B) (h : (EG (Join F D)).Adj i j) : j ∈ B := by
  change i ≠ j ∧ ((i,j) ∈ Join F D ∨ (j,i) ∈ Join F D) at h
  rcases h.2 with he | he
  · obtain ⟨C,hC,heC⟩ := Finset.mem_biUnion.mp he
    obtain ⟨_,hic,hjc⟩ := hD.1 C hC (i,j) heC
    have hb := hF.2.2 B hB C hC i hi hic
    rw [hb]; exact hjc
  · obtain ⟨C,hC,heC⟩ := Finset.mem_biUnion.mp he
    obtain ⟨_,hjc,hic⟩ := hD.1 C hC (j,i) heC
    have hb := hF.2.2 B hB C hC i hi hic
    rw [hb]; exact hjc

theorem p4Q2PZ37AXM_walk_closed (H : SimpleGraph V) (F : Finset (Finset V))
    (D : Finset V → Finset EType) (hF : Partition F) (hD : Decoration H F D)
    {B : Finset V} (hB : B ∈ F) {i j : V}
    (p : (EG (Join F D)).Walk i j) : i ∈ B → j ∈ B := by
  induction p with
  | nil => exact id
  | cons h p ih =>
    intro hi
    exact ih (p4Q2PZ37AXM_join_closed H F D hF hD hB hi h)

theorem p4Q2PZ37AXM_recover_block (H : SimpleGraph V) (F : Finset (Finset V))
    (D : Finset V → Finset EType) (hF : Partition F) (hD : Decoration H F D)
    {B : Finset V} (hB : B ∈ F) {i : V} (hi : i ∈ B) :
    Block (Join F D) i = B := by
  ext j
  rw [p4Q2PZ37AXM_mem_block]
  constructor
  · rintro ⟨p⟩
    exact p4Q2PZ37AXM_walk_closed H F D hF hD hB p hi
  · intro hj
    have hle : EG (D B) ≤ EG (Join F D) := by
      intro u v h
      change u ≠ v ∧ ((u,v) ∈ D B ∨ (v,u) ∈ D B) at h
      change u ≠ v ∧ ((u,v) ∈ Join F D ∨ (v,u) ∈ Join F D)
      refine ⟨h.1,?_⟩
      rcases h.2 with h | h
      · exact Or.inl (Finset.mem_biUnion.mpr ⟨B,hB,h⟩)
      · exact Or.inr (Finset.mem_biUnion.mpr ⟨B,hB,h⟩)
    exact (hD.2 B hB i hi j hj).mono hle

theorem p4Q2PZ37AXM_recover_blocks (H : SimpleGraph V) (F : Finset (Finset V))
    (D : Finset V → Finset EType) (hF : Partition F) (hD : Decoration H F D) :
    Blocks (Join F D) = F := by
  ext B
  constructor
  · intro hB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨C,hC,hi⟩ := hF.1 i
    rw [p4Q2PZ37AXM_recover_block H F D hF hD hC hi]
    exact hC
  · intro hB
    obtain ⟨i,hi⟩ := hF.2.1 B hB
    rw [← p4Q2PZ37AXM_recover_block H F D hF hD hB hi]
    exact p4Q2PZ37AXM_block_member (Join F D) i

theorem p4Q2PZ37AXM_recover_piece (H : SimpleGraph V) (F : Finset (Finset V))
    (D : Finset V → Finset EType) (hF : Partition F) (hD : Decoration H F D)
    {B : Finset V} (hB : B ∈ F) : Piece (Join F D) B = D B := by
  ext e
  constructor
  · intro he
    obtain ⟨hj,hi⟩ := Finset.mem_filter.mp he
    obtain ⟨C,hC,heC⟩ := Finset.mem_biUnion.mp hj
    have hb := hF.2.2 B hB C hC e.1 hi (hD.1 C hC e heC).2.1
    rw [hb]; exact heC
  · intro he
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B,hB,he⟩,
      (hD.1 B hB e he).2.1⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_blocks
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_mem_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_self_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_block_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_block_member
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_block_nonempty
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_unique_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_block_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_edge_reach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_piece
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_piece_endpoints
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_piece_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_walk_piece
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_piece_connected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_join
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_join_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_piece_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_card_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_sign_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_sign_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_blocks_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_decoration
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_split_decoration
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_join_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_join_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_walk_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_recover_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_recover_blocks
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXM_recover_piece
