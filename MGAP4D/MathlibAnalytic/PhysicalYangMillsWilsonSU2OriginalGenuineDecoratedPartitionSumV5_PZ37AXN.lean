import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineConnectedComponentDecompositionV5_PZ37AXM
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Finite reindexing of the genuine AWY Mayer sum via the exact AXM
component partition and connected edge decorations. Decorations are
dependent functions on actual blocks, so no extraneous coordinates or
multiplicity factors arise. Empty vertex sets and isolated vertices are
retained. Local connected sums use original vertex labels; transport
to renumbered Ursell coefficients and the exponential series is separate. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

variable {k : ℕ}
local notation "V" => Fin k
local notation "ET" => (V × V)
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "OE" => p4Q2PZ37AWY_orderedEdges
local notation "Blocks" => p4Q2PZ37AXM_blocks
local notation "Piece" => p4Q2PZ37AXM_piece
local notation "Join" => p4Q2PZ37AXM_join

abbrev p4Q2PZ37AXN_Edges (H : SimpleGraph V) :=
  {E : Finset ET // E ⊆ OE H}
local notation "Edges" => p4Q2PZ37AXN_Edges

abbrev p4Q2PZ37AXN_Partition (k : ℕ) :=
  {F : Finset (Finset (Fin k)) // p4Q2PZ37AXM_partition F}
local notation "Part" => p4Q2PZ37AXN_Partition

abbrev p4Q2PZ37AXN_Local (H : SimpleGraph V) (B : Finset V) :=
  {D : Finset ET // (∀ e ∈ D, e ∈ OE H ∧ e.1 ∈ B ∧ e.2 ∈ B) ∧
    (∀ i ∈ B, ∀ j ∈ B, (EG D).Reachable i j)}
local notation "Local" => p4Q2PZ37AXN_Local

abbrev p4Q2PZ37AXN_Decoration (H : SimpleGraph V) (F : Part k) :=
  (B : {B : Finset V // B ∈ F.1}) → Local H B.1
local notation "Decor" => p4Q2PZ37AXN_Decoration

abbrev p4Q2PZ37AXN_Family (H : SimpleGraph V) :=
  Σ F : Part k, Decor H F
local notation "Family" => p4Q2PZ37AXN_Family

def p4Q2PZ37AXN_extend (H : SimpleGraph V) (x : Family H) (B : Finset V) :
    Finset ET :=
  if h : B ∈ x.1.1 then (x.2 ⟨B,h⟩).1 else ∅
local notation "Extend" => p4Q2PZ37AXN_extend

theorem p4Q2PZ37AXN_extend_mem (H : SimpleGraph V) (x : Family H)
    (B : Finset V) (hB : B ∈ x.1.1) :
    Extend H x B = (x.2 ⟨B,hB⟩).1 := by
  exact dif_pos hB

theorem p4Q2PZ37AXN_extend_decoration (H : SimpleGraph V) (x : Family H) :
    p4Q2PZ37AXM_decoration H x.1.1 (Extend H x) := by
  constructor
  · intro B hB e he
    rw [p4Q2PZ37AXN_extend_mem H x B hB] at he
    exact (x.2 ⟨B,hB⟩).2.1 e he
  · intro B hB i hi j hj
    rw [p4Q2PZ37AXN_extend_mem H x B hB]
    exact (x.2 ⟨B,hB⟩).2.2 i hi j hj

def p4Q2PZ37AXN_split (H : SimpleGraph V) (E : Edges H) : Family H :=
  ⟨⟨Blocks E.1,p4Q2PZ37AXM_blocks_partition E.1⟩,
    fun B => ⟨Piece E.1 B.1,
      (p4Q2PZ37AXM_split_decoration H E.1 E.2).1 B.1 B.2,
      (p4Q2PZ37AXM_split_decoration H E.1 E.2).2 B.1 B.2⟩⟩
local notation "Split" => p4Q2PZ37AXN_split

def p4Q2PZ37AXN_merge (H : SimpleGraph V) (x : Family H) : Edges H :=
  ⟨Join x.1.1 (Extend H x),
    p4Q2PZ37AXM_join_subset H x.1.1 (Extend H x)
      (p4Q2PZ37AXN_extend_decoration H x)⟩
local notation "Merge" => p4Q2PZ37AXN_merge

theorem p4Q2PZ37AXN_merge_split (H : SimpleGraph V) (E : Edges H) :
    Merge H (Split H E) = E := by
  apply Subtype.ext
  change Join (Blocks E.1) (Extend H (Split H E)) = E.1
  calc
    _ = Join (Blocks E.1) (Piece E.1) := by
      unfold p4Q2PZ37AXM_join
      apply Finset.biUnion_congr rfl
      intro B hB
      exact p4Q2PZ37AXN_extend_mem H (Split H E) B hB
    _ = _ := p4Q2PZ37AXM_join_split E.1

theorem p4Q2PZ37AXN_family_ext (H : SimpleGraph V) (x y : Family H)
    (hp : x.1 = y.1) (hd : ∀ B, Extend H x B = Extend H y B) : x = y := by
  rcases x with ⟨F,d⟩
  rcases y with ⟨G,e⟩
  change F = G at hp
  subst G
  apply congrArg (fun t : Decor H F => (⟨F,t⟩ : Family H))
  funext B
  apply Subtype.ext
  have hl := p4Q2PZ37AXN_extend_mem H (⟨F,d⟩ : Family H) B.1 B.2
  have hr := p4Q2PZ37AXN_extend_mem H (⟨F,e⟩ : Family H) B.1 B.2
  exact hl.symm.trans ((hd B.1).trans hr)

theorem p4Q2PZ37AXN_split_merge (H : SimpleGraph V) (x : Family H) :
    Split H (Merge H x) = x := by
  have hdec := p4Q2PZ37AXN_extend_decoration H x
  have hp : (Split H (Merge H x)).1 = x.1 := by
    apply Subtype.ext
    exact p4Q2PZ37AXM_recover_blocks H x.1.1 (Extend H x) x.1.2 hdec
  apply p4Q2PZ37AXN_family_ext H _ _ hp
  intro B
  by_cases hB : B ∈ x.1.1
  · have hB' : B ∈ (Split H (Merge H x)).1.1 := by rw [hp]; exact hB
    calc
      _ = Piece (Join x.1.1 (Extend H x)) B :=
        p4Q2PZ37AXN_extend_mem H (Split H (Merge H x)) B hB'
      _ = _ := p4Q2PZ37AXM_recover_piece H x.1.1 (Extend H x) x.1.2 hdec hB
  · have hB' : B ∉ (Split H (Merge H x)).1.1 := by rw [hp]; exact hB
    simp [p4Q2PZ37AXN_extend,hB,hB']

def p4Q2PZ37AXN_equiv (H : SimpleGraph V) : Edges H ≃ Family H where
  toFun := Split H
  invFun := Merge H
  left_inv := p4Q2PZ37AXN_merge_split H
  right_inv := p4Q2PZ37AXN_split_merge H

def p4Q2PZ37AXN_weight (H : SimpleGraph V) (x : Family H) : ℝ :=
  ∏ B : {B : Finset V // B ∈ x.1.1}, (-1 : ℝ) ^ ((x.2 B).1.card)
local notation "Weight" => p4Q2PZ37AXN_weight

theorem p4Q2PZ37AXN_sign_transport (H : SimpleGraph V) (E : Edges H) :
    (-1 : ℝ) ^ E.1.card = Weight H (p4Q2PZ37AXN_equiv H E) := by
  change (-1 : ℝ) ^ E.1.card =
    ∏ B : {B : Finset V // B ∈ Blocks E.1}, (-1 : ℝ) ^ (Piece E.1 B.1).card
  calc
    _ = ∏ B ∈ Blocks E.1, (-1 : ℝ) ^ (Piece E.1 B).card :=
      p4Q2PZ37AXM_sign_split E.1
    _ = _ := Finset.prod_subtype (Blocks E.1) (fun _ => Iff.rfl)
      (fun B => (-1 : ℝ) ^ (Piece E.1 B).card)

def p4Q2PZ37AXN_localSum (H : SimpleGraph V) (B : Finset V) : ℝ :=
  ∑ D : Local H B, (-1 : ℝ) ^ D.1.card
local notation "LocalSum" => p4Q2PZ37AXN_localSum

theorem p4Q2PZ37AXN_finite_reindex (H : SimpleGraph V) :
    (∑ E ∈ (OE H).powerset, (-1 : ℝ) ^ E.card) =
      ∑ x : Family H, Weight H x := by
  calc
    _ = ∑ E : Edges H, (-1 : ℝ) ^ E.1.card :=
      Finset.sum_subtype (OE H).powerset (fun _ => Finset.mem_powerset)
        (fun E => (-1 : ℝ) ^ E.card)
    _ = _ := Fintype.sum_equiv (p4Q2PZ37AXN_equiv H)
      (fun E : Edges H => (-1 : ℝ) ^ E.1.card) (Weight H)
      (p4Q2PZ37AXN_sign_transport H)

theorem p4Q2PZ37AXN_finite_partition_sum (H : SimpleGraph V) :
    (∑ E ∈ (OE H).powerset, (-1 : ℝ) ^ E.card) =
      ∑ F : Part k, ∏ B : {B : Finset V // B ∈ F.1}, LocalSum H B.1 := by
  rw [p4Q2PZ37AXN_finite_reindex H]
  calc
    _ = ∑ F : Part k, ∑ d : Decor H F, Weight H ⟨F,d⟩ :=
      Fintype.sum_sigma (Weight H)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro F _
      exact (Fintype.prod_sum (fun (B : {B : Finset V // B ∈ F.1})
        (D : Local H B.1) => (-1 : ℝ) ^ D.1.card)).symm

theorem p4Q2PZ37AXN_mayer_partition_sum {n : ℕ} [NeZero n]
    (gamma : V → PeriodicHypercubicPlaquette n → ℕ) :
    p4Q2PZ37AWY_pairProduct gamma =
      ∑ F : Part k, ∏ B : {B : Finset V // B ∈ F.1},
        LocalSum (p4Q2PZ37AWY_graph gamma) B.1 := by
  rw [p4Q2PZ37AWY_pair_product_expansion]
  exact p4Q2PZ37AXN_finite_partition_sum (p4Q2PZ37AWY_graph gamma)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_Edges
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_Partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_Local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_Decoration
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_Family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_extend_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_extend_decoration
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_merge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_merge_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_family_ext
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_split_merge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_equiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_sign_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_localSum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_finite_reindex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_finite_partition_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXN_mayer_partition_sum
