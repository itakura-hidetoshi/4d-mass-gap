import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineUrsellLabelTransportV5_PZ37AXO
import Mathlib.Tactic

/-! Finite labelled exponential formula: disjoint partition slots give an
actual equivalence on all finite polymer labels, with repetitions retained.
Factor each label sum through AXO's genuine connected coefficient.
Normalize ordered blocks by d! and the original labels by k!, including
the empty partition. Grouping ordered partitions by positive size profile
and passage to infinite series remain separate obligations. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

variable {k : ℕ}
local notation "Part" => p4Q2PZ37AXN_Partition
local notation "Vertex" => p4Q2PZ37AXO_vertex
local notation "Ord" => p4Q2PZ37AXO_order
abbrev p4Q2PZ37AXP_Blocks (F : Part k) := {B : Finset (Fin k) // B ∈ F.1}
local notation "Blocks" => p4Q2PZ37AXP_Blocks

abbrev p4Q2PZ37AXP_Slots (F : Part k) := Σ B : Blocks F, Fin B.1.card
local notation "Slots" => p4Q2PZ37AXP_Slots

def p4Q2PZ37AXP_slotVertex (F : Part k) (x : Slots F) : Fin k :=
  Vertex x.1.1 x.2

theorem p4Q2PZ37AXP_slot_bijective (F : Part k) :
    Function.Bijective (p4Q2PZ37AXP_slotVertex F) := by
  constructor
  · rintro ⟨B,i⟩ ⟨C,j⟩ h
    change Vertex B.1 i = Vertex C.1 j at h
    have hi := p4Q2PZ37AXO_vertex_mem B.1 i
    have hj : Vertex B.1 i ∈ C.1 := by
      rw [h]
      exact p4Q2PZ37AXO_vertex_mem C.1 j
    have hBC : B = C := Subtype.ext (F.2.2.2 B.1 B.2 C.1 C.2 _ hi hj)
    subst C
    exact congrArg (fun t : Fin B.1.card => (⟨B,t⟩ : Slots F))
      (p4Q2PZ37AXO_vertex_injective B.1 h)
  · intro v
    obtain ⟨B,hB,hv⟩ := F.2.1 v
    exact ⟨⟨⟨B,hB⟩,(Ord B).symm ⟨v,hv⟩⟩,
      p4Q2PZ37AXO_vertex_inv B v hv⟩

def p4Q2PZ37AXP_slotEquiv (F : Part k) : Slots F ≃ Fin k :=
  Equiv.ofBijective (p4Q2PZ37AXP_slotVertex F) (p4Q2PZ37AXP_slot_bijective F)
local notation "Slot" => p4Q2PZ37AXP_slotEquiv

theorem p4Q2PZ37AXP_block_size_sum (F : Part k) :
    (∑ B : Blocks F, B.1.card) = k := by
  have h := Fintype.card_congr (Slot F)
  simpa only [Fintype.card_sigma,Fintype.card_fin] using h

theorem p4Q2PZ37AXP_block_count_le (F : Part k) :
    Fintype.card (Blocks F) ≤ k := by
  calc
    _ = ∑ _B : Blocks F, (1 : ℕ) := by simp
    _ ≤ ∑ B : Blocks F, B.1.card := by
      apply Finset.sum_le_sum
      intro B _
      exact Finset.card_pos.mpr (F.2.2.1 B.1 B.2)
    _ = k := p4Q2PZ37AXP_block_size_sum F

def p4Q2PZ37AXP_labelEquiv (F : Part k) (L : Type) :
    (Fin k → L) ≃ (∀ B : Blocks F, Fin B.1.card → L) where
  toFun gamma B i := gamma (Vertex B.1 i)
  invFun f v := let x := (Slot F).symm v; f x.1 x.2
  left_inv gamma := by
    funext v
    change gamma (Slot F ((Slot F).symm v)) = gamma v
    rw [Equiv.apply_symm_apply]
  right_inv f := by
    funext B i
    change (let x := (Slot F).symm (Slot F ⟨B,i⟩); f x.1 x.2) = f B i
    rw [Equiv.symm_apply_apply]
local notation "LE" => p4Q2PZ37AXP_labelEquiv

theorem p4Q2PZ37AXP_activity_product {L : Type} (F : Part k)
    (w : L → ℝ) (gamma : Fin k → L) :
    (∏ v : Fin k, w (gamma v)) =
      ∏ B : Blocks F, ∏ i : Fin B.1.card, w (gamma (Vertex B.1 i)) := by
  calc
    _ = ∏ x : Slots F, w (gamma (Slot F x)) :=
      Fintype.prod_equiv (Slot F).symm (fun v => w (gamma v))
        (fun x => w (gamma (Slot F x))) (fun v => by simp)
    _ = _ := Fintype.prod_sigma' (fun (B : Blocks F) (i : Fin B.1.card) =>
      w (gamma (Vertex B.1 i)))

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Label" => p4Q2PZ37AXE_Label
local notation "Ursell" => p4Q2PZ37AWY_clusterCoefficient
local notation "Mayer" => p4Q2PZ37AWY_pairProduct
variable {n : ℕ} [NeZero n] (u : Finset (Plaquette n → ℕ))

def p4Q2PZ37AXP_connectedWeight (w : Label u → ℝ) (gamma : Fin k → Label u) : ℝ :=
  Ursell (fun i => (gamma i).1) * ∏ i, w (gamma i)
local notation "CW" => p4Q2PZ37AXP_connectedWeight

def p4Q2PZ37AXP_connectedRaw (w : Label u → ℝ) (j : ℕ) : ℝ :=
  ∑ gamma : Fin j → Label u, CW u w gamma
local notation "CR" => p4Q2PZ37AXP_connectedRaw

def p4Q2PZ37AXP_mayerRaw (w : Label u → ℝ) (j : ℕ) : ℝ :=
  ∑ gamma : Fin j → Label u, Mayer (fun i => (gamma i).1) * ∏ i, w (gamma i)
local notation "MR" => p4Q2PZ37AXP_mayerRaw

theorem p4Q2PZ37AXP_block_label_sum (F : Part k) (w : Label u → ℝ) :
    (∑ gamma : Fin k → Label u,
      (∏ B : Blocks F, Ursell (fun i => (gamma (Vertex B.1 i)).1)) *
        ∏ v : Fin k, w (gamma v)) =
      ∏ B : Blocks F, CR u w B.1.card := by
  calc
    _ = ∑ f : (∀ B : Blocks F, Fin B.1.card → Label u),
        ∏ B : Blocks F, CW u w (f B) := by
      apply Fintype.sum_equiv (LE F (Label u))
      intro gamma
      rw [p4Q2PZ37AXP_activity_product F w gamma, ← Finset.prod_mul_distrib]
      rfl
    _ = _ := (Fintype.prod_sum (fun (B : Blocks F) (g : Fin B.1.card → Label u) =>
      CW u w g)).symm

theorem p4Q2PZ37AXP_mayer_raw_partition (w : Label u → ℝ) :
    MR u w k = ∑ F : Part k, ∏ B : Blocks F, CR u w B.1.card := by
  unfold p4Q2PZ37AXP_mayerRaw
  calc
    _ = ∑ gamma : Fin k → Label u, ∑ F : Part k,
      (∏ B : Blocks F, Ursell (fun i => (gamma (Vertex B.1 i)).1)) *
        ∏ v : Fin k, w (gamma v) := by
      apply Finset.sum_congr rfl
      intro gamma _
      rw [p4Q2PZ37AXO_mayer_ursell_partition, Finset.sum_mul]
    _ = ∑ F : Part k, ∑ gamma : Fin k → Label u,
      (∏ B : Blocks F, Ursell (fun i => (gamma (Vertex B.1 i)).1)) *
        ∏ v : Fin k, w (gamma v) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun F _ => p4Q2PZ37AXP_block_label_sum u F w)

def p4Q2PZ37AXP_connectedCoeff (w : Label u → ℝ) (j : ℕ) : ℝ :=
  CR u w j / (Nat.factorial j : ℝ)
local notation "CC" => p4Q2PZ37AXP_connectedCoeff

def p4Q2PZ37AXP_mayerCoeff (w : Label u → ℝ) (j : ℕ) : ℝ :=
  MR u w j / (Nat.factorial j : ℝ)
local notation "MC" => p4Q2PZ37AXP_mayerCoeff

theorem p4Q2PZ37AXP_raw_factorial (w : Label u → ℝ) (j : ℕ) :
    CR u w j = (Nat.factorial j : ℝ) * CC u w j := by
  unfold p4Q2PZ37AXP_connectedCoeff
  field_simp [show (Nat.factorial j : ℝ) ≠ 0 by positivity]

theorem p4Q2PZ37AXP_coefficient_partition (w : Label u → ℝ) :
    MC u w k =
      (∑ F : Part k, ∏ B : Blocks F,
        (Nat.factorial B.1.card : ℝ) * CC u w B.1.card) / (Nat.factorial k : ℝ) := by
  unfold p4Q2PZ37AXP_mayerCoeff
  rw [p4Q2PZ37AXP_mayer_raw_partition]
  congr 1
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.prod_congr rfl
  intro B _
  exact p4Q2PZ37AXP_raw_factorial u w B.1.card
end Genuine

variable {d : ℕ}
theorem p4Q2PZ37AXP_ordering_card (F : Part k) :
    Fintype.card (Fin d ≃ Blocks F) =
      if d = Fintype.card (Blocks F) then Nat.factorial d else 0 := by
  by_cases h : d = Fintype.card (Blocks F)
  · let e : Fin d ≃ Blocks F :=
      Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using h)
    rw [if_pos h,Fintype.card_equiv e,Fintype.card_fin]
  · haveI : IsEmpty (Fin d ≃ Blocks F) :=
      ⟨fun e => h (by simpa only [Fintype.card_fin] using Fintype.card_congr e)⟩
    rw [if_neg h]
    simp

theorem p4Q2PZ37AXP_order_normalized (F : Part k) (w : ℝ) :
    (∑ j : Fin (k+1), (∑ _o : Fin j.val ≃ Blocks F, w) /
      (Nat.factorial j.val : ℝ)) = w := by
  let j0 : Fin (k+1) := ⟨Fintype.card (Blocks F), by
    have h := p4Q2PZ37AXP_block_count_le F
    omega⟩
  calc
    _ = ∑ j : Fin (k+1), if j = j0 then w else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [p4Q2PZ37AXP_ordering_card]
      by_cases h : j = j0
      · subst j
        have hh : j0.val = Fintype.card (Blocks F) := rfl
        rw [if_pos hh,if_pos rfl]
        field_simp [show (Nat.factorial j0.val : ℝ) ≠ 0 by positivity]
      · have hh : j.val ≠ Fintype.card (Blocks F) := fun hv => h (Fin.ext hv)
        rw [if_neg hh,if_neg h]
        simp
    _ = _ := by simp

theorem p4Q2PZ37AXP_ordered_product (F : Part k) (o : Fin d ≃ Blocks F)
    (w : Blocks F → ℝ) :
    (∏ B : Blocks F, w B) = ∏ i : Fin d, w (o i) :=
  Fintype.prod_equiv o.symm w (fun i => w (o i)) (fun B => by simp)

theorem p4Q2PZ37AXP_ordered_size_sum (F : Part k) (o : Fin d ≃ Blocks F) :
    (∑ i : Fin d, (o i).1.card) = k := by
  calc
    _ = ∑ B : Blocks F, B.1.card :=
      Fintype.sum_equiv o (fun i => (o i).1.card) (fun B => B.1.card) (fun _ => rfl)
    _ = _ := p4Q2PZ37AXP_block_size_sum F

theorem p4Q2PZ37AXP_ordered_size_pos (F : Part k) (o : Fin d ≃ Blocks F) (i : Fin d) :
    0 < (o i).1.card :=
  Finset.card_pos.mpr (F.2.2.1 (o i).1 (o i).2)

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Label" => p4Q2PZ37AXE_Label
local notation "CC" => p4Q2PZ37AXP_connectedCoeff
local notation "MC" => p4Q2PZ37AXP_mayerCoeff
variable {n : ℕ} [NeZero n] (u : Finset (Plaquette n → ℕ))

theorem p4Q2PZ37AXP_ordered_coefficient (w : Label u → ℝ) :
    MC u w k =
      (∑ F : Part k, ∑ j : Fin (k+1),
        (∑ o : Fin j.val ≃ Blocks F, ∏ i : Fin j.val,
          (Nat.factorial (o i).1.card : ℝ) * CC u w (o i).1.card) /
            (Nat.factorial j.val : ℝ)) / (Nat.factorial k : ℝ) := by
  rw [p4Q2PZ37AXP_coefficient_partition]
  congr 1
  apply Finset.sum_congr rfl
  intro F _
  calc
    _ = ∑ j : Fin (k+1),
        (∑ _o : Fin j.val ≃ Blocks F, ∏ B : Blocks F,
          (Nat.factorial B.1.card : ℝ) * CC u w B.1.card) /
            (Nat.factorial j.val : ℝ) :=
      (p4Q2PZ37AXP_order_normalized F _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply Finset.sum_congr rfl
      intro o _
      exact p4Q2PZ37AXP_ordered_product F o _
end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_Blocks
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_Slots
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_slotVertex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_slot_bijective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_slotEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_block_size_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_block_count_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_labelEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_activity_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_connectedWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_connectedRaw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_mayerRaw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_block_label_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_mayer_raw_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_connectedCoeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_mayerCoeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_raw_factorial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_coefficient_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_ordering_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_order_normalized
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_ordered_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_ordered_size_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_ordered_size_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXP_ordered_coefficient
