import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalAllDegreeTensorProjectionCompletenessV5_PZ37AUV
import Mathlib.Tactic

/-! AUW candidate: all-degree channel decomposition of genuine
intertwiners of the original real tensor words. The boundary blocks are
matrices on the original spaces, not a claimed basis of irreducible
multiplicity spaces. Exact reconstruction, transpose, and composition
reuse AUV completeness and AUS naturality. No lattice integration or
worldsheet equality is asserted in this leaf. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "P" => p4Q2PZ37AUS_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
private abbrev AUWMat (m n : ℕ) := Matrix (Word m) (Word n) ℝ

/-- Keep both source and target projectors in the definition. -/
def p4Q2PZ37AUW_block (m n j : ℕ) (A : AUWMat m n) : AUWMat m n :=
  P m j*A*P n j
local notation "D" => p4Q2PZ37AUW_block

theorem p4Q2PZ37AUW_block_left (m n j : ℕ) (A : AUWMat m n)
    (hA : IT m n A) : D m n j A = P m j*A := by
  unfold p4Q2PZ37AUW_block
  rw [Matrix.mul_assoc (P m j) A (P n j),
    p4Q2PZ37AUS_channel_natural m n j A hA,
    ← Matrix.mul_assoc (P m j) (P m j) A,
    p4Q2PZ37AUU_channel_idempotent m j]

theorem p4Q2PZ37AUW_block_right (m n j : ℕ) (A : AUWMat m n)
    (hA : IT m n A) : D m n j A = A*P n j :=
  (p4Q2PZ37AUW_block_left m n j A hA).trans
    (p4Q2PZ37AUS_channel_natural m n j A hA).symm

theorem p4Q2PZ37AUW_block_inter (m n j : ℕ) (A : AUWMat m n)
    (hA : IT m n A) : IT m n (D m n j A) := by
  rw [p4Q2PZ37AUW_block_left m n j A hA]
  exact p4Q2PZ37AUM_inter_comp m m n (P m j) A
    (p4Q2PZ37AUS_channel_inter m j) hA

/-- Incompatible boundary channels disappear for actual intertwiners. -/
theorem p4Q2PZ37AUW_cross (m n k j : ℕ) (A : AUWMat m n)
    (hA : IT m n A) : P m k*A*P n j = if k=j then D m n j A else 0 := by
  by_cases h : k=j
  · subst k
    simp [p4Q2PZ37AUW_block]
  · rw [if_neg h,Matrix.mul_assoc (P m k) A (P n j),
      p4Q2PZ37AUS_channel_natural m n j A hA,
      ← Matrix.mul_assoc (P m k) (P m j) A,
      p4Q2PZ37AUU_channel_orthogonal m k j h,Matrix.zero_mul]

theorem p4Q2PZ37AUW_block_above_source (m n j : ℕ) (A : AUWMat m n)
    (h : n<j) : D m n j A = 0 := by
  rw [p4Q2PZ37AUW_block,p4Q2PZ37AUV_above_zero n j h,Matrix.mul_zero]

theorem p4Q2PZ37AUW_block_above_target (m n j : ℕ) (A : AUWMat m n)
    (h : m<j) : D m n j A = 0 := by
  simp only [p4Q2PZ37AUW_block,p4Q2PZ37AUV_above_zero m j h,Matrix.zero_mul]

theorem p4Q2PZ37AUW_block_transpose (m n j : ℕ) (A : AUWMat m n) :
    (D m n j A).transpose = D n m j A.transpose := by
  simp only [p4Q2PZ37AUW_block,Matrix.transpose_mul,
    p4Q2PZ37AUS_channel_symmetric,Matrix.mul_assoc]

theorem p4Q2PZ37AUW_block_id (n j : ℕ) : D n n j (1 : AUWMat n n) = P n j := by
  rw [p4Q2PZ37AUW_block,Matrix.mul_one,p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AUW_block_zero (m n j : ℕ) : D m n j (0 : AUWMat m n) = 0 := by
  rw [p4Q2PZ37AUW_block,Matrix.mul_zero,Matrix.zero_mul]

theorem p4Q2PZ37AUW_block_add (m n j : ℕ) (A B : AUWMat m n) :
    D m n j (A+B) = D m n j A+D m n j B := by
  simp only [p4Q2PZ37AUW_block,Matrix.mul_add,Matrix.add_mul]

theorem p4Q2PZ37AUW_block_sub (m n j : ℕ) (A B : AUWMat m n) :
    D m n j (A-B) = D m n j A-D m n j B := by
  simp only [p4Q2PZ37AUW_block,Matrix.mul_sub,Matrix.sub_mul]

theorem p4Q2PZ37AUW_block_supported_left (m n j : ℕ) (A : AUWMat m n) :
    P m j*D m n j A = D m n j A := by
  unfold p4Q2PZ37AUW_block
  calc
    _ = ((P m j*P m j)*A)*P n j := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [p4Q2PZ37AUU_channel_idempotent m j]

theorem p4Q2PZ37AUW_block_supported_right (m n j : ℕ) (A : AUWMat m n) :
    D m n j A*P n j = D m n j A := by
  unfold p4Q2PZ37AUW_block
  rw [Matrix.mul_assoc (P m j*A) (P n j) (P n j),
    p4Q2PZ37AUU_channel_idempotent n j]

theorem p4Q2PZ37AUW_block_idempotent (m n j : ℕ) (A : AUWMat m n) :
    D m n j (D m n j A) = D m n j A := by
  change P m j*D m n j A*P n j = D m n j A
  rw [p4Q2PZ37AUW_block_supported_left,p4Q2PZ37AUW_block_supported_right]

theorem p4Q2PZ37AUW_block_orthogonal (m n k j : ℕ) (A : AUWMat m n)
    (h : k≠j) : D m n k (D m n j A) = 0 := by
  unfold p4Q2PZ37AUW_block
  calc
    _ = (((P m k*P m j)*A)*P n j)*P n k := by simp only [Matrix.mul_assoc]
    _ = _ := by
      simp only [p4Q2PZ37AUU_channel_orthogonal m k j h,Matrix.zero_mul]

/-- Faithful reconstruction over the source boundary. -/
theorem p4Q2PZ37AUW_reconstruct_source (m n : ℕ) (A : AUWMat m n)
    (hA : IT m n A) : A = ∑ j ∈ Finset.range (n+1), D m n j A := by
  have hs := p4Q2PZ37AUV_complete n
  change (∑ j ∈ Finset.range (n+1), P n j) = (1 : AUWMat n n) at hs
  calc
    A = A*(1 : AUWMat n n) := (Matrix.mul_one A).symm
    _ = A*(∑ j ∈ Finset.range (n+1), P n j) := by rw [hs]
    _ = _ := by
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro j _hj
      exact (p4Q2PZ37AUW_block_right m n j A hA).symm

theorem p4Q2PZ37AUW_reconstruct_target (m n : ℕ) (A : AUWMat m n)
    (hA : IT m n A) : A = ∑ j ∈ Finset.range (m+1), D m n j A := by
  have hs := p4Q2PZ37AUV_complete m
  change (∑ j ∈ Finset.range (m+1), P m j) = (1 : AUWMat m m) at hs
  calc
    A = (1 : AUWMat m m)*A := (Matrix.one_mul A).symm
    _ = (∑ j ∈ Finset.range (m+1), P m j)*A := by rw [hs]
    _ = _ := by
      rw [Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _hj
      exact (p4Q2PZ37AUW_block_left m n j A hA).symm

theorem p4Q2PZ37AUW_reconstruct_common (m n : ℕ) (A : AUWMat m n)
    (hA : IT m n A) : A = ∑ j ∈ Finset.range (min m n+1), D m n j A := by
  by_cases h : m ≤ n
  · rw [Nat.min_eq_left h]
    exact p4Q2PZ37AUW_reconstruct_target m n A hA
  · have h' : n ≤ m := by omega
    rw [Nat.min_eq_right h']
    exact p4Q2PZ37AUW_reconstruct_source m n A hA

theorem p4Q2PZ37AUW_blocks_injective (m n : ℕ) (A B : AUWMat m n)
    (hA : IT m n A) (hB : IT m n B)
    (h : ∀ j ∈ Finset.range (min m n+1), D m n j A = D m n j B) : A = B :=
  (p4Q2PZ37AUW_reconstruct_common m n A hA).trans
    ((Finset.sum_congr rfl h).trans (p4Q2PZ37AUW_reconstruct_common m n B hB).symm)

/-- The same label is preserved under composition. -/
theorem p4Q2PZ37AUW_block_comp (k m n j : ℕ) (B : AUWMat k m) (A : AUWMat m n)
    (hB : IT k m B) (hA : IT m n A) : D k m j B*D m n j A = D k n j (B*A) := by
  rw [p4Q2PZ37AUW_block_left k m j B hB,p4Q2PZ37AUW_block_right m n j A hA]
  simp only [p4Q2PZ37AUW_block,Matrix.mul_assoc]

/-- Distinct labels annihilate at the intermediate boundary. -/
theorem p4Q2PZ37AUW_comp_cross_zero (k m n j l : ℕ) (B : AUWMat k m) (A : AUWMat m n)
    (h : j≠l) : D k m j B*D m n l A = 0 := by
  unfold p4Q2PZ37AUW_block
  calc
    _ = (P k j*B)*(P m j*P m l)*(A*P n l) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [p4Q2PZ37AUU_channel_orthogonal m j l h,Matrix.mul_zero,Matrix.zero_mul]

theorem p4Q2PZ37AUW_comp_channel (k m n j l : ℕ) (B : AUWMat k m) (A : AUWMat m n)
    (hB : IT k m B) (hA : IT m n A) :
    D k m j B*D m n l A = if j=l then D k n j (B*A) else 0 := by
  by_cases h : j=l
  · subst l
    rw [if_pos rfl,p4Q2PZ37AUW_block_comp k m n j B A hB hA]
  · rw [if_neg h,p4Q2PZ37AUW_comp_cross_zero k m n j l B A h]

/-- Composition can be evaluated by summing only over the intermediate
boundary labels. No sum over incompatible pairs is required. -/
theorem p4Q2PZ37AUW_comp_reconstruct_middle (k m n : ℕ) (B : AUWMat k m) (A : AUWMat m n)
    (hB : IT k m B) (hA : IT m n A) :
    B*A = ∑ j ∈ Finset.range (m+1), D k m j B*D m n j A := by
  calc
    B*A = (∑ j ∈ Finset.range (m+1), D k m j B)*A :=
      congrArg (fun C : AUWMat k m => C*A) (p4Q2PZ37AUW_reconstruct_source k m B hB)
    _ = _ := by
      rw [Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro j _hj
      calc
        D k m j B*A = B*(P m j*A) := by
          rw [p4Q2PZ37AUW_block_right k m j B hB,Matrix.mul_assoc]
        _ = B*((P m j*P m j)*A) := by rw [p4Q2PZ37AUU_channel_idempotent m j]
        _ = _ := by
          rw [p4Q2PZ37AUW_block_right k m j B hB,p4Q2PZ37AUW_block_left m n j A hA]
          simp only [Matrix.mul_assoc]

theorem p4Q2PZ37AUW_comp_reconstruct_common (k m n : ℕ) (B : AUWMat k m) (A : AUWMat m n)
    (hB : IT k m B) (hA : IT m n A) :
    B*A = ∑ j ∈ Finset.range (min k n+1), D k m j B*D m n j A := by
  calc
    _ = ∑ j ∈ Finset.range (min k n+1), D k n j (B*A) :=
      p4Q2PZ37AUW_reconstruct_common k n (B*A) (p4Q2PZ37AUM_inter_comp k m n B A hB hA)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact (p4Q2PZ37AUW_block_comp k m n j B A hB hA).symm

/-- The zero channel agrees exactly with the old invariant-frame lift.
The earlier residual is retained and represented by all nonzero labels. -/
theorem p4Q2PZ37AUW_zero_block (m n : ℕ) (A : AUWMat m n) :
    D m n 0 A = p4Q2PZ37AUM_lift m n (p4Q2PZ37AUM_descend m n A) := by
  rw [p4Q2PZ37AUW_block,p4Q2PZ37AUS_channel_zero m,p4Q2PZ37AUS_channel_zero n,
    p4Q2PZ37AUM_lift_descend]

theorem p4Q2PZ37AUW_residual_reconstruct (m n : ℕ) (A : AUWMat m n)
    (hA : IT m n A) :
    p4Q2PZ37AUM_residual m n A = ∑ j ∈ (Finset.range (min m n+1)).erase 0, D m n j A := by
  let s := Finset.range (min m n+1)
  have hz : 0∈s := Finset.mem_range.mpr (by omega)
  have hs : (∑ j ∈ s.erase 0, D m n j A)+D m n 0 A = ∑ j ∈ s, D m n j A :=
    Finset.sum_erase_add _ _ hz
  have ha : A = ∑ j ∈ s, D m n j A := p4Q2PZ37AUW_reconstruct_common m n A hA
  change p4Q2PZ37AUM_residual m n A = ∑ j ∈ s.erase 0, D m n j A
  calc
    _ = A-D m n 0 A := by
      rw [p4Q2PZ37AUM_residual,p4Q2PZ37AUW_zero_block]
    _ = (∑ j ∈ s, D m n j A)-D m n 0 A :=
      congrArg (fun B : AUWMat m n => B-D m n 0 A) ha
    _ = _ := by rw [← hs,add_sub_cancel_right]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_above_source
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_above_target
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_id
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_sub
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_supported_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_supported_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_reconstruct_source
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_reconstruct_target
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_reconstruct_common
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_blocks_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_block_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_comp_cross_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_comp_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_comp_reconstruct_middle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_comp_reconstruct_common
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_zero_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUW_residual_reconstruct
