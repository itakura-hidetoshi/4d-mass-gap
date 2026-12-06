import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalIntertwinerDescentResidualV5_PZ37AUM
import Mathlib.Tactic

/-! AUN R1A: exact reconstruction, complementary composition and trace
energy of the actual AUJ/AUL/AUM intertwiner blocks. The boundary label
refers only to invariant channels of these finite tensor representations.
Spatial bulk-boundary equivalence, full irreducible decomposition and
uniform spectral estimates remain separate obligations. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "Idx" => p4Q2PZ37AUL_Index
private abbrev AUNMatW (m n : ℕ) := Matrix (Word m) (Word n) ℝ
private abbrev AUNMatI (m n : ℕ) := Matrix (Idx m) (Idx n) ℝ
local notation "P" => p4Q2PZ37AUJ_project
local notation "DW" => p4Q2PZ37AUM_descend
local notation "UP" => p4Q2PZ37AUM_lift
local notation "RM" => p4Q2PZ37AUM_residual
local notation "IT" => p4Q2PZ37AUM_intertwines

def p4Q2PZ37AUN_boundary (m n : ℕ) (A : AUNMatW m n) : AUNMatW m n :=
  UP m n (DW m n A)
local notation "BD" => p4Q2PZ37AUN_boundary

theorem p4Q2PZ37AUN_boundary_left (m n : ℕ) (A : AUNMatW m n)
    (hA : IT m n A) : BD m n A = P m*A := by
  exact p4Q2PZ37AUM_lift_invariant_left m n A hA

theorem p4Q2PZ37AUN_boundary_right (m n : ℕ) (A : AUNMatW m n)
    (hA : IT m n A) : BD m n A = A*P n := by
  exact p4Q2PZ37AUM_lift_invariant_right m n A hA

theorem p4Q2PZ37AUN_reconstruct_iff (m n : ℕ) (A : AUNMatW m n) :
    BD m n A = A ↔ RM m n A = 0 := by
  change BD m n A = A ↔ A-BD m n A = 0
  constructor
  · intro h
    exact sub_eq_zero.mpr h.symm
  · intro h
    exact (sub_eq_zero.mp h).symm

theorem p4Q2PZ37AUN_reconstruct_left_iff (m n : ℕ) (A : AUNMatW m n)
    (hA : IT m n A) : BD m n A = A ↔ P m*A = A := by
  rw [p4Q2PZ37AUN_boundary_left m n A hA]

theorem p4Q2PZ37AUN_reconstruct_right_iff (m n : ℕ) (A : AUNMatW m n)
    (hA : IT m n A) : BD m n A = A ↔ A*P n = A := by
  rw [p4Q2PZ37AUN_boundary_right m n A hA]

theorem p4Q2PZ37AUN_descend_boundary (m n : ℕ) (A : AUNMatW m n) :
    DW m n (BD m n A) = DW m n A := by
  exact p4Q2PZ37AUM_descend_lift m n (DW m n A)

theorem p4Q2PZ37AUN_boundary_idempotent (m n : ℕ) (A : AUNMatW m n) :
    BD m n (BD m n A) = BD m n A := by
  change UP m n (DW m n (BD m n A)) = UP m n (DW m n A)
  rw [p4Q2PZ37AUN_descend_boundary]

theorem p4Q2PZ37AUN_lift_zero (m n : ℕ) :
    UP m n (0 : AUNMatI m n) = 0 := by
  unfold p4Q2PZ37AUM_lift
  rw [Matrix.mul_zero,Matrix.zero_mul]

theorem p4Q2PZ37AUN_boundary_residual (m n : ℕ) (A : AUNMatW m n) :
    BD m n (RM m n A) = 0 := by
  change UP m n (DW m n (RM m n A)) = 0
  rw [p4Q2PZ37AUM_residual_descend,p4Q2PZ37AUN_lift_zero]

theorem p4Q2PZ37AUN_residual_boundary (m n : ℕ) (A : AUNMatW m n) :
    RM m n (BD m n A) = 0 := by
  exact (p4Q2PZ37AUN_reconstruct_iff m n (BD m n A)).mp
    (p4Q2PZ37AUN_boundary_idempotent m n A)

theorem p4Q2PZ37AUN_residual_idempotent (m n : ℕ) (A : AUNMatW m n) :
    RM m n (RM m n A) = RM m n A := by
  change RM m n A-BD m n (RM m n A) = RM m n A
  rw [p4Q2PZ37AUN_boundary_residual,sub_zero]

theorem p4Q2PZ37AUN_residual_self_iff (m n : ℕ) (A : AUNMatW m n) :
    RM m n A = A ↔ DW m n A = 0 := by
  constructor
  · intro h
    have he := p4Q2PZ37AUM_residual_descend m n A
    rw [h] at he
    exact he
  · intro h
    change A-UP m n (DW m n A) = A
    rw [h,p4Q2PZ37AUN_lift_zero,sub_zero]

theorem p4Q2PZ37AUN_boundary_comp (k m n : ℕ) (B : AUNMatW k m) (A : AUNMatW m n)
    (hA : IT m n A) : BD k n (B*A) = BD k m B*BD m n A := by
  change UP k n (DW k n (B*A)) = UP k m (DW k m B)*UP m n (DW m n A)
  rw [p4Q2PZ37AUM_descend_comp k m n B A hA,p4Q2PZ37AUM_lift_comp]

theorem p4Q2PZ37AUN_boundary_residual_mul_zero (k m n : ℕ)
    (B : AUNMatW k m) (A : AUNMatW m n)
    (hB : IT k m B) (hA : IT m n A) : BD k m B*RM m n A = 0 := by
  rw [p4Q2PZ37AUN_boundary_right k m B hB,Matrix.mul_assoc,
    p4Q2PZ37AUM_residual_left m n A hA,Matrix.mul_zero]

theorem p4Q2PZ37AUN_residual_boundary_mul_zero (k m n : ℕ)
    (B : AUNMatW k m) (A : AUNMatW m n)
    (hB : IT k m B) (hA : IT m n A) : RM k m B*BD m n A = 0 := by
  rw [p4Q2PZ37AUN_boundary_left m n A hA,← Matrix.mul_assoc,
    p4Q2PZ37AUM_residual_right k m B hB,Matrix.zero_mul]

theorem p4Q2PZ37AUN_boundary_mul (k m n : ℕ)
    (B : AUNMatW k m) (A : AUNMatW m n)
    (hB : IT k m B) (hA : IT m n A) : BD k m B*A = BD k m B*BD m n A := by
  calc
    _ = BD k m B*(BD m n A+RM m n A) :=
      congrArg (fun X : AUNMatW m n => BD k m B*X)
        (p4Q2PZ37AUM_split m n A)
    _ = _ := by
      rw [Matrix.mul_add,p4Q2PZ37AUN_boundary_residual_mul_zero k m n B A hB hA,add_zero]

theorem p4Q2PZ37AUN_residual_comp (k m n : ℕ)
    (B : AUNMatW k m) (A : AUNMatW m n)
    (hB : IT k m B) (hA : IT m n A) : RM k n (B*A) = RM k m B*RM m n A := by
  calc
    _ = B*A-BD k m B*BD m n A := by
      change B*A-BD k n (B*A) = _
      rw [p4Q2PZ37AUN_boundary_comp k m n B A hA]
    _ = B*A-BD k m B*A := by
      rw [p4Q2PZ37AUN_boundary_mul k m n B A hB hA]
    _ = RM k m B*A := by
      change _ = (B-BD k m B)*A
      rw [Matrix.sub_mul]
    _ = _ := by
      change _ = RM k m B*(A-BD m n A)
      rw [Matrix.mul_sub,p4Q2PZ37AUN_residual_boundary_mul_zero k m n B A hB hA,sub_zero]

theorem p4Q2PZ37AUN_split_comp (k m n : ℕ)
    (B : AUNMatW k m) (A : AUNMatW m n)
    (hB : IT k m B) (hA : IT m n A) :
    B*A = UP k n (DW k m B*DW m n A)+RM k m B*RM m n A := by
  calc
    _ = BD k n (B*A)+RM k n (B*A) := p4Q2PZ37AUM_split k n (B*A)
    _ = _ := by
      change UP k n (DW k n (B*A))+RM k n (B*A) = _
      rw [p4Q2PZ37AUM_descend_comp k m n B A hA,
        p4Q2PZ37AUN_residual_comp k m n B A hB hA]

theorem p4Q2PZ37AUN_inter_add (m n : ℕ) (A B : AUNMatW m n)
    (hA : IT m n A) (hB : IT m n B) : IT m n (A+B) := by
  intro g
  rw [Matrix.add_mul,Matrix.mul_add,hA g,hB g]

theorem p4Q2PZ37AUN_descend_add (m n : ℕ) (A B : AUNMatW m n) :
    DW m n (A+B) = DW m n A+DW m n B := by
  unfold p4Q2PZ37AUM_descend
  rw [Matrix.mul_add,Matrix.add_mul]

def p4Q2PZ37AUN_reconstruct (m n : ℕ) (C : AUNMatI m n)
    (F : AUNMatW m n) : AUNMatW m n := UP m n C+F
local notation "RC" => p4Q2PZ37AUN_reconstruct

theorem p4Q2PZ37AUN_reconstruct_inter (m n : ℕ) (C : AUNMatI m n)
    (F : AUNMatW m n) (hF : IT m n F) : IT m n (RC m n C F) := by
  exact p4Q2PZ37AUN_inter_add m n (UP m n C) F (p4Q2PZ37AUM_lift_inter m n C) hF

theorem p4Q2PZ37AUN_reconstruct_descend (m n : ℕ) (C : AUNMatI m n)
    (F : AUNMatW m n) (hF : DW m n F = 0) :
    DW m n (RC m n C F) = C := by
  unfold p4Q2PZ37AUN_reconstruct
  rw [p4Q2PZ37AUN_descend_add,p4Q2PZ37AUM_descend_lift,hF,add_zero]

theorem p4Q2PZ37AUN_reconstruct_residual (m n : ℕ) (C : AUNMatI m n)
    (F : AUNMatW m n) (hF : DW m n F = 0) :
    RM m n (RC m n C F) = F := by
  change UP m n C+F-UP m n (DW m n (RC m n C F)) = F
  rw [p4Q2PZ37AUN_reconstruct_descend m n C F hF]
  abel

theorem p4Q2PZ37AUN_pair_injective (m n : ℕ) (A B : AUNMatW m n) :
    A = B ↔ DW m n A = DW m n B ∧ RM m n A = RM m n B := by
  constructor
  · intro h
    subst B
    exact ⟨rfl,rfl⟩
  · rintro ⟨hD,hR⟩
    calc
      A = UP m n (DW m n A)+RM m n A := p4Q2PZ37AUM_split m n A
      _ = UP m n (DW m n B)+RM m n B := by rw [hD,hR]
      _ = B := (p4Q2PZ37AUM_split m n B).symm

theorem p4Q2PZ37AUN_boundary_transpose (m n : ℕ) (A : AUNMatW m n) :
    (BD m n A).transpose = BD n m A.transpose := by
  change (UP m n (DW m n A)).transpose = UP n m (DW n m A.transpose)
  rw [← p4Q2PZ37AUM_descend_transpose]
  unfold p4Q2PZ37AUM_lift
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

theorem p4Q2PZ37AUN_residual_transpose (m n : ℕ) (A : AUNMatW m n) :
    (RM m n A).transpose = RM n m A.transpose := by
  change (A-BD m n A).transpose = A.transpose-BD n m A.transpose
  rw [Matrix.transpose_sub,p4Q2PZ37AUN_boundary_transpose]

theorem p4Q2PZ37AUN_gram_split (m n : ℕ) (A : AUNMatW m n)
    (hA : IT m n A) :
    A.transpose*A =
      (BD m n A).transpose*BD m n A+(RM m n A).transpose*RM m n A := by
  have hT := p4Q2PZ37AUM_inter_transpose m n A hA
  have h1 : (BD m n A).transpose*RM m n A = 0 := by
    rw [p4Q2PZ37AUN_boundary_transpose]
    exact p4Q2PZ37AUN_boundary_residual_mul_zero n m n A.transpose A hT hA
  have h2 : (RM m n A).transpose*BD m n A = 0 := by
    rw [p4Q2PZ37AUN_residual_transpose]
    exact p4Q2PZ37AUN_residual_boundary_mul_zero n m n A.transpose A hT hA
  calc
    _ = (BD m n A+RM m n A).transpose*(BD m n A+RM m n A) :=
      congrArg (fun X : AUNMatW m n => X.transpose*X) (p4Q2PZ37AUM_split m n A)
    _ = _ := by
      simp only [Matrix.transpose_add,Matrix.add_mul,Matrix.mul_add,h1,h2,add_zero,zero_add]

theorem p4Q2PZ37AUN_trace_energy_split (m n : ℕ) (A : AUNMatW m n)
    (hA : IT m n A) :
    Matrix.trace (A.transpose*A) =
      Matrix.trace ((BD m n A).transpose*BD m n A)+
      Matrix.trace ((RM m n A).transpose*RM m n A) := by
  rw [p4Q2PZ37AUN_gram_split m n A hA,Matrix.trace_add]

theorem p4Q2PZ37AUN_trace_energy_nonneg (m n : ℕ) (A : AUNMatW m n) :
    0 ≤ Matrix.trace (A.transpose*A) := by
  change 0 ≤ ∑ i : Word n, ∑ j : Word m, A j i*A j i
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (A j i)))

theorem p4Q2PZ37AUN_boundary_energy_le (m n : ℕ) (A : AUNMatW m n)
    (hA : IT m n A) :
    Matrix.trace ((BD m n A).transpose*BD m n A) ≤ Matrix.trace (A.transpose*A) := by
  rw [p4Q2PZ37AUN_trace_energy_split m n A hA]
  linarith [p4Q2PZ37AUN_trace_energy_nonneg m n (RM m n A)]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_reconstruct_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_reconstruct_left_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_reconstruct_right_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_descend_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_lift_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_residual_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_residual_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_residual_self_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary_residual_mul_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_residual_boundary_mul_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_residual_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_split_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_inter_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_descend_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_reconstruct_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_reconstruct_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_reconstruct_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_pair_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_residual_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_gram_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_trace_energy_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_trace_energy_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUN_boundary_energy_le
