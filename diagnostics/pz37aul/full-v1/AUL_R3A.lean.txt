import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalInvariantCatalanDimensionV5_PZ37AUK
import Mathlib.Tactic

/-! AUL R3A: exact orthonormal resolution of the genuine AUJ Haar projector
using AUK's actual invariant subspace and basis. The boundary channel is
the same word-indexed tensor space, with no replacement of its measure.
Rectangular boundary matrices compose through the invariant basis index,
with exact left and right gauge absorption. This is an algebraic sewing
identity for a matched finite channel, not a construction of lattice
worldsheets or a spectral estimate. The selected basis is noncomputable;
no irreducible-spin or explicit pairing-basis claim is made. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

universe u v

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "MatN" n => Matrix (Word n) (Word n) ℝ
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUJ_project
local notation "Fixed" => p4Q2PZ37AUJ_Fixed
local notation "E" => p4Q2PZ37AUK_toEuclidean
local notation "EInv" => p4Q2PZ37AUK_euclideanInvariant
local notation "B" => p4Q2PZ37AUK_orthonormalBasis
local notation "BV" => p4Q2PZ37AUK_basisVector

def p4Q2PZ37AUL_dim (n : ℕ) : ℕ := Module.finrank ℝ (EInv n)
local notation "D" => p4Q2PZ37AUL_dim
abbrev p4Q2PZ37AUL_Index (n : ℕ) := Fin (D n)
local notation "Idx" => p4Q2PZ37AUL_Index

theorem p4Q2PZ37AUL_dim_even (m : ℕ) : D (2*m) = 4^m*catalan m :=
  p4Q2PZ37AUK_euclidean_even_dim m

theorem p4Q2PZ37AUL_dim_odd (n : ℕ) (hn : Odd n) : D n = 0 := by
  unfold p4Q2PZ37AUL_dim
  rw [p4Q2PZ37AUK_euclidean_dim,p4Q2PZ37AUK_odd_dim n hn]

/-- The genuine projector column, regarded in its actual invariant subspace. -/
def p4Q2PZ37AUL_column (n : ℕ) (j : Word n) : EInv n :=
  ⟨E n ((P n).col j), (p4Q2PZ37AUK_euclidean_mem n _).mpr (by
    rw [LinearEquiv.symm_apply_apply]
    exact p4Q2PZ37AUK_column_fixed n j)⟩
local notation "CL" => p4Q2PZ37AUL_column

theorem p4Q2PZ37AUL_symmetric_entry (n : ℕ) (i j : Word n) :
    P n j i = P n i j :=
  congrArg (fun A : MatN n => A i j) (p4Q2PZ37AUJ_project_symmetric n)

theorem p4Q2PZ37AUL_basis_column_inner (n : ℕ) (a : Idx n) (j : Word n) :
    inner ℝ (B n a) (CL n j) = BV n a j := by
  change inner ℝ ((B n a : EInv n) : EuclideanSpace ℝ (Word n))
    (E n ((P n).col j)) = _
  rw [PiLp.inner_apply]
  simp only [realScalarInner_eq_mul]
  change (∑ k : Word n, BV n a k * P n k j) = BV n a j
  calc
    _ = (P n).mulVec (BV n a) j := by
      change _ = ∑ k : Word n, P n j k * BV n a k
      apply Finset.sum_congr rfl
      intro k _hk
      rw [p4Q2PZ37AUL_symmetric_entry n j k,mul_comm]
    _ = _ := congrFun (p4Q2PZ37AUJ_fixed_project n _
      (p4Q2PZ37AUK_basis_fixed n a)) j

theorem p4Q2PZ37AUL_column_inner (n : ℕ) (i j : Word n) :
    inner ℝ (CL n i) (CL n j) = P n i j := by
  change inner ℝ (E n ((P n).col i)) (E n ((P n).col j)) = _
  rw [PiLp.inner_apply]
  simp only [realScalarInner_eq_mul]
  exact p4Q2PZ37AUK_column_gram n i j

/-- Resolution using the existing actual invariant orthonormal basis. -/
theorem p4Q2PZ37AUL_entry_resolution (n : ℕ) (i j : Word n) :
    P n i j = ∑ a : Idx n, BV n a i * BV n a j := by
  have h := (B n).sum_inner_mul_inner (CL n i) (CL n j)
  have hl (a : Idx n) : inner ℝ (CL n i) (B n a) = BV n a i :=
    (real_inner_comm (B n a) (CL n i)).trans
      (p4Q2PZ37AUL_basis_column_inner n a i)
  simp_rw [hl,p4Q2PZ37AUL_basis_column_inner,p4Q2PZ37AUL_column_inner] at h
  exact h.symm

def p4Q2PZ37AUL_frame (n : ℕ) : Matrix (Word n) (Idx n) ℝ :=
  fun i a => BV n a i
local notation "U" => p4Q2PZ37AUL_frame

theorem p4Q2PZ37AUL_frame_gram (n : ℕ) : (U n).transpose * U n = 1 := by
  ext a b
  rw [Matrix.one_apply]
  exact p4Q2PZ37AUK_basis_gram n a b

theorem p4Q2PZ37AUL_frame_project (n : ℕ) : U n * (U n).transpose = P n := by
  ext i j
  exact (p4Q2PZ37AUL_entry_resolution n i j).symm

def p4Q2PZ37AUL_atom (n : ℕ) (a : Idx n) : MatN n :=
  Matrix.vecMulVec (BV n a) (BV n a)
local notation "Atom" => p4Q2PZ37AUL_atom

theorem p4Q2PZ37AUL_atom_symmetric (n : ℕ) (a : Idx n) :
    (Atom n a).transpose = Atom n a := by
  ext i j
  change BV n a j * BV n a i = BV n a i * BV n a j
  exact mul_comm _ _

theorem p4Q2PZ37AUL_atom_mul (n : ℕ) (a b : Idx n) :
    Atom n a * Atom n b = if a = b then Atom n a else 0 := by
  ext i j
  change (∑ k : Word n, (BV n a i * BV n a k) * (BV n b k * BV n b j)) = _
  calc
    _ = BV n a i * (∑ k : Word n, BV n a k * BV n b k) * BV n b j := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _hk
      ring
    _ = _ := by
      rw [p4Q2PZ37AUK_basis_gram]
      by_cases h : a = b
      · subst b
        rw [if_pos rfl,if_pos rfl,mul_one]
        rfl
      · simp [h]
        intro hab
        exact (h hab).elim

theorem p4Q2PZ37AUL_atom_idempotent (n : ℕ) (a : Idx n) :
    Atom n a * Atom n a = Atom n a := by
  rw [p4Q2PZ37AUL_atom_mul,if_pos rfl]

theorem p4Q2PZ37AUL_atom_orthogonal (n : ℕ) (a b : Idx n) (h : a ≠ b) :
    Atom n a * Atom n b = 0 := by
  rw [p4Q2PZ37AUL_atom_mul,if_neg h]

theorem p4Q2PZ37AUL_project_sum (n : ℕ) :
    P n = ∑ a : Idx n, Atom n a := by
  ext i j
  rw [Matrix.sum_apply]
  exact p4Q2PZ37AUL_entry_resolution n i j

def p4Q2PZ37AUL_encode (n : ℕ) (x : Word n → ℝ) : Idx n → ℝ :=
  (U n).transpose.mulVec x
local notation "Enc" => p4Q2PZ37AUL_encode

def p4Q2PZ37AUL_decode (n : ℕ) (z : Idx n → ℝ) : Word n → ℝ :=
  (U n).mulVec z
local notation "Dec" => p4Q2PZ37AUL_decode

theorem p4Q2PZ37AUL_encode_decode (n : ℕ) (z : Idx n → ℝ) :
    Enc n (Dec n z) = z := by
  unfold p4Q2PZ37AUL_encode p4Q2PZ37AUL_decode
  rw [Matrix.mulVec_mulVec,p4Q2PZ37AUL_frame_gram,Matrix.one_mulVec]

theorem p4Q2PZ37AUL_decode_encode (n : ℕ) (x : Word n → ℝ) :
    Dec n (Enc n x) = (P n).mulVec x := by
  unfold p4Q2PZ37AUL_encode p4Q2PZ37AUL_decode
  rw [Matrix.mulVec_mulVec,p4Q2PZ37AUL_frame_project]

theorem p4Q2PZ37AUL_fixed_decode (n : ℕ) (x : Word n → ℝ) (hx : Fixed n x) :
    Dec n (Enc n x) = x := by
  rw [p4Q2PZ37AUL_decode_encode,p4Q2PZ37AUJ_fixed_project n x hx]

theorem p4Q2PZ37AUL_frame_fixed (n : ℕ) (g : G) : R n g * U n = U n := by
  ext i a
  exact congrFun (p4Q2PZ37AUK_basis_fixed n a g) i

theorem p4Q2PZ37AUL_frame_dual_fixed (n : ℕ) (g : G) :
    (U n).transpose * R n g = (U n).transpose := by
  have h := congrArg (fun A : Matrix (Word n) (Idx n) ℝ => A.transpose)
    (p4Q2PZ37AUL_frame_fixed n g⁻¹)
  change (R n g⁻¹ * U n).transpose = (U n).transpose at h
  rw [Matrix.transpose_mul,p4Q2PZ37AUJ_tensor_inv_transpose,Matrix.transpose_transpose] at h
  exact h

theorem p4Q2PZ37AUL_project_right (n : ℕ) (g : G) : P n * R n g = P n := by
  rw [← p4Q2PZ37AUL_frame_project n,Matrix.mul_assoc,p4Q2PZ37AUL_frame_dual_fixed]

theorem p4Q2PZ37AUL_decode_fixed (n : ℕ) (z : Idx n → ℝ) : Fixed n (Dec n z) := by
  intro g
  unfold p4Q2PZ37AUL_decode
  rw [Matrix.mulVec_mulVec,p4Q2PZ37AUL_frame_fixed]

/-- Exact gluing across a shared word channel, with only invariant
basis states in the resulting intermediate sum. Arbitrary external
index types; no assumption about lattice surface geometry. -/
theorem p4Q2PZ37AUL_glue_matrix {ι : Type u} {κ : Type v} (n : ℕ)
    (L : Matrix ι (Word n) ℝ) (C : Matrix (Word n) κ ℝ) :
    L * P n * C = (L * U n) * ((U n).transpose * C) := by
  rw [← p4Q2PZ37AUL_frame_project n]
  simp only [Matrix.mul_assoc]

theorem p4Q2PZ37AUL_glue_entry {ι : Type u} {κ : Type v} (n : ℕ)
    (L : Matrix ι (Word n) ℝ) (C : Matrix (Word n) κ ℝ) (i : ι) (j : κ) :
    (L * P n * C) i j =
      ∑ a : Idx n, (L * U n) i a * ((U n).transpose * C) a j :=
  congrArg (fun A : Matrix ι κ ℝ => A i j) (p4Q2PZ37AUL_glue_matrix n L C)

theorem p4Q2PZ37AUL_glue_gauge {ι : Type u} {κ : Type v} (n : ℕ)
    (L : Matrix ι (Word n) ℝ) (C : Matrix (Word n) κ ℝ) (g h : G) :
    (L * R n g) * P n * (R n h * C) = L * P n * C := by
  rw [Matrix.mul_assoc L (R n g) (P n),p4Q2PZ37AUJ_project_left,
    ← Matrix.mul_assoc (L * P n) (R n h) C,
    Matrix.mul_assoc L (P n) (R n h),p4Q2PZ37AUL_project_right]

theorem p4Q2PZ37AUL_glue_repeated {ι : Type u} {κ : Type v} (n : ℕ)
    (L : Matrix ι (Word n) ℝ) (C : Matrix (Word n) κ ℝ) :
    L * P n * P n * C = L * P n * C := by
  rw [Matrix.mul_assoc L (P n) (P n),p4Q2PZ37AUJ_project_idempotent]

theorem p4Q2PZ37AUL_glue_odd {ι : Type u} {κ : Type v} (n : ℕ) (hn : Odd n)
    (L : Matrix ι (Word n) ℝ) (C : Matrix (Word n) κ ℝ) :
    L * P n * C = 0 := by
  rw [p4Q2PZ37AUJ_project_odd n hn,Matrix.mul_zero,Matrix.zero_mul]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_Index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_dim_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_dim_odd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_column
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_symmetric_entry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_basis_column_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_column_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_entry_resolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_frame_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_frame_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_atom
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_atom_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_atom_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_atom_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_atom_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_project_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_encode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_encode_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_decode_encode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_fixed_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_frame_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_frame_dual_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_project_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_decode_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_glue_matrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_glue_entry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_glue_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_glue_repeated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUL_glue_odd
