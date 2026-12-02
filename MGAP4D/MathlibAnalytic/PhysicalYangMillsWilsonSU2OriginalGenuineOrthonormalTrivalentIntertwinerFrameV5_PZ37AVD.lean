import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineTrivalentIntertwinerSpaceV5_PZ37AVC
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! AVD R2A: orthonormal resolution of the actual trivalent vertex
projector. Generalize the invariant-frame construction to a symmetric
idempotent matrix, then transport its basis to genuine supported
rectangular intertwiners. The basis is selected noncomputably, with
Hilbert-Schmidt orthogonality, not a choice of irreducible CG embeddings. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

universe u v

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "MatN" n => Matrix (Word n) (Word n) ℝ
local notation "E" => p4Q2PZ37AUK_toEuclidean
local notation "J" => p4Q2PZ37AVC_vertexProject
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "Br" => p4Q2PZ37AVC_branchSpace
local notation "S" => p4Q2PZ37AVB_append
local notation "c" => p4Q2PZ37AVA_coefficient
local notation "F" => p4Q2PZ37AUZ_fusion

section General
variable {n : ℕ} (A : MatN n)

def p4Q2PZ37AVD_range : Submodule ℝ (Word n → ℝ) :=
  LinearMap.range (Matrix.toLin' A)
local notation "V" => p4Q2PZ37AVD_range

theorem p4Q2PZ37AVD_mem_range_iff (hA : A*A = A) (x : Word n → ℝ) :
    x ∈ V A ↔ A.mulVec x = x := by
  change (∃ y : Word n → ℝ, A.mulVec y = x) ↔ _
  constructor
  · rintro ⟨y,rfl⟩
    rw [Matrix.mulVec_mulVec,hA]
  · intro hx
    exact ⟨x,hx⟩

def p4Q2PZ37AVD_euclideanRange : Submodule ℝ (EuclideanSpace ℝ (Word n)) :=
  (V A).map (E n).toLinearMap
local notation "EV" => p4Q2PZ37AVD_euclideanRange

def p4Q2PZ37AVD_dim : ℕ := Module.finrank ℝ (EV A)
local notation "D" => p4Q2PZ37AVD_dim
abbrev p4Q2PZ37AVD_Index := Fin (D A)
local notation "Idx" => p4Q2PZ37AVD_Index

theorem p4Q2PZ37AVD_dim_rank : D A = A.rank := by
  unfold p4Q2PZ37AVD_dim p4Q2PZ37AVD_euclideanRange
  rw [LinearEquiv.finrank_map_eq]
  rfl

theorem p4Q2PZ37AVD_euclidean_mem (hA : A*A = A) (x : EuclideanSpace ℝ (Word n)) :
    x ∈ EV A ↔ A.mulVec ((E n).symm x) = (E n).symm x := by
  constructor
  · rintro ⟨y,hy,he⟩
    change E n y = x at he
    rw [← he,LinearEquiv.symm_apply_apply]
    exact (p4Q2PZ37AVD_mem_range_iff A hA y).mp hy
  · intro hx
    exact ⟨(E n).symm x,(p4Q2PZ37AVD_mem_range_iff A hA _).mpr hx,
      (E n).apply_symm_apply x⟩

def p4Q2PZ37AVD_orthonormalBasis :
    OrthonormalBasis (Idx A) ℝ (EV A) :=
  stdOrthonormalBasis ℝ (EV A)
local notation "B" => p4Q2PZ37AVD_orthonormalBasis

def p4Q2PZ37AVD_basisVector (a : Idx A) : Word n → ℝ :=
  (E n).symm ((B A a : EV A) : EuclideanSpace ℝ (Word n))
local notation "BV" => p4Q2PZ37AVD_basisVector

theorem p4Q2PZ37AVD_basis_fixed (hA : A*A = A) (a : Idx A) :
    A.mulVec (BV A a) = BV A a :=
  (p4Q2PZ37AVD_euclidean_mem A hA _).mp (B A a).property

theorem p4Q2PZ37AVD_basis_gram (a b : Idx A) :
    (∑ i : Word n, BV A a i * BV A b i) = if a = b then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (B A).orthonormal) a b
  change inner ℝ ((B A a : EV A) : EuclideanSpace ℝ (Word n))
    ((B A b : EV A) : EuclideanSpace ℝ (Word n)) = _ at h
  rw [PiLp.inner_apply] at h
  simpa only [realScalarInner_eq_mul,p4Q2PZ37AVD_basisVector,
    p4Q2PZ37AUK_toEuclidean,LinearEquiv.symm_symm,WithLp.coe_linearEquiv] using h

theorem p4Q2PZ37AVD_column_mem (j : Word n) : A.col j ∈ V A := by
  have h : Submodule.span ℝ (Set.range A.col) = V A :=
    (Matrix.range_mulVecLin A).symm
  rw [← h]
  exact Submodule.subset_span ⟨j,rfl⟩

def p4Q2PZ37AVD_column (j : Word n) : EV A :=
  ⟨E n (A.col j), ⟨A.col j,p4Q2PZ37AVD_column_mem A j,rfl⟩⟩
local notation "CL" => p4Q2PZ37AVD_column

theorem p4Q2PZ37AVD_basis_column_inner (hs : A.transpose = A) (hi : A*A = A)
    (a : Idx A) (j : Word n) :
    inner ℝ (B A a) (CL A j) = BV A a j := by
  change inner ℝ ((B A a : EV A) : EuclideanSpace ℝ (Word n))
    (E n (A.col j)) = _
  rw [PiLp.inner_apply]
  simp only [realScalarInner_eq_mul]
  change (∑ k : Word n, BV A a k * A k j) = BV A a j
  calc
    _ = A.mulVec (BV A a) j := by
      change _ = ∑ k : Word n, A j k * BV A a k
      apply Finset.sum_congr rfl
      intro k _hk
      have h := congrArg (fun M : MatN n => M j k) hs
      change A k j = A j k at h
      rw [h,mul_comm]
    _ = _ := congrFun (p4Q2PZ37AVD_basis_fixed A hi a) j

theorem p4Q2PZ37AVD_column_inner (hs : A.transpose = A) (hi : A*A = A)
    (i j : Word n) :
    inner ℝ (CL A i) (CL A j) = A i j := by
  change inner ℝ (E n (A.col i)) (E n (A.col j)) = _
  rw [PiLp.inner_apply]
  simp only [realScalarInner_eq_mul]
  change (∑ k : Word n, A k i * A k j) = A i j
  have h : A.transpose * A = A := by rw [hs,hi]
  exact congrArg (fun M : MatN n => M i j) h

theorem p4Q2PZ37AVD_entry_resolution (hs : A.transpose = A) (hi : A*A = A)
    (i j : Word n) :
    A i j = ∑ a : Idx A, BV A a i * BV A a j := by
  have h := (B A).sum_inner_mul_inner (CL A i) (CL A j)
  have hl (a : Idx A) : inner ℝ (CL A i) (B A a) = BV A a i :=
    (real_inner_comm (B A a) (CL A i)).trans
      (p4Q2PZ37AVD_basis_column_inner A hs hi a i)
  simp_rw [hl,p4Q2PZ37AVD_basis_column_inner A hs hi,
    p4Q2PZ37AVD_column_inner A hs hi] at h
  exact h.symm

def p4Q2PZ37AVD_frame : Matrix (Word n) (Idx A) ℝ :=
  fun i a => BV A a i
local notation "U" => p4Q2PZ37AVD_frame

theorem p4Q2PZ37AVD_frame_gram : (U A).transpose * U A = 1 := by
  ext a b
  rw [Matrix.one_apply]
  exact p4Q2PZ37AVD_basis_gram A a b

theorem p4Q2PZ37AVD_frame_project (hs : A.transpose = A) (hi : A*A = A) :
    U A * (U A).transpose = A := by
  ext i j
  exact (p4Q2PZ37AVD_entry_resolution A hs hi i j).symm

def p4Q2PZ37AVD_encode (x : Word n → ℝ) : Idx A → ℝ :=
  (U A).transpose.mulVec x
local notation "Enc" => p4Q2PZ37AVD_encode

def p4Q2PZ37AVD_decode (z : Idx A → ℝ) : Word n → ℝ :=
  (U A).mulVec z
local notation "Dec" => p4Q2PZ37AVD_decode

theorem p4Q2PZ37AVD_encode_decode (z : Idx A → ℝ) :
    Enc A (Dec A z) = z := by
  unfold p4Q2PZ37AVD_encode p4Q2PZ37AVD_decode
  rw [Matrix.mulVec_mulVec,p4Q2PZ37AVD_frame_gram,Matrix.one_mulVec]

theorem p4Q2PZ37AVD_decode_encode (hs : A.transpose = A) (hi : A*A = A)
    (x : Word n → ℝ) :
    Dec A (Enc A x) = A.mulVec x := by
  unfold p4Q2PZ37AVD_encode p4Q2PZ37AVD_decode
  rw [Matrix.mulVec_mulVec,p4Q2PZ37AVD_frame_project A hs hi]

theorem p4Q2PZ37AVD_glue_matrix (hs : A.transpose = A) (hi : A*A = A)
    {ι : Type u} {κ : Type v} (L : Matrix ι (Word n) ℝ) (C : Matrix (Word n) κ ℝ) :
    L * A * C = (L * U A) * ((U A).transpose * C) := by
  calc
    L * A * C =
        L * (U A * (U A).transpose) * C :=
      congrArg
        (fun X : MatN n => L * X * C)
        (p4Q2PZ37AVD_frame_project A hs hi).symm
    _ = (L * U A) * ((U A).transpose * C) := by
      simp only [Matrix.mul_assoc]

theorem p4Q2PZ37AVD_glue_entry (hs : A.transpose = A) (hi : A*A = A)
    {ι : Type u} {κ : Type v} (L : Matrix ι (Word n) ℝ) (C : Matrix (Word n) κ ℝ)
    (i : ι) (j : κ) :
    (L * A * C) i j = ∑ a : Idx A, (L * U A) i a * ((U A).transpose * C) a j :=
  congrArg (fun M : Matrix ι κ ℝ => M i j) (p4Q2PZ37AVD_glue_matrix A hs hi L C)
end General

/-- The row-major coordinate equivalence preserves the Hilbert-Schmidt
pairing, including for rectangular matrices. -/
theorem p4Q2PZ37AVD_flat_pairing (n f : ℕ) (A B : Matrix (Word n) (Word f) ℝ) :
    (∑ w : Word (n+f), Flat n f A w * Flat n f B w) = (A.transpose*B).trace := by
  calc
    _ = ∑ x : Word n × Word f, A x.1 x.2 * B x.1 x.2 := by
      exact Fintype.sum_equiv (S n f).symm _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type_right (fun x : Word n × Word f => A x.1 x.2 * B x.1 x.2)

section Vertex
variable (d e f j k l : ℕ)
local notation "Q" => J d e f j k l
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "BV" => p4Q2PZ37AVD_basisVector
local notation "U" => p4Q2PZ37AVD_frame
local notation "D" => p4Q2PZ37AVD_dim
local notation "Enc" => p4Q2PZ37AVD_encode
local notation "Dec" => p4Q2PZ37AVD_decode

theorem p4Q2PZ37AVD_vertex_dim :
    D Q = Module.finrank ℝ (Br d e f j k l) :=
  (p4Q2PZ37AVD_dim_rank Q).trans (p4Q2PZ37AVC_branch_finrank d e f j k l).symm

theorem p4Q2PZ37AVD_vertex_dimension :
    (D Q : ℝ) = if F j k l then c d j*c e k*c f l else 0 := by
  rw [p4Q2PZ37AVD_vertex_dim,p4Q2PZ37AVC_branch_dimension]

/-- Selected actual supported rectangular intertwiner, not an abstract
irreducible CG map. -/
def p4Q2PZ37AVD_branchBasis (a : Idx Q) : Matrix (Word (d+e)) (Word f) ℝ :=
  (Flat (d+e) f).symm (BV Q a)
local notation "BA" => p4Q2PZ37AVD_branchBasis

theorem p4Q2PZ37AVD_branchBasis_flat (a : Idx Q) :
    Flat (d+e) f (BA d e f j k l a) = BV Q a :=
  (Flat (d+e) f).apply_symm_apply (BV Q a)

theorem p4Q2PZ37AVD_branchBasis_mem (a : Idx Q) :
    BA d e f j k l a ∈ Br d e f j k l := by
  apply (p4Q2PZ37AVC_branch_mem_fixed d e f j k l _).mpr
  rw [p4Q2PZ37AVD_branchBasis_flat]
  exact p4Q2PZ37AVD_basis_fixed Q (p4Q2PZ37AVC_vertex_idempotent d e f j k l) a

theorem p4Q2PZ37AVD_branchBasis_gram (a b : Idx Q) :
    ((BA d e f j k l a).transpose * BA d e f j k l b).trace =
      if a = b then 1 else 0 := by
  rw [← p4Q2PZ37AVD_flat_pairing (d+e) f]
  simp_rw [p4Q2PZ37AVD_branchBasis_flat]
  exact p4Q2PZ37AVD_basis_gram Q a b

theorem p4Q2PZ37AVD_vertex_frame_project : U Q * (U Q).transpose = Q :=
  p4Q2PZ37AVD_frame_project Q (p4Q2PZ37AVC_vertex_symmetric d e f j k l)
    (p4Q2PZ37AVC_vertex_idempotent d e f j k l)

theorem p4Q2PZ37AVD_vertex_entry_resolution (i i' : Word (d+e)) (q q' : Word f) :
    Q (S (d+e) f (i,q)) (S (d+e) f (i',q')) =
      ∑ a : Idx Q, BA d e f j k l a i q * BA d e f j k l a i' q' :=
  p4Q2PZ37AVD_entry_resolution Q (p4Q2PZ37AVC_vertex_symmetric d e f j k l)
    (p4Q2PZ37AVC_vertex_idempotent d e f j k l) _ _

theorem p4Q2PZ37AVD_branch_reconstruct (A : Matrix (Word (d+e)) (Word f) ℝ)
    (hA : A ∈ Br d e f j k l) :
    Dec Q (Enc Q (Flat (d+e) f A)) = Flat (d+e) f A := by
  rw [p4Q2PZ37AVD_decode_encode Q (p4Q2PZ37AVC_vertex_symmetric d e f j k l)
    (p4Q2PZ37AVC_vertex_idempotent d e f j k l)]
  exact (p4Q2PZ37AVC_branch_mem_fixed d e f j k l A).mp hA

theorem p4Q2PZ37AVD_branch_decode_mem (z : Idx Q → ℝ) :
    (Flat (d+e) f).symm (Dec Q z) ∈ Br d e f j k l := by
  apply (p4Q2PZ37AVC_branch_mem_fixed d e f j k l _).mpr
  rw [LinearEquiv.apply_symm_apply]
  have h : Q * U Q = U Q := by
    calc
      _ = (U Q * (U Q).transpose) * U Q := by rw [p4Q2PZ37AVD_vertex_frame_project]
      _ = _ := by rw [Matrix.mul_assoc,p4Q2PZ37AVD_frame_gram,Matrix.mul_one]
  unfold p4Q2PZ37AVD_decode
  rw [Matrix.mulVec_mulVec,h]

theorem p4Q2PZ37AVD_vertex_glue {ι : Type u} {κ : Type v}
    (L : Matrix ι (Word (d+e+f)) ℝ) (C : Matrix (Word (d+e+f)) κ ℝ) :
    L * Q * C = (L * U Q) * ((U Q).transpose * C) :=
  p4Q2PZ37AVD_glue_matrix Q (p4Q2PZ37AVC_vertex_symmetric d e f j k l)
    (p4Q2PZ37AVC_vertex_idempotent d e f j k l) L C
end Vertex

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_mem_range_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_euclideanRange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_Index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_dim_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_euclidean_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_orthonormalBasis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_basisVector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_basis_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_basis_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_column_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_column
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_basis_column_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_column_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_entry_resolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_frame_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_frame_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_encode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_encode_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_decode_encode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_glue_matrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_glue_entry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_flat_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_vertex_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_vertex_dimension
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_branchBasis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_branchBasis_flat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_branchBasis_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_branchBasis_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_vertex_frame_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_vertex_entry_resolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_branch_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_branch_decode_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVD_vertex_glue
