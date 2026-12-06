import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineOrthonormalTrivalentIntertwinerFrameV5_PZ37AVD
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-! AVE R1A: actual binary fusion-tree channels on the original tensor
words, with rectangular equivariant sewing and complete intermediate
projection resolution. The selected branch products are supported maps;
their independence or spanning of a common recoupling space is not assumed. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUS_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "S" => p4Q2PZ37AVB_append
local notation "K" => p4Q2PZ37AVB_kron
local notation "E" => p4Q2PZ37AVB_input
local notation "Q" => p4Q2PZ37AVB_fusionProject
local notation "Br" => p4Q2PZ37AVC_branchSpace
local notation "J" => p4Q2PZ37AVC_vertexProject
local notation "U" => p4Q2PZ37AVD_frame
local notation "BA" => p4Q2PZ37AVD_branchBasis
private abbrev AVEMat (a b : ℕ) := Matrix (Word a) (Word b) ℝ

/-- Rectangular tensor product on the genuine concatenated words. -/
def p4Q2PZ37AVE_rectKron (a b c d : ℕ) (A : AVEMat a b) (B : AVEMat c d) :
    AVEMat (a+c) (b+d) :=
  (A ⊗ₖ B).submatrix (S a c).symm (S b d).symm
local notation "RK" => p4Q2PZ37AVE_rectKron

theorem p4Q2PZ37AVE_rect_square (a c : ℕ) (A : AVEMat a a) (B : AVEMat c c) :
    RK a a c c A B = K a c A B := by
  ext i j
  rfl

theorem p4Q2PZ37AVE_rect_mul (a b c d e f : ℕ)
    (A : AVEMat a b) (B : AVEMat b c) (C : AVEMat d e) (D : AVEMat e f) :
    RK a b d e A C * RK b c e f B D = RK a c d f (A*B) (C*D) := by
  unfold p4Q2PZ37AVE_rectKron
  rw [Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul]

theorem p4Q2PZ37AVE_rect_transpose (a b c d : ℕ) (A : AVEMat a b) (B : AVEMat c d) :
    (RK a b c d A B).transpose = RK b a d c A.transpose B.transpose := by
  ext i j
  rfl

theorem p4Q2PZ37AVE_rect_inter (a b c d : ℕ) (A : AVEMat a b) (B : AVEMat c d)
    (hA : IT a b A) (hB : IT c d B) : IT (a+c) (b+d) (RK a b c d A B) := by
  intro g
  rw [p4Q2PZ37AVB_tensor_append b d g,p4Q2PZ37AVB_tensor_append a c g,
    ← p4Q2PZ37AVE_rect_square b d,← p4Q2PZ37AVE_rect_square a c,
    p4Q2PZ37AVE_rect_mul,p4Q2PZ37AVE_rect_mul,hA g,hB g]

/-- Intermediate left fusion channel before the final total-channel selection. -/
def p4Q2PZ37AVE_leftInput (d e f j k m l : ℕ) : AVEMat (d+e+f) (d+e+f) :=
  K (d+e) f (Q d e j k m) (P f l)
local notation "H" => p4Q2PZ37AVE_leftInput

def p4Q2PZ37AVE_tripleInput (d e f j k l : ℕ) : AVEMat (d+e+f) (d+e+f) :=
  K (d+e) f (E d e j k) (P f l)
local notation "I3" => p4Q2PZ37AVE_tripleInput

theorem p4Q2PZ37AVE_leftInput_inter (d e f j k m l : ℕ) :
    IT (d+e+f) (d+e+f) (H d e f j k m l) := by
  unfold p4Q2PZ37AVE_leftInput
  rw [← p4Q2PZ37AVE_rect_square]
  exact p4Q2PZ37AVE_rect_inter _ _ _ _ _ _
    (p4Q2PZ37AVB_fusion_inter d e j k m) (p4Q2PZ37AUS_channel_inter f l)

theorem p4Q2PZ37AVE_leftInput_symmetric (d e f j k m l : ℕ) :
    (H d e f j k m l).transpose = H d e f j k m l := by
  unfold p4Q2PZ37AVE_leftInput
  rw [p4Q2PZ37AVB_kron_transpose,p4Q2PZ37AVB_fusion_symmetric,p4Q2PZ37AUS_channel_symmetric]

theorem p4Q2PZ37AVE_leftInput_mul (d e f j k m l m' : ℕ) :
    H d e f j k m l * H d e f j k m' l =
      if m=m' then H d e f j k m' l else 0 := by
  unfold p4Q2PZ37AVE_leftInput
  rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AVB_fusion_mul,p4Q2PZ37AUU_channel_idempotent]
  by_cases h : m=m' <;> simp [h,p4Q2PZ37AVB_kron_zero_left]

theorem p4Q2PZ37AVE_leftInput_complete (d e f j k l : ℕ) :
    (∑ m ∈ Finset.range (d+e+1), H d e f j k m l) = I3 d e f j k l := by
  unfold p4Q2PZ37AVE_leftInput p4Q2PZ37AVE_tripleInput
  rw [← p4Q2PZ37AVB_kron_sum_left,p4Q2PZ37AVB_fusion_complete]

theorem p4Q2PZ37AVE_leftInput_comm (d e f j k m l s : ℕ) :
    H d e f j k m l * P (d+e+f) s = P (d+e+f) s * H d e f j k m l :=
  p4Q2PZ37AUS_channel_natural _ _ s _ (p4Q2PZ37AVE_leftInput_inter d e f j k m l)

/-- Genuine left-parenthesized fusion path, with its total channel. -/
def p4Q2PZ37AVE_leftProject (d e f j k m l s : ℕ) : AVEMat (d+e+f) (d+e+f) :=
  H d e f j k m l * P (d+e+f) s
local notation "LQ" => p4Q2PZ37AVE_leftProject

def p4Q2PZ37AVE_totalProject (d e f j k l s : ℕ) : AVEMat (d+e+f) (d+e+f) :=
  I3 d e f j k l * P (d+e+f) s
local notation "TQ" => p4Q2PZ37AVE_totalProject

theorem p4Q2PZ37AVE_leftProject_inter (d e f j k m l s : ℕ) :
    IT (d+e+f) (d+e+f) (LQ d e f j k m l s) :=
  p4Q2PZ37AUM_inter_comp _ _ _ _ _ (p4Q2PZ37AVE_leftInput_inter d e f j k m l)
    (p4Q2PZ37AUS_channel_inter _ s)

theorem p4Q2PZ37AVE_leftProject_symmetric (d e f j k m l s : ℕ) :
    (LQ d e f j k m l s).transpose = LQ d e f j k m l s := by
  unfold p4Q2PZ37AVE_leftProject
  rw [Matrix.transpose_mul,p4Q2PZ37AVE_leftInput_symmetric,
    p4Q2PZ37AUS_channel_symmetric,← p4Q2PZ37AVE_leftInput_comm]

theorem p4Q2PZ37AVE_leftProject_mul (d e f j k m l s m' s' : ℕ) :
    LQ d e f j k m l s * LQ d e f j k m' l s' =
      if m=m' ∧ s=s' then LQ d e f j k m' l s' else 0 := by
  calc
    _ = H d e f j k m l * (P (d+e+f) s * H d e f j k m' l) * P (d+e+f) s' := by
      unfold p4Q2PZ37AVE_leftProject
      simp only [Matrix.mul_assoc]
    _ = (H d e f j k m l * H d e f j k m' l) * (P (d+e+f) s * P (d+e+f) s') := by
      rw [← p4Q2PZ37AVE_leftInput_comm d e f j k m' l s]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [p4Q2PZ37AVE_leftInput_mul,p4Q2PZ37AUU_channel_mul]
      by_cases hm : m=m' <;> by_cases hs : s=s' <;>
        simp [hm,hs,p4Q2PZ37AVE_leftProject]

theorem p4Q2PZ37AVE_leftProject_idempotent (d e f j k m l s : ℕ) :
    LQ d e f j k m l s * LQ d e f j k m l s = LQ d e f j k m l s := by
  rw [p4Q2PZ37AVE_leftProject_mul,if_pos ⟨rfl,rfl⟩]

theorem p4Q2PZ37AVE_leftProject_complete (d e f j k l s : ℕ) :
    (∑ m ∈ Finset.range (d+e+1), LQ d e f j k m l s) = TQ d e f j k l s := by
  unfold p4Q2PZ37AVE_leftProject p4Q2PZ37AVE_totalProject
  rw [← Finset.sum_mul,p4Q2PZ37AVE_leftInput_complete]

theorem p4Q2PZ37AVE_leftProject_total_complete (d e f j k l : ℕ) :
    (∑ m ∈ Finset.range (d+e+1), ∑ s ∈ Finset.range (d+e+f+1),
      LQ d e f j k m l s) = I3 d e f j k l := by
  have h := p4Q2PZ37AUV_complete (d+e+f)
  change (∑ s ∈ Finset.range (d+e+f+1), P (d+e+f) s) = 1 at h
  unfold p4Q2PZ37AVE_leftProject
  simp_rw [← Finset.mul_sum,h,mul_one]
  exact p4Q2PZ37AVE_leftInput_complete d e f j k l

theorem p4Q2PZ37AVE_left_frame (d e f j k m l s : ℕ) :
    U (LQ d e f j k m l s) * (U (LQ d e f j k m l s)).transpose = LQ d e f j k m l s :=
  p4Q2PZ37AVD_frame_project _ (p4Q2PZ37AVE_leftProject_symmetric d e f j k m l s)
    (p4Q2PZ37AVE_leftProject_idempotent d e f j k m l s)

theorem p4Q2PZ37AVE_total_frame_resolution (d e f j k l s : ℕ) :
    (∑ m ∈ Finset.range (d+e+1),
      U (LQ d e f j k m l s) * (U (LQ d e f j k m l s)).transpose) = TQ d e f j k l s := by
  simp_rw [p4Q2PZ37AVE_left_frame]
  exact p4Q2PZ37AVE_leftProject_complete d e f j k l s

/-- Compose two genuine trivalent intertwiners on an internal tensor carrier p. -/
def p4Q2PZ37AVE_sew (d e f p q : ℕ) (A : AVEMat (d+e) p) (B : AVEMat (p+f) q) :
    AVEMat (d+e+f) q :=
  RK (d+e) p f f A (1 : AVEMat f f) * B
local notation "Sew" => p4Q2PZ37AVE_sew

theorem p4Q2PZ37AVE_sew_inter (d e f p q : ℕ) (A : AVEMat (d+e) p) (B : AVEMat (p+f) q)
    (hA : IT (d+e) p A) (hB : IT (p+f) q B) : IT (d+e+f) q (Sew d e f p q A B) :=
  p4Q2PZ37AUM_inter_comp _ _ _ _ _ (p4Q2PZ37AVE_rect_inter _ _ _ _ A _
    hA (p4Q2PZ37AUM_inter_id f)) hB

theorem p4Q2PZ37AVE_branch_fusion_support (d e p j k m : ℕ) (A : AVEMat (d+e) p)
    (hA : A ∈ Br d e p j k m) : Q d e j k m * A = A := by
  obtain ⟨⟨hE,hP⟩,hI⟩ := (p4Q2PZ37AVC_branch_mem_iff d e p j k m A).mp hA
  have hN := p4Q2PZ37AUS_channel_natural (d+e) p m A hI
  unfold p4Q2PZ37AVB_fusionProject
  rw [Matrix.mul_assoc,← hN,hP,hE]

theorem p4Q2PZ37AVE_sew_left_support (d e f p q j k m l s : ℕ)
    (A : AVEMat (d+e) p) (B : AVEMat (p+f) q)
    (hA : A ∈ Br d e p j k m) (hB : B ∈ Br p f q m l s) :
    H d e f j k m l * Sew d e f p q A B = Sew d e f p q A B := by
  obtain ⟨⟨_,hAP⟩,_⟩ := (p4Q2PZ37AVC_branch_mem_iff d e p j k m A).mp hA
  obtain ⟨⟨hBE,_⟩,_⟩ := (p4Q2PZ37AVC_branch_mem_iff p f q m l s B).mp hB
  have hAQ := p4Q2PZ37AVE_branch_fusion_support d e p j k m A hA
  unfold p4Q2PZ37AVE_sew
  calc
    _ = (H d e f j k m l * RK (d+e) p f f A 1) * B := by rw [Matrix.mul_assoc]
    _ = RK (d+e) p f f A (P f l) * B := by
      unfold p4Q2PZ37AVE_leftInput
      rw [← p4Q2PZ37AVE_rect_square (d+e) f,p4Q2PZ37AVE_rect_mul,hAQ,mul_one]
    _ = (RK (d+e) p f f A 1 * E p f m l) * B := by
      unfold p4Q2PZ37AVB_input
      rw [← p4Q2PZ37AVE_rect_square p f,p4Q2PZ37AVE_rect_mul,hAP,one_mul]
    _ = _ := by rw [Matrix.mul_assoc,hBE]

theorem p4Q2PZ37AVE_sew_output_support (d e f p q j k m l s : ℕ)
    (A : AVEMat (d+e) p) (B : AVEMat (p+f) q)
    (hA : A ∈ Br d e p j k m) (hB : B ∈ Br p f q m l s) :
    P (d+e+f) s * Sew d e f p q A B = Sew d e f p q A B := by
  obtain ⟨_,hAI⟩ := (p4Q2PZ37AVC_branch_mem_iff d e p j k m A).mp hA
  obtain ⟨⟨_,hBP⟩,hBI⟩ := (p4Q2PZ37AVC_branch_mem_iff p f q m l s B).mp hB
  have hN := p4Q2PZ37AUS_channel_natural (d+e+f) q s _ (p4Q2PZ37AVE_sew_inter d e f p q A B hAI hBI)
  rw [← hN]
  unfold p4Q2PZ37AVE_sew
  rw [Matrix.mul_assoc,hBP]

theorem p4Q2PZ37AVE_sew_path_support (d e f p q j k m l s : ℕ)
    (A : AVEMat (d+e) p) (B : AVEMat (p+f) q)
    (hA : A ∈ Br d e p j k m) (hB : B ∈ Br p f q m l s) :
    LQ d e f j k m l s * Sew d e f p q A B = Sew d e f p q A B := by
  unfold p4Q2PZ37AVE_leftProject
  rw [Matrix.mul_assoc,p4Q2PZ37AVE_sew_output_support d e f p q j k m l s A B hA hB,
    p4Q2PZ37AVE_sew_left_support d e f p q j k m l s A B hA hB]

theorem p4Q2PZ37AVE_basis_sew_path_support (d e f p q j k m l s : ℕ)
    (a : p4Q2PZ37AVD_Index (J d e p j k m))
    (b : p4Q2PZ37AVD_Index (J p f q m l s)) :
    LQ d e f j k m l s * Sew d e f p q (BA d e p j k m a) (BA p f q m l s b) =
      Sew d e f p q (BA d e p j k m a) (BA p f q m l s b) :=
  p4Q2PZ37AVE_sew_path_support d e f p q j k m l s _ _
    (p4Q2PZ37AVD_branchBasis_mem d e p j k m a) (p4Q2PZ37AVD_branchBasis_mem p f q m l s b)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_rectKron
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_rect_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_rect_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_rect_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_rect_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftInput
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_tripleInput
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftInput_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftInput_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftInput_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftInput_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftInput_comm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_totalProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftProject_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftProject_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftProject_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftProject_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftProject_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftProject_total_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_left_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_total_frame_resolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_sew
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_sew_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_branch_fusion_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_sew_left_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_sew_output_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_sew_path_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_basis_sew_path_support
