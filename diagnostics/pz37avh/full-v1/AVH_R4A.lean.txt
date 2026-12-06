import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineLeftRightFusionEquivalenceV5_PZ37AVG
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! AVH R4A: orthogonal recoupling of actual supported intertwiner spaces.
Vectorize the genuine rectangular maps, form the Haar-supported projector
for each internal channel, and concatenate the AVD orthonormal frames.
All multiplicities remain in the dependent index types. The resulting
overlap matrices are not asserted to be numerical irreducible 6j symbols. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 1500

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "P" => p4Q2PZ37AUS_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "K" => p4Q2PZ37AVB_kron
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "Sp" => p4Q2PZ37AVG_supportedSpace
local notation "U" => p4Q2PZ37AVD_frame
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "LQ" => p4Q2PZ37AVE_leftProject
local notation "RQ" => p4Q2PZ37AVG_rightProject
local notation "TQ" => p4Q2PZ37AVE_totalProject
private abbrev AVHMat (a b : ℕ) := Matrix (Word a) (Word b) ℝ

/-- Genuine Haar projector on vectorized supported rectangular intertwiners. -/
def p4Q2PZ37AVH_project (a q s : ℕ) (A : AVHMat a a) :
    AVHMat (a+q) (a+q) :=
  K a q A (P q s) * P (a+q) 0
local notation "JH" => p4Q2PZ37AVH_project

theorem p4Q2PZ37AVH_input_comm (a q s : ℕ) (A : AVHMat a a) (hA : IT a a A) :
    K a q A (P q s) * P (a+q) 0 = P (a+q) 0 * K a q A (P q s) := by
  apply p4Q2PZ37AUS_channel_natural (a+q) (a+q) 0
  rw [← p4Q2PZ37AVE_rect_square]
  exact p4Q2PZ37AVE_rect_inter a a q q A (P q s) hA
    (p4Q2PZ37AUS_channel_inter q s)

theorem p4Q2PZ37AVH_project_symmetric (a q s : ℕ) (A : AVHMat a a)
    (hA : IT a a A) (hs : A.transpose = A) :
    (JH a q s A).transpose = JH a q s A := by
  unfold p4Q2PZ37AVH_project
  rw [Matrix.transpose_mul,p4Q2PZ37AVB_kron_transpose,
    p4Q2PZ37AUS_channel_symmetric,p4Q2PZ37AUS_channel_symmetric,hs,
    ← p4Q2PZ37AVH_input_comm a q s A hA]

theorem p4Q2PZ37AVH_project_mul (a q s : ℕ) (A B : AVHMat a a) (hB : IT a a B) :
    JH a q s A * JH a q s B = JH a q s (A*B) := by
  unfold p4Q2PZ37AVH_project
  calc
    _ = K a q A (P q s) * (P (a+q) 0 * K a q B (P q s)) * P (a+q) 0 := by
      simp only [Matrix.mul_assoc]
    _ = (K a q A (P q s) * K a q B (P q s)) * (P (a+q) 0 * P (a+q) 0) := by
      rw [← p4Q2PZ37AVH_input_comm a q s B hB]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AUU_channel_idempotent,
        p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AVH_project_idempotent (a q s : ℕ) (A : AVHMat a a)
    (hA : IT a a A) (hi : A*A=A) :
    JH a q s A * JH a q s A = JH a q s A := by
  rw [p4Q2PZ37AVH_project_mul a q s A A hA,hi]

theorem p4Q2PZ37AVH_project_zero (a q s : ℕ) : JH a q s (0 : AVHMat a a) = 0 := by
  unfold p4Q2PZ37AVH_project
  rw [p4Q2PZ37AVB_kron_zero_left,Matrix.zero_mul]

theorem p4Q2PZ37AVH_project_sum (a q s : ℕ) (t : Finset ℕ) (A : ℕ → AVHMat a a) :
    (∑ n ∈ t,JH a q s (A n)) = JH a q s (∑ n ∈ t,A n) := by
  unfold p4Q2PZ37AVH_project
  rw [← Matrix.sum_mul,← p4Q2PZ37AVB_kron_sum_left]

theorem p4Q2PZ37AVH_project_fixed_iff (a q s : ℕ) (A : AVHMat a a)
    (hA : IT a a A) (hi : A*A=A) (v : Word (a+q) → ℝ) :
    (JH a q s A).mulVec v = v ↔
      (K a q A (P q s)).mulVec v = v ∧ (P (a+q) 0).mulVec v = v := by
  let B := K a q A (P q s)
  have hBB : B*B=B := by
    change K a q A (P q s)*K a q A (P q s) = K a q A (P q s)
    rw [← p4Q2PZ37AVB_kron_mul,hi,p4Q2PZ37AUU_channel_idempotent]
  have hB : B * JH a q s A = JH a q s A := by
    change B * (B*P (a+q) 0) = B*P (a+q) 0
    rw [← Matrix.mul_assoc,hBB]
  have hP : P (a+q) 0 * JH a q s A = JH a q s A := by
    change P (a+q) 0 * (B*P (a+q) 0) = B*P (a+q) 0
    have hc : B*P (a+q) 0 = P (a+q) 0*B := p4Q2PZ37AVH_input_comm a q s A hA
    rw [← Matrix.mul_assoc,← hc,Matrix.mul_assoc,p4Q2PZ37AUU_channel_idempotent]
  constructor
  · intro hv
    refine ⟨?_,?_⟩
    · change B.mulVec v = v
      calc
        _ = B.mulVec ((JH a q s A).mulVec v) := by rw [hv]
        _ = v := by rw [Matrix.mulVec_mulVec,hB,hv]
    · calc
        _ = (P (a+q) 0).mulVec ((JH a q s A).mulVec v) := by rw [hv]
        _ = v := by rw [Matrix.mulVec_mulVec,hP,hv]
  · rintro ⟨hB',hP'⟩
    unfold p4Q2PZ37AVH_project
    rw [← Matrix.mulVec_mulVec,hP',hB']

theorem p4Q2PZ37AVH_matrix_support (a q s : ℕ) (A : AVHMat a a)
    (hA : IT a a A) (hi : A*A=A) (C : AVHMat a q) :
    (JH a q s A).mulVec (Flat a q C) = Flat a q C ↔ C ∈ Sp a q s A := by
  rw [p4Q2PZ37AVH_project_fixed_iff a q s A hA hi,
    p4Q2PZ37AUS_channel_zero,p4Q2PZ37AUJ_project_fixed_iff,
    p4Q2PZ37AVC_flat_fixed_iff,p4Q2PZ37AVC_flat_mul,
    p4Q2PZ37AUS_channel_symmetric,p4Q2PZ37AVG_supported_mem]
  constructor
  · rintro ⟨h,hI⟩
    have hc := (Flat a q).injective h
    refine ⟨?_,?_,hI⟩
    · calc
        A*C = A*(A*C*P q s) := by rw [hc]
        _ = C := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,hc]
    · calc
        C*P q s = (A*C*P q s)*P q s := by rw [hc]
        _ = C := by rw [Matrix.mul_assoc (A*C),p4Q2PZ37AUU_channel_idempotent,hc]
  · rintro ⟨hL,hR,hI⟩
    refine ⟨?_,hI⟩
    rw [hL,hR]

section FrameAlgebra
variable {n : ℕ} (A B : AVHMat n n)

theorem p4Q2PZ37AVH_frame_fixed (hs : A.transpose=A) (hi : A*A=A) :
    A*U A = U A := by
  calc
    A*U A = (U A*(U A).transpose)*U A :=
      congrArg (fun M : AVHMat n n => M*U A) (p4Q2PZ37AVD_frame_project A hs hi).symm
    _ = _ := by rw [Matrix.mul_assoc,p4Q2PZ37AVD_frame_gram,Matrix.mul_one]

theorem p4Q2PZ37AVH_frame_transpose_fixed (hs : A.transpose=A) (hi : A*A=A) :
    (U A).transpose*A = (U A).transpose := by
  have h := congrArg Matrix.transpose (p4Q2PZ37AVH_frame_fixed A hs hi)
  simpa only [Matrix.transpose_mul,hs] using h

theorem p4Q2PZ37AVH_frame_cross_zero (hsA : A.transpose=A) (hiA : A*A=A)
    (hsB : B.transpose=B) (hiB : B*B=B) (hAB : A*B=0) :
    (U A).transpose*U B = 0 := by
  calc
    _ = ((U A).transpose*A)*(B*U B) := by
      rw [p4Q2PZ37AVH_frame_transpose_fixed A hsA hiA,p4Q2PZ37AVH_frame_fixed B hsB hiB]
    _ = (U A).transpose*(A*B)*U B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hAB,Matrix.mul_zero,Matrix.zero_mul]
end FrameAlgebra

section Family
variable {n : ℕ} (F : ℕ → AVHMat n n)

/-- Concatenate independent orthonormal frames, retaining the channel labels. -/
def p4Q2PZ37AVH_familyFrame {N : ℕ} :
    Matrix (Word n) (Sigma (fun m : Fin N => Idx (F m.val))) ℝ :=
  fun w x => U (F x.1.val) w x.2
local notation "UF" => p4Q2PZ37AVH_familyFrame

theorem p4Q2PZ37AVH_family_gram {N : ℕ}
    (hs : ∀ m, (F m).transpose=F m) (hi : ∀ m, F m*F m=F m)
    (hz : ∀ m m', m≠m' → F m*F m'=0) :
    (UF (N:=N) F).transpose*UF (N:=N) F = 1 := by
  ext a b
  obtain ⟨m,i⟩ := a
  obtain ⟨m',j⟩ := b
  by_cases h : m=m'
  · subst m'
    have he : ((U (F m.val)).transpose*U (F m.val)) i j =
        (1 : Matrix (Idx (F m.val)) (Idx (F m.val)) ℝ) i j :=
      congrArg (fun M : Matrix (Idx (F m.val)) (Idx (F m.val)) ℝ => M i j)
        (p4Q2PZ37AVD_frame_gram (F m.val))
    change ((U (F m.val)).transpose*U (F m.val)) i j =
      (1 : Matrix (Sigma (fun m : Fin N => Idx (F m.val))) (Sigma (fun m : Fin N => Idx (F m.val))) ℝ) ⟨m,i⟩ ⟨m,j⟩
    rw [he,Matrix.one_apply,Matrix.one_apply]
    by_cases hij : i=j
    · subst j
      simp
    · have hinj : Function.Injective
          (fun t : Idx (F m.val) => (⟨m,t⟩ : Sigma (fun k : Fin N => Idx (F k.val)))) :=
        @sigma_mk_injective (Fin N) (fun k : Fin N => Idx (F k.val)) m
      have hne : (⟨m,i⟩ : Sigma (fun k : Fin N => Idx (F k.val))) ≠ ⟨m,j⟩ :=
        fun hσ => hij (hinj hσ)
      rw [if_neg hij,if_neg hne]
  · have hv : m.val≠m'.val := fun he => h (Fin.ext he)
    have hc : ((U (F m.val)).transpose*U (F m'.val)) i j =
        (0 : Matrix (Idx (F m.val)) (Idx (F m'.val)) ℝ) i j :=
      congrArg (fun M : Matrix (Idx (F m.val)) (Idx (F m'.val)) ℝ => M i j)
        (p4Q2PZ37AVH_frame_cross_zero (F m.val) (F m'.val)
          (hs m.val) (hi m.val) (hs m'.val) (hi m'.val) (hz _ _ hv))
    change ((U (F m.val)).transpose*U (F m'.val)) i j =
      (1 : Matrix (Sigma (fun m : Fin N => Idx (F m.val))) (Sigma (fun m : Fin N => Idx (F m.val))) ℝ) ⟨m,i⟩ ⟨m',j⟩
    rw [hc,Matrix.zero_apply,Matrix.one_apply]
    have hn : (⟨m,i⟩ : (Sigma (fun m : Fin N => Idx (F m.val)))) ≠ ⟨m',j⟩ := fun he => h (congrArg Sigma.fst he)
    rw [if_neg hn]

theorem p4Q2PZ37AVH_family_project {N : ℕ}
    (hs : ∀ m, (F m).transpose=F m) (hi : ∀ m, F m*F m=F m) :
    UF (N:=N) F*(UF (N:=N) F).transpose = ∑ m ∈ Finset.range N,F m := by
  ext i j
  change (∑ x : (Sigma (fun m : Fin N => Idx (F m.val))), U (F x.1.val) i x.2 * U (F x.1.val) j x.2) =
    (∑ m ∈ Finset.range N,F m) i j
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ m : Fin N,F m.val i j := by
      apply Finset.sum_congr rfl
      intro m _
      exact (p4Q2PZ37AVD_entry_resolution (F m.val) (hs m.val) (hi m.val) i j).symm
    _ = ∑ m ∈ Finset.range N,F m i j :=
      Fin.sum_univ_eq_sum_range (fun m : ℕ => F m i j) N
    _ = _ := by simp only [Matrix.sum_apply]
end Family

section Recoupling
variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (L : Matrix (Word n) ι ℝ) (V : Matrix (Word n) κ ℝ)

def p4Q2PZ37AVH_overlap : Matrix ι κ ℝ := L.transpose*V
local notation "O" => p4Q2PZ37AVH_overlap

omit [DecidableEq ι] in
theorem p4Q2PZ37AVH_overlap_transpose_mul (hL : L*L.transpose=V*V.transpose)
    (hV : V.transpose*V=1) : (O L V).transpose*O L V=1 := by
  unfold p4Q2PZ37AVH_overlap
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _ = V.transpose*(L*L.transpose)*V := by simp only [Matrix.mul_assoc]
    _ = V.transpose*(V*V.transpose)*V := congrArg (fun A : AVHMat n n => V.transpose*A*V) hL
    _ = _ := by simp only [Matrix.mul_assoc,hV,Matrix.mul_one]

omit [DecidableEq κ] in
theorem p4Q2PZ37AVH_overlap_mul_transpose (hL : L.transpose*L=1)
    (hV : L*L.transpose=V*V.transpose) : O L V*(O L V).transpose=1 := by
  unfold p4Q2PZ37AVH_overlap
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _ = L.transpose*(V*V.transpose)*L := by simp only [Matrix.mul_assoc]
    _ = L.transpose*(L*L.transpose)*L := congrArg (fun A : AVHMat n n => L.transpose*A*L) hV.symm
    _ = _ := by simp only [Matrix.mul_assoc,hL,Matrix.mul_one]

omit [DecidableEq ι] in
theorem p4Q2PZ37AVH_overlap_reconstruct (hL : L*L.transpose=V*V.transpose)
    (hV : V.transpose*V=1) : L*O L V=V := by
  unfold p4Q2PZ37AVH_overlap
  calc
    _ = (L*L.transpose)*V := by rw [Matrix.mul_assoc]
    _ = (V*V.transpose)*V := congrArg (fun A : AVHMat n n => A*V) hL
    _ = _ := by rw [Matrix.mul_assoc,hV,Matrix.mul_one]

omit [DecidableEq κ] in
theorem p4Q2PZ37AVH_overlap_inverse_reconstruct (hL : L.transpose*L=1)
    (hV : L*L.transpose=V*V.transpose) : V*(O L V).transpose=L := by
  unfold p4Q2PZ37AVH_overlap
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]
  calc
    _ = (V*V.transpose)*L := by rw [Matrix.mul_assoc]
    _ = (L*L.transpose)*L := congrArg (fun A : AVHMat n n => A*L) hV.symm
    _ = _ := by rw [Matrix.mul_assoc,hL,Matrix.mul_one]
end Recoupling

section Genuine
variable (d e f q j k l s : ℕ)
local notation "Adeg" => (d+e+f)
local notation "Ndeg" => (d+e+f+q)
local notation "JL" => (fun m : ℕ => JH Adeg q s (LQ d e f j k m l s))
local notation "JR" => (fun m : ℕ => JH Adeg q s (RQ d e f j k m l s))
local notation "JT" => (JH Adeg q s (TQ d e f j k l s))

def p4Q2PZ37AVH_leftFrame :
    Matrix (Word Ndeg) (Sigma (fun m : Fin (d+e+1) => Idx (JL m.val))) ℝ :=
  p4Q2PZ37AVH_familyFrame (N:=d+e+1) JL
local notation "UL" => p4Q2PZ37AVH_leftFrame

def p4Q2PZ37AVH_rightFrame :
    Matrix (Word Ndeg) (Sigma (fun m : Fin (e+f+1) => Idx (JR m.val))) ℝ :=
  p4Q2PZ37AVH_familyFrame (N:=e+f+1) JR
local notation "UR" => p4Q2PZ37AVH_rightFrame

private theorem avh_left_hs (m : ℕ) : (JL m).transpose=JL m :=
  p4Q2PZ37AVH_project_symmetric Adeg q s _ (p4Q2PZ37AVE_leftProject_inter d e f j k m l s)
    (p4Q2PZ37AVE_leftProject_symmetric d e f j k m l s)

private theorem avh_left_hi (m : ℕ) : JL m*JL m=JL m :=
  p4Q2PZ37AVH_project_idempotent Adeg q s _ (p4Q2PZ37AVE_leftProject_inter d e f j k m l s)
    (p4Q2PZ37AVE_leftProject_idempotent d e f j k m l s)

private theorem avh_right_hs (m : ℕ) : (JR m).transpose=JR m :=
  p4Q2PZ37AVH_project_symmetric Adeg q s _ (p4Q2PZ37AVG_right_inter d e f j k m l s)
    (p4Q2PZ37AVG_right_symmetric d e f j k m l s)

private theorem avh_right_hi (m : ℕ) : JR m*JR m=JR m :=
  p4Q2PZ37AVH_project_idempotent Adeg q s _ (p4Q2PZ37AVG_right_inter d e f j k m l s)
    (p4Q2PZ37AVG_right_idempotent d e f j k m l s)

theorem p4Q2PZ37AVH_left_gram : (UL d e f q j k l s).transpose*UL d e f q j k l s=1 := by
  apply p4Q2PZ37AVH_family_gram (N:=d+e+1) JL
    (avh_left_hs d e f q j k l s) (avh_left_hi d e f q j k l s)
  intro m m' h
  rw [p4Q2PZ37AVH_project_mul Adeg q s _ _ (p4Q2PZ37AVE_leftProject_inter d e f j k m' l s),
    p4Q2PZ37AVE_leftProject_mul]
  simp only [h,false_and,if_false,p4Q2PZ37AVH_project_zero]

theorem p4Q2PZ37AVH_right_gram : (UR d e f q j k l s).transpose*UR d e f q j k l s=1 := by
  apply p4Q2PZ37AVH_family_gram (N:=e+f+1) JR
    (avh_right_hs d e f q j k l s) (avh_right_hi d e f q j k l s)
  intro m m' h
  rw [p4Q2PZ37AVH_project_mul Adeg q s _ _ (p4Q2PZ37AVG_right_inter d e f j k m' l s),
    p4Q2PZ37AVG_right_mul]
  simp only [h,false_and,if_false,p4Q2PZ37AVH_project_zero]

theorem p4Q2PZ37AVH_left_project : UL d e f q j k l s*(UL d e f q j k l s).transpose=JT := by
  calc
    _ = ∑ m ∈ Finset.range (d+e+1), JL m :=
      p4Q2PZ37AVH_family_project (N:=d+e+1) JL (avh_left_hs d e f q j k l s)
        (avh_left_hi d e f q j k l s)
    _ = JH Adeg q s (∑ m ∈ Finset.range (d+e+1),LQ d e f j k m l s) :=
      p4Q2PZ37AVH_project_sum Adeg q s _ _
    _ = JT := congrArg (JH Adeg q s) (p4Q2PZ37AVE_leftProject_complete d e f j k l s)

theorem p4Q2PZ37AVH_right_project : UR d e f q j k l s*(UR d e f q j k l s).transpose=JT := by
  calc
    _ = ∑ m ∈ Finset.range (e+f+1), JR m :=
      p4Q2PZ37AVH_family_project (N:=e+f+1) JR (avh_right_hs d e f q j k l s)
        (avh_right_hi d e f q j k l s)
    _ = JH Adeg q s (∑ m ∈ Finset.range (e+f+1),RQ d e f j k m l s) :=
      p4Q2PZ37AVH_project_sum Adeg q s _ _
    _ = JT := congrArg (JH Adeg q s) (p4Q2PZ37AVG_right_complete d e f j k l s)

theorem p4Q2PZ37AVH_left_right_project :
    UL d e f q j k l s*(UL d e f q j k l s).transpose =
      UR d e f q j k l s*(UR d e f q j k l s).transpose :=
  (p4Q2PZ37AVH_left_project d e f q j k l s).trans
    (p4Q2PZ37AVH_right_project d e f q j k l s).symm

/-- The common resolution is the actual total supported intertwiner space. -/
theorem p4Q2PZ37AVH_total_fixed (C : AVHMat Adeg q) :
    (JT).mulVec (Flat Adeg q C) = Flat Adeg q C ↔
      C ∈ p4Q2PZ37AVG_totalSpace d e f q j k l s := by
  have hI : IT Adeg Adeg (TQ d e f j k l s) := by
    unfold p4Q2PZ37AVE_totalProject
    exact p4Q2PZ37AUM_inter_comp _ _ _ _ _
      (p4Q2PZ37AVC_input_inter d e f j k l) (p4Q2PZ37AUS_channel_inter Adeg s)
  have hi : TQ d e f j k l s*TQ d e f j k l s=TQ d e f j k l s := by
    let B := p4Q2PZ37AVE_tripleInput d e f j k l
    have hB : B*B=B := p4Q2PZ37AVC_input_idempotent d e f j k l
    have hc : B*P Adeg s=P Adeg s*B :=
      p4Q2PZ37AUS_channel_natural Adeg Adeg s B (p4Q2PZ37AVC_input_inter d e f j k l)
    change (B*P Adeg s)*(B*P Adeg s)=B*P Adeg s
    calc
      _ = B*(P Adeg s*B)*P Adeg s := by simp only [Matrix.mul_assoc]
      _ = (B*B)*(P Adeg s*P Adeg s) := by rw [← hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB,p4Q2PZ37AUU_channel_idempotent]
  exact p4Q2PZ37AVH_matrix_support Adeg q s _ hI hi C

def p4Q2PZ37AVH_recoupling :=
  p4Q2PZ37AVH_overlap (UL d e f q j k l s) (UR d e f q j k l s)
local notation "Rec" => p4Q2PZ37AVH_recoupling

theorem p4Q2PZ37AVH_recoupling_transpose_mul :
    (Rec d e f q j k l s).transpose*Rec d e f q j k l s=1 :=
  p4Q2PZ37AVH_overlap_transpose_mul _ _
    (p4Q2PZ37AVH_left_right_project d e f q j k l s) (p4Q2PZ37AVH_right_gram d e f q j k l s)

theorem p4Q2PZ37AVH_recoupling_mul_transpose :
    Rec d e f q j k l s*(Rec d e f q j k l s).transpose=1 :=
  p4Q2PZ37AVH_overlap_mul_transpose _ _
    (p4Q2PZ37AVH_left_gram d e f q j k l s) (p4Q2PZ37AVH_left_right_project d e f q j k l s)

theorem p4Q2PZ37AVH_recoupling_reconstruct :
    UL d e f q j k l s*Rec d e f q j k l s=UR d e f q j k l s :=
  p4Q2PZ37AVH_overlap_reconstruct _ _
    (p4Q2PZ37AVH_left_right_project d e f q j k l s) (p4Q2PZ37AVH_right_gram d e f q j k l s)

theorem p4Q2PZ37AVH_recoupling_inverse :
    UR d e f q j k l s*(Rec d e f q j k l s).transpose=UL d e f q j k l s :=
  p4Q2PZ37AVH_overlap_inverse_reconstruct _ _
    (p4Q2PZ37AVH_left_gram d e f q j k l s) (p4Q2PZ37AVH_left_right_project d e f q j k l s)

theorem p4Q2PZ37AVH_recoupling_pairing
    (i : Sigma (fun m : Fin (d+e+1) => Idx (JL m.val)))
    (v : Sigma (fun m : Fin (e+f+1) => Idx (JR m.val))) :
    Rec d e f q j k l s i v =
      (((Flat Adeg q).symm (p4Q2PZ37AVD_basisVector (JL i.1.val) i.2)).transpose *
        (Flat Adeg q).symm (p4Q2PZ37AVD_basisVector (JR v.1.val) v.2)).trace := by
  have h := p4Q2PZ37AVD_flat_pairing Adeg q
      ((Flat Adeg q).symm (p4Q2PZ37AVD_basisVector (JL i.1.val) i.2))
      ((Flat Adeg q).symm (p4Q2PZ37AVD_basisVector (JR v.1.val) v.2))
  simp only [LinearEquiv.apply_symm_apply] at h
  simpa only [p4Q2PZ37AVH_recoupling,p4Q2PZ37AVH_overlap,
    p4Q2PZ37AVH_leftFrame,p4Q2PZ37AVH_rightFrame,p4Q2PZ37AVH_familyFrame,
    Matrix.mul_apply,Matrix.transpose_apply,p4Q2PZ37AVD_frame] using h

theorem p4Q2PZ37AVH_left_basis_generated
    (m : Fin (d+e+1)) (i : Idx (JL m.val)) :
    (Flat Adeg q).symm (p4Q2PZ37AVD_basisVector (JL m.val) i) ∈
      p4Q2PZ37AVF_generated d e f (d+e) q j k m.val l s := by
  rw [p4Q2PZ37AVG_left_channel_complete]
  apply (p4Q2PZ37AVH_matrix_support Adeg q s (LQ d e f j k m.val l s)
    (p4Q2PZ37AVE_leftProject_inter d e f j k m.val l s)
    (p4Q2PZ37AVE_leftProject_idempotent d e f j k m.val l s) _).mp
  rw [LinearEquiv.apply_symm_apply]
  exact p4Q2PZ37AVD_basis_fixed (JL m.val) (avh_left_hi d e f q j k l s m.val) i

theorem p4Q2PZ37AVH_right_basis_generated
    (m : Fin (e+f+1)) (i : Idx (JR m.val)) :
    (Flat Adeg q).symm (p4Q2PZ37AVD_basisVector (JR m.val) i) ∈
      p4Q2PZ37AVG_rightGeneratedChannel d e f q j k m.val l s := by
  rw [p4Q2PZ37AVG_right_channel_complete]
  apply (p4Q2PZ37AVH_matrix_support Adeg q s (RQ d e f j k m.val l s)
    (p4Q2PZ37AVG_right_inter d e f j k m.val l s)
    (p4Q2PZ37AVG_right_idempotent d e f j k m.val l s) _).mp
  rw [LinearEquiv.apply_symm_apply]
  exact p4Q2PZ37AVD_basis_fixed (JR m.val) (avh_right_hi d e f q j k l s m.val) i
end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_input_comm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_project_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_project_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_project_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_project_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_project_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_project_fixed_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_matrix_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_frame_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_frame_transpose_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_frame_cross_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_familyFrame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_family_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_family_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_overlap_transpose_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_overlap_mul_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_overlap_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_overlap_inverse_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_leftFrame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_rightFrame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_left_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_right_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_left_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_right_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_left_right_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_total_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_recoupling
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_recoupling_transpose_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_recoupling_mul_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_recoupling_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_recoupling_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_recoupling_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_left_basis_generated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVH_right_basis_generated
