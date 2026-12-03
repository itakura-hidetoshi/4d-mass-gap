import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRightTripleBlockIdentificationV5_PZ37AVQ
import Mathlib.Tactic

/-! AVR: transport the genuine AVK sewn triple with external vertex a from
the cyclic carrier (b,c,d,a) to the actual AVI carrier (a,b,c,d).
The word equivalence includes both outer associators, the block swap and
the inner associator. Retain every coefficient index and synthesis kernel.
Tree 3 uses the right inner frame and tree 4 the left inner frame, hence
the lifted local recoupling is transposed. Compare the quotient with the
AVQ local and global overlap without asserting generator independence. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 2000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "P" => p4Q2PZ37AUS_channel
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "K" => p4Q2PZ37AVB_kron
local notation "Append" => p4Q2PZ37AVB_append
local notation "AM" => p4Q2PZ37AVG_assocMatrix
local notation "As" => p4Q2PZ37AVG_assoc
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "J" => p4Q2PZ37AVH_project
local notation "Cut" => p4Q2PZ37AVI_cut
local notation "TQ" => p4Q2PZ37AVE_totalProject
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "Sp" => p4Q2PZ37AVG_supportedSpace
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
local notation "QR" => p4Q2PZ37AVK_quotRecoupling
local notation "Coord" => p4Q2PZ37AVL_coordinate
private abbrev AVRMat (n q : ℕ) := Matrix (Word n) (Word q) ℝ

section Carrier
variable (a b c d : ℕ)
local notation "p" => (b+c+d)
local notation "hdeg" => (b+(c+d))
local notation "n" => (a+b+c+d)
local notation "cyc" => (b+c+d+a)

def p4Q2PZ37AVR_innerWord : Word (a+hdeg) ≃ Word cyc :=
  (Append a hdeg).symm.trans
    ((Equiv.prodCongr (Equiv.refl (Word a)) (As b c d).symm).trans
      ((Equiv.prodComm (Word a) (Word p)).trans (Append p a)))
local notation "IW" => (p4Q2PZ37AVR_innerWord a b c d)

def p4Q2PZ37AVR_word : Word n ≃ Word cyc :=
  (As (a+b) c d).trans ((As a b (c+d)).trans IW)
local notation "EW" => (p4Q2PZ37AVR_word a b c d)

def p4Q2PZ37AVR_innerMatrix : AVRMat cyc cyc ≃ₐ[ℝ] AVRMat (a+hdeg) (a+hdeg) :=
  Matrix.reindexAlgEquiv ℝ ℝ (IW).symm
local notation "IM" => (p4Q2PZ37AVR_innerMatrix a b c d)

def p4Q2PZ37AVR_carrierMatrix : AVRMat cyc cyc ≃ₐ[ℝ] AVRMat n n :=
  Matrix.reindexAlgEquiv ℝ ℝ (EW).symm
local notation "CM" => (p4Q2PZ37AVR_carrierMatrix a b c d)

theorem p4Q2PZ37AVR_inner_append (i : Word a) (z : Word hdeg) :
    IW (Append a hdeg (i,z))=Append p a ((As b c d).symm z,i) := by
  simp [p4Q2PZ37AVR_innerWord]

theorem p4Q2PZ37AVR_inner_kron (A : AVRMat p p) (B : AVRMat a a) :
    IM (K p a A B)=K a hdeg B ((AM b c d).symm A) := by
  ext i z
  obtain ⟨⟨i₁,i₂⟩,rfl⟩ := (Append a hdeg).surjective i
  obtain ⟨⟨z₁,z₂⟩,rfl⟩ := (Append a hdeg).surjective z
  change K p a A B (IW (Append a hdeg (i₁,i₂))) (IW (Append a hdeg (z₁,z₂))) = _
  rw [p4Q2PZ37AVR_inner_append,p4Q2PZ37AVR_inner_append]
  simp only [p4Q2PZ37AVG_kron_entry,Equiv.symm_apply_apply]
  exact mul_comm _ _

theorem p4Q2PZ37AVR_carrier_comp (A : AVRMat cyc cyc) :
    CM A=AM (a+b) c d (AM a b (c+d) (IM A)) := by
  rfl

theorem p4Q2PZ37AVR_inner_rep (g : G) : IM (R cyc g)=R (a+hdeg) g := by
  rw [p4Q2PZ37AVB_tensor_append p a g,p4Q2PZ37AVR_inner_kron]
  have he := congrArg (AM b c d).symm (p4Q2PZ37AVG_assoc_rep b c d g)
  rw [AlgEquiv.symm_apply_apply] at he
  rw [← he,← p4Q2PZ37AVB_tensor_append]

theorem p4Q2PZ37AVR_carrier_rep (g : G) : CM (R cyc g)=R n g := by
  rw [p4Q2PZ37AVR_carrier_comp,p4Q2PZ37AVR_inner_rep,
    p4Q2PZ37AVG_assoc_rep,p4Q2PZ37AVG_assoc_rep]

theorem p4Q2PZ37AVR_carrier_channel (t : ℕ) : CM (P cyc t)=P n t := by
  ext i z
  change P cyc t (EW i) (EW z)=P n t i z
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUO_average
  apply integral_congr_ae
  apply ae_of_all
  intro g
  exact congrArg (fun x : ℝ => p4Q2PZ37AUS_weight t g*x)
    (congrArg (fun M : AVRMat n n => M i z) (p4Q2PZ37AVR_carrier_rep a b c d g))

variable (q : ℕ)

def p4Q2PZ37AVR_fullWord : Word (n+q) ≃ Word (cyc+q) :=
  p4Q2PZ37AVI_liftLeft q EW
local notation "FW" => (p4Q2PZ37AVR_fullWord a b c d q)

def p4Q2PZ37AVR_fullMatrix : AVRMat (cyc+q) (cyc+q) ≃ₐ[ℝ] AVRMat (n+q) (n+q) :=
  Matrix.reindexAlgEquiv ℝ ℝ (FW).symm
local notation "TM" => (p4Q2PZ37AVR_fullMatrix a b c d q)

def p4Q2PZ37AVR_rows {ι : Type} :
    Matrix (Word (cyc+q)) ι ℝ ≃ₗ[ℝ] Matrix (Word (n+q)) ι ℝ :=
  Matrix.reindexLinearEquiv ℝ ℝ (FW).symm (Equiv.refl ι)
local notation "Rows" => (p4Q2PZ37AVR_rows a b c d q)

theorem p4Q2PZ37AVR_full_append (i : Word n) (z : Word q) :
    FW (Append n q (i,z))=Append cyc q (EW i,z) := by
  exact p4Q2PZ37AVI_liftLeft_append q EW i z

theorem p4Q2PZ37AVR_full_kron (A : AVRMat cyc cyc) (B : AVRMat q q) :
    TM (K cyc q A B)=K n q (CM A) B := by
  ext i z
  obtain ⟨⟨i₁,i₂⟩,rfl⟩ := (Append n q).surjective i
  obtain ⟨⟨z₁,z₂⟩,rfl⟩ := (Append n q).surjective z
  change K cyc q A B (FW (Append n q (i₁,i₂))) (FW (Append n q (z₁,z₂))) = _
  rw [p4Q2PZ37AVR_full_append,p4Q2PZ37AVR_full_append]
  simp only [p4Q2PZ37AVG_kron_entry,Equiv.symm_apply_apply]; rfl

theorem p4Q2PZ37AVR_full_rep (g : G) : TM (R (cyc+q) g)=R (n+q) g := by
  rw [p4Q2PZ37AVB_tensor_append cyc q g,p4Q2PZ37AVB_tensor_append n q g,
    p4Q2PZ37AVR_full_kron,p4Q2PZ37AVR_carrier_rep]

theorem p4Q2PZ37AVR_full_channel (t : ℕ) : TM (P (cyc+q) t)=P (n+q) t := by
  ext i z
  change P (cyc+q) t (FW i) (FW z)=P (n+q) t i z
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUO_average
  apply integral_congr_ae
  apply ae_of_all
  intro g
  exact congrArg (fun x : ℝ => p4Q2PZ37AUS_weight t g*x)
    (congrArg (fun M : AVRMat (n+q) (n+q) => M i z) (p4Q2PZ37AVR_full_rep a b c d q g))

theorem p4Q2PZ37AVR_rows_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Matrix (Word (cyc+q)) ι ℝ) (F : Matrix ι κ ℝ) :
    Rows (A*F)=(Rows A)*F := by
  exact (Matrix.reindexLinearEquiv_mul ℝ ℝ (FW).symm
    (Equiv.refl ι) (Equiv.refl κ) A F).symm

theorem p4Q2PZ37AVR_rows_vec {ι : Type} [Fintype ι] (A : Matrix (Word (cyc+q)) ι ℝ) (x : ι → ℝ) :
    (Rows A).mulVec x=A.mulVec x ∘ FW := by
  rfl

theorem p4Q2PZ37AVR_matrix_vec (B : AVRMat (cyc+q) (cyc+q)) (x : Word (cyc+q) → ℝ) :
    (TM B).mulVec (x ∘ FW)=B.mulVec x ∘ FW := by
  change (B.submatrix FW FW).mulVec (x ∘ FW)=B.mulVec x ∘ FW
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (x ∘ FW) ∘ (FW).symm=x := by
    funext i
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  rw [he]

theorem p4Q2PZ37AVR_range_transport {ι : Type} [Fintype ι]
    (A : Matrix (Word (cyc+q)) ι ℝ) (B : AVRMat (cyc+q) (cyc+q))
    (h : LinearMap.range A.mulVecLin=LinearMap.range B.mulVecLin) :
    LinearMap.range (Rows A).mulVecLin=LinearMap.range (TM B).mulVecLin := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    have hx : A.mulVec x ∈ LinearMap.range A.mulVecLin := ⟨x,rfl⟩
    rw [h] at hx
    obtain ⟨v,hv⟩ := hx
    refine ⟨v ∘ FW,?_⟩
    change (TM B).mulVec (v ∘ FW)=(Rows A).mulVec x
    rw [p4Q2PZ37AVR_matrix_vec,p4Q2PZ37AVR_rows_vec]
    exact congrArg (fun w => w ∘ FW) hv
  · rintro ⟨v,rfl⟩
    have hv : B.mulVec (v ∘ (FW).symm) ∈ LinearMap.range B.mulVecLin := ⟨_,rfl⟩
    rw [← h] at hv
    obtain ⟨x,hx⟩ := hv
    refine ⟨x,?_⟩
    change (Rows A).mulVec x=(TM B).mulVec v
    have he : (v ∘ (FW).symm) ∘ FW=v := by
      funext i
      simp only [Function.comp_apply,Equiv.symm_apply_apply]
    calc
      _ = B.mulVec (v ∘ (FW).symm) ∘ FW := by
        rw [p4Q2PZ37AVR_rows_vec]
        exact congrArg (fun w => w ∘ FW) hx
      _ = (TM B).mulVec ((v ∘ (FW).symm) ∘ FW) :=
        (p4Q2PZ37AVR_matrix_vec a b c d q B (v ∘ (FW).symm)).symm
      _ = _ := by rw [he]

end Carrier

section Support
variable (n q s : ℕ)

theorem p4Q2PZ37AVR_supported_range (A : AVRMat n n) (hA : IT n n A) (hi : A*A=A) :
    (Sp n q s A).map (Flat n q).toLinearMap=LinearMap.range (J n q s A).mulVecLin := by
  ext v
  constructor
  · rintro ⟨C,hC,rfl⟩
    exact ⟨Flat n q C,(p4Q2PZ37AVH_matrix_support n q s A hA hi C).mpr hC⟩
  · rintro ⟨x,rfl⟩
    let y := (J n q s A).mulVec x
    refine ⟨(Flat n q).symm y,?_,?_⟩
    · apply (p4Q2PZ37AVH_matrix_support n q s A hA hi _).mp
      rw [LinearEquiv.apply_symm_apply]
      change (J n q s A).mulVec ((J n q s A).mulVec x)=(J n q s A).mulVec x
      rw [Matrix.mulVec_mulVec,p4Q2PZ37AVH_project_idempotent n q s A hA hi]
    · exact (Flat n q).apply_symm_apply y

end Support

section Genuine
variable (a b c d q j k l m s : ℕ)
local notation "p" => (b+c+d)
local notation "hdeg" => (b+(c+d))
local notation "n" => (a+b+c+d)
local notation "cyc" => (b+c+d+a)
local notation "CM" => (p4Q2PZ37AVR_carrierMatrix a b c d)
local notation "TM" => (p4Q2PZ37AVR_fullMatrix a b c d q)
local notation "Rows" => (p4Q2PZ37AVR_rows a b c d q)
local notation "Z" => (p4Q2PZ37AVJ_sector b c d a k l m j)
local notation "H" => (p4Q2PZ37AVQ_input a b c d j k l m)
local notation "D" => (p4Q2PZ37AVQ_sectorProject a b c d q j k l m s)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))

theorem p4Q2PZ37AVR_carrier_sector (t : ℕ) : CM (Z t s)=Cut n (H t) s := by
  have he := congrArg (AM b c d).symm (p4Q2PZ37AVQ_inner_assoc b c d k l m t)
  rw [AlgEquiv.symm_apply_apply] at he
  unfold p4Q2PZ37AVJ_sector p4Q2PZ37AVI_cut p4Q2PZ37AVQ_input
  rw [map_mul,p4Q2PZ37AVR_carrier_channel,p4Q2PZ37AVR_carrier_comp,
    p4Q2PZ37AVR_inner_kron,← he]

theorem p4Q2PZ37AVR_full_sector (t : ℕ) : TM (J cyc q s (Z t s))=D t := by
  unfold p4Q2PZ37AVH_project p4Q2PZ37AVQ_sectorProject
  rw [map_mul,p4Q2PZ37AVR_full_kron,p4Q2PZ37AVR_full_channel,p4Q2PZ37AVR_carrier_sector]
  rfl

theorem p4Q2PZ37AVR_sector_idem (t : ℕ) : D t*D t=D t := by
  rw [p4Q2PZ37AVQ_sector_mul,if_pos rfl]

theorem p4Q2PZ37AVR_total_sector (t : Fin (hdeg+1)) : Tot*D t.val=D t.val := by
  rw [← p4Q2PZ37AVQ_sector_complete,Matrix.sum_mul]
  rw [Finset.sum_eq_single t]
  · rw [p4Q2PZ37AVQ_sector_mul,if_pos rfl]
  · intro u _ hu
    have hn : u.val≠t.val := fun h => hu (Fin.ext h)
    rw [p4Q2PZ37AVQ_sector_mul,if_neg hn]
  · intro hn
    exact (hn (Finset.mem_univ t)).elim

variable (t : Fin (b+(c+d)+1))
local notation "Lold" => (p4Q2PZ37AVK_rightSynthesis b c d a q k l m j t.val s)
local notation "Rold" => (p4Q2PZ37AVK_leftSynthesis b c d a q k l m j t.val s)
local notation "Fbase" => (p4Q2PZ37AVK_liftedRecoupling b c d a q k l m j t.val s)
local notation "F0" => (Matrix.transpose (p4Q2PZ37AVK_liftedRecoupling b c d a q k l m j t.val s))
local notation "XL" => (p4Q2PZ37AVQ_resolutionL a b c d q j k l m s t)
local notation "XR" => (p4Q2PZ37AVQ_resolutionR a b c d q j k l m s t)
local notation "X3" => (p4Q2PZ37AVO_resolution3 a b c d q j k l m s)
local notation "X4" => (p4Q2PZ37AVQ_resolution4 a b c d q j k l m s)

def p4Q2PZ37AVR_leftSynthesis := Rows Lold
def p4Q2PZ37AVR_rightSynthesis := Rows Rold
local notation "WL" => (p4Q2PZ37AVR_leftSynthesis a b c d q j k l m s t)
local notation "WR" => (p4Q2PZ37AVR_rightSynthesis a b c d q j k l m s t)

theorem p4Q2PZ37AVR_transport : WL*F0=WR := by
  unfold p4Q2PZ37AVR_leftSynthesis p4Q2PZ37AVR_rightSynthesis
  rw [← p4Q2PZ37AVR_rows_mul]
  exact congrArg (fun M => Rows M) (p4Q2PZ37AVK_reverse_transport Rold Lold Fbase
    (p4Q2PZ37AVK_genuine_transport b c d a q k l m j t.val s)
    (p4Q2PZ37AVK_genuine_right_inverse b c d a q k l m j t.val s))

theorem p4Q2PZ37AVR_left_inverse : (F0).transpose*F0=1 := by
  simpa only [Matrix.transpose_transpose] using
    p4Q2PZ37AVK_genuine_right_inverse b c d a q k l m j t.val s

theorem p4Q2PZ37AVR_right_inverse : F0*(F0).transpose=1 := by
  simpa only [Matrix.transpose_transpose] using
    p4Q2PZ37AVK_genuine_left_inverse b c d a q k l m j t.val s

theorem p4Q2PZ37AVR_left_range : LinearMap.range (WL).mulVecLin=LinearMap.range (D t.val).mulVecLin := by
  unfold p4Q2PZ37AVR_leftSynthesis
  rw [← p4Q2PZ37AVR_full_sector]
  apply p4Q2PZ37AVR_range_transport
  rw [p4Q2PZ37AVK_right_range]
  exact p4Q2PZ37AVR_supported_range cyc q s (Z t.val s)
    (p4Q2PZ37AVJ_sector_inter b c d a k l m j t.val s)
    (p4Q2PZ37AVJ_sector_idem b c d a k l m j t.val s)

theorem p4Q2PZ37AVR_right_range : LinearMap.range (WR).mulVecLin=LinearMap.range (D t.val).mulVecLin := by
  unfold p4Q2PZ37AVR_rightSynthesis
  rw [← p4Q2PZ37AVR_full_sector]
  apply p4Q2PZ37AVR_range_transport
  rw [p4Q2PZ37AVK_left_range]
  exact p4Q2PZ37AVR_supported_range cyc q s (Z t.val s)
    (p4Q2PZ37AVJ_sector_inter b c d a k l m j t.val s)
    (p4Q2PZ37AVJ_sector_idem b c d a k l m j t.val s)

theorem p4Q2PZ37AVR_left_fixed (x : _ ⧸ LinearMap.ker (WL).mulVecLin) :
    (D t.val).mulVec (QS WL x)=QS WL x := by
  exact p4Q2PZ37AVN_quot_fixed WL (D t.val)
    (p4Q2PZ37AVR_left_range a b c d q j k l m s t)
    (p4Q2PZ37AVR_sector_idem a b c d q j k l m s t.val) x

theorem p4Q2PZ37AVR_right_fixed (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    (D t.val).mulVec (QS WR x)=QS WR x := by
  exact p4Q2PZ37AVN_quot_fixed WR (D t.val)
    (p4Q2PZ37AVR_right_range a b c d q j k l m s t)
    (p4Q2PZ37AVR_sector_idem a b c d q j k l m s t.val) x

theorem p4Q2PZ37AVR_right_total_fixed (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    (Tot).mulVec (QS WR x)=QS WR x := by
  have h := p4Q2PZ37AVR_right_fixed a b c d q j k l m s t x
  calc
    _ = (Tot).mulVec ((D t.val).mulVec (QS WR x)) := congrArg (fun w => (Tot).mulVec w) h.symm
    _ = _ := by rw [Matrix.mulVec_mulVec,p4Q2PZ37AVR_total_sector a b c d q j k l m s t,h]

def p4Q2PZ37AVR_quotient :=
  QR WL WR F0
    (p4Q2PZ37AVR_transport a b c d q j k l m s t)
    (p4Q2PZ37AVR_left_inverse a b c d q j k l m s t)
    (p4Q2PZ37AVR_right_inverse a b c d q j k l m s t)
local notation "FQ" => (p4Q2PZ37AVR_quotient a b c d q j k l m s t)

theorem p4Q2PZ37AVR_quotient_pair (x y : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    p4Q2PZ37AVK_quotPair WL (FQ x) (FQ y)=p4Q2PZ37AVK_quotPair WR x y := by
  exact p4Q2PZ37AVK_quotRecoupling_pair WL WR F0
    (p4Q2PZ37AVR_transport a b c d q j k l m s t)
    (p4Q2PZ37AVR_left_inverse a b c d q j k l m s t)
    (p4Q2PZ37AVR_right_inverse a b c d q j k l m s t) x y

def p4Q2PZ37AVR_localCoordinateL := Coord WL (UF XL)
def p4Q2PZ37AVR_localCoordinateR := Coord WR (UF XR)
local notation "CL" => (p4Q2PZ37AVR_localCoordinateL a b c d q j k l m s t)
local notation "CR" => (p4Q2PZ37AVR_localCoordinateR a b c d q j k l m s t)
local notation "F34" => (p4Q2PZ37AVQ_localOverlap a b c d q j k l m s t)

theorem p4Q2PZ37AVR_local_left_injective : Function.Injective CL := by
  exact @p4Q2PZ37AVL_coordinate_injective_of_project (Word (n+q))
    (p4Q2PZ37AVL_columnIndex WL) (p4Q2PZ37AVL_columnIndex (UF XL))
    (inferInstance) (inferInstance) (inferInstance) WL (UF XL) (D t.val)
    (p4Q2PZ37AVI_frame_project XL) (fun x => p4Q2PZ37AVR_left_fixed a b c d q j k l m s t x)

theorem p4Q2PZ37AVR_local_right_injective : Function.Injective CR := by
  exact @p4Q2PZ37AVL_coordinate_injective_of_project (Word (n+q))
    (p4Q2PZ37AVL_columnIndex WR) (p4Q2PZ37AVL_columnIndex (UF XR))
    (inferInstance) (inferInstance) (inferInstance) WR (UF XR) (D t.val)
    (p4Q2PZ37AVI_frame_project XR) (fun x => p4Q2PZ37AVR_right_fixed a b c d q j k l m s t x)

theorem p4Q2PZ37AVR_edge34_local (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    CL (FQ x)=(F34).mulVec (CR x) := by
  exact p4Q2PZ37AVL_coordinate_transport_of_project WL WR F0 (UF XL) (UF XR) (D t.val)
    (p4Q2PZ37AVR_transport a b c d q j k l m s t)
    (p4Q2PZ37AVR_left_inverse a b c d q j k l m s t)
    (p4Q2PZ37AVR_right_inverse a b c d q j k l m s t)
    (p4Q2PZ37AVI_frame_project XR) x (p4Q2PZ37AVR_right_fixed a b c d q j k l m s t x)

theorem p4Q2PZ37AVR_edge34_global (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    Coord WL (UF X3) (FQ x)=(O (UF X3) (UF X4)).mulVec (Coord WR (UF X4) x) := by
  exact p4Q2PZ37AVL_coordinate_transport_of_project WL WR F0 (UF X3) (UF X4) Tot
    (p4Q2PZ37AVR_transport a b c d q j k l m s t)
    (p4Q2PZ37AVR_left_inverse a b c d q j k l m s t)
    (p4Q2PZ37AVR_right_inverse a b c d q j k l m s t)
    (p4Q2PZ37AVI_frame_project X4) x (p4Q2PZ37AVR_right_total_fixed a b c d q j k l m s t x)

end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_innerWord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_innerMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_carrierMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_inner_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_inner_kron
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_carrier_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_inner_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_carrier_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_carrier_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_fullWord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_fullMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_full_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_full_kron
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_full_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_full_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_rows_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_rows_vec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_matrix_vec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_range_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_supported_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_carrier_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_full_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_sector_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_total_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_leftSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_rightSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_left_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_right_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_left_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_right_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_left_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_right_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_right_total_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_quotient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_quotient_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_localCoordinateL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_localCoordinateR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_local_left_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_local_right_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_edge34_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVR_edge34_global
