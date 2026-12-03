import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRightPairBlockIdentificationV5_PZ37AVO
import Mathlib.Tactic

/-! AVP: insert the actual shared right-pair projector into the outer
three-carrier recoupling and transport the Haar coefficient carrier by
the genuine associator extended by the output word. Retain every
coefficient kernel; compare the descended quotient map with the AVO
restricted block and the genuine full edge 2--3 overlap. -/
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
local notation "E0" => p4Q2PZ37AVB_input
local notation "Q" => p4Q2PZ37AVB_fusionProject
local notation "Append" => p4Q2PZ37AVB_append
local notation "AM" => p4Q2PZ37AVG_assocMatrix
local notation "As" => p4Q2PZ37AVG_assoc
local notation "J" => p4Q2PZ37AVH_project
local notation "Cut" => p4Q2PZ37AVI_cut
local notation "TQ" => p4Q2PZ37AVE_totalProject
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
local notation "QR" => p4Q2PZ37AVK_quotRecoupling
local notation "Coord" => p4Q2PZ37AVL_coordinate
private abbrev AVPMat (n q : ℕ) := Matrix (Word n) (Word q) ℝ

section Carrier
variable (a b c d q : ℕ)
local notation "p" => (c+d)
local notation "hdeg" => ((a+b)+p)
local notation "n" => (a+b+c+d)

def p4Q2PZ37AVP_wordEquiv : Word (n+q) ≃ Word (hdeg+q) :=
  (Append n q).symm.trans
    ((Equiv.prodCongr (As (a+b) c d) (Equiv.refl (Word q))).trans (Append hdeg q))
local notation "EqW" => (p4Q2PZ37AVP_wordEquiv a b c d q)

def p4Q2PZ37AVP_transportMatrix : AVPMat (hdeg+q) (hdeg+q) ≃ₐ[ℝ] AVPMat (n+q) (n+q) :=
  Matrix.reindexAlgEquiv ℝ ℝ (EqW).symm
local notation "TM" => (p4Q2PZ37AVP_transportMatrix a b c d q)

def p4Q2PZ37AVP_transportRows {ι : Type} :
    Matrix (Word (hdeg+q)) ι ℝ ≃ₗ[ℝ] Matrix (Word (n+q)) ι ℝ :=
  Matrix.reindexLinearEquiv ℝ ℝ (EqW).symm (Equiv.refl ι)
local notation "Rows" => (p4Q2PZ37AVP_transportRows a b c d q)

theorem p4Q2PZ37AVP_word_append (i : Word n) (z : Word q) :
    (EqW) (Append n q (i,z))=Append hdeg q (As (a+b) c d i,z) := by
  unfold p4Q2PZ37AVP_wordEquiv
  simp

theorem p4Q2PZ37AVP_kron_transport (A : AVPMat hdeg hdeg) (B : AVPMat q q) :
    TM (K hdeg q A B)=K n q (AM (a+b) c d A) B := by
  ext i z
  obtain ⟨⟨i₁,i₂⟩,rfl⟩ := (Append n q).surjective i
  obtain ⟨⟨z₁,z₂⟩,rfl⟩ := (Append n q).surjective z
  change K hdeg q A B ((EqW) (Append n q (i₁,i₂))) ((EqW) (Append n q (z₁,z₂))) = _
  rw [p4Q2PZ37AVP_word_append,p4Q2PZ37AVP_word_append]
  simp only [p4Q2PZ37AVG_kron_entry,Equiv.symm_apply_apply]; rfl

theorem p4Q2PZ37AVP_transport_rep (g : G) : TM (R (hdeg+q) g)=R (n+q) g := by
  rw [p4Q2PZ37AVB_tensor_append hdeg q g,p4Q2PZ37AVB_tensor_append n q g,
    p4Q2PZ37AVP_kron_transport,p4Q2PZ37AVG_assoc_rep]

theorem p4Q2PZ37AVP_transport_channel (t : ℕ) : TM (P (hdeg+q) t)=P (n+q) t := by
  ext i z
  change P (hdeg+q) t ((EqW) i) ((EqW) z)=P (n+q) t i z
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUO_average
  apply integral_congr_ae
  apply ae_of_all
  intro g
  exact congrArg (fun x : ℝ => p4Q2PZ37AUS_weight t g * x)
    (congrArg (fun M : AVPMat (n+q) (n+q) => M i z)
      (p4Q2PZ37AVP_transport_rep a b c d q g))

theorem p4Q2PZ37AVP_rows_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (L : Matrix (Word (hdeg+q)) ι ℝ) (F : Matrix ι κ ℝ) :
    Rows (L*F)=(Rows L)*F := by
  exact (Matrix.reindexLinearEquiv_mul ℝ ℝ (EqW).symm
    (Equiv.refl ι) (Equiv.refl κ) L F).symm

theorem p4Q2PZ37AVP_rows_project {ι : Type} [Fintype ι]
    (L : Matrix (Word (hdeg+q)) ι ℝ) :
    (Rows L)*(Rows L).transpose=TM (L*L.transpose) := by
  exact Matrix.reindexLinearEquiv_mul ℝ ℝ (EqW).symm
    (Equiv.refl ι) (EqW).symm L L.transpose

theorem p4Q2PZ37AVP_rows_gram {ι : Type} [Fintype ι]
    (L : Matrix (Word (hdeg+q)) ι ℝ) :
    (Rows L).transpose*(Rows L)=L.transpose*L := by
  exact Matrix.reindexLinearEquiv_mul ℝ ℝ (Equiv.refl ι)
    (EqW).symm (Equiv.refl ι) L.transpose L

end Carrier

section Pair
variable (a b c d q j k l m s : ℕ)
local notation "p" => (c+d)
local notation "hdeg" => ((a+b)+p)
local notation "n" => (a+b+c+d)
local notation "TM" => (p4Q2PZ37AVP_transportMatrix a b c d q)
local notation "Rows" => (p4Q2PZ37AVP_transportRows a b c d q)
local notation "H" => (p4Q2PZ37AVO_input a b c d j k l m)
local notation "D" => (p4Q2PZ37AVO_sectorProject a b c d q j k l m s)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))

def p4Q2PZ37AVP_liftPair (v : ℕ) : AVPMat n n :=
  AM (a+b) c d (K (a+b) p (1 : AVPMat (a+b) (a+b)) (Q c d l m v))
local notation "E" => (p4Q2PZ37AVP_liftPair a b c d l m)

def p4Q2PZ37AVP_contextMatrix (v : ℕ) : AVPMat (n+q) (n+q) :=
  K n q (E v) 1
local notation "S" => (p4Q2PZ37AVP_contextMatrix a b c d q l m)

theorem p4Q2PZ37AVP_context_transport (v : ℕ) :
    S v=TM (K hdeg q (K (a+b) p 1 (Q c d l m v)) 1) := by
  exact (p4Q2PZ37AVP_kron_transport a b c d q _ _).symm

theorem p4Q2PZ37AVP_pair_channel (v : ℕ) : Q c d l m v * P p v=Q c d l m v := by
  exact p4Q2PZ37AVN_pair_channel c d l m v

theorem p4Q2PZ37AVP_sew_flat (v : ℕ) (B : AVPMat n q) :
    (S v).mulVec (Flat n q B)=Flat n q (E v*B) := by
  unfold p4Q2PZ37AVP_contextMatrix
  rw [p4Q2PZ37AVC_flat_mul,Matrix.transpose_one,Matrix.mul_one]

theorem p4Q2PZ37AVP_lift_input (v : ℕ) :
    E v * AM (a+b) c d (p4Q2PZ37AVE_tripleInput a b p j k v)=H v := by
  unfold p4Q2PZ37AVP_liftPair p4Q2PZ37AVO_input
  rw [← map_mul]
  apply congrArg (fun M : AVPMat hdeg hdeg => AM (a+b) c d M)
  unfold p4Q2PZ37AVE_tripleInput
  rw [← p4Q2PZ37AVB_kron_mul,one_mul,p4Q2PZ37AVP_pair_channel]

theorem p4Q2PZ37AVP_lift_total (v : ℕ) :
    E v * AM (a+b) c d (TQ a b p j k v s)=Cut n (H v) s := by
  unfold p4Q2PZ37AVE_totalProject p4Q2PZ37AVI_cut
  rw [map_mul,p4Q2PZ37AVL_assoc_channel,← Matrix.mul_assoc,p4Q2PZ37AVP_lift_input]

theorem p4Q2PZ37AVP_context_project (v : ℕ) :
    S v * TM (J hdeg q s (TQ a b p j k v s))=D v := by
  unfold p4Q2PZ37AVP_contextMatrix p4Q2PZ37AVO_sectorProject p4Q2PZ37AVH_project
  rw [map_mul,p4Q2PZ37AVP_kron_transport,p4Q2PZ37AVP_transport_channel,
    ← Matrix.mul_assoc,← p4Q2PZ37AVB_kron_mul,one_mul,p4Q2PZ37AVP_lift_total]

theorem p4Q2PZ37AVP_sector_idem (v : ℕ) : D v*D v=D v := by
  rw [p4Q2PZ37AVO_sector_mul,if_pos rfl]

theorem p4Q2PZ37AVP_total_sector (v : Fin (c+d+1)) :
    Tot*D v.val=D v.val := by
  rw [← p4Q2PZ37AVO_sector_complete,Matrix.sum_mul]
  rw [Finset.sum_eq_single v]
  · rw [p4Q2PZ37AVO_sector_mul,if_pos rfl]
  · intro w _ hw
    have hn : w.val≠v.val := fun h => hw (Fin.ext h)
    rw [p4Q2PZ37AVO_sector_mul,if_neg hn]
  · intro hn
    exact (hn (Finset.mem_univ v)).elim

variable (v : Fin (c+d+1))
local notation "L0" => (Rows (p4Q2PZ37AVH_leftFrame a b p q j k v.val s))
local notation "R0" => (Rows (p4Q2PZ37AVH_rightFrame a b p q j k v.val s))
local notation "F0" => (p4Q2PZ37AVH_recoupling a b p q j k v.val s)
local notation "D0" => (TM (J hdeg q s (TQ a b p j k v.val s)))
local notation "XL" => (p4Q2PZ37AVO_resolutionL a b c d q j k l m s v)
local notation "XR" => (p4Q2PZ37AVO_resolutionR a b c d q j k l m s v)
local notation "X2" => (p4Q2PZ37AVM_resolution2 a b c d q j k l m s)
local notation "X3" => (p4Q2PZ37AVO_resolution3 a b c d q j k l m s)

def p4Q2PZ37AVP_leftSynthesis := S v.val * L0
def p4Q2PZ37AVP_rightSynthesis := S v.val * R0
local notation "WL" => (p4Q2PZ37AVP_leftSynthesis a b c d q j k l m s v)
local notation "WR" => (p4Q2PZ37AVP_rightSynthesis a b c d q j k l m s v)

theorem p4Q2PZ37AVP_transport : WL*F0=WR := by
  unfold p4Q2PZ37AVP_leftSynthesis p4Q2PZ37AVP_rightSynthesis
  rw [Matrix.mul_assoc,← p4Q2PZ37AVP_rows_mul,p4Q2PZ37AVH_recoupling_reconstruct]

theorem p4Q2PZ37AVP_left_range :
    LinearMap.range (WL).mulVecLin=LinearMap.range (D v.val).mulVecLin := by
  apply p4Q2PZ37AVN_context_range (S v.val) (D v.val) D0 L0
  · rw [p4Q2PZ37AVP_rows_project,p4Q2PZ37AVH_left_project]
  · rw [p4Q2PZ37AVP_rows_gram,p4Q2PZ37AVH_left_gram]
  · exact p4Q2PZ37AVP_context_project a b c d q j k l m s v.val

theorem p4Q2PZ37AVP_right_range :
    LinearMap.range (WR).mulVecLin=LinearMap.range (D v.val).mulVecLin := by
  apply p4Q2PZ37AVN_context_range (S v.val) (D v.val) D0 R0
  · rw [p4Q2PZ37AVP_rows_project,p4Q2PZ37AVH_right_project]
  · rw [p4Q2PZ37AVP_rows_gram,p4Q2PZ37AVH_right_gram]
  · exact p4Q2PZ37AVP_context_project a b c d q j k l m s v.val

theorem p4Q2PZ37AVP_left_fixed (x : _ ⧸ LinearMap.ker (WL).mulVecLin) :
    (D v.val).mulVec (QS WL x)=QS WL x := by
  exact p4Q2PZ37AVN_quot_fixed WL (D v.val)
    (p4Q2PZ37AVP_left_range a b c d q j k l m s v)
    (p4Q2PZ37AVP_sector_idem a b c d q j k l m s v.val) x

theorem p4Q2PZ37AVP_right_fixed (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    (D v.val).mulVec (QS WR x)=QS WR x := by
  exact p4Q2PZ37AVN_quot_fixed WR (D v.val)
    (p4Q2PZ37AVP_right_range a b c d q j k l m s v)
    (p4Q2PZ37AVP_sector_idem a b c d q j k l m s v.val) x

theorem p4Q2PZ37AVP_right_total_fixed (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    (Tot).mulVec (QS WR x)=QS WR x := by
  have h := p4Q2PZ37AVP_right_fixed a b c d q j k l m s v x
  calc
    _ = (Tot).mulVec ((D v.val).mulVec (QS WR x)) := congrArg (fun w => (Tot).mulVec w) h.symm
    _ = _ := by rw [Matrix.mulVec_mulVec,p4Q2PZ37AVP_total_sector a b c d q j k l m s v,h]

def p4Q2PZ37AVP_quotient :=
  QR WL WR F0
    (p4Q2PZ37AVP_transport a b c d q j k l m s v)
    (p4Q2PZ37AVH_recoupling_transpose_mul a b p q j k v.val s)
    (p4Q2PZ37AVH_recoupling_mul_transpose a b p q j k v.val s)
local notation "FQ" => (p4Q2PZ37AVP_quotient a b c d q j k l m s v)

theorem p4Q2PZ37AVP_quotient_pair (x y : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    p4Q2PZ37AVK_quotPair WL (FQ x) (FQ y)=p4Q2PZ37AVK_quotPair WR x y := by
  exact p4Q2PZ37AVK_quotRecoupling_pair WL WR F0
    (p4Q2PZ37AVP_transport a b c d q j k l m s v)
    (p4Q2PZ37AVH_recoupling_transpose_mul a b p q j k v.val s)
    (p4Q2PZ37AVH_recoupling_mul_transpose a b p q j k v.val s) x y

def p4Q2PZ37AVP_localCoordinateL := Coord WL (UF XL)
def p4Q2PZ37AVP_localCoordinateR := Coord WR (UF XR)
local notation "CL" => (p4Q2PZ37AVP_localCoordinateL a b c d q j k l m s v)
local notation "CR" => (p4Q2PZ37AVP_localCoordinateR a b c d q j k l m s v)
local notation "F23" => (p4Q2PZ37AVO_localOverlap a b c d q j k l m s v)

theorem p4Q2PZ37AVP_local_left_injective : Function.Injective CL := by
  exact p4Q2PZ37AVL_coordinate_injective_of_project WL (UF XL) (D v.val)
    (p4Q2PZ37AVI_frame_project XL) (p4Q2PZ37AVP_left_fixed a b c d q j k l m s v)

theorem p4Q2PZ37AVP_local_right_injective : Function.Injective CR := by
  exact p4Q2PZ37AVL_coordinate_injective_of_project WR (UF XR) (D v.val)
    (p4Q2PZ37AVI_frame_project XR) (p4Q2PZ37AVP_right_fixed a b c d q j k l m s v)

theorem p4Q2PZ37AVP_edge23_local (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    CL (FQ x)=(F23).mulVec (CR x) := by
  exact p4Q2PZ37AVL_coordinate_transport_of_project WL WR F0 (UF XL) (UF XR) (D v.val)
    (p4Q2PZ37AVP_transport a b c d q j k l m s v)
    (p4Q2PZ37AVH_recoupling_transpose_mul a b p q j k v.val s)
    (p4Q2PZ37AVH_recoupling_mul_transpose a b p q j k v.val s)
    (p4Q2PZ37AVI_frame_project XR) x (p4Q2PZ37AVP_right_fixed a b c d q j k l m s v x)

theorem p4Q2PZ37AVP_edge23_global (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    Coord WL (UF X2) (FQ x)=
      (O (UF X2) (UF X3)).mulVec (Coord WR (UF X3) x) := by
  exact p4Q2PZ37AVL_coordinate_transport_of_project WL WR F0 (UF X2) (UF X3) Tot
    (p4Q2PZ37AVP_transport a b c d q j k l m s v)
    (p4Q2PZ37AVH_recoupling_transpose_mul a b p q j k v.val s)
    (p4Q2PZ37AVH_recoupling_mul_transpose a b p q j k v.val s)
    (p4Q2PZ37AVI_frame_project X3) x (p4Q2PZ37AVP_right_total_fixed a b c d q j k l m s v x)

end Pair

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_wordEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_transportMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_transportRows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_word_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_kron_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_transport_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_transport_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_rows_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_rows_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_rows_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_liftPair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_contextMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_context_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_pair_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_sew_flat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_lift_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_lift_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_context_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_sector_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_total_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_leftSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_rightSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_left_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_right_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_left_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_right_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_right_total_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_quotient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_quotient_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_localCoordinateL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_localCoordinateR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_local_left_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_local_right_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_edge23_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVP_edge23_global
