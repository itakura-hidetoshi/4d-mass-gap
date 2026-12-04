import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineMiddlePairBlockIdentificationV5_PZ37AVS
import Mathlib.Tactic

/-! AVT: compress the shared middle bc pair to the actual Word (b+c)
carrier, transport the three-carrier Haar frames by the genuine lifted
associator, then insert the true bc fusion projector. Tree 4 is the
right-associated compressed triple and tree 5 the left-associated one,
so the outer recoupling is transposed. Preserve the synthesis kernels.
Compare the descended quotient with the AVS local and full edge 4--5. -/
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
private abbrev AVTMat (n q : ℕ) := Matrix (Word n) (Word q) ℝ

section Carrier
variable (a b c d : ℕ)
local notation "p" => (b+c)
local notation "hdeg" => (a+p+d)
local notation "n" => (a+b+c+d)

def p4Q2PZ37AVT_carrierWord : Word n ≃ Word hdeg :=
  p4Q2PZ37AVI_liftLeft d (As a b c)
local notation "CW" => (p4Q2PZ37AVT_carrierWord a b c d)

def p4Q2PZ37AVT_carrierMatrix : AVTMat hdeg hdeg ≃ₐ[ℝ] AVTMat n n :=
  Matrix.reindexAlgEquiv ℝ ℝ (CW).symm
local notation "CM" => (p4Q2PZ37AVT_carrierMatrix a b c d)

theorem p4Q2PZ37AVT_carrier_append (i : Word (a+b+c)) (z : Word d) :
    CW (Append (a+b+c) d (i,z))=Append (a+p) d (As a b c i,z) := by
  exact p4Q2PZ37AVI_liftLeft_append d (As a b c) i z

theorem p4Q2PZ37AVT_carrier_kron (A : AVTMat (a+p) (a+p)) (B : AVTMat d d) :
    CM (K (a+p) d A B)=K (a+b+c) d (AM a b c A) B := by
  ext i z
  obtain ⟨⟨i₁,i₂⟩,rfl⟩ := (Append (a+b+c) d).surjective i
  obtain ⟨⟨z₁,z₂⟩,rfl⟩ := (Append (a+b+c) d).surjective z
  change K (a+p) d A B (CW (Append (a+b+c) d (i₁,i₂)))
    (CW (Append (a+b+c) d (z₁,z₂))) = _
  rw [p4Q2PZ37AVT_carrier_append,p4Q2PZ37AVT_carrier_append]
  simp only [p4Q2PZ37AVG_kron_entry,Equiv.symm_apply_apply]; rfl

theorem p4Q2PZ37AVT_carrier_rep (g : G) : CM (R hdeg g)=R n g := by
  rw [p4Q2PZ37AVB_tensor_append (a+p) d g,p4Q2PZ37AVB_tensor_append (a+b+c) d g,
    p4Q2PZ37AVT_carrier_kron,p4Q2PZ37AVG_assoc_rep]

theorem p4Q2PZ37AVT_carrier_channel (t : ℕ) : CM (P hdeg t)=P n t := by
  ext i z
  change P hdeg t (CW i) (CW z)=P n t i z
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUO_average
  apply integral_congr_ae
  apply ae_of_all
  intro g
  exact congrArg (fun x : ℝ => p4Q2PZ37AUS_weight t g*x)
    (congrArg (fun M : AVTMat n n => M i z) (p4Q2PZ37AVT_carrier_rep a b c d g))

variable (q : ℕ)

def p4Q2PZ37AVT_wordEquiv : Word (n+q) ≃ Word (hdeg+q) :=
  p4Q2PZ37AVI_liftLeft q CW
local notation "EqW" => (p4Q2PZ37AVT_wordEquiv a b c d q)

def p4Q2PZ37AVT_transportMatrix : AVTMat (hdeg+q) (hdeg+q) ≃ₐ[ℝ] AVTMat (n+q) (n+q) :=
  Matrix.reindexAlgEquiv ℝ ℝ (EqW).symm
local notation "TM" => (p4Q2PZ37AVT_transportMatrix a b c d q)

def p4Q2PZ37AVT_transportRows {ι : Type} :
    Matrix (Word (hdeg+q)) ι ℝ ≃ₗ[ℝ] Matrix (Word (n+q)) ι ℝ :=
  Matrix.reindexLinearEquiv ℝ ℝ (EqW).symm (Equiv.refl ι)
local notation "Rows" => (p4Q2PZ37AVT_transportRows a b c d q)

theorem p4Q2PZ37AVT_word_append (i : Word n) (z : Word q) :
    EqW (Append n q (i,z))=Append hdeg q (CW i,z) := by
  exact p4Q2PZ37AVI_liftLeft_append q CW i z

theorem p4Q2PZ37AVT_kron_transport (A : AVTMat hdeg hdeg) (B : AVTMat q q) :
    TM (K hdeg q A B)=K n q (CM A) B := by
  ext i z
  obtain ⟨⟨i₁,i₂⟩,rfl⟩ := (Append n q).surjective i
  obtain ⟨⟨z₁,z₂⟩,rfl⟩ := (Append n q).surjective z
  change K hdeg q A B (EqW (Append n q (i₁,i₂))) (EqW (Append n q (z₁,z₂))) = _
  rw [p4Q2PZ37AVT_word_append,p4Q2PZ37AVT_word_append]
  simp only [p4Q2PZ37AVG_kron_entry,Equiv.symm_apply_apply]; rfl

theorem p4Q2PZ37AVT_transport_rep (g : G) : TM (R (hdeg+q) g)=R (n+q) g := by
  rw [p4Q2PZ37AVB_tensor_append hdeg q g,p4Q2PZ37AVB_tensor_append n q g,
    p4Q2PZ37AVT_kron_transport,p4Q2PZ37AVT_carrier_rep]

theorem p4Q2PZ37AVT_transport_channel (t : ℕ) : TM (P (hdeg+q) t)=P (n+q) t := by
  ext i z
  change P (hdeg+q) t (EqW i) (EqW z)=P (n+q) t i z
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUO_average
  apply integral_congr_ae
  apply ae_of_all
  intro g
  exact congrArg (fun x : ℝ => p4Q2PZ37AUS_weight t g*x)
    (congrArg (fun M : AVTMat (n+q) (n+q) => M i z)
      (p4Q2PZ37AVT_transport_rep a b c d q g))

theorem p4Q2PZ37AVT_rows_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (L : Matrix (Word (hdeg+q)) ι ℝ) (F : Matrix ι κ ℝ) :
    Rows (L*F)=(Rows L)*F := by
  exact (Matrix.reindexLinearEquiv_mul ℝ ℝ (EqW).symm
    (Equiv.refl ι) (Equiv.refl κ) L F).symm

theorem p4Q2PZ37AVT_rows_project {ι : Type} [Fintype ι]
    (L : Matrix (Word (hdeg+q)) ι ℝ) :
    (Rows L)*(Rows L).transpose=TM (L*L.transpose) := by
  exact Matrix.reindexLinearEquiv_mul ℝ ℝ (EqW).symm
    (Equiv.refl ι) (EqW).symm L L.transpose

theorem p4Q2PZ37AVT_rows_gram {ι : Type} [Fintype ι]
    (L : Matrix (Word (hdeg+q)) ι ℝ) :
    (Rows L).transpose*(Rows L)=L.transpose*L := by
  exact Matrix.reindexLinearEquiv_mul ℝ ℝ (Equiv.refl ι)
    (EqW).symm (Equiv.refl ι) L.transpose L

end Carrier

section Pair
variable (a b c d q j k l m s : ℕ)
local notation "p" => (b+c)
local notation "hdeg" => (a+p+d)
local notation "n" => (a+b+c+d)
local notation "CM" => (p4Q2PZ37AVT_carrierMatrix a b c d)
local notation "TM" => (p4Q2PZ37AVT_transportMatrix a b c d q)
local notation "Rows" => (p4Q2PZ37AVT_transportRows a b c d q)
local notation "H" => (p4Q2PZ37AVS_input a b c d j k l m)
local notation "D" => (p4Q2PZ37AVS_sectorProject a b c d q j k l m s)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))

def p4Q2PZ37AVT_liftPair (u : ℕ) : AVTMat n n :=
  CM (K (a+p) d (K a p 1 (Q b c k l u)) 1)
local notation "E" => (p4Q2PZ37AVT_liftPair a b c d k l)

def p4Q2PZ37AVT_contextMatrix (u : ℕ) : AVTMat (n+q) (n+q) :=
  K n q (E u) 1
local notation "S" => (p4Q2PZ37AVT_contextMatrix a b c d q k l)

theorem p4Q2PZ37AVT_context_transport (u : ℕ) :
    S u=TM (K hdeg q (K (a+p) d (K a p 1 (Q b c k l u)) 1) 1) := by
  exact (p4Q2PZ37AVT_kron_transport a b c d q _ _).symm

theorem p4Q2PZ37AVT_pair_channel (u : ℕ) :
    Q b c k l u * P p u=Q b c k l u := by
  exact p4Q2PZ37AVN_pair_channel b c k l u

theorem p4Q2PZ37AVT_sew_flat (u : ℕ) (B : AVTMat n q) :
    (S u).mulVec (Flat n q B)=Flat n q (E u*B) := by
  unfold p4Q2PZ37AVT_contextMatrix
  rw [p4Q2PZ37AVC_flat_mul,Matrix.transpose_one,Matrix.mul_one]

theorem p4Q2PZ37AVT_lift_input (u : ℕ) :
    E u * CM (p4Q2PZ37AVE_tripleInput a p d j u m)=H u := by
  unfold p4Q2PZ37AVT_liftPair p4Q2PZ37AVS_input
  rw [← map_mul]
  have h : K (a+p) d (K a p 1 (Q b c k l u)) 1 *
      p4Q2PZ37AVE_tripleInput a p d j u m =
        K (a+p) d (K a p (P a j) (Q b c k l u)) (P d m) := by
    unfold p4Q2PZ37AVE_tripleInput p4Q2PZ37AVB_input
    rw [← p4Q2PZ37AVB_kron_mul,← p4Q2PZ37AVB_kron_mul,
      one_mul,p4Q2PZ37AVT_pair_channel,one_mul]
  rw [h,p4Q2PZ37AVT_carrier_kron]

theorem p4Q2PZ37AVT_lift_total (u : ℕ) :
    E u * CM (TQ a p d j u m s)=Cut n (H u) s := by
  unfold p4Q2PZ37AVE_totalProject p4Q2PZ37AVI_cut
  rw [map_mul,p4Q2PZ37AVT_carrier_channel,← Matrix.mul_assoc,p4Q2PZ37AVT_lift_input]

theorem p4Q2PZ37AVT_context_project (u : ℕ) :
    S u * TM (J hdeg q s (TQ a p d j u m s))=D u := by
  unfold p4Q2PZ37AVT_contextMatrix p4Q2PZ37AVS_sectorProject p4Q2PZ37AVH_project
  rw [map_mul,p4Q2PZ37AVT_kron_transport,p4Q2PZ37AVT_transport_channel,
    ← Matrix.mul_assoc,← p4Q2PZ37AVB_kron_mul,one_mul,p4Q2PZ37AVT_lift_total]

theorem p4Q2PZ37AVT_sector_idem (u : ℕ) : D u*D u=D u := by
  rw [p4Q2PZ37AVS_sector_mul,if_pos rfl]

theorem p4Q2PZ37AVT_total_sector (u : Fin (b+c+1)) :
    Tot*D u.val=D u.val := by
  rw [← p4Q2PZ37AVS_sector_complete,Matrix.sum_mul]
  rw [Finset.sum_eq_single u]
  · rw [p4Q2PZ37AVS_sector_mul,if_pos rfl]
  · intro w _ hw
    have hn : w.val≠u.val := fun h => hw (Fin.ext h)
    rw [p4Q2PZ37AVS_sector_mul,if_neg hn]
  · intro hn
    exact (hn (Finset.mem_univ u)).elim

variable (u : Fin (b+c+1))
local notation "L0" => (Rows (p4Q2PZ37AVH_rightFrame a p d q j u.val m s))
local notation "R0" => (Rows (p4Q2PZ37AVH_leftFrame a p d q j u.val m s))
local notation "F0" => (Matrix.transpose (p4Q2PZ37AVH_recoupling a p d q j u.val m s))
local notation "D0" => (TM (J hdeg q s (TQ a p d j u.val m s)))
local notation "XL" => (p4Q2PZ37AVS_resolutionL a b c d q j k l m s u)
local notation "XR" => (p4Q2PZ37AVS_resolutionR a b c d q j k l m s u)
local notation "X4" => (p4Q2PZ37AVQ_resolution4 a b c d q j k l m s)
local notation "X5" => (p4Q2PZ37AVS_resolution5 a b c d q j k l m s)

def p4Q2PZ37AVT_leftSynthesis := S u.val * L0
def p4Q2PZ37AVT_rightSynthesis := S u.val * R0
local notation "WL" => (p4Q2PZ37AVT_leftSynthesis a b c d q j k l m s u)
local notation "WR" => (p4Q2PZ37AVT_rightSynthesis a b c d q j k l m s u)

theorem p4Q2PZ37AVT_transport : WL*F0=WR := by
  unfold p4Q2PZ37AVT_leftSynthesis p4Q2PZ37AVT_rightSynthesis
  rw [Matrix.mul_assoc,← p4Q2PZ37AVT_rows_mul,p4Q2PZ37AVH_recoupling_inverse]

theorem p4Q2PZ37AVT_left_inverse : (F0).transpose*F0=1 := by
  simpa only [Matrix.transpose_transpose] using
    p4Q2PZ37AVH_recoupling_mul_transpose a p d q j u.val m s

theorem p4Q2PZ37AVT_right_inverse : F0*(F0).transpose=1 := by
  simpa only [Matrix.transpose_transpose] using
    p4Q2PZ37AVH_recoupling_transpose_mul a p d q j u.val m s

theorem p4Q2PZ37AVT_left_range :
    LinearMap.range (WL).mulVecLin=LinearMap.range (D u.val).mulVecLin := by
  apply p4Q2PZ37AVN_context_range (S u.val) (D u.val) D0 L0
  · rw [p4Q2PZ37AVT_rows_project,p4Q2PZ37AVH_right_project]
  · rw [p4Q2PZ37AVT_rows_gram,p4Q2PZ37AVH_right_gram]
  · exact p4Q2PZ37AVT_context_project a b c d q j k l m s u.val

theorem p4Q2PZ37AVT_right_range :
    LinearMap.range (WR).mulVecLin=LinearMap.range (D u.val).mulVecLin := by
  apply p4Q2PZ37AVN_context_range (S u.val) (D u.val) D0 R0
  · rw [p4Q2PZ37AVT_rows_project,p4Q2PZ37AVH_left_project]
  · rw [p4Q2PZ37AVT_rows_gram,p4Q2PZ37AVH_left_gram]
  · exact p4Q2PZ37AVT_context_project a b c d q j k l m s u.val

theorem p4Q2PZ37AVT_left_fixed (x : _ ⧸ LinearMap.ker (WL).mulVecLin) :
    (D u.val).mulVec (QS WL x)=QS WL x := by
  exact p4Q2PZ37AVN_quot_fixed WL (D u.val)
    (p4Q2PZ37AVT_left_range a b c d q j k l m s u)
    (p4Q2PZ37AVT_sector_idem a b c d q j k l m s u.val) x

theorem p4Q2PZ37AVT_right_fixed (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    (D u.val).mulVec (QS WR x)=QS WR x := by
  exact p4Q2PZ37AVN_quot_fixed WR (D u.val)
    (p4Q2PZ37AVT_right_range a b c d q j k l m s u)
    (p4Q2PZ37AVT_sector_idem a b c d q j k l m s u.val) x

theorem p4Q2PZ37AVT_right_total_fixed (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    (Tot).mulVec (QS WR x)=QS WR x := by
  have h := p4Q2PZ37AVT_right_fixed a b c d q j k l m s u x
  calc
    _ = (Tot).mulVec ((D u.val).mulVec (QS WR x)) := congrArg (fun w => (Tot).mulVec w) h.symm
    _ = _ := by rw [Matrix.mulVec_mulVec,p4Q2PZ37AVT_total_sector a b c d q j k l m s u,h]

def p4Q2PZ37AVT_quotient :=
  QR WL WR F0
    (p4Q2PZ37AVT_transport a b c d q j k l m s u)
    (p4Q2PZ37AVT_left_inverse a b c d q j m s u)
    (p4Q2PZ37AVT_right_inverse a b c d q j m s u)
local notation "FQ" => (p4Q2PZ37AVT_quotient a b c d q j k l m s u)

theorem p4Q2PZ37AVT_quotient_pair (x y : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    p4Q2PZ37AVK_quotPair WL (FQ x) (FQ y)=p4Q2PZ37AVK_quotPair WR x y := by
  exact p4Q2PZ37AVK_quotRecoupling_pair WL WR F0
    (p4Q2PZ37AVT_transport a b c d q j k l m s u)
    (p4Q2PZ37AVT_left_inverse a b c d q j m s u)
    (p4Q2PZ37AVT_right_inverse a b c d q j m s u) x y

def p4Q2PZ37AVT_localCoordinateL := Coord WL (UF XL)
def p4Q2PZ37AVT_localCoordinateR := Coord WR (UF XR)
local notation "CL" => (p4Q2PZ37AVT_localCoordinateL a b c d q j k l m s u)
local notation "CR" => (p4Q2PZ37AVT_localCoordinateR a b c d q j k l m s u)
local notation "F45" => (p4Q2PZ37AVS_localOverlap a b c d q j k l m s u)

theorem p4Q2PZ37AVT_local_left_injective : Function.Injective CL := by
  exact p4Q2PZ37AVL_coordinate_injective_of_project WL (UF XL) (D u.val)
    (p4Q2PZ37AVI_frame_project XL) (p4Q2PZ37AVT_left_fixed a b c d q j k l m s u)

theorem p4Q2PZ37AVT_local_right_injective : Function.Injective CR := by
  exact p4Q2PZ37AVL_coordinate_injective_of_project WR (UF XR) (D u.val)
    (p4Q2PZ37AVI_frame_project XR) (p4Q2PZ37AVT_right_fixed a b c d q j k l m s u)

theorem p4Q2PZ37AVT_edge45_local (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    CL (FQ x)=(F45).mulVec (CR x) := by
  exact p4Q2PZ37AVL_coordinate_transport_of_project WL WR F0 (UF XL) (UF XR) (D u.val)
    (p4Q2PZ37AVT_transport a b c d q j k l m s u)
    (p4Q2PZ37AVT_left_inverse a b c d q j m s u)
    (p4Q2PZ37AVT_right_inverse a b c d q j m s u)
    (p4Q2PZ37AVI_frame_project XR) x (p4Q2PZ37AVT_right_fixed a b c d q j k l m s u x)

theorem p4Q2PZ37AVT_edge45_global (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    Coord WL (UF X4) (FQ x)=
      (O (UF X4) (UF X5)).mulVec (Coord WR (UF X5) x) := by
  exact p4Q2PZ37AVL_coordinate_transport_of_project WL WR F0 (UF X4) (UF X5) Tot
    (p4Q2PZ37AVT_transport a b c d q j k l m s u)
    (p4Q2PZ37AVT_left_inverse a b c d q j m s u)
    (p4Q2PZ37AVT_right_inverse a b c d q j m s u)
    (p4Q2PZ37AVI_frame_project X5) x (p4Q2PZ37AVT_right_total_fixed a b c d q j k l m s u x)

end Pair

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_carrierWord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_carrierMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_carrier_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_carrier_kron
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_carrier_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_carrier_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_wordEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_transportMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_transportRows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_word_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_kron_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_transport_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_transport_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_rows_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_rows_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_rows_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_liftPair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_contextMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_context_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_pair_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_sew_flat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_lift_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_lift_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_context_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_sector_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_total_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_leftSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_rightSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_left_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_right_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_left_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_right_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_left_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_right_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_right_total_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_quotient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_quotient_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_localCoordinateL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_localCoordinateR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_local_left_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_local_right_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_edge45_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVT_edge45_global
