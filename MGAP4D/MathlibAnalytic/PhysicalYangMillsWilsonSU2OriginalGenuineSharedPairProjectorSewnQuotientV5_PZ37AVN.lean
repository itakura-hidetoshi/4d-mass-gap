import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineSharedPairBlockIdentificationV5_PZ37AVM
import Mathlib.Tactic

/-! AVN: insert the genuine shared-pair fusion projector into the outer
three-carrier recoupling. Retain the entire coefficient kernels, and
compare the induced quotient map with the AVM restricted block and the
AVI full overlap. This is projector sewing, not a claim of an individual
three-vertex basis factorization or numerical 6j coefficients. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 2000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "P" => p4Q2PZ37AUS_channel
local notation "K" => p4Q2PZ37AVB_kron
local notation "Q" => p4Q2PZ37AVB_fusionProject
local notation "J" => p4Q2PZ37AVH_project
local notation "Cut" => p4Q2PZ37AVI_cut
local notation "TQ" => p4Q2PZ37AVE_totalProject
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
local notation "QR" => p4Q2PZ37AVK_quotRecoupling
local notation "Coord" => p4Q2PZ37AVL_coordinate
private abbrev AVNMat (n q : ℕ) := Matrix (Word n) (Word q) ℝ

section Range
variable {ρ ι : Type} [Fintype ρ] [Fintype ι]

theorem p4Q2PZ37AVN_context_range [DecidableEq ι]
    (S D H : Matrix ρ ρ ℝ) (L : Matrix ρ ι ℝ)
    (hp : L*L.transpose=H) (hg : L.transpose*L=1) (hs : S*H=D) :
    LinearMap.range (S*L).mulVecLin=LinearMap.range D.mulVecLin := by
  have hHL : H*L=L := by rw [← hp,Matrix.mul_assoc,hg,Matrix.mul_one]
  have hSL : S*L=D*L := by
    calc
      S*L=S*(H*L) := congrArg (fun M : Matrix ρ ι ℝ => S*M) hHL.symm
      _ = (S*H)*L := (Matrix.mul_assoc S H L).symm
      _ = D*L := by rw [hs]
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨L.mulVec x, by
      change D.mulVec (L.mulVec x)=(S*L).mulVec x
      rw [Matrix.mulVec_mulVec,← hSL]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨L.transpose.mulVec x, by
      change (S*L).mulVec (L.transpose.mulVec x)=D.mulVec x
      rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hp,hs]⟩

theorem p4Q2PZ37AVN_quot_fixed
    (W : Matrix ρ ι ℝ) (D : Matrix ρ ρ ℝ)
    (hr : LinearMap.range W.mulVecLin=LinearMap.range D.mulVecLin)
    (hd : D*D=D) (x : _ ⧸ LinearMap.ker W.mulVecLin) :
    D.mulVec (QS W x)=QS W x := by
  apply p4Q2PZ37AVL_quot_fixed_of_range W D _ x
  intro v hv
  rw [hr] at hv
  obtain ⟨y,rfl⟩ := hv
  change D.mulVec (D.mulVec y)=D.mulVec y
  rw [Matrix.mulVec_mulVec,hd]
end Range

section Pair
variable (a b c d q j k l m s : ℕ)
local notation "p" => (a+b)
local notation "n" => (a+b+c+d)
local notation "H" => (p4Q2PZ37AVM_input a b c d j k l m)
local notation "D" => (p4Q2PZ37AVM_sectorProject a b c d q j k l m s)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))

def p4Q2PZ37AVN_liftPair (u : ℕ) : AVNMat n n :=
  K (p+c) d (K p c (Q a b j k u) 1) 1
local notation "E" => (p4Q2PZ37AVN_liftPair a b c d j k)

def p4Q2PZ37AVN_contextMatrix (u : ℕ) : AVNMat (n+q) (n+q) :=
  K n q (E u) 1
local notation "S" => (p4Q2PZ37AVN_contextMatrix a b c d q j k)

theorem p4Q2PZ37AVN_pair_channel (u : ℕ) :
    Q a b j k u * P p u=Q a b j k u := by
  unfold p4Q2PZ37AVB_fusionProject
  rw [Matrix.mul_assoc,p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AVN_sew_formula (u : ℕ) (B : AVNMat n q) :
    E u*B=p4Q2PZ37AVE_sew p c d (p+c) q (K p c (Q a b j k u) 1) B := by
  unfold p4Q2PZ37AVN_liftPair p4Q2PZ37AVE_sew
  rw [p4Q2PZ37AVE_rect_square]

theorem p4Q2PZ37AVN_sew_flat (u : ℕ) (B : AVNMat n q) :
    (S u).mulVec (Flat n q B)=
      Flat n q (p4Q2PZ37AVE_sew p c d (p+c) q (K p c (Q a b j k u) 1) B) := by
  unfold p4Q2PZ37AVN_contextMatrix
  rw [p4Q2PZ37AVC_flat_mul,Matrix.transpose_one,Matrix.mul_one,
    p4Q2PZ37AVN_sew_formula]

theorem p4Q2PZ37AVN_lift_input (u : ℕ) :
    E u * p4Q2PZ37AVE_tripleInput p c d u l m=H u := by
  unfold p4Q2PZ37AVN_liftPair p4Q2PZ37AVE_tripleInput
    p4Q2PZ37AVB_input p4Q2PZ37AVM_input
  rw [← p4Q2PZ37AVB_kron_mul,← p4Q2PZ37AVB_kron_mul,
    p4Q2PZ37AVN_pair_channel,one_mul,one_mul]

theorem p4Q2PZ37AVN_lift_total (u : ℕ) :
    E u * TQ p c d u l m s=Cut n (H u) s := by
  unfold p4Q2PZ37AVE_totalProject p4Q2PZ37AVI_cut
  rw [← Matrix.mul_assoc,p4Q2PZ37AVN_lift_input]

theorem p4Q2PZ37AVN_context_project (u : ℕ) :
    S u * J n q s (TQ p c d u l m s)=D u := by
  unfold p4Q2PZ37AVN_contextMatrix p4Q2PZ37AVM_sectorProject
    p4Q2PZ37AVH_project
  rw [← Matrix.mul_assoc,← p4Q2PZ37AVB_kron_mul,one_mul,
    p4Q2PZ37AVN_lift_total]

theorem p4Q2PZ37AVN_sector_idem (u : ℕ) : D u*D u=D u := by
  rw [p4Q2PZ37AVM_sector_mul,if_pos rfl]

theorem p4Q2PZ37AVN_total_sector (u : Fin (a+b+1)) :
    Tot*D u.val=D u.val := by
  rw [← p4Q2PZ37AVM_sector_complete,Matrix.sum_mul]
  rw [Finset.sum_eq_single u]
  · rw [p4Q2PZ37AVM_sector_mul,if_pos rfl]
  · intro v _ hv
    have hn : v.val≠u.val := fun h => hv (Fin.ext h)
    rw [p4Q2PZ37AVM_sector_mul,if_neg hn]
  · intro hn
    exact (hn (Finset.mem_univ u)).elim

variable (u : Fin (a+b+1))
local notation "L0" => (p4Q2PZ37AVH_leftFrame p c d q u.val l m s)
local notation "R0" => (p4Q2PZ37AVH_rightFrame p c d q u.val l m s)
local notation "F0" => (p4Q2PZ37AVH_recoupling p c d q u.val l m s)
local notation "XL" => (p4Q2PZ37AVM_resolutionL a b c d q j k l m s u)
local notation "XR" => (p4Q2PZ37AVM_resolutionR a b c d q j k l m s u)
local notation "X1" => (p4Q2PZ37AVM_resolution1 a b c d q j k l m s)
local notation "X2" => (p4Q2PZ37AVM_resolution2 a b c d q j k l m s)

def p4Q2PZ37AVN_leftSynthesis := S u.val * L0
def p4Q2PZ37AVN_rightSynthesis := S u.val * R0
local notation "WL" => (p4Q2PZ37AVN_leftSynthesis a b c d q j k l m s u)
local notation "WR" => (p4Q2PZ37AVN_rightSynthesis a b c d q j k l m s u)

theorem p4Q2PZ37AVN_transport : WL*F0=WR := by
  unfold p4Q2PZ37AVN_leftSynthesis p4Q2PZ37AVN_rightSynthesis
  rw [Matrix.mul_assoc,p4Q2PZ37AVH_recoupling_reconstruct]

theorem p4Q2PZ37AVN_left_range :
    LinearMap.range (WL).mulVecLin=LinearMap.range (D u.val).mulVecLin := by
  exact p4Q2PZ37AVN_context_range (S u.val) (D u.val)
    (J n q s (TQ p c d u.val l m s)) L0
    (p4Q2PZ37AVH_left_project p c d q u.val l m s)
    (p4Q2PZ37AVH_left_gram p c d q u.val l m s)
    (p4Q2PZ37AVN_context_project a b c d q j k l m s u.val)

theorem p4Q2PZ37AVN_right_range :
    LinearMap.range (WR).mulVecLin=LinearMap.range (D u.val).mulVecLin := by
  exact p4Q2PZ37AVN_context_range (S u.val) (D u.val)
    (J n q s (TQ p c d u.val l m s)) R0
    (p4Q2PZ37AVH_right_project p c d q u.val l m s)
    (p4Q2PZ37AVH_right_gram p c d q u.val l m s)
    (p4Q2PZ37AVN_context_project a b c d q j k l m s u.val)

theorem p4Q2PZ37AVN_left_fixed (x : _ ⧸ LinearMap.ker (WL).mulVecLin) :
    (D u.val).mulVec (QS WL x)=QS WL x := by
  exact p4Q2PZ37AVN_quot_fixed WL (D u.val)
    (p4Q2PZ37AVN_left_range a b c d q j k l m s u)
    (p4Q2PZ37AVN_sector_idem a b c d q j k l m s u.val) x

theorem p4Q2PZ37AVN_right_fixed (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    (D u.val).mulVec (QS WR x)=QS WR x := by
  exact p4Q2PZ37AVN_quot_fixed WR (D u.val)
    (p4Q2PZ37AVN_right_range a b c d q j k l m s u)
    (p4Q2PZ37AVN_sector_idem a b c d q j k l m s u.val) x

theorem p4Q2PZ37AVN_right_total_fixed (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    (Tot).mulVec (QS WR x)=QS WR x := by
  have h := p4Q2PZ37AVN_right_fixed a b c d q j k l m s u x
  calc
    _ = (Tot).mulVec ((D u.val).mulVec (QS WR x)) := congrArg (fun v => (Tot).mulVec v) h.symm
    _ = _ := by rw [Matrix.mulVec_mulVec,p4Q2PZ37AVN_total_sector a b c d q j k l m s u,h]

def p4Q2PZ37AVN_quotient :=
  QR WL WR F0
    (p4Q2PZ37AVN_transport a b c d q j k l m s u)
    (p4Q2PZ37AVH_recoupling_transpose_mul p c d q u.val l m s)
    (p4Q2PZ37AVH_recoupling_mul_transpose p c d q u.val l m s)
local notation "FQ" => (p4Q2PZ37AVN_quotient a b c d q j k l m s u)

theorem p4Q2PZ37AVN_quotient_pair (x y : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    p4Q2PZ37AVK_quotPair WL (FQ x) (FQ y)=p4Q2PZ37AVK_quotPair WR x y := by
  exact p4Q2PZ37AVK_quotRecoupling_pair WL WR F0
    (p4Q2PZ37AVN_transport a b c d q j k l m s u)
    (p4Q2PZ37AVH_recoupling_transpose_mul p c d q u.val l m s)
    (p4Q2PZ37AVH_recoupling_mul_transpose p c d q u.val l m s) x y

def p4Q2PZ37AVN_localCoordinateL := Coord WL (UF XL)
def p4Q2PZ37AVN_localCoordinateR := Coord WR (UF XR)
local notation "CL" => (p4Q2PZ37AVN_localCoordinateL a b c d q j k l m s u)
local notation "CR" => (p4Q2PZ37AVN_localCoordinateR a b c d q j k l m s u)
local notation "F12" => (p4Q2PZ37AVM_localOverlap a b c d q j k l m s u)

theorem p4Q2PZ37AVN_local_left_injective : Function.Injective CL := by
  exact p4Q2PZ37AVL_coordinate_injective_of_project WL (UF XL) (D u.val)
    (p4Q2PZ37AVI_frame_project XL) (p4Q2PZ37AVN_left_fixed a b c d q j k l m s u)

theorem p4Q2PZ37AVN_local_right_injective : Function.Injective CR := by
  exact p4Q2PZ37AVL_coordinate_injective_of_project WR (UF XR) (D u.val)
    (p4Q2PZ37AVI_frame_project XR) (p4Q2PZ37AVN_right_fixed a b c d q j k l m s u)

theorem p4Q2PZ37AVN_edge12_local (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    CL (FQ x)=(F12).mulVec (CR x) := by
  exact p4Q2PZ37AVL_coordinate_transport_of_project WL WR F0 (UF XL) (UF XR) (D u.val)
    (p4Q2PZ37AVN_transport a b c d q j k l m s u)
    (p4Q2PZ37AVH_recoupling_transpose_mul p c d q u.val l m s)
    (p4Q2PZ37AVH_recoupling_mul_transpose p c d q u.val l m s)
    (p4Q2PZ37AVI_frame_project XR) x (p4Q2PZ37AVN_right_fixed a b c d q j k l m s u x)

theorem p4Q2PZ37AVN_edge12_global (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    Coord WL (UF X1) (FQ x)=
      (O (UF X1) (UF X2)).mulVec (Coord WR (UF X2) x) := by
  exact p4Q2PZ37AVL_coordinate_transport_of_project WL WR F0 (UF X1) (UF X2) Tot
    (p4Q2PZ37AVN_transport a b c d q j k l m s u)
    (p4Q2PZ37AVH_recoupling_transpose_mul p c d q u.val l m s)
    (p4Q2PZ37AVH_recoupling_mul_transpose p c d q u.val l m s)
    (p4Q2PZ37AVI_frame_project X2) x (p4Q2PZ37AVN_right_total_fixed a b c d q j k l m s u x)
end Pair

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_context_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_quot_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_liftPair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_contextMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_pair_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_sew_formula
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_sew_flat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_lift_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_lift_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_context_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_sector_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_total_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_leftSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_rightSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_left_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_right_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_left_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_right_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_right_total_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_quotient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_quotient_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_localCoordinateL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_localCoordinateR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_local_left_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_local_right_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_edge12_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVN_edge12_global
