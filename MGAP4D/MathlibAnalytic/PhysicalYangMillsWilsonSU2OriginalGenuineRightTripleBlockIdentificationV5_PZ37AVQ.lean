import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRightPairProjectorSewnQuotientV5_PZ37AVP
import Mathlib.Tactic

/-! AVQ: fixed shared bcd channel in genuine AVI trees 3 and 4.
Transport the actual right-associated triple projector through both outer
associators, keeping the dependent global Haar multiplicities. Identify
the local orthogonal overlap and cross-sector zero blocks. External
vertex sewing and the quotient connection remain subsequent targets. -/
namespace MGAP4D.MathlibAnalytic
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
local notation "E" => p4Q2PZ37AVB_input
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "Cut" => p4Q2PZ37AVI_cut
local notation "J" => p4Q2PZ37AVH_project
local notation "AM" => p4Q2PZ37AVG_assocMatrix
local notation "As" => p4Q2PZ37AVG_assoc
local notation "Res" => p4Q2PZ37AVI_Resolution
local notation "Leaf" => p4Q2PZ37AVI_leaf
local notation "Ten" => p4Q2PZ37AVI_tensor
local notation "Root" => p4Q2PZ37AVI_fixedCut
local notation "Pair" => p4Q2PZ37AVI_pair
local notation "Haar" => p4Q2PZ37AVI_haar
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
local notation "Ix" => p4Q2PZ37AVM_index
local notation "TQ" => p4Q2PZ37AVE_totalProject
private abbrev AVQMat (n : ℕ) := Matrix (Word n) (Word n) ℝ

section Inner
variable (b c d k l m : ℕ)
local notation "hdeg" => (b+(c+d))

def p4Q2PZ37AVQ_innerInput : AVQMat hdeg :=
  K b (c+d) (P b k) (E c d l m)
local notation "Bcd" => (p4Q2PZ37AVQ_innerInput b c d k l m)

def p4Q2PZ37AVQ_innerCut (t : ℕ) : AVQMat hdeg :=
  Cut hdeg Bcd t
local notation "C" => (p4Q2PZ37AVQ_innerCut b c d k l m)

theorem p4Q2PZ37AVQ_inner_inter : IT hdeg hdeg Bcd := by
  exact p4Q2PZ37AVI_kron_inter b (c+d) _ _
    (p4Q2PZ37AUS_channel_inter b k) (p4Q2PZ37AVB_input_inter c d l m)

theorem p4Q2PZ37AVQ_inner_idem : Bcd*Bcd=Bcd := by
  unfold p4Q2PZ37AVQ_innerInput
  rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AUU_channel_idempotent,
    p4Q2PZ37AVB_input_idempotent]

theorem p4Q2PZ37AVQ_inner_cut_inter (t : ℕ) : IT hdeg hdeg (C t) := by
  exact p4Q2PZ37AVI_cut_inter hdeg Bcd t
    (p4Q2PZ37AVQ_inner_inter b c d k l m)

theorem p4Q2PZ37AVQ_inner_mul (t u : ℕ) : C t*C u=if t=u then C u else 0 := by
  unfold p4Q2PZ37AVQ_innerCut
  rw [p4Q2PZ37AVI_cut_mul hdeg Bcd Bcd t u (p4Q2PZ37AVQ_inner_inter b c d k l m),
    p4Q2PZ37AVQ_inner_idem]

theorem p4Q2PZ37AVQ_inner_complete : (∑ t : Fin (hdeg+1), C t.val)=Bcd := by
  exact p4Q2PZ37AVI_cut_complete hdeg Bcd

theorem p4Q2PZ37AVQ_inner_assoc (t : ℕ) : AM b c d (C t)=TQ b c d k l m t := by
  change AM b c d (K b (c+d) (P b k) (K c d (P c l) (P d m))*P hdeg t)=
    K (b+c) d (K b c (P b k) (P c l)) (P d m)*P (b+c+d) t
  rw [map_mul,p4Q2PZ37AVG_assoc_kron,p4Q2PZ37AVL_assoc_channel]

theorem p4Q2PZ37AVQ_inner_inverse_rep (g : G) :
    Matrix.reindexAlgEquiv ℝ ℝ (As b c d) (R (b+c+d) g)=R hdeg g := by
  have he := congrArg (AM b c d).symm (p4Q2PZ37AVG_assoc_rep b c d g)
  rw [AlgEquiv.symm_apply_apply] at he
  symm at he
  simpa only [p4Q2PZ37AVG_assocMatrix,Matrix.reindexAlgEquiv_symm,Equiv.symm_symm] using he

theorem p4Q2PZ37AVQ_inner_inverse_cut (t : ℕ) :
    Matrix.reindexAlgEquiv ℝ ℝ (As b c d) (TQ b c d k l m t)=C t := by
  have he := congrArg (AM b c d).symm (p4Q2PZ37AVQ_inner_assoc b c d k l m t)
  rw [AlgEquiv.symm_apply_apply] at he
  symm at he
  simpa only [p4Q2PZ37AVG_assocMatrix,Matrix.reindexAlgEquiv_symm,Equiv.symm_symm] using he

def p4Q2PZ37AVQ_innerTransport (t : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Res (b+c+d) ι (TQ b c d k l m t)) : Res hdeg ι (C t) :=
  p4Q2PZ37AVI_transport (As b c d) (p4Q2PZ37AVQ_inner_inverse_rep b c d)
    (p4Q2PZ37AVQ_inner_inverse_cut b c d k l m t) X
end Inner

section Sector
variable (a b c d q j k l m s : ℕ)
local notation "hdeg" => (b+(c+d))
local notation "n" => (a+b+c+d)
local notation "C" => (p4Q2PZ37AVQ_innerCut b c d k l m)

def p4Q2PZ37AVQ_input (t : ℕ) : AVQMat n :=
  AM (a+b) c d (AM a b (c+d) (K a hdeg (P a j) (C t)))
local notation "H" => (p4Q2PZ37AVQ_input a b c d j k l m)

theorem p4Q2PZ37AVQ_input_inter (t : ℕ) : IT n n (H t) := by
  intro g
  have he := congrArg (fun M : AVQMat (a+hdeg) => AM (a+b) c d (AM a b (c+d) M))
    (p4Q2PZ37AVI_kron_inter a hdeg _ _ (p4Q2PZ37AUS_channel_inter a j)
      (p4Q2PZ37AVQ_inner_cut_inter b c d k l m t) g)
  simpa only [map_mul,p4Q2PZ37AVG_assoc_rep,p4Q2PZ37AVQ_input] using he

theorem p4Q2PZ37AVQ_input_mul (t u : ℕ) : H t*H u=if t=u then H u else 0 := by
  unfold p4Q2PZ37AVQ_input
  rw [← map_mul,← map_mul,← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AUU_channel_idempotent,
    p4Q2PZ37AVQ_inner_mul]
  by_cases h : t=u
  · simp only [h,if_true]
  · simp only [h,if_false,p4Q2PZ37AVB_kron_zero_right,map_zero]

theorem p4Q2PZ37AVQ_input_complete :
    (∑ t : Fin (hdeg+1), H t.val)=
      K (a+b+c) d (K (a+b) c (E a b j k) (P c l)) (P d m) := by
  unfold p4Q2PZ37AVQ_input
  rw [← map_sum,← map_sum,← p4Q2PZ37AVI_kron_sum_right,p4Q2PZ37AVQ_inner_complete]
  unfold p4Q2PZ37AVQ_innerInput p4Q2PZ37AVB_input
  rw [p4Q2PZ37AVG_assoc_kron,p4Q2PZ37AVG_assoc_kron]

def p4Q2PZ37AVQ_sectorProject (t : ℕ) : AVQMat (n+q) :=
  J n q s (Cut n (H t) s)
local notation "D" => (p4Q2PZ37AVQ_sectorProject a b c d q j k l m s)

theorem p4Q2PZ37AVQ_sector_mul (t u : ℕ) : D t*D u=if t=u then D u else 0 := by
  unfold p4Q2PZ37AVQ_sectorProject
  rw [p4Q2PZ37AVH_project_mul n q s _ _ (p4Q2PZ37AVI_cut_inter n _ s
    (p4Q2PZ37AVQ_input_inter a b c d j k l m u))]
  rw [p4Q2PZ37AVI_cut_mul n _ _ s s (p4Q2PZ37AVQ_input_inter a b c d j k l m u),
    if_pos rfl,p4Q2PZ37AVQ_input_mul]
  by_cases h : t=u
  · simp only [h,if_true]
  · simp only [h,if_false,p4Q2PZ37AVI_cut,Matrix.zero_mul,p4Q2PZ37AVH_project_zero]

theorem p4Q2PZ37AVQ_sector_complete :
    (∑ t : Fin (hdeg+1), D t.val)=
      J n q s (p4Q2PZ37AVI_total a b c d j k l m s) := by
  unfold p4Q2PZ37AVQ_sectorProject p4Q2PZ37AVH_project p4Q2PZ37AVI_cut
  rw [← Matrix.sum_mul,← p4Q2PZ37AVI_kron_sum_left,← Matrix.sum_mul,
    p4Q2PZ37AVQ_input_complete]
  rfl

end Sector

section Transport
variable (a b c d j k l m t : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]

def p4Q2PZ37AVQ_transport
    (X : Res (a+(b+(c+d))) ι
      (K a (b+(c+d)) (P a j) (p4Q2PZ37AVQ_innerCut b c d k l m t))) :
    Res (a+b+c+d) ι (p4Q2PZ37AVQ_input a b c d j k l m t) :=
  p4Q2PZ37AVI_transport (As (a+b) c d).symm (p4Q2PZ37AVG_assoc_rep (a+b) c d)
    rfl (p4Q2PZ37AVI_transport (As a b (c+d)).symm (p4Q2PZ37AVG_assoc_rep a b (c+d)) rfl X)
end Transport

abbrev p4Q2PZ37AVQ_pathL (c d : ℕ) : Type :=
  Unit × (Unit × ((Unit × Unit) × Fin (c+d+1)))
abbrev p4Q2PZ37AVQ_pathR (b c : ℕ) : Type :=
  Unit × (((Unit × Unit) × Fin (b+c+1)) × Unit)
abbrev p4Q2PZ37AVQ_path4 (b c d : ℕ) : Type :=
  Unit × ((((Unit × Unit) × Fin (b+c+1)) × Unit) × Fin (b+c+d+1))

def p4Q2PZ37AVQ_leftLabel (b c d : ℕ) (t : Fin (b+(c+d)+1)) : Fin (b+c+d+1) :=
  Fin.cast (congrArg (fun n : ℕ => n+1) (Nat.add_assoc b c d).symm) t

theorem p4Q2PZ37AVQ_leftLabel_val (b c d : ℕ) (t : Fin (b+(c+d)+1)) :
    (p4Q2PZ37AVQ_leftLabel b c d t).val=t.val := by
  rfl

theorem p4Q2PZ37AVQ_leftLabel_surjective (b c d : ℕ) :
    Function.Surjective (p4Q2PZ37AVQ_leftLabel b c d) := by
  intro u
  refine ⟨p4Q2PZ37AVL_rightLabel b c d u,?_⟩
  apply Fin.ext
  rfl

def p4Q2PZ37AVQ_insertL (b c d : ℕ) (t : Fin (b+(c+d)+1)) :
    p4Q2PZ37AVQ_pathL c d → p4Q2PZ37AVO_path3 b c d :=
  fun i => (i.1,(i.2,t))

def p4Q2PZ37AVQ_insertR (b c d : ℕ) (t : Fin (b+(c+d)+1)) :
    p4Q2PZ37AVQ_pathR b c → p4Q2PZ37AVQ_path4 b c d :=
  fun i => (i.1,(i.2,p4Q2PZ37AVQ_leftLabel b c d t))

theorem p4Q2PZ37AVQ_insertL_injective (b c d : ℕ) (t : Fin (b+(c+d)+1)) :
    Function.Injective (p4Q2PZ37AVQ_insertL b c d t) := by
  intro x y h
  exact congrArg (fun i : p4Q2PZ37AVO_path3 b c d => (i.1,i.2.1)) h

theorem p4Q2PZ37AVQ_insertR_injective (b c d : ℕ) (t : Fin (b+(c+d)+1)) :
    Function.Injective (p4Q2PZ37AVQ_insertR b c d t) := by
  intro x y h
  exact congrArg (fun i : p4Q2PZ37AVQ_path4 b c d => (i.1,i.2.1)) h

theorem p4Q2PZ37AVQ_insertL_cover (b c d : ℕ) (i : p4Q2PZ37AVO_path3 b c d) :
    ∃ t x, p4Q2PZ37AVQ_insertL b c d t x=i := by
  refine ⟨i.2.2,(i.1,i.2.1),?_⟩
  rfl

theorem p4Q2PZ37AVQ_insertR_cover (b c d : ℕ) (i : p4Q2PZ37AVQ_path4 b c d) :
    ∃ t x, p4Q2PZ37AVQ_insertR b c d t x=i := by
  obtain ⟨t,ht⟩ := p4Q2PZ37AVQ_leftLabel_surjective b c d i.2.2
  refine ⟨t,(i.1,i.2.1),?_⟩
  exact congrArg (fun u : Fin (b+c+d+1) => (i.1,(i.2.1,u))) ht

section Genuine
variable (a b c d q j k l m s : ℕ)
variable (t u : Fin (b+(c+d)+1))
local notation "n" => (a+b+c+d)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))
local notation "D" => (p4Q2PZ37AVQ_sectorProject a b c d q j k l m s)
local notation "Trans" => (p4Q2PZ37AVQ_transport a b c d j k l m)

def p4Q2PZ37AVQ_resolutionL : Res (n+q) (p4Q2PZ37AVQ_pathL c d) (D t.val) :=
  Haar (Root (Trans t.val
    (Ten (Leaf a j) (Root (Ten (Leaf b k) (Pair c d l m)) t.val))) s) q s

def p4Q2PZ37AVQ_resolutionR : Res (n+q) (p4Q2PZ37AVQ_pathR b c) (D t.val) :=
  Haar (Root (Trans t.val
    (Ten (Leaf a j) (p4Q2PZ37AVQ_innerTransport b c d k l m t.val
      (Root (Ten (Pair b c k l) (Leaf d m)) t.val)))) s) q s

def p4Q2PZ37AVQ_resolution4 : Res (n+q) (p4Q2PZ37AVQ_path4 b c d) Tot :=
  Haar (p4Q2PZ37AVI_tree4 a b c d j k l m s) q s

local notation "XL" => (p4Q2PZ37AVQ_resolutionL a b c d q j k l m s)
local notation "XR" => (p4Q2PZ37AVQ_resolutionR a b c d q j k l m s)
local notation "X3" => (p4Q2PZ37AVO_resolution3 a b c d q j k l m s)
local notation "X4" => (p4Q2PZ37AVQ_resolution4 a b c d q j k l m s)

theorem p4Q2PZ37AVQ_pathL_ident (i : p4Q2PZ37AVQ_pathL c d) :
    (XL t).F i=(X3).F (p4Q2PZ37AVQ_insertL b c d t i) := by
  rfl

theorem p4Q2PZ37AVQ_pathR_ident (i : p4Q2PZ37AVQ_pathR b c) :
    (XR t).F i=(X4).F (p4Q2PZ37AVQ_insertR b c d t i) := by
  rfl

def p4Q2PZ37AVQ_embedL : Ix (XL t) → Ix X3 :=
  p4Q2PZ37AVM_embed (XL t) X3 (p4Q2PZ37AVQ_insertL b c d t)
    (p4Q2PZ37AVQ_pathL_ident a b c d q j k l m s t)

def p4Q2PZ37AVQ_embedR : Ix (XR t) → Ix X4 :=
  p4Q2PZ37AVM_embed (XR t) X4 (p4Q2PZ37AVQ_insertR b c d t)
    (p4Q2PZ37AVQ_pathR_ident a b c d q j k l m s t)

local notation "EL" => (p4Q2PZ37AVQ_embedL a b c d q j k l m s)
local notation "ER" => (p4Q2PZ37AVQ_embedR a b c d q j k l m s)

theorem p4Q2PZ37AVQ_embedL_injective : Function.Injective (EL t) := by
  exact p4Q2PZ37AVM_embed_injective (XL t) X3 _ _
    (p4Q2PZ37AVQ_insertL_injective b c d t)

theorem p4Q2PZ37AVQ_embedR_injective : Function.Injective (ER t) := by
  exact p4Q2PZ37AVM_embed_injective (XR t) X4 _ _
    (p4Q2PZ37AVQ_insertR_injective b c d t)

def p4Q2PZ37AVQ_localOverlap : Matrix (Ix (XL t)) (Ix (XR t)) ℝ :=
  O (UF (XL t)) (UF (XR t))
local notation "F" => (p4Q2PZ37AVQ_localOverlap a b c d q j k l m s t)

theorem p4Q2PZ37AVQ_local_reconstruct : UF (XL t)*F=UF (XR t) := by
  exact p4Q2PZ37AVH_overlap_reconstruct (UF (XL t)) (UF (XR t))
    ((p4Q2PZ37AVI_frame_project (XL t)).trans (p4Q2PZ37AVI_frame_project (XR t)).symm)
    (p4Q2PZ37AVI_frame_gram (XR t))

theorem p4Q2PZ37AVQ_local_left_inverse : (F).transpose*F=1 := by
  exact p4Q2PZ37AVH_overlap_transpose_mul (UF (XL t)) (UF (XR t))
    ((p4Q2PZ37AVI_frame_project (XL t)).trans (p4Q2PZ37AVI_frame_project (XR t)).symm)
    (p4Q2PZ37AVI_frame_gram (XR t))

theorem p4Q2PZ37AVQ_local_right_inverse : F*(F).transpose=1 := by
  exact p4Q2PZ37AVH_overlap_mul_transpose (UF (XL t)) (UF (XR t))
    (p4Q2PZ37AVI_frame_gram (XL t))
    ((p4Q2PZ37AVI_frame_project (XL t)).trans (p4Q2PZ37AVI_frame_project (XR t)).symm)

theorem p4Q2PZ37AVQ_edge34_block (i : Ix (XL t)) (z : Ix (XR t)) :
    O (UF X3) (UF X4) (EL t i) (ER t z)=F i z := by
  exact p4Q2PZ37AVM_overlap_embed (XL t) X3 (XR t) X4
    (p4Q2PZ37AVQ_insertL b c d t) (p4Q2PZ37AVQ_insertR b c d t)
    (p4Q2PZ37AVQ_pathL_ident a b c d q j k l m s t)
    (p4Q2PZ37AVQ_pathR_ident a b c d q j k l m s t) i z

theorem p4Q2PZ37AVQ_edge34_cross (hne : t≠u) (i : Ix (XL t)) (z : Ix (XR u)) :
    O (UF X3) (UF X4) (EL t i) (ER u z)=0 := by
  have hn : t.val≠u.val := fun e => hne (Fin.ext e)
  have hz : D t.val*D u.val=0 := by rw [p4Q2PZ37AVQ_sector_mul,if_neg hn]
  have hzero := p4Q2PZ37AVM_cross_zero (XL t) (XR u) hz
  calc
    _ = O (UF (XL t)) (UF (XR u)) i z :=
      p4Q2PZ37AVM_overlap_embed (XL t) X3 (XR u) X4
        (p4Q2PZ37AVQ_insertL b c d t) (p4Q2PZ37AVQ_insertR b c d u)
        (p4Q2PZ37AVQ_pathL_ident a b c d q j k l m s t)
        (p4Q2PZ37AVQ_pathR_ident a b c d q j k l m s u) i z
    _ = 0 := by rw [hzero,Matrix.zero_apply]

end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_innerInput
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_innerCut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_inner_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_inner_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_inner_cut_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_inner_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_inner_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_inner_assoc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_inner_inverse_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_inner_inverse_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_innerTransport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_input_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_input_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_input_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_sectorProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_sector_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_sector_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_pathL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_pathR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_path4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_leftLabel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_leftLabel_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_leftLabel_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_insertL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_insertR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_insertL_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_insertR_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_insertL_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_insertR_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_resolutionL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_resolutionR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_resolution4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_pathL_ident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_pathR_ident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_embedL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_embedR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_embedL_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_embedR_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_localOverlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_local_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_local_left_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_local_right_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_edge34_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVQ_edge34_cross
