import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineSharedPairProjectorSewnQuotientV5_PZ37AVN
import Mathlib.Tactic

/-! AVO: fix the shared cd channel in the genuine AVI trees 2 and 3.
Retain the actual associator and every dependent Haar multiplicity.
Identify the local orthogonal overlap with its global matrix block,
and prove cross-channel vanishing. Projector-sewn quotient comparison
for this edge is a separate subsequent target. -/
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
local notation "Q" => p4Q2PZ37AVB_fusionProject
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "Cut" => p4Q2PZ37AVI_cut
local notation "J" => p4Q2PZ37AVH_project
local notation "AM" => p4Q2PZ37AVG_assocMatrix
local notation "As" => p4Q2PZ37AVG_assoc
local notation "Res" => p4Q2PZ37AVI_Resolution
local notation "Leaf" => p4Q2PZ37AVI_leaf
local notation "Ten" => p4Q2PZ37AVI_tensor
local notation "Root" => p4Q2PZ37AVI_fixedCut
local notation "All" => p4Q2PZ37AVI_allCuts
local notation "AL" => p4Q2PZ37AVI_assocLeft
local notation "Pair" => p4Q2PZ37AVI_pair
local notation "Haar" => p4Q2PZ37AVI_haar
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
local notation "Ix" => p4Q2PZ37AVM_index
private abbrev AVOMat (n : ℕ) := Matrix (Word n) (Word n) ℝ

section Sector
variable (a b c d q j k l m s : ℕ)
local notation "n" => (a+b+c+d)
local notation "hdeg" => ((a+b)+(c+d))

def p4Q2PZ37AVO_input (v : ℕ) : AVOMat n :=
  AM (a+b) c d (K (a+b) (c+d) (E a b j k) (Q c d l m v))
local notation "H" => (p4Q2PZ37AVO_input a b c d j k l m)

theorem p4Q2PZ37AVO_input_inter (v : ℕ) : IT n n (H v) := by
  intro g
  have h := congrArg (fun M : AVOMat hdeg => AM (a+b) c d M)
    (p4Q2PZ37AVI_kron_inter (a+b) (c+d) _ _
      (p4Q2PZ37AVB_input_inter a b j k)
      (p4Q2PZ37AVB_fusion_inter c d l m v) g)
  simpa only [map_mul,p4Q2PZ37AVG_assoc_rep,p4Q2PZ37AVO_input] using h

theorem p4Q2PZ37AVO_input_mul (v w : ℕ) :
    H v * H w = if v=w then H w else 0 := by
  unfold p4Q2PZ37AVO_input
  rw [← map_mul,← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AVB_input_idempotent,
    p4Q2PZ37AVB_fusion_mul]
  by_cases h : v=w
  · simp only [h,and_self,if_true]
  · simp only [h,and_false,if_false,p4Q2PZ37AVB_kron_zero_right,map_zero]

theorem p4Q2PZ37AVO_input_complete :
    (∑ v : Fin (c+d+1), H v.val) =
      K (a+b+c) d (K (a+b) c (E a b j k) (P c l)) (P d m) := by
  have hsum : (∑ v : Fin (c+d+1), Q c d l m v.val)=E c d l m :=
    (Fin.sum_univ_eq_sum_range (fun v : ℕ => Q c d l m v) (c+d+1)).trans
      (p4Q2PZ37AVB_fusion_complete c d l m)
  unfold p4Q2PZ37AVO_input
  rw [← map_sum,← p4Q2PZ37AVI_kron_sum_right,hsum]
  exact p4Q2PZ37AVG_assoc_kron (a+b) c d (E a b j k) (P c l) (P d m)

def p4Q2PZ37AVO_sectorProject (v : ℕ) : AVOMat (n+q) :=
  J n q s (Cut n (H v) s)
local notation "D" => (p4Q2PZ37AVO_sectorProject a b c d q j k l m s)

theorem p4Q2PZ37AVO_sector_mul (v w : ℕ) :
    D v * D w = if v=w then D w else 0 := by
  unfold p4Q2PZ37AVO_sectorProject
  rw [p4Q2PZ37AVH_project_mul n q s _ _ (p4Q2PZ37AVI_cut_inter n _ s
    (p4Q2PZ37AVO_input_inter a b c d j k l m w))]
  rw [p4Q2PZ37AVI_cut_mul n _ _ s s (p4Q2PZ37AVO_input_inter a b c d j k l m w),
    if_pos rfl,p4Q2PZ37AVO_input_mul]
  by_cases h : v=w
  · simp only [h,if_true]
  · simp only [h,if_false,p4Q2PZ37AVI_cut,Matrix.zero_mul,p4Q2PZ37AVH_project_zero]

theorem p4Q2PZ37AVO_sector_complete :
    (∑ v : Fin (c+d+1), D v.val) =
      J n q s (p4Q2PZ37AVI_total a b c d j k l m s) := by
  unfold p4Q2PZ37AVO_sectorProject p4Q2PZ37AVH_project p4Q2PZ37AVI_cut
  rw [← Matrix.sum_mul,← p4Q2PZ37AVI_kron_sum_left,← Matrix.sum_mul,
    p4Q2PZ37AVO_input_complete]
  rfl
end Sector

section Transport
variable (a b c d j k l m v : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]

def p4Q2PZ37AVO_transport
    (X : Res ((a+b)+(c+d)) ι (K (a+b) (c+d) (E a b j k) (Q c d l m v))) :
    Res (a+b+c+d) ι (p4Q2PZ37AVO_input a b c d j k l m v) :=
  p4Q2PZ37AVI_transport (As (a+b) c d).symm (p4Q2PZ37AVG_assoc_rep (a+b) c d) rfl X
end Transport

abbrev p4Q2PZ37AVO_pathL (a b : ℕ) : Type :=
  ((Unit × Unit) × Fin (a+b+1)) × (Unit × Unit)
abbrev p4Q2PZ37AVO_pathR (b c d : ℕ) : Type :=
  Unit × ((Unit × (Unit × Unit)) × Fin (b+(c+d)+1))
abbrev p4Q2PZ37AVO_path3 (b c d : ℕ) : Type :=
  Unit × ((Unit × ((Unit × Unit) × Fin (c+d+1))) × Fin (b+(c+d)+1))

def p4Q2PZ37AVO_insertL (a b c d : ℕ) (v : Fin (c+d+1)) :
    p4Q2PZ37AVO_pathL a b → p4Q2PZ37AVM_path2 a b c d :=
  fun i => (i.1,(i.2,v))

def p4Q2PZ37AVO_insertR (b c d : ℕ) (v : Fin (c+d+1)) :
    p4Q2PZ37AVO_pathR b c d → p4Q2PZ37AVO_path3 b c d :=
  fun i => (i.1,((i.2.1.1,(i.2.1.2,v)),i.2.2))

theorem p4Q2PZ37AVO_insertL_injective (a b c d : ℕ) (v : Fin (c+d+1)) :
    Function.Injective (p4Q2PZ37AVO_insertL a b c d v) := by
  intro x y h
  exact congrArg (fun i : p4Q2PZ37AVM_path2 a b c d => (i.1,i.2.1)) h

theorem p4Q2PZ37AVO_insertR_injective (b c d : ℕ) (v : Fin (c+d+1)) :
    Function.Injective (p4Q2PZ37AVO_insertR b c d v) := by
  intro x y h
  exact congrArg (fun i : p4Q2PZ37AVO_path3 b c d =>
    (i.1,((i.2.1.1,i.2.1.2.1),i.2.2))) h

theorem p4Q2PZ37AVO_insertL_cover (a b c d : ℕ) (i : p4Q2PZ37AVM_path2 a b c d) :
    ∃ v x, p4Q2PZ37AVO_insertL a b c d v x=i := by
  refine ⟨i.2.2,(i.1,i.2.1),?_⟩
  rfl

theorem p4Q2PZ37AVO_insertR_cover (b c d : ℕ) (i : p4Q2PZ37AVO_path3 b c d) :
    ∃ v x, p4Q2PZ37AVO_insertR b c d v x=i := by
  refine ⟨i.2.1.2.2,(i.1,((i.2.1.1,i.2.1.2.1),i.2.2)),?_⟩
  rfl

section Genuine
variable (a b c d q j k l m s : ℕ)
variable (v w : Fin (c+d+1))
local notation "n" => (a+b+c+d)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))
local notation "D" => (p4Q2PZ37AVO_sectorProject a b c d q j k l m s)
local notation "Trans" => (p4Q2PZ37AVO_transport a b c d j k l m)

def p4Q2PZ37AVO_resolutionL :
    Res (n+q) (p4Q2PZ37AVO_pathL a b) (D v.val) :=
  Haar (Root (Trans v.val (Ten (Pair a b j k) (Root (Ten (Leaf c l) (Leaf d m)) v.val))) s) q s

def p4Q2PZ37AVO_resolutionR :
    Res (n+q) (p4Q2PZ37AVO_pathR b c d) (D v.val) :=
  Haar (Root (Trans v.val
    (AL a b (c+d) (P a j) (P b k) (Q c d l m v.val)
      (Ten (Leaf a j) (All (Ten (Leaf b k) (Root (Ten (Leaf c l) (Leaf d m)) v.val)))))) s) q s

def p4Q2PZ37AVO_resolution3 :
    Res (n+q) (p4Q2PZ37AVO_path3 b c d) Tot :=
  Haar (p4Q2PZ37AVI_tree3 a b c d j k l m s) q s

local notation "XL" => (p4Q2PZ37AVO_resolutionL a b c d q j k l m s)
local notation "XR" => (p4Q2PZ37AVO_resolutionR a b c d q j k l m s)
local notation "X2" => (p4Q2PZ37AVM_resolution2 a b c d q j k l m s)
local notation "X3" => (p4Q2PZ37AVO_resolution3 a b c d q j k l m s)

theorem p4Q2PZ37AVO_pathL_ident (i : p4Q2PZ37AVO_pathL a b) :
    (XL v).F i=(X2).F (p4Q2PZ37AVO_insertL a b c d v i) := by
  rfl

theorem p4Q2PZ37AVO_pathR_ident (i : p4Q2PZ37AVO_pathR b c d) :
    (XR v).F i=(X3).F (p4Q2PZ37AVO_insertR b c d v i) := by
  rfl

def p4Q2PZ37AVO_embedL : Ix (XL v) → Ix X2 :=
  p4Q2PZ37AVM_embed (XL v) X2 (p4Q2PZ37AVO_insertL a b c d v)
    (p4Q2PZ37AVO_pathL_ident a b c d q j k l m s v)

def p4Q2PZ37AVO_embedR : Ix (XR v) → Ix X3 :=
  p4Q2PZ37AVM_embed (XR v) X3 (p4Q2PZ37AVO_insertR b c d v)
    (p4Q2PZ37AVO_pathR_ident a b c d q j k l m s v)

local notation "EL" => (p4Q2PZ37AVO_embedL a b c d q j k l m s)
local notation "ER" => (p4Q2PZ37AVO_embedR a b c d q j k l m s)

theorem p4Q2PZ37AVO_embedL_injective : Function.Injective (EL v) := by
  exact p4Q2PZ37AVM_embed_injective (XL v) X2 _ _
    (p4Q2PZ37AVO_insertL_injective a b c d v)

theorem p4Q2PZ37AVO_embedR_injective : Function.Injective (ER v) := by
  exact p4Q2PZ37AVM_embed_injective (XR v) X3 _ _
    (p4Q2PZ37AVO_insertR_injective b c d v)

def p4Q2PZ37AVO_localOverlap : Matrix (Ix (XL v)) (Ix (XR v)) ℝ :=
  O (UF (XL v)) (UF (XR v))
local notation "F" => (p4Q2PZ37AVO_localOverlap a b c d q j k l m s v)

theorem p4Q2PZ37AVO_local_reconstruct : UF (XL v)*F=UF (XR v) := by
  exact p4Q2PZ37AVH_overlap_reconstruct (UF (XL v)) (UF (XR v))
    ((p4Q2PZ37AVI_frame_project (XL v)).trans (p4Q2PZ37AVI_frame_project (XR v)).symm)
    (p4Q2PZ37AVI_frame_gram (XR v))

theorem p4Q2PZ37AVO_local_left_inverse : (F).transpose*F=1 := by
  exact p4Q2PZ37AVH_overlap_transpose_mul (UF (XL v)) (UF (XR v))
    ((p4Q2PZ37AVI_frame_project (XL v)).trans (p4Q2PZ37AVI_frame_project (XR v)).symm)
    (p4Q2PZ37AVI_frame_gram (XR v))

theorem p4Q2PZ37AVO_local_right_inverse : F*(F).transpose=1 := by
  exact p4Q2PZ37AVH_overlap_mul_transpose (UF (XL v)) (UF (XR v))
    (p4Q2PZ37AVI_frame_gram (XL v))
    ((p4Q2PZ37AVI_frame_project (XL v)).trans (p4Q2PZ37AVI_frame_project (XR v)).symm)

theorem p4Q2PZ37AVO_edge23_block (i : Ix (XL v)) (z : Ix (XR v)) :
    O (UF X2) (UF X3) (EL v i) (ER v z)=F i z := by
  exact p4Q2PZ37AVM_overlap_embed (XL v) X2 (XR v) X3
    (p4Q2PZ37AVO_insertL a b c d v) (p4Q2PZ37AVO_insertR b c d v)
    (p4Q2PZ37AVO_pathL_ident a b c d q j k l m s v)
    (p4Q2PZ37AVO_pathR_ident a b c d q j k l m s v) i z

theorem p4Q2PZ37AVO_edge23_cross (hne : v≠w)
    (i : Ix (XL v)) (z : Ix (XR w)) :
    O (UF X2) (UF X3) (EL v i) (ER w z)=0 := by
  have hn : v.val≠w.val := fun e => hne (Fin.ext e)
  have hz : D v.val*D w.val=0 := by rw [p4Q2PZ37AVO_sector_mul,if_neg hn]
  have hzero := p4Q2PZ37AVM_cross_zero (XL v) (XR w) hz
  calc
    _ = O (UF (XL v)) (UF (XR w)) i z :=
      p4Q2PZ37AVM_overlap_embed (XL v) X2 (XR w) X3
        (p4Q2PZ37AVO_insertL a b c d v) (p4Q2PZ37AVO_insertR b c d w)
        (p4Q2PZ37AVO_pathL_ident a b c d q j k l m s v)
        (p4Q2PZ37AVO_pathR_ident a b c d q j k l m s w) i z
    _ = 0 := by rw [hzero,Matrix.zero_apply]
end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_input_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_input_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_input_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_sectorProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_sector_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_sector_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_pathL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_pathR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_path3
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_insertL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_insertR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_insertL_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_insertR_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_insertL_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_insertR_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_resolutionL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_resolutionR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_resolution3
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_pathL_ident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_pathR_ident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_embedL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_embedR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_embedL_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_embedR_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_localOverlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_local_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_local_left_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_local_right_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_edge23_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVO_edge23_cross
