import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRightTripleSewnQuotientV5_PZ37AVR
import Mathlib.Tactic

/-! AVS: genuine fixed middle bc channel, AVI trees 4 and 5.
Use the actual word pentagon, not equality of carrier dimensions.
Preserve all dependent Haar multiplicities. Sewing is a later target. -/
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
local notation "E" => p4Q2PZ37AVB_input
local notation "S" => p4Q2PZ37AVB_append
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
local notation "Haar" => p4Q2PZ37AVI_haar
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
local notation "Ix" => p4Q2PZ37AVM_index
private abbrev AVSMat (n : ℕ) := Matrix (Word n) (Word n) ℝ

section Carrier
variable (a b c d : ℕ)

theorem p4Q2PZ37AVS_middle_word (i : Word a) (j : Word (b+c)) (z : Word d) :
    As a b (c+d) (As (a+b) c d
      (S (a+b+c) d ((As a b c).symm (S a (b+c) (i,j)),z))) =
      S a (b+(c+d)) (i,As b c d (S (b+c) d (j,z))) := by
  change ((As (a+b) c d).trans (As a b (c+d))) _ = _
  rw [p4Q2PZ37AVI_word_pentagon]
  simp only [Equiv.trans_apply,p4Q2PZ37AVI_liftLeft_append,
    Equiv.apply_symm_apply,p4Q2PZ37AVG_assoc_append,p4Q2PZ37AVI_liftRight_append]

theorem p4Q2PZ37AVS_middle_transport (A : AVSMat a) (B : AVSMat (b+c)) (C : AVSMat d) :
    AM (a+b) c d (AM a b (c+d)
      (K a (b+(c+d)) A (Matrix.reindexAlgEquiv ℝ ℝ (As b c d) (K (b+c) d B C)))) =
      K (a+b+c) d (AM a b c (K a (b+c) A B)) C := by
  ext x y
  obtain ⟨⟨v,w⟩,rfl⟩ := (S (a+b+c) d).surjective x
  obtain ⟨⟨v',w'⟩,rfl⟩ := (S (a+b+c) d).surjective y
  obtain ⟨⟨i,j⟩,rfl⟩ := ((S a (b+c)).trans (As a b c).symm).surjective v
  obtain ⟨⟨i',j'⟩,rfl⟩ := ((S a (b+c)).trans (As a b c).symm).surjective v'
  change K a (b+(c+d)) A (Matrix.reindexAlgEquiv ℝ ℝ (As b c d) (K (b+c) d B C))
    (As a b (c+d) (As (a+b) c d (S (a+b+c) d ((As a b c).symm (S a (b+c) (i,j)),w))))
    (As a b (c+d) (As (a+b) c d (S (a+b+c) d ((As a b c).symm (S a (b+c) (i',j')),w')))) = _
  rw [p4Q2PZ37AVS_middle_word,p4Q2PZ37AVS_middle_word]
  rw [p4Q2PZ37AVG_kron_entry a (b+(c+d)),p4Q2PZ37AVG_kron_entry (a+b+c) d]
  simp only [Equiv.symm_apply_apply]
  change A i i' * K (b+c) d B C
    ((As b c d).symm (As b c d (S (b+c) d (j,w))))
    ((As b c d).symm (As b c d (S (b+c) d (j',w')))) =
      K a (b+c) A B
        (As a b c ((As a b c).symm (S a (b+c) (i,j))))
        (As a b c ((As a b c).symm (S a (b+c) (i',j')))) * C w w'
  simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  simp only [p4Q2PZ37AVG_kron_entry,Equiv.symm_apply_apply,mul_assoc]
end Carrier

def p4Q2PZ37AVS_innerInput (b c d k l m u : ℕ) : AVSMat (b+(c+d)) :=
  Matrix.reindexAlgEquiv ℝ ℝ (As b c d) (K (b+c) d (Q b c k l u) (P d m))

section Sector
variable (a b c d q j k l m s : ℕ)
local notation "n" => (a+b+c+d)

def p4Q2PZ37AVS_input (u : ℕ) : AVSMat n :=
  K (a+b+c) d (AM a b c (K a (b+c) (P a j) (Q b c k l u))) (P d m)
local notation "H" => (p4Q2PZ37AVS_input a b c d j k l m)

theorem p4Q2PZ37AVS_input_transport (u : ℕ) :
    AM (a+b) c d (AM a b (c+d)
      (K a (b+(c+d)) (P a j) (p4Q2PZ37AVS_innerInput b c d k l m u)))=H u := by
  exact p4Q2PZ37AVS_middle_transport a b c d (P a j) (Q b c k l u) (P d m)

theorem p4Q2PZ37AVS_input_inter (u : ℕ) : IT n n (H u) := by
  have h : IT (a+b+c) (a+b+c) (AM a b c (K a (b+c) (P a j) (Q b c k l u))) := by
    intro g
    have he := congrArg (fun M : AVSMat (a+(b+c)) => AM a b c M)
      (p4Q2PZ37AVI_kron_inter a (b+c) _ _
        (p4Q2PZ37AUS_channel_inter a j) (p4Q2PZ37AVB_fusion_inter b c k l u) g)
    simpa only [map_mul,p4Q2PZ37AVG_assoc_rep] using he
  exact p4Q2PZ37AVI_kron_inter (a+b+c) d _ _ h (p4Q2PZ37AUS_channel_inter d m)

theorem p4Q2PZ37AVS_input_mul (u v : ℕ) : H u*H v=if u=v then H v else 0 := by
  unfold p4Q2PZ37AVS_input
  rw [← p4Q2PZ37AVB_kron_mul,← map_mul,← p4Q2PZ37AVB_kron_mul,
    p4Q2PZ37AUU_channel_idempotent,p4Q2PZ37AVB_fusion_mul,p4Q2PZ37AUU_channel_idempotent]
  by_cases h : u=v
  · simp only [h,and_self,if_true]
  · simp only [h,and_false,if_false,p4Q2PZ37AVB_kron_zero_right,map_zero,p4Q2PZ37AVB_kron_zero_left]

theorem p4Q2PZ37AVS_input_complete :
    (∑ u : Fin (b+c+1), H u.val)=
      K (a+b+c) d (K (a+b) c (E a b j k) (P c l)) (P d m) := by
  have hsum : (∑ u : Fin (b+c+1), Q b c k l u.val)=E b c k l :=
    (Fin.sum_univ_eq_sum_range (fun u : ℕ => Q b c k l u) (b+c+1)).trans
      (p4Q2PZ37AVB_fusion_complete b c k l)
  unfold p4Q2PZ37AVS_input
  rw [← p4Q2PZ37AVI_kron_sum_left,← map_sum,← p4Q2PZ37AVI_kron_sum_right,hsum]
  unfold p4Q2PZ37AVB_input
  rw [p4Q2PZ37AVG_assoc_kron]

def p4Q2PZ37AVS_sectorProject (u : ℕ) : AVSMat (n+q) :=
  J n q s (Cut n (H u) s)
local notation "D" => (p4Q2PZ37AVS_sectorProject a b c d q j k l m s)

theorem p4Q2PZ37AVS_sector_mul (u v : ℕ) : D u*D v=if u=v then D v else 0 := by
  unfold p4Q2PZ37AVS_sectorProject
  rw [p4Q2PZ37AVH_project_mul n q s _ _ (p4Q2PZ37AVI_cut_inter n _ s
    (p4Q2PZ37AVS_input_inter a b c d j k l m v))]
  rw [p4Q2PZ37AVI_cut_mul n _ _ s s (p4Q2PZ37AVS_input_inter a b c d j k l m v),
    if_pos rfl,p4Q2PZ37AVS_input_mul]
  by_cases h : u=v
  · simp only [h,if_true]
  · simp only [h,if_false,p4Q2PZ37AVI_cut,Matrix.zero_mul,p4Q2PZ37AVH_project_zero]

theorem p4Q2PZ37AVS_sector_complete :
    (∑ u : Fin (b+c+1), D u.val)=
      J n q s (p4Q2PZ37AVI_total a b c d j k l m s) := by
  unfold p4Q2PZ37AVS_sectorProject p4Q2PZ37AVH_project p4Q2PZ37AVI_cut
  rw [← Matrix.sum_mul,← p4Q2PZ37AVI_kron_sum_left,← Matrix.sum_mul,
    p4Q2PZ37AVS_input_complete]
  rfl
end Sector

section Transport
variable (a b c d j k l m u : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]

def p4Q2PZ37AVS_innerTransport
    (X : Res (b+c+d) ι (K (b+c) d (Q b c k l u) (P d m))) :
    Res (b+(c+d)) ι (p4Q2PZ37AVS_innerInput b c d k l m u) :=
  p4Q2PZ37AVI_transport (As b c d) (p4Q2PZ37AVQ_inner_inverse_rep b c d) rfl X

def p4Q2PZ37AVS_transport4
    (X : Res (a+(b+(c+d))) ι
      (K a (b+(c+d)) (P a j) (p4Q2PZ37AVS_innerInput b c d k l m u))) :
    Res (a+b+c+d) ι (p4Q2PZ37AVS_input a b c d j k l m u) :=
  p4Q2PZ37AVI_transport (As (a+b) c d).symm (p4Q2PZ37AVG_assoc_rep (a+b) c d)
    (p4Q2PZ37AVS_input_transport a b c d j k l m u)
    (p4Q2PZ37AVI_transport (As a b (c+d)).symm (p4Q2PZ37AVG_assoc_rep a b (c+d)) rfl X)

def p4Q2PZ37AVS_transport5
    (X : Res (a+(b+c)) ι (K a (b+c) (P a j) (Q b c k l u))) :
    Res (a+b+c) ι (AM a b c (K a (b+c) (P a j) (Q b c k l u))) :=
  p4Q2PZ37AVI_transport (As a b c).symm (p4Q2PZ37AVG_assoc_rep a b c) rfl X
end Transport

abbrev p4Q2PZ37AVS_pathL (b c d : ℕ) : Type :=
  Unit × (((Unit × Unit) × Unit) × Fin (b+c+d+1))
abbrev p4Q2PZ37AVS_pathR (a b c : ℕ) : Type :=
  ((Unit × (Unit × Unit)) × Fin (a+(b+c)+1)) × Unit
abbrev p4Q2PZ37AVS_path5 (a b c : ℕ) : Type :=
  ((Unit × ((Unit × Unit) × Fin (b+c+1))) × Fin (a+(b+c)+1)) × Unit

def p4Q2PZ37AVS_insertL (b c d : ℕ) (u : Fin (b+c+1)) :
    p4Q2PZ37AVS_pathL b c d → p4Q2PZ37AVQ_path4 b c d :=
  fun i => (i.1,(((i.2.1.1,u),i.2.1.2),i.2.2))

def p4Q2PZ37AVS_insertR (a b c : ℕ) (u : Fin (b+c+1)) :
    p4Q2PZ37AVS_pathR a b c → p4Q2PZ37AVS_path5 a b c :=
  fun i => (((i.1.1.1,(i.1.1.2,u)),i.1.2),i.2)

theorem p4Q2PZ37AVS_insertL_injective (b c d : ℕ) (u : Fin (b+c+1)) :
    Function.Injective (p4Q2PZ37AVS_insertL b c d u) := by
  intro x y h
  exact congrArg (fun i : p4Q2PZ37AVQ_path4 b c d =>
    (i.1,((i.2.1.1.1,i.2.1.2),i.2.2))) h

theorem p4Q2PZ37AVS_insertR_injective (a b c : ℕ) (u : Fin (b+c+1)) :
    Function.Injective (p4Q2PZ37AVS_insertR a b c u) := by
  intro x y h
  exact congrArg (fun i : p4Q2PZ37AVS_path5 a b c =>
    (((i.1.1.1,i.1.1.2.1),i.1.2),i.2)) h

theorem p4Q2PZ37AVS_insertL_cover (b c d : ℕ) (i : p4Q2PZ37AVQ_path4 b c d) :
    ∃ u x, p4Q2PZ37AVS_insertL b c d u x=i := by
  refine ⟨i.2.1.1.2,(i.1,((i.2.1.1.1,i.2.1.2),i.2.2)),?_⟩
  rfl

theorem p4Q2PZ37AVS_insertR_cover (a b c : ℕ) (i : p4Q2PZ37AVS_path5 a b c) :
    ∃ u x, p4Q2PZ37AVS_insertR a b c u x=i := by
  refine ⟨i.1.1.2.2,(((i.1.1.1,i.1.1.2.1),i.1.2),i.2),?_⟩
  rfl

section Genuine
variable (a b c d q j k l m s : ℕ)
variable (u v : Fin (b+c+1))
local notation "n" => (a+b+c+d)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))
local notation "D" => (p4Q2PZ37AVS_sectorProject a b c d q j k l m s)

def p4Q2PZ37AVS_resolutionL :
    Res (n+q) (p4Q2PZ37AVS_pathL b c d) (D u.val) :=
  Haar (Root (p4Q2PZ37AVS_transport4 a b c d j k l m u.val
    (Ten (Leaf a j) (p4Q2PZ37AVS_innerTransport b c d k l m u.val
      (All (Ten (Root (Ten (Leaf b k) (Leaf c l)) u.val) (Leaf d m)))))) s) q s

def p4Q2PZ37AVS_resolutionR :
    Res (n+q) (p4Q2PZ37AVS_pathR a b c) (D u.val) :=
  Haar (Root (Ten (p4Q2PZ37AVS_transport5 a b c j k l u.val
    (All (Ten (Leaf a j) (Root (Ten (Leaf b k) (Leaf c l)) u.val)))) (Leaf d m)) s) q s

def p4Q2PZ37AVS_resolution5 : Res (n+q) (p4Q2PZ37AVS_path5 a b c) Tot :=
  Haar (p4Q2PZ37AVI_tree5 a b c d j k l m s) q s

local notation "XL" => (p4Q2PZ37AVS_resolutionL a b c d q j k l m s)
local notation "XR" => (p4Q2PZ37AVS_resolutionR a b c d q j k l m s)
local notation "X4" => (p4Q2PZ37AVQ_resolution4 a b c d q j k l m s)
local notation "X5" => (p4Q2PZ37AVS_resolution5 a b c d q j k l m s)

theorem p4Q2PZ37AVS_pathL_ident (i : p4Q2PZ37AVS_pathL b c d) :
    (XL u).F i=(X4).F (p4Q2PZ37AVS_insertL b c d u i) := by
  rfl

theorem p4Q2PZ37AVS_pathR_ident (i : p4Q2PZ37AVS_pathR a b c) :
    (XR u).F i=(X5).F (p4Q2PZ37AVS_insertR a b c u i) := by
  rfl

def p4Q2PZ37AVS_embedL : Ix (XL u) → Ix X4 :=
  p4Q2PZ37AVM_embed (XL u) X4 (p4Q2PZ37AVS_insertL b c d u)
    (p4Q2PZ37AVS_pathL_ident a b c d q j k l m s u)

def p4Q2PZ37AVS_embedR : Ix (XR u) → Ix X5 :=
  p4Q2PZ37AVM_embed (XR u) X5 (p4Q2PZ37AVS_insertR a b c u)
    (p4Q2PZ37AVS_pathR_ident a b c d q j k l m s u)

local notation "EL" => (p4Q2PZ37AVS_embedL a b c d q j k l m s)
local notation "ER" => (p4Q2PZ37AVS_embedR a b c d q j k l m s)

theorem p4Q2PZ37AVS_embedL_injective : Function.Injective (EL u) := by
  exact p4Q2PZ37AVM_embed_injective (XL u) X4 _ _
    (p4Q2PZ37AVS_insertL_injective b c d u)

theorem p4Q2PZ37AVS_embedR_injective : Function.Injective (ER u) := by
  exact p4Q2PZ37AVM_embed_injective (XR u) X5 _ _
    (p4Q2PZ37AVS_insertR_injective a b c u)

def p4Q2PZ37AVS_localOverlap : Matrix (Ix (XL u)) (Ix (XR u)) ℝ :=
  O (UF (XL u)) (UF (XR u))
local notation "F" => (p4Q2PZ37AVS_localOverlap a b c d q j k l m s u)

theorem p4Q2PZ37AVS_local_reconstruct : UF (XL u)*F=UF (XR u) := by
  exact p4Q2PZ37AVH_overlap_reconstruct (UF (XL u)) (UF (XR u))
    ((p4Q2PZ37AVI_frame_project (XL u)).trans (p4Q2PZ37AVI_frame_project (XR u)).symm)
    (p4Q2PZ37AVI_frame_gram (XR u))

theorem p4Q2PZ37AVS_local_left_inverse : (F).transpose*F=1 := by
  exact p4Q2PZ37AVH_overlap_transpose_mul (UF (XL u)) (UF (XR u))
    ((p4Q2PZ37AVI_frame_project (XL u)).trans (p4Q2PZ37AVI_frame_project (XR u)).symm)
    (p4Q2PZ37AVI_frame_gram (XR u))

theorem p4Q2PZ37AVS_local_right_inverse : F*(F).transpose=1 := by
  exact p4Q2PZ37AVH_overlap_mul_transpose (UF (XL u)) (UF (XR u))
    (p4Q2PZ37AVI_frame_gram (XL u))
    ((p4Q2PZ37AVI_frame_project (XL u)).trans (p4Q2PZ37AVI_frame_project (XR u)).symm)

theorem p4Q2PZ37AVS_edge45_block (i : Ix (XL u)) (z : Ix (XR u)) :
    O (UF X4) (UF X5) (EL u i) (ER u z)=F i z := by
  exact p4Q2PZ37AVM_overlap_embed (XL u) X4 (XR u) X5
    (p4Q2PZ37AVS_insertL b c d u) (p4Q2PZ37AVS_insertR a b c u)
    (p4Q2PZ37AVS_pathL_ident a b c d q j k l m s u)
    (p4Q2PZ37AVS_pathR_ident a b c d q j k l m s u) i z

theorem p4Q2PZ37AVS_edge45_cross (hne : u≠v)
    (i : Ix (XL u)) (z : Ix (XR v)) :
    O (UF X4) (UF X5) (EL u i) (ER v z)=0 := by
  have hn : u.val≠v.val := fun e => hne (Fin.ext e)
  have hz : D u.val*D v.val=0 := by rw [p4Q2PZ37AVS_sector_mul,if_neg hn]
  have hzero := p4Q2PZ37AVM_cross_zero (XL u) (XR v) hz
  calc
    _ = O (UF (XL u)) (UF (XR v)) i z :=
      p4Q2PZ37AVM_overlap_embed (XL u) X4 (XR v) X5
        (p4Q2PZ37AVS_insertL b c d u) (p4Q2PZ37AVS_insertR a b c v)
        (p4Q2PZ37AVS_pathL_ident a b c d q j k l m s u)
        (p4Q2PZ37AVS_pathR_ident a b c d q j k l m s v) i z
    _ = 0 := by rw [hzero,Matrix.zero_apply]
end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_middle_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_middle_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_innerInput
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_input_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_input_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_input_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_input_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_sectorProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_sector_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_sector_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_innerTransport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_transport4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_transport5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_pathL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_pathR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_path5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_insertL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_insertR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_insertL_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_insertR_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_insertL_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_insertR_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_resolutionL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_resolutionR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_resolution5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_pathL_ident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_pathR_ident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_embedL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_embedR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_embedL_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_embedR_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_localOverlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_local_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_local_left_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_local_right_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_edge45_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVS_edge45_cross
