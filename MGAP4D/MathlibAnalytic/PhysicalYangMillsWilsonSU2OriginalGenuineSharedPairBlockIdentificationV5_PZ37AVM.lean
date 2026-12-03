import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineSharedChannelLocalEdgeIdentificationV5_PZ37AVL
import Mathlib.Tactic

/-! AVM: fix the actual shared ab channel in AVI tree1 and tree2.
The two restricted Haar resolutions retain all dependent multiplicities.
Compare their orthogonal overlap with the corresponding global matrix
entries. No assertion of factorization through a sewn trivalent quotient. -/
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
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "Cut" => p4Q2PZ37AVI_cut
local notation "J" => p4Q2PZ37AVH_project
local notation "Res" => p4Q2PZ37AVI_Resolution
local notation "Leaf" => p4Q2PZ37AVI_leaf
local notation "Ten" => p4Q2PZ37AVI_tensor
local notation "Root" => p4Q2PZ37AVI_fixedCut
local notation "All" => p4Q2PZ37AVI_allCuts
local notation "AL" => p4Q2PZ37AVI_assocLeft
local notation "Pair" => p4Q2PZ37AVI_pair
local notation "Haar" => p4Q2PZ37AVI_haar
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "U" => p4Q2PZ37AVD_frame
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
private abbrev AVMMat (n : ℕ) := Matrix (Word n) (Word n) ℝ

section Restrict

abbrev p4Q2PZ37AVM_index {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : AVMMat n} (X : Res n ι A) : Type :=
  Sigma (fun i : ι => Idx (X.F i))
local notation "Ix" => p4Q2PZ37AVM_index

theorem p4Q2PZ37AVM_frame_cast {n : ℕ} {A B : AVMMat n}
    (h : A=B) (i : Idx A) (w : Word n) :
    U B w (cast (congrArg (fun M : AVMMat n => Idx M) h) i) = U A w i := by
  subst B
  rfl

def p4Q2PZ37AVM_embed {n : ℕ} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A B : AVMMat n} (X : Res n ι A) (Y : Res n κ B)
    (e : ι → κ) (h : ∀ i, X.F i=Y.F (e i)) : Ix X → Ix Y :=
  fun x => ⟨e x.1, cast (congrArg (fun M : AVMMat n => Idx M) (h x.1)) x.2⟩

theorem p4Q2PZ37AVM_embed_injective {n : ℕ} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A B : AVMMat n} (X : Res n ι A) (Y : Res n κ B)
    (e : ι → κ) (h : ∀ i, X.F i=Y.F (e i)) (he : Function.Injective e) :
    Function.Injective (p4Q2PZ37AVM_embed X Y e h) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ hxy
  have hij : i=j := he (congrArg Sigma.fst hxy)
  subst j
  have hc : cast (congrArg (fun M : AVMMat n => Idx M) (h i)) x =
      cast (congrArg (fun M : AVMMat n => Idx M) (h i)) y :=
    (@sigma_mk_injective κ (fun k : κ => Idx (Y.F k)) (e i)) hxy
  have hh := congrArg (fun z => cast (congrArg (fun M : AVMMat n => Idx M) (h i)).symm z) hc
  have hxy' : x=y := by simpa only [cast_cast,cast_eq] using hh
  subst y
  rfl

theorem p4Q2PZ37AVM_frame_embed {n : ℕ} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A B : AVMMat n} (X : Res n ι A) (Y : Res n κ B)
    (e : ι → κ) (h : ∀ i, X.F i=Y.F (e i)) (w : Word n) (x : Ix X) :
    UF Y w (p4Q2PZ37AVM_embed X Y e h x)=UF X w x := by
  obtain ⟨i,z⟩ := x
  exact p4Q2PZ37AVM_frame_cast (h i) z w

theorem p4Q2PZ37AVM_overlap_embed {n : ℕ} {ι κ α β : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A B C D : AVMMat n} (X : Res n ι A) (Y : Res n κ B)
    (X' : Res n α C) (Y' : Res n β D)
    (e : ι → κ) (f : α → β)
    (h : ∀ i, X.F i=Y.F (e i)) (g : ∀ i, X'.F i=Y'.F (f i))
    (x : Ix X) (y : Ix X') :
    O (UF Y) (UF Y') (p4Q2PZ37AVM_embed X Y e h x)
      (p4Q2PZ37AVM_embed X' Y' f g y) = O (UF X) (UF X') x y := by
  simp only [p4Q2PZ37AVH_overlap,Matrix.mul_apply,Matrix.transpose_apply,
    p4Q2PZ37AVM_frame_embed]

theorem p4Q2PZ37AVM_cross_zero {n : ℕ} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A B : AVMMat n} (X : Res n ι A) (Y : Res n κ B) (hz : A*B=0) :
    O (UF X) (UF Y)=0 := by
  have hL : (UF X).transpose*A=(UF X).transpose := by
    calc
      _ = (UF X).transpose*(UF X*(UF X).transpose) :=
        congrArg (fun M : AVMMat n => (UF X).transpose*M) (p4Q2PZ37AVI_frame_project X).symm
      _ = _ := by rw [← Matrix.mul_assoc,p4Q2PZ37AVI_frame_gram,Matrix.one_mul]
  have hR : B*UF Y=UF Y := by
    calc
      _ = (UF Y*(UF Y).transpose)*UF Y :=
        congrArg (fun M : AVMMat n => M*UF Y) (p4Q2PZ37AVI_frame_project Y).symm
      _ = _ := by rw [Matrix.mul_assoc,p4Q2PZ37AVI_frame_gram,Matrix.mul_one]
  unfold p4Q2PZ37AVH_overlap
  calc
    _ = ((UF X).transpose*A)*(B*UF Y) := by rw [hL,hR]
    _ = (UF X).transpose*(A*B)*UF Y := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hz,Matrix.mul_zero,Matrix.zero_mul]
end Restrict

section Sector
variable (a b c d q j k l m s : ℕ)
local notation "n" => (a+b+c+d)
local notation "p" => (a+b+c)

def p4Q2PZ37AVM_input (u : ℕ) : AVMMat n :=
  K p d (K (a+b) c (Q a b j k u) (P c l)) (P d m)
local notation "H" => (p4Q2PZ37AVM_input a b c d j k l m)

theorem p4Q2PZ37AVM_input_inter (u : ℕ) : IT n n (H u) := by
  exact p4Q2PZ37AVI_kron_inter p d _ _
    (p4Q2PZ37AVI_kron_inter (a+b) c _ _
      (p4Q2PZ37AVB_fusion_inter a b j k u) (p4Q2PZ37AUS_channel_inter c l))
    (p4Q2PZ37AUS_channel_inter d m)

theorem p4Q2PZ37AVM_input_mul (u v : ℕ) :
    H u * H v = if u=v then H v else 0 := by
  unfold p4Q2PZ37AVM_input
  rw [← p4Q2PZ37AVB_kron_mul,← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AVB_fusion_mul,
    p4Q2PZ37AUU_channel_idempotent,p4Q2PZ37AUU_channel_idempotent]
  by_cases h : u=v
  · simp only [h,and_self,if_true]
  · simp only [h,and_false,if_false,p4Q2PZ37AVB_kron_zero_left]

def p4Q2PZ37AVM_sectorProject (u : ℕ) : AVMMat (n+q) :=
  J n q s (Cut n (H u) s)
local notation "D" => (p4Q2PZ37AVM_sectorProject a b c d q j k l m s)

theorem p4Q2PZ37AVM_sector_mul (u v : ℕ) :
    D u * D v = if u=v then D v else 0 := by
  unfold p4Q2PZ37AVM_sectorProject
  rw [p4Q2PZ37AVH_project_mul n q s _ _ (p4Q2PZ37AVI_cut_inter n _ s
    (p4Q2PZ37AVM_input_inter a b c d j k l m v))]
  rw [p4Q2PZ37AVI_cut_mul n _ _ s s (p4Q2PZ37AVM_input_inter a b c d j k l m v),
    if_pos rfl,p4Q2PZ37AVM_input_mul]
  by_cases h : u=v
  · simp only [h,if_true]
  · simp only [h,if_false,p4Q2PZ37AVI_cut,Matrix.zero_mul,p4Q2PZ37AVH_project_zero]

theorem p4Q2PZ37AVM_sector_complete :
    (∑ u : Fin (a+b+1), D u.val) =
      J n q s (p4Q2PZ37AVI_total a b c d j k l m s) := by
  have hsum : (∑ u : Fin (a+b+1), Q a b j k u.val)=p4Q2PZ37AVB_input a b j k :=
    (Fin.sum_univ_eq_sum_range (fun u : ℕ => Q a b j k u) (a+b+1)).trans
      (p4Q2PZ37AVB_fusion_complete a b j k)
  unfold p4Q2PZ37AVM_sectorProject p4Q2PZ37AVM_input p4Q2PZ37AVI_cut p4Q2PZ37AVH_project
  rw [← Matrix.sum_mul,← p4Q2PZ37AVI_kron_sum_left,← Matrix.sum_mul,
    ← p4Q2PZ37AVI_kron_sum_left,← p4Q2PZ37AVI_kron_sum_left,hsum]
  rfl
end Sector

abbrev p4Q2PZ37AVM_pathL (a b c : ℕ) : Type :=
  (((Unit × Unit) × Unit) × Fin (a+b+c+1)) × Unit
abbrev p4Q2PZ37AVM_pathR (c d : ℕ) : Type :=
  (Unit × Unit) × ((Unit × Unit) × Fin (c+d+1))
abbrev p4Q2PZ37AVM_path1 (a b c : ℕ) : Type :=
  ((((Unit × Unit) × Fin (a+b+1)) × Unit) × Fin (a+b+c+1)) × Unit
abbrev p4Q2PZ37AVM_path2 (a b c d : ℕ) : Type :=
  ((Unit × Unit) × Fin (a+b+1)) × ((Unit × Unit) × Fin (c+d+1))

def p4Q2PZ37AVM_insertL (a b c : ℕ) (u : Fin (a+b+1)) :
    p4Q2PZ37AVM_pathL a b c → p4Q2PZ37AVM_path1 a b c :=
  fun i => ((((i.1.1.1,u),i.1.1.2),i.1.2),i.2)

def p4Q2PZ37AVM_insertR (a b c d : ℕ) (u : Fin (a+b+1)) :
    p4Q2PZ37AVM_pathR c d → p4Q2PZ37AVM_path2 a b c d :=
  fun i => ((i.1,u),i.2)

theorem p4Q2PZ37AVM_insertL_injective (a b c : ℕ) (u : Fin (a+b+1)) :
    Function.Injective (p4Q2PZ37AVM_insertL a b c u) := by
  intro x y h
  exact congrArg (fun i : p4Q2PZ37AVM_path1 a b c =>
    (((i.1.1.1.1,i.1.1.2),i.1.2),i.2)) h

theorem p4Q2PZ37AVM_insertR_injective (a b c d : ℕ) (u : Fin (a+b+1)) :
    Function.Injective (p4Q2PZ37AVM_insertR a b c d u) := by
  intro x y h
  exact congrArg (fun i : p4Q2PZ37AVM_path2 a b c d => (i.1.1,i.2)) h

theorem p4Q2PZ37AVM_insertL_cover (a b c : ℕ) (i : p4Q2PZ37AVM_path1 a b c) :
    ∃ u x, p4Q2PZ37AVM_insertL a b c u x=i := by
  refine ⟨i.1.1.1.2,(((i.1.1.1.1,i.1.1.2),i.1.2),i.2),?_⟩
  rfl

theorem p4Q2PZ37AVM_insertR_cover (a b c d : ℕ) (i : p4Q2PZ37AVM_path2 a b c d) :
    ∃ u x, p4Q2PZ37AVM_insertR a b c d u x=i := by
  refine ⟨i.1.2,(i.1.1,i.2),?_⟩
  rfl

section Genuine
variable (a b c d q j k l m s : ℕ)
variable (u v : Fin (a+b+1))
local notation "n" => (a+b+c+d)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))
local notation "D" => (p4Q2PZ37AVM_sectorProject a b c d q j k l m s)

def p4Q2PZ37AVM_resolutionL :
    Res (n+q) (p4Q2PZ37AVM_pathL a b c) (D u.val) :=
  Haar (Root (Ten (All (Ten (Root (Ten (Leaf a j) (Leaf b k)) u.val)
    (Leaf c l))) (Leaf d m)) s) q s

def p4Q2PZ37AVM_resolutionR :
    Res (n+q) (p4Q2PZ37AVM_pathR c d) (D u.val) :=
  Haar (Root (AL (a+b) c d (Q a b j k u.val) (P c l) (P d m)
    (Ten (Root (Ten (Leaf a j) (Leaf b k)) u.val) (Pair c d l m))) s) q s

def p4Q2PZ37AVM_resolution1 :
    Res (n+q) (p4Q2PZ37AVM_path1 a b c) Tot :=
  Haar (p4Q2PZ37AVI_tree1 a b c d j k l m s) q s

def p4Q2PZ37AVM_resolution2 :
    Res (n+q) (p4Q2PZ37AVM_path2 a b c d) Tot :=
  Haar (p4Q2PZ37AVI_tree2 a b c d j k l m s) q s

local notation "XL" => (p4Q2PZ37AVM_resolutionL a b c d q j k l m s)
local notation "XR" => (p4Q2PZ37AVM_resolutionR a b c d q j k l m s)
local notation "X1" => (p4Q2PZ37AVM_resolution1 a b c d q j k l m s)
local notation "X2" => (p4Q2PZ37AVM_resolution2 a b c d q j k l m s)
local notation "Ix" => p4Q2PZ37AVM_index

theorem p4Q2PZ37AVM_pathL_ident (i : p4Q2PZ37AVM_pathL a b c) :
    (XL u).F i=(X1).F (p4Q2PZ37AVM_insertL a b c u i) := by
  rfl

theorem p4Q2PZ37AVM_pathR_ident (i : p4Q2PZ37AVM_pathR c d) :
    (XR u).F i=(X2).F (p4Q2PZ37AVM_insertR a b c d u i) := by
  rfl

def p4Q2PZ37AVM_embedL : Ix (XL u) → Ix X1 :=
  p4Q2PZ37AVM_embed (XL u) X1 (p4Q2PZ37AVM_insertL a b c u)
    (p4Q2PZ37AVM_pathL_ident a b c d q j k l m s u)

def p4Q2PZ37AVM_embedR : Ix (XR u) → Ix X2 :=
  p4Q2PZ37AVM_embed (XR u) X2 (p4Q2PZ37AVM_insertR a b c d u)
    (p4Q2PZ37AVM_pathR_ident a b c d q j k l m s u)

local notation "EL" => (p4Q2PZ37AVM_embedL a b c d q j k l m s)
local notation "ER" => (p4Q2PZ37AVM_embedR a b c d q j k l m s)

theorem p4Q2PZ37AVM_embedL_injective : Function.Injective (EL u) := by
  exact p4Q2PZ37AVM_embed_injective (XL u) X1 _ _
    (p4Q2PZ37AVM_insertL_injective a b c u)

theorem p4Q2PZ37AVM_embedR_injective : Function.Injective (ER u) := by
  exact p4Q2PZ37AVM_embed_injective (XR u) X2 _ _
    (p4Q2PZ37AVM_insertR_injective a b c d u)

def p4Q2PZ37AVM_localOverlap : Matrix (Ix (XL u)) (Ix (XR u)) ℝ :=
  O (UF (XL u)) (UF (XR u))
local notation "F" => (p4Q2PZ37AVM_localOverlap a b c d q j k l m s u)

theorem p4Q2PZ37AVM_local_reconstruct : UF (XL u)*F=UF (XR u) := by
  exact p4Q2PZ37AVH_overlap_reconstruct (UF (XL u)) (UF (XR u))
    ((p4Q2PZ37AVI_frame_project (XL u)).trans (p4Q2PZ37AVI_frame_project (XR u)).symm)
    (p4Q2PZ37AVI_frame_gram (XR u))

theorem p4Q2PZ37AVM_local_left_inverse : (F).transpose*F=1 := by
  exact p4Q2PZ37AVH_overlap_transpose_mul (UF (XL u)) (UF (XR u))
    ((p4Q2PZ37AVI_frame_project (XL u)).trans (p4Q2PZ37AVI_frame_project (XR u)).symm)
    (p4Q2PZ37AVI_frame_gram (XR u))

theorem p4Q2PZ37AVM_local_right_inverse : F*(F).transpose=1 := by
  exact p4Q2PZ37AVH_overlap_mul_transpose (UF (XL u)) (UF (XR u))
    (p4Q2PZ37AVI_frame_gram (XL u))
    ((p4Q2PZ37AVI_frame_project (XL u)).trans (p4Q2PZ37AVI_frame_project (XR u)).symm)

theorem p4Q2PZ37AVM_edge12_block (i : Ix (XL u)) (z : Ix (XR u)) :
    O (UF X1) (UF X2) (EL u i) (ER u z)=F i z := by
  exact p4Q2PZ37AVM_overlap_embed (XL u) X1 (XR u) X2
    (p4Q2PZ37AVM_insertL a b c u) (p4Q2PZ37AVM_insertR a b c d u)
    (p4Q2PZ37AVM_pathL_ident a b c d q j k l m s u)
    (p4Q2PZ37AVM_pathR_ident a b c d q j k l m s u) i z

theorem p4Q2PZ37AVM_edge12_cross (hne : u≠v)
    (i : Ix (XL u)) (z : Ix (XR v)) :
    O (UF X1) (UF X2) (EL u i) (ER v z)=0 := by
  have hn : u.val≠v.val := fun e => hne (Fin.ext e)
  have hz : D u.val*D v.val=0 := by rw [p4Q2PZ37AVM_sector_mul,if_neg hn]
  have hzero := p4Q2PZ37AVM_cross_zero (XL u) (XR v) hz
  calc
    _ = O (UF (XL u)) (UF (XR v)) i z :=
      p4Q2PZ37AVM_overlap_embed (XL u) X1 (XR v) X2
        (p4Q2PZ37AVM_insertL a b c u) (p4Q2PZ37AVM_insertR a b c d v)
        (p4Q2PZ37AVM_pathL_ident a b c d q j k l m s u)
        (p4Q2PZ37AVM_pathR_ident a b c d q j k l m s v) i z
    _ = 0 := by rw [hzero,Matrix.zero_apply]
end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_frame_cast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_embed_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_frame_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_overlap_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_cross_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_input_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_input_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_sectorProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_sector_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_sector_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_pathL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_pathR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_path1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_path2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_insertL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_insertR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_insertL_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_insertR_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_insertL_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_insertR_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_resolutionL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_resolutionR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_resolution1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_resolution2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_pathL_ident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_pathR_ident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_embedL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_embedR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_embedL_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_embedR_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_localOverlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_local_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_local_left_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_local_right_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_edge12_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVM_edge12_cross
