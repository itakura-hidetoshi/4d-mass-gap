import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineOrthogonalRecouplingV5_PZ37AVH
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic

/-! AVI R4A: actual four-leaf Haar channel resolutions on the original word
carrier, canonical associator pentagon, and overlap composition. Local AVH
reconstruction is preserved by rectangular sewing. This does not identify
all five global overlap edges with tensor products of numerical 6j symbols. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 2000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUS_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "S" => p4Q2PZ37AVB_append
local notation "K" => p4Q2PZ37AVB_kron
local notation "As" => p4Q2PZ37AVG_assoc
local notation "AM" => p4Q2PZ37AVG_assocMatrix
local notation "J" => p4Q2PZ37AVH_project
local notation "U" => p4Q2PZ37AVD_frame
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "O" => p4Q2PZ37AVH_overlap
private abbrev AviMat (n : ℕ) := Matrix (Word n) (Word n) ℝ

def p4Q2PZ37AVI_liftLeft {a a' : ℕ} (b : ℕ) (e : Word a ≃ Word a') :
    Word (a+b) ≃ Word (a'+b) :=
  (S a b).symm.trans ((Equiv.prodCongr e (Equiv.refl (Word b))).trans (S a' b))

def p4Q2PZ37AVI_liftRight (a : ℕ) {b b' : ℕ} (e : Word b ≃ Word b') :
    Word (a+b) ≃ Word (a+b') :=
  (S a b).symm.trans ((Equiv.prodCongr (Equiv.refl (Word a)) e).trans (S a b'))

theorem p4Q2PZ37AVI_liftLeft_append {a a' : ℕ} (b : ℕ) (e : Word a ≃ Word a')
    (i : Word a) (j : Word b) :
    p4Q2PZ37AVI_liftLeft b e (S a b (i,j)) = S a' b (e i,j) := by
  simp [p4Q2PZ37AVI_liftLeft]

theorem p4Q2PZ37AVI_liftRight_append (a : ℕ) {b b' : ℕ} (e : Word b ≃ Word b')
    (i : Word a) (j : Word b) :
    p4Q2PZ37AVI_liftRight a e (S a b (i,j)) = S a b' (i,e j) := by
  simp [p4Q2PZ37AVI_liftRight]

/-- The two actual word-reassociation routes agree, not merely their dimensions. -/
theorem p4Q2PZ37AVI_word_pentagon (a b c d : ℕ) :
    (As (a+b) c d).trans (As a b (c+d)) =
      (p4Q2PZ37AVI_liftLeft d (As a b c)).trans
        ((As a (b+c) d).trans (p4Q2PZ37AVI_liftRight a (As b c d))) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨u,z⟩,rfl⟩ := (S (a+b+c) d).surjective x
  obtain ⟨⟨v,w⟩,rfl⟩ := (S (a+b) c).surjective u
  obtain ⟨⟨i,j⟩,rfl⟩ := (S a b).surjective v
  simp only [Equiv.trans_apply,p4Q2PZ37AVG_assoc_append,
    p4Q2PZ37AVI_liftLeft_append,p4Q2PZ37AVI_liftRight_append]

section Projectors
theorem p4Q2PZ37AVI_kron_inter (a b : ℕ) (A : AviMat a) (B : AviMat b)
    (hA : IT a a A) (hB : IT b b B) : IT (a+b) (a+b) (K a b A B) := by
  rw [← p4Q2PZ37AVE_rect_square]
  exact p4Q2PZ37AVE_rect_inter _ _ _ _ _ _ hA hB

theorem p4Q2PZ37AVI_kron_sum_left {ι : Type} (a b : ℕ) (t : Finset ι)
    (A : ι → AviMat a) (B : AviMat b) :
    K a b (∑ i ∈ t,A i) B = ∑ i ∈ t,K a b (A i) B := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,p4Q2PZ37AVB_kron_zero_left]
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,p4Q2PZ37AVB_kron_add_left,ih]

theorem p4Q2PZ37AVI_kron_sum_right {ι : Type} (a b : ℕ) (t : Finset ι)
    (A : AviMat a) (B : ι → AviMat b) :
    K a b A (∑ i ∈ t,B i) = ∑ i ∈ t,K a b A (B i) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,p4Q2PZ37AVB_kron_zero_right]
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,p4Q2PZ37AVB_kron_add_right,ih]

def p4Q2PZ37AVI_cut (n : ℕ) (A : AviMat n) (s : ℕ) : AviMat n := A*P n s

theorem p4Q2PZ37AVI_cut_inter (n : ℕ) (A : AviMat n) (s : ℕ) (hA : IT n n A) :
    IT n n (p4Q2PZ37AVI_cut n A s) :=
  p4Q2PZ37AUM_inter_comp _ _ _ _ _ hA (p4Q2PZ37AUS_channel_inter n s)

theorem p4Q2PZ37AVI_cut_symm (n : ℕ) (A : AviMat n) (s : ℕ)
    (hA : IT n n A) (hs : A.transpose=A) : (p4Q2PZ37AVI_cut n A s).transpose=p4Q2PZ37AVI_cut n A s := by
  unfold p4Q2PZ37AVI_cut
  rw [Matrix.transpose_mul,hs,p4Q2PZ37AUS_channel_symmetric,
    ← p4Q2PZ37AUS_channel_natural n n s A hA]

theorem p4Q2PZ37AVI_cut_mul (n : ℕ) (A B : AviMat n) (s t : ℕ) (hB : IT n n B) :
    p4Q2PZ37AVI_cut n A s * p4Q2PZ37AVI_cut n B t = if s=t then p4Q2PZ37AVI_cut n (A*B) t else 0 := by
  calc
    _ = A*(P n s*B)*P n t := by unfold p4Q2PZ37AVI_cut; simp only [Matrix.mul_assoc]
    _ = (A*B)*(P n s*P n t) := by
      rw [← p4Q2PZ37AUS_channel_natural n n s B hB]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [p4Q2PZ37AUU_channel_mul]
      by_cases h : s=t <;> simp [h,p4Q2PZ37AVI_cut]

theorem p4Q2PZ37AVI_cut_complete (n : ℕ) (A : AviMat n) :
    (∑ s : Fin (n+1), p4Q2PZ37AVI_cut n A s.val) = A := by
  have h := p4Q2PZ37AUV_complete n
  change (∑ s ∈ Finset.range (n+1), P n s) = 1 at h
  rw [Fin.sum_univ_eq_sum_range]
  unfold p4Q2PZ37AVI_cut
  rw [← Matrix.mul_sum,h,Matrix.mul_one]
end Projectors

/-- A finite resolution by actual symmetric intertwining projectors. -/
structure p4Q2PZ37AVI_Resolution (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (A : AviMat n) where
  F : ι → AviMat n
  inter : ∀ i, IT n n (F i)
  symm : ∀ i, (F i).transpose=F i
  mul : ∀ i j, F i*F j=if i=j then F j else 0
  complete : (∑ i,F i)=A
local notation "Res" => p4Q2PZ37AVI_Resolution

def p4Q2PZ37AVI_leaf (n s : ℕ) : Res n Unit (P n s) where
  F := fun _ => P n s
  inter := fun _ => p4Q2PZ37AUS_channel_inter n s
  symm := fun _ => p4Q2PZ37AUS_channel_symmetric n s
  mul := by intro i j; cases i; cases j; simp [p4Q2PZ37AUU_channel_idempotent]
  complete := by simp
local notation "Leaf" => p4Q2PZ37AVI_leaf

section Resolution
variable {a b n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def p4Q2PZ37AVI_tensor {A : AviMat a} {B : AviMat b} (X : Res a ι A) (Y : Res b κ B) :
    Res (a+b) (ι × κ) (K a b A B) where
  F := fun i => K a b (X.F i.1) (Y.F i.2)
  inter := fun i => p4Q2PZ37AVI_kron_inter a b _ _ (X.inter i.1) (Y.inter i.2)
  symm := by intro i; rw [p4Q2PZ37AVB_kron_transpose,X.symm,Y.symm]
  mul := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    rw [← p4Q2PZ37AVB_kron_mul,X.mul,Y.mul]
    by_cases h : i=k <;> by_cases g : j=l <;>
      simp [h,g,p4Q2PZ37AVB_kron_zero_left,p4Q2PZ37AVB_kron_zero_right]
  complete := by
    rw [Fintype.sum_prod_type]
    simp_rw [← p4Q2PZ37AVI_kron_sum_right]
    rw [Y.complete,← p4Q2PZ37AVI_kron_sum_left,X.complete]
local notation "Ten" => p4Q2PZ37AVI_tensor

def p4Q2PZ37AVI_fixedCut {A : AviMat n} (X : Res n ι A) (s : ℕ) : Res n ι (p4Q2PZ37AVI_cut n A s) where
  F := fun i => p4Q2PZ37AVI_cut n (X.F i) s
  inter := fun i => p4Q2PZ37AVI_cut_inter n _ s (X.inter i)
  symm := fun i => p4Q2PZ37AVI_cut_symm n _ s (X.inter i) (X.symm i)
  mul := by
    intro i j
    rw [p4Q2PZ37AVI_cut_mul n _ _ s s (X.inter j),if_pos rfl,X.mul]
    by_cases h : i=j
    · simp only [if_pos h]
    · simp only [if_neg h,p4Q2PZ37AVI_cut,Matrix.zero_mul]
  complete := by
    change (∑ i : ι, X.F i * P n s) = A * P n s
    rw [← Matrix.sum_mul,X.complete]
local notation "Root" => p4Q2PZ37AVI_fixedCut

def p4Q2PZ37AVI_allCuts {A : AviMat n} (X : Res n ι A) :
    Res n (ι × Fin (n+1)) A where
  F := fun i => p4Q2PZ37AVI_cut n (X.F i.1) i.2.val
  inter := fun i => p4Q2PZ37AVI_cut_inter n _ _ (X.inter i.1)
  symm := fun i => p4Q2PZ37AVI_cut_symm n _ _ (X.inter i.1) (X.symm i.1)
  mul := by
    rintro ⟨i,s⟩ ⟨j,t⟩
    change p4Q2PZ37AVI_cut n (X.F i) s.val * p4Q2PZ37AVI_cut n (X.F j) t.val =
      if (i,s)=(j,t) then p4Q2PZ37AVI_cut n (X.F j) t.val else 0
    rw [p4Q2PZ37AVI_cut_mul n _ _ _ _ (X.inter j),X.mul]
    by_cases h : i=j
    · subst j
      by_cases g : s=t
      · subst t
        simp only [if_true]
      · have hn : s.val≠t.val := fun e => g (Fin.ext e)
        have hp : (i,s) ≠ (i,t) := fun e => g (congrArg Prod.snd e)
        rw [if_neg hn,if_neg hp]
    · have hp : (i,s) ≠ (j,t) := fun e => h (congrArg Prod.fst e)
      rw [if_neg h,if_neg hp]
      by_cases g : s.val=t.val
      · rw [if_pos g]
        exact Matrix.zero_mul _
      · rw [if_neg g]
  complete := by
    change (∑ x : ι × Fin (n+1), p4Q2PZ37AVI_cut n (X.F x.1) x.2.val) = A
    rw [Fintype.sum_prod_type]
    simp_rw [p4Q2PZ37AVI_cut_complete]
    exact X.complete
local notation "All" => p4Q2PZ37AVI_allCuts

def p4Q2PZ37AVI_transport {A : AviMat a} {B : AviMat b} (e : Word a ≃ Word b)
    (hR : ∀ g : G, Matrix.reindexAlgEquiv ℝ ℝ e (R a g) = R b g)
    (hA : Matrix.reindexAlgEquiv ℝ ℝ e A = B) (X : Res a ι A) : Res b ι B where
  F := fun i => Matrix.reindexAlgEquiv ℝ ℝ e (X.F i)
  inter := by
    intro i g
    have h := congrArg (fun M : AviMat a => Matrix.reindexAlgEquiv ℝ ℝ e M) (X.inter i g)
    simpa only [map_mul,hR] using h
  symm := by
    intro i
    have h := X.symm i
    ext x y
    exact congrArg (fun M : AviMat a => M (e.symm x) (e.symm y)) h
  mul := by
    intro i j
    rw [← map_mul,X.mul]
    by_cases h : i=j <;> simp [h]
  complete := by
    rw [← map_sum,X.complete,hA]

def p4Q2PZ37AVI_assocLeft (d e f : ℕ) (A : AviMat d) (B : AviMat e) (C : AviMat f)
    (X : Res (d+(e+f)) ι (K d (e+f) A (K e f B C))) :
    Res (d+e+f) ι (K (d+e) f (K d e A B) C) :=
  p4Q2PZ37AVI_transport (As d e f).symm (p4Q2PZ37AVG_assoc_rep d e f)
    (p4Q2PZ37AVG_assoc_kron d e f A B C) X
local notation "AL" => p4Q2PZ37AVI_assocLeft

def p4Q2PZ37AVI_assocRight (d e f : ℕ) (A : AviMat d) (B : AviMat e) (C : AviMat f)
    (X : Res (d+e+f) ι (K (d+e) f (K d e A B) C)) :
    Res (d+(e+f)) ι (K d (e+f) A (K e f B C)) := by
  refine p4Q2PZ37AVI_transport (As d e f) ?_ ?_ X
  · intro g
    have h := congrArg (AM d e f).symm (p4Q2PZ37AVG_assoc_rep d e f g)
    rw [AlgEquiv.symm_apply_apply] at h
    symm at h
    simpa only [p4Q2PZ37AVG_assocMatrix,Matrix.reindexAlgEquiv_symm,Equiv.symm_symm] using h
  · have h := congrArg (AM d e f).symm (p4Q2PZ37AVG_assoc_kron d e f A B C)
    rw [AlgEquiv.symm_apply_apply] at h
    symm at h
    simpa only [p4Q2PZ37AVG_assocMatrix,Matrix.reindexAlgEquiv_symm,Equiv.symm_symm] using h
local notation "AR" => p4Q2PZ37AVI_assocRight

def p4Q2PZ37AVI_haar {A : AviMat n} (X : Res n ι A) (q s : ℕ) :
    Res (n+q) ι (J n q s A) where
  F := fun i => J n q s (X.F i)
  inter := by
    intro i
    unfold p4Q2PZ37AVH_project
    exact p4Q2PZ37AUM_inter_comp _ _ _ _ _
      (p4Q2PZ37AVI_kron_inter n q _ _ (X.inter i) (p4Q2PZ37AUS_channel_inter q s))
      (p4Q2PZ37AUS_channel_inter (n+q) 0)
  symm := fun i => p4Q2PZ37AVH_project_symmetric n q s _ (X.inter i) (X.symm i)
  mul := by
    intro i j
    rw [p4Q2PZ37AVH_project_mul n q s _ _ (X.inter j),X.mul]
    by_cases h : i=j <;> simp [h,p4Q2PZ37AVH_project_zero]
  complete := by
    simp only [p4Q2PZ37AVH_project,← Matrix.sum_mul,
      ← p4Q2PZ37AVI_kron_sum_left,X.complete]
end Resolution

local notation "Ten" => p4Q2PZ37AVI_tensor
local notation "Root" => p4Q2PZ37AVI_fixedCut
local notation "All" => p4Q2PZ37AVI_allCuts
local notation "AL" => p4Q2PZ37AVI_assocLeft
local notation "AR" => p4Q2PZ37AVI_assocRight

def p4Q2PZ37AVI_pair (a b j k : ℕ) := All (Ten (Leaf a j) (Leaf b k))
local notation "Pair" => p4Q2PZ37AVI_pair

def p4Q2PZ37AVI_tripleL (a b c j k l : ℕ) := All (Ten (Pair a b j k) (Leaf c l))
def p4Q2PZ37AVI_tripleR (a b c j k l : ℕ) := All (Ten (Leaf a j) (Pair b c k l))
local notation "TL" => p4Q2PZ37AVI_tripleL
local notation "TR" => p4Q2PZ37AVI_tripleR

section Four
variable (a b c d j k l m s : ℕ)
local notation "A" => (P a j)
local notation "B" => (P b k)
local notation "C" => (P c l)
local notation "D" => (P d m)
local notation "AB" => (K a b A B)
local notation "CD" => (K c d C D)

-- All five results are resolutions on the same left-associated word carrier.
def p4Q2PZ37AVI_tree1 := Root (Ten (TL a b c j k l) (Leaf d m)) s
def p4Q2PZ37AVI_tree2 := Root (AL (a+b) c d AB C D (Ten (Pair a b j k) (Pair c d l m))) s
def p4Q2PZ37AVI_tree3 := Root (AL (a+b) c d AB C D
  (AL a b (c+d) A B CD (Ten (Leaf a j) (TR b c d k l m)))) s
def p4Q2PZ37AVI_tree4 := Root (AL (a+b) c d AB C D
  (AL a b (c+d) A B CD (Ten (Leaf a j) (AR b c d B C D (TL b c d k l m))))) s
def p4Q2PZ37AVI_tree5 := Root (Ten (AL a b c A B C (TR a b c j k l)) (Leaf d m)) s

def p4Q2PZ37AVI_total : AviMat (a+b+c+d) :=
  p4Q2PZ37AVI_cut (a+b+c+d) (K (a+b+c) d (K (a+b) c AB C) D) s
end Four

section Frames
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {A : AviMat n}
  (X : Res n ι A)

def p4Q2PZ37AVI_frame : Matrix (Word n) (Sigma (fun i : ι => Idx (X.F i))) ℝ :=
  fun w x => U (X.F x.1) w x.2
local notation "UF" => p4Q2PZ37AVI_frame

private theorem avi_idem (i : ι) : X.F i*X.F i=X.F i := by
  rw [X.mul,if_pos rfl]

theorem p4Q2PZ37AVI_frame_gram : (UF X).transpose*UF X=1 := by
  ext a b
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  by_cases h : i=j
  · subst j
    have he : ((U (X.F i)).transpose*U (X.F i)) u v =
        (1 : Matrix (Idx (X.F i)) (Idx (X.F i)) ℝ) u v :=
      congrArg (fun M : Matrix (Idx (X.F i)) (Idx (X.F i)) ℝ => M u v)
        (p4Q2PZ37AVD_frame_gram (X.F i))
    change ((U (X.F i)).transpose*U (X.F i)) u v =
      (1 : Matrix (Sigma (fun k : ι => Idx (X.F k))) (Sigma (fun k : ι => Idx (X.F k))) ℝ) ⟨i,u⟩ ⟨i,v⟩
    rw [he,Matrix.one_apply,Matrix.one_apply]
    by_cases huv : u=v
    · subst v; simp
    · have hinj : Function.Injective
          (fun t : Idx (X.F i) => (⟨i,t⟩ : Sigma (fun k : ι => Idx (X.F k)))) :=
        @sigma_mk_injective ι (fun k : ι => Idx (X.F k)) i
      have hn : (⟨i,u⟩ : Sigma (fun k : ι => Idx (X.F k))) ≠ ⟨i,v⟩ :=
        fun e => huv (hinj e)
      rw [if_neg huv,if_neg hn]
  · have hz : X.F i*X.F j=0 := by rw [X.mul,if_neg h]
    have he : ((U (X.F i)).transpose*U (X.F j)) u v =
        (0 : Matrix (Idx (X.F i)) (Idx (X.F j)) ℝ) u v :=
      congrArg (fun M : Matrix (Idx (X.F i)) (Idx (X.F j)) ℝ => M u v)
        (p4Q2PZ37AVH_frame_cross_zero _ _ (X.symm i) (avi_idem X i)
          (X.symm j) (avi_idem X j) hz)
    change ((U (X.F i)).transpose*U (X.F j)) u v =
      (1 : Matrix (Sigma (fun k : ι => Idx (X.F k))) (Sigma (fun k : ι => Idx (X.F k))) ℝ) ⟨i,u⟩ ⟨j,v⟩
    rw [he,Matrix.zero_apply,Matrix.one_apply]
    have hn : (⟨i,u⟩ : Sigma (fun k : ι => Idx (X.F k))) ≠ ⟨j,v⟩ :=
      fun e => h (congrArg Sigma.fst e)
    rw [if_neg hn]

theorem p4Q2PZ37AVI_frame_project : UF X*(UF X).transpose=A := by
  ext i j
  change (∑ x : Sigma (fun k : ι => Idx (X.F k)), U (X.F x.1) i x.2 * U (X.F x.1) j x.2) = A i j
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ k : ι, X.F k i j := by
      apply Finset.sum_congr rfl
      intro k _
      exact (p4Q2PZ37AVD_entry_resolution (X.F k) (X.symm k) (avi_idem X k) i j).symm
    _ = (∑ k : ι,X.F k) i j := by simp only [Matrix.sum_apply]
    _ = _ := by rw [X.complete]
end Frames

section Coherence

theorem p4Q2PZ37AVI_overlap_comp {n : ℕ} {I1 I2 I3 : Type}
    [Fintype I1] [Fintype I2] [Fintype I3] [DecidableEq I3]
    (U1 : Matrix (Word n) I1 ℝ) (U2 : Matrix (Word n) I2 ℝ)
    (U3 : Matrix (Word n) I3 ℝ)
    (hp : U2*U2.transpose=U3*U3.transpose) (hg : U3.transpose*U3=1) :
    O U1 U2 * O U2 U3 = O U1 U3 := by
  unfold p4Q2PZ37AVH_overlap
  calc
    _ = U1.transpose*(U2*U2.transpose)*U3 := by simp only [Matrix.mul_assoc]
    _ = U1.transpose*(U3*U3.transpose)*U3 := by rw [hp]
    _ = _ := by simp only [Matrix.mul_assoc,hg,Matrix.mul_one]

theorem p4Q2PZ37AVI_overlap_pentagon {n : ℕ} {I1 I2 I3 I4 I5 : Type}
    [Fintype I1] [Fintype I2] [Fintype I3] [Fintype I4] [Fintype I5]
    [DecidableEq I3]
    (U1 : Matrix (Word n) I1 ℝ) (U2 : Matrix (Word n) I2 ℝ)
    (U3 : Matrix (Word n) I3 ℝ) (U4 : Matrix (Word n) I4 ℝ)
    (U5 : Matrix (Word n) I5 ℝ)
    (h2 : U2*U2.transpose=U3*U3.transpose)
    (h4 : U4*U4.transpose=U3*U3.transpose)
    (h5 : U5*U5.transpose=U3*U3.transpose) (h3 : U3.transpose*U3=1) :
    O U1 U2*O U2 U3 = O U1 U5*O U5 U4*O U4 U3 := by
  rw [p4Q2PZ37AVI_overlap_comp U1 U2 U3 h2 h3,Matrix.mul_assoc,
    p4Q2PZ37AVI_overlap_comp U5 U4 U3 h4 h3,
    p4Q2PZ37AVI_overlap_comp U1 U5 U3 h5 h3]
end Coherence

/-- The genuine five Haar-supported resolutions give a common-space pentagon.
The index types keep every intermediate label and multiplicity. -/
theorem p4Q2PZ37AVI_genuine_pentagon (a b c d q j k l m s : ℕ) :
    let X₁ := p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree1 a b c d j k l m s) q s
    let X₂ := p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree2 a b c d j k l m s) q s
    let X₃ := p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree3 a b c d j k l m s) q s
    let X₄ := p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree4 a b c d j k l m s) q s
    let X₅ := p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree5 a b c d j k l m s) q s
    O (p4Q2PZ37AVI_frame X₁) (p4Q2PZ37AVI_frame X₂) *
      O (p4Q2PZ37AVI_frame X₂) (p4Q2PZ37AVI_frame X₃) =
    O (p4Q2PZ37AVI_frame X₁) (p4Q2PZ37AVI_frame X₅) *
      O (p4Q2PZ37AVI_frame X₅) (p4Q2PZ37AVI_frame X₄) *
      O (p4Q2PZ37AVI_frame X₄) (p4Q2PZ37AVI_frame X₃) := by
  dsimp only
  apply p4Q2PZ37AVI_overlap_pentagon
  · rw [p4Q2PZ37AVI_frame_project,p4Q2PZ37AVI_frame_project]
  · rw [p4Q2PZ37AVI_frame_project,p4Q2PZ37AVI_frame_project]
  · rw [p4Q2PZ37AVI_frame_project,p4Q2PZ37AVI_frame_project]
  · exact p4Q2PZ37AVI_frame_gram _

section Sewing
variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq κ] {V : Type} [AddCommMonoid V] [Module ℝ V]

/-- Reconstruction survives any actual linear context map. No assumption of
independence of the resulting sewn generators is required. -/
theorem p4Q2PZ37AVI_context_column (L : Matrix (Word n) ι ℝ) (M : Matrix (Word n) κ ℝ)
    (h : L*L.transpose=M*M.transpose) (hg : M.transpose*M=1)
    (T : (Word n → ℝ) →ₗ[ℝ] V) (j : κ) :
    T (fun w => M w j) = ∑ i : ι, O L M i j • T (fun w => L w i) := by
  have hc : (fun w => M w j) = ∑ i : ι, O L M i j • (fun w => L w i) := by
    funext w
    have he := congrArg (fun B : Matrix (Word n) κ ℝ => B w j)
      (p4Q2PZ37AVH_overlap_reconstruct L M h hg)
    simpa only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using he.symm
  rw [hc,map_sum]
  simp only [map_smul]
end Sewing

def p4Q2PZ37AVI_sewLinear (d e f p q : ℕ) (B : Matrix (Word (p+f)) (Word q) ℝ) :
    Matrix (Word (d+e)) (Word p) ℝ →ₗ[ℝ] Matrix (Word (d+e+f)) (Word q) ℝ where
  toFun := fun A => p4Q2PZ37AVE_sew d e f p q A B
  map_add' := fun A A' => p4Q2PZ37AVF_sew_add_left d e f p q A A' B
  map_smul' := fun r A => p4Q2PZ37AVF_sew_smul_left d e f p q r A B

/-- The AVH local recoupling coefficients reconstruct the actual external
sewing products. This is a generator-level bridge, not yet a global
orthonormal edge-factorization theorem. -/
theorem p4Q2PZ37AVI_local_sew_reconstruct (d e f q j k l s t v : ℕ)
    (B : Matrix (Word (q+t)) (Word v) ℝ)
    (i : Sigma (fun m : Fin (e+f+1) =>
      Idx (J (d+e+f) q s (p4Q2PZ37AVG_rightProject d e f j k m.val l s)))) :
    let L := p4Q2PZ37AVH_leftFrame d e f q j k l s
    let M := p4Q2PZ37AVH_rightFrame d e f q j k l s
    let T := (p4Q2PZ37AVI_sewLinear (d+e) f t q v B).comp
      (p4Q2PZ37AVC_flat (d+e+f) q).symm.toLinearMap
    T (fun w => M w i) =
      ∑ a, p4Q2PZ37AVH_recoupling d e f q j k l s a i • T (fun w => L w a) := by
  exact p4Q2PZ37AVI_context_column _ _
    (p4Q2PZ37AVH_left_right_project d e f q j k l s)
    (p4Q2PZ37AVH_right_gram d e f q j k l s) _ i

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_liftLeft
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_liftRight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_liftLeft_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_liftRight_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_word_pentagon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_kron_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_kron_sum_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_kron_sum_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_cut_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_cut_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_cut_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_cut_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_Resolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_leaf
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_tensor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_fixedCut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_allCuts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_assocLeft
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_assocRight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_tripleL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_tripleR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_tree1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_tree2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_tree3
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_tree4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_tree5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_frame_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_frame_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_overlap_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_overlap_pentagon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_genuine_pentagon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_context_column
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_sewLinear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVI_local_sew_reconstruct
