import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineFusionPathGramResidualV5_PZ37AVF
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic

/-! AVG R3A: compare the two actual fusion trees on the same original
tensor word carrier. The right tree is obtained by transporting the
certified left construction for (e,f,d), including the explicit block
swap at the upper vertex. No irreducible CG classification or
independence of the composed products is assumed. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 1000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUS_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "S" => p4Q2PZ37AVB_append
local notation "K" => p4Q2PZ37AVB_kron
local notation "Q" => p4Q2PZ37AVB_fusionProject
local notation "LQ" => p4Q2PZ37AVE_leftProject
local notation "TQ" => p4Q2PZ37AVE_totalProject
local notation "Gen" => p4Q2PZ37AVF_generated
private abbrev AVGMat (a b : ℕ) := Matrix (Word a) (Word b) ℝ

theorem p4Q2PZ37AVG_kron_entry (a b : ℕ) (A : AVGMat a a) (B : AVGMat b b)
    (i j : Word (a+b)) :
    K a b A B i j =
      A ((S a b).symm i).1 ((S a b).symm j).1 *
      B ((S a b).symm i).2 ((S a b).symm j).2 := rfl

/-- Actual regrouping of the concatenated tensor words, not a new carrier. -/
def p4Q2PZ37AVG_leftSplit (d e f : ℕ) : (Word d × Word e) × Word f ≃ Word (d+e+f) :=
  (Equiv.prodCongr (S d e) (Equiv.refl (Word f))).trans (S (d+e) f)

def p4Q2PZ37AVG_rightSplit (d e f : ℕ) : Word d × Word e × Word f ≃ Word (d+(e+f)) :=
  (Equiv.prodCongr (Equiv.refl (Word d)) (S e f)).trans (S d (e+f))

def p4Q2PZ37AVG_assoc (d e f : ℕ) : Word (d+e+f) ≃ Word (d+(e+f)) :=
  (p4Q2PZ37AVG_leftSplit d e f).symm.trans
    ((Equiv.prodAssoc (Word d) (Word e) (Word f)).trans (p4Q2PZ37AVG_rightSplit d e f))
local notation "Assoc" => p4Q2PZ37AVG_assoc

theorem p4Q2PZ37AVG_assoc_append (d e f : ℕ) (i : Word d) (j : Word e) (k : Word f) :
    Assoc d e f (S (d+e) f (S d e (i,j),k)) = S d (e+f) (i,S e f (j,k)) := by
  change Assoc d e f (p4Q2PZ37AVG_leftSplit d e f ((i,j),k)) =
    p4Q2PZ37AVG_rightSplit d e f (i,j,k)
  change ((Equiv.prodAssoc (Word d) (Word e) (Word f)).trans
    (p4Q2PZ37AVG_rightSplit d e f))
      ((p4Q2PZ37AVG_leftSplit d e f).symm
        (p4Q2PZ37AVG_leftSplit d e f ((i,j),k))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def p4Q2PZ37AVG_assocMatrix (d e f : ℕ) :
    AVGMat (d+(e+f)) (d+(e+f)) ≃ₐ[ℝ] AVGMat (d+e+f) (d+e+f) :=
  Matrix.reindexAlgEquiv ℝ ℝ (Assoc d e f).symm
local notation "AM" => p4Q2PZ37AVG_assocMatrix

theorem p4Q2PZ37AVG_assoc_kron (d e f : ℕ)
    (A : AVGMat d d) (B : AVGMat e e) (C : AVGMat f f) :
    AM d e f (K d (e+f) A (K e f B C)) = K (d+e) f (K d e A B) C := by
  ext i j
  obtain ⟨⟨u,w⟩,rfl⟩ := (S (d+e) f).surjective i
  obtain ⟨⟨v,x⟩,rfl⟩ := (S d e).surjective u
  obtain ⟨⟨u',w'⟩,rfl⟩ := (S (d+e) f).surjective j
  obtain ⟨⟨v',x'⟩,rfl⟩ := (S d e).surjective u'
  change K d (e+f) A (K e f B C)
      (Assoc d e f (S (d+e) f (S d e (v,x),w)))
      (Assoc d e f (S (d+e) f (S d e (v',x'),w'))) = _
  rw [p4Q2PZ37AVG_assoc_append,p4Q2PZ37AVG_assoc_append]
  rw [p4Q2PZ37AVG_kron_entry d (e+f) A (K e f B C),
    p4Q2PZ37AVG_kron_entry (d+e) f (K d e A B) C]
  simp only [Equiv.symm_apply_apply]
  rw [p4Q2PZ37AVG_kron_entry e f B C,p4Q2PZ37AVG_kron_entry d e A B]
  simp only [Equiv.symm_apply_apply,mul_assoc]

theorem p4Q2PZ37AVG_assoc_rep (d e f : ℕ) (g : G) :
    AM d e f (R (d+(e+f)) g) = R (d+e+f) g := by
  calc
    _ = AM d e f (K d (e+f) (R d g) (K e f (R e g) (R f g))) :=
      congrArg (fun M : AVGMat (d+(e+f)) (d+(e+f)) => AM d e f M)
        ((p4Q2PZ37AVB_tensor_append d (e+f) g).trans
          (congrArg (fun M : AVGMat (e+f) (e+f) => K d (e+f) (R d g) M)
            (p4Q2PZ37AVB_tensor_append e f g)))
    _ = K (d+e) f (K d e (R d g) (R e g)) (R f g) :=
      p4Q2PZ37AVG_assoc_kron d e f _ _ _
    _ = _ := ((p4Q2PZ37AVB_tensor_append (d+e) f g).trans
      (congrArg (fun M : AVGMat (d+e) (d+e) => K (d+e) f M (R f g))
        (p4Q2PZ37AVB_tensor_append d e g))).symm

/-- The cyclic left tree on (e,f,d) is the right tree on (d,e,f)
after this explicit top block swap and the ordinary associator. -/
def p4Q2PZ37AVG_cycle (d e f : ℕ) : Word (d+e+f) ≃ Word (e+f+d) :=
  (Assoc d e f).trans ((S d (e+f)).symm.trans
    ((Equiv.prodComm (Word d) (Word (e+f))).trans (S (e+f) d)))
local notation "Cy" => p4Q2PZ37AVG_cycle

def p4Q2PZ37AVG_cycleMatrix (d e f : ℕ) :
    AVGMat (e+f+d) (e+f+d) ≃ₐ[ℝ] AVGMat (d+e+f) (d+e+f) :=
  Matrix.reindexAlgEquiv ℝ ℝ (Cy d e f).symm
local notation "CM" => p4Q2PZ37AVG_cycleMatrix

theorem p4Q2PZ37AVG_cycle_append (d e f : ℕ) (i : Word (d+e+f)) :
    Cy d e f i = S (e+f) d
      (((S d (e+f)).symm (Assoc d e f i)).2,((S d (e+f)).symm (Assoc d e f i)).1) := rfl

theorem p4Q2PZ37AVG_cycle_kron (d e f : ℕ) (A : AVGMat d d) (B : AVGMat (e+f) (e+f)) :
    CM d e f (K (e+f) d B A) = AM d e f (K d (e+f) A B) := by
  ext i j
  change K (e+f) d B A (Cy d e f i) (Cy d e f j) =
    K d (e+f) A B (Assoc d e f i) (Assoc d e f j)
  simp only [p4Q2PZ37AVG_cycle_append,p4Q2PZ37AVG_kron_entry,Equiv.symm_apply_apply]
  exact mul_comm _ _

theorem p4Q2PZ37AVG_cycle_rep (d e f : ℕ) (g : G) :
    CM d e f (R (e+f+d) g) = R (d+e+f) g := by
  calc
    _ = CM d e f (K (e+f) d (R (e+f) g) (R d g)) :=
      congrArg (fun M : AVGMat (e+f+d) (e+f+d) => CM d e f M)
        (p4Q2PZ37AVB_tensor_append (e+f) d g)
    _ = AM d e f (K d (e+f) (R d g) (R (e+f) g)) := p4Q2PZ37AVG_cycle_kron d e f _ _
    _ = _ := (congrArg (fun M : AVGMat (d+(e+f)) (d+(e+f)) => AM d e f M)
      (p4Q2PZ37AVB_tensor_append d (e+f) g).symm).trans
        (p4Q2PZ37AVG_assoc_rep d e f g)

theorem p4Q2PZ37AVG_cycle_channel (d e f s : ℕ) :
    CM d e f (P (e+f+d) s) = P (d+e+f) s := by
  ext i j
  change P (e+f+d) s (Cy d e f i) (Cy d e f j) = P (d+e+f) s i j
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUO_average
  apply integral_congr_ae
  apply ae_of_all
  intro g
  exact congrArg (fun z : ℝ => p4Q2PZ37AUS_weight s g * z)
    (congrArg (fun M : AVGMat (d+e+f) (d+e+f) => M i j)
      (p4Q2PZ37AVG_cycle_rep d e f g))

theorem p4Q2PZ37AVG_cycle_transpose (d e f : ℕ) (A : AVGMat (e+f+d) (e+f+d)) :
    CM d e f A.transpose = (CM d e f A).transpose := by
  ext i j
  rfl

theorem p4Q2PZ37AVG_cycle_total (d e f j k l s : ℕ) :
    CM d e f (TQ e f d k l j s) = TQ d e f j k l s := by
  unfold p4Q2PZ37AVE_totalProject p4Q2PZ37AVE_tripleInput p4Q2PZ37AVB_input
  rw [map_mul,p4Q2PZ37AVG_cycle_channel,p4Q2PZ37AVG_cycle_kron,p4Q2PZ37AVG_assoc_kron]

/-- True right intermediate channel, transported to the common carrier. -/
def p4Q2PZ37AVG_rightProject (d e f j k n l s : ℕ) : AVGMat (d+e+f) (d+e+f) :=
  CM d e f (LQ e f d k l n j s)
local notation "RQ" => p4Q2PZ37AVG_rightProject

theorem p4Q2PZ37AVG_right_formula (d e f j k n l s : ℕ) :
    RQ d e f j k n l s =
      AM d e f (K d (e+f) (P d j) (Q e f k l n)) * P (d+e+f) s := by
  unfold p4Q2PZ37AVG_rightProject p4Q2PZ37AVE_leftProject p4Q2PZ37AVE_leftInput
  rw [map_mul,p4Q2PZ37AVG_cycle_kron,p4Q2PZ37AVG_cycle_channel]

theorem p4Q2PZ37AVG_right_inter (d e f j k n l s : ℕ) :
    IT (d+e+f) (d+e+f) (RQ d e f j k n l s) := by
  intro g
  have h := congrArg (fun M : AVGMat (e+f+d) (e+f+d) => CM d e f M)
    (p4Q2PZ37AVE_leftProject_inter e f d k l n j s g)
  simpa only [map_mul,p4Q2PZ37AVG_cycle_rep,p4Q2PZ37AVG_rightProject] using h

theorem p4Q2PZ37AVG_right_symmetric (d e f j k n l s : ℕ) :
    (RQ d e f j k n l s).transpose = RQ d e f j k n l s := by
  unfold p4Q2PZ37AVG_rightProject
  rw [← p4Q2PZ37AVG_cycle_transpose,p4Q2PZ37AVE_leftProject_symmetric]

theorem p4Q2PZ37AVG_right_mul (d e f j k n l s n' s' : ℕ) :
    RQ d e f j k n l s * RQ d e f j k n' l s' =
      if n=n' ∧ s=s' then RQ d e f j k n' l s' else 0 := by
  unfold p4Q2PZ37AVG_rightProject
  rw [← map_mul,p4Q2PZ37AVE_leftProject_mul]
  split_ifs <;> simp

theorem p4Q2PZ37AVG_right_idempotent (d e f j k n l s : ℕ) :
    RQ d e f j k n l s * RQ d e f j k n l s = RQ d e f j k n l s := by
  rw [p4Q2PZ37AVG_right_mul,if_pos ⟨rfl,rfl⟩]

theorem p4Q2PZ37AVG_right_complete (d e f j k l s : ℕ) :
    (∑ n ∈ Finset.range (e+f+1), RQ d e f j k n l s) = TQ d e f j k l s := by
  unfold p4Q2PZ37AVG_rightProject
  rw [← map_sum,p4Q2PZ37AVE_leftProject_complete,p4Q2PZ37AVG_cycle_total]

/-- Rectangular transport is an actual real linear equivalence. -/
def p4Q2PZ37AVG_cycleRows (d e f q : ℕ) :
    AVGMat (e+f+d) q ≃ₗ[ℝ] AVGMat (d+e+f) q :=
  Matrix.reindexLinearEquiv ℝ ℝ (Cy d e f).symm (Equiv.refl (Word q))
local notation "Rows" => p4Q2PZ37AVG_cycleRows

theorem p4Q2PZ37AVG_rows_left_mul (d e f q : ℕ)
    (A : AVGMat (e+f+d) (e+f+d)) (B : AVGMat (e+f+d) q) :
    Rows d e f q (A*B) = CM d e f A * Rows d e f q B :=
  (Matrix.reindexLinearEquiv_mul ℝ ℝ (Cy d e f).symm (Cy d e f).symm
    (Equiv.refl (Word q)) A B).symm

theorem p4Q2PZ37AVG_rows_right_mul (d e f q : ℕ)
    (A : AVGMat (e+f+d) q) (B : AVGMat q q) :
    Rows d e f q (A*B) = Rows d e f q A * B :=
  (Matrix.reindexLinearEquiv_mul ℝ ℝ (Cy d e f).symm (Equiv.refl (Word q))
    (Equiv.refl (Word q)) A B).symm

theorem p4Q2PZ37AVG_rows_inter_iff (d e f q : ℕ) (C : AVGMat (e+f+d) q) :
    IT (d+e+f) q (Rows d e f q C) ↔ IT (e+f+d) q C := by
  constructor
  · intro h g
    apply (Rows d e f q).injective
    rw [p4Q2PZ37AVG_rows_right_mul,p4Q2PZ37AVG_rows_left_mul,p4Q2PZ37AVG_cycle_rep]
    exact h g
  · intro h g
    have he := congrArg (fun M : AVGMat (e+f+d) q => Rows d e f q M) (h g)
    simpa only [p4Q2PZ37AVG_rows_right_mul,p4Q2PZ37AVG_rows_left_mul,p4Q2PZ37AVG_cycle_rep] using he

/-- A common supported intertwiner space for any output channel projector. -/
def p4Q2PZ37AVG_supportedSpace (a q s : ℕ) (A : AVGMat a a) :
    Submodule ℝ (AVGMat a q) where
  carrier := {C | A*C=C ∧ C*P q s=C ∧ IT a q C}
  zero_mem' := ⟨Matrix.mul_zero _,Matrix.zero_mul _,p4Q2PZ37AUM_inter_zero _ _⟩
  add_mem' := by
    intro C D hC hD
    rcases hC with ⟨hC1,hC2,hC3⟩
    rcases hD with ⟨hD1,hD2,hD3⟩
    refine ⟨?_,?_,?_⟩
    · rw [Matrix.mul_add,hC1,hD1]
    · rw [Matrix.add_mul,hC2,hD2]
    · intro g
      rw [Matrix.add_mul,Matrix.mul_add,hC3 g,hD3 g]
  smul_mem' := by
    intro r C hC
    rcases hC with ⟨hC1,hC2,hC3⟩
    refine ⟨?_,?_,?_⟩
    · rw [Matrix.mul_smul,hC1]
    · rw [Matrix.smul_mul,hC2]
    · intro g
      rw [Matrix.smul_mul,Matrix.mul_smul,hC3 g]
local notation "Sp" => p4Q2PZ37AVG_supportedSpace

theorem p4Q2PZ37AVG_supported_mem (a q s : ℕ) (A : AVGMat a a) (C : AVGMat a q) :
    C ∈ Sp a q s A ↔ A*C=C ∧ C*P q s=C ∧ IT a q C := Iff.rfl

theorem p4Q2PZ37AVG_rows_supported_iff (d e f q s : ℕ)
    (A : AVGMat (e+f+d) (e+f+d)) (C : AVGMat (e+f+d) q) :
    Rows d e f q C ∈ Sp (d+e+f) q s (CM d e f A) ↔ C ∈ Sp (e+f+d) q s A := by
  change (CM d e f A * Rows d e f q C = Rows d e f q C ∧
    Rows d e f q C * P q s = Rows d e f q C ∧ IT (d+e+f) q (Rows d e f q C)) ↔
    (A*C=C ∧ C*P q s=C ∧ IT (e+f+d) q C)
  rw [p4Q2PZ37AVG_rows_inter_iff]
  constructor
  · rintro ⟨hA,hP,hI⟩
    refine ⟨?_,?_,hI⟩
    · apply (Rows d e f q).injective
      rw [p4Q2PZ37AVG_rows_left_mul,hA]
    · apply (Rows d e f q).injective
      rw [p4Q2PZ37AVG_rows_right_mul,hP]
  · rintro ⟨hA,hP,hI⟩
    refine ⟨?_,?_,hI⟩
    · rw [← p4Q2PZ37AVG_rows_left_mul,hA]
    · rw [← p4Q2PZ37AVG_rows_right_mul,hP]

theorem p4Q2PZ37AVG_rows_map_space (d e f q s : ℕ)
    (A : AVGMat (e+f+d) (e+f+d)) :
    (Sp (e+f+d) q s A).map (Rows d e f q).toLinearMap =
      Sp (d+e+f) q s (CM d e f A) := by
  ext C
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact (p4Q2PZ37AVG_rows_supported_iff d e f q s A B).mpr hB
  · intro h
    obtain ⟨B,rfl⟩ := (Rows d e f q).surjective C
    exact ⟨B,(p4Q2PZ37AVG_rows_supported_iff d e f q s A B).mp h,rfl⟩

/-- Generic finite resolution of actual supported intertwiner spaces. -/
theorem p4Q2PZ37AVG_supported_resolution (a q s N : ℕ)
    (F : ℕ → AVGMat a a) (A : AVGMat a a)
    (hSum : (∑ n ∈ Finset.range N,F n) = A)
    (hInter : ∀ n, IT a a (F n))
    (hMul : ∀ n m, F n * F m = if n=m then F m else 0) :
    (⨆ n : Fin N, Sp a q s (F n.val)) = Sp a q s A := by
  have hAbs (n : ℕ) (hn : n < N) : A * F n = F n := by
    rw [← hSum,Finset.sum_mul]
    rw [Finset.sum_eq_single n]
    · rw [hMul,if_pos rfl]
    · intro m hm hne
      rw [hMul,if_neg hne]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hn)).elim
  apply le_antisymm
  · refine iSup_le ?_
    intro n C hC
    obtain ⟨hF,hP,hI⟩ := (p4Q2PZ37AVG_supported_mem a q s (F n.val) C).mp hC
    apply (p4Q2PZ37AVG_supported_mem a q s A C).mpr
    refine ⟨?_,hP,hI⟩
    calc
      _ = A * (F n.val * C) := by rw [hF]
      _ = _ := by rw [← Matrix.mul_assoc,hAbs n.val n.isLt,hF]
  · intro C hC
    obtain ⟨hA,hP,hI⟩ := (p4Q2PZ37AVG_supported_mem a q s A C).mp hC
    have he : C = ∑ n ∈ Finset.range N,F n*C := by
      calc
        C = A*C := hA.symm
        _ = (∑ n ∈ Finset.range N,F n)*C :=
          congrArg (fun B : AVGMat a a => B*C) hSum.symm
        _ = _ := Matrix.sum_mul (Finset.range N) F C
    rw [he]
    apply Submodule.sum_mem
    intro n hn
    have hFn : F n*C ∈ Sp a q s (F n) := by
      apply (p4Q2PZ37AVG_supported_mem a q s (F n) _).mpr
      refine ⟨?_,?_,p4Q2PZ37AUM_inter_comp a a q _ _ (hInter n) hI⟩
      · rw [← Matrix.mul_assoc,hMul,if_pos rfl]
      · rw [Matrix.mul_assoc,hP]
    exact (le_iSup (fun m : Fin N => Sp a q s (F m.val)) ⟨n,Finset.mem_range.mp hn⟩) hFn

/-- Left and right generated families retain all selected products and
their dependencies; no orthonormalization of the redundant products. -/
def p4Q2PZ37AVG_leftGenerated (d e f q j k l s : ℕ) : Submodule ℝ (AVGMat (d+e+f) q) :=
  ⨆ m : Fin (d+e+1), Gen d e f (d+e) q j k m.val l s
local notation "LG" => p4Q2PZ37AVG_leftGenerated

def p4Q2PZ37AVG_rightGeneratedChannel (d e f q j k n l s : ℕ) :
    Submodule ℝ (AVGMat (d+e+f) q) :=
  (Gen e f d (e+f) q k l n j s).map (Rows d e f q).toLinearMap
local notation "RGc" => p4Q2PZ37AVG_rightGeneratedChannel

def p4Q2PZ37AVG_rightGenerated (d e f q j k l s : ℕ) : Submodule ℝ (AVGMat (d+e+f) q) :=
  ⨆ n : Fin (e+f+1), RGc d e f q j k n.val l s
local notation "RG" => p4Q2PZ37AVG_rightGenerated

def p4Q2PZ37AVG_totalSpace (d e f q j k l s : ℕ) : Submodule ℝ (AVGMat (d+e+f) q) :=
  Sp (d+e+f) q s (TQ d e f j k l s)
local notation "Total" => p4Q2PZ37AVG_totalSpace

theorem p4Q2PZ37AVG_left_channel_complete (d e f q j k m l s : ℕ) :
    Gen d e f (d+e) q j k m l s = Sp (d+e+f) q s (LQ d e f j k m l s) :=
  p4Q2PZ37AVF_canonical_complete d e f q j k m l s

theorem p4Q2PZ37AVG_right_channel_complete (d e f q j k n l s : ℕ) :
    RGc d e f q j k n l s = Sp (d+e+f) q s (RQ d e f j k n l s) := by
  unfold p4Q2PZ37AVG_rightGeneratedChannel p4Q2PZ37AVG_rightProject
  rw [p4Q2PZ37AVG_left_channel_complete,p4Q2PZ37AVG_rows_map_space]

theorem p4Q2PZ37AVG_left_generated_complete (d e f q j k l s : ℕ) :
    LG d e f q j k l s = Total d e f q j k l s := by
  have hFamily :
      (fun m : Fin (d+e+1) => Gen d e f (d+e) q j k m.val l s) =
      (fun m : Fin (d+e+1) => Sp (d+e+f) q s (LQ d e f j k m.val l s)) :=
    funext (fun m => p4Q2PZ37AVG_left_channel_complete d e f q j k m.val l s)
  have hMul (n m : ℕ) :
      LQ d e f j k n l s * LQ d e f j k m l s =
        if n=m then LQ d e f j k m l s else 0 := by
    simpa only [eq_self,and_true] using p4Q2PZ37AVE_leftProject_mul d e f j k n l s m s
  calc
    LG d e f q j k l s = (⨆ m : Fin (d+e+1), Sp (d+e+f) q s (LQ d e f j k m.val l s)) :=
      congrArg (fun H : Fin (d+e+1) → Submodule ℝ (AVGMat (d+e+f) q) => ⨆ m, H m) hFamily
    _ = Total d e f q j k l s :=
      p4Q2PZ37AVG_supported_resolution (d+e+f) q s (d+e+1)
        (fun n : ℕ => LQ d e f j k n l s) (TQ d e f j k l s)
        (p4Q2PZ37AVE_leftProject_complete d e f j k l s)
        (fun n => p4Q2PZ37AVE_leftProject_inter d e f j k n l s) hMul

theorem p4Q2PZ37AVG_right_generated_complete (d e f q j k l s : ℕ) :
    RG d e f q j k l s = Total d e f q j k l s := by
  have hFamily :
      (fun n : Fin (e+f+1) => RGc d e f q j k n.val l s) =
      (fun n : Fin (e+f+1) => Sp (d+e+f) q s (RQ d e f j k n.val l s)) :=
    funext (fun n => p4Q2PZ37AVG_right_channel_complete d e f q j k n.val l s)
  have hMul (n m : ℕ) :
      RQ d e f j k n l s * RQ d e f j k m l s =
        if n=m then RQ d e f j k m l s else 0 := by
    simpa only [eq_self,and_true] using p4Q2PZ37AVG_right_mul d e f j k n l s m s
  calc
    RG d e f q j k l s = (⨆ n : Fin (e+f+1), Sp (d+e+f) q s (RQ d e f j k n.val l s)) :=
      congrArg (fun H : Fin (e+f+1) → Submodule ℝ (AVGMat (d+e+f) q) => ⨆ n, H n) hFamily
    _ = Total d e f q j k l s :=
      p4Q2PZ37AVG_supported_resolution (d+e+f) q s (e+f+1)
        (fun n : ℕ => RQ d e f j k n l s) (TQ d e f j k l s)
        (p4Q2PZ37AVG_right_complete d e f j k l s)
        (fun n => p4Q2PZ37AVG_right_inter d e f j k n l s) hMul

theorem p4Q2PZ37AVG_left_right_generated_eq (d e f q j k l s : ℕ) :
    LG d e f q j k l s = RG d e f q j k l s :=
  (p4Q2PZ37AVG_left_generated_complete d e f q j k l s).trans
    (p4Q2PZ37AVG_right_generated_complete d e f q j k l s).symm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_kron_entry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_leftSplit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rightSplit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_assoc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_assoc_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_assocMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_assoc_kron
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_assoc_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_cycle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_cycleMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_cycle_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_cycle_kron
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_cycle_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_cycle_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_cycle_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_cycle_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rightProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_right_formula
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_right_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_right_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_right_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_right_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_right_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_cycleRows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rows_left_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rows_right_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rows_inter_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_supportedSpace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_supported_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rows_supported_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rows_map_space
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_supported_resolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_leftGenerated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rightGeneratedChannel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rightGenerated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_totalSpace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_left_channel_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_right_channel_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_left_generated_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_right_generated_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_left_right_generated_eq
