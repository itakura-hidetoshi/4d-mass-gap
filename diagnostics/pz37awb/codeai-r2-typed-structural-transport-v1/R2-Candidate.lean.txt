import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineArbitrarySubtreePentagonV5_PZ37AWA
import Mathlib.Tactic

/-! Structural rotation paths on arbitrary original SU(2) fusion trees.
The word equivalences are the actual append associator and its lifts.
Ordered leaves, degree and the input projector are preserved by every
step. Endpoint-aligned genuine Haar overlaps are then composed along
a typed path, with no assumed common-projector hypothesis.
Identification with every independently prescribed local F-block lift
is a further task; the reconstruction criterion is recorded explicitly. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "FT" => p4Q2PZ37AVW_Tree
local notation "Deg" => p4Q2PZ37AVW_degree
local notation "Inp" => p4Q2PZ37AVW_input
local notation "Leaves" => p4Q2PZ37AVW_leaves
local notation "Ix" => p4Q2PZ37AVW_Index
local notation "K" => p4Q2PZ37AVB_kron
local notation "S" => p4Q2PZ37AVB_append
local notation "As" => p4Q2PZ37AVG_assoc
local notation "LL" => p4Q2PZ37AVI_liftLeft
local notation "LR" => p4Q2PZ37AVI_liftRight
local notation "Frame" => p4Q2PZ37AVY_frame
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "JH" => p4Q2PZ37AVH_project
local notation "Cut" => p4Q2PZ37AVY_cut
local notation "Gen" => p4Q2PZ37AVY_generated
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "O" => p4Q2PZ37AVH_overlap
local notation "Ctx" => p4Q2PZ37AVX_Context
local notation "FM" => p4Q2PZ37AVK_familyMatrix
local notation "Lift" => p4Q2PZ37AVK_lift
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
attribute [local instance 10] Classical.decEq
private abbrev AwbMat (a b : ℕ) := Matrix (Word a) (Word b) ℝ

def p4Q2PZ37AWB_wordCast {a b : ℕ} (h : a=b) : Word a ≃ Word b := by
  cases h
  exact Equiv.refl _

local notation "WC" => p4Q2PZ37AWB_wordCast

theorem p4Q2PZ37AWB_wordCast_apply {a b : ℕ} (h : a=b) (w : Word a) :
    WC h w = w ∘ Fin.cast h.symm := by
  cases h
  rfl

theorem p4Q2PZ37AWB_wordCast_refl (a : ℕ) : WC (rfl : a=a) = Equiv.refl (Word a) := by
  rfl

theorem p4Q2PZ37AWB_wordCast_symm {a b : ℕ} (h : a=b) : (WC h).symm = WC h.symm := by
  cases h
  rfl

theorem p4Q2PZ37AWB_wordCast_trans {a b c : ℕ} (h : a=b) (k : b=c) :
    (WC h).trans (WC k) = WC (h.trans k) := by
  cases h
  cases k
  rfl

theorem p4Q2PZ37AWB_assoc_cast (a b c : ℕ) : As a b c = WC (Nat.add_assoc a b c) := by
  apply Equiv.ext
  intro w
  obtain ⟨⟨u,z⟩,rfl⟩ := (S (a+b) c).surjective w
  obtain ⟨⟨x,y⟩,rfl⟩ := (S a b).surjective u
  rw [p4Q2PZ37AVG_assoc_append,p4Q2PZ37AWB_wordCast_apply]
  change Fin.append x (Fin.append y z) =
    Fin.append (Fin.append x y) z ∘ Fin.cast (Nat.add_assoc a b c).symm
  funext i
  have he := congrFun (Fin.append_assoc x y z) (Fin.cast (Nat.add_assoc a b c).symm i)
  have hc : Fin.cast (Nat.add_assoc a b c) (Fin.cast (Nat.add_assoc a b c).symm i) = i := Fin.ext rfl
  change Fin.append (Fin.append x y) z (Fin.cast (Nat.add_assoc a b c).symm i) =
    Fin.append x (Fin.append y z) (Fin.cast (Nat.add_assoc a b c) (Fin.cast (Nat.add_assoc a b c).symm i)) at he
  rw [hc] at he
  exact he.symm

theorem p4Q2PZ37AWB_liftLeft_cast {a b : ℕ} (c : ℕ) (h : a=b) :
    LL c (WC h) = WC (congrArg (fun n : ℕ => n+c) h) := by
  cases h
  apply Equiv.ext
  intro w
  obtain ⟨⟨x,y⟩,rfl⟩ := (S a c).surjective w
  exact p4Q2PZ37AVI_liftLeft_append c (Equiv.refl (Word a)) x y

theorem p4Q2PZ37AWB_liftRight_cast (c : ℕ) {a b : ℕ} (h : a=b) :
    LR c (WC h) = WC (congrArg (fun n : ℕ => c+n) h) := by
  cases h
  apply Equiv.ext
  intro w
  obtain ⟨⟨x,y⟩,rfl⟩ := (S c a).surjective w
  exact p4Q2PZ37AVI_liftRight_append c (Equiv.refl (Word a)) x y

def p4Q2PZ37AWB_squareCast {a b : ℕ} (h : a=b) (A : AwbMat a a) : AwbMat b b := by
  cases h
  exact A

local notation "SC" => p4Q2PZ37AWB_squareCast

theorem p4Q2PZ37AWB_squareCast_reindex {a b : ℕ} (h : a=b) (A : AwbMat a a) :
    SC h A = Matrix.reindexAlgEquiv ℝ ℝ (WC h) A := by
  cases h
  ext i j
  rfl

theorem p4Q2PZ37AWB_squareCast_refl (a : ℕ) (A : AwbMat a a) : SC (rfl : a=a) A = A := by
  rfl

theorem p4Q2PZ37AWB_squareCast_trans {a b c : ℕ} (h : a=b) (k : b=c) (A : AwbMat a a) :
    SC k (SC h A) = SC (h.trans k) A := by
  cases h
  cases k
  rfl

theorem p4Q2PZ37AWB_squareCast_reverse {a b : ℕ} (h : a=b) (A : AwbMat a a) (B : AwbMat b b) :
    SC h A = B ↔ SC h.symm B = A := by
  cases h
  exact eq_comm

theorem p4Q2PZ37AWB_squareCast_kron_left {a b : ℕ} (c : ℕ) (h : a=b)
    (A : AwbMat a a) (B : AwbMat c c) :
    SC (congrArg (fun n : ℕ => n+c) h) (K a c A B) = K b c (SC h A) B := by
  cases h
  rfl

theorem p4Q2PZ37AWB_squareCast_kron_right (c : ℕ) {a b : ℕ} (h : a=b)
    (A : AwbMat c c) (B : AwbMat a a) :
    SC (congrArg (fun n : ℕ => c+n) h) (K c a A B) = K c b A (SC h B) := by
  cases h
  rfl

theorem p4Q2PZ37AWB_squareCast_assoc (a b c : ℕ) (A : AwbMat a a) (B : AwbMat b b) (C : AwbMat c c) :
    SC (Nat.add_assoc a b c) (K (a+b) c (K a b A B) C) =
      K a (b+c) A (K b c B C) := by
  apply (p4Q2PZ37AWB_squareCast_reverse (Nat.add_assoc a b c)
    (K (a+b) c (K a b A B) C) (K a (b+c) A (K b c B C))).mpr
  have he : WC (Nat.add_assoc a b c).symm = (As a b c).symm :=
    (p4Q2PZ37AWB_wordCast_symm (Nat.add_assoc a b c)).symm.trans
      (congrArg (fun e : Word (a+b+c) ≃ Word (a+(b+c)) => e.symm)
        (p4Q2PZ37AWB_assoc_cast a b c).symm)
  calc
    _ = Matrix.reindexAlgEquiv ℝ ℝ (WC (Nat.add_assoc a b c).symm)
        (K a (b+c) A (K b c B C)) :=
      p4Q2PZ37AWB_squareCast_reindex (Nat.add_assoc a b c).symm _
    _ = Matrix.reindexAlgEquiv ℝ ℝ (As a b c).symm
        (K a (b+c) A (K b c B C)) :=
      congrArg (fun e : Word (a+(b+c)) ≃ Word (a+b+c) =>
        Matrix.reindexAlgEquiv ℝ ℝ e (K a (b+c) A (K b c B C))) he
    _ = _ := p4Q2PZ37AVG_assoc_kron a b c A B C

inductive p4Q2PZ37AWB_Step : FT → FT → Type where
  | root (L M R : FT) : p4Q2PZ37AWB_Step (.node (.node L M) R) (.node L (.node M R))
  | left {t u : FT} (Z : FT) (e : p4Q2PZ37AWB_Step t u) :
      p4Q2PZ37AWB_Step (.node t Z) (.node u Z)
  | right {t u : FT} (Z : FT) (e : p4Q2PZ37AWB_Step t u) :
      p4Q2PZ37AWB_Step (.node Z t) (.node Z u)
  | reverse {t u : FT} (e : p4Q2PZ37AWB_Step t u) : p4Q2PZ37AWB_Step u t

local notation "Step" => p4Q2PZ37AWB_Step

def p4Q2PZ37AWB_stepDegree : {t u : FT} → Step t u → Deg t = Deg u
  | _,_,.root L M R => Nat.add_assoc (Deg L) (Deg M) (Deg R)
  | _,_,.left Z e => congrArg (fun n : ℕ => n+Deg Z) (p4Q2PZ37AWB_stepDegree e)
  | _,_,.right Z e => congrArg (fun n : ℕ => Deg Z+n) (p4Q2PZ37AWB_stepDegree e)
  | _,_,.reverse e => (p4Q2PZ37AWB_stepDegree e).symm

def p4Q2PZ37AWB_stepWord : {t u : FT} → Step t u → Word (Deg t) ≃ Word (Deg u)
  | _,_,.root L M R => As (Deg L) (Deg M) (Deg R)
  | _,_,.left Z e => LL (Deg Z) (p4Q2PZ37AWB_stepWord e)
  | _,_,.right Z e => LR (Deg Z) (p4Q2PZ37AWB_stepWord e)
  | _,_,.reverse e => (p4Q2PZ37AWB_stepWord e).symm

local notation "SD" => p4Q2PZ37AWB_stepDegree
local notation "SW" => p4Q2PZ37AWB_stepWord

theorem p4Q2PZ37AWB_step_word_cast {t u : FT} (e : Step t u) : SW e = WC (SD e) := by
  induction e with
  | root L M R => exact p4Q2PZ37AWB_assoc_cast (Deg L) (Deg M) (Deg R)
  | left Z e ih =>
    change LL (Deg Z) (SW e) = _
    rw [ih]
    exact p4Q2PZ37AWB_liftLeft_cast (Deg Z) (SD e)
  | right Z e ih =>
    change LR (Deg Z) (SW e) = _
    rw [ih]
    exact p4Q2PZ37AWB_liftRight_cast (Deg Z) (SD e)
  | reverse e ih =>
    change (SW e).symm = _
    rw [ih]
    exact p4Q2PZ37AWB_wordCast_symm (SD e)

theorem p4Q2PZ37AWB_step_leaves {t u : FT} (e : Step t u) : Leaves t = Leaves u := by
  induction e with
  | root L M R => exact p4Q2PZ37AVW_rotation_leaves L M R
  | left Z e ih => simp only [p4Q2PZ37AVW_leaves,ih]
  | right Z e ih => simp only [p4Q2PZ37AVW_leaves,ih]
  | reverse e ih => exact ih.symm

theorem p4Q2PZ37AWB_step_input {t u : FT} (e : Step t u) : SC (SD e) (Inp t) = Inp u := by
  induction e with
  | root L M R => exact p4Q2PZ37AWB_squareCast_assoc (Deg L) (Deg M) (Deg R) (Inp L) (Inp M) (Inp R)
  | @left t u Z e ih =>
    change SC (congrArg (fun n : ℕ => n+Deg Z) (SD e)) (K (Deg t) (Deg Z) (Inp t) (Inp Z)) =
      K (Deg u) (Deg Z) (Inp u) (Inp Z)
    calc
      _ = K (Deg u) (Deg Z) (SC (SD e) (Inp t)) (Inp Z) :=
        p4Q2PZ37AWB_squareCast_kron_left (Deg Z) (SD e) (Inp t) (Inp Z)
      _ = _ := congrArg (fun A : AwbMat (Deg u) (Deg u) =>
        K (Deg u) (Deg Z) A (Inp Z)) ih
  | @right t u Z e ih =>
    change SC (congrArg (fun n : ℕ => Deg Z+n) (SD e)) (K (Deg Z) (Deg t) (Inp Z) (Inp t)) =
      K (Deg Z) (Deg u) (Inp Z) (Inp u)
    calc
      _ = K (Deg Z) (Deg u) (Inp Z) (SC (SD e) (Inp t)) :=
        p4Q2PZ37AWB_squareCast_kron_right (Deg Z) (SD e) (Inp Z) (Inp t)
      _ = _ := congrArg (fun A : AwbMat (Deg u) (Deg u) =>
        K (Deg Z) (Deg u) (Inp Z) A) ih
  | reverse e ih => exact (p4Q2PZ37AWB_squareCast_reverse (SD e) _ _).mp ih

inductive p4Q2PZ37AWB_Path : FT → FT → Type where
  | nil (t : FT) : p4Q2PZ37AWB_Path t t
  | cons {t u v : FT} (e : Step t u) (p : p4Q2PZ37AWB_Path u v) :
      p4Q2PZ37AWB_Path t v

local notation "Path" => p4Q2PZ37AWB_Path

def p4Q2PZ37AWB_pathDegree : {t u : FT} → Path t u → Deg t = Deg u
  | _,_,.nil _ => rfl
  | _,_,.cons e p => (SD e).trans (p4Q2PZ37AWB_pathDegree p)

def p4Q2PZ37AWB_pathWord : {t u : FT} → Path t u → Word (Deg t) ≃ Word (Deg u)
  | _,_,.nil _ => Equiv.refl _
  | _,_,.cons e p => (SW e).trans (p4Q2PZ37AWB_pathWord p)

local notation "PD" => p4Q2PZ37AWB_pathDegree
local notation "PW" => p4Q2PZ37AWB_pathWord

theorem p4Q2PZ37AWB_path_word_cast {t u : FT} (p : Path t u) : PW p = WC (PD p) := by
  induction p with
  | nil t => rfl
  | cons e p ih =>
    change (SW e).trans (PW p) = _
    rw [p4Q2PZ37AWB_step_word_cast e,ih]
    exact p4Q2PZ37AWB_wordCast_trans (SD e) (PD p)

theorem p4Q2PZ37AWB_path_word_independent {t u : FT} (p p' : Path t u) : PW p = PW p' := by
  rw [p4Q2PZ37AWB_path_word_cast p,p4Q2PZ37AWB_path_word_cast p']

theorem p4Q2PZ37AWB_path_leaves {t u : FT} (p : Path t u) : Leaves t = Leaves u := by
  induction p with
  | nil t => rfl
  | cons e p ih => exact (p4Q2PZ37AWB_step_leaves e).trans ih

theorem p4Q2PZ37AWB_path_input {t u : FT} (p : Path t u) : SC (PD p) (Inp t) = Inp u := by
  induction p with
  | nil t => rfl
  | @cons t u v e p ih =>
    change SC ((SD e).trans (PD p)) (Inp t) = Inp v
    calc
      _ = SC (PD p) (SC (SD e) (Inp t)) :=
        (p4Q2PZ37AWB_squareCast_trans (SD e) (PD p) (Inp t)).symm
      _ = SC (PD p) (Inp u) :=
        congrArg (fun A : AwbMat (Deg u) (Deg u) => SC (PD p) A)
          (p4Q2PZ37AWB_step_input e)
      _ = _ := ih

def p4Q2PZ37AWB_rowCast {a b : ℕ} (h : a=b) {ι : Type} (A : Matrix (Word a) ι ℝ) :
    Matrix (Word b) ι ℝ := by
  cases h
  exact A

local notation "RC" => p4Q2PZ37AWB_rowCast

theorem p4Q2PZ37AWB_rowCast_apply {a b : ℕ} (h : a=b) {ι : Type} (A : Matrix (Word a) ι ℝ)
    (w : Word b) (i : ι) : RC h A w i = A ((WC h).symm w) i := by
  cases h
  rfl

theorem p4Q2PZ37AWB_rowCast_refl (a : ℕ) {ι : Type} (A : Matrix (Word a) ι ℝ) : RC (rfl : a=a) A = A := by
  rfl

theorem p4Q2PZ37AWB_rowCast_trans {a b c : ℕ} (h : a=b) (k : b=c) {ι : Type} (A : Matrix (Word a) ι ℝ) :
    RC k (RC h A) = RC (h.trans k) A := by
  cases h
  cases k
  rfl

theorem p4Q2PZ37AWB_rowCast_mul {a b : ℕ} (h : a=b) {ι κ : Type} [Fintype ι]
    (U : Matrix (Word a) ι ℝ) (F : Matrix ι κ ℝ) :
    RC h (U*F) = RC h U * F := by
  cases h
  rfl

theorem p4Q2PZ37AWB_rowCast_gram {a b : ℕ} (h : a=b) {ι : Type} (U : Matrix (Word a) ι ℝ) :
    (RC h U).transpose * RC h U = U.transpose*U := by
  cases h
  rfl

theorem p4Q2PZ37AWB_rowCast_project {a b : ℕ} (h : a=b) {ι : Type} [Fintype ι]
    (U : Matrix (Word a) ι ℝ) : RC h U * (RC h U).transpose = SC h (U*U.transpose) := by
  cases h
  rfl

theorem p4Q2PZ37AWB_squareCast_haar {a b : ℕ} (h : a=b) (q s : ℕ) (A : AwbMat a a) :
    SC (congrArg (fun n : ℕ => n+q) h) (JH a q s (p4Q2PZ37AVI_cut a A s)) =
      JH b q s (p4Q2PZ37AVI_cut b (SC h A) s) := by
  cases h
  rfl

abbrev p4Q2PZ37AWB_FrameIndex (t : FT) (q s : ℕ) :=
  Sigma (fun i : Ix t => Idx ((p4Q2PZ37AVW_haar t q s).F i))

local notation "HI" => p4Q2PZ37AWB_FrameIndex

def p4Q2PZ37AWB_aligned {t u : FT} (h : Deg t=Deg u) (q s : ℕ) :
    Matrix (Word (Deg t+q)) (HI u q s) ℝ :=
  RC (congrArg (fun n : ℕ => n+q) h.symm) (Frame u q s)

local notation "Align" => p4Q2PZ37AWB_aligned

theorem p4Q2PZ37AWB_aligned_gram {t u : FT} (h : Deg t=Deg u) (q s : ℕ) :
    (@p4Q2PZ37AWB_aligned t u h q s).transpose * @p4Q2PZ37AWB_aligned t u h q s = 1 := by
  unfold p4Q2PZ37AWB_aligned
  exact (p4Q2PZ37AWB_rowCast_gram
    (congrArg (fun n : ℕ => n+q) h.symm) (Frame u q s)).trans
      (p4Q2PZ37AVY_frame_gram u q s)

theorem p4Q2PZ37AWB_aligned_project {t u : FT} (h : Deg t=Deg u) (q s : ℕ)
    (hp : SC h (Inp t)=Inp u) :
    @p4Q2PZ37AWB_aligned t u h q s * (@p4Q2PZ37AWB_aligned t u h q s).transpose = JH (Deg t) q s (Cut t s) := by
  have hb := (p4Q2PZ37AWB_squareCast_reverse h (Inp t) (Inp u)).mp hp
  let hq : Deg u+q=Deg t+q := congrArg (fun n : ℕ => n+q) h.symm
  calc
    _ = SC hq (Frame u q s * (Frame u q s).transpose) :=
      p4Q2PZ37AWB_rowCast_project hq (Frame u q s)
    _ = SC hq (JH (Deg u) q s (Cut u s)) :=
      congrArg (fun M : AwbMat (Deg u+q) (Deg u+q) => SC hq M) (p4Q2PZ37AVY_frame_project u q s)
    _ = JH (Deg t) q s (p4Q2PZ37AVI_cut (Deg t) (SC h.symm (Inp u)) s) :=
      p4Q2PZ37AWB_squareCast_haar h.symm q s (Inp u)
    _ = _ := congrArg (fun M : AwbMat (Deg t) (Deg t) =>
      JH (Deg t) q s (p4Q2PZ37AVI_cut (Deg t) M s)) hb

def p4Q2PZ37AWB_stepMatrix {t u : FT} (e : Step t u) (q s : ℕ) :
    Matrix (HI t q s) (HI u q s) ℝ :=
  O (Frame t q s) (@p4Q2PZ37AWB_aligned t u (SD e) q s)

local notation "SM" => p4Q2PZ37AWB_stepMatrix

theorem p4Q2PZ37AWB_step_reconstruct {t u : FT} (e : Step t u) (q s : ℕ) :
    Frame t q s * SM e q s = @p4Q2PZ37AWB_aligned t u (SD e) q s := by
  exact p4Q2PZ37AVH_overlap_reconstruct _ _
    ((p4Q2PZ37AVY_frame_project t q s).trans
      (p4Q2PZ37AWB_aligned_project (t:=t) (u:=u) (SD e) q s (p4Q2PZ37AWB_step_input e)).symm)
    (p4Q2PZ37AWB_aligned_gram (t:=t) (u:=u) (SD e) q s)

def p4Q2PZ37AWB_pathMatrix (q s : ℕ) : {t u : FT} → Path t u → Matrix (HI t q s) (HI u q s) ℝ
  | _,_,.nil _ => 1
  | _,_,.cons e p => SM e q s * p4Q2PZ37AWB_pathMatrix q s p

local notation "PM" => p4Q2PZ37AWB_pathMatrix

theorem p4Q2PZ37AWB_path_reconstruct {t u : FT} (q s : ℕ) (p : Path t u) :
    Frame t q s * PM q s p = @p4Q2PZ37AWB_aligned t u (PD p) q s := by
  induction p with
  | nil t =>
    change Frame t q s * (1 : Matrix (HI t q s) (HI t q s) ℝ) = Frame t q s
    exact Matrix.mul_one _
  | @cons t u v e p ih =>
    let hq : Deg u+q=Deg t+q := congrArg (fun n : ℕ => n+q) (SD e).symm
    calc
      _ = (Frame t q s * SM e q s) * PM q s p := by
        change Frame t q s * (SM e q s * PM q s p) = _
        rw [Matrix.mul_assoc]
      _ = @p4Q2PZ37AWB_aligned t u (SD e) q s * PM q s p :=
      congrArg (fun M : Matrix (Word (Deg t+q)) (HI u q s) ℝ =>
        M * PM q s p) (p4Q2PZ37AWB_step_reconstruct e q s)
      _ = RC hq (Frame u q s * PM q s p) :=
        (p4Q2PZ37AWB_rowCast_mul hq _ _).symm
      _ = RC hq (@p4Q2PZ37AWB_aligned u v (PD p) q s) := congrArg (fun M : Matrix (Word (Deg u+q)) (HI v q s) ℝ => RC hq M) ih
      _ = @p4Q2PZ37AWB_aligned t v (PD (.cons e p)) q s :=
        p4Q2PZ37AWB_rowCast_trans
          (congrArg (fun n : ℕ => n+q) (PD p).symm) hq (Frame v q s)

theorem p4Q2PZ37AWB_path_matrix_overlap {t u : FT} (q s : ℕ) (p : Path t u) :
    PM q s p = O (Frame t q s) (@p4Q2PZ37AWB_aligned t u (PD p) q s) := by
  have h := congrArg (fun M : Matrix (Word (Deg t+q)) (HI u q s) ℝ =>
      (Frame t q s).transpose * M) (p4Q2PZ37AWB_path_reconstruct q s p)
  change (Frame t q s).transpose * (Frame t q s * PM q s p) = _ at h
  rw [← Matrix.mul_assoc,p4Q2PZ37AVY_frame_gram,Matrix.one_mul] at h
  exact h

theorem p4Q2PZ37AWB_path_independent {t u : FT} (q s : ℕ) (p p' : Path t u) : PM q s p = PM q s p' := by
  exact (p4Q2PZ37AWB_path_matrix_overlap q s p).trans
    (p4Q2PZ37AWB_path_matrix_overlap q s p').symm

theorem p4Q2PZ37AWB_path_isometry {t u : FT} (q s : ℕ) (p : Path t u) :
    (PM q s p).transpose * PM q s p = 1 := by
  rw [p4Q2PZ37AWB_path_matrix_overlap]
  exact p4Q2PZ37AVH_overlap_transpose_mul _ _
    ((p4Q2PZ37AVY_frame_project t q s).trans
      (p4Q2PZ37AWB_aligned_project (t:=t) (u:=u) (PD p) q s (p4Q2PZ37AWB_path_input p)).symm)
    (p4Q2PZ37AWB_aligned_gram (t:=t) (u:=u) (PD p) q s)

theorem p4Q2PZ37AWB_path_coisometry {t u : FT} (q s : ℕ) (p : Path t u) :
    PM q s p * (PM q s p).transpose = 1 := by
  rw [p4Q2PZ37AWB_path_matrix_overlap]
  exact p4Q2PZ37AVH_overlap_mul_transpose _ _
    (p4Q2PZ37AVY_frame_gram t q s)
    ((p4Q2PZ37AVY_frame_project t q s).trans
      (p4Q2PZ37AWB_aligned_project (t:=t) (u:=u) (PD p) q s (p4Q2PZ37AWB_path_input p)).symm)

theorem p4Q2PZ37AWB_reconstructing_matrix_unique {t u : FT} (q s : ℕ) (p : Path t u)
    (F : Matrix (HI t q s) (HI u q s) ℝ)
    (hF : Frame t q s * F = @p4Q2PZ37AWB_aligned t u (PD p) q s) : F = PM q s p := by
  have h := congrArg (fun M : Matrix (Word (Deg t+q)) (HI u q s) ℝ =>
    (Frame t q s).transpose * M) (hF.trans (p4Q2PZ37AWB_path_reconstruct q s p).symm)
  simpa only [← Matrix.mul_assoc,p4Q2PZ37AVY_frame_gram,Matrix.one_mul] using h

theorem p4Q2PZ37AWB_path_sector {t u : FT} (q s : ℕ) (p : Path t u) (B : AwbMat (Deg t) q) :
    B ∈ Gen t q s ↔ ∃ c, (@p4Q2PZ37AWB_aligned t u (PD p) q s).mulVec c = Flat (Deg t) q B := by
  let U := @p4Q2PZ37AWB_aligned t u (PD p) q s
  have hp : U*U.transpose = JH (Deg t) q s (Cut t s) :=
    p4Q2PZ37AWB_aligned_project (t:=t) (u:=u) (PD p) q s (p4Q2PZ37AWB_path_input p)
  have hg : U.transpose*U=1 := p4Q2PZ37AWB_aligned_gram (t:=t) (u:=u) (PD p) q s
  rw [p4Q2PZ37AVY_haar_fixed_iff]
  change _ ↔ ∃ c, U.mulVec c = Flat (Deg t) q B
  constructor
  · intro hx
    refine ⟨U.transpose.mulVec (Flat (Deg t) q B),?_⟩
    calc
      _ = (U*U.transpose).mulVec (Flat (Deg t) q B) := by
        rw [Matrix.mulVec_mulVec]
      _ = (JH (Deg t) q s (Cut t s)).mulVec (Flat (Deg t) q B) :=
        congrArg (fun M : AwbMat (Deg t+q) (Deg t+q) =>
          M.mulVec (Flat (Deg t) q B)) hp
      _ = _ := hx
  · rintro ⟨c,hc⟩
    rw [← hc]
    calc
      _ = (U*U.transpose).mulVec (U.mulVec c) :=
        congrArg (fun M : AwbMat (Deg t+q) (Deg t+q) => M.mulVec (U.mulVec c)) hp.symm
      _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hg,Matrix.mul_one]

theorem p4Q2PZ37AWB_path_family_transport {t u : FT} (q s n v : ℕ) {η : Type} [Fintype η] [DecidableEq η]
    (C : η → Ctx (Deg t) q n v) (p : Path t u) :
    FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (Frame t q s) * Lift η (PM q s p) = FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (@p4Q2PZ37AWB_aligned t u (PD p) q s) := by
  rw [p4Q2PZ37AWB_path_matrix_overlap]
  exact p4Q2PZ37AVK_family_transport _ _ _
    ((p4Q2PZ37AVY_frame_project t q s).trans
      (p4Q2PZ37AWB_aligned_project (t:=t) (u:=u) (PD p) q s (p4Q2PZ37AWB_path_input p)).symm)
    (p4Q2PZ37AWB_aligned_gram (t:=t) (u:=u) (PD p) q s)

def p4Q2PZ37AWB_pathQuot {t u : FT} (q s n v : ℕ) {η : Type} [Fintype η] [DecidableEq η]
    (C : η → Ctx (Deg t) q n v) (p : Path t u) :=
  p4Q2PZ37AVK_quotRecoupling (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (Frame t q s)) (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (@p4Q2PZ37AWB_aligned t u (PD p) q s)) (Lift η (PM q s p))
    (p4Q2PZ37AWB_path_family_transport q s n v C p)
    (p4Q2PZ37AVK_lift_left_inverse η _ (p4Q2PZ37AWB_path_isometry q s p))
    (p4Q2PZ37AVK_lift_right_inverse η _ (p4Q2PZ37AWB_path_coisometry q s p))

local notation "PQ" => p4Q2PZ37AWB_pathQuot

theorem p4Q2PZ37AWB_path_quot_synthesis {t u : FT} (q s n v : ℕ) {η : Type} [Fintype η] [DecidableEq η]
    (C : η → Ctx (Deg t) q n v) (p : Path t u) (x : _) :
    QS (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (Frame t q s)) (PQ q s n v C p x) = QS (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (@p4Q2PZ37AWB_aligned t u (PD p) q s)) x := by
  exact p4Q2PZ37AVK_quotRecoupling_synthesis _ _ _ _ _ _ x

theorem p4Q2PZ37AWB_path_quot_independent {t u : FT} (q s n v : ℕ) {η : Type} [Fintype η] [DecidableEq η]
    (C : η → Ctx (Deg t) q n v) (p : Path t u) (p' : Path t u) (x : _) :
    PQ q s n v C p x = PQ q s n v C p' x := by
  apply p4Q2PZ37AVK_quotSynthesis_injective (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (Frame t q s))
  exact (p4Q2PZ37AWB_path_quot_synthesis q s n v C p x).trans
    (p4Q2PZ37AWB_path_quot_synthesis q s n v C p' x).symm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_wordCast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_wordCast_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_wordCast_refl
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_wordCast_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_wordCast_trans
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_assoc_cast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_liftLeft_cast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_liftRight_cast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_squareCast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_squareCast_reindex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_squareCast_refl
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_squareCast_trans
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_squareCast_reverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_squareCast_kron_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_squareCast_kron_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_squareCast_assoc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_Step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_stepDegree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_stepWord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_step_word_cast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_step_leaves
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_step_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_Path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_pathDegree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_pathWord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_word_cast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_word_independent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_leaves
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_rowCast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_rowCast_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_rowCast_refl
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_rowCast_trans
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_rowCast_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_rowCast_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_rowCast_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_squareCast_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_FrameIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_aligned
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_aligned_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_aligned_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_stepMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_step_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_pathMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_matrix_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_independent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_coisometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_reconstructing_matrix_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_family_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_pathQuot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_quot_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWB_path_quot_independent
