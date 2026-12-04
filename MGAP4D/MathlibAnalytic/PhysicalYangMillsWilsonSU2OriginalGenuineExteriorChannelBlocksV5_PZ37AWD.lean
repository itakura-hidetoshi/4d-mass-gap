import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineLocalChartTransportV5_PZ37AWC
import Mathlib.Tactic

/-! The actual local Haar overlaps of AWC conserve every exterior channel
and every spectator resolution index. Forget only the index of the rotating
subtree, retain the typed labels introduced by the one-hole context, and
prove cross-label products of genuine projectors vanish. This yields exact
orthogonal zero-extended blocks, including their reconstruction on the
original word carrier. No numerical irreducible 6j formula is assumed. -/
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
local notation "Ix" => p4Q2PZ37AVW_Index
local notation "Rsl" => p4Q2PZ37AVW_resolution
local notation "Res" => p4Q2PZ37AVI_Resolution
local notation "K" => p4Q2PZ37AVB_kron
local notation "CT" => p4Q2PZ37AVI_cut
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "Root" => p4Q2PZ37AVI_fixedCut
local notation "Haar" => p4Q2PZ37AVI_haar
local notation "JH" => p4Q2PZ37AVH_project
local notation "UF" => p4Q2PZ37AVI_frame
local notation "U" => p4Q2PZ37AVD_frame
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "O" => p4Q2PZ37AVH_overlap
local notation "HC" => p4Q2PZ37AWC_Context
local notation "Fill" => p4Q2PZ37AWC_fill
local notation "CI" => p4Q2PZ37AWC_chartIndex
local notation "LR" => p4Q2PZ37AWC_liftResolution
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
attribute [local instance] p4Q2PZ37AWC_finite p4Q2PZ37AWC_dec
private abbrev AwdMat (n : ℕ) := Matrix (Word n) (Word n) ℝ

def p4Q2PZ37AWD_label (t : FT) (ι : Type) (C : HC) :
    CI C t ι → CI C t Unit :=
  match C with
  | .hole => fun _ => ()
  | .left C _Z => fun i =>
      ((p4Q2PZ37AWD_label t ι C i.1.1,i.1.2),i.2)
  | .right _Z C => fun i =>
      (i.1,(p4Q2PZ37AWD_label t ι C i.2.1,i.2.2))

local notation "Lab" => p4Q2PZ37AWD_label

theorem p4Q2PZ37AWD_cut_cross_zero (n : ℕ) (A B : AwdMat n) (k l : ℕ)
    (hB : IT n n B) (h : A*B=0 ∨ k≠l) :
    CT n A k * CT n B l = 0 := by
  rw [p4Q2PZ37AVI_cut_mul n A B k l hB]
  by_cases he : k=l
  · have hz : A*B=0 := h.resolve_right (fun hn => hn he)
    rw [if_pos he,hz,p4Q2PZ37AVI_cut,Matrix.zero_mul]
  · rw [if_neg he]

theorem p4Q2PZ37AWD_kron_cross_zero (a b : ℕ) (A C : AwdMat a) (B D : AwdMat b)
    (h : A*C=0 ∨ B*D=0) :
    K a b A B * K a b C D = 0 := by
  rw [← p4Q2PZ37AVB_kron_mul a b A C B D]
  rcases h with h | h
  · rw [h,p4Q2PZ37AVB_kron_zero_left]
  · rw [h,p4Q2PZ37AVB_kron_zero_right]

theorem p4Q2PZ37AWD_lift_cross_zero (t : FT) {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Res (Deg t) ι (Inp t)) (Y : Res (Deg t) κ (Inp t)) (C : HC) :
    ∀ (i : CI C t ι) (j : CI C t κ),
      Lab t ι C i ≠ Lab t κ C j →
      (LR t X C).F i * (LR t Y C).F j = 0 := by
  induction C with
  | hole =>
    intro i j h
    exact False.elim (h rfl)
  | left C Z ih =>
    rintro ⟨⟨i,k⟩,a⟩ ⟨⟨j,l⟩,b⟩ h
    change ((Lab t ι C i,k),a) ≠ ((Lab t κ C j,l),b) at h
    let n := Deg (Fill C t)
    let z := Deg Z
    change K n z (CT n ((LR t X C).F i) k.val) ((Rsl Z).F a) *
      K n z (CT n ((LR t Y C).F j) l.val) ((Rsl Z).F b) = 0
    apply p4Q2PZ37AWD_kron_cross_zero n z
    by_cases hab : a=b
    · left
      apply p4Q2PZ37AWD_cut_cross_zero n _ _ k.val l.val ((LR t Y C).inter j)
      by_cases hkl : k=l
      · left
        apply ih i j
        intro he
        apply h
        rw [he,hkl,hab]
      · right
        exact fun he => hkl (Fin.ext he)
    · right
      exact ((Rsl Z).mul a b).trans (if_neg hab)
  | right Z C ih =>
    rintro ⟨a,⟨i,k⟩⟩ ⟨b,⟨j,l⟩⟩ h
    change (a,(Lab t ι C i,k)) ≠ (b,(Lab t κ C j,l)) at h
    let n := Deg (Fill C t)
    let z := Deg Z
    change K z n ((Rsl Z).F a) (CT n ((LR t X C).F i) k.val) *
      K z n ((Rsl Z).F b) (CT n ((LR t Y C).F j) l.val) = 0
    apply p4Q2PZ37AWD_kron_cross_zero z n
    by_cases hab : a=b
    · right
      apply p4Q2PZ37AWD_cut_cross_zero n _ _ k.val l.val ((LR t Y C).inter j)
      by_cases hkl : k=l
      · left
        apply ih i j
        intro he
        apply h
        rw [he,hkl,hab]
      · right
        exact fun he => hkl (Fin.ext he)
    · left
      exact ((Rsl Z).mul a b).trans (if_neg hab)

def p4Q2PZ37AWD_chart (t : FT) {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Res (Deg t) ι (Inp t)) (C : HC) (q s : ℕ) :=
  Haar (Root (LR t X C) s) q s

local notation "Chart" => p4Q2PZ37AWD_chart

theorem p4Q2PZ37AWD_chart_cross_zero (t : FT) {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Res (Deg t) ι (Inp t)) (Y : Res (Deg t) κ (Inp t)) (C : HC) (q s : ℕ)
    (i : CI C t ι) (j : CI C t κ) (h : Lab t ι C i ≠ Lab t κ C j) :
    (Chart t X C q s).F i * (Chart t Y C q s).F j = 0 := by
  let n := Deg (Fill C t)
  let A := (LR t X C).F i
  let B := (LR t Y C).F j
  have hz : A*B=0 := p4Q2PZ37AWD_lift_cross_zero t X Y C i j h
  have hb : IT n n B := (LR t Y C).inter j
  have hc : CT n A s * CT n B s=0 :=
    p4Q2PZ37AWD_cut_cross_zero n A B s s hb (Or.inl hz)
  change JH n q s (CT n A s) * JH n q s (CT n B s) = 0
  rw [p4Q2PZ37AVH_project_mul n q s _ _ (p4Q2PZ37AVI_cut_inter n B s hb),
    hc,p4Q2PZ37AVH_project_zero]

abbrev p4Q2PZ37AWD_frameIndex {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : AwdMat n} (X : Res n ι A) :=
  Sigma (fun i : ι => Idx (X.F i))

local notation "FI" => p4Q2PZ37AWD_frameIndex

theorem p4Q2PZ37AWD_resolution_overlap_zero {n : ℕ} {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A B : AwdMat n}
    (X : Res n ι A) (Y : Res n κ B) (i : FI X) (j : FI Y)
    (h : X.F i.1 * Y.F j.1=0) :
    O (UF X) (UF Y) i j = 0 := by
  obtain ⟨i,u⟩ := i
  obtain ⟨j,v⟩ := j
  have hi : X.F i * X.F i=X.F i := (X.mul i i).trans (if_pos rfl)
  have hj : Y.F j * Y.F j=Y.F j := (Y.mul j j).trans (if_pos rfl)
  have he := p4Q2PZ37AVH_frame_cross_zero (X.F i) (Y.F j)
    (X.symm i) hi (Y.symm j) hj h
  change ((U (X.F i)).transpose * U (Y.F j)) u v = 0
  exact congrArg (fun M : Matrix (Idx (X.F i)) (Idx (Y.F j)) ℝ => M u v) he

theorem p4Q2PZ37AWD_chart_overlap_zero (t : FT) {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Res (Deg t) ι (Inp t)) (Y : Res (Deg t) κ (Inp t)) (C : HC) (q s : ℕ)
    (i : FI (Chart t X C q s)) (j : FI (Chart t Y C q s))
    (h : Lab t ι C i.1 ≠ Lab t κ C j.1) :
    O (UF (Chart t X C q s)) (UF (Chart t Y C q s)) i j = 0 := by
  exact p4Q2PZ37AWD_resolution_overlap_zero (Chart t X C q s)
    (Chart t Y C q s) i j (p4Q2PZ37AWD_chart_cross_zero t X Y C q s i.1 j.1 h)

section Blocks
variable {ι κ χ : Type} [DecidableEq χ]

def p4Q2PZ37AWD_block (f : ι → χ) (g : κ → χ) (e : χ) (F : Matrix ι κ ℝ) :
    Matrix ι κ ℝ :=
  fun i j => if f i=e ∧ g j=e then F i j else 0

local notation "Blk" => p4Q2PZ37AWD_block

def p4Q2PZ37AWD_mask [DecidableEq ι] (f : ι → χ) (e : χ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => if f i=e then 1 else 0)

local notation "Mask" => p4Q2PZ37AWD_mask

theorem p4Q2PZ37AWD_block_transpose (f : ι → χ) (g : κ → χ) (e : χ)
    (F : Matrix ι κ ℝ) :
    (Blk f g e F).transpose = Blk g f e F.transpose := by
  ext j i
  simp only [p4Q2PZ37AWD_block,Matrix.transpose_apply,and_comm]

theorem p4Q2PZ37AWD_block_sum [Fintype χ] (f : ι → χ) (g : κ → χ)
    (F : Matrix ι κ ℝ) (hz : ∀ i j, f i≠g j → F i j=0) :
    (∑ e : χ, Blk f g e F) = F := by
  ext i j
  rw [Matrix.sum_apply,Finset.sum_eq_single (f i)]
  · by_cases he : g j=f i
    · simp [p4Q2PZ37AWD_block,he]
    · have h := hz i j (Ne.symm he)
      simp [p4Q2PZ37AWD_block,he,h]
  · intro e _ he
    simp [p4Q2PZ37AWD_block,Ne.symm he]
  · intro he
    exact False.elim (he (Finset.mem_univ _))

theorem p4Q2PZ37AWD_block_gram [Fintype ι] [DecidableEq κ]
    (f : ι → χ) (g : κ → χ) (e : χ) (F : Matrix ι κ ℝ)
    (hz : ∀ i j, f i≠g j → F i j=0) (hF : F.transpose*F=1) :
    (Blk f g e F).transpose * Blk f g e F = Mask g e := by
  ext j k
  by_cases hj : g j=e
  · by_cases hk : g k=e
    · calc
        _ = (F.transpose*F) j k := by
          simp only [Matrix.mul_apply,Matrix.transpose_apply]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : f i=e
          · simp [p4Q2PZ37AWD_block,hi,hj,hk]
          · have h := hz i j (fun he => hi (he.trans hj))
            simp [p4Q2PZ37AWD_block,hi,hj,hk,h]
        _ = _ := by
          rw [hF]
          simp [p4Q2PZ37AWD_mask,Matrix.one_apply,Matrix.diagonal_apply,hj]
    · have hne : j≠k := fun he => hk (he ▸ hj)
      simp [Matrix.mul_apply,Matrix.transpose_apply,p4Q2PZ37AWD_block,
        p4Q2PZ37AWD_mask,hk,hne]
  · simp [Matrix.mul_apply,Matrix.transpose_apply,p4Q2PZ37AWD_block,
      p4Q2PZ37AWD_mask,Matrix.diagonal_apply,hj]

theorem p4Q2PZ37AWD_block_cogram [Fintype κ] [DecidableEq ι]
    (f : ι → χ) (g : κ → χ) (e : χ) (F : Matrix ι κ ℝ)
    (hz : ∀ i j, f i≠g j → F i j=0) (hF : F*F.transpose=1) :
    Blk f g e F * (Blk f g e F).transpose = Mask f e := by
  have h := p4Q2PZ37AWD_block_gram g f e F.transpose
    (fun j i he => hz i j (Ne.symm he))
    (by simpa only [Matrix.transpose_transpose] using hF)
  rw [← p4Q2PZ37AWD_block_transpose f g e F,Matrix.transpose_transpose] at h
  exact h

theorem p4Q2PZ37AWD_block_cross_gram [Fintype ι] (f : ι → χ) (g : κ → χ)
    (e e' : χ) (F : Matrix ι κ ℝ) (h : e≠e') :
    (Blk f g e F).transpose * Blk f g e' F = 0 := by
  ext j k
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : f i=e
  · have hi' : f i≠e' := fun he => h (hi.symm.trans he)
    simp [p4Q2PZ37AWD_block,hi',Matrix.transpose_apply]
  · simp [p4Q2PZ37AWD_block,hi,Matrix.transpose_apply]

theorem p4Q2PZ37AWD_block_cross_cogram [Fintype κ] (f : ι → χ) (g : κ → χ)
    (e e' : χ) (F : Matrix ι κ ℝ) (h : e≠e') :
    Blk f g e F * (Blk f g e' F).transpose = 0 := by
  ext i k
  rw [Matrix.mul_apply,Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : g j=e
  · have hj' : g j≠e' := fun he => h (hj.symm.trans he)
    simp [p4Q2PZ37AWD_block,hj',Matrix.transpose_apply]
  · simp [p4Q2PZ37AWD_block,hj,Matrix.transpose_apply]

theorem p4Q2PZ37AWD_block_reconstruct [Fintype ι] {ρ : Type}
    (f : ι → χ) (g : κ → χ) (e : χ) (F : Matrix ι κ ℝ)
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ)
    (hz : ∀ i j, f i≠g j → F i j=0) (hF : A*F=B)
    (w : ρ) (j : κ) :
    (A * Blk f g e F) w j = if g j=e then B w j else 0 := by
  by_cases hj : g j=e
  · have he : (A * Blk f g e F) w j = (A*F) w j := by
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : f i=e
      · simp [p4Q2PZ37AWD_block,hi,hj]
      · have h := hz i j (fun he => hi (he.trans hj))
        simp [p4Q2PZ37AWD_block,hi,hj,h]
    rw [he,hF,if_pos hj]
  · simp [Matrix.mul_apply,p4Q2PZ37AWD_block,hj]

end Blocks

section Genuine
variable (C : HC) (L M R : FT) (q s : ℕ)
local notation "T" => (p4Q2PZ37AWC_leftTree L M R)
local notation "IL" => (((Ix L × Ix M) × Fin (Deg L+Deg M+1)) × Ix R)
local notation "IR" => (Ix L × ((Ix M × Ix R) × Fin (Deg M+Deg R+1)))
local notation "XL" => (p4Q2PZ37AWC_leftChart C L M R q s)
local notation "XR" => (p4Q2PZ37AWC_rightChart C L M R q s)
local notation "F" => (p4Q2PZ37AWC_localMatrix C L M R q s)
local notation "LabTy" => (CI C T Unit)

def p4Q2PZ37AWD_leftLabel (i : FI XL) : LabTy :=
  Lab T IL C i.1

def p4Q2PZ37AWD_rightLabel (j : FI XR) : LabTy :=
  Lab T IR C j.1

local notation "fl" => (p4Q2PZ37AWD_leftLabel C L M R q s)
local notation "fr" => (p4Q2PZ37AWD_rightLabel C L M R q s)

theorem p4Q2PZ37AWD_genuine_off_block (i : FI XL) (j : FI XR)
    (h : fl i≠fr j) : F i j=0 := by
  exact p4Q2PZ37AWD_chart_overlap_zero T
    (p4Q2PZ37AVW_leftBase L M R) (p4Q2PZ37AVW_rightBase L M R)
    C q s i j h

def p4Q2PZ37AWD_genuineBlock (e : LabTy) : Matrix (FI XL) (FI XR) ℝ :=
  p4Q2PZ37AWD_block fl fr e F

local notation "GB" => (p4Q2PZ37AWD_genuineBlock C L M R q s)

theorem p4Q2PZ37AWD_genuine_sum :
    (∑ e : LabTy, GB e) = F := by
  exact p4Q2PZ37AWD_block_sum fl fr F (p4Q2PZ37AWD_genuine_off_block C L M R q s)

theorem p4Q2PZ37AWD_genuine_gram (e : LabTy) :
    (GB e).transpose * GB e = p4Q2PZ37AWD_mask fr e := by
  exact p4Q2PZ37AWD_block_gram fl fr e F
    (p4Q2PZ37AWD_genuine_off_block C L M R q s)
    (p4Q2PZ37AWC_local_isometry C L M R q s)

theorem p4Q2PZ37AWD_genuine_cogram (e : LabTy) :
    GB e * (GB e).transpose = p4Q2PZ37AWD_mask fl e := by
  exact p4Q2PZ37AWD_block_cogram fl fr e F
    (p4Q2PZ37AWD_genuine_off_block C L M R q s)
    (p4Q2PZ37AWC_local_coisometry C L M R q s)

theorem p4Q2PZ37AWD_genuine_cross_gram (e e' : LabTy) (h : e≠e') :
    (GB e).transpose * GB e' = 0 := by
  exact p4Q2PZ37AWD_block_cross_gram fl fr e e' F h

theorem p4Q2PZ37AWD_genuine_cross_cogram (e e' : LabTy) (h : e≠e') :
    GB e * (GB e').transpose = 0 := by
  exact p4Q2PZ37AWD_block_cross_cogram fl fr e e' F h

theorem p4Q2PZ37AWD_genuine_reconstruct (e : LabTy)
    (w : Word (Deg (Fill C T)+q)) (j : FI XR) :
    (UF XL * GB e) w j = if fr j=e then UF XR w j else 0 := by
  exact p4Q2PZ37AWD_block_reconstruct fl fr e F (UF XL) (UF XR)
    (p4Q2PZ37AWD_genuine_off_block C L M R q s)
    (p4Q2PZ37AWC_local_reconstruct C L M R q s) w j

theorem p4Q2PZ37AWD_genuine_global :
    p4Q2PZ37AWC_sourceGauge C L M R q s *
      (∑ e : LabTy, GB e) * p4Q2PZ37AWC_targetGauge C L M R q s =
      p4Q2PZ37AWB_stepMatrix (p4Q2PZ37AWC_embed C (p4Q2PZ37AWB_Step.root L M R)) q s := by
  rw [p4Q2PZ37AWD_genuine_sum C L M R q s]
  exact p4Q2PZ37AWC_forward_eq C L M R q s

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_label
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_cut_cross_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_kron_cross_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_lift_cross_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_chart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_chart_cross_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_frameIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_resolution_overlap_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_chart_overlap_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_mask
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_block_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_block_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_block_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_block_cogram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_block_cross_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_block_cross_cogram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_block_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_leftLabel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_rightLabel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_genuine_off_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_genuineBlock
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_genuine_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_genuine_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_genuine_cogram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_genuine_cross_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_genuine_cross_cogram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_genuine_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWD_genuine_global
