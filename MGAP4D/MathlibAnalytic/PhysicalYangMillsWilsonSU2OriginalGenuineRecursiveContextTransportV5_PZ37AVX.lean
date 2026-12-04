import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRecursiveFusionTreeV5_PZ37AVW
import Mathlib.Tactic

/-! AVX R1: arbitrary-depth typed sewing contexts on the original rectangular
intertwiner carriers. Exterior vertices belong to genuine branch spaces.
The actual AVW Haar rotation transports every recursively sewn generator,
including finite families of exterior choices and their exact coefficient
kernels. Exhaustion of a prescribed global sector remains a separate goal. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4000
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "RK" => p4Q2PZ37AVE_rectKron
local notation "Br" => p4Q2PZ37AVC_branchSpace
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "Res" => p4Q2PZ37AVI_Resolution
local notation "Haar" => p4Q2PZ37AVI_haar
local notation "UF" => p4Q2PZ37AVI_frame
local notation "JH" => p4Q2PZ37AVH_project
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
local notation "FT" => p4Q2PZ37AVW_Tree
local notation "Deg" => p4Q2PZ37AVW_degree
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
private abbrev AvxMat (n p : ℕ) := Matrix (Word n) (Word p) ℝ

def p4Q2PZ37AVX_leftLinear (n p f g v : ℕ)
    (D : AvxMat f g) (B : AvxMat (p+g) v) : AvxMat n p →ₗ[ℝ] AvxMat (n+f) v where
  toFun A := RK n p f g A D * B
  map_add' := by
    intro A A'
    change RK n p f g (A+A') D * B = RK n p f g A D * B + RK n p f g A' D * B
    calc
      _ = (RK n p f g A D + RK n p f g A' D)*B := by
        unfold p4Q2PZ37AVE_rectKron
        rw [Matrix.add_kronecker]
        rfl
      _ = _ := Matrix.add_mul _ _ _
  map_smul' := by
    intro r A
    change RK n p f g (r • A) D * B = r • (RK n p f g A D * B)
    calc
      _ = (r • RK n p f g A D)*B := by
        unfold p4Q2PZ37AVE_rectKron
        rw [Matrix.smul_kronecker]
        rfl
      _ = _ := Matrix.smul_mul _ _ _

def p4Q2PZ37AVX_rightLinear (n p f g v : ℕ)
    (D : AvxMat f g) (B : AvxMat (g+p) v) : AvxMat n p →ₗ[ℝ] AvxMat (f+n) v where
  toFun A := RK f g n p D A * B
  map_add' := by
    intro A A'
    change RK f g n p D (A+A') * B = RK f g n p D A * B + RK f g n p D A' * B
    calc
      _ = (RK f g n p D A + RK f g n p D A')*B := by
        unfold p4Q2PZ37AVE_rectKron
        rw [Matrix.kronecker_add]
        rfl
      _ = _ := Matrix.add_mul _ _ _
  map_smul' := by
    intro r A
    change RK f g n p D (r • A) * B = r • (RK f g n p D A * B)
    calc
      _ = (r • RK f g n p D A)*B := by
        unfold p4Q2PZ37AVE_rectKron
        rw [Matrix.kronecker_smul]
        rfl
      _ = _ := Matrix.smul_mul _ _ _

inductive p4Q2PZ37AVX_Context (a b : ℕ) : ℕ → ℕ → Type where
  | hole : p4Q2PZ37AVX_Context a b a b
  | left {n p : ℕ} (C : p4Q2PZ37AVX_Context a b n p)
      (f g v j k s : ℕ) (D : AvxMat f g) (B : AvxMat (p+g) v)
      (hD : IT f g D) (hB : B ∈ Br p g v j k s) :
      p4Q2PZ37AVX_Context a b (n+f) v
  | right {n p : ℕ} (C : p4Q2PZ37AVX_Context a b n p)
      (f g v j k s : ℕ) (D : AvxMat f g) (B : AvxMat (g+p) v)
      (hD : IT f g D) (hB : B ∈ Br g p v j k s) :
      p4Q2PZ37AVX_Context a b (f+n) v

local notation "Ctx" => p4Q2PZ37AVX_Context

def p4Q2PZ37AVX_depth {a b : ℕ} : {n p : ℕ} → Ctx a b n p → ℕ
  | _, _, .hole => 0
  | _, _, .left C _ _ _ _ _ _ _ _ _ _ => p4Q2PZ37AVX_depth C + 1
  | _, _, .right C _ _ _ _ _ _ _ _ _ _ => p4Q2PZ37AVX_depth C + 1

def p4Q2PZ37AVX_eval {a b : ℕ} :
    {n p : ℕ} → Ctx a b n p → AvxMat a b →ₗ[ℝ] AvxMat n p
  | _, _, .hole => LinearMap.id
  | _, _, .left C f g v _ _ _ D B _ _ =>
    (p4Q2PZ37AVX_leftLinear _ _ f g v D B).comp (p4Q2PZ37AVX_eval C)
  | _, _, .right C f g v _ _ _ D B _ _ =>
    (p4Q2PZ37AVX_rightLinear _ _ f g v D B).comp (p4Q2PZ37AVX_eval C)

theorem p4Q2PZ37AVX_eval_inter {a b n p : ℕ}
    (C : Ctx a b n p) (A : AvxMat a b) (hA : IT a b A) :
    IT n p (p4Q2PZ37AVX_eval C A) := by
  induction C with
  | hole => exact hA
  | @left n p C f g v j k s D B hD hB ih =>
    change IT (n+f) v (RK n p f g (p4Q2PZ37AVX_eval C A) D * B)
    exact p4Q2PZ37AUM_inter_comp _ _ _ _ _
      (p4Q2PZ37AVE_rect_inter _ _ _ _ _ _ ih hD)
      ((p4Q2PZ37AVC_branch_mem_iff p g v j k s B).mp hB).2
  | @right n p C f g v j k s D B hD hB ih =>
    change IT (f+n) v (RK f g n p D (p4Q2PZ37AVX_eval C A) * B)
    exact p4Q2PZ37AUM_inter_comp _ _ _ _ _
      (p4Q2PZ37AVE_rect_inter _ _ _ _ _ _ hD ih)
      ((p4Q2PZ37AVC_branch_mem_iff g p v j k s B).mp hB).2

def p4Q2PZ37AVX_flatMap {a b n p : ℕ} (C : Ctx a b n p) :
    (Word (a+b) → ℝ) →ₗ[ℝ] (Word (n+p) → ℝ) :=
  (Flat n p).toLinearMap.comp ((p4Q2PZ37AVX_eval C).comp (Flat a b).symm.toLinearMap)

theorem p4Q2PZ37AVX_flatMap_apply {a b n p : ℕ} (C : Ctx a b n p)
    (x : Word (a+b) → ℝ) :
    (Flat n p).symm (p4Q2PZ37AVX_flatMap C x) =
      p4Q2PZ37AVX_eval C ((Flat a b).symm x) := by
  change (Flat n p).symm ((Flat n p) (p4Q2PZ37AVX_eval C ((Flat a b).symm x))) = _
  exact LinearEquiv.symm_apply_apply _ _

theorem p4Q2PZ37AVX_resolution_inter {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {A : AvxMat n n} (X : Res n ι A) : IT n n A := by
  intro g
  rw [← X.complete,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => X.inter i g)

theorem p4Q2PZ37AVX_resolution_idem {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {A : AvxMat n n} (X : Res n ι A) : A*A=A := by
  exact p4Q2PZ37AVV_frame_idempotent A (UF X) (p4Q2PZ37AVI_frame_project X) (p4Q2PZ37AVI_frame_gram X)

theorem p4Q2PZ37AVX_haar_column_inter {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {A : AvxMat n n} (X : Res n ι A) (q s : ℕ)
    (i : Sigma (fun k : ι => p4Q2PZ37AVD_Index ((Haar X q s).F k))) :
    IT n q ((Flat n q).symm (fun w => UF (Haar X q s) w i)) := by
  let U := UF (Haar X q s)
  have hp : U*U.transpose=JH n q s A := p4Q2PZ37AVI_frame_project _
  have hg : U.transpose*U=1 := p4Q2PZ37AVI_frame_gram _
  have hf : JH n q s A * U=U := by
    calc
      _ = (U*U.transpose)*U :=
        congrArg (fun P : AvxMat (n+q) (n+q) => P*U) hp.symm
      _ = _ := by rw [Matrix.mul_assoc,hg,Matrix.mul_one]
  have hv : (JH n q s A).mulVec (fun w => U w i) = (fun w => U w i) := by
    funext w
    exact congrArg (fun B => B w i) hf
  have h0 := ((p4Q2PZ37AVH_project_fixed_iff n q s A
    (p4Q2PZ37AVX_resolution_inter X) (p4Q2PZ37AVX_resolution_idem X) _).mp hv).2
  rw [p4Q2PZ37AUS_channel_zero] at h0
  apply (p4Q2PZ37AVC_flat_fixed_iff n q _).mp
  rw [LinearEquiv.apply_symm_apply]
  exact (p4Q2PZ37AUJ_project_fixed_iff _ _).mp h0

section Rotation
attribute [local instance 10] Classical.decEq
variable (L M R : FT) (q s : ℕ)
local notation "a" => (Deg L+Deg M+Deg R)
local notation "FL" => (UF (p4Q2PZ37AVW_leftHaar L M R q s))
local notation "FR" => (UF (p4Q2PZ37AVW_rightHaar L M R q s))
local notation "F" => (p4Q2PZ37AVW_rotation L M R q s)
local notation "Ix" => p4Q2PZ37AVW_Index
local notation "IL" => (Sigma (fun i : ((Ix L × Ix M) × Fin (Deg L+Deg M+1)) × Ix R =>
  p4Q2PZ37AVD_Index (p4Q2PZ37AVI_Resolution.F (p4Q2PZ37AVW_leftHaar L M R q s) i)))
local notation "IR" => (Sigma (fun i : Ix L × ((Ix M × Ix R) × Fin (Deg M+Deg R+1)) =>
  p4Q2PZ37AVD_Index (p4Q2PZ37AVI_Resolution.F (p4Q2PZ37AVW_rightHaar L M R q s) i)))

def p4Q2PZ37AVX_block (η : Type) [DecidableEq η] : Matrix (IL × η) (IR × η) ℝ :=
  p4Q2PZ37AVK_lift η F

theorem p4Q2PZ37AVX_block_left (η : Type) [Fintype η] [DecidableEq η] :
    (p4Q2PZ37AVX_block L M R q s η).transpose * p4Q2PZ37AVX_block L M R q s η =
      @Matrix.diagonal (IR × η) ℝ (Classical.decEq _) _ (fun _ => 1) := by
  have h := p4Q2PZ37AVK_lift_left_inverse η F (p4Q2PZ37AVW_rotation_isometry L M R q s)
  refine h.trans ?_
  ext i j
  by_cases hEq : i=j
  · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_pos hEq]
  · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_neg hEq]

theorem p4Q2PZ37AVX_block_right (η : Type) [Fintype η] [DecidableEq η] :
    p4Q2PZ37AVX_block L M R q s η * (p4Q2PZ37AVX_block L M R q s η).transpose =
      @Matrix.diagonal (IL × η) ℝ (Classical.decEq _) _ (fun _ => 1) := by
  have h := p4Q2PZ37AVK_lift_right_inverse η F (p4Q2PZ37AVW_rotation_coisometry L M R q s)
  refine h.trans ?_
  ext i j
  by_cases hEq : i=j
  · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_pos hEq]
  · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_neg hEq]

variable {n p : ℕ} {η : Type}

def p4Q2PZ37AVX_leftSynthesis (C : η → Ctx a q n p) : Matrix (Word (n+p)) (IL × η) ℝ :=
  @p4Q2PZ37AVK_familyMatrix (a+q) (n+p) IL η (fun e => @p4Q2PZ37AVX_flatMap a q n p (C e)) FL

def p4Q2PZ37AVX_rightSynthesis (C : η → Ctx a q n p) : Matrix (Word (n+p)) (IR × η) ℝ :=
  @p4Q2PZ37AVK_familyMatrix (a+q) (n+p) IR η (fun e => @p4Q2PZ37AVX_flatMap a q n p (C e)) FR





local notation "BF" => (p4Q2PZ37AVX_block L M R q s η)

theorem p4Q2PZ37AVX_left_column_inter (C : η → Ctx a q n p) (i : _) (e : η) :
    IT n p ((Flat n p).symm (fun w => (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) w (i,e))) := by
  change IT n p ((Flat n p).symm (@p4Q2PZ37AVX_flatMap a q n p (C e) (fun w => FL w i)))
  rw [p4Q2PZ37AVX_flatMap_apply]
  exact p4Q2PZ37AVX_eval_inter (C e) _
    (p4Q2PZ37AVX_haar_column_inter (p4Q2PZ37AVI_fixedCut (p4Q2PZ37AVW_leftBase L M R) s) q s i)

theorem p4Q2PZ37AVX_right_column_inter (C : η → Ctx a q n p) (i : _) (e : η) :
    IT n p ((Flat n p).symm (fun w => (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) w (i,e))) := by
  change IT n p ((Flat n p).symm (@p4Q2PZ37AVX_flatMap a q n p (C e) (fun w => FR w i)))
  rw [p4Q2PZ37AVX_flatMap_apply]
  exact p4Q2PZ37AVX_eval_inter (C e) _
    (p4Q2PZ37AVX_haar_column_inter (p4Q2PZ37AVI_fixedCut (p4Q2PZ37AVW_rightBase L M R) s) q s i)

theorem p4Q2PZ37AVX_family_transport (C : η → Ctx a q n p) [Fintype η] [DecidableEq η] : (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) * BF = (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) := by
  exact p4Q2PZ37AVK_family_transport (n := a+q) (N := n+p) (ι := IL) (κ := IR) (η := η) (fun e => @p4Q2PZ37AVX_flatMap a q n p (C e)) FL FR
    (p4Q2PZ37AVW_rotation_image L M R q s) (p4Q2PZ37AVI_frame_gram _)

theorem p4Q2PZ37AVX_family_reverse (C : η → Ctx a q n p) [Fintype η] [DecidableEq η] : (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) * Matrix.transpose BF = (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) := by
  exact p4Q2PZ37AVK_reverse_transport (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) BF (p4Q2PZ37AVX_family_transport L M R q s C) (by
      refine (p4Q2PZ37AVX_block_right L M R q s η).trans ?_
      ext i j
      by_cases hEq : i=j
      · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_pos hEq]
      · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_neg hEq])

theorem p4Q2PZ37AVX_family_kernel (C : η → Ctx a q n p) [Fintype η] [DecidableEq η] :
    LinearMap.ker ((p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C)).mulVecLin = (LinearMap.ker ((p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C)).mulVecLin).comap (BF).mulVecLin := by
  exact p4Q2PZ37AVK_kernel_comap (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) BF (p4Q2PZ37AVX_family_transport L M R q s C)

theorem p4Q2PZ37AVX_family_range (C : η → Ctx a q n p) [Fintype η] [DecidableEq η] :
    LinearMap.range ((p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C)).mulVecLin = LinearMap.range ((p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C)).mulVecLin := by
  exact p4Q2PZ37AVK_range_eq (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) BF (p4Q2PZ37AVX_family_transport L M R q s C) (by
      refine (p4Q2PZ37AVX_block_right L M R q s η).trans ?_
      ext i j
      by_cases hEq : i=j
      · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_pos hEq]
      · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_neg hEq])

theorem p4Q2PZ37AVX_family_gram (C : η → Ctx a q n p) [Fintype η] [DecidableEq η] :
    Matrix.transpose (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) * (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) = Matrix.transpose BF * (Matrix.transpose (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) * (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C)) * BF := by
  exact p4Q2PZ37AVK_gram_transport (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) BF (p4Q2PZ37AVX_family_transport L M R q s C)

def p4Q2PZ37AVX_familyQuot (C : η → Ctx a q n p) [Fintype η] [DecidableEq η] :
    ((IR × η → ℝ) ⧸ LinearMap.ker ((p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C)).mulVecLin) ≃ₗ[ℝ] ((IL × η → ℝ) ⧸ LinearMap.ker ((p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C)).mulVecLin) :=
  p4Q2PZ37AVK_quotRecoupling (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) BF
    (p4Q2PZ37AVX_family_transport L M R q s C)
    (by
      refine (p4Q2PZ37AVX_block_left L M R q s η).trans ?_
      ext i j
      by_cases hEq : i=j
      · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_pos hEq]
      · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_neg hEq])
    (by
      refine (p4Q2PZ37AVX_block_right L M R q s η).trans ?_
      ext i j
      by_cases hEq : i=j
      · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_pos hEq]
      · simp only [Matrix.one_apply,Matrix.diagonal_apply,if_neg hEq])

theorem p4Q2PZ37AVX_family_quot_synthesis (C : η → Ctx a q n p) [Fintype η] [DecidableEq η] (x : _) :
    QS (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) (p4Q2PZ37AVX_familyQuot L M R q s C x)=QS (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) x := by
  exact p4Q2PZ37AVK_quotRecoupling_synthesis (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) BF _ _ _ x

theorem p4Q2PZ37AVX_family_quot_pair (C : η → Ctx a q n p) [Fintype η] [DecidableEq η] (x y : _) :
    p4Q2PZ37AVK_quotPair (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) (p4Q2PZ37AVX_familyQuot L M R q s C x)
      (p4Q2PZ37AVX_familyQuot L M R q s C y) = p4Q2PZ37AVK_quotPair (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) x y := by
  exact p4Q2PZ37AVK_quotRecoupling_pair (p4Q2PZ37AVX_leftSynthesis L M R q s (n := n) (p := p) (η := η) C) (p4Q2PZ37AVX_rightSynthesis L M R q s (n := n) (p := p) (η := η) C) BF _ _ _ x y

end Rotation
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_leftLinear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_rightLinear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_Context
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_depth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_eval_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_flatMap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_flatMap_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_resolution_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_resolution_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_haar_column_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_block_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_block_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_leftSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_rightSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_left_column_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_right_column_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_family_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_family_reverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_family_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_family_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_family_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_familyQuot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_family_quot_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVX_family_quot_pair
