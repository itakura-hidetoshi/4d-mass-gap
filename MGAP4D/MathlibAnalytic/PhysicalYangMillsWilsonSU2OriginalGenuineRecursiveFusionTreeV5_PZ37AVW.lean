import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineQuotientPentagonCoherenceV5_PZ37AVV
import Mathlib.Tactic

/-! AVW R1: genuine recursive fusion-tree resolutions and actual root
rotation on arbitrary subtrees, with Haar-frame quotient recoupling.
Identification with arbitrary sewn-generator context maps remains separate. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3000
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "P" => p4Q2PZ37AUS_channel
local notation "K" => p4Q2PZ37AVB_kron
local notation "Res" => p4Q2PZ37AVI_Resolution
local notation "Ten" => p4Q2PZ37AVI_tensor
local notation "All" => p4Q2PZ37AVI_allCuts
local notation "Root" => p4Q2PZ37AVI_fixedCut
local notation "Haar" => p4Q2PZ37AVI_haar
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
private abbrev AvwMat (n : ℕ) := Matrix (Word n) (Word n) ℝ
inductive p4Q2PZ37AVW_Tree : Type where
  | leaf : ℕ → ℕ → p4Q2PZ37AVW_Tree
  | node : p4Q2PZ37AVW_Tree → p4Q2PZ37AVW_Tree → p4Q2PZ37AVW_Tree
local notation "FT" => p4Q2PZ37AVW_Tree
def p4Q2PZ37AVW_degree : FT → ℕ
  | .leaf n _ => n
  | .node L R => p4Q2PZ37AVW_degree L + p4Q2PZ37AVW_degree R
local notation "Deg" => p4Q2PZ37AVW_degree
def p4Q2PZ37AVW_leaves : FT → List (ℕ × ℕ)
  | .leaf n s => [(n,s)]
  | .node L R => p4Q2PZ37AVW_leaves L ++ p4Q2PZ37AVW_leaves R
def p4Q2PZ37AVW_input : (t : FT) → AvwMat (Deg t)
  | .leaf n s => P n s
  | .node L R => K (Deg L) (Deg R) (p4Q2PZ37AVW_input L) (p4Q2PZ37AVW_input R)
local notation "Inp" => p4Q2PZ37AVW_input
def p4Q2PZ37AVW_Index : FT → Type
  | .leaf _ _ => Unit
  | .node L R => (p4Q2PZ37AVW_Index L × p4Q2PZ37AVW_Index R) × Fin (Deg L+Deg R+1)
local notation "Ix" => p4Q2PZ37AVW_Index
@[reducible]
def p4Q2PZ37AVW_finite : (t : FT) → Fintype (Ix t)
  | .leaf _ _ => inferInstanceAs (Fintype Unit)
  | .node L R => by
    letI : Fintype (Ix L) := p4Q2PZ37AVW_finite L
    letI : Fintype (Ix R) := p4Q2PZ37AVW_finite R
    exact inferInstanceAs (Fintype ((Ix L × Ix R) × Fin (Deg L+Deg R+1)))
@[reducible]
def p4Q2PZ37AVW_dec : (t : FT) → DecidableEq (Ix t)
  | .leaf _ _ => inferInstanceAs (DecidableEq Unit)
  | .node L R => by
    letI : DecidableEq (Ix L) := p4Q2PZ37AVW_dec L
    letI : DecidableEq (Ix R) := p4Q2PZ37AVW_dec R
    exact inferInstanceAs (DecidableEq ((Ix L × Ix R) × Fin (Deg L+Deg R+1)))
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
def p4Q2PZ37AVW_resolution : (t : FT) → Res (Deg t) (Ix t) (Inp t)
  | .leaf n s => p4Q2PZ37AVI_leaf n s
  | .node L R => All (Ten (p4Q2PZ37AVW_resolution L) (p4Q2PZ37AVW_resolution R))
local notation "Rsl" => p4Q2PZ37AVW_resolution
theorem p4Q2PZ37AVW_complete (t : FT) :
    (∑ i : Ix t, (Rsl t).F i) = Inp t := by
  exact (Rsl t).complete
theorem p4Q2PZ37AVW_orthogonal (t : FT) (i j : Ix t) :
    (Rsl t).F i * (Rsl t).F j = if i=j then (Rsl t).F j else 0 := by
  exact (Rsl t).mul i j
def p4Q2PZ37AVW_haar (t : FT) (q s : ℕ) :=
  Haar (Root (Rsl t) s) q s
theorem p4Q2PZ37AVW_haar_gram (t : FT) (q s : ℕ) :
    (UF (p4Q2PZ37AVW_haar t q s)).transpose * UF (p4Q2PZ37AVW_haar t q s) = 1 := by
  exact p4Q2PZ37AVI_frame_gram _
theorem p4Q2PZ37AVW_haar_project (t : FT) (q s : ℕ) :
    UF (p4Q2PZ37AVW_haar t q s) * (UF (p4Q2PZ37AVW_haar t q s)).transpose =
      p4Q2PZ37AVH_project (Deg t) q s (p4Q2PZ37AVI_cut (Deg t) (Inp t) s) := by
  exact p4Q2PZ37AVI_frame_project _
section Rotation
variable (L M R : FT)
local notation "a" => (Deg L)
local notation "b" => (Deg M)
local notation "c" => (Deg R)
local notation "A" => (Inp L)
local notation "B" => (Inp M)
local notation "C" => (Inp R)
theorem p4Q2PZ37AVW_rotation_leaves :
    p4Q2PZ37AVW_leaves (.node (.node L M) R) =
      p4Q2PZ37AVW_leaves (.node L (.node M R)) := by
  simp only [p4Q2PZ37AVW_leaves,List.append_assoc]
def p4Q2PZ37AVW_leftBase := Ten (All (Ten (Rsl L) (Rsl M))) (Rsl R)
def p4Q2PZ37AVW_rightBase :=
  p4Q2PZ37AVI_assocLeft a b c A B C (Ten (Rsl L) (All (Ten (Rsl M) (Rsl R))))
local notation "XL" => (p4Q2PZ37AVW_leftBase L M R)
local notation "XR" => (p4Q2PZ37AVW_rightBase L M R)
def p4Q2PZ37AVW_leftHaar (q s : ℕ) := Haar (Root XL s) q s
def p4Q2PZ37AVW_rightHaar (q s : ℕ) := Haar (Root XR s) q s
variable (q s : ℕ)
local notation "FL" => (UF (p4Q2PZ37AVW_leftHaar L M R q s))
local notation "FR" => (UF (p4Q2PZ37AVW_rightHaar L M R q s))
theorem p4Q2PZ37AVW_rotation_image : FL*Matrix.transpose FL=FR*Matrix.transpose FR := by
  rw [p4Q2PZ37AVI_frame_project,p4Q2PZ37AVI_frame_project]
def p4Q2PZ37AVW_rotation := O FL FR
theorem p4Q2PZ37AVW_rotation_reconstruct :
    FL * p4Q2PZ37AVW_rotation L M R q s = FR := by
  exact p4Q2PZ37AVH_overlap_reconstruct FL FR (p4Q2PZ37AVW_rotation_image L M R q s) (p4Q2PZ37AVI_frame_gram _)
theorem p4Q2PZ37AVW_rotation_isometry :
    (p4Q2PZ37AVW_rotation L M R q s).transpose * p4Q2PZ37AVW_rotation L M R q s = 1 := by
  exact p4Q2PZ37AVH_overlap_transpose_mul FL FR (p4Q2PZ37AVW_rotation_image L M R q s) (p4Q2PZ37AVI_frame_gram _)
theorem p4Q2PZ37AVW_rotation_coisometry :
    p4Q2PZ37AVW_rotation L M R q s * (p4Q2PZ37AVW_rotation L M R q s).transpose = 1 := by
  exact p4Q2PZ37AVH_overlap_mul_transpose FL FR (p4Q2PZ37AVI_frame_gram _) (p4Q2PZ37AVW_rotation_image L M R q s)
def p4Q2PZ37AVW_rotationQuot :=
  p4Q2PZ37AVK_quotRecoupling FL FR (p4Q2PZ37AVW_rotation L M R q s)
    (p4Q2PZ37AVW_rotation_reconstruct L M R q s)
    (p4Q2PZ37AVW_rotation_isometry L M R q s)
    (p4Q2PZ37AVW_rotation_coisometry L M R q s)
theorem p4Q2PZ37AVW_rotation_quot_synthesis (x : _) :
    QS FL (p4Q2PZ37AVW_rotationQuot L M R q s x)=QS FR x := by
  exact p4Q2PZ37AVK_quotRecoupling_synthesis FL FR (p4Q2PZ37AVW_rotation L M R q s) _ _ _ x
end Rotation
section Context
variable (L M R Z : FT)
local notation "XL" => (p4Q2PZ37AVW_leftBase L M R)
local notation "XR" => (p4Q2PZ37AVW_rightBase L M R)
def p4Q2PZ37AVW_liftLSource (q s : ℕ) := Haar (Root (Ten (All XL) (Rsl Z)) s) q s
def p4Q2PZ37AVW_liftLTarget (q s : ℕ) := Haar (Root (Ten (All XR) (Rsl Z)) s) q s
def p4Q2PZ37AVW_liftRSource (q s : ℕ) := Haar (Root (Ten (Rsl Z) (All XL)) s) q s
def p4Q2PZ37AVW_liftRTarget (q s : ℕ) := Haar (Root (Ten (Rsl Z) (All XR)) s) q s
variable (q s : ℕ)
local notation "UL" => (UF (p4Q2PZ37AVW_liftLSource L M R Z q s))
local notation "VL" => (UF (p4Q2PZ37AVW_liftLTarget L M R Z q s))
local notation "UR" => (UF (p4Q2PZ37AVW_liftRSource L M R Z q s))
local notation "VR" => (UF (p4Q2PZ37AVW_liftRTarget L M R Z q s))
theorem p4Q2PZ37AVW_liftL_image : UL*Matrix.transpose UL=VL*Matrix.transpose VL := by
  rw [p4Q2PZ37AVI_frame_project,p4Q2PZ37AVI_frame_project]
theorem p4Q2PZ37AVW_liftR_image : UR*Matrix.transpose UR=VR*Matrix.transpose VR := by
  rw [p4Q2PZ37AVI_frame_project,p4Q2PZ37AVI_frame_project]
theorem p4Q2PZ37AVW_liftL_reconstruct : UL*O UL VL=VL := by
  exact p4Q2PZ37AVH_overlap_reconstruct UL VL (p4Q2PZ37AVW_liftL_image L M R Z q s) (p4Q2PZ37AVI_frame_gram _)
theorem p4Q2PZ37AVW_liftR_reconstruct : UR*O UR VR=VR := by
  exact p4Q2PZ37AVH_overlap_reconstruct UR VR (p4Q2PZ37AVW_liftR_image L M R Z q s) (p4Q2PZ37AVI_frame_gram _)
end Context
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_Tree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_leaves
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_Index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_dec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_resolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_haar_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_haar_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rotation_leaves
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_leftBase
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rightBase
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_leftHaar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rightHaar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rotation_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rotation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rotation_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rotation_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rotation_coisometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rotationQuot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_rotation_quot_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_liftLSource
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_liftLTarget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_liftRSource
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_liftRTarget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_liftL_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_liftR_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_liftL_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVW_liftR_reconstruct
