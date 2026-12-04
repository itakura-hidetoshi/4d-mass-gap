import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineStructuralPathIndependenceV5_PZ37AWB
import Mathlib.Tactic

/-! Independent local resolution charts in arbitrary one-hole fusion contexts.
The root chart is the existing AVW rotation, and a depth-one chart is the
existing AVW left/right lift. Recursive tensor and channel cuts lift those
resolutions before any overlap is taken. Source and target chart indices need
not be identical to AWB global frame indices. Explicit orthogonal transitions
compare their transports, rather than identifying different frame gauges.
A factorization into prescribed numerical local F blocks without chart changes
is a further obligation, not assumed here. -/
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
local notation "Ten" => p4Q2PZ37AVI_tensor
local notation "All" => p4Q2PZ37AVI_allCuts
local notation "Root" => p4Q2PZ37AVI_fixedCut
local notation "Haar" => p4Q2PZ37AVI_haar
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
local notation "Frame" => p4Q2PZ37AVY_frame
local notation "Cut" => p4Q2PZ37AVY_cut
local notation "JH" => p4Q2PZ37AVH_project
local notation "Step" => p4Q2PZ37AWB_Step
local notation "SD" => p4Q2PZ37AWB_stepDegree
local notation "SM" => p4Q2PZ37AWB_stepMatrix
local notation "Path" => p4Q2PZ37AWB_Path
local notation "PD" => p4Q2PZ37AWB_pathDegree
local notation "PM" => p4Q2PZ37AWB_pathMatrix
local notation "HI" => p4Q2PZ37AWB_FrameIndex
local notation "RC" => p4Q2PZ37AWB_rowCast
local notation "Ctx" => p4Q2PZ37AVX_Context
local notation "FM" => p4Q2PZ37AVK_familyMatrix
local notation "Lift" => p4Q2PZ37AVK_lift
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec

inductive p4Q2PZ37AWC_Context : Type where
  | hole : p4Q2PZ37AWC_Context
  | left : p4Q2PZ37AWC_Context → FT → p4Q2PZ37AWC_Context
  | right : FT → p4Q2PZ37AWC_Context → p4Q2PZ37AWC_Context

local notation "HC" => p4Q2PZ37AWC_Context

def p4Q2PZ37AWC_fill : HC → FT → FT
  | .hole, t => t
  | .left C Z, t => .node (p4Q2PZ37AWC_fill C t) Z
  | .right Z C, t => .node Z (p4Q2PZ37AWC_fill C t)

local notation "Fill" => p4Q2PZ37AWC_fill

def p4Q2PZ37AWC_embed : (C : HC) → {t u : FT} → Step t u → Step (Fill C t) (Fill C u)
  | .hole, _, _, e => e
  | .left C Z, _, _, e => .left Z (p4Q2PZ37AWC_embed C e)
  | .right Z C, _, _, e => .right Z (p4Q2PZ37AWC_embed C e)

local notation "Embed" => p4Q2PZ37AWC_embed

def p4Q2PZ37AWC_chartIndex : HC → FT → Type → Type
  | .hole, _, ι => ι
  | .left C Z, t, ι =>
    (p4Q2PZ37AWC_chartIndex C t ι × Fin (Deg (Fill C t)+1)) × Ix Z
  | .right Z C, t, ι =>
    Ix Z × (p4Q2PZ37AWC_chartIndex C t ι × Fin (Deg (Fill C t)+1))

local notation "CI" => p4Q2PZ37AWC_chartIndex

@[reducible]
def p4Q2PZ37AWC_finite (t : FT) (ι : Type) [Fintype ι] :
    (C : HC) → Fintype (CI C t ι)
  | .hole => inferInstanceAs (Fintype ι)
  | .left C Z => by
    letI : Fintype (CI C t ι) := p4Q2PZ37AWC_finite t ι C
    exact inferInstanceAs (Fintype ((CI C t ι × Fin (Deg (Fill C t)+1)) × Ix Z))
  | .right Z C => by
    letI : Fintype (CI C t ι) := p4Q2PZ37AWC_finite t ι C
    exact inferInstanceAs (Fintype (Ix Z × (CI C t ι × Fin (Deg (Fill C t)+1))))

@[reducible]
def p4Q2PZ37AWC_dec (t : FT) (ι : Type) [DecidableEq ι] :
    (C : HC) → DecidableEq (CI C t ι)
  | .hole => inferInstanceAs (DecidableEq ι)
  | .left C Z => by
    letI : DecidableEq (CI C t ι) := p4Q2PZ37AWC_dec t ι C
    exact inferInstanceAs (DecidableEq ((CI C t ι × Fin (Deg (Fill C t)+1)) × Ix Z))
  | .right Z C => by
    letI : DecidableEq (CI C t ι) := p4Q2PZ37AWC_dec t ι C
    exact inferInstanceAs (DecidableEq (Ix Z × (CI C t ι × Fin (Deg (Fill C t)+1))))

attribute [local instance] p4Q2PZ37AWC_finite p4Q2PZ37AWC_dec

def p4Q2PZ37AWC_liftResolution (t : FT) {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Res (Deg t) ι (Inp t)) :
    (C : HC) → Res (Deg (Fill C t)) (CI C t ι) (Inp (Fill C t))
  | .hole => X
  | .left C Z => Ten (All (p4Q2PZ37AWC_liftResolution t X C)) (Rsl Z)
  | .right Z C => Ten (Rsl Z) (All (p4Q2PZ37AWC_liftResolution t X C))

local notation "LR" => p4Q2PZ37AWC_liftResolution

def p4Q2PZ37AWC_leftTree (L M R : FT) : FT := .node (.node L M) R
def p4Q2PZ37AWC_rightTree (L M R : FT) : FT := .node L (.node M R)

local notation "LT" => p4Q2PZ37AWC_leftTree
local notation "RT" => p4Q2PZ37AWC_rightTree

section Local
variable (C : HC) (L M R : FT) (q s : ℕ)
local notation "T0" => (Fill C (LT L M R))
local notation "T1" => (Fill C (RT L M R))
local notation "E" => (Embed C (p4Q2PZ37AWB_Step.root L M R))

def p4Q2PZ37AWC_leftChart :=
  Haar (Root (LR (LT L M R) (p4Q2PZ37AVW_leftBase L M R) C) s) q s

def p4Q2PZ37AWC_rightChart :=
  Haar (Root (LR (LT L M R) (p4Q2PZ37AVW_rightBase L M R) C) s) q s

local notation "XL" => (p4Q2PZ37AWC_leftChart C L M R q s)
local notation "XR" => (p4Q2PZ37AWC_rightChart C L M R q s)
local notation "UL" => (UF XL)
local notation "UR" => (UF XR)

theorem p4Q2PZ37AWC_left_project :
    UL * Matrix.transpose UL = JH (Deg T0) q s (Cut T0 s) := by
  exact p4Q2PZ37AVI_frame_project XL

theorem p4Q2PZ37AWC_right_project :
    UR * Matrix.transpose UR = JH (Deg T0) q s (Cut T0 s) := by
  exact p4Q2PZ37AVI_frame_project XR

def p4Q2PZ37AWC_localMatrix := O UL UR

theorem p4Q2PZ37AWC_local_reconstruct :
    UL * p4Q2PZ37AWC_localMatrix C L M R q s = UR := by
  exact p4Q2PZ37AVH_overlap_reconstruct UL UR
    ((p4Q2PZ37AWC_left_project C L M R q s).trans
      (p4Q2PZ37AWC_right_project C L M R q s).symm)
    (p4Q2PZ37AVI_frame_gram XR)

theorem p4Q2PZ37AWC_local_isometry :
    (p4Q2PZ37AWC_localMatrix C L M R q s).transpose *
      p4Q2PZ37AWC_localMatrix C L M R q s = 1 := by
  exact p4Q2PZ37AVH_overlap_transpose_mul UL UR
    ((p4Q2PZ37AWC_left_project C L M R q s).trans
      (p4Q2PZ37AWC_right_project C L M R q s).symm)
    (p4Q2PZ37AVI_frame_gram XR)

theorem p4Q2PZ37AWC_local_coisometry :
    p4Q2PZ37AWC_localMatrix C L M R q s *
      (p4Q2PZ37AWC_localMatrix C L M R q s).transpose = 1 := by
  exact p4Q2PZ37AVH_overlap_mul_transpose UL UR
    (p4Q2PZ37AVI_frame_gram XL)
    ((p4Q2PZ37AWC_left_project C L M R q s).trans
      (p4Q2PZ37AWC_right_project C L M R q s).symm)

local notation "UG" => (Frame T0 q s)
local notation "VG" => (@p4Q2PZ37AWB_aligned T0 T1 (SD E) q s)

def p4Q2PZ37AWC_sourceGauge := O UG UL
def p4Q2PZ37AWC_targetGauge := O UR VG

theorem p4Q2PZ37AWC_source_reconstruct :
    UG * p4Q2PZ37AWC_sourceGauge C L M R q s = UL := by
  exact p4Q2PZ37AVH_overlap_reconstruct UG UL
    ((p4Q2PZ37AVY_frame_project T0 q s).trans
      (p4Q2PZ37AWC_left_project C L M R q s).symm)
    (p4Q2PZ37AVI_frame_gram XL)

theorem p4Q2PZ37AWC_target_reconstruct :
    UR * p4Q2PZ37AWC_targetGauge C L M R q s = VG := by
  exact p4Q2PZ37AVH_overlap_reconstruct UR VG
    ((p4Q2PZ37AWC_right_project C L M R q s).trans
      (@p4Q2PZ37AWB_aligned_project T0 T1 (SD E) q s
        (p4Q2PZ37AWB_step_input E)).symm)
    (@p4Q2PZ37AWB_aligned_gram T0 T1 (SD E) q s)

theorem p4Q2PZ37AWC_source_isometry :
    (p4Q2PZ37AWC_sourceGauge C L M R q s).transpose *
      p4Q2PZ37AWC_sourceGauge C L M R q s = 1 := by
  exact p4Q2PZ37AVH_overlap_transpose_mul UG UL
    ((p4Q2PZ37AVY_frame_project T0 q s).trans
      (p4Q2PZ37AWC_left_project C L M R q s).symm)
    (p4Q2PZ37AVI_frame_gram XL)

theorem p4Q2PZ37AWC_source_coisometry :
    p4Q2PZ37AWC_sourceGauge C L M R q s *
      (p4Q2PZ37AWC_sourceGauge C L M R q s).transpose = 1 := by
  exact p4Q2PZ37AVH_overlap_mul_transpose UG UL
    (p4Q2PZ37AVY_frame_gram T0 q s)
    ((p4Q2PZ37AVY_frame_project T0 q s).trans
      (p4Q2PZ37AWC_left_project C L M R q s).symm)

theorem p4Q2PZ37AWC_target_isometry :
    (p4Q2PZ37AWC_targetGauge C L M R q s).transpose *
      p4Q2PZ37AWC_targetGauge C L M R q s = 1 := by
  exact p4Q2PZ37AVH_overlap_transpose_mul UR VG
    ((p4Q2PZ37AWC_right_project C L M R q s).trans
      (@p4Q2PZ37AWB_aligned_project T0 T1 (SD E) q s
        (p4Q2PZ37AWB_step_input E)).symm)
    (@p4Q2PZ37AWB_aligned_gram T0 T1 (SD E) q s)

theorem p4Q2PZ37AWC_target_coisometry :
    p4Q2PZ37AWC_targetGauge C L M R q s *
      (p4Q2PZ37AWC_targetGauge C L M R q s).transpose = 1 := by
  exact p4Q2PZ37AVH_overlap_mul_transpose UR VG
    (p4Q2PZ37AVI_frame_gram XR)
    ((p4Q2PZ37AWC_right_project C L M R q s).trans
      (@p4Q2PZ37AWB_aligned_project T0 T1 (SD E) q s
        (p4Q2PZ37AWB_step_input E)).symm)

def p4Q2PZ37AWC_forwardMatrix : Matrix (HI T0 q s) (HI T1 q s) ℝ :=
  p4Q2PZ37AWC_sourceGauge C L M R q s *
    p4Q2PZ37AWC_localMatrix C L M R q s *
    p4Q2PZ37AWC_targetGauge C L M R q s

theorem p4Q2PZ37AWC_forward_eq :
    p4Q2PZ37AWC_forwardMatrix C L M R q s = SM E q s := by
  unfold p4Q2PZ37AWC_forwardMatrix p4Q2PZ37AWC_sourceGauge
    p4Q2PZ37AWC_localMatrix p4Q2PZ37AWC_targetGauge p4Q2PZ37AWB_stepMatrix
  rw [p4Q2PZ37AVI_overlap_comp UG UL UR
    ((p4Q2PZ37AWC_left_project C L M R q s).trans
      (p4Q2PZ37AWC_right_project C L M R q s).symm)
    (p4Q2PZ37AVI_frame_gram XR)]
  exact p4Q2PZ37AVI_overlap_comp UG UR VG
    ((p4Q2PZ37AWC_right_project C L M R q s).trans
      (@p4Q2PZ37AWB_aligned_project T0 T1 (SD E) q s
        (p4Q2PZ37AWB_step_input E)).symm)
    (@p4Q2PZ37AWB_aligned_gram T0 T1 (SD E) q s)

end Local

theorem p4Q2PZ37AWC_root_chart (L M R : FT) (q s : ℕ) :
    p4Q2PZ37AWC_localMatrix .hole L M R q s =
      p4Q2PZ37AVW_rotation L M R q s := by
  rfl

theorem p4Q2PZ37AWC_left_chart (L M R Z : FT) (q s : ℕ) :
    p4Q2PZ37AWC_localMatrix (.left .hole Z) L M R q s =
      O (UF (p4Q2PZ37AVW_liftLSource L M R Z q s))
        (UF (p4Q2PZ37AVW_liftLTarget L M R Z q s)) := by
  rfl

theorem p4Q2PZ37AWC_right_chart (L M R Z : FT) (q s : ℕ) :
    p4Q2PZ37AWC_localMatrix (.right Z .hole) L M R q s =
      O (UF (p4Q2PZ37AVW_liftRSource L M R Z q s))
        (UF (p4Q2PZ37AVW_liftRTarget L M R Z q s)) := by
  rfl

theorem p4Q2PZ37AWC_cast_overlap_swap {a b : ℕ} (h : a=b) {ι κ : Type}
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) κ ℝ) :
    (O U (RC h.symm V)).transpose = O V (RC h U) := by
  cases h
  change (U.transpose*V).transpose = V.transpose*U
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]

theorem p4Q2PZ37AWC_reverse_matrix {t u : FT} (e : Step t u) (q s : ℕ) :
    SM (.reverse e) q s = (SM e q s).transpose := by
  exact (p4Q2PZ37AWC_cast_overlap_swap
    (congrArg (fun n : ℕ => n+q) (SD e)) (Frame t q s) (Frame u q s)).symm

inductive p4Q2PZ37AWC_Route : FT → FT → Type where
  | forward (C : HC) (L M R : FT) :
      p4Q2PZ37AWC_Route (Fill C (LT L M R)) (Fill C (RT L M R))
  | backward (C : HC) (L M R : FT) :
      p4Q2PZ37AWC_Route (Fill C (RT L M R)) (Fill C (LT L M R))

local notation "Route" => p4Q2PZ37AWC_Route

def p4Q2PZ37AWC_routeLeft (Z : FT) :
    {t u : FT} → Route t u → Route (.node t Z) (.node u Z) :=
  fun {t u} r => match r with
  | .forward C L M R => .forward (.left C Z) L M R
  | .backward C L M R => .backward (.left C Z) L M R

def p4Q2PZ37AWC_routeRight (Z : FT) :
    {t u : FT} → Route t u → Route (.node Z t) (.node Z u)
  | _,_,.forward C L M R => .forward (.right Z C) L M R
  | _,_,.backward C L M R => .backward (.right Z C) L M R

def p4Q2PZ37AWC_routeReverse : {t u : FT} → Route t u → Route u t
  | _,_,.forward C L M R => .backward C L M R
  | _,_,.backward C L M R => .forward C L M R

def p4Q2PZ37AWC_normalize : {t u : FT} → Step t u → Route t u
  | _,_,.root L M R => .forward .hole L M R
  | _,_,.left Z e => p4Q2PZ37AWC_routeLeft Z (p4Q2PZ37AWC_normalize e)
  | _,_,.right Z e => p4Q2PZ37AWC_routeRight Z (p4Q2PZ37AWC_normalize e)
  | _,_,.reverse e => p4Q2PZ37AWC_routeReverse (p4Q2PZ37AWC_normalize e)

def p4Q2PZ37AWC_routeStep : {t u : FT} → Route t u → Step t u
  | _,_,.forward C L M R => Embed C (.root L M R)
  | _,_,.backward C L M R => .reverse (Embed C (.root L M R))

def p4Q2PZ37AWC_routeMatrix (q s : ℕ) :
    {t u : FT} → Route t u → Matrix (HI t q s) (HI u q s) ℝ
  | _,_,.forward C L M R => p4Q2PZ37AWC_forwardMatrix C L M R q s
  | _,_,.backward C L M R => (p4Q2PZ37AWC_forwardMatrix C L M R q s).transpose

local notation "RM" => p4Q2PZ37AWC_routeMatrix
local notation "Norm" => p4Q2PZ37AWC_normalize

theorem p4Q2PZ37AWC_route_eq {t u : FT} (r : Route t u) (q s : ℕ) :
    RM q s r = SM (p4Q2PZ37AWC_routeStep r) q s := by
  cases r with
  | forward C L M R => exact p4Q2PZ37AWC_forward_eq C L M R q s
  | backward C L M R =>
    change (p4Q2PZ37AWC_forwardMatrix C L M R q s).transpose =
      SM (.reverse (Embed C (.root L M R))) q s
    exact (congrArg (fun F : Matrix (HI (Fill C (LT L M R)) q s)
        (HI (Fill C (RT L M R)) q s) ℝ => F.transpose)
      (p4Q2PZ37AWC_forward_eq C L M R q s)).trans
      (p4Q2PZ37AWC_reverse_matrix (Embed C (.root L M R)) q s).symm

theorem p4Q2PZ37AWC_step_eq {t u : FT} (e : Step t u) (q s : ℕ) :
    RM q s (Norm e) = SM e q s := by
  calc
    _ = SM (p4Q2PZ37AWC_routeStep (Norm e)) q s :=
      p4Q2PZ37AWC_route_eq (Norm e) q s
    _ = _ := by rfl

def p4Q2PZ37AWC_localPathMatrix (q s : ℕ) :
    {t u : FT} → Path t u → Matrix (HI t q s) (HI u q s) ℝ
  | _,_,.nil _ => 1
  | _,_,.cons e p => RM q s (Norm e) * p4Q2PZ37AWC_localPathMatrix q s p

local notation "LM" => p4Q2PZ37AWC_localPathMatrix

theorem p4Q2PZ37AWC_path_eq {t u : FT} (q s : ℕ) (p : Path t u) :
    LM q s p = PM q s p := by
  induction p with
  | nil t => rfl
  | cons e p ih =>
    change RM q s (Norm e) * LM q s p = SM e q s * PM q s p
    rw [p4Q2PZ37AWC_step_eq e q s,ih]

theorem p4Q2PZ37AWC_path_independent {t u : FT} (q s : ℕ) (p p' : Path t u) :
    LM q s p = LM q s p' := by
  exact (p4Q2PZ37AWC_path_eq q s p).trans
    ((p4Q2PZ37AWB_path_independent q s p p').trans
      (p4Q2PZ37AWC_path_eq q s p').symm)

theorem p4Q2PZ37AWC_path_reconstruct {t u : FT} (q s : ℕ) (p : Path t u) :
    Frame t q s * LM q s p = @p4Q2PZ37AWB_aligned t u (PD p) q s := by
  rw [p4Q2PZ37AWC_path_eq q s p]
  exact p4Q2PZ37AWB_path_reconstruct q s p

theorem p4Q2PZ37AWC_path_isometry {t u : FT} (q s : ℕ) (p : Path t u) :
    (LM q s p).transpose * LM q s p = 1 := by
  rw [p4Q2PZ37AWC_path_eq q s p]
  exact p4Q2PZ37AWB_path_isometry q s p

theorem p4Q2PZ37AWC_path_coisometry {t u : FT} (q s : ℕ) (p : Path t u) :
    LM q s p * (LM q s p).transpose = 1 := by
  rw [p4Q2PZ37AWC_path_eq q s p]
  exact p4Q2PZ37AWB_path_coisometry q s p

theorem p4Q2PZ37AWC_family_transport {t u : FT} (q s n v : ℕ) {η : Type}
    [Fintype η] [DecidableEq η] (C : η → Ctx (Deg t) q n v) (p : Path t u) :
    FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (Frame t q s) * Lift η (LM q s p) =
      FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (@p4Q2PZ37AWB_aligned t u (PD p) q s) := by
  rw [p4Q2PZ37AWC_path_eq q s p]
  exact p4Q2PZ37AWB_path_family_transport q s n v C p

def p4Q2PZ37AWC_pathQuot {t u : FT} (q s n v : ℕ) {η : Type}
    [Fintype η] [DecidableEq η] (C : η → Ctx (Deg t) q n v) (p : Path t u) :=
  p4Q2PZ37AVK_quotRecoupling
    (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (Frame t q s))
    (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (@p4Q2PZ37AWB_aligned t u (PD p) q s))
    (Lift η (LM q s p))
    (p4Q2PZ37AWC_family_transport q s n v C p)
    (p4Q2PZ37AVK_lift_left_inverse η _ (p4Q2PZ37AWC_path_isometry q s p))
    (p4Q2PZ37AVK_lift_right_inverse η _ (p4Q2PZ37AWC_path_coisometry q s p))

theorem p4Q2PZ37AWC_quot_synthesis {t u : FT} (q s n v : ℕ) {η : Type}
    [Fintype η] [DecidableEq η] (C : η → Ctx (Deg t) q n v) (p : Path t u) (x : _) :
    QS (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (Frame t q s))
      (p4Q2PZ37AWC_pathQuot q s n v C p x) =
      QS (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (@p4Q2PZ37AWB_aligned t u (PD p) q s)) x := by
  exact p4Q2PZ37AVK_quotRecoupling_synthesis _ _ _ _ _ _ x

theorem p4Q2PZ37AWC_quot_eq {t u : FT} (q s n v : ℕ) {η : Type}
    [Fintype η] [DecidableEq η] (C : η → Ctx (Deg t) q n v) (p : Path t u) (x : _) :
    p4Q2PZ37AWC_pathQuot q s n v C p x =
      p4Q2PZ37AWB_pathQuot q s n v C p x := by
  apply p4Q2PZ37AVK_quotSynthesis_injective
    (FM (fun e => p4Q2PZ37AVX_flatMap (C e)) (Frame t q s))
  exact (p4Q2PZ37AWC_quot_synthesis q s n v C p x).trans
    (p4Q2PZ37AWB_path_quot_synthesis q s n v C p x).symm

theorem p4Q2PZ37AWC_quot_independent {t u : FT} (q s n v : ℕ) {η : Type}
    [Fintype η] [DecidableEq η] (C : η → Ctx (Deg t) q n v) (p p' : Path t u) (x : _) :
    p4Q2PZ37AWC_pathQuot q s n v C p x =
      p4Q2PZ37AWC_pathQuot q s n v C p' x := by
  exact (p4Q2PZ37AWC_quot_eq q s n v C p x).trans
    ((p4Q2PZ37AWB_path_quot_independent q s n v C p p' x).trans
      (p4Q2PZ37AWC_quot_eq q s n v C p' x).symm)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_Context
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_fill
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_chartIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_dec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_liftResolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_leftTree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_rightTree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_leftChart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_rightChart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_left_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_right_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_localMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_local_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_local_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_local_coisometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_sourceGauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_targetGauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_source_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_target_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_source_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_source_coisometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_target_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_target_coisometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_forwardMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_forward_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_root_chart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_left_chart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_right_chart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_cast_overlap_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_reverse_matrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_Route
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_routeLeft
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_routeRight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_routeReverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_normalize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_routeStep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_routeMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_route_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_step_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_localPathMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_path_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_path_independent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_path_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_path_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_path_coisometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_family_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_pathQuot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_quot_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_quot_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWC_quot_independent
