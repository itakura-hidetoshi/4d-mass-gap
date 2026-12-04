import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineFiveEdgeQuotientCommonImageV5_PZ37AVU
import Mathlib.Tactic

/-! AVV: compose the five genuine AVU quotient recouplings with explicit
changes of presentation at their common vertices. Prove the resulting
pentagon by both common-image transport and the genuine AVI frame
pentagon. No identification of the distinct coefficient kernels is
assumed. Every map acts on the actual finite sewn quotient families. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 3000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "JH" => p4Q2PZ37AVH_project
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap

section Image
variable {ρ κ τIdx : Type} [Fintype ρ] [Fintype κ] [Fintype τIdx]

theorem p4Q2PZ37AVV_frame_idempotent [DecidableEq κ]
    (P : Matrix ρ ρ ℝ) (U : Matrix ρ κ ℝ)
    (hp : U*U.transpose=P) (hg : U.transpose*U=1) : P*P=P := by
  calc
    P*P = (U*U.transpose)*(U*U.transpose) := by rw [hp]
    _ = U*(U.transpose*U)*U.transpose := by simp only [Matrix.mul_assoc]
    _ = P := by rw [hg,Matrix.mul_one,hp]

theorem p4Q2PZ37AVV_range_fixed (P : Matrix ρ ρ ℝ) (hp : P*P=P)
    (y : LinearMap.range P.mulVecLin) : P.mulVec (y : ρ → ℝ)=(y : ρ → ℝ) := by
  obtain ⟨w,hw⟩ := y.property
  change P.mulVec w=(y : ρ → ℝ) at hw
  calc
    _ = P.mulVec (P.mulVec w) := congrArg (fun z => P.mulVec z) hw.symm
    _ = P.mulVec w := by rw [Matrix.mulVec_mulVec,hp]
    _ = _ := hw

variable {V W : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W]

def p4Q2PZ37AVV_coordinate (P : Matrix ρ ρ ℝ) (U : Matrix ρ κ ℝ)
    (E : V ≃ₗ[ℝ] LinearMap.range P.mulVecLin) : V →ₗ[ℝ] (κ → ℝ) :=
  U.transpose.mulVecLin.comp ((LinearMap.range P.mulVecLin).subtype.comp E.toLinearMap)

theorem p4Q2PZ37AVV_coordinate_reconstruct [DecidableEq κ]
    (P : Matrix ρ ρ ℝ) (U : Matrix ρ κ ℝ)
    (E : V ≃ₗ[ℝ] LinearMap.range P.mulVecLin)
    (hp : U*U.transpose=P) (hg : U.transpose*U=1) (x : V) :
    U.mulVec (p4Q2PZ37AVV_coordinate P U E x)=(E x : ρ → ℝ) := by
  change U.mulVec (U.transpose.mulVec (E x : ρ → ℝ))=(E x : ρ → ℝ)
  rw [Matrix.mulVec_mulVec,hp]
  exact p4Q2PZ37AVV_range_fixed P (p4Q2PZ37AVV_frame_idempotent P U hp hg) (E x)

theorem p4Q2PZ37AVV_coordinate_injective [DecidableEq κ]
    (P : Matrix ρ ρ ℝ) (U : Matrix ρ κ ℝ)
    (E : V ≃ₗ[ℝ] LinearMap.range P.mulVecLin)
    (hp : U*U.transpose=P) (hg : U.transpose*U=1) :
    Function.Injective (p4Q2PZ37AVV_coordinate P U E) := by
  intro x y h
  apply E.injective
  apply Subtype.ext
  calc
    (E x : ρ → ℝ) = U.mulVec (p4Q2PZ37AVV_coordinate P U E x) :=
      (p4Q2PZ37AVV_coordinate_reconstruct P U E hp hg x).symm
    _ = U.mulVec (p4Q2PZ37AVV_coordinate P U E y) := congrArg (fun z => U.mulVec z) h
    _ = (E y : ρ → ℝ) := p4Q2PZ37AVV_coordinate_reconstruct P U E hp hg y

theorem p4Q2PZ37AVV_coordinate_surjective [DecidableEq κ]
    (P : Matrix ρ ρ ℝ) (U : Matrix ρ κ ℝ)
    (E : V ≃ₗ[ℝ] LinearMap.range P.mulVecLin)
    (hp : U*U.transpose=P) (hg : U.transpose*U=1) :
    Function.Surjective (p4Q2PZ37AVV_coordinate P U E) := by
  intro z
  have hfix : P.mulVec (U.mulVec z)=U.mulVec z := by
    rw [← hp,Matrix.mulVec_mulVec,Matrix.mul_assoc,hg,Matrix.mul_one]
  let y : LinearMap.range P.mulVecLin := ⟨U.mulVec z,⟨U.mulVec z,hfix⟩⟩
  refine ⟨E.symm y,?_⟩
  change U.transpose.mulVec (E (E.symm y) : ρ → ℝ)=z
  rw [LinearEquiv.apply_symm_apply]
  change U.transpose.mulVec (U.mulVec z)=z
  rw [Matrix.mulVec_mulVec,hg,Matrix.one_mulVec]

omit [Fintype κ] in
theorem p4Q2PZ37AVV_coordinate_transport [DecidableEq τIdx]
    (P : Matrix ρ ρ ℝ) (U : Matrix ρ κ ℝ) (B : Matrix ρ τIdx ℝ)
    (L : V ≃ₗ[ℝ] LinearMap.range P.mulVecLin)
    (R : W ≃ₗ[ℝ] LinearMap.range P.mulVecLin)
    (F : W ≃ₗ[ℝ] V) (x : W)
    (hp : B*B.transpose=P) (hg : B.transpose*B=1)
    (h : L (F x)=R x) :
    p4Q2PZ37AVV_coordinate P U L (F x)=
      (U.transpose*B).mulVec (p4Q2PZ37AVV_coordinate P B R x) := by
  change U.transpose.mulVec (L (F x) : ρ → ℝ)=
    (U.transpose*B).mulVec (B.transpose.mulVec (R x : ρ → ℝ))
  rw [h]
  have hf : (B*B.transpose).mulVec (R x : ρ → ℝ)=(R x : ρ → ℝ) := by
    rw [hp]
    exact p4Q2PZ37AVV_range_fixed P (p4Q2PZ37AVV_frame_idempotent P B hp hg) (R x)
  calc
    _ = U.transpose.mulVec ((B*B.transpose).mulVec (R x : ρ → ℝ)) :=
      congrArg (fun z => U.transpose.mulVec z) hf.symm
    _ = (U.transpose*(B*B.transpose)).mulVec (R x : ρ → ℝ) :=
      Matrix.mulVec_mulVec _ _ _
    _ = ((U.transpose*B)*B.transpose).mulVec (R x : ρ → ℝ) := by rw [Matrix.mul_assoc]
    _ = _ := (Matrix.mulVec_mulVec _ _ _).symm

end Image

section Genuine
variable (a b c d q j k l m s : ℕ)
local notation "Tot" => (JH (a+b+c+d) q s (p4Q2PZ37AVI_total a b c d j k l m s))

def p4Q2PZ37AVV_vertex1 :=
  p4Q2PZ37AVU_left12 a b c d q j k l m s

local notation "E1" => (p4Q2PZ37AVV_vertex1 a b c d q j k l m s)
def p4Q2PZ37AVV_vertex2 :=
  p4Q2PZ37AVU_right12 a b c d q j k l m s

local notation "E2" => (p4Q2PZ37AVV_vertex2 a b c d q j k l m s)
def p4Q2PZ37AVV_vertex3 :=
  p4Q2PZ37AVU_right23 a b c d q j k l m s

local notation "E3" => (p4Q2PZ37AVV_vertex3 a b c d q j k l m s)
def p4Q2PZ37AVV_vertex4 :=
  p4Q2PZ37AVU_right34 a b c d q j k l m s

local notation "E4" => (p4Q2PZ37AVV_vertex4 a b c d q j k l m s)
def p4Q2PZ37AVV_vertex5 :=
  p4Q2PZ37AVU_right45 a b c d q j k l m s

local notation "E5" => (p4Q2PZ37AVV_vertex5 a b c d q j k l m s)

local notation "A12" => (p4Q2PZ37AVU_edge12 a b c d q j k l m s)
local notation "A23" => (p4Q2PZ37AVU_edge23 a b c d q j k l m s)
local notation "A34" => (p4Q2PZ37AVU_edge34 a b c d q j k l m s)
local notation "A45" => (p4Q2PZ37AVU_edge45 a b c d q j k l m s)
local notation "A15" => (p4Q2PZ37AVU_edge15 a b c d q j k l m s)
local notation "L15" => (p4Q2PZ37AVU_left15 a b c d q j k l m s)
local notation "L23" => (p4Q2PZ37AVU_left23 a b c d q j k l m s)
local notation "L34" => (p4Q2PZ37AVU_left34 a b c d q j k l m s)
local notation "L45" => (p4Q2PZ37AVU_left45 a b c d q j k l m s)
local notation "R15" => (p4Q2PZ37AVU_right15 a b c d q j k l m s)

def p4Q2PZ37AVV_bridge1 :=
  p4Q2PZ37AVU_changePresentation E1 L15

local notation "B1" => (p4Q2PZ37AVV_bridge1 a b c d q j k l m s)
theorem p4Q2PZ37AVV_bridge1_image (x : _) :
    E1 (B1 x)=L15 x := by
  exact p4Q2PZ37AVU_presentation_image E1 L15 x

def p4Q2PZ37AVV_bridge2 :=
  p4Q2PZ37AVU_changePresentation E2 L23

local notation "B2" => (p4Q2PZ37AVV_bridge2 a b c d q j k l m s)
theorem p4Q2PZ37AVV_bridge2_image (x : _) :
    E2 (B2 x)=L23 x := by
  exact p4Q2PZ37AVU_presentation_image E2 L23 x

def p4Q2PZ37AVV_bridge3 :=
  p4Q2PZ37AVU_changePresentation E3 L34

local notation "B3" => (p4Q2PZ37AVV_bridge3 a b c d q j k l m s)
theorem p4Q2PZ37AVV_bridge3_image (x : _) :
    E3 (B3 x)=L34 x := by
  exact p4Q2PZ37AVU_presentation_image E3 L34 x

def p4Q2PZ37AVV_bridge4 :=
  p4Q2PZ37AVU_changePresentation E4 L45

local notation "B4" => (p4Q2PZ37AVV_bridge4 a b c d q j k l m s)
theorem p4Q2PZ37AVV_bridge4_image (x : _) :
    E4 (B4 x)=L45 x := by
  exact p4Q2PZ37AVU_presentation_image E4 L45 x

def p4Q2PZ37AVV_bridge5 :=
  p4Q2PZ37AVU_changePresentation R15 E5

local notation "B5" => (p4Q2PZ37AVV_bridge5 a b c d q j k l m s)
theorem p4Q2PZ37AVV_bridge5_image (x : _) :
    R15 (B5 x)=E5 x := by
  exact p4Q2PZ37AVU_presentation_image R15 E5 x

def p4Q2PZ37AVV_edge12 :=
  A12

local notation "F12" => (p4Q2PZ37AVV_edge12 a b c d q j k l m s)
def p4Q2PZ37AVV_edge23 :=
  LinearEquiv.trans A23 B2

local notation "F23" => (p4Q2PZ37AVV_edge23 a b c d q j k l m s)
def p4Q2PZ37AVV_edge34 :=
  LinearEquiv.trans A34 B3

local notation "F34" => (p4Q2PZ37AVV_edge34 a b c d q j k l m s)
def p4Q2PZ37AVV_edge45 :=
  LinearEquiv.trans A45 B4

local notation "F45" => (p4Q2PZ37AVV_edge45 a b c d q j k l m s)
def p4Q2PZ37AVV_edge15 :=
  LinearEquiv.trans B5 (LinearEquiv.trans A15 B1)

local notation "F15" => (p4Q2PZ37AVV_edge15 a b c d q j k l m s)
def p4Q2PZ37AVV_edge54 :=
  LinearEquiv.symm F45

local notation "F54" => (p4Q2PZ37AVV_edge54 a b c d q j k l m s)
def p4Q2PZ37AVV_edge43 :=
  LinearEquiv.symm F34

local notation "F43" => (p4Q2PZ37AVV_edge43 a b c d q j k l m s)

theorem p4Q2PZ37AVV_edge12_image (x : _) : E1 (F12 x)=E2 x := by
  exact p4Q2PZ37AVU_presentation_image E1 E2 x

theorem p4Q2PZ37AVV_edge23_image (x : _) : E2 (F23 x)=E3 x := by
  calc
    _ = L23 (A23 x) := p4Q2PZ37AVV_bridge2_image a b c d q j k l m s (A23 x)
    _ = _ := p4Q2PZ37AVU_presentation_image L23 E3 x

theorem p4Q2PZ37AVV_edge34_image (x : _) : E3 (F34 x)=E4 x := by
  calc
    _ = L34 (A34 x) := p4Q2PZ37AVV_bridge3_image a b c d q j k l m s (A34 x)
    _ = _ := p4Q2PZ37AVU_presentation_image L34 E4 x

theorem p4Q2PZ37AVV_edge45_image (x : _) : E4 (F45 x)=E5 x := by
  calc
    _ = L45 (A45 x) := p4Q2PZ37AVV_bridge4_image a b c d q j k l m s (A45 x)
    _ = _ := p4Q2PZ37AVU_presentation_image L45 E5 x

theorem p4Q2PZ37AVV_edge15_image (x : _) : E1 (F15 x)=E5 x := by
  calc
    _ = L15 (A15 (B5 x)) := p4Q2PZ37AVV_bridge1_image a b c d q j k l m s (A15 (B5 x))
    _ = R15 (B5 x) := p4Q2PZ37AVU_presentation_image L15 R15 (B5 x)
    _ = _ := p4Q2PZ37AVV_bridge5_image a b c d q j k l m s x

theorem p4Q2PZ37AVV_edge54_image (x : _) : E5 (F54 x)=E4 x := by
  have h := p4Q2PZ37AVV_edge45_image a b c d q j k l m s ((LinearEquiv.symm F45) x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem p4Q2PZ37AVV_edge43_image (x : _) : E4 (F43 x)=E3 x := by
  have h := p4Q2PZ37AVV_edge34_image a b c d q j k l m s ((LinearEquiv.symm F34) x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem p4Q2PZ37AVV_edge12_componentwise (x : _) : F12 x=(fun t : Fin (a+b+1) => p4Q2PZ37AVN_quotient a b c d q j k l m s t (x t)) := by
  exact p4Q2PZ37AVU_edge12_componentwise a b c d q j k l m s x

theorem p4Q2PZ37AVV_edge23_componentwise (x : _) :
    F23 x=B2 (fun t : Fin (c+d+1) => p4Q2PZ37AVP_quotient a b c d q j k l m s t (x t)) := by
  change B2 (A23 x)=_
  rw [p4Q2PZ37AVU_edge23_componentwise]

theorem p4Q2PZ37AVV_edge34_componentwise (x : _) :
    F34 x=B3 (fun t : Fin (b+(c+d)+1) => p4Q2PZ37AVR_quotient a b c d q j k l m s t (x t)) := by
  change B3 (A34 x)=_
  rw [p4Q2PZ37AVU_edge34_componentwise]

theorem p4Q2PZ37AVV_edge45_componentwise (x : _) :
    F45 x=B4 (fun t : Fin (b+c+1) => p4Q2PZ37AVT_quotient a b c d q j k l m s t (x t)) := by
  change B4 (A45 x)=_
  rw [p4Q2PZ37AVU_edge45_componentwise]

theorem p4Q2PZ37AVV_edge15_componentwise (x : _) :
    F15 x=B1 (fun t : Fin (a+b+c+1) => p4Q2PZ37AVK_genuine_quotient a b c d q j k l m t.val s ((B5 x) t)) := by
  change B1 (A15 (B5 x))=_
  rw [p4Q2PZ37AVU_edge15_componentwise]

theorem p4Q2PZ37AVV_pentagon_image (x : _) :
    F12 (F23 x)=F15 (F54 (F43 x)) := by
  apply (E1).injective
  rw [p4Q2PZ37AVV_edge12_image,p4Q2PZ37AVV_edge23_image,p4Q2PZ37AVV_edge15_image,p4Q2PZ37AVV_edge54_image,p4Q2PZ37AVV_edge43_image]

def p4Q2PZ37AVV_frame1 :=
  UF (p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree1 a b c d j k l m s) q s)

local notation "U1" => (p4Q2PZ37AVV_frame1 a b c d q j k l m s)
def p4Q2PZ37AVV_coord1 :=
  p4Q2PZ37AVV_coordinate Tot U1 E1

local notation "C1" => (p4Q2PZ37AVV_coord1 a b c d q j k l m s)
theorem p4Q2PZ37AVV_coord1_injective : Function.Injective C1 := by
  exact p4Q2PZ37AVV_coordinate_injective Tot U1 E1
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

theorem p4Q2PZ37AVV_coord1_surjective : Function.Surjective C1 := by
  exact p4Q2PZ37AVV_coordinate_surjective Tot U1 E1
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

def p4Q2PZ37AVV_frame2 :=
  UF (p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree2 a b c d j k l m s) q s)

local notation "U2" => (p4Q2PZ37AVV_frame2 a b c d q j k l m s)
def p4Q2PZ37AVV_coord2 :=
  p4Q2PZ37AVV_coordinate Tot U2 E2

local notation "C2" => (p4Q2PZ37AVV_coord2 a b c d q j k l m s)
theorem p4Q2PZ37AVV_coord2_injective : Function.Injective C2 := by
  exact p4Q2PZ37AVV_coordinate_injective Tot U2 E2
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

theorem p4Q2PZ37AVV_coord2_surjective : Function.Surjective C2 := by
  exact p4Q2PZ37AVV_coordinate_surjective Tot U2 E2
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

def p4Q2PZ37AVV_frame3 :=
  UF (p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree3 a b c d j k l m s) q s)

local notation "U3" => (p4Q2PZ37AVV_frame3 a b c d q j k l m s)
def p4Q2PZ37AVV_coord3 :=
  p4Q2PZ37AVV_coordinate Tot U3 E3

local notation "C3" => (p4Q2PZ37AVV_coord3 a b c d q j k l m s)
theorem p4Q2PZ37AVV_coord3_injective : Function.Injective C3 := by
  exact p4Q2PZ37AVV_coordinate_injective Tot U3 E3
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

theorem p4Q2PZ37AVV_coord3_surjective : Function.Surjective C3 := by
  exact p4Q2PZ37AVV_coordinate_surjective Tot U3 E3
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

def p4Q2PZ37AVV_frame4 :=
  UF (p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree4 a b c d j k l m s) q s)

local notation "U4" => (p4Q2PZ37AVV_frame4 a b c d q j k l m s)
def p4Q2PZ37AVV_coord4 :=
  p4Q2PZ37AVV_coordinate Tot U4 E4

local notation "C4" => (p4Q2PZ37AVV_coord4 a b c d q j k l m s)
theorem p4Q2PZ37AVV_coord4_injective : Function.Injective C4 := by
  exact p4Q2PZ37AVV_coordinate_injective Tot U4 E4
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

theorem p4Q2PZ37AVV_coord4_surjective : Function.Surjective C4 := by
  exact p4Q2PZ37AVV_coordinate_surjective Tot U4 E4
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

def p4Q2PZ37AVV_frame5 :=
  UF (p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree5 a b c d j k l m s) q s)

local notation "U5" => (p4Q2PZ37AVV_frame5 a b c d q j k l m s)
def p4Q2PZ37AVV_coord5 :=
  p4Q2PZ37AVV_coordinate Tot U5 E5

local notation "C5" => (p4Q2PZ37AVV_coord5 a b c d q j k l m s)
theorem p4Q2PZ37AVV_coord5_injective : Function.Injective C5 := by
  exact p4Q2PZ37AVV_coordinate_injective Tot U5 E5
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

theorem p4Q2PZ37AVV_coord5_surjective : Function.Surjective C5 := by
  exact p4Q2PZ37AVV_coordinate_surjective Tot U5 E5
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _)

theorem p4Q2PZ37AVV_edge12_coordinates (x : _) :
    C1 (F12 x)=(O U1 U2).mulVec (C2 x) := by
  exact p4Q2PZ37AVV_coordinate_transport Tot U1 U2 E1 E2 F12 x
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _) (p4Q2PZ37AVV_edge12_image a b c d q j k l m s x)

theorem p4Q2PZ37AVV_edge23_coordinates (x : _) :
    C2 (F23 x)=(O U2 U3).mulVec (C3 x) := by
  exact p4Q2PZ37AVV_coordinate_transport Tot U2 U3 E2 E3 F23 x
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _) (p4Q2PZ37AVV_edge23_image a b c d q j k l m s x)

theorem p4Q2PZ37AVV_edge34_coordinates (x : _) :
    C3 (F34 x)=(O U3 U4).mulVec (C4 x) := by
  exact p4Q2PZ37AVV_coordinate_transport Tot U3 U4 E3 E4 F34 x
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _) (p4Q2PZ37AVV_edge34_image a b c d q j k l m s x)

theorem p4Q2PZ37AVV_edge45_coordinates (x : _) :
    C4 (F45 x)=(O U4 U5).mulVec (C5 x) := by
  exact p4Q2PZ37AVV_coordinate_transport Tot U4 U5 E4 E5 F45 x
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _) (p4Q2PZ37AVV_edge45_image a b c d q j k l m s x)

theorem p4Q2PZ37AVV_edge15_coordinates (x : _) :
    C1 (F15 x)=(O U1 U5).mulVec (C5 x) := by
  exact p4Q2PZ37AVV_coordinate_transport Tot U1 U5 E1 E5 F15 x
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _) (p4Q2PZ37AVV_edge15_image a b c d q j k l m s x)

theorem p4Q2PZ37AVV_edge54_coordinates (x : _) :
    C5 (F54 x)=(O U5 U4).mulVec (C4 x) := by
  exact p4Q2PZ37AVV_coordinate_transport Tot U5 U4 E5 E4 F54 x
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _) (p4Q2PZ37AVV_edge54_image a b c d q j k l m s x)

theorem p4Q2PZ37AVV_edge43_coordinates (x : _) :
    C4 (F43 x)=(O U4 U3).mulVec (C3 x) := by
  exact p4Q2PZ37AVV_coordinate_transport Tot U4 U3 E4 E3 F43 x
    (p4Q2PZ37AVI_frame_project _) (p4Q2PZ37AVI_frame_gram _) (p4Q2PZ37AVV_edge43_image a b c d q j k l m s x)

theorem p4Q2PZ37AVV_pentagon_coordinates (x : _) :
    C1 (F12 (F23 x))=C1 (F15 (F54 (F43 x))) := by
  calc
    _ = (O U1 U2).mulVec ((O U2 U3).mulVec (C3 x)) := by
      rw [p4Q2PZ37AVV_edge12_coordinates,p4Q2PZ37AVV_edge23_coordinates]
    _ = (O U1 U2*O U2 U3).mulVec (C3 x) := Matrix.mulVec_mulVec _ _ _
    _ = (O U1 U5*O U5 U4*O U4 U3).mulVec (C3 x) :=
      congrArg (fun M => M.mulVec (C3 x)) (p4Q2PZ37AVI_genuine_pentagon a b c d q j k l m s)
    _ = (O U1 U5*O U5 U4).mulVec ((O U4 U3).mulVec (C3 x)) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = (O U1 U5).mulVec ((O U5 U4).mulVec ((O U4 U3).mulVec (C3 x))) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = _ := by rw [p4Q2PZ37AVV_edge15_coordinates,p4Q2PZ37AVV_edge54_coordinates,p4Q2PZ37AVV_edge43_coordinates]

theorem p4Q2PZ37AVV_genuine_pentagon (x : _) :
    F12 (F23 x)=F15 (F54 (F43 x)) := by
  exact (p4Q2PZ37AVV_coord1_injective a b c d q j k l m s) (p4Q2PZ37AVV_pentagon_coordinates a b c d q j k l m s x)

theorem p4Q2PZ37AVV_genuine_pentagon_equiv :
    LinearEquiv.trans F23 F12 = LinearEquiv.trans (LinearEquiv.trans F43 F54) F15 := by
  apply LinearEquiv.ext
  intro x
  exact p4Q2PZ37AVV_genuine_pentagon a b c d q j k l m s x

end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_frame_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_range_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coordinate_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coordinate_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coordinate_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coordinate_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_vertex1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_vertex2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_vertex3
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_vertex4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_vertex5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge1_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge2_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge3
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge3_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge4_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_bridge5_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge12
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge23
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge34
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge45
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge15
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge54
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge43
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge12_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge23_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge34_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge45_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge15_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge54_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge43_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge12_componentwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge23_componentwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge34_componentwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge45_componentwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge15_componentwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_pentagon_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_frame1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord1_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord1_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_frame2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord2_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord2_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_frame3
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord3
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord3_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord3_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_frame4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord4_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord4_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_frame5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord5_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_coord5_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge12_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge23_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge34_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge45_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge15_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge54_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_edge43_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_pentagon_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_genuine_pentagon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVV_genuine_pentagon_equiv
