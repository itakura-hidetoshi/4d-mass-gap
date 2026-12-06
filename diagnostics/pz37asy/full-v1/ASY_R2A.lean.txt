import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalDoubleGaugeNormalizationV5_PZ37ASX
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! ASY R1A: exact checkerboard subgroup orbit quotient, free-link coordinate equivalence and invariant-function restriction. The white-vertex residual action and polynomial closure remain separate obligations. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASY_two_pos : 0 < (2 : ℕ) := by decide

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Cfg" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceConfiguration
local notation "Mu" => periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
local notation "K" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonal
local notation "Phys" => PeriodicHypercubicEvenSpecialUnitaryTransferWordPhysicalHilbert
local notation "Emb" => periodicHypercubicEvenSpecialUnitaryPhysicalExcitationL2LinearIsometry
local notation "Step" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonalTransferOperator
local notation "Raw" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2
local notation "Kernel" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel
local notation "L" => periodicHypercubicEvenSpatialSliceLinkList
local notation "NK" => p4Q2PZ37ARA_normalizedKernel
local notation "h2" => p4Q2PZ37ASY_two_pos

local instance p4Q2PZ37ASY_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASY_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASY_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASY_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASY_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASY_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASY_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASY_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASY_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASY_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00


local notation "Gauge" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
local notation "GT" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform
local notation "Pull" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugePullbackLinearIsometry
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Vtx" => PeriodicHypercubicEvenSpatialSliceVertex
local notation "Shift" => periodicHypercubicEvenSpatialSliceShift
local notation "NIdx" => PZ37ASJNormalIndex
local notation "NS" => p4Q2PZ37ASK_normalSurvivors
local notation "Lift" => p4Q2PZ37ASK_normalLift
local notation "W" => periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight
local notation "U" => p4Q2PZ37ASN_rawSpan
local notation "DG" => p4Q2PZ37ASN_rawGaugeDifferences
local notation "D" => p4Q2PZ37ASN_gaugeDifferences
local notation "V" => p4Q2PZ37ASH_survivorSpan
local notation "Y" => fun H : ℕ => Lp ℝ 2 (Mu H 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ


local notation "Dir" => PeriodicHypercubicEvenSpatialDirection
local notation "Color" => p4Q2PZ37AST_color
local notation "CS" => p4Q2PZ37AST_colorSet
local notation "Anchor" => p4Q2PZ37AST_anchor
local notation "Anchors" => p4Q2PZ37AST_anchors
local notation "Axis1" => p4Q2PZ37ASS_axisOne

/-- Only the black vertices act in this stage; the other vertices are untouched. -/
def p4Q2PZ37ASY_supported (H : ℕ) (g : Gauge H 2) : Prop :=
  ∀ v : Vtx H, Color H v ≠ 0 → g v = 1

local notation "Supported" => p4Q2PZ37ASY_supported

theorem p4Q2PZ37ASY_target_white (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (d : Dir) : Color H (Shift H v d) ≠ 0 := by
  rw [p4Q2PZ37AST_color_shift,hv,zero_add]
  exact one_ne_zero

/-- Composition in the actual gauge action, with its noncommutative order. -/
theorem p4Q2PZ37ASY_gauge_mul (H : ℕ) (g h : Gauge H 2) (A : Cfg H 2) :
    GT H 2 g (GT H 2 h A) = GT H 2 (fun v => g v * h v) A := by
  funext e
  simp only [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply,
    mul_inv_rev,mul_assoc]

theorem p4Q2PZ37ASY_gauge_one (H : ℕ) (A : Cfg H 2) :
    GT H 2 (fun _ => (1 : G)) A = A := by
  funext e
  simp [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply]

theorem p4Q2PZ37ASY_gauge_undo (H : ℕ) (g : Gauge H 2) (A : Cfg H 2) :
    GT H 2 (fun v => (g v)⁻¹) (GT H 2 g A) = A := by
  rw [p4Q2PZ37ASY_gauge_mul]
  have he : (fun v : Vtx H => (g v)⁻¹ * g v) = (fun _ => (1 : G)) := by
    funext v
    simp
  rw [he]
  exact p4Q2PZ37ASY_gauge_one H A

/-- The anchor of a black vertex is transformed by left multiplication only. -/
theorem p4Q2PZ37ASY_anchor_action (H : ℕ) (g : Gauge H 2) (hg : Supported H g)
    (A : Cfg H 2) (v : ↥(CS H 0)) :
    GT H 2 g A (Anchor H v) = g v.val * A (Anchor H v) := by
  have hv := (p4Q2PZ37AST_color_mem H 0 v.val).mp v.property
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply]
  change g v.val * A (Anchor H v) * (g (Shift H v.val Axis1))⁻¹ = _
  rw [hg _ (p4Q2PZ37ASY_target_white H v.val hv Axis1)]
  simp

/-- Set each selected outgoing link to the group identity by its source gauge. -/
def p4Q2PZ37ASY_normalGauge (H : ℕ) (A : Cfg H 2) : Gauge H 2 :=
  fun v => if Color H v = 0 then (A (v,Axis1))⁻¹ else 1

local notation "NG" => p4Q2PZ37ASY_normalGauge

theorem p4Q2PZ37ASY_normalGauge_supported (H : ℕ) (A : Cfg H 2) :
    Supported H (NG H A) := by
  intro v hv
  exact if_neg hv

def p4Q2PZ37ASY_normal (H : ℕ) (A : Cfg H 2) : Cfg H 2 :=
  GT H 2 (NG H A) A

local notation "Normal" => p4Q2PZ37ASY_normal

def p4Q2PZ37ASY_fixed (H : ℕ) (A : Cfg H 2) : Prop :=
  ∀ v : ↥(CS H 0), A (Anchor H v) = 1

local notation "Fixed" => p4Q2PZ37ASY_fixed

theorem p4Q2PZ37ASY_normal_fixed (H : ℕ) (A : Cfg H 2) :
    Fixed H (Normal H A) := by
  intro v
  unfold p4Q2PZ37ASY_normal
  rw [p4Q2PZ37ASY_anchor_action H (NG H A) (p4Q2PZ37ASY_normalGauge_supported H A) A v]
  have hv := (p4Q2PZ37AST_color_mem H 0 v.val).mp v.property
  have h : NG H A v.val = (A (Anchor H v))⁻¹ := if_pos hv
  rw [h]
  simp

theorem p4Q2PZ37ASY_fixed_normal (H : ℕ) (A : Cfg H 2) (hA : Fixed H A) :
    Normal H A = A := by
  have he : NG H A = (fun _ => (1 : G)) := by
    funext v
    unfold p4Q2PZ37ASY_normalGauge
    by_cases hv : Color H v = 0
    · rw [if_pos hv]
      let w : ↥(CS H 0) := ⟨v,(p4Q2PZ37AST_color_mem H 0 v).mpr hv⟩
      have hw : A (v,Axis1) = 1 := hA w
      rw [hw]
      exact inv_one
    · exact if_neg hv
  unfold p4Q2PZ37ASY_normal
  rw [he]
  exact p4Q2PZ37ASY_gauge_one H A

theorem p4Q2PZ37ASY_normal_idempotent (H : ℕ) (A : Cfg H 2) :
    Normal H (Normal H A) = Normal H A :=
  p4Q2PZ37ASY_fixed_normal H _ (p4Q2PZ37ASY_normal_fixed H A)

/-- Covariance of the normalizing gauge, without commuting SU(2) elements. -/
theorem p4Q2PZ37ASY_normalGauge_cancel (H : ℕ) (g : Gauge H 2) (hg : Supported H g)
    (A : Cfg H 2) :
    (fun v => NG H (GT H 2 g A) v * g v) = NG H A := by
  funext v
  by_cases hv : Color H v = 0
  · let w : ↥(CS H 0) := ⟨v,(p4Q2PZ37AST_color_mem H 0 v).mpr hv⟩
    have he : GT H 2 g A (v,Axis1) = g v * A (v,Axis1) :=
      p4Q2PZ37ASY_anchor_action H g hg A w
    change (if Color H v = 0 then (GT H 2 g A (v,Axis1))⁻¹ else 1) * g v =
      (if Color H v = 0 then (A (v,Axis1))⁻¹ else 1)
    rw [if_pos hv,if_pos hv,he]
    group
  · have he := hg v hv
    change (if Color H v = 0 then (GT H 2 g A (v,Axis1))⁻¹ else 1) * g v =
      (if Color H v = 0 then (A (v,Axis1))⁻¹ else 1)
    rw [if_neg hv,if_neg hv,he,mul_one]

theorem p4Q2PZ37ASY_normal_gauge (H : ℕ) (g : Gauge H 2) (hg : Supported H g)
    (A : Cfg H 2) : Normal H (GT H 2 g A) = Normal H A := by
  unfold p4Q2PZ37ASY_normal
  rw [p4Q2PZ37ASY_gauge_mul,p4Q2PZ37ASY_normalGauge_cancel H g hg A]

/-- The normal form is complete for precisely this subgroup, not the full gauge group. -/
theorem p4Q2PZ37ASY_normal_orbit_iff (H : ℕ) (A B : Cfg H 2) :
    Normal H A = Normal H B ↔
      ∃ g : Gauge H 2, Supported H g ∧ GT H 2 g A = B := by
  constructor
  · intro h
    let g : Gauge H 2 := fun v => (NG H B v)⁻¹ * NG H A v
    refine ⟨g,?_,?_⟩
    · intro v hv
      change (NG H B v)⁻¹ * NG H A v = 1
      rw [p4Q2PZ37ASY_normalGauge_supported H B v hv,
        p4Q2PZ37ASY_normalGauge_supported H A v hv]
      simp
    · change GT H 2 (fun v => (NG H B v)⁻¹ * NG H A v) A = B
      rw [← p4Q2PZ37ASY_gauge_mul]
      change GT H 2 (fun v => (NG H B v)⁻¹) (Normal H A) = B
      rw [h]
      exact p4Q2PZ37ASY_gauge_undo H (NG H B) B
  · rintro ⟨g,hg,rfl⟩
    exact (p4Q2PZ37ASY_normal_gauge H g hg A).symm

def p4Q2PZ37ASY_freeSet (H : ℕ) : Finset (Link H) := by
  classical
  exact Finset.univ \ Anchors H

local notation "FreeSet" => p4Q2PZ37ASY_freeSet

theorem p4Q2PZ37ASY_free_card (H : ℕ) : (FreeSet H).card = 20*(H+1)^3 := by
  classical
  unfold p4Q2PZ37ASY_freeSet
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_eq_nat_card,p4Q2PZ37ASD_link_card,p4Q2PZ37AST_anchors_card]
  omega

theorem p4Q2PZ37ASY_anchor_mem (H : ℕ) (v : ↥(CS H 0)) :
    Anchor H v ∈ Anchors H := by
  classical
  unfold p4Q2PZ37AST_anchors
  exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩

def p4Q2PZ37ASY_restrict (H : ℕ) (A : Cfg H 2) : ↥(FreeSet H) → G :=
  fun e => A e.val

local notation "Restrict" => p4Q2PZ37ASY_restrict

def p4Q2PZ37ASY_extend (H : ℕ) (z : ↥(FreeSet H) → G) : Cfg H 2 := by
  classical
  exact fun e => if h : e ∈ FreeSet H then z ⟨e,h⟩ else 1

local notation "Extend" => p4Q2PZ37ASY_extend

theorem p4Q2PZ37ASY_extend_fixed (H : ℕ) (z : ↥(FreeSet H) → G) :
    Fixed H (Extend H z) := by
  classical
  intro v
  have hn : Anchor H v ∉ FreeSet H := by
    intro h
    have he := (Finset.mem_sdiff.mp h).2
    exact he (p4Q2PZ37ASY_anchor_mem H v)
  unfold p4Q2PZ37ASY_extend
  exact dif_neg hn

theorem p4Q2PZ37ASY_restrict_extend (H : ℕ) (z : ↥(FreeSet H) → G) :
    Restrict H (Extend H z) = z := by
  classical
  funext e
  unfold p4Q2PZ37ASY_restrict p4Q2PZ37ASY_extend
  exact dif_pos e.property

theorem p4Q2PZ37ASY_extend_restrict (H : ℕ) (A : Cfg H 2) (hA : Fixed H A) :
    Extend H (Restrict H A) = A := by
  classical
  funext e
  by_cases he : e ∈ FreeSet H
  · unfold p4Q2PZ37ASY_extend
    rw [dif_pos he]
    rfl
  · have ha : e ∈ Anchors H := by
      by_contra hn
      exact he (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
    unfold p4Q2PZ37AST_anchors at ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    unfold p4Q2PZ37ASY_extend
    rw [dif_neg he]
    exact (hA v).symm

/-- The fixed configurations are exactly arbitrary values on the non-anchor links. -/
def p4Q2PZ37ASY_fixedEquiv (H : ℕ) : {A : Cfg H 2 // Fixed H A} ≃ (↥(FreeSet H) → G) where
  toFun A := Restrict H A.val
  invFun z := ⟨Extend H z,p4Q2PZ37ASY_extend_fixed H z⟩
  left_inv A := Subtype.ext (p4Q2PZ37ASY_extend_restrict H A.val A.property)
  right_inv := p4Q2PZ37ASY_restrict_extend H

def p4Q2PZ37ASY_coords (H : ℕ) (A : Cfg H 2) : ↥(FreeSet H) → G :=
  Restrict H (Normal H A)

local notation "Coords" => p4Q2PZ37ASY_coords

theorem p4Q2PZ37ASY_extend_coords (H : ℕ) (A : Cfg H 2) :
    Extend H (Coords H A) = Normal H A :=
  p4Q2PZ37ASY_extend_restrict H _ (p4Q2PZ37ASY_normal_fixed H A)

theorem p4Q2PZ37ASY_coords_extend (H : ℕ) (z : ↥(FreeSet H) → G) :
    Coords H (Extend H z) = z := by
  unfold p4Q2PZ37ASY_coords
  rw [p4Q2PZ37ASY_fixed_normal H _ (p4Q2PZ37ASY_extend_fixed H z)]
  exact p4Q2PZ37ASY_restrict_extend H z

theorem p4Q2PZ37ASY_coords_gauge (H : ℕ) (g : Gauge H 2) (hg : Supported H g)
    (A : Cfg H 2) : Coords H (GT H 2 g A) = Coords H A := by
  unfold p4Q2PZ37ASY_coords
  rw [p4Q2PZ37ASY_normal_gauge H g hg A]

theorem p4Q2PZ37ASY_coords_orbit_iff (H : ℕ) (A B : Cfg H 2) :
    Coords H A = Coords H B ↔
      ∃ g : Gauge H 2, Supported H g ∧ GT H 2 g A = B := by
  rw [← p4Q2PZ37ASY_normal_orbit_iff H A B]
  constructor
  · intro h
    rw [← p4Q2PZ37ASY_extend_coords H A,← p4Q2PZ37ASY_extend_coords H B,h]
  · intro h
    unfold p4Q2PZ37ASY_coords
    rw [h]

theorem p4Q2PZ37ASY_coords_surjective (H : ℕ) : Function.Surjective (Coords H) := by
  intro z
  exact ⟨Extend H z,p4Q2PZ37ASY_coords_extend H z⟩

/-- All real functions invariant under the black subgroup, not just polynomials. -/
def p4Q2PZ37ASY_invariant (H : ℕ) : Submodule ℝ (Cfg H 2 → ℝ) where
  carrier := {f | ∀ g : Gauge H 2, Supported H g → ∀ A : Cfg H 2, f (GT H 2 g A) = f A}
  zero_mem' := by
    intro g hg A
    rfl
  add_mem' := by
    intro f q hf hq g hg A
    change f (GT H 2 g A) + q (GT H 2 g A) = f A + q A
    rw [hf g hg A,hq g hg A]
  smul_mem' := by
    intro c f hf g hg A
    change c * f (GT H 2 g A) = c * f A
    rw [hf g hg A]

local notation "Inv" => p4Q2PZ37ASY_invariant

theorem p4Q2PZ37ASY_invariant_factor (H : ℕ) (f : ↥(Inv H)) (A : Cfg H 2) :
    f.val (Extend H (Coords H A)) = f.val A := by
  rw [p4Q2PZ37ASY_extend_coords]
  exact f.property (NG H A) (p4Q2PZ37ASY_normalGauge_supported H A) A

/-- Exact linear correspondence on invariant functions. No Haar or degree claim here. -/
def p4Q2PZ37ASY_invariantEquiv (H : ℕ) : ↥(Inv H) ≃ₗ[ℝ] ((↥(FreeSet H) → G) → ℝ) where
  toFun f := fun z => f.val (Extend H z)
  invFun u := ⟨fun A => u (Coords H A),by
    intro g hg A
    change u (Coords H (GT H 2 g A)) = u (Coords H A)
    rw [p4Q2PZ37ASY_coords_gauge H g hg A]⟩
  left_inv f := by
    apply Subtype.ext
    funext A
    exact p4Q2PZ37ASY_invariant_factor H f A
  right_inv u := by
    funext z
    change u (Coords H (Extend H z)) = u z
    rw [p4Q2PZ37ASY_coords_extend]
  map_add' f q := rfl
  map_smul' c f := rfl

/-- Genuine half weight factors through the same coordinates. -/
theorem p4Q2PZ37ASY_halfWeight_factor (H : ℕ) (beta : ℝ) (A : Cfg H 2) :
    W H 2 beta (Extend H (Coords H A)) = W H 2 beta A := by
  rw [p4Q2PZ37ASY_extend_coords]
  exact periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta (NG H A) A

/-- Every full gauge splits into black and complementary parts. -/
def p4Q2PZ37ASY_blackPart (H : ℕ) (g : Gauge H 2) : Gauge H 2 :=
  fun v => if Color H v = 0 then g v else 1

def p4Q2PZ37ASY_whitePart (H : ℕ) (g : Gauge H 2) : Gauge H 2 :=
  fun v => if Color H v = 0 then 1 else g v

theorem p4Q2PZ37ASY_blackPart_supported (H : ℕ) (g : Gauge H 2) :
    Supported H (p4Q2PZ37ASY_blackPart H g) := by
  intro v hv
  exact if_neg hv

theorem p4Q2PZ37ASY_whitePart_supported (H : ℕ) (g : Gauge H 2) :
    ∀ v : Vtx H, Color H v = 0 → p4Q2PZ37ASY_whitePart H g v = 1 := by
  intro v hv
  exact if_pos hv

theorem p4Q2PZ37ASY_split_action (H : ℕ) (g : Gauge H 2) (A : Cfg H 2) :
    GT H 2 (p4Q2PZ37ASY_blackPart H g) (GT H 2 (p4Q2PZ37ASY_whitePart H g) A) =
      GT H 2 g A := by
  rw [p4Q2PZ37ASY_gauge_mul]
  have he : (fun v => p4Q2PZ37ASY_blackPart H g v * p4Q2PZ37ASY_whitePart H g v) = g := by
    funext v
    unfold p4Q2PZ37ASY_blackPart p4Q2PZ37ASY_whitePart
    by_cases hv : Color H v = 0
    · rw [if_pos hv,if_pos hv,mul_one]
    · rw [if_neg hv,if_neg hv,one_mul]
  rw [he]

/-- Full invariance is equivalent to the remaining white invariance on a black-invariant function. -/
theorem p4Q2PZ37ASY_full_invariant_iff (H : ℕ) (f : ↥(Inv H)) :
    (∀ g : Gauge H 2, ∀ A : Cfg H 2, f.val (GT H 2 g A) = f.val A) ↔
      (∀ g : Gauge H 2, (∀ v : Vtx H, Color H v = 0 → g v = 1) →
        ∀ A : Cfg H 2, f.val (GT H 2 g A) = f.val A) := by
  constructor
  · intro h g _ A
    exact h g A
  · intro h g A
    rw [← p4Q2PZ37ASY_split_action H g A]
    rw [f.property _ (p4Q2PZ37ASY_blackPart_supported H g) _]
    exact h _ (p4Q2PZ37ASY_whitePart_supported H g) A

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_target_white
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_gauge_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_gauge_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_gauge_undo
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_anchor_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_normalGauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_normalGauge_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_normal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_normal_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_fixed_normal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_normal_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_normalGauge_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_normal_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_normal_orbit_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_freeSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_free_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_anchor_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_extend_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_restrict_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_extend_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_fixedEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_coords
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_extend_coords
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_coords_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_coords_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_coords_orbit_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_coords_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_invariant_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_invariantEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_halfWeight_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_blackPart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_whitePart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_blackPart_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_whitePart_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_split_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASY_full_invariant_iff
