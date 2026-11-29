import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalCheckerboardGaugeQuotientV5_PZ37ASY
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! ASZ R1A: genuine checkerboard Haar coordinate split, fiberwise gauge transport, product skew map, quotient Haar pushforward and L2 pullback. No spectral bound asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASZ_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASZ_two_pos

local instance p4Q2PZ37ASZ_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASZ_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASZ_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASZ_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASZ_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASZ_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASZ_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASZ_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASZ_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASZ_nontrivial : Nontrivial G := by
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


local notation "Color" => p4Q2PZ37AST_color
local notation "CS" => p4Q2PZ37AST_colorSet
local notation "Anchor" => p4Q2PZ37AST_anchor
local notation "Anchors" => p4Q2PZ37AST_anchors
local notation "Axis1" => p4Q2PZ37ASS_axisOne
local notation "FreeSet" => p4Q2PZ37ASY_freeSet
local notation "NG" => p4Q2PZ37ASY_normalGauge
local notation "Normal" => p4Q2PZ37ASY_normal
local notation "Coords" => p4Q2PZ37ASY_coords
local notation "Free" => fun H : ℕ => {e : Link H // e ∈ FreeSet H}
local notation "Off" => fun H : ℕ => {e : Link H // e ∉ FreeSet H}
local notation "η" => normalizedCompactHaar G

-- Match the generic finite-subtype presentations used by the product split.
local instance p4Q2PZ37ASZ_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ASZ_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)

def p4Q2PZ37ASZ_freeHaar (H : ℕ) : Measure (Free H → G) :=
  Measure.pi (fun _ : Free H => η)

def p4Q2PZ37ASZ_anchorHaar (H : ℕ) : Measure (Off H → G) :=
  Measure.pi (fun _ : Off H => η)

local notation "ν" => p4Q2PZ37ASZ_freeHaar
local notation "αH" => p4Q2PZ37ASZ_anchorHaar

local instance p4Q2PZ37ASZ_freeProb (H : ℕ) : IsProbabilityMeasure (ν H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ASZ_anchorProb (H : ℕ) : IsProbabilityMeasure (αH H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance

theorem p4Q2PZ37ASZ_anchor_not_free (H : ℕ) (v : Vtx H) (hv : Color H v = 0) :
    (v,Axis1) ∉ FreeSet H := by
  classical
  intro h
  let w : ↥(CS H 0) := ⟨v,(p4Q2PZ37AST_color_mem H 0 v).mpr hv⟩
  have ha : (v,Axis1) ∈ Anchors H := p4Q2PZ37ASY_anchor_mem H w
  unfold p4Q2PZ37ASY_freeSet at h
  exact (Finset.mem_sdiff.mp h).2 ha

/-- Literal free/anchor partition, prior to any field-dependent transformation. -/
def p4Q2PZ37ASZ_split (H : ℕ) :
    Cfg H 2 ≃ᵐ (Free H → G) × (Off H → G) := by
  classical
  exact MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link H => G)
    (fun e => e ∈ FreeSet H)

local notation "Split" => p4Q2PZ37ASZ_split

theorem p4Q2PZ37ASZ_split_fst (H : ℕ) (A : Cfg H 2) (e : Free H) :
    (Split H A).1 e = A e.val := by
  classical
  rfl

theorem p4Q2PZ37ASZ_split_snd (H : ℕ) (A : Cfg H 2) (e : Off H) :
    (Split H A).2 e = A e.val := by
  classical
  rfl

theorem p4Q2PZ37ASZ_split_preserving (H : ℕ) :
    MeasurePreserving (Split H) (Mu H 2) ((ν H).prod (αH H)) := by
  classical
  simpa [p4Q2PZ37ASZ_split,p4Q2PZ37ASZ_freeHaar,p4Q2PZ37ASZ_anchorHaar,
    periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure] using
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Link H => η)
      (fun e => e ∈ FreeSet H))

/-- The normalizing gauge is determined only by anchor values. -/
def p4Q2PZ37ASZ_gaugeFrom (H : ℕ) (x : Off H → G) : Gauge H 2 := by
  classical
  exact fun v => if hv : Color H v = 0 then
    (x ⟨(v,Axis1),p4Q2PZ37ASZ_anchor_not_free H v hv⟩)⁻¹ else 1

local notation "GF" => p4Q2PZ37ASZ_gaugeFrom

theorem p4Q2PZ37ASZ_gaugeFrom_black (H : ℕ) (x : Off H → G)
    (v : Vtx H) (hv : Color H v = 0) :
    GF H x v = (x ⟨(v,Axis1),p4Q2PZ37ASZ_anchor_not_free H v hv⟩)⁻¹ := by
  classical
  unfold p4Q2PZ37ASZ_gaugeFrom
  rw [dif_pos hv]

theorem p4Q2PZ37ASZ_gaugeFrom_white (H : ℕ) (x : Off H → G)
    (v : Vtx H) (hv : Color H v ≠ 0) :
    GF H x v = 1 := by
  classical
  unfold p4Q2PZ37ASZ_gaugeFrom
  rw [dif_neg hv]

theorem p4Q2PZ37ASZ_gaugeFrom_supported (H : ℕ) (x : Off H → G) :
    p4Q2PZ37ASY_supported H (GF H x) :=
  fun v hv => p4Q2PZ37ASZ_gaugeFrom_white H x v hv

theorem p4Q2PZ37ASZ_gaugeFrom_eq (H : ℕ) (A : Cfg H 2) :
    GF H (Split H A).2 = NG H A := by
  funext v
  by_cases hv : Color H v = 0
  · rw [p4Q2PZ37ASZ_gaugeFrom_black H _ v hv,p4Q2PZ37ASZ_split_snd]
    unfold p4Q2PZ37ASY_normalGauge
    rw [if_pos hv]
  · rw [p4Q2PZ37ASZ_gaugeFrom_white H _ v hv]
    unfold p4Q2PZ37ASY_normalGauge
    rw [if_neg hv]

theorem p4Q2PZ37ASZ_gaugeFrom_measurable (H : ℕ) (v : Vtx H) :
    Measurable (fun x : Off H → G => GF H x v) := by
  classical
  by_cases hv : Color H v = 0
  · have he : (fun x : Off H → G => GF H x v) =
        fun x => (x ⟨(v,Axis1),p4Q2PZ37ASZ_anchor_not_free H v hv⟩)⁻¹ := by
      funext x
      exact p4Q2PZ37ASZ_gaugeFrom_black H x v hv
    rw [he]
    exact (measurable_pi_apply _).inv
  · have he : (fun x : Off H → G => GF H x v) = fun _ => 1 := by
      funext x
      exact p4Q2PZ37ASZ_gaugeFrom_white H x v hv
    rw [he]
    exact measurable_const

/-- On a fixed anchor fiber the true gauge action is a product of translations. -/
def p4Q2PZ37ASZ_fiber (H : ℕ) (x : Off H → G) (z : Free H → G) : Free H → G :=
  fun e => GF H x e.val.1 * z e * (GF H x (Shift H e.val.1 e.val.2))⁻¹

local notation "Fiber" => p4Q2PZ37ASZ_fiber

theorem p4Q2PZ37ASZ_fiber_preserving (H : ℕ) (x : Off H → G) :
    MeasurePreserving (Fiber H x) (ν H) (ν H) := by
  unfold p4Q2PZ37ASZ_fiber p4Q2PZ37ASZ_freeHaar
  exact measurePreserving_pi (fun _ : Free H => η) (fun _ : Free H => η)
    (fun e => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeLink_measurePreserving
      H 2 (GF H x) e.val)

theorem p4Q2PZ37ASZ_fiber_joint_measurable (H : ℕ) :
    Measurable (Function.uncurry (Fiber H)) := by
  apply measurable_pi_iff.mpr
  intro e
  change Measurable (fun p : (Off H → G) × (Free H → G) =>
    GF H p.1 e.val.1 * p.2 e * (GF H p.1 (Shift H e.val.1 e.val.2))⁻¹)
  exact (((p4Q2PZ37ASZ_gaugeFrom_measurable H e.val.1).comp measurable_fst).mul
    ((measurable_pi_apply e).comp measurable_snd)).mul
      (((p4Q2PZ37ASZ_gaugeFrom_measurable H (Shift H e.val.1 e.val.2)).comp
        measurable_fst).inv)

/-- This uses the conditional fiber theorem, not fixed-gauge invariance for
a field-dependent transformation. -/
theorem p4Q2PZ37ASZ_skew_preserving (H : ℕ) :
    MeasurePreserving
      (fun p : (Off H → G) × (Free H → G) => (p.1,Fiber H p.1 p.2))
      ((αH H).prod (ν H)) ((αH H).prod (ν H)) := by
  exact (MeasurePreserving.id (αH H)).skew_product
    (p4Q2PZ37ASZ_fiber_joint_measurable H)
    (Filter.Eventually.of_forall (fun x => (p4Q2PZ37ASZ_fiber_preserving H x).map_eq))

theorem p4Q2PZ37ASZ_coords_fiber (H : ℕ) (A : Cfg H 2) :
    Coords H A = Fiber H (Split H A).2 (Split H A).1 := by
  funext e
  unfold p4Q2PZ37ASY_coords p4Q2PZ37ASY_restrict p4Q2PZ37ASY_normal p4Q2PZ37ASZ_fiber
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply,
    p4Q2PZ37ASZ_gaugeFrom_eq,p4Q2PZ37ASZ_split_fst]

/-- The anchor coordinates and normalized free coordinates have their product
Haar law jointly. In particular no independence assertion about the Wilson
weighted measure is made. -/
theorem p4Q2PZ37ASZ_joint_preserving (H : ℕ) :
    MeasurePreserving (fun A : Cfg H 2 => ((Split H A).2,Coords H A))
      (Mu H 2) ((αH H).prod (ν H)) := by
  have hs : MeasurePreserving
      (Prod.swap : (Free H → G) × (Off H → G) → (Off H → G) × (Free H → G))
      ((ν H).prod (αH H)) ((αH H).prod (ν H)) :=
    Measure.measurePreserving_swap
  have hp := (p4Q2PZ37ASZ_skew_preserving H).comp
    (hs.comp (p4Q2PZ37ASZ_split_preserving H))
  have he : (fun A : Cfg H 2 => ((Split H A).2,Coords H A)) =
      (fun p : (Off H → G) × (Free H → G) => (p.1,Fiber H p.1 p.2)) ∘
        (Prod.swap ∘ Split H) := by
    funext A
    exact Prod.ext rfl (p4Q2PZ37ASZ_coords_fiber H A)
  rw [he]
  exact hp

theorem p4Q2PZ37ASZ_coords_preserving (H : ℕ) :
    MeasurePreserving (Coords H) (Mu H 2) (ν H) := by
  have hs : MeasurePreserving
      (Prod.snd : (Off H → G) × (Free H → G) → (Free H → G))
      ((αH H).prod (ν H)) (ν H) := measurePreserving_snd
  exact hs.comp (p4Q2PZ37ASZ_joint_preserving H)

theorem p4Q2PZ37ASZ_coords_map (H : ℕ) :
    (Mu H 2).map (Coords H) = ν H :=
  (p4Q2PZ37ASZ_coords_preserving H).map_eq

theorem p4Q2PZ37ASZ_coords_measurable (H : ℕ) : Measurable (Coords H) :=
  (p4Q2PZ37ASZ_coords_preserving H).measurable

def p4Q2PZ37ASZ_pullback (H : ℕ) : Lp ℝ 2 (ν H) →ₗᵢ[ℝ] Y H :=
  Lp.compMeasurePreservingₗᵢ ℝ (Coords H) (p4Q2PZ37ASZ_coords_preserving H)

theorem p4Q2PZ37ASZ_pullback_ae (H : ℕ) (f : Lp ℝ 2 (ν H)) :
    (fun A => p4Q2PZ37ASZ_pullback H f A) =ᵐ[Mu H 2] (fun A => f (Coords H A)) :=
  Lp.coeFn_compMeasurePreserving f (p4Q2PZ37ASZ_coords_preserving H)

theorem p4Q2PZ37ASZ_pullback_norm (H : ℕ) (f : Lp ℝ 2 (ν H)) :
    ‖p4Q2PZ37ASZ_pullback H f‖ = ‖f‖ :=
  (p4Q2PZ37ASZ_pullback H).norm_map f

/-- The image is black-gauge invariant in the original Haar L2 space. -/
theorem p4Q2PZ37ASZ_pullback_fixed (H : ℕ) (g : Gauge H 2)
    (hg : p4Q2PZ37ASY_supported H g) (f : Lp ℝ 2 (ν H)) :
    Pull H 2 g (p4Q2PZ37ASZ_pullback H f) = p4Q2PZ37ASZ_pullback H f := by
  have hp := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 g
  have h0 := p4Q2PZ37ASZ_pullback_ae H f
  have h1 : (fun A => Pull H 2 g (p4Q2PZ37ASZ_pullback H f) A) =ᵐ[Mu H 2]
      (fun A => p4Q2PZ37ASZ_pullback H f (GT H 2 g A)) :=
    Lp.coeFn_compMeasurePreserving _ hp
  have hc := hp.quasiMeasurePreserving.ae_eq h0
  apply Lp.ext
  filter_upwards [h1,hc,h0] with A ha hb hd
  calc
    _ = p4Q2PZ37ASZ_pullback H f (GT H 2 g A) := ha
    _ = f (Coords H (GT H 2 g A)) := hb
    _ = f (Coords H A) := congrArg (fun z => f z) (p4Q2PZ37ASY_coords_gauge H g hg A)
    _ = _ := hd.symm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_freeHaar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_anchorHaar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_anchor_not_free
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_split_fst
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_split_snd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_split_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_gaugeFrom
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_gaugeFrom_black
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_gaugeFrom_white
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_gaugeFrom_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_gaugeFrom_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_gaugeFrom_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_fiber_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_fiber_joint_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_skew_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_coords_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_joint_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_coords_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_coords_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_coords_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_pullback
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_pullback_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_pullback_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASZ_pullback_fixed
