import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalUniformAnchorDefectV5_PZ37ATH
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalProjectedPairTransferMomentV5_PZ37ARD
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2ThreeModeKrylovAdjacentPairHaarOriginalRightFiberVarianceFubiniTransport
import MGAP4D.MathlibAnalytic.PeriodicHypercubicEvenSpecialUnitaryPhysicalTransferWilsonGroundStateJointOneLinkSplitDirectFiberBridge
import MGAP4D.MathlibAnalytic.PeriodicHypercubicEvenSpecialUnitaryOneSlabRightTargetKernelHarnack
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! ATI R3A: exact quotient vacuum removal, excitation coefficient transport, improved quadratic spectral budget and explicit sufficient spectral gap condition. No unconditional uniform gap asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATI_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATI_two_pos

local instance p4Q2PZ37ATI_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATI_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATI_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATI_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATI_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATI_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATI_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATI_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATI_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATI_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00


local notation "GaugeT" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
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
local instance p4Q2PZ37ATI_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATI_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATIFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATIAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATI_freeProb (H : ℕ) : IsProbabilityMeasure (ATIFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATI_anchorProb (H : ℕ) : IsProbabilityMeasure (ATIAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATIFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATI_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATIFreeHaar H).prod (ATIFreeHaar H)
private abbrev p4Q2PZ37ATI_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATIAnchorHaar H).prod (ATIAnchorHaar H)
private abbrev p4Q2PZ37ATI_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATI_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "FPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATI_freePairHaar H)
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATI_originalPairHaar H)
local notation "PPull" => p4Q2PZ37ATD_pairPull
local notation "AvgL2" => p4Q2PZ37ATD_averageL2
local notation "NA" => p4Q2PZ37ATD_normalizedAverage
local notation "PQ" => p4Q2PZ37ATD_pairCoords
local notation "PAction" => periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform
local notation "PUnit" => periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugePullbackLinearIsometry


local notation "Center" => p4Q2PZ35D4_centralMinusOne
local notation "Energy" => specialUnitaryWilsonPlaquetteEnergy
local notation "SpatialAct" => periodicHypercubicEvenSpecialUnitarySpatialSliceWilsonAction
local notation "CrossAct" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingAction
local notation "SlabAct" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabAction
local notation "PairMeasure" => periodicHypercubicEvenSpecialUnitarySpatialSlicePairHaarMeasure
local notation "Down" => p4Q2PZ37ATE_descend
local notation "Rem" => p4Q2PZ37ATE_residual


local notation "Dir" => PeriodicHypercubicEvenSpatialDirection
local notation "Slot" => Bool × Dir
local notation "Star" => p4Q2PZ37AST_star
local notation "Back" => p4Q2PZ37AST_back



local notation "Omega" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabNonnegativeTopEigenvector
local notation "VT" => p4Q2PZ37ARB_vacuumTensor
local notation "CK" => p4Q2PZ37ARB_centeredKernel
local notation "PK" => p4Q2PZ37ARC_projectedKernel
local notation "Coeff" => p4Q2PZ37ATH_coefficient
local notation "PF" => p4Q2PZ37AQW_partitionFactor
local notation "M" => p4Q2PZ37ARD_pairMoment

/-- The full physical space (not merely the excitation space) descends
isometrically through the already certified residual-white-gauge equivalence. -/
def p4Q2PZ37ATI_physicalFull (H : ℕ) (f : Phys H 2) : ↥(FullFix H) :=
  ⟨f.val, by
    rw [p4Q2PZ37ATC_full_eq_physical]
    exact f.property⟩

def p4Q2PZ37ATI_physicalLift (H : ℕ) (f : Phys H 2) : Z H :=
  ((Jq H).symm (p4Q2PZ37ATI_physicalFull H f)).val

local notation "PL" => p4Q2PZ37ATI_physicalLift

theorem p4Q2PZ37ATI_physical_pull (H : ℕ) (f : Phys H 2) :
    Qpull H (PL H f) = f.val := by
  let y := p4Q2PZ37ATI_physicalFull H f
  have he := (Jq H).apply_symm_apply y
  have hv := congrArg (fun u : ↥(FullFix H) => u.val) he
  exact hv

theorem p4Q2PZ37ATI_physical_norm (H : ℕ) (f : Phys H 2) :
    ‖PL H f‖ = ‖f‖ := by
  calc
    _ = ‖Qpull H (PL H f)‖ := ((Qpull H).norm_map _).symm
    _ = ‖f.val‖ := congrArg norm (p4Q2PZ37ATI_physical_pull H f)
    _ = ‖f‖ := rfl

def p4Q2PZ37ATI_vacuum (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) : FPair H :=
  realL2ExternalTensor (PL H (Omega H 2 h2 beta hb)) (PL H (Omega H 2 h2 beta hb))

local notation "QV" => p4Q2PZ37ATI_vacuum

theorem p4Q2PZ37ATI_vacuum_pull (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    PPull H (QV H beta hb) = VT H beta hb := by
  let o := Omega H 2 h2 beta hb
  change PPull H (realL2ExternalTensor (PL H o) (PL H o)) = VT H beta hb
  calc
    _ = realL2ExternalTensor (Qpull H (PL H o)) (Qpull H (PL H o)) :=
      p4Q2PZ37ATD_pairPull_tensor H (PL H o) (PL H o)
    _ = realL2ExternalTensor o.val o.val :=
      congrArg (fun z : Y H => realL2ExternalTensor z z) (p4Q2PZ37ATI_physical_pull H o)
    _ = _ := rfl

theorem p4Q2PZ37ATI_vacuum_norm (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖QV H beta hb‖ = 1 := by
  calc
    _ = ‖PPull H (QV H beta hb)‖ := ((PPull H).norm_map _).symm
    _ = ‖VT H beta hb‖ := congrArg norm (p4Q2PZ37ATI_vacuum_pull H beta hb)
    _ = _ := p4Q2PZ37ARB_vacuumTensor_norm H beta hb

theorem p4Q2PZ37ATI_vacuum_descend (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    Down H (VT H beta hb) = QV H beta hb := by
  rw [← p4Q2PZ37ATI_vacuum_pull H beta hb,p4Q2PZ37ATE_descend_pull]

private theorem p4Q2PZ37ATI_descend_inner_swap (H : ℕ) (v : FPair H) (k : XPair H) :
    inner ℝ v (Down H k) = inner ℝ (PPull H v) k := by
  calc
    _ = inner ℝ (Down H k) v := real_inner_comm _ _
    _ = inner ℝ k (PPull H v) := p4Q2PZ37ATE_descend_inner H k v
    _ = _ := real_inner_comm _ _

theorem p4Q2PZ37ATI_vacuum_inner (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    inner ℝ (QV H beta hb) (NA H beta hb) = 1 := by
  rw [← p4Q2PZ37ATE_descend_normalized H beta hb,p4Q2PZ37ATI_descend_inner_swap,
    p4Q2PZ37ATI_vacuum_pull]
  exact p4Q2PZ37ARB_vacuumTensor_inner H beta hb

def p4Q2PZ37ATI_centered (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) : FPair H :=
  NA H beta hb - QV H beta hb

local notation "CQ" => p4Q2PZ37ATI_centered

private theorem p4Q2PZ37ATI_map_sub_aux {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : E →L[ℝ] F) (x y : E) :
    l (x-y) = l x-l y := map_sub l x y

theorem p4Q2PZ37ATI_centered_descend (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    Down H (CK H beta hb) = CQ H beta hb := by
  let k : XPair H := NK H beta hb
  let v : XPair H := VT H beta hb
  let a : FPair H := NA H beta hb
  let q : FPair H := QV H beta hb
  change Down H (k-v) = a-q
  calc
    _ = Down H k - Down H v :=
      @p4Q2PZ37ATI_map_sub_aux (XPair H) (FPair H)
        inferInstance inferInstance inferInstance inferInstance (Down H) k v
    _ = a-q := congrArg₂ (fun x y : FPair H => x-y)
      (p4Q2PZ37ATE_descend_normalized H beta hb) (p4Q2PZ37ATI_vacuum_descend H beta hb)

private theorem p4Q2PZ37ATI_remove_unit_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v y : E) (hv : ‖v‖ = 1) (hvy : inner ℝ v y = 1) :
    ‖y-v‖^2 = ‖y‖^2-1 := by
  have hyv : inner ℝ y v = 1 := (real_inner_comm v y).trans hvy
  rw [norm_sub_sq_real,hyv,hv]
  ring

theorem p4Q2PZ37ATI_centered_normSq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖CQ H beta hb‖^2 = ‖NA H beta hb‖^2-1 := by
  exact p4Q2PZ37ATI_remove_unit_aux (QV H beta hb) (NA H beta hb)
    (p4Q2PZ37ATI_vacuum_norm H beta hb) (p4Q2PZ37ATI_vacuum_inner H beta hb)

theorem p4Q2PZ37ATI_three_term_identity (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖NK H beta hb‖^2 = 1+‖CQ H beta hb‖^2+‖Rem H (NK H beta hb)‖^2 := by
  have h := p4Q2PZ37ATE_normSq_identity H (NK H beta hb)
  rw [p4Q2PZ37ATE_descend_normalized] at h
  have hc := p4Q2PZ37ATI_centered_normSq H beta hb
  have hreal (x y z r : ℝ) (hx : x = y+r) (hz : z = y-1) :
      x = 1+z+r := by linarith
  exact hreal _ _ _ _ h hc

theorem p4Q2PZ37ATI_centered_budget (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖CQ H beta hb‖^2 ≤ (1-Coeff beta)*‖NK H beta hb‖^2-1 := by
  rw [p4Q2PZ37ATI_centered_normSq]
  linarith only [p4Q2PZ37ATH_normalized_contraction H beta hb]

theorem p4Q2PZ37ATI_centered_inner (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x y : ↥(K H 2 h2 beta hb)) :
    inner ℝ (realL2ExternalTensor (QLift H beta hb x) (QLift H beta hb y)) (CQ H beta hb) =
      inner ℝ (Step H 2 h2 beta hb x) y := by
  rw [← p4Q2PZ37ATI_centered_descend H beta hb,p4Q2PZ37ATI_descend_inner_swap,
    p4Q2PZ37ATD_pairPull_tensor,p4Q2PZ37ATC_pull_lift,p4Q2PZ37ATC_pull_lift]
  exact p4Q2PZ37ARB_centered_excitation_inner H beta hb x y

private theorem p4Q2PZ37ATI_opNorm_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : E →L[ℝ] E) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x y, inner ℝ (t x) y ≤ c*‖x‖*‖y‖) :
    ‖t‖ ≤ c := by
  apply t.opNorm_le_bound hc
  intro x
  by_cases hz : ‖t x‖ = 0
  · rw [hz]
    exact mul_nonneg hc (norm_nonneg _)
  · have hp : 0 < ‖t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    have hh := h x (t x)
    rw [real_inner_self_eq_norm_sq,pow_two] at hh
    have h' : ‖t x‖*‖t x‖ ≤ ‖t x‖*(c*‖x‖) := by
      calc
        _ ≤ c*‖x‖*‖t x‖ := hh
        _ = _ := mul_comm _ _
    exact (mul_le_mul_iff_right₀ hp).mp h'

theorem p4Q2PZ37ATI_excitation_opNorm (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖Step H 2 h2 beta hb‖ ≤ ‖CQ H beta hb‖ := by
  refine @p4Q2PZ37ATI_opNorm_aux ↥(K H 2 h2 beta hb)
    inferInstance inferInstance (Step H 2 h2 beta hb) ‖CQ H beta hb‖ (norm_nonneg _) ?_
  intro x y
  calc
    _ = inner ℝ (realL2ExternalTensor (QLift H beta hb x) (QLift H beta hb y))
        (CQ H beta hb) := (p4Q2PZ37ATI_centered_inner H beta hb x y).symm
    _ ≤ ‖realL2ExternalTensor (QLift H beta hb x) (QLift H beta hb y)‖*‖CQ H beta hb‖ :=
      real_inner_le_norm _ _
    _ = (‖x‖*‖y‖)*‖CQ H beta hb‖ := by
      rw [realL2ExternalTensor_norm,(QLift H beta hb).norm_map,(QLift H beta hb).norm_map]
    _ = ‖CQ H beta hb‖*‖x‖*‖y‖ := by
      exact (mul_comm _ _).trans (mul_assoc _ _ _).symm

private theorem p4Q2PZ37ATI_sq_le_aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ b) :
    a^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb ha)]

private theorem p4Q2PZ37ATI_opNorm_nonneg_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (t : E →L[ℝ] E) : 0 ≤ ‖t‖ :=
  norm_nonneg t

private theorem p4Q2PZ37ATI_step_nonneg (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    0 ≤ ‖Step H 2 h2 beta hb‖ :=
  @p4Q2PZ37ATI_opNorm_nonneg_aux ↥(K H 2 h2 beta hb)
    inferInstance inferInstance (Step H 2 h2 beta hb)

theorem p4Q2PZ37ATI_excitation_normSq_budget (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖Step H 2 h2 beta hb‖^2 ≤ (1-Coeff beta)*‖NK H beta hb‖^2-1 := by
  have hs : ‖Step H 2 h2 beta hb‖^2 ≤ ‖CQ H beta hb‖^2 :=
    p4Q2PZ37ATI_sq_le_aux ‖Step H 2 h2 beta hb‖ ‖CQ H beta hb‖
      (p4Q2PZ37ATI_step_nonneg H beta hb) (norm_nonneg _)
      (p4Q2PZ37ATI_excitation_opNorm H beta hb)
  exact hs.trans (p4Q2PZ37ATI_centered_budget H beta hb)

private theorem p4Q2PZ37ATI_unit_eigen_inner {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : E →L[ℝ] E) (x : E) (a : ℝ)
    (hx : ‖x‖ = 1) (he : t x = a • x) :
    inner ℝ (t x) x = a := by
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hx]
  ring

private theorem p4Q2PZ37ATI_isometry_inner_aux {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E →ₗᵢ[ℝ] F) (x y : E) : inner ℝ (e x) (e y) = inner ℝ x y :=
  e.inner_map_map x y

private theorem p4Q2PZ37ATI_lift_inner (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x y : ↥(K H 2 h2 beta hb)) :
    inner ℝ (QLift H beta hb x) (QLift H beta hb y) = inner ℝ x y :=
  @p4Q2PZ37ATI_isometry_inner_aux ↥(K H 2 h2 beta hb) (Z H)
    inferInstance inferInstance inferInstance inferInstance (QLift H beta hb) x y

theorem p4Q2PZ37ATI_finite_quadratic (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (b : HilbertBasis ι ℝ (K H 2 h2 beta hb)) (rho : ι → ℝ)
    (he : ∀ k, Step H 2 h2 beta hb (b k) = rho k • b k) (s : Finset ι) :
    (∑ k ∈ s, (rho k)^2) ≤ ‖CQ H beta hb‖^2 := by
  classical
  let v : ι → FPair H := fun k =>
    realL2ExternalTensor (QLift H beta hb (b k)) (QLift H beta hb (b k))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro k l
    change inner ℝ (realL2ExternalTensor (QLift H beta hb (b k)) (QLift H beta hb (b k)))
      (realL2ExternalTensor (QLift H beta hb (b l)) (QLift H beta hb (b l))) = _
    rw [realL2ExternalTensor_inner]
    have hi : inner ℝ (QLift H beta hb (b k)) (QLift H beta hb (b l)) =
        inner ℝ (b k) (b l) :=
      p4Q2PZ37ATI_lift_inner H beta hb (b k) (b l)
    rw [hi,(orthonormal_iff_ite.mp b.orthonormal) k l]
    by_cases h : k = l <;> simp [h]
  have hcoef (k : ι) : inner ℝ (v k) (CQ H beta hb) = rho k := by
    change inner ℝ (realL2ExternalTensor (QLift H beta hb (b k))
      (QLift H beta hb (b k))) (CQ H beta hb) = _
    rw [p4Q2PZ37ATI_centered_inner]
    exact p4Q2PZ37ATI_unit_eigen_inner (Step H 2 h2 beta hb) (b k) (rho k)
      (b.orthonormal.norm_eq_one k) (he k)
  have hB := hv.sum_inner_products_le (x := CQ H beta hb) (s := s)
  simpa only [hcoef,Real.norm_eq_abs,sq_abs] using hB

theorem p4Q2PZ37ATI_quadratic_tsum (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (b : HilbertBasis ι ℝ (K H 2 h2 beta hb)) (rho : ι → ℝ)
    (he : ∀ k, Step H 2 h2 beta hb (b k) = rho k • b k) :
    (∑' k, (rho k)^2) ≤ ‖CQ H beta hb‖^2 := by
  have h (s : Finset ι) := p4Q2PZ37ATI_finite_quadratic H beta hb b rho he s
  exact Real.tsum_le_of_sum_le (fun k => sq_nonneg (rho k)) h

theorem p4Q2PZ37ATI_projected_budget (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (b : HilbertBasis ι ℝ (K H 2 h2 beta hb)) (rho : ι → ℝ)
    (he : ∀ k, Step H 2 h2 beta hb (b k) = rho k • b k) :
    ‖PK H beta hb‖^2 ≤ ‖CQ H beta hb‖^2 := by
  rw [← p4Q2PZ37ARC_quadratic_tsum H beta hb b rho he]
  exact p4Q2PZ37ATI_quadratic_tsum H beta hb b rho he

theorem p4Q2PZ37ATI_moment_zero_budget (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (b : HilbertBasis ι ℝ (K H 2 h2 beta hb)) (rho : ι → ℝ)
    (he : ∀ k, Step H 2 h2 beta hb (b k) = rho k • b k) :
    M H beta hb 0 ≤ (1-Coeff beta)*‖NK H beta hb‖^2-1 := by
  rw [p4Q2PZ37ARD_moment_zero]
  exact (p4Q2PZ37ATI_projected_budget H beta hb b rho he).trans
    (p4Q2PZ37ATI_centered_budget H beta hb)

private theorem p4Q2PZ37ATI_le_of_sq_aux (a b : ℝ) (hb : 0 ≤ b)
    (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra hn
  have hlt : b < a := lt_of_not_ge hn
  have hp : 0 < a+b := by linarith
  nlinarith [mul_pos (sub_pos.mpr hlt) hp]

/-- Explicit remaining sufficient condition, not an unconditional spectral gap. -/
theorem p4Q2PZ37ATI_norm_le_of_budget (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (q : ℝ) (hq : 0 ≤ q)
    (hbudget : (1-Coeff beta)*‖NK H beta hb‖^2-1 ≤ q^2) :
    ‖Step H 2 h2 beta hb‖ ≤ q :=
  p4Q2PZ37ATI_le_of_sq_aux ‖Step H 2 h2 beta hb‖ q hq
    ((p4Q2PZ37ATI_excitation_normSq_budget H beta hb).trans hbudget)

theorem p4Q2PZ37ATI_uniform_gap_of_budget (beta : ℝ) (hb : 0 ≤ beta)
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hbudget : ∀ H : ℕ, (1-Coeff beta)*‖NK H beta hb‖^2-1 ≤ q^2) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ H : ℕ,
      epsilon ≤ 1-‖Step H 2 h2 beta hb‖ := by
  refine ⟨1-q,sub_pos.mpr hq1,?_⟩
  intro H
  have h := p4Q2PZ37ATI_norm_le_of_budget H beta hb q hq0 (hbudget H)
  linarith only [h]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_physicalFull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_physicalLift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_physical_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_physical_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_vacuum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_vacuum_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_vacuum_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_vacuum_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_vacuum_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_centered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_centered_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_centered_normSq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_three_term_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_centered_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_centered_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_excitation_opNorm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_excitation_normSq_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_finite_quadratic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_quadratic_tsum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_projected_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_moment_zero_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_norm_le_of_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATI_uniform_gap_of_budget
