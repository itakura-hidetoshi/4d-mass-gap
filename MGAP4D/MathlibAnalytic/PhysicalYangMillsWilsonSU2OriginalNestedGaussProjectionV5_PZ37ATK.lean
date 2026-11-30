import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalMultistarKernelGrowthV5_PZ37ATJ
import MGAP4D.MathlibAnalytic.PeriodicHypercubicEvenSpecialUnitaryPhysicalPairIndependentGaugeFixedEquality
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalCenteredQuotientBudgetV5_PZ37ATI
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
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

/-! ATK R2A: reuse the completed pair Gauss projector and certified anchor quotient descent; nested orthogonal decomposition of the actual normalized Wilson kernel. No absolute physical gap claimed. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATK_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATK_two_pos

local instance p4Q2PZ37ATK_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATK_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATK_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATK_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATK_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATK_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATK_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATK_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATK_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATK_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATK_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATK_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATKFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATKAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATK_freeProb (H : ℕ) : IsProbabilityMeasure (ATKFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATK_anchorProb (H : ℕ) : IsProbabilityMeasure (ATKAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATKFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATK_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATKFreeHaar H).prod (ATKFreeHaar H)
private abbrev p4Q2PZ37ATK_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATKAnchorHaar H).prod (ATKAnchorHaar H)
private abbrev p4Q2PZ37ATK_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATK_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "FPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATK_freePairHaar H)
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATK_originalPairHaar H)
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


local notation "SS" => p4Q2PZ37ATG_starSet
local notation "Score" => p4Q2PZ37ATG_score
local notation "FlipAt" => p4Q2PZ37ATG_flipAt
local notation "Wsq" => p4Q2PZ37ATH_weight
local notation "WS" => p4Q2PZ37ATH_weightedScore
local notation "Diff" => p4Q2PZ37ATH_difference
local notation "CQ" => p4Q2PZ37ATI_centered

local instance p4Q2PZ37ATK_haarProb : IsProbabilityMeasure η :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "O" => PeriodicHypercubicEvenSpatialSliceOffTargetLink
private abbrev p4Q2PZ37ATK_ctx (H : ℕ) (e : Link H) :=
  Cfg H 2 × (O H e → G)
local notation "Ctx" => p4Q2PZ37ATK_ctx
private def p4Q2PZ37ATK_outer (H : ℕ) (e : Link H) : Measure (Ctx H e) :=
  (Mu H 2).prod (Measure.pi (fun _ : O H e => η))
local notation "Outer" => p4Q2PZ37ATK_outer
local notation "ESplit" => p4Q2CJ_directLinkJointMeasurableEquiv


local notation "PA" => p4Q2PZ37ATE_project
local notation "Carrier" => periodicHypercubicEvenSpecialUnitaryPhysicalPairCarrier
local notation "Generators" => periodicHypercubicEvenSpecialUnitaryPhysicalPairGeneratorSet
local notation "PL" => p4Q2PZ37ATI_physicalLift

private abbrev p4Q2PZ37ATK_gauss (H : ℕ) : XPair H →L[ℝ] XPair H :=
  periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection H 2
local notation "QG" => p4Q2PZ37ATK_gauss

private abbrev p4Q2PZ37ATK_pairSub (H : ℕ) (x y : XPair H) : XPair H := x-y
local notation "SubP" => p4Q2PZ37ATK_pairSub

private theorem p4Q2PZ37ATK_fixed_closure_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (S : Set E)
    (h : ∀ z ∈ S, P z = z) (x : E)
    (hx : x ∈ (Submodule.span ℝ S).topologicalClosure) :
    P x = x := by
  let deltaMap : E →L[ℝ] E := P - ContinuousLinearMap.id ℝ E
  have hs : Submodule.span ℝ S ≤ deltaMap.ker := by
    apply Submodule.span_le.2
    intro z hz
    change deltaMap z = 0
    change P z - z = 0
    exact sub_eq_zero.mpr (h z hz)
  have hc := (Submodule.span ℝ S).topologicalClosure_minimal hs deltaMap.isClosed_ker
  have he := hc hx
  change P x - x = 0 at he
  exact sub_eq_zero.mp he

/-- Existing ATI single-slice lifting and ATD tensor transport fix every
decomposable genuine physical pair under the anchor projection. -/
theorem p4Q2PZ37ATK_physical_tensor_fixed (H : ℕ) (x y : Phys H 2) :
    PA H (realL2ExternalTensor x.val y.val) = realL2ExternalTensor x.val y.val := by
  let u : Z H := PL H x
  let v : Z H := PL H y
  have he : PPull H (realL2ExternalTensor u v) = realL2ExternalTensor x.val y.val := by
    calc
      _ = realL2ExternalTensor (Qpull H u) (Qpull H v) :=
        p4Q2PZ37ATD_pairPull_tensor H u v
      _ = _ := congrArg₂ (fun a b : Y H => realL2ExternalTensor a b)
        (p4Q2PZ37ATI_physical_pull H x) (p4Q2PZ37ATI_physical_pull H y)
  rw [← he]
  exact p4Q2PZ37ATE_project_pull H _

/-- Extend from the old physical-pair generators to their Hilbert closure. -/
theorem p4Q2PZ37ATK_physical_fixed (H : ℕ) (x : XPair H)
    (hx : x ∈ Carrier H 2) : PA H x = x := by
  refine @p4Q2PZ37ATK_fixed_closure_aux (XPair H) inferInstance inferInstance
    (PA H) (Generators H 2) ?_ x ?_
  · intro z hz
    rcases hz with ⟨⟨f,g⟩,rfl⟩
    exact p4Q2PZ37ATK_physical_tensor_fixed H f g
  · exact hx

theorem p4Q2PZ37ATK_gauss_mem (H : ℕ) (x : XPair H) :
    QG H x ∈ Carrier H 2 :=
  periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_range_le_physicalPairCarrier
    H 2 ⟨x,rfl⟩

theorem p4Q2PZ37ATK_anchor_gauss (H : ℕ) (x : XPair H) :
    PA H (QG H x) = QG H x :=
  p4Q2PZ37ATK_physical_fixed H (QG H x) (p4Q2PZ37ATK_gauss_mem H x)

theorem p4Q2PZ37ATK_anchor_inner (H : ℕ) (x y : XPair H) :
    inner ℝ (PA H x) y = inner ℝ x (PA H y) := by
  rw [p4Q2PZ37ATE_project_apply H x,p4Q2PZ37ATE_project_apply H y]
  calc
    _ = inner ℝ y (PPull H (Down H x)) := real_inner_comm _ _
    _ = inner ℝ (Down H y) (Down H x) :=
      (p4Q2PZ37ATE_descend_inner H y (Down H x)).symm
    _ = inner ℝ (Down H x) (Down H y) := real_inner_comm _ _
    _ = _ := p4Q2PZ37ATE_descend_inner H x (Down H y)

private theorem p4Q2PZ37ATK_reverse_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : E →L[ℝ] E)
    (hp : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (hq : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y))
    (h : ∀ x, P (Q x) = Q x) (x : E) :
    Q (P x) = Q x := by
  apply ext_inner_right ℝ
  intro y
  calc
    _ = inner ℝ (P x) (Q y) := hq _ _
    _ = inner ℝ x (P (Q y)) := hp _ _
    _ = inner ℝ x (Q y) := by rw [h]
    _ = _ := (hq _ _).symm

theorem p4Q2PZ37ATK_gauss_anchor (H : ℕ) (x : XPair H) :
    QG H (PA H x) = QG H x :=
  @p4Q2PZ37ATK_reverse_aux (XPair H) inferInstance inferInstance
    (PA H) (QG H) (p4Q2PZ37ATK_anchor_inner H)
    (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_inner H 2)
    (p4Q2PZ37ATK_anchor_gauss H) x

private theorem p4Q2PZ37ATK_projection_norm_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →L[ℝ] E) (hs : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y))
    (hi : ∀ x, Q (Q x) = Q x) (x : E) :
    ‖x‖^2 = ‖Q x‖^2 + ‖x-Q x‖^2 := by
  have he := hs (Q x) x
  rw [hi] at he
  have ho : inner ℝ (Q x) (x-Q x) = 0 := by
    rw [inner_sub_right,he,sub_self]
  have hh : x = Q x + (x-Q x) := by abel
  calc
    _ = ‖Q x + (x-Q x)‖^2 := congrArg (fun z : E => ‖z‖^2) hh
    _ = _ := by rw [norm_add_sq_real,ho]; ring

theorem p4Q2PZ37ATK_gauss_normSq (H : ℕ) (x : XPair H) :
    ‖x‖^2 = ‖QG H x‖^2 + ‖SubP H x (QG H x)‖^2 := by
  refine @p4Q2PZ37ATK_projection_norm_aux (XPair H) inferInstance inferInstance
    (QG H) (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_inner H 2) ?_ x
  intro z
  exact (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_eq_self_iff
    H 2 (QG H z)).2 (p4Q2PZ37ATK_gauss_mem H z)

theorem p4Q2PZ37ATK_anchor_gauss_split (H : ℕ) (x : XPair H) :
    ‖Down H x‖^2 = ‖QG H x‖^2 + ‖SubP H (PA H x) (QG H x)‖^2 := by
  have h := p4Q2PZ37ATK_gauss_normSq H (PA H x)
  rw [p4Q2PZ37ATK_gauss_anchor H x] at h
  calc
    _ = ‖PA H x‖^2 := by
      rw [p4Q2PZ37ATE_project_apply H x,(PPull H).norm_map]
    _ = _ := h

theorem p4Q2PZ37ATK_gauss_normSq_le (H : ℕ) (x : XPair H) :
    ‖QG H x‖^2 ≤ ‖Down H x‖^2 := by
  have h := p4Q2PZ37ATK_anchor_gauss_split H x
  linarith only [h,sq_nonneg ‖SubP H (PA H x) (QG H x)‖]

theorem p4Q2PZ37ATK_vacuum_fixed (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    QG H (VT H beta hb) = VT H beta hb := by
  apply (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_eq_self_iff
    H 2 (VT H beta hb)).2
  let o := Omega H 2 h2 beta hb
  have hg : VT H beta hb ∈ Generators H 2 := ⟨(o,o),rfl⟩
  change VT H beta hb ∈ (Submodule.span ℝ (Generators H 2)).topologicalClosure
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span hg)

theorem p4Q2PZ37ATK_gauss_vacuum_inner (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    inner ℝ (VT H beta hb) (QG H (NK H beta hb)) = 1 := by
  calc
    _ = inner ℝ (QG H (VT H beta hb)) (NK H beta hb) :=
      (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_inner
        H 2 (VT H beta hb) (NK H beta hb)).symm
    _ = 1 := by
      rw [p4Q2PZ37ATK_vacuum_fixed]
      exact p4Q2PZ37ARB_vacuumTensor_inner H beta hb

/-- Center only the complete physical pair projection, not the ambient kernel. -/
def p4Q2PZ37ATK_gaussCentered (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) : XPair H :=
  SubP H (QG H (NK H beta hb)) (VT H beta hb)

private theorem p4Q2PZ37ATK_center_norm_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q v : E) (hv : ‖v‖ = 1) (hi : inner ℝ v q = 1) :
    ‖q-v‖^2 = ‖q‖^2-1 := by
  have he : inner ℝ q v = 1 := (real_inner_comm v q).trans hi
  rw [norm_sub_sq_real,he,hv]
  ring

theorem p4Q2PZ37ATK_centered_normSq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖p4Q2PZ37ATK_gaussCentered H beta hb‖^2 = ‖QG H (NK H beta hb)‖^2-1 :=
  @p4Q2PZ37ATK_center_norm_aux (XPair H) inferInstance inferInstance
    (QG H (NK H beta hb)) (VT H beta hb) (p4Q2PZ37ARB_vacuumTensor_norm H beta hb)
    (p4Q2PZ37ATK_gauss_vacuum_inner H beta hb)

private theorem p4Q2PZ37ATK_four_real_aux (a b q z d e : ℝ)
    (h : a=b+e) (hs : b=q+d) (hv : z=q-1) :
    a=1+z+d+e := by
  linarith only [h,hs,hv]

/-- Separate unit vacuum, centered complete physical pair, remaining anchor
gauge defect, and discarded anchor defect, with no equality of distinct carriers assumed. -/
theorem p4Q2PZ37ATK_four_term (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖NK H beta hb‖^2 =
      1 + ‖p4Q2PZ37ATK_gaussCentered H beta hb‖^2 +
      ‖SubP H (PA H (NK H beta hb)) (QG H (NK H beta hb))‖^2 +
      ‖Rem H (NK H beta hb)‖^2 := by
  have h := p4Q2PZ37ATE_normSq_identity H (NK H beta hb)
  have hs := p4Q2PZ37ATK_anchor_gauss_split H (NK H beta hb)
  have hv := p4Q2PZ37ATK_centered_normSq H beta hb
  exact p4Q2PZ37ATK_four_real_aux _ _ _ _ _ _ h hs hv

theorem p4Q2PZ37ATK_gauss_exponential (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖QG H (NK H beta hb)‖^2 ≤ (1-Coeff beta)^(4*(H+1)^3)*‖NK H beta hb‖^2 := by
  have h := p4Q2PZ37ATK_gauss_normSq_le H (NK H beta hb)
  rw [p4Q2PZ37ATE_descend_normalized H beta hb] at h
  exact h.trans (p4Q2PZ37ATJ_normalized_exponential H beta hb)

private theorem p4Q2PZ37ATK_complement_aux (a b d c : ℝ)
    (he : a=b+d) (hl : b ≤ c*a) : (1-c)*a ≤ d := by
  nlinarith only [he,hl]

theorem p4Q2PZ37ATK_nonphysical_lower (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    (1-(1-Coeff beta)^(4*(H+1)^3))*‖NK H beta hb‖^2 ≤
      ‖SubP H (NK H beta hb) (QG H (NK H beta hb))‖^2 :=
  p4Q2PZ37ATK_complement_aux _ _ _ _
    (p4Q2PZ37ATK_gauss_normSq H (NK H beta hb))
    (p4Q2PZ37ATK_gauss_exponential H beta hb)

theorem p4Q2PZ37ATK_nonphysical_fraction (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    1-(1-Coeff beta)^(4*(H+1)^3) ≤
      ‖SubP H (NK H beta hb) (QG H (NK H beta hb))‖^2 / ‖NK H beta hb‖^2 := by
  have he := p4Q2PZ37ATK_four_term H beta hb
  have hp : 0 < ‖NK H beta hb‖^2 := by
    linarith only [he,sq_nonneg ‖p4Q2PZ37ATK_gaussCentered H beta hb‖,
      sq_nonneg ‖SubP H (PA H (NK H beta hb)) (QG H (NK H beta hb))‖,
      sq_nonneg ‖Rem H (NK H beta hb)‖]
  exact (le_div_iff₀ hp).2 (p4Q2PZ37ATK_nonphysical_lower H beta hb)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_physical_tensor_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_physical_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_gauss_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_anchor_gauss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_anchor_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_gauss_anchor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_gauss_normSq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_anchor_gauss_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_gauss_normSq_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_vacuum_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_gauss_vacuum_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_gaussCentered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_centered_normSq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_four_term
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_gauss_exponential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_nonphysical_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATK_nonphysical_fraction
