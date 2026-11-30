import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalNestedGaussProjectionV5_PZ37ATK
import MGAP4D.MathlibAnalytic.PeriodicHypercubicEvenSpecialUnitaryPhysicalTransferTopEigenspaceSimplicity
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

/-! ATL R2A: exact physical kernel equals the selected unit vacuum tensor plus the existing genuine double-excitation kernel. Reuse certified top simplicity, block orthogonality and completed Gauss projection. No uniform physical gap asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATL_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATL_two_pos

local instance p4Q2PZ37ATL_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATL_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATL_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATL_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATL_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATL_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATL_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATL_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATL_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATL_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATL_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATL_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATLFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATLAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATL_freeProb (H : ℕ) : IsProbabilityMeasure (ATLFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATL_anchorProb (H : ℕ) : IsProbabilityMeasure (ATLAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATLFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATL_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATLFreeHaar H).prod (ATLFreeHaar H)
private abbrev p4Q2PZ37ATL_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATLAnchorHaar H).prod (ATLAnchorHaar H)
private abbrev p4Q2PZ37ATL_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATL_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "FPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATL_freePairHaar H)
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATL_originalPairHaar H)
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

local instance p4Q2PZ37ATL_haarProb : IsProbabilityMeasure η :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "O" => PeriodicHypercubicEvenSpatialSliceOffTargetLink
private abbrev p4Q2PZ37ATL_ctx (H : ℕ) (e : Link H) :=
  Cfg H 2 × (O H e → G)
local notation "Ctx" => p4Q2PZ37ATL_ctx
private def p4Q2PZ37ATL_outer (H : ℕ) (e : Link H) : Measure (Ctx H e) :=
  (Mu H 2).prod (Measure.pi (fun _ : O H e => η))
local notation "Outer" => p4Q2PZ37ATL_outer
local notation "ESplit" => p4Q2CJ_directLinkJointMeasurableEquiv



local notation "TopE" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspace
local notation "NTransfer" => periodicHypercubicEvenSpecialUnitaryNormalizedPhysicalOneSlabTransferOperator
local notation "PD" => periodicHypercubicEvenSpecialUnitaryPhysicalPairDecomposableL2
local notation "Carrier" => periodicHypercubicEvenSpecialUnitaryPhysicalPairCarrier
local notation "Generators" => periodicHypercubicEvenSpecialUnitaryPhysicalPairGeneratorSet
local notation "OOBlock" => periodicHypercubicEvenSpecialUnitaryPhysicalPairOrthogonalOrthogonalBlockClosure
local notation "TTBlock" => periodicHypercubicEvenSpecialUnitaryPhysicalPairTopTopBlockClosure
local notation "OTBlock" => periodicHypercubicEvenSpecialUnitaryPhysicalPairOrthogonalTopBlockClosure
local notation "TOBlock" => periodicHypercubicEvenSpecialUnitaryPhysicalPairTopOrthogonalBlockClosure
local notation "PA" => p4Q2PZ37ATE_project

private abbrev p4Q2PZ37ATL_gauss (H : ℕ) : XPair H →L[ℝ] XPair H :=
  periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection H 2
local notation "QG" => p4Q2PZ37ATL_gauss

private abbrev p4Q2PZ37ATL_pairAdd (H : ℕ) (x y : XPair H) : XPair H := x+y
local notation "AddP" => p4Q2PZ37ATL_pairAdd
private abbrev p4Q2PZ37ATL_pairSub (H : ℕ) (x y : XPair H) : XPair H := x-y
local notation "SubP" => p4Q2PZ37ATL_pairSub

private theorem p4Q2PZ37ATL_gen_mem_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (x : E) (hx : x ∈ s) :
    x ∈ (Submodule.span ℝ s).topologicalClosure :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span hx)

private theorem p4Q2PZ37ATL_eq_of_generator_inner_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set E) (x y : E)
    (hx : x ∈ (Submodule.span ℝ s).topologicalClosure)
    (hy : y ∈ (Submodule.span ℝ s).topologicalClosure)
    (he : ∀ t ∈ s, inner ℝ t x = inner ℝ t y) : x=y := by
  let z : E := x-y
  have hz : z ∈ (Submodule.span ℝ s).topologicalClosure :=
    (Submodule.span ℝ s).topologicalClosure.sub_mem hx hy
  let ell : E →L[ℝ] ℝ := innerSL ℝ z
  have hs : Submodule.span ℝ s ≤ ell.ker := by
    apply Submodule.span_le.2
    intro t ht
    change inner ℝ z t = 0
    rw [real_inner_comm t z]
    change inner ℝ t (x-y) = 0
    rw [inner_sub_right,he t ht,sub_self]
  have hc := (Submodule.span ℝ s).topologicalClosure_minimal hs ell.isClosed_ker
  have hzz := hc hz
  change inner ℝ z z = 0 at hzz
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzz)

theorem p4Q2PZ37ATL_vacuum_top (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    Omega H 2 h2 beta hb ∈ TopE H 2 h2 beta hb := by
  rw [periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspace_eq_span_nonnegativeTopEigenvector]
  exact Submodule.mem_span_singleton_self _

theorem p4Q2PZ37ATL_physical_pair_mem (H : ℕ) (f g : Phys H 2) :
    PD H 2 f g ∈ Carrier H 2 := by
  change PD H 2 f g ∈ (Submodule.span ℝ (Generators H 2)).topologicalClosure
  exact p4Q2PZ37ATL_gen_mem_aux _ _ ⟨(f,g),rfl⟩

theorem p4Q2PZ37ATL_projected_physical (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    PK H beta hb ∈ Carrier H 2 := by
  have hl : OOBlock H 2 h2 beta hb ≤
      periodicHypercubicEvenSpecialUnitaryPhysicalPairNonTopBlockClosure H 2 h2 beta hb := by
    rw [periodicHypercubicEvenSpecialUnitaryPhysicalPairOrthogonalOrthogonalBlockClosure,
      periodicHypercubicEvenSpecialUnitaryPhysicalPairNonTopBlockClosure]
    apply Submodule.topologicalClosure_mono
    rw [periodicHypercubicEvenSpecialUnitaryPhysicalPairNonTopBlockSpan]
    exact le_sup_right
  exact periodicHypercubicEvenSpecialUnitaryPhysicalPairNonTopBlockClosure_le_physicalPairCarrier
    H 2 h2 beta hb (hl (p4Q2PZ37ARC_projected_mem H beta hb))

theorem p4Q2PZ37ATL_gauss_pairing (H : ℕ) (f g : Phys H 2) (k : XPair H) :
    inner ℝ (PD H 2 f g) (QG H k) = inner ℝ (PD H 2 f g) k := by
  have hf := (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_eq_self_iff
    H 2 (PD H 2 f g)).2 (p4Q2PZ37ATL_physical_pair_mem H f g)
  calc
    _ = inner ℝ (QG H (PD H 2 f g)) k :=
      (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_inner
        H 2 (PD H 2 f g) k).symm
    _ = _ := congrArg (fun z : XPair H => inner ℝ z k) hf

private theorem p4Q2PZ37ATL_vacuum_pairing (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (f g : Phys H 2) :
    inner ℝ (PD H 2 f g) (VT H beta hb) =
      inner ℝ f (Omega H 2 h2 beta hb)*inner ℝ g (Omega H 2 h2 beta hb) := by
  let o := Omega H 2 h2 beta hb
  change inner ℝ (realL2ExternalTensor f.val g.val)
    (realL2ExternalTensor o.val o.val) = inner ℝ f o * inner ℝ g o
  exact realL2ExternalTensor_inner f.val o.val g.val o.val

private theorem p4Q2PZ37ATL_top_factor_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o x y : E) (ho : ‖o‖=1)
    (hx : x ∈ ℝ ∙ o) (hy : y ∈ ℝ ∙ o) :
    inner ℝ x y = inner ℝ x o * inner ℝ y o := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hy
  rw [← ha,← hb]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    ho,one_pow,mul_one]
  exact mul_comm _ _

private theorem p4Q2PZ37ATL_top_fixed (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (u : TopE H 2 h2 beta hb) :
    NTransfer H 2 h2 beta hb u.val = u.val :=
  (periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspace_mem
    H 2 h2 beta hb u.val).1 u.property

private theorem p4Q2PZ37ATL_top_projected_zero (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (u v : TopE H 2 h2 beta hb) :
    inner ℝ (PD H 2 u.val v.val) (PK H beta hb) = 0 := by
  have hm : PD H 2 u.val v.val ∈ TTBlock H 2 h2 beta hb := by
    change PD H 2 u.val v.val ∈ (Submodule.span ℝ
      (periodicHypercubicEvenSpecialUnitaryPhysicalPairTopTopGeneratorSet H 2 h2 beta hb)).topologicalClosure
    exact p4Q2PZ37ATL_gen_mem_aux _ _ ⟨(u,v),rfl⟩
  have horth := periodicHypercubicEvenSpecialUnitaryPhysicalPairTopTopBlockClosure_isOrtho_orthogonalOrthogonalBlockClosure
    H 2 h2 beta hb
  exact Submodule.inner_left_of_mem_orthogonal (p4Q2PZ37ARC_projected_mem H beta hb) (horth hm)

private theorem p4Q2PZ37ATL_left_projected_zero (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (f : K H 2 h2 beta hb) (u : TopE H 2 h2 beta hb) :
    inner ℝ (PD H 2 f.val u.val) (PK H beta hb) = 0 := by
  have hm : PD H 2 f.val u.val ∈ OTBlock H 2 h2 beta hb := by
    change PD H 2 f.val u.val ∈ (Submodule.span ℝ
      (periodicHypercubicEvenSpecialUnitaryPhysicalPairOrthogonalTopGeneratorSet H 2 h2 beta hb)).topologicalClosure
    exact p4Q2PZ37ATL_gen_mem_aux _ _ ⟨(f,u),rfl⟩
  have horth := periodicHypercubicEvenSpecialUnitaryPhysicalPairOrthogonalTopBlockClosure_isOrtho_orthogonalOrthogonalBlockClosure
    H 2 h2 beta hb
  exact Submodule.inner_left_of_mem_orthogonal (p4Q2PZ37ARC_projected_mem H beta hb) (horth hm)

private theorem p4Q2PZ37ATL_right_projected_zero (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (u : TopE H 2 h2 beta hb) (f : K H 2 h2 beta hb) :
    inner ℝ (PD H 2 u.val f.val) (PK H beta hb) = 0 := by
  have hm : PD H 2 u.val f.val ∈ TOBlock H 2 h2 beta hb := by
    change PD H 2 u.val f.val ∈ (Submodule.span ℝ
      (periodicHypercubicEvenSpecialUnitaryPhysicalPairTopOrthogonalGeneratorSet H 2 h2 beta hb)).topologicalClosure
    exact p4Q2PZ37ATL_gen_mem_aux _ _ ⟨(u,f),rfl⟩
  have horth := periodicHypercubicEvenSpecialUnitaryPhysicalPairTopOrthogonalBlockClosure_isOrtho_orthogonalOrthogonalBlockClosure
    H 2 h2 beta hb
  exact Submodule.inner_left_of_mem_orthogonal (p4Q2PZ37ARC_projected_mem H beta hb) (horth hm)

theorem p4Q2PZ37ATL_top_coeff (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (u v : TopE H 2 h2 beta hb) :
    inner ℝ (PD H 2 u.val v.val) (NK H beta hb) =
      inner ℝ (PD H 2 u.val v.val) (AddP H (VT H beta hb) (PK H beta hb)) := by
  have hspan : TopE H 2 h2 beta hb = ℝ ∙ Omega H 2 h2 beta hb :=
    periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspace_eq_span_nonnegativeTopEigenvector
      H 2 h2 beta hb
  have hu : u.val ∈ ℝ ∙ Omega H 2 h2 beta hb :=
    (congrArg (fun Ls : Submodule ℝ (Phys H 2) => u.val ∈ Ls) hspan).mp u.property
  have hv : v.val ∈ ℝ ∙ Omega H 2 h2 beta hb :=
    (congrArg (fun Ls : Submodule ℝ (Phys H 2) => v.val ∈ Ls) hspan).mp v.property
  have hh := p4Q2PZ37ATL_top_factor_aux (Omega H 2 h2 beta hb) u.val v.val
    (periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabNonnegativeTopEigenvector_norm H 2 h2 beta hb) hu hv
  calc
    _ = inner ℝ (NTransfer H 2 h2 beta hb u.val) v.val :=
      p4Q2PZ37ARB_physical_kernel_inner H beta hb u.val v.val
    _ = inner ℝ u.val v.val := by rw [p4Q2PZ37ATL_top_fixed H beta hb u]
    _ = inner ℝ (PD H 2 u.val v.val) (VT H beta hb) :=
      hh.trans (p4Q2PZ37ATL_vacuum_pairing H beta hb u.val v.val).symm
    _ = _ := by
      change _ = inner ℝ (PD H 2 u.val v.val) (VT H beta hb + PK H beta hb)
      rw [inner_add_right,p4Q2PZ37ATL_top_projected_zero H beta hb u v,add_zero]

theorem p4Q2PZ37ATL_left_mixed_zero (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (f : K H 2 h2 beta hb) (u : TopE H 2 h2 beta hb) :
    inner ℝ (PD H 2 f.val u.val) (NK H beta hb) = 0 := by
  have hf : f.val ∈ (TopE H 2 h2 beta hb)ᗮ := f.property
  calc
    _ = inner ℝ (NTransfer H 2 h2 beta hb f.val) u.val :=
      p4Q2PZ37ARB_physical_kernel_inner H beta hb f.val u.val
    _ = inner ℝ f.val (NTransfer H 2 h2 beta hb u.val) :=
      periodicHypercubicEvenSpecialUnitaryNormalizedPhysicalOneSlabTransferOperator_isSymmetric
        H 2 h2 beta hb f.val u.val
    _ = 0 := by
      rw [p4Q2PZ37ATL_top_fixed H beta hb u]
      exact Submodule.inner_left_of_mem_orthogonal u.property hf

theorem p4Q2PZ37ATL_right_mixed_zero (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (u : TopE H 2 h2 beta hb) (f : K H 2 h2 beta hb) :
    inner ℝ (PD H 2 u.val f.val) (NK H beta hb) = 0 := by
  have hf : f.val ∈ (TopE H 2 h2 beta hb)ᗮ := f.property
  calc
    _ = inner ℝ (NTransfer H 2 h2 beta hb u.val) f.val :=
      p4Q2PZ37ARB_physical_kernel_inner H beta hb u.val f.val
    _ = 0 := by
      rw [p4Q2PZ37ATL_top_fixed H beta hb u]
      exact Submodule.inner_right_of_mem_orthogonal u.property hf

private theorem p4Q2PZ37ATL_left_coeff (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (f : K H 2 h2 beta hb) (u : TopE H 2 h2 beta hb) :
    inner ℝ (PD H 2 f.val u.val) (NK H beta hb) =
      inner ℝ (PD H 2 f.val u.val) (AddP H (VT H beta hb) (PK H beta hb)) := by
  have hf : f.val ∈ (TopE H 2 h2 beta hb)ᗮ := f.property
  have hz : inner ℝ f.val (Omega H 2 h2 beta hb) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (p4Q2PZ37ATL_vacuum_top H beta hb) hf
  rw [p4Q2PZ37ATL_left_mixed_zero H beta hb f u]
  change 0 = inner ℝ (PD H 2 f.val u.val) (VT H beta hb + PK H beta hb)
  rw [inner_add_right,p4Q2PZ37ATL_vacuum_pairing,
    p4Q2PZ37ATL_left_projected_zero H beta hb f u,hz,zero_mul,add_zero]

private theorem p4Q2PZ37ATL_right_coeff (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (u : TopE H 2 h2 beta hb) (f : K H 2 h2 beta hb) :
    inner ℝ (PD H 2 u.val f.val) (NK H beta hb) =
      inner ℝ (PD H 2 u.val f.val) (AddP H (VT H beta hb) (PK H beta hb)) := by
  have hf : f.val ∈ (TopE H 2 h2 beta hb)ᗮ := f.property
  have hz : inner ℝ f.val (Omega H 2 h2 beta hb) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (p4Q2PZ37ATL_vacuum_top H beta hb) hf
  rw [p4Q2PZ37ATL_right_mixed_zero H beta hb u f]
  change 0 = inner ℝ (PD H 2 u.val f.val) (VT H beta hb + PK H beta hb)
  rw [inner_add_right,p4Q2PZ37ATL_vacuum_pairing,
    p4Q2PZ37ATL_right_projected_zero H beta hb u f,hz,mul_zero,add_zero]

theorem p4Q2PZ37ATL_excitation_coeff (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (f g : K H 2 h2 beta hb) :
    inner ℝ (PD H 2 f.val g.val) (NK H beta hb) =
      inner ℝ (PD H 2 f.val g.val) (AddP H (VT H beta hb) (PK H beta hb)) := by
  have hf : f.val ∈ (TopE H 2 h2 beta hb)ᗮ := f.property
  have hz : inner ℝ f.val (Omega H 2 h2 beta hb) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (p4Q2PZ37ATL_vacuum_top H beta hb) hf
  have ha : inner ℝ (PD H 2 f.val g.val) (NK H beta hb) =
      inner ℝ (Step H 2 h2 beta hb f) g :=
    p4Q2PZ37ARA_kernel_inner H beta hb f g
  have hp : inner ℝ (PD H 2 f.val g.val) (PK H beta hb) =
      inner ℝ (Step H 2 h2 beta hb f) g :=
    p4Q2PZ37ARC_projected_inner H beta hb f g
  change _ = inner ℝ (PD H 2 f.val g.val) (VT H beta hb + PK H beta hb)
  rw [inner_add_right,p4Q2PZ37ATL_vacuum_pairing,hz,zero_mul,zero_add,ha,hp]

/-- Bilinear extension of the four certified block coefficients. -/
theorem p4Q2PZ37ATL_all_physical_coeff (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x y : Phys H 2) :
    inner ℝ (PD H 2 x y) (NK H beta hb) =
      inner ℝ (PD H 2 x y) (AddP H (VT H beta hb) (PK H beta hb)) := by
  obtain ⟨u,hu,f,hf,huf⟩ :=
    periodicHypercubicEvenSpecialUnitaryPhysicalOneSlab_exists_top_add_orthogonal H 2 h2 beta hb x
  obtain ⟨v,hv,g,hg,hvg⟩ :=
    periodicHypercubicEvenSpecialUnitaryPhysicalOneSlab_exists_top_add_orthogonal H 2 h2 beta hb y
  let ut : TopE H 2 h2 beta hb := ⟨u,hu⟩
  let vt : TopE H 2 h2 beta hb := ⟨v,hv⟩
  let fe : K H 2 h2 beta hb := ⟨f,hf⟩
  let ge : K H 2 h2 beta hb := ⟨g,hg⟩
  let k : XPair H := NK H beta hb
  let w : XPair H := AddP H (VT H beta hb) (PK H beta hb)
  have htt : inner ℝ (realL2ExternalTensor u.val v.val) k =
      inner ℝ (realL2ExternalTensor u.val v.val) w :=
    p4Q2PZ37ATL_top_coeff H beta hb ut vt
  have hot : inner ℝ (realL2ExternalTensor f.val v.val) k =
      inner ℝ (realL2ExternalTensor f.val v.val) w :=
    p4Q2PZ37ATL_left_coeff H beta hb fe vt
  have hto : inner ℝ (realL2ExternalTensor u.val g.val) k =
      inner ℝ (realL2ExternalTensor u.val g.val) w :=
    p4Q2PZ37ATL_right_coeff H beta hb ut ge
  have hoo : inner ℝ (realL2ExternalTensor f.val g.val) k =
      inner ℝ (realL2ExternalTensor f.val g.val) w :=
    p4Q2PZ37ATL_excitation_coeff H beta hb fe ge
  change inner ℝ (PD H 2 x y) k = inner ℝ (PD H 2 x y) w
  rw [← huf,← hvg]
  change inner ℝ (realL2ExternalTensor (u.val+f.val) (v.val+g.val)) k =
      inner ℝ (realL2ExternalTensor (u.val+f.val) (v.val+g.val)) w
  simp only [realL2ExternalTensor_add_right,realL2ExternalTensor_add_left,inner_add_left,
    htt,hot,hto,hoo]

/-- The completed physical Gauss projection of the same normalized Wilson
kernel is exactly the vacuum tensor plus the already-certified ARC kernel. -/
theorem p4Q2PZ37ATL_gauss_kernel_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    QG H (NK H beta hb) = AddP H (VT H beta hb) (PK H beta hb) := by
  let k : XPair H := NK H beta hb
  let v : XPair H := VT H beta hb
  let p : XPair H := PK H beta hb
  have hv : v ∈ Carrier H 2 :=
    (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_eq_self_iff
      H 2 v).1 (p4Q2PZ37ATK_vacuum_fixed H beta hb)
  have hp : p ∈ Carrier H 2 := p4Q2PZ37ATL_projected_physical H beta hb
  have hw : AddP H v p ∈ Carrier H 2 := (Carrier H 2).add_mem hv hp
  refine @p4Q2PZ37ATL_eq_of_generator_inner_aux (XPair H) inferInstance inferInstance
    (Generators H 2) (QG H k) (AddP H v p) (p4Q2PZ37ATK_gauss_mem H k) hw ?_
  intro z hz
  rcases hz with ⟨⟨x,y⟩,rfl⟩
  exact (p4Q2PZ37ATL_gauss_pairing H x y k).trans
    (p4Q2PZ37ATL_all_physical_coeff H beta hb x y)

private theorem p4Q2PZ37ATL_center_eq_aux {E : Type*} [AddCommGroup E]
    (q v p : E) (he : q=v+p) : q-v=p := by rw [he]; abel

theorem p4Q2PZ37ATL_centered_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    p4Q2PZ37ATK_gaussCentered H beta hb = PK H beta hb :=
  @p4Q2PZ37ATL_center_eq_aux (XPair H) inferInstance
    (QG H (NK H beta hb)) (VT H beta hb) (PK H beta hb)
    (p4Q2PZ37ATL_gauss_kernel_eq H beta hb)

private theorem p4Q2PZ37ATL_norm_real_aux (a b : ℝ) (h : b=a-1) :
    a=1+b := by linarith only [h]

theorem p4Q2PZ37ATL_gauss_normSq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖QG H (NK H beta hb)‖^2 = 1+‖PK H beta hb‖^2 := by
  have h := p4Q2PZ37ATK_centered_normSq H beta hb
  rw [p4Q2PZ37ATL_centered_eq H beta hb] at h
  exact p4Q2PZ37ATL_norm_real_aux _ _ h

private theorem p4Q2PZ37ATL_leak_eq_aux {E : Type*} [AddCommGroup E]
    (k q v p : E) (he : q=v+p) : (k-v)-p=k-q := by rw [he]; abel

theorem p4Q2PZ37ATL_leakage_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    p4Q2PZ37ARC_kernelLeakage H beta hb =
      SubP H (NK H beta hb) (QG H (NK H beta hb)) :=
  @p4Q2PZ37ATL_leak_eq_aux (XPair H) inferInstance
    (NK H beta hb) (QG H (NK H beta hb)) (VT H beta hb) (PK H beta hb)
    (p4Q2PZ37ATL_gauss_kernel_eq H beta hb)

theorem p4Q2PZ37ATL_full_normSq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖NK H beta hb‖^2 = 1+‖PK H beta hb‖^2+
      ‖SubP H (NK H beta hb) (QG H (NK H beta hb))‖^2 := by
  have h := p4Q2PZ37ATK_gauss_normSq H (NK H beta hb)
  rw [p4Q2PZ37ATL_gauss_normSq H beta hb] at h
  exact h

theorem p4Q2PZ37ATL_physical_spectral_sum (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ j, Step H 2 h2 beta hb (basis j) = rho j • basis j) :
    ‖QG H (NK H beta hb)‖^2 = 1+(∑' j, (rho j)^2) := by
  rw [p4Q2PZ37ATL_gauss_normSq H beta hb,
    ← p4Q2PZ37ARC_quadratic_tsum H beta hb basis rho he]

theorem p4Q2PZ37ATL_full_spectral_sum (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ j, Step H 2 h2 beta hb (basis j) = rho j • basis j) :
    ‖NK H beta hb‖^2 = 1+(∑' j, (rho j)^2)+
      ‖SubP H (NK H beta hb) (QG H (NK H beta hb))‖^2 := by
  have h := p4Q2PZ37ATK_gauss_normSq H (NK H beta hb)
  rw [p4Q2PZ37ATL_physical_spectral_sum H beta hb basis rho he] at h
  exact h

theorem p4Q2PZ37ATL_physical_exponential (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    1+‖PK H beta hb‖^2 ≤ (1-Coeff beta)^(4*(H+1)^3)*‖NK H beta hb‖^2 := by
  rw [← p4Q2PZ37ATL_gauss_normSq H beta hb]
  exact p4Q2PZ37ATK_gauss_exponential H beta hb

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_vacuum_top
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_physical_pair_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_projected_physical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_gauss_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_top_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_left_mixed_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_right_mixed_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_excitation_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_all_physical_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_gauss_kernel_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_centered_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_gauss_normSq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_leakage_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_full_normSq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_physical_spectral_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_full_spectral_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATL_physical_exponential
