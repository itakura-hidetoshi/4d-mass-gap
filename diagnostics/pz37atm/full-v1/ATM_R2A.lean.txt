import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalExactPhysicalKernelV5_PZ37ATL
import MGAP4D.MathlibAnalytic.CompactGaugeWilsonGaugeInvariance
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

/-! ATM R2A: literal compact SU(2) right gauge Haar average equals the completed Gauss projection of the genuine Wilson kernel. Direct three-Haar physical spectral budget; no uniform bound asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATM_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATM_two_pos

local instance p4Q2PZ37ATM_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATM_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATM_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATM_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATM_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATM_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATM_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATM_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATM_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATM_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATM_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATM_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATMFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATMAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATM_freeProb (H : ℕ) : IsProbabilityMeasure (ATMFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATM_anchorProb (H : ℕ) : IsProbabilityMeasure (ATMAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATMFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATM_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATMFreeHaar H).prod (ATMFreeHaar H)
private abbrev p4Q2PZ37ATM_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATMAnchorHaar H).prod (ATMAnchorHaar H)
private abbrev p4Q2PZ37ATM_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATM_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "FPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATM_freePairHaar H)
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATM_originalPairHaar H)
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

local instance p4Q2PZ37ATM_haarProb : IsProbabilityMeasure η :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "O" => PeriodicHypercubicEvenSpatialSliceOffTargetLink
private abbrev p4Q2PZ37ATM_ctx (H : ℕ) (e : Link H) :=
  Cfg H 2 × (O H e → G)
local notation "Ctx" => p4Q2PZ37ATM_ctx
private def p4Q2PZ37ATM_outer (H : ℕ) (e : Link H) : Measure (Ctx H e) :=
  (Mu H 2).prod (Measure.pi (fun _ : O H e => η))
local notation "Outer" => p4Q2PZ37ATM_outer
local notation "ESplit" => p4Q2CJ_directLinkJointMeasurableEquiv




local notation "Carrier" => periodicHypercubicEvenSpecialUnitaryPhysicalPairCarrier
local notation "KF" => p4Q2PZ37ATD_rawFunction

private abbrev p4Q2PZ37ATM_gauss (H : ℕ) : XPair H →L[ℝ] XPair H :=
  periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection H 2
local notation "QG" => p4Q2PZ37ATM_gauss

/-- The normalized Haar law of the full finite product vertex gauge group. -/
def p4Q2PZ37ATM_gaugeHaar (H : ℕ) : Measure (GaugeT H 2) :=
  normalizedCompactHaar (GaugeT H 2)
local notation "Nu" => p4Q2PZ37ATM_gaugeHaar

local instance p4Q2PZ37ATM_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)

/-- Vary only the right endpoint. -/
def p4Q2PZ37ATM_rightMap (H : ℕ) (p : XP H × GaugeT H 2) : XP H :=
  (p.1.1, GT H 2 p.2 p.1.2)
local notation "RMap" => p4Q2PZ37ATM_rightMap

theorem p4Q2PZ37ATM_rightMap_continuous (H : ℕ) :
    Continuous (RMap H) := by
  apply continuous_fst.fst.prodMk
  apply continuous_pi
  intro e
  change Continuous (fun p : XP H × GaugeT H 2 =>
    p.2 e.1 * p.1.2 e * (p.2 (Shift H e.1 e.2))⁻¹)
  fun_prop

theorem p4Q2PZ37ATM_rightMap_fixed (H : ℕ) (g : GaugeT H 2) (p : XP H) :
    RMap H (p,g) = PAction H 2 1 g p := by
  change (p.1, GT H 2 g p.2) = (GT H 2 1 p.1, GT H 2 g p.2)
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_one]

theorem p4Q2PZ37ATM_rightMap_preserving (H : ℕ) (g : GaugeT H 2) :
    MeasurePreserving (fun p : XP H => RMap H (p,g))
      (p4Q2PZ37ATM_originalPairHaar H) (p4Q2PZ37ATM_originalPairHaar H) := by
  have he : (fun p : XP H => RMap H (p,g)) = PAction H 2 1 g :=
    funext (p4Q2PZ37ATM_rightMap_fixed H g)
  rw [he]
  exact periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform_measurePreserving
    H 2 1 g

/-- Literal right Haar average of the unnormalized original Wilson kernel. -/
def p4Q2PZ37ATM_average (H : ℕ) (beta : ℝ) (p : XP H) : ℝ :=
  ∫ g : GaugeT H 2, KF H beta (RMap H (p,g)) ∂(Nu H)
local notation "GA" => p4Q2PZ37ATM_average

theorem p4Q2PZ37ATM_average_measurable (H : ℕ) (beta : ℝ) :
    Measurable (GA H beta) := by
  exact (((p4Q2PZ37ATD_raw_measurable H beta).comp
    (p4Q2PZ37ATM_rightMap_continuous H).measurable).stronglyMeasurable.integral_prod_right'
      (ν := Nu H)).measurable

private theorem p4Q2PZ37ATM_average_bounds_aux
    {α : Type*} [MeasurableSpace α] (nu : Measure α) [IsProbabilityMeasure nu]
    (f : α → ℝ) (hl : ∀ a, 0 ≤ f a) (hu : ∀ a, f a ≤ 1) :
    0 ≤ ∫ a, f a ∂nu ∧ (∫ a, f a ∂nu) ≤ 1 := by
  refine ⟨integral_nonneg_of_ae (ae_of_all _ hl), ?_⟩
  have h := integral_mono_of_nonneg (ae_of_all nu hl)
    (integrable_const (μ := nu) (1 : ℝ)) (ae_of_all nu hu)
  simpa using h

theorem p4Q2PZ37ATM_average_bounds (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (p : XP H) :
    0 ≤ GA H beta p ∧ GA H beta p ≤ 1 := by
  apply p4Q2PZ37ATM_average_bounds_aux (Nu H)
  · intro g
    exact (periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_pos
      H 2 beta (RMap H (p,g)).1 (RMap H (p,g)).2).le
  · intro g
    exact periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_le_one
      H 2 h2 beta hb (RMap H (p,g)).1 (RMap H (p,g)).2

theorem p4Q2PZ37ATM_average_memLp (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    MemLp (GA H beta) 2 (p4Q2PZ37ATM_originalPairHaar H) := by
  apply MemLp.of_bound (p4Q2PZ37ATM_average_measurable H beta).aestronglyMeasurable 1
  apply ae_of_all
  intro p
  have h := p4Q2PZ37ATM_average_bounds H beta hb p
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

def p4Q2PZ37ATM_averageL2 (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) : XPair H :=
  (p4Q2PZ37ATM_average_memLp H beta hb).toLp (GA H beta)
local notation "GAL" => p4Q2PZ37ATM_averageL2

theorem p4Q2PZ37ATM_average_ae (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    (fun p => GAL H beta hb p) =ᵐ[p4Q2PZ37ATM_originalPairHaar H] GA H beta :=
  (p4Q2PZ37ATM_average_memLp H beta hb).coeFn_toLp

/-- Diagonal Wilson invariance changes the two endpoint transformations
to a left/right multiplication of the integrating gauge variable. -/
theorem p4Q2PZ37ATM_integrand_transport (H : ℕ) (beta : ℝ)
    (a b g : GaugeT H 2) (p : XP H) :
    KF H beta (RMap H (PAction H 2 a b p,g)) =
      KF H beta (RMap H (p,a⁻¹*g*b)) := by
  change Kernel H 2 beta (GT H 2 a p.1) (GT H 2 g (GT H 2 b p.2)) =
      Kernel H 2 beta p.1 (GT H 2 (a⁻¹*g*b) p.2)
  have he : GT H 2 a (GT H 2 (a⁻¹*g*b) p.2) =
      GT H 2 g (GT H 2 b p.2) := by
    have hg : a * (a⁻¹*g*b) = g*b := by group
    calc
      _ = GT H 2 (a*(a⁻¹*g*b)) p.2 :=
        (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_mul
          H 2 a (a⁻¹*g*b) p.2).symm
      _ = GT H 2 (g*b) p.2 :=
        congrArg (fun q : GaugeT H 2 => GT H 2 q p.2) hg
      _ = _ := periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_mul
        H 2 g b p.2
  rw [← he]
  exact periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_gaugeInvariant
    H 2 beta a p.1 (GT H 2 (a⁻¹*g*b) p.2)

private theorem p4Q2PZ37ATM_integral_preserving_aux
    {α : Type*} [MeasurableSpace α] (mu : Measure α)
    (r : α → α) (hr : MeasurePreserving r mu mu)
    (f : α → ℝ) (hf : Measurable f) :
    (∫ x, f (r x) ∂mu) = ∫ x, f x ∂mu := by
  have h := integral_map_of_stronglyMeasurable (μ := mu)
    (f := f) hr.measurable hf.stronglyMeasurable
  rw [hr.map_eq] at h
  exact h.symm

theorem p4Q2PZ37ATM_average_invariant (H : ℕ) (beta : ℝ)
    (a b : GaugeT H 2) (p : XP H) :
    GA H beta (PAction H 2 a b p) = GA H beta p := by
  let f : GaugeT H 2 → ℝ := fun g => KF H beta (RMap H (p,g))
  have hf : Measurable f := (p4Q2PZ37ATD_raw_measurable H beta).comp
    ((p4Q2PZ37ATM_rightMap_continuous H).measurable.comp
      (measurable_const.prodMk measurable_id))
  have hr : MeasurePreserving (fun g : GaugeT H 2 => a⁻¹*g*b) (Nu H) (Nu H) :=
    normalizedCompactHaar_measurePreserving_mul_left_right (GaugeT H 2) a⁻¹ b
  calc
    _ = ∫ g : GaugeT H 2, f (a⁻¹*g*b) ∂(Nu H) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun g => p4Q2PZ37ATM_integrand_transport H beta a b g p)
    _ = _ := p4Q2PZ37ATM_integral_preserving_aux (Nu H) _ hr f hf

theorem p4Q2PZ37ATM_average_physical (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    GAL H beta hb ∈ Carrier H 2 := by
  apply (periodicHypercubicEvenSpecialUnitary_mem_physicalPairCarrier_iff_independentGaugeFixed
    H 2 (GAL H beta hb)).2
  intro a b
  have he := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugePullbackLinearIsometry_coeFn
    H 2 a b (GAL H beta hb)
  have ha := p4Q2PZ37ATM_average_ae H beta hb
  have hp := (periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform_measurePreserving
    H 2 a b).quasiMeasurePreserving.ae_eq ha
  apply Lp.ext
  filter_upwards [he,ha,hp] with p h₀ h₁ h₃
  calc
    _ = GAL H beta hb (PAction H 2 a b p) := h₀
    _ = GA H beta (PAction H 2 a b p) := h₃
    _ = GA H beta p := p4Q2PZ37ATM_average_invariant H beta a b p
    _ = _ := h₁.symm

/-- Weighted Fubini for a bounded kernel and an integrable test.  Invariance
of the test is only required separately almost everywhere for each gauge. -/
private theorem p4Q2PZ37ATM_weighted_aux
    {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (mu : Measure X) (nu : Measure A) [SFinite mu] [IsProbabilityMeasure nu]
    (r : X × A → X) (hr : Measurable r)
    (k f : X → ℝ) (hk : Measurable k) (hf : Measurable f)
    (hkB : ∀ x, ‖k x‖ ≤ 1) (hfi : Integrable f mu) :
    (∫ x, (∫ a, k (r (x,a)) ∂nu)*f x ∂mu) =
      ∫ a, (∫ x, k (r (x,a))*f x ∂mu) ∂nu := by
  have ht : Integrable (fun p : X × A => f p.1) (mu.prod nu) := by
    simpa only [mul_one] using hfi.mul_prod (integrable_const (μ := nu) (1 : ℝ))
  have hi : Integrable (fun p : X × A => k (r p)*f p.1) (mu.prod nu) := by
    apply ht.mono ((hk.comp hr).mul (hf.comp measurable_fst)).aestronglyMeasurable
    apply ae_of_all
    intro p
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hkB (r p))
  calc
    _ = ∫ x, ∫ a, k (r (x,a))*f x ∂nu ∂mu := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => (integral_mul_const (f x) (fun a => k (r (x,a)))).symm)
    _ = ∫ p : X × A, k (r p)*f p.1 ∂(mu.prod nu) := (integral_prod _ hi).symm
    _ = _ := integral_prod_symm _ hi

theorem p4Q2PZ37ATM_weighted_integral (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (f : XP H → ℝ) (hf : Measurable f)
    (hfi : Integrable f (p4Q2PZ37ATM_originalPairHaar H)) :
    (∫ p, GA H beta p*f p ∂(p4Q2PZ37ATM_originalPairHaar H)) =
      ∫ g : GaugeT H 2, (∫ p, KF H beta (RMap H (p,g))*f p
        ∂(p4Q2PZ37ATM_originalPairHaar H)) ∂(Nu H) := by
  refine p4Q2PZ37ATM_weighted_aux (p4Q2PZ37ATM_originalPairHaar H) (Nu H)
    (RMap H) (p4Q2PZ37ATM_rightMap_continuous H).measurable
    (KF H beta) f (p4Q2PZ37ATD_raw_measurable H beta) hf ?_ hfi
  intro p
  rw [Real.norm_eq_abs]
  exact periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_abs_le_one
    H 2 h2 beta hb p.1 p.2

private theorem p4Q2PZ37ATM_inner_reps_aux
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (x y : Lp ℝ 2 mu) (f g : X → ℝ)
    (hf : (fun p => x p) =ᵐ[mu] f) (hg : (fun p => y p) =ᵐ[mu] g) :
    inner ℝ x y = ∫ p, f p*g p ∂mu := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with p hp hq
  rw [hp,hq]
  exact mul_comm _ _

theorem p4Q2PZ37ATM_physical_pairing (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (f : XPair H) (hf : f ∈ Carrier H 2) :
    inner ℝ (GAL H beta hb) f = inner ℝ (Raw H 2 h2 beta hb) f := by
  let mu := p4Q2PZ37ATM_originalPairHaar H
  have hfm : Measurable (fun p : XP H => f p) := (Lp.stronglyMeasurable f).measurable
  have hfi : Integrable (fun p : XP H => f p) mu :=
    (Lp.memLp f).integrable (by norm_num)
  have hr : (fun p : XP H => Raw H 2 h2 beta hb p) =ᵐ[mu] KF H beta :=
    periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2_coeFn H 2 h2 beta hb
  have hfix := (periodicHypercubicEvenSpecialUnitary_mem_physicalPairCarrier_iff_independentGaugeFixed
    H 2 f).1 hf
  have hfiber (g : GaugeT H 2) :
      (∫ p : XP H, KF H beta (RMap H (p,g))*f p ∂mu) =
        ∫ p : XP H, KF H beta p*f p ∂mu := by
    have he := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugePullbackLinearIsometry_coeFn
      H 2 1 g f
    rw [hfix 1 g] at he
    have hae : (fun p : XP H => f p) =ᵐ[mu] (fun p => f (RMap H (p,g))) := by
      filter_upwards [he] with p hp
      rw [p4Q2PZ37ATM_rightMap_fixed H g p]
      exact hp
    calc
      _ = ∫ p : XP H, KF H beta (RMap H (p,g))*f (RMap H (p,g)) ∂mu := by
        apply integral_congr_ae
        filter_upwards [hae] with p hp
        rw [← hp]
      _ = _ := p4Q2PZ37ATM_integral_preserving_aux mu _
        (p4Q2PZ37ATM_rightMap_preserving H g) (fun p => KF H beta p*f p)
        ((p4Q2PZ37ATD_raw_measurable H beta).mul hfm)
  calc
    _ = ∫ p : XP H, GA H beta p*f p ∂mu :=
      p4Q2PZ37ATM_inner_reps_aux mu (GAL H beta hb) f (GA H beta) (fun p => f p)
        (p4Q2PZ37ATM_average_ae H beta hb) (Filter.EventuallyEq.rfl)
    _ = ∫ g : GaugeT H 2, (∫ p : XP H, KF H beta (RMap H (p,g))*f p ∂mu) ∂(Nu H) :=
      p4Q2PZ37ATM_weighted_integral H beta hb (fun p => f p) hfm hfi
    _ = ∫ _g : GaugeT H 2, (∫ p : XP H, KF H beta p*f p ∂mu) ∂(Nu H) := by
      apply integral_congr_ae
      exact ae_of_all _ hfiber
    _ = ∫ p : XP H, KF H beta p*f p ∂mu := by simp
    _ = _ := (p4Q2PZ37ATM_inner_reps_aux mu (Raw H 2 h2 beta hb) f (KF H beta)
      (fun p => f p) hr (Filter.EventuallyEq.rfl)).symm

private theorem p4Q2PZ37ATM_projection_unique_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →L[ℝ] E) (k a : E) (ha : P a=a) (hi : P (P k)=P k)
    (hs : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (ht : ∀ f, P f=f → inner ℝ a f=inner ℝ k f) : a=P k := by
  let d : E := a-P k
  have hd : P d=d := by
    dsimp [d]
    rw [map_sub,ha,hi]
  have h := ht d hd
  have hP : inner ℝ (P k) d = inner ℝ k d := (hs k d).trans (congrArg (inner ℝ k) hd)
  have hz : inner ℝ d d=0 := by
    change inner ℝ (a-P k) d=0
    rw [inner_sub_left,h,hP,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

theorem p4Q2PZ37ATM_raw_gauss_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    GAL H beta hb = QG H (Raw H 2 h2 beta hb) := by
  let k : XPair H := Raw H 2 h2 beta hb
  let a : XPair H := GAL H beta hb
  have hfix (z : XPair H) : QG H z = z ↔ z ∈ Carrier H 2 :=
    periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_eq_self_iff H 2 z
  refine @p4Q2PZ37ATM_projection_unique_aux (XPair H) inferInstance inferInstance
    (QG H) k a ((hfix a).2 (p4Q2PZ37ATM_average_physical H beta hb))
    ((hfix (QG H k)).2 (p4Q2PZ37ATK_gauss_mem H k))
    (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_inner H 2) ?_
  intro f hf
  exact p4Q2PZ37ATM_physical_pairing H beta hb f ((hfix f).1 hf)

def p4Q2PZ37ATM_normalizedAverage (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) : XPair H :=
  ‖T H 2 h2 beta hb‖⁻¹ • GAL H beta hb
local notation "NGA" => p4Q2PZ37ATM_normalizedAverage

private theorem p4Q2PZ37ATM_map_smul_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (a : ℝ) (x : E) : P (a • x)=a • P x :=
  map_smul P a x

theorem p4Q2PZ37ATM_normalized_gauss_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    NGA H beta hb = QG H (NK H beta hb) := by
  change ‖T H 2 h2 beta hb‖⁻¹ • GAL H beta hb =
    QG H (‖T H 2 h2 beta hb‖⁻¹ • Raw H 2 h2 beta hb)
  rw [p4Q2PZ37ATM_raw_gauss_eq H beta hb]
  exact (@p4Q2PZ37ATM_map_smul_aux (XPair H) inferInstance inferInstance
    (QG H) _ _).symm

theorem p4Q2PZ37ATM_normalized_normSq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖NGA H beta hb‖^2 = 1+‖PK H beta hb‖^2 := by
  rw [p4Q2PZ37ATM_normalized_gauss_eq H beta hb]
  exact p4Q2PZ37ATL_gauss_normSq H beta hb

/-- Direct raw three-Haar overlap, without subtracting a large gauge defect. -/
theorem p4Q2PZ37ATM_raw_overlap (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖GAL H beta hb‖^2 =
      ∫ g : GaugeT H 2, (∫ p : XP H, KF H beta (RMap H (p,g))*KF H beta p
        ∂(p4Q2PZ37ATM_originalPairHaar H)) ∂(Nu H) := by
  let mu := p4Q2PZ37ATM_originalPairHaar H
  let a : XPair H := GAL H beta hb
  let k : XPair H := Raw H 2 h2 beta hb
  have hself : inner ℝ a a = inner ℝ k a :=
    p4Q2PZ37ATM_physical_pairing H beta hb a (p4Q2PZ37ATM_average_physical H beta hb)
  have hr : (fun p : XP H => k p) =ᵐ[mu] KF H beta :=
    periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2_coeFn H 2 h2 beta hb
  have hfi : Integrable (KF H beta) mu := by
    have h : Integrable (fun p : XP H => k p) mu :=
      (Lp.memLp k).integrable (by norm_num)
    exact h.congr hr
  calc
    _ = inner ℝ a a := (real_inner_self_eq_norm_sq a).symm
    _ = inner ℝ k a := hself
    _ = inner ℝ a k := real_inner_comm a k
    _ = ∫ p : XP H, GA H beta p*KF H beta p ∂mu :=
      p4Q2PZ37ATM_inner_reps_aux mu a k (GA H beta) (KF H beta)
        (p4Q2PZ37ATM_average_ae H beta hb) hr
    _ = _ := p4Q2PZ37ATM_weighted_integral H beta hb (KF H beta)
      (p4Q2PZ37ATD_raw_measurable H beta) hfi

private theorem p4Q2PZ37ATM_scale_sq_aux {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (x : E) :
    ‖a • x‖^2=a^2*‖x‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

/-- Evaluate the genuine physical Hilbert-Schmidt budget by a positive
gauge-averaged integral; the unit vacuum is the only subtraction. -/
theorem p4Q2PZ37ATM_physical_integral_budget (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    1+‖PK H beta hb‖^2 =
      (‖T H 2 h2 beta hb‖⁻¹)^2 *
        (∫ g : GaugeT H 2, (∫ p : XP H, KF H beta (RMap H (p,g))*KF H beta p
          ∂(p4Q2PZ37ATM_originalPairHaar H)) ∂(Nu H)) := by
  rw [← p4Q2PZ37ATM_normalized_normSq H beta hb]
  calc
    _ = (‖T H 2 h2 beta hb‖⁻¹)^2*‖GAL H beta hb‖^2 :=
      @p4Q2PZ37ATM_scale_sq_aux (XPair H) inferInstance inferInstance _ _
    _ = _ := congrArg (fun z : ℝ => (‖T H 2 h2 beta hb‖⁻¹)^2*z)
      (p4Q2PZ37ATM_raw_overlap H beta hb)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_gaugeHaar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_rightMap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_rightMap_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_rightMap_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_rightMap_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_average_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_average_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_average_memLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_averageL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_average_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_integrand_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_average_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_average_physical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_weighted_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_physical_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_raw_gauss_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_normalizedAverage
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_normalized_gauss_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_normalized_normSq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_raw_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATM_physical_integral_budget
