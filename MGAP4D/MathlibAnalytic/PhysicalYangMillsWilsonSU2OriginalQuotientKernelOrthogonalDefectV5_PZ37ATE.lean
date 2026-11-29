import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalAnchorAverageQuotientKernelV5_PZ37ATD
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! ATE R3A: exact orthogonal projection onto anchor quotient pair L2 and quantitative discarded kernel defect. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATE_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATE_two_pos

local instance p4Q2PZ37ATE_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATE_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATE_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATE_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATE_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATE_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATE_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATE_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATE_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATE_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATE_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATE_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATEFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATEAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATE_freeProb (H : ℕ) : IsProbabilityMeasure (ATEFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATE_anchorProb (H : ℕ) : IsProbabilityMeasure (ATEAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATEFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATE_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATEFreeHaar H).prod (ATEFreeHaar H)
private abbrev p4Q2PZ37ATE_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATEAnchorHaar H).prod (ATEAnchorHaar H)
private abbrev p4Q2PZ37ATE_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATE_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "FPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATE_freePairHaar H)
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATE_originalPairHaar H)
local notation "PPull" => p4Q2PZ37ATD_pairPull
local notation "AvgL2" => p4Q2PZ37ATD_averageL2
local notation "NA" => p4Q2PZ37ATD_normalizedAverage
local notation "PQ" => p4Q2PZ37ATD_pairCoords
local notation "PAction" => periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform
local notation "PUnit" => periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugePullbackLinearIsometry

private def p4Q2PZ37ATE_adjoint_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : E →ₗᵢ[ℝ] F) : F →L[ℝ] E :=
  j.toContinuousLinearMap.adjoint

private theorem p4Q2PZ37ATE_adjoint_inner_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : E →ₗᵢ[ℝ] F) (k : F) (v : E) :
    inner ℝ (p4Q2PZ37ATE_adjoint_aux j k) v = inner ℝ k (j v) := by
  exact ContinuousLinearMap.adjoint_inner_left j.toContinuousLinearMap v k

private theorem p4Q2PZ37ATE_left_inverse_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : E →ₗᵢ[ℝ] F) (v : E) :
    p4Q2PZ37ATE_adjoint_aux j (j v) = v := by
  apply ext_inner_right ℝ
  intro w
  calc
    _ = inner ℝ (j v) (j w) := p4Q2PZ37ATE_adjoint_inner_aux j (j v) w
    _ = _ := j.inner_map_map v w

private theorem p4Q2PZ37ATE_unique_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (j : E →ₗᵢ[ℝ] F) (k : F) (a : E)
    (ha : ∀ v : E, inner ℝ k (j v) = inner ℝ a v) :
    p4Q2PZ37ATE_adjoint_aux j k = a := by
  apply ext_inner_right ℝ
  intro v
  exact (p4Q2PZ37ATE_adjoint_inner_aux j k v).trans (ha v)

private theorem p4Q2PZ37ATE_residual_inner_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (j : E →ₗᵢ[ℝ] F) (k : F) (a v : E)
    (ha : ∀ w : E, inner ℝ k (j w) = inner ℝ a w) :
    inner ℝ (k-j a) (j v) = 0 := by
  rw [inner_sub_left, ha v, j.inner_map_map, sub_self]

private theorem p4Q2PZ37ATE_best_approx_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (j : E →ₗᵢ[ℝ] F) (k : F) (a v : E)
    (ha : ∀ w : E, inner ℝ k (j w) = inner ℝ a w) :
    ‖k-j v‖^2 = ‖k-j a‖^2 + ‖a-v‖^2 := by
  have he : k-j v = (k-j a)+j (a-v) := by
    rw [map_sub]
    abel
  have ho : inner ℝ (k-j a) (j (a-v)) = 0 :=
    p4Q2PZ37ATE_residual_inner_aux j k a (a-v) ha
  rw [he]
  simpa only [pow_two, j.norm_map] using norm_add_sq_eq_norm_sq_add_norm_sq_real ho

private theorem p4Q2PZ37ATE_norm_identity_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (j : E →ₗᵢ[ℝ] F) (k : F) (a : E)
    (ha : ∀ w : E, inner ℝ k (j w) = inner ℝ a w) :
    ‖k‖^2 = ‖a‖^2 + ‖k-j a‖^2 := by
  have h := p4Q2PZ37ATE_best_approx_aux j k a 0 ha
  simpa only [map_zero, sub_zero, add_comm] using h

private theorem p4Q2PZ37ATE_norm_eq_aux
    {E F R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    (k : F) (a : E) (r : R) (h : ‖k‖^2 = ‖a‖^2 + ‖r‖^2) :
    ‖a‖ = ‖k‖ ↔ r = 0 := by
  constructor
  · intro he
    have hz : ‖r‖ = 0 := by
      rw [he] at h
      nlinarith [sq_nonneg ‖r‖]
    exact norm_eq_zero.mp hz
  · intro hr
    rw [hr, norm_zero] at h
    nlinarith [norm_nonneg k,norm_nonneg a]

private theorem p4Q2PZ37ATE_strict_aux
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (k : F) (a : E) (r : F) (h : ‖k‖^2 = ‖a‖^2 + ‖r‖^2) :
    ‖a‖ < ‖k‖ ↔ r ≠ 0 := by
  have hle : ‖a‖ ≤ ‖k‖ := by
    nlinarith [norm_nonneg a,norm_nonneg k,sq_nonneg ‖r‖]
  rw [lt_iff_le_and_ne]
  exact ⟨fun hlt => fun hz => hlt.2 ((p4Q2PZ37ATE_norm_eq_aux k a r h).2 hz),
    fun hn => ⟨hle,fun he => hn ((p4Q2PZ37ATE_norm_eq_aux k a r h).1 he)⟩⟩

/-- Exact linear descent, defined on all original pair Haar L2. -/
def p4Q2PZ37ATE_descend (H : ℕ) : XPair H →L[ℝ] FPair H :=
  @p4Q2PZ37ATE_adjoint_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (PPull H)

local notation "Down" => p4Q2PZ37ATE_descend

theorem p4Q2PZ37ATE_descend_inner (H : ℕ) (k : XPair H) (v : FPair H) :
    inner ℝ (Down H k) v = inner ℝ k (PPull H v) := by
  exact @p4Q2PZ37ATE_adjoint_inner_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (PPull H) k v

theorem p4Q2PZ37ATE_descend_pull (H : ℕ) (v : FPair H) :
    Down H (PPull H v) = v := by
  exact @p4Q2PZ37ATE_left_inverse_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (PPull H) v

/-- The bounded Haar average of ATD is precisely the adjoint descent. -/
theorem p4Q2PZ37ATE_descend_raw (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    Down H (Raw H 2 h2 beta hb) = AvgL2 H beta hb := by
  exact @p4Q2PZ37ATE_unique_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (PPull H) (Raw H 2 h2 beta hb) (AvgL2 H beta hb)
    (p4Q2PZ37ATD_pair_inner H beta hb)

def p4Q2PZ37ATE_project (H : ℕ) : XPair H →L[ℝ] XPair H :=
  (PPull H).toContinuousLinearMap.comp (Down H)

local notation "Proj" => p4Q2PZ37ATE_project

theorem p4Q2PZ37ATE_project_apply (H : ℕ) (k : XPair H) :
    Proj H k = PPull H (Down H k) := by
  rfl

theorem p4Q2PZ37ATE_project_pull (H : ℕ) (v : FPair H) :
    Proj H (PPull H v) = PPull H v := by
  rw [p4Q2PZ37ATE_project_apply,p4Q2PZ37ATE_descend_pull]

theorem p4Q2PZ37ATE_project_idempotent (H : ℕ) (k : XPair H) :
    Proj H (Proj H k) = Proj H k := by
  rw [p4Q2PZ37ATE_project_apply H k,p4Q2PZ37ATE_project_pull]

def p4Q2PZ37ATE_residual (H : ℕ) (k : XPair H) : XPair H :=
  k-PPull H (Down H k)

local notation "Rem" => p4Q2PZ37ATE_residual

theorem p4Q2PZ37ATE_residual_inner (H : ℕ) (k : XPair H) (v : FPair H) :
    inner ℝ (Rem H k) (PPull H v) = 0 := by
  exact @p4Q2PZ37ATE_residual_inner_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance (PPull H) k (Down H k) v
    (fun w => (p4Q2PZ37ATE_descend_inner H k w).symm)

theorem p4Q2PZ37ATE_best_approx_identity (H : ℕ) (k : XPair H) (v : FPair H) :
    ‖k-PPull H v‖^2 = ‖Rem H k‖^2 + ‖Down H k-v‖^2 := by
  exact @p4Q2PZ37ATE_best_approx_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance (PPull H) k (Down H k) v
    (fun w => (p4Q2PZ37ATE_descend_inner H k w).symm)

theorem p4Q2PZ37ATE_best_approx (H : ℕ) (k : XPair H) (v : FPair H) :
    ‖Rem H k‖ ≤ ‖k-PPull H v‖ := by
  have h := p4Q2PZ37ATE_best_approx_identity H k v
  nlinarith [norm_nonneg (Rem H k), norm_nonneg (k-PPull H v), sq_nonneg ‖Down H k-v‖]

theorem p4Q2PZ37ATE_best_approx_unique (H : ℕ) (k : XPair H) (v : FPair H) :
    ‖k-PPull H v‖ = ‖Rem H k‖ ↔ v = Down H k := by
  have h := p4Q2PZ37ATE_best_approx_identity H k v
  have he := @p4Q2PZ37ATE_norm_eq_aux (XPair H) (XPair H) (FPair H)
    inferInstance inferInstance inferInstance (k-PPull H v) (Rem H k) (Down H k-v) h
  constructor
  · intro hv
    exact (sub_eq_zero.mp (he.mp hv.symm)).symm
  · intro hv
    exact (he.mpr (sub_eq_zero.mpr hv.symm)).symm

theorem p4Q2PZ37ATE_normSq_identity (H : ℕ) (k : XPair H) :
    ‖k‖^2 = ‖Down H k‖^2 + ‖Rem H k‖^2 := by
  exact @p4Q2PZ37ATE_norm_identity_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance (PPull H) k (Down H k)
    (fun w => (p4Q2PZ37ATE_descend_inner H k w).symm)

theorem p4Q2PZ37ATE_norm_eq_iff (H : ℕ) (k : XPair H) :
    ‖Down H k‖ = ‖k‖ ↔ Rem H k = 0 := by
  exact p4Q2PZ37ATE_norm_eq_aux k (Down H k) (Rem H k) (p4Q2PZ37ATE_normSq_identity H k)

theorem p4Q2PZ37ATE_strict_iff (H : ℕ) (k : XPair H) :
    ‖Down H k‖ < ‖k‖ ↔ Rem H k ≠ 0 := by
  exact p4Q2PZ37ATE_strict_aux k (Down H k) (Rem H k) (p4Q2PZ37ATE_normSq_identity H k)

theorem p4Q2PZ37ATE_residual_zero_iff (H : ℕ) (k : XPair H) :
    Rem H k = 0 ↔ ∃ v : FPair H, PPull H v = k := by
  constructor
  · intro he
    exact ⟨Down H k,(sub_eq_zero.mp he).symm⟩
  · rintro ⟨v,rfl⟩
    unfold p4Q2PZ37ATE_residual
    rw [p4Q2PZ37ATE_descend_pull,sub_self]

/-- Subtraction on one explicitly fixed pair-L2 carrier.
The two arguments are checked against the same domain before subtraction. -/
private abbrev p4Q2PZ37ATE_pairSub (H : ℕ) (k l : XPair H) : XPair H :=
  k-l

theorem p4Q2PZ37ATE_raw_normSq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖Raw H 2 h2 beta hb‖^2 = ‖AvgL2 H beta hb‖^2 +
      ‖p4Q2PZ37ATE_pairSub H (Raw H 2 h2 beta hb) (PPull H (AvgL2 H beta hb))‖^2 := by
  have h := p4Q2PZ37ATE_normSq_identity H (Raw H 2 h2 beta hb)
  unfold p4Q2PZ37ATE_residual at h
  rw [p4Q2PZ37ATE_descend_raw] at h
  exact h

theorem p4Q2PZ37ATE_descend_normalized (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    Down H (NK H beta hb) = NA H beta hb := by
  let c : ℝ := ‖T H 2 h2 beta hb‖⁻¹
  let k : XPair H := Raw H 2 h2 beta hb
  let a : FPair H := AvgL2 H beta hb
  change Down H (c • k) = c • a
  calc
    _ = c • Down H k := map_smul (Down H) c k
    _ = c • a := congrArg (fun u : FPair H => c • u)
      (p4Q2PZ37ATE_descend_raw H beta hb)

theorem p4Q2PZ37ATE_normalized_normSq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖NK H beta hb‖^2 = ‖NA H beta hb‖^2 +
      ‖p4Q2PZ37ATE_pairSub H (NK H beta hb) (PPull H (NA H beta hb))‖^2 := by
  have h := p4Q2PZ37ATE_normSq_identity H (NK H beta hb)
  unfold p4Q2PZ37ATE_residual at h
  rw [p4Q2PZ37ATE_descend_normalized] at h
  exact h

/-- The pair quotient loses both independent supported endpoint actions. -/
theorem p4Q2PZ37ATE_pairCoords_fixed (H : ℕ) (g w : Gauge H 2)
    (hg : Supported H g) (hw : Supported H w) (p : XP H) :
    PQ H (PAction H 2 g w p) = PQ H p := by
  apply Prod.ext
  · exact p4Q2PZ37ASY_coords_gauge H g hg p.1
  · exact p4Q2PZ37ASY_coords_gauge H w hw p.2

theorem p4Q2PZ37ATE_pairPull_fixed (H : ℕ) (g w : Gauge H 2)
    (hg : Supported H g) (hw : Supported H w) (v : FPair H) :
    PUnit H 2 g w (PPull H v) = PPull H v := by
  have ha := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugePullbackLinearIsometry_coeFn
    H 2 g w (PPull H v)
  have hb := p4Q2PZ37ATD_pairPull_ae H v
  have hc := (periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform_measurePreserving
    H 2 g w).quasiMeasurePreserving.ae_eq hb
  apply Lp.ext
  filter_upwards [ha,hb,hc] with p hpa hpb hpc
  calc
    _ = PPull H v (PAction H 2 g w p) := hpa
    _ = v (PQ H (PAction H 2 g w p)) := hpc
    _ = v (PQ H p) := congrArg (fun z : FP H => v z)
      (p4Q2PZ37ATE_pairCoords_fixed H g w hg hw p)
    _ = _ := hpb.symm

private theorem p4Q2PZ37ATE_defect_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (j : E →ₗᵢ[ℝ] F) (uact : F →ₗᵢ[ℝ] F) (k : F) (a : E)
    (hf : uact (j a) = j a) :
    ‖uact k-k‖ ≤ 2*‖k-j a‖ := by
  let r := k-j a
  have he : uact k-k = uact r-r := by
    dsimp [r]
    rw [map_sub,hf]
    abel
  rw [he]
  calc
    _ ≤ ‖uact r‖+‖r‖ := norm_sub_le _ _
    _ = 2*‖r‖ := by rw [uact.norm_map]; ring

theorem p4Q2PZ37ATE_gauge_defect_bound (H : ℕ) (g w : Gauge H 2)
    (hg : Supported H g) (hw : Supported H w) (k : XPair H) :
    ‖p4Q2PZ37ATE_pairSub H (PUnit H 2 g w k) k‖ ≤ 2*‖Rem H k‖ := by
  exact @p4Q2PZ37ATE_defect_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance (PPull H) (PUnit H 2 g w) k (Down H k)
    (p4Q2PZ37ATE_pairPull_fixed H g w hg hw (Down H k))

theorem p4Q2PZ37ATE_strict_of_gauge_defect (H : ℕ) (g w : Gauge H 2)
    (hg : Supported H g) (hw : Supported H w) (k : XPair H)
    (hn : PUnit H 2 g w k ≠ k) :
    ‖Down H k‖ < ‖k‖ := by
  apply (p4Q2PZ37ATE_strict_iff H k).2
  intro hz
  have h := p4Q2PZ37ATE_gauge_defect_bound H g w hg hw k
  rw [hz,norm_zero,mul_zero] at h
  have hzero : p4Q2PZ37ATE_pairSub H (PUnit H 2 g w k) k = 0 :=
    norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  let u : XPair H := PUnit H 2 g w k
  change u-k = 0 at hzero
  exact hn (sub_eq_zero.mp hzero)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_descend_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_descend_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_descend_raw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_project_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_project_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_project_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_residual_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_best_approx_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_best_approx
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_best_approx_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_normSq_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_norm_eq_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_strict_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_residual_zero_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_raw_normSq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_descend_normalized
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_normalized_normSq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_pairCoords_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_pairPull_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_gauge_defect_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATE_strict_of_gauge_defect
