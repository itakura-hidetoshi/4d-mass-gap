import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalQuotientExcitationTransferV5_PZ37ATC
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! ATD R3A: independent endpoint anchor Haar averaging, exact quotient pair law and kernel matrix coefficients. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATD_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATD_two_pos

local instance p4Q2PZ37ATD_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATD_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATD_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATD_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATD_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATD_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATD_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATD_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATD_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATD_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATD_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATD_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATDFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATDAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATD_freeProb (H : ℕ) : IsProbabilityMeasure (ATDFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATD_anchorProb (H : ℕ) : IsProbabilityMeasure (ATDAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATDFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATD_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATDFreeHaar H).prod (ATDFreeHaar H)
private abbrev p4Q2PZ37ATD_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATDAnchorHaar H).prod (ATDAnchorHaar H)
private abbrev p4Q2PZ37ATD_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATD_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance

private theorem p4Q2PZ37ATD_inverse_aux
    {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
    (m : Measure X) (n : Measure B) (j : X → B) (r : B → X)
    (hj : MeasurePreserving j m n) (hr : Measurable r)
    (hi : ∀ x : X, r (j x) = x) : MeasurePreserving r n m := by
  refine ⟨hr, ?_⟩
  have he : r ∘ j = id := funext hi
  rw [← hj.map_eq, Measure.map_map hr hj.measurable, he, Measure.map_id]

/-- Reordering the independent anchor and free-coordinate product laws. -/
private theorem p4Q2PZ37ATD_shuffle_aux
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ma : Measure A) (mb : Measure B)
    [IsProbabilityMeasure ma] [IsProbabilityMeasure mb] :
    MeasurePreserving
      (fun p : (B × B) × (A × A) => ((p.2.1,p.1.1),(p.2.2,p.1.2)))
      ((mb.prod mb).prod (ma.prod ma))
      ((ma.prod mb).prod (ma.prod mb)) := by
  let e₁ : (A × A) × (B × B) ≃ᵐ A × (A × (B × B)) := MeasurableEquiv.prodAssoc
  let e₂ : (A × B) × B ≃ᵐ A × (B × B) := MeasurableEquiv.prodAssoc
  let e₃ : (B × A) × B ≃ᵐ B × (A × B) := MeasurableEquiv.prodAssoc
  let e₄ : (A × B) × (A × B) ≃ᵐ A × (B × (A × B)) := MeasurableEquiv.prodAssoc
  have h₀ : MeasurePreserving (Prod.swap : (B × B) × (A × A) → (A × A) × (B × B))
      ((mb.prod mb).prod (ma.prod ma)) ((ma.prod ma).prod (mb.prod mb)) :=
    Measure.measurePreserving_swap
  have h₁ : MeasurePreserving e₁ ((ma.prod ma).prod (mb.prod mb))
      (ma.prod (ma.prod (mb.prod mb))) :=
    measurePreserving_prodAssoc ma ma (mb.prod mb)
  have h₂ : MeasurePreserving e₂ ((ma.prod mb).prod mb) (ma.prod (mb.prod mb)) :=
    measurePreserving_prodAssoc ma mb mb
  have h₂i : MeasurePreserving e₂.symm (ma.prod (mb.prod mb)) ((ma.prod mb).prod mb) :=
    p4Q2PZ37ATD_inverse_aux _ _ e₂ e₂.symm h₂ e₂.symm.measurable e₂.symm_apply_apply
  have hsa : MeasurePreserving (Prod.swap : A × B → B × A) (ma.prod mb) (mb.prod ma) :=
    Measure.measurePreserving_swap
  have hib : MeasurePreserving (id : B → B) mb mb := ⟨measurable_id, Measure.map_id⟩
  have h₃ : MeasurePreserving e₃ ((mb.prod ma).prod mb) (mb.prod (ma.prod mb)) :=
    measurePreserving_prodAssoc mb ma mb
  have hm := h₃.comp ((hsa.prod hib).comp h₂i)
  have hia : MeasurePreserving (id : A → A) ma ma := ⟨measurable_id, Measure.map_id⟩
  have h₄ : MeasurePreserving e₄ ((ma.prod mb).prod (ma.prod mb))
      (ma.prod (mb.prod (ma.prod mb))) :=
    measurePreserving_prodAssoc ma mb (ma.prod mb)
  have h₄i : MeasurePreserving e₄.symm (ma.prod (mb.prod (ma.prod mb)))
      ((ma.prod mb).prod (ma.prod mb)) :=
    p4Q2PZ37ATD_inverse_aux _ _ e₄ e₄.symm h₄ e₄.symm.measurable e₄.symm_apply_apply
  exact h₄i.comp ((hia.prod hm).comp (h₁.comp h₀))

private theorem p4Q2PZ37ATD_pair_rec_aux
    {X A B : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    (m : Measure X) (ma : Measure A) (mb : Measure B)
    [IsProbabilityMeasure ma] [IsProbabilityMeasure mb]
    (r : A × B → X) (hr : MeasurePreserving r (ma.prod mb) m) :
    MeasurePreserving
      (fun p : (B × B) × (A × A) => (r (p.2.1,p.1.1),r (p.2.2,p.1.2)))
      ((mb.prod mb).prod (ma.prod ma)) (m.prod m) := by
  exact (hr.prod hr).comp (p4Q2PZ37ATD_shuffle_aux ma mb)

theorem p4Q2PZ37ATD_reconstruct_preserving (H : ℕ) :
    MeasurePreserving (Function.uncurry (Rec H)) ((ATDAnchorHaar H).prod (ATDFreeHaar H)) (Mu H 2) := by
  exact @p4Q2PZ37ATD_inverse_aux (Cfg H 2) (AC H × FC H)
    inferInstance inferInstance (Mu H 2) ((ATDAnchorHaar H).prod (ATDFreeHaar H))
    (fun A => ((Split H A).2,Coords H A)) (Function.uncurry (Rec H))
    (p4Q2PZ37ASZ_joint_preserving H) (p4Q2PZ37ATA_reconstruct_joint_measurable H)
    (p4Q2PZ37ATA_reconstruct_original H)

theorem p4Q2PZ37ATD_coords_reconstruct (H : ℕ) (a : AC H) (z : FC H) :
    Coords H (Rec H a z) = z := by
  unfold p4Q2PZ37ATA_reconstruct
  rw [p4Q2PZ37ASY_coords_gauge H _ (p4Q2PZ37ATA_positive_supported H a),
    p4Q2PZ37ASY_coords_extend]

def p4Q2PZ37ATD_pairCoords (H : ℕ) : XP H → FP H :=
  Prod.map (Coords H) (Coords H)

local notation "PQ" => p4Q2PZ37ATD_pairCoords

theorem p4Q2PZ37ATD_pairCoords_preserving (H : ℕ) :
    MeasurePreserving (PQ H) (p4Q2PZ37ATD_originalPairHaar H) (p4Q2PZ37ATD_freePairHaar H) := by
  exact (p4Q2PZ37ASZ_coords_preserving H).prod (p4Q2PZ37ASZ_coords_preserving H)

def p4Q2PZ37ATD_pairReconstruct (H : ℕ) (p : FP H × AP H) : XP H :=
  (Rec H p.2.1 p.1.1,Rec H p.2.2 p.1.2)

local notation "PR" => p4Q2PZ37ATD_pairReconstruct

theorem p4Q2PZ37ATD_pairReconstruct_preserving (H : ℕ) :
    MeasurePreserving (PR H) ((p4Q2PZ37ATD_freePairHaar H).prod (p4Q2PZ37ATD_anchorPairHaar H)) (p4Q2PZ37ATD_originalPairHaar H) := by
  exact @p4Q2PZ37ATD_pair_rec_aux (Cfg H 2) (AC H) (FC H)
    inferInstance inferInstance inferInstance (Mu H 2) (ATDAnchorHaar H) (ATDFreeHaar H)
    inferInstance inferInstance (Function.uncurry (Rec H))
    (p4Q2PZ37ATD_reconstruct_preserving H)

theorem p4Q2PZ37ATD_pairCoords_reconstruct (H : ℕ) (p : FP H × AP H) :
    PQ H (PR H p) = p.1 := by
  apply Prod.ext
  · exact p4Q2PZ37ATD_coords_reconstruct H p.2.1 p.1.1
  · exact p4Q2PZ37ATD_coords_reconstruct H p.2.2 p.1.2

def p4Q2PZ37ATD_rawFunction (H : ℕ) (beta : ℝ) (p : XP H) : ℝ :=
  Kernel H 2 beta p.1 p.2

local notation "KF" => p4Q2PZ37ATD_rawFunction

theorem p4Q2PZ37ATD_raw_measurable (H : ℕ) (beta : ℝ) :
    Measurable (KF H beta) := by
  exact (periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_continuous H 2 beta).measurable

/-- Average the literal one-slab kernel over independent endpoint anchors. -/
def p4Q2PZ37ATD_average (H : ℕ) (beta : ℝ) (z : FP H) : ℝ :=
  ∫ a : AP H, KF H beta (PR H (z,a)) ∂(p4Q2PZ37ATD_anchorPairHaar H)

local notation "Avg" => p4Q2PZ37ATD_average

private theorem p4Q2PZ37ATD_average_measurable_aux
    {X A B : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    (ma : Measure A) [SFinite ma] (r : B × A → X) (k : X → ℝ)
    (hr : Measurable r) (hk : Measurable k) :
    Measurable (fun z : B => ∫ a : A, k (r (z,a)) ∂ma) := by
  exact ((hk.comp hr).stronglyMeasurable.integral_prod_right' (ν := ma)).measurable

theorem p4Q2PZ37ATD_average_measurable (H : ℕ) (beta : ℝ) :
    Measurable (Avg H beta) := by
  exact @p4Q2PZ37ATD_average_measurable_aux (XP H) (AP H) (FP H)
    inferInstance inferInstance inferInstance (p4Q2PZ37ATD_anchorPairHaar H) inferInstance (PR H) (KF H beta)
    (p4Q2PZ37ATD_pairReconstruct_preserving H).measurable
    (p4Q2PZ37ATD_raw_measurable H beta)

private theorem p4Q2PZ37ATD_average_bounds_aux
    {A : Type*} [MeasurableSpace A] (ma : Measure A) [IsProbabilityMeasure ma]
    (f : A → ℝ) (hl : ∀ a, 0 ≤ f a) (hu : ∀ a, f a ≤ 1) :
    0 ≤ ∫ a, f a ∂ma ∧ (∫ a, f a ∂ma) ≤ 1 := by
  refine ⟨integral_nonneg_of_ae (ae_of_all _ hl), ?_⟩
  have h := integral_mono_of_nonneg (ae_of_all ma hl)
    (integrable_const (μ := ma) (1 : ℝ)) (ae_of_all ma hu)
  simpa using h

theorem p4Q2PZ37ATD_average_bounds (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (z : FP H) :
    0 ≤ Avg H beta z ∧ Avg H beta z ≤ 1 := by
  apply p4Q2PZ37ATD_average_bounds_aux (p4Q2PZ37ATD_anchorPairHaar H)
  · intro a
    exact (periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_pos
      H 2 beta (PR H (z,a)).1 (PR H (z,a)).2).le
  · intro a
    exact periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_le_one
      H 2 h2 beta hb (PR H (z,a)).1 (PR H (z,a)).2

theorem p4Q2PZ37ATD_average_memLp (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    MemLp (Avg H beta) 2 (p4Q2PZ37ATD_freePairHaar H) := by
  apply MemLp.of_bound (p4Q2PZ37ATD_average_measurable H beta).aestronglyMeasurable 1
  apply ae_of_all
  intro z
  have hz := p4Q2PZ37ATD_average_bounds H beta hb z
  rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
  exact hz.2

def p4Q2PZ37ATD_averageL2 (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) : Lp ℝ 2 (p4Q2PZ37ATD_freePairHaar H) :=
  (p4Q2PZ37ATD_average_memLp H beta hb).toLp (Avg H beta)

local notation "AvgL2" => p4Q2PZ37ATD_averageL2

theorem p4Q2PZ37ATD_averageL2_ae (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    (fun z => AvgL2 H beta hb z) =ᵐ[p4Q2PZ37ATD_freePairHaar H] Avg H beta := by
  exact (p4Q2PZ37ATD_average_memLp H beta hb).coeFn_toLp

private theorem p4Q2PZ37ATD_weighted_aux
    {X B A : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace A]
    (m : Measure X) (mb : Measure B) (ma : Measure A) [IsProbabilityMeasure ma]
    [SFinite mb]
    (r : B × A → X) (q : X → B)
    (hr : MeasurePreserving r (mb.prod ma) m) (hq : Measurable q)
    (he : ∀ p : B × A, q (r p) = p.1)
    (k : X → ℝ) (hk : Measurable k) (hkB : ∀ x, ‖k x‖ ≤ 1)
    (f : B → ℝ) (hf : Measurable f) (hfi : Integrable f mb) :
    (∫ x, k x * f (q x) ∂m) =
      ∫ z, (∫ a, k (r (z,a)) ∂ma) * f z ∂mb := by
  let g : X → ℝ := fun x => k x * f (q x)
  have hg : Measurable g := hk.mul (hf.comp hq)
  have hm := integral_map_of_stronglyMeasurable (μ := mb.prod ma)
    (f := g) hr.measurable hg.stronglyMeasurable
  rw [hr.map_eq] at hm
  have htest : Integrable (fun p : B × A => f p.1) (mb.prod ma) := by
    simpa only [mul_one] using hfi.mul_prod (integrable_const (μ := ma) (1 : ℝ))
  have hInt : Integrable (fun p : B × A => k (r p) * f p.1) (mb.prod ma) := by
    apply htest.mono ((hk.comp hr.measurable).mul (hf.comp measurable_fst)).aestronglyMeasurable
    apply ae_of_all
    intro p
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hkB (r p))
  calc
    _ = ∫ p : B × A, g (r p) ∂(mb.prod ma) := hm
    _ = ∫ p : B × A, k (r p) * f p.1 ∂(mb.prod ma) := by
      apply integral_congr_ae
      apply ae_of_all
      intro p
      change k (r p) * f (q (r p)) = _
      rw [he p]
    _ = ∫ z, ∫ a, k (r (z,a)) * f z ∂ma ∂mb := integral_prod _ hInt
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      exact integral_mul_const (f z) (fun a => k (r (z,a)))

/-- Exact integration of every integrable quotient test against the genuine kernel. -/
theorem p4Q2PZ37ATD_weighted_integral (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (f : FP H → ℝ) (hf : Measurable f) (hfi : Integrable f (p4Q2PZ37ATD_freePairHaar H)) :
    (∫ x, KF H beta x * f (PQ H x) ∂(p4Q2PZ37ATD_originalPairHaar H)) =
      ∫ z, Avg H beta z * f z ∂(p4Q2PZ37ATD_freePairHaar H) := by
  refine @p4Q2PZ37ATD_weighted_aux (XP H) (FP H) (AP H)
    inferInstance inferInstance inferInstance (p4Q2PZ37ATD_originalPairHaar H) (p4Q2PZ37ATD_freePairHaar H) (p4Q2PZ37ATD_anchorPairHaar H)
    inferInstance inferInstance (PR H) (PQ H)
    (p4Q2PZ37ATD_pairReconstruct_preserving H)
    (p4Q2PZ37ATD_pairCoords_preserving H).measurable
    (p4Q2PZ37ATD_pairCoords_reconstruct H)
    (KF H beta) (p4Q2PZ37ATD_raw_measurable H beta) ?_ f hf hfi
  intro x
  rw [Real.norm_eq_abs]
  exact periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_abs_le_one
    H 2 h2 beta hb x.1 x.2

def p4Q2PZ37ATD_pairPull (H : ℕ) :
    Lp ℝ 2 (p4Q2PZ37ATD_freePairHaar H) →ₗᵢ[ℝ] Lp ℝ 2 (p4Q2PZ37ATD_originalPairHaar H) :=
  Lp.compMeasurePreservingₗᵢ ℝ (PQ H) (p4Q2PZ37ATD_pairCoords_preserving H)

local notation "PPull" => p4Q2PZ37ATD_pairPull

theorem p4Q2PZ37ATD_pairPull_ae (H : ℕ) (f : Lp ℝ 2 (p4Q2PZ37ATD_freePairHaar H)) :
    (fun p => PPull H f p) =ᵐ[p4Q2PZ37ATD_originalPairHaar H] (fun p => f (PQ H p)) := by
  exact Lp.coeFn_compMeasurePreserving f (p4Q2PZ37ATD_pairCoords_preserving H)

private theorem p4Q2PZ37ATD_inner_reps_aux
    {X : Type*} [MeasurableSpace X] (m : Measure X)
    (u v : Lp ℝ 2 m) (f g : X → ℝ)
    (hf : (fun x => u x) =ᵐ[m] f) (hg : (fun x => v x) =ᵐ[m] g) :
    inner ℝ u v = ∫ x, f x * g x ∂m := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hfx hgx
  rw [hfx,hgx]
  exact mul_comm _ _

theorem p4Q2PZ37ATD_pair_inner (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (f : Lp ℝ 2 (p4Q2PZ37ATD_freePairHaar H)) :
    inner ℝ (Raw H 2 h2 beta hb) (PPull H f) =
      inner ℝ (AvgL2 H beta hb) f := by
  have hraw : (fun p : XP H => Raw H 2 h2 beta hb p) =ᵐ[p4Q2PZ37ATD_originalPairHaar H] KF H beta :=
    periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2_coeFn H 2 h2 beta hb
  have hf : Measurable (fun z : FP H => f z) := (Lp.stronglyMeasurable f).measurable
  have hfi : Integrable (fun z : FP H => f z) (p4Q2PZ37ATD_freePairHaar H) :=
    (Lp.memLp f).integrable (by norm_num)
  calc
    _ = ∫ x, KF H beta x * f (PQ H x) ∂(p4Q2PZ37ATD_originalPairHaar H) :=
      p4Q2PZ37ATD_inner_reps_aux (p4Q2PZ37ATD_originalPairHaar H) (Raw H 2 h2 beta hb) (PPull H f)
        (KF H beta) (fun x => f (PQ H x)) hraw (p4Q2PZ37ATD_pairPull_ae H f)
    _ = ∫ z, Avg H beta z * f z ∂(p4Q2PZ37ATD_freePairHaar H) :=
      p4Q2PZ37ATD_weighted_integral H beta hb f hf hfi
    _ = _ := (p4Q2PZ37ATD_inner_reps_aux (p4Q2PZ37ATD_freePairHaar H) (AvgL2 H beta hb) f
      (Avg H beta) (fun z => f z) (p4Q2PZ37ATD_averageL2_ae H beta hb)
      (Filter.EventuallyEq.rfl)).symm

private theorem p4Q2PZ37ATD_norm_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (j : E →ₗᵢ[ℝ] F) (k : F) (u : E)
    (he : inner ℝ k (j u) = inner ℝ u u) : ‖u‖ ≤ ‖k‖ := by
  have h : ‖u‖ ^ 2 ≤ ‖k‖ * ‖u‖ := by
    calc
      _ = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
      _ = inner ℝ k (j u) := he.symm
      _ ≤ ‖k‖ * ‖j u‖ := real_inner_le_norm _ _
      _ = _ := by rw [j.norm_map]
  by_cases hz : ‖u‖ = 0
  · rw [hz]
    exact norm_nonneg _
  · have hp : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    exact le_of_mul_le_mul_right (by simpa only [pow_two] using h) hp

theorem p4Q2PZ37ATD_averageL2_norm_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖AvgL2 H beta hb‖ ≤ ‖Raw H 2 h2 beta hb‖ := by
  exact @p4Q2PZ37ATD_norm_aux (Lp ℝ 2 (p4Q2PZ37ATD_freePairHaar H)) (Lp ℝ 2 (p4Q2PZ37ATD_originalPairHaar H))
    inferInstance inferInstance inferInstance inferInstance (PPull H) (Raw H 2 h2 beta hb)
    (AvgL2 H beta hb) (p4Q2PZ37ATD_pair_inner H beta hb (AvgL2 H beta hb))

theorem p4Q2PZ37ATD_pairPull_tensor (H : ℕ) (f g : Z H) :
    PPull H (realL2ExternalTensor f g) =
      realL2ExternalTensor (Qpull H f) (Qpull H g) := by
  have h₀ := p4Q2PZ37ATD_pairPull_ae H (realL2ExternalTensor f g)
  have h₁ := (p4Q2PZ37ATD_pairCoords_preserving H).quasiMeasurePreserving.ae_eq
    (realL2ExternalTensor_coeFn f g)
  have h₂ := realL2ExternalTensor_coeFn (Qpull H f) (Qpull H g)
  have hp₁ : MeasurePreserving (Prod.fst : XP H → Cfg H 2) (p4Q2PZ37ATD_originalPairHaar H) (Mu H 2) :=
    measurePreserving_fst
  have hp₂ : MeasurePreserving (Prod.snd : XP H → Cfg H 2) (p4Q2PZ37ATD_originalPairHaar H) (Mu H 2) :=
    measurePreserving_snd
  have hleft := hp₁.quasiMeasurePreserving.ae_eq (p4Q2PZ37ASZ_pullback_ae H f)
  have hright := hp₂.quasiMeasurePreserving.ae_eq (p4Q2PZ37ASZ_pullback_ae H g)
  apply Lp.ext
  filter_upwards [h₀,h₁,h₂,hleft,hright] with p ha hb hc hd he
  calc
    _ = realL2ExternalTensor f g (PQ H p) := ha
    _ = f (Coords H p.1) * g (Coords H p.2) := hb
    _ = Qpull H f p.1 * Qpull H g p.2 := congrArg₂ (· * ·) hd.symm he.symm
    _ = _ := hc.symm

theorem p4Q2PZ37ATD_kernel_pairing (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (f g : Z H) :
    realL2HilbertSchmidtKernelPairing (Raw H 2 h2 beta hb) (Qpull H f) (Qpull H g) =
      realL2HilbertSchmidtKernelPairing (AvgL2 H beta hb) f g := by
  unfold realL2HilbertSchmidtKernelPairing
  rw [← p4Q2PZ37ATD_pairPull_tensor]
  exact p4Q2PZ37ATD_pair_inner H beta hb (realL2ExternalTensor f g)

def p4Q2PZ37ATD_normalizedAverage (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) : Lp ℝ 2 (p4Q2PZ37ATD_freePairHaar H) :=
  ‖T H 2 h2 beta hb‖⁻¹ • AvgL2 H beta hb

local notation "NA" => p4Q2PZ37ATD_normalizedAverage

theorem p4Q2PZ37ATD_excitation_inner (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x y : ↥(K H 2 h2 beta hb)) :
    inner ℝ (realL2ExternalTensor (QLift H beta hb x) (QLift H beta hb y)) (NA H beta hb) =
      inner ℝ (QS H beta hb (JE H beta hb x)) (JE H beta hb y) := by
  let f := QLift H beta hb x
  let g := QLift H beta hb y
  let c : ℝ := ‖T H 2 h2 beta hb‖⁻¹
  have hp := p4Q2PZ37ATD_kernel_pairing H beta hb f g
  change inner ℝ (Raw H 2 h2 beta hb) (realL2ExternalTensor (Qpull H f) (Qpull H g)) =
    inner ℝ (AvgL2 H beta hb) (realL2ExternalTensor f g) at hp
  have he : inner ℝ (realL2ExternalTensor f g) (AvgL2 H beta hb) =
      inner ℝ (realL2ExternalTensor (Qpull H f) (Qpull H g)) (Raw H 2 h2 beta hb) :=
    (real_inner_comm _ _).trans (hp.symm.trans (real_inner_comm _ _))
  calc
    _ = c * inner ℝ (realL2ExternalTensor f g) (AvgL2 H beta hb) :=
      real_inner_smul_right _ _ _
    _ = c * inner ℝ (realL2ExternalTensor (Qpull H f) (Qpull H g)) (Raw H 2 h2 beta hb) :=
      congrArg (fun t : ℝ => c * t) he
    _ = inner ℝ (realL2ExternalTensor (Qpull H f) (Qpull H g)) (NK H beta hb) :=
      (real_inner_smul_right _ _ _).symm
    _ = _ := p4Q2PZ37ATC_kernel_inner H beta hb x y

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_reconstruct_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_coords_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_pairCoords
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_pairCoords_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_pairReconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_pairReconstruct_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_pairCoords_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_rawFunction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_raw_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_average_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_average_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_average_memLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_averageL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_averageL2_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_weighted_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_pairPull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_pairPull_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_pair_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_averageL2_norm_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_pairPull_tensor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_kernel_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_normalizedAverage
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATD_excitation_inner
