import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalActualWilsonAnchorDefectV5_PZ37ATF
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

/-! ATG R3A: repaired six-link geometry, exact one-link Haar second moment, weighted local score and improved exponential defect estimate. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATG_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATG_two_pos

local instance p4Q2PZ37ATG_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATG_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATG_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATG_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATG_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATG_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATG_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATG_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATG_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATG_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATG_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATG_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATGFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATGAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATG_freeProb (H : ℕ) : IsProbabilityMeasure (ATGFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATG_anchorProb (H : ℕ) : IsProbabilityMeasure (ATGAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATGFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATG_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATGFreeHaar H).prod (ATGFreeHaar H)
private abbrev p4Q2PZ37ATG_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATGAnchorHaar H).prod (ATGAnchorHaar H)
private abbrev p4Q2PZ37ATG_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATG_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "FPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATG_freePairHaar H)
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATG_originalPairHaar H)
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

theorem p4Q2PZ37ATG_center_sq : Center * Center = (1 : G) := by
  apply Subtype.ext
  change (Center : Mat) * (Center : Mat) = (1 : Mat)
  rw [p4Q2PZ35D4_centralMinusOne_coe]
  simp

theorem p4Q2PZ37ATG_center_inv : Center⁻¹ = Center := by
  calc
    Center⁻¹ = Center⁻¹ * (Center * Center) := by rw [p4Q2PZ37ATG_center_sq,mul_one]
    _ = Center := by rw [← mul_assoc,inv_mul_cancel,one_mul]

theorem p4Q2PZ37ATG_center_comm (a : G) : Center * a = a * Center := by
  apply Subtype.ext
  change (Center : Mat) * (a : Mat) = (a : Mat) * (Center : Mat)
  rw [p4Q2PZ35D4_centralMinusOne_coe]
  simp

theorem p4Q2PZ37ATG_center_energy (a : G) : Energy 2 (Center * a) = 2 - Energy 2 a := by
  have h := p4Q2PZ35D4_originalCharacter_centralFlip a
  change 1 - Energy 2 (Center * a) = -(1 - Energy 2 a) at h
  linarith

def p4Q2PZ37ATG_flipAt (H : ℕ) (v : Vtx H) : Gauge H 2 := by
  classical
  exact fun w => if w = v then Center else 1

local notation "FlipAt" => p4Q2PZ37ATG_flipAt

theorem p4Q2PZ37ATG_flipAt_supported (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) : Supported H (FlipAt H v) := by
  classical
  intro w hw
  have hne : w ≠ v := fun h => hw (by rw [h,hv])
  simp [p4Q2PZ37ATG_flipAt,hne]

private theorem p4Q2PZ37ATG_back_ne (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (d : Dir) : Back H v d ≠ v := by
  intro h
  have hs := p4Q2PZ37AST_shift_back H v d
  rw [h] at hs
  exact p4Q2PZ37ASY_target_white H v hv d (by rw [hs,hv])

private theorem p4Q2PZ37ATG_star_dir (H : ℕ) (v : Vtx H) (s : Slot) :
    (Star H v s).2 = s.2 := by
  rcases s with ⟨b,d⟩
  cases b <;> rfl

theorem p4Q2PZ37ATG_star_injective (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) : Function.Injective (Star H v) := by
  rintro ⟨b,d⟩ ⟨c,e⟩ h
  have hd := congrArg (fun x : Link H => x.2) h
  change (Star H v (b,d)).2 = (Star H v (c,e)).2 at hd
  rw [p4Q2PZ37ATG_star_dir,p4Q2PZ37ATG_star_dir] at hd
  change d = e at hd
  subst e
  cases b <;> cases c
  · rfl
  · exfalso
    rw [p4Q2PZ37AST_star_in,p4Q2PZ37AST_star_out] at h
    exact p4Q2PZ37ATG_back_ne H v hv d (congrArg (fun x : Link H => x.1) h)
  · exfalso
    rw [p4Q2PZ37AST_star_out,p4Q2PZ37AST_star_in] at h
    exact p4Q2PZ37ATG_back_ne H v hv d (congrArg (fun x : Link H => x.1) h.symm)
  · rfl

def p4Q2PZ37ATG_starSet (H : ℕ) (v : Vtx H) : Finset (Link H) := by
  classical
  exact Finset.univ.image (Star H v)

local notation "SS" => p4Q2PZ37ATG_starSet

theorem p4Q2PZ37ATG_star_mem (H : ℕ) (v : Vtx H) (e : Link H) :
    e ∈ SS H v ↔ e.1 = v ∨ Shift H e.1 e.2 = v := by
  classical
  unfold p4Q2PZ37ATG_starSet
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨⟨b,d⟩,_,rfl⟩
    cases b
    · right
      rw [p4Q2PZ37AST_star_in]
      exact p4Q2PZ37AST_shift_back H v d
    · left
      rw [p4Q2PZ37AST_star_out]
  · intro he
    obtain ⟨s,hs⟩ := p4Q2PZ37AST_incident_slot H v e he
    exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,hs⟩

theorem p4Q2PZ37ATG_star_card (H : ℕ) (v : Vtx H) (hv : Color H v = 0) :
    (SS H v).card = 6 := by
  classical
  unfold p4Q2PZ37ATG_starSet
  rw [Finset.card_image_of_injective _ (p4Q2PZ37ATG_star_injective H v hv),
    Finset.card_univ,p4Q2PZ37AST_star_card]

theorem p4Q2PZ37ATG_link_flip (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (B : Cfg H 2) (e : Link H) (he : e ∈ SS H v) :
    GT H 2 (FlipAt H v) B e = Center * B e := by
  classical
  change FlipAt H v e.1 * B e * (FlipAt H v (Shift H e.1 e.2))⁻¹ = _
  rcases (p4Q2PZ37ATG_star_mem H v e).mp he with hs | ht
  · have hn : Shift H e.1 e.2 ≠ v := by
      intro h
      have h' : Shift H v e.2 = v := by simpa only [hs] using h
      exact p4Q2PZ37ASY_target_white H v hv e.2 (by rw [h',hv])
    rw [show FlipAt H v e.1 = Center by simp [p4Q2PZ37ATG_flipAt,hs],
        show FlipAt H v (Shift H e.1 e.2) = 1 by simp [p4Q2PZ37ATG_flipAt,hn],inv_one,mul_one]
  · by_cases hs : e.1 = v
    · exfalso
      have h' : Shift H v e.2 = v := by simpa only [hs] using ht
      exact p4Q2PZ37ASY_target_white H v hv e.2 (by rw [h',hv])
    · rw [show FlipAt H v e.1 = 1 by simp [p4Q2PZ37ATG_flipAt,hs],
        show FlipAt H v (Shift H e.1 e.2) = Center by simp [p4Q2PZ37ATG_flipAt,ht],
        one_mul,p4Q2PZ37ATG_center_inv,← p4Q2PZ37ATG_center_comm (B e)]

theorem p4Q2PZ37ATG_link_fixed (H : ℕ) (v : Vtx H)
    (B : Cfg H 2) (e : Link H) (he : e ∉ SS H v) :
    GT H 2 (FlipAt H v) B e = B e := by
  classical
  have hs : e.1 ≠ v := fun h => he ((p4Q2PZ37ATG_star_mem H v e).mpr (Or.inl h))
  have ht : Shift H e.1 e.2 ≠ v := fun h => he ((p4Q2PZ37ATG_star_mem H v e).mpr (Or.inr h))
  change FlipAt H v e.1 * B e * (FlipAt H v (Shift H e.1 e.2))⁻¹ = _
  simp [p4Q2PZ37ATG_flipAt,hs,ht]

theorem p4Q2PZ37ATG_link_delta (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (A B : Cfg H 2) (e : Link H) (he : e ∈ SS H v) :
    Energy 2 ((A e)⁻¹ * GT H 2 (FlipAt H v) B e) - Energy 2 ((A e)⁻¹ * B e) =
      2 * (1 - Energy 2 ((A e)⁻¹ * B e)) := by
  rw [p4Q2PZ37ATG_link_flip H v hv B e he,← mul_assoc,
    ← p4Q2PZ37ATG_center_comm ((A e)⁻¹),mul_assoc,p4Q2PZ37ATG_center_energy]
  ring

private theorem p4Q2PZ37ATG_sum_support_aux {α : Type*} (ft : Fintype α)
    (s : Finset α) (f g z : α → ℝ)
    (hin : ∀ e ∈ s, f e - g e = z e)
    (hout : ∀ e ∉ s, f e = g e) :
    ((@Finset.univ α ft).toList.map f).sum -
      ((@Finset.univ α ft).toList.map g).sum = ∑ e ∈ s, z e := by
  classical
  letI : Fintype α := ft
  calc
    _ = ∑ e ∈ (@Finset.univ α ft), (f e - g e) := by
      rw [Finset.sum_sub_distrib]
      simp
    _ = ∑ e ∈ s, (f e - g e) := by
      symm
      apply Finset.sum_subset (fun e _ => Finset.mem_univ e)
      intro e _ he
      rw [hout e he,sub_self]
    _ = _ := Finset.sum_congr rfl hin

def p4Q2PZ37ATG_score (H : ℕ) (v : Vtx H) (A B : Cfg H 2) : ℝ :=
  ∑ e ∈ SS H v, 2 * (1 - Energy 2 ((A e)⁻¹ * B e))

local notation "Score" => p4Q2PZ37ATG_score

theorem p4Q2PZ37ATG_cross_delta (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (A B : Cfg H 2) :
    CrossAct H 2 A (GT H 2 (FlipAt H v) B) - CrossAct H 2 A B = Score H v A B := by
  classical
  unfold periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingAction
    periodicHypercubicEvenSpatialSliceLinkList p4Q2PZ37ATG_score
  exact p4Q2PZ37ATG_sum_support_aux _ (SS H v) _ _ _
    (p4Q2PZ37ATG_link_delta H v hv A B)
    (fun e he => by rw [p4Q2PZ37ATG_link_fixed H v B e he])

theorem p4Q2PZ37ATG_slab_delta (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (A B : Cfg H 2) :
    SlabAct H 2 A (GT H 2 (FlipAt H v) B) - SlabAct H 2 A B = Score H v A B := by
  unfold periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabAction
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceWilsonAction_gaugeInvariant]
  have h := p4Q2PZ37ATG_cross_delta H v hv A B
  linarith

theorem p4Q2PZ37ATG_score_bounds (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (A B : Cfg H 2) : -12 ≤ Score H v A B ∧ Score H v A B ≤ 12 := by
  unfold p4Q2PZ37ATG_score
  have hc := p4Q2PZ37ATG_star_card H v hv
  constructor
  · calc
      -12 = ∑ e ∈ SS H v, (-2 : ℝ) := by norm_num [hc]
      _ ≤ _ := Finset.sum_le_sum (fun e _ => by
        linarith [specialUnitaryWilsonPlaquetteEnergy_le_two h2 ((A e)⁻¹ * B e)])
  · calc
      _ ≤ ∑ e ∈ SS H v, (2 : ℝ) := Finset.sum_le_sum (fun e _ => by
        linarith [specialUnitaryWilsonPlaquetteEnergy_nonneg h2 ((A e)⁻¹ * B e)])
      _ = 12 := by norm_num [hc]

theorem p4Q2PZ37ATG_score_event (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (A B : Cfg H 2)
    (he : ∀ e ∈ SS H v, Energy 2 ((A e)⁻¹ * B e) ≤ 1/2) :
    6 ≤ Score H v A B := by
  unfold p4Q2PZ37ATG_score
  calc
    6 = ∑ e ∈ SS H v, (1 : ℝ) := by simp [p4Q2PZ37ATG_star_card H v hv]
    _ ≤ _ := Finset.sum_le_sum (fun e hm => by linarith [he e hm])

theorem p4Q2PZ37ATG_kernel_ratio (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (beta : ℝ) (A B : Cfg H 2) :
    Kernel H 2 beta A (GT H 2 (FlipAt H v) B) =
      Real.exp (-beta * Score H v A B) * Kernel H 2 beta A B := by
  have hs := p4Q2PZ37ATG_slab_delta H v hv A B
  have ha : SlabAct H 2 A (GT H 2 (FlipAt H v) B) =
      Score H v A B + SlabAct H 2 A B := by linarith
  rw [periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_eq_boltzmann,
    periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_eq_boltzmann,ha,mul_add,Real.exp_add]

theorem p4Q2PZ37ATG_kernel_event (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (beta : ℝ) (hb : 0 ≤ beta) (A B : Cfg H 2)
    (he : ∀ e ∈ SS H v, Energy 2 ((A e)⁻¹ * B e) ≤ 1/2) :
    Kernel H 2 beta A (GT H 2 (FlipAt H v) B) ≤
      Real.exp (-6 * beta) * Kernel H 2 beta A B := by
  rw [p4Q2PZ37ATG_kernel_ratio H v hv]
  have h := p4Q2PZ37ATG_score_event H v hv A B he
  have hex : -beta * Score H v A B ≤ -6 * beta := by nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hex)
  rw [periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_eq_boltzmann]
  exact Real.exp_nonneg _

def p4Q2PZ37ATG_patch (H : ℕ) (f : Link H → G) (es : List (Link H))
    (B : Cfg H 2) : Cfg H 2 := by
  classical
  exact es.foldr (fun e b => Function.update b e (f e)) B

local notation "Patch" => p4Q2PZ37ATG_patch

theorem p4Q2PZ37ATG_patch_harnack (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (A B : Cfg H 2) (f : Link H → G) (es : List (Link H)) :
    Kernel H 2 beta A (Patch H f es B) ≤
      (Real.exp (8*beta))^es.length * Kernel H 2 beta A B := by
  classical
  induction es with
  | nil => simp [p4Q2PZ37ATG_patch]
  | cons e es ih =>
    let B' := Patch H f es B
    have h := periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_update_right_le_exp_eight_mul_update_right
      H 2 h2 beta hb A B' e (f e) (B' e)
    have hself : Function.update B' e (B' e) = B' := by
      funext x
      by_cases hx : x = e
      · subst x
        simp
      · simp [Function.update_of_ne hx]
    rw [hself] at h
    change Kernel H 2 beta A (Function.update B' e (f e)) ≤ _
    calc
      _ ≤ Real.exp (8*beta) * Kernel H 2 beta A B' := h
      _ ≤ Real.exp (8*beta) * ((Real.exp (8*beta))^es.length * Kernel H 2 beta A B) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = _ := by rw [List.length_cons,pow_succ]; ring

theorem p4Q2PZ37ATG_star_harnack (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (beta : ℝ) (hb : 0 ≤ beta) (A B : Cfg H 2) (f : Link H → G) :
    Kernel H 2 beta A (Patch H f (SS H v).toList B) ≤
      (Real.exp (8*beta))^6 * Kernel H 2 beta A B := by
  have h := p4Q2PZ37ATG_patch_harnack H beta hb A B f (SS H v).toList
  rw [Finset.length_toList,p4Q2PZ37ATG_star_card H v hv] at h
  exact h

private theorem p4Q2PZ37ATG_sq_aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ 2*b) : a^2 ≤ 4*b^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*b+a by linarith)]

private abbrev p4Q2PZ37ATG_pairSub (H : ℕ) (k l : XPair H) : XPair H := k-l

theorem p4Q2PZ37ATG_local_defect_sq (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (k : XPair H) :
    ‖p4Q2PZ37ATG_pairSub H (PUnit H 2 (1 : Gauge H 2) (FlipAt H v) k) k‖^2 ≤
      4*‖Rem H k‖^2 := by
  have h := p4Q2PZ37ATE_gauge_defect_bound H (1 : Gauge H 2) (FlipAt H v)
    (p4Q2PZ37ATF_one_supported H) (p4Q2PZ37ATG_flipAt_supported H v hv) k
  exact p4Q2PZ37ATG_sq_aux _ _ (norm_nonneg _) (norm_nonneg _) h

/-- The quantitative interface still requires a genuine weighted event estimate. -/
theorem p4Q2PZ37ATG_descent_of_local_lower (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (k : XPair H) (c : ℝ)
    (hc : 4*c*‖k‖^2 ≤ ‖p4Q2PZ37ATG_pairSub H
      (PUnit H 2 (1 : Gauge H 2) (FlipAt H v) k) k‖^2) :
    ‖Down H k‖^2 ≤ (1-c)*‖k‖^2 := by
  have hd := p4Q2PZ37ATG_local_defect_sq H v hv k
  have h := p4Q2PZ37ATE_normSq_identity H k
  nlinarith


local notation "Chi" => p4Q2PZ35C_originalOneLinkCharacter

local instance p4Q2PZ37ATG_haarProb : IsProbabilityMeasure η :=
  normalizedCompactHaar_isProbabilityMeasure G

private theorem p4Q2PZ37ATG_chi_cont : Continuous Chi :=
  continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)

theorem p4Q2PZ37ATG_chi_square :
    (∫ u : G, Chi u ^ 2 ∂η) = (1/4 : ℝ) := by
  have h := p4Q2PZ35D4_originalOneLinkHaar_characterQuarter (1 : G)
  have hinv (u : G) : Chi u⁻¹ = Chi u := by
    change 1 - Energy 2 u⁻¹ = 1 - Energy 2 u
    rw [specialUnitaryWilsonPlaquetteEnergy_inv]
  have hone : Chi (1 : G) = 1 := by
    change 1 - Energy 2 (1 : G) = 1
    rw [p4Q2PZ37ATF_energy_one,sub_zero]
  simp only [mul_one,hinv,hone,← pow_two] at h
  exact h

theorem p4Q2PZ37ATG_shifted_moment (a : ℝ) (g : G) :
    (∫ u : G, (a+2*Chi (g*u))^2 ∂η) = a^2+1 := by
  have hC : Continuous (fun u : G => (a+2*Chi u)^2) :=
    (continuous_const.add (continuous_const.mul p4Q2PZ37ATG_chi_cont)).pow 2
  rw [p4Q2PZ35C_originalSU2Haar_integral_left_translate
    (fun u : G => (a+2*Chi u)^2) hC g]
  have hc : Integrable (fun _ : G => a^2) η :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlin : Integrable (fun u : G => (4*a)*Chi u) η :=
    (continuous_const.mul p4Q2PZ37ATG_chi_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsq : Integrable (fun u : G => 4*Chi u^2) η :=
    (continuous_const.mul (p4Q2PZ37ATG_chi_cont.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ u : G, (a^2+(4*a)*Chi u)+4*Chi u^2 ∂η := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => by ring)
    _ = (∫ u : G, a^2+(4*a)*Chi u ∂η) + (∫ u : G, 4*Chi u^2 ∂η) := by
      have hi : Integrable (fun u : G => a^2+(4*a)*Chi u) η := hc.add hlin
      exact integral_add hi hsq
    _ = ((∫ _ : G, a^2 ∂η)+(∫ u : G, (4*a)*Chi u ∂η)) + (∫ u : G, 4*Chi u^2 ∂η) := by
      have hi : (∫ u : G, a^2+(4*a)*Chi u ∂η) =
          (∫ _ : G, a^2 ∂η)+(∫ u : G, (4*a)*Chi u ∂η) := integral_add hc hlin
      rw [hi]
    _ = a^2+1 := by
      rw [integral_const_mul,integral_const_mul,
        p4Q2PZ35D4_originalOneLinkHaar_characterZero,p4Q2PZ37ATG_chi_square]
      norm_num

theorem p4Q2PZ37ATG_score_update (H : ℕ) (v : Vtx H)
    (A B : Cfg H 2) (e : Link H) (he : e ∈ SS H v) (u : G) :
    Score H v A (Function.update B e u) =
      (∑ j ∈ (SS H v).erase e, 2*(1-Energy 2 ((A j)⁻¹*B j))) +
      2*Chi ((A e)⁻¹*u) := by
  classical
  unfold p4Q2PZ37ATG_score
  rw [← Finset.sum_erase_add _ _ he]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · rw [Function.update_self]
    rfl

theorem p4Q2PZ37ATG_score_fiber_moment (H : ℕ) (v : Vtx H)
    (A B : Cfg H 2) (e : Link H) (he : e ∈ SS H v) :
    (∫ u : G, (Score H v A (Function.update B e u))^2 ∂η) =
      (∑ j ∈ (SS H v).erase e, 2*(1-Energy 2 ((A j)⁻¹*B j)))^2+1 := by
  classical
  simp_rw [p4Q2PZ37ATG_score_update H v A B e he]
  exact p4Q2PZ37ATG_shifted_moment _ _

theorem p4Q2PZ37ATG_score_fiber_lower (H : ℕ) (v : Vtx H)
    (A B : Cfg H 2) (e : Link H) (he : e ∈ SS H v) :
    1 ≤ ∫ u : G, (Score H v A (Function.update B e u))^2 ∂η := by
  rw [p4Q2PZ37ATG_score_fiber_moment H v A B e he]
  linarith [sq_nonneg (∑ j ∈ (SS H v).erase e, 2*(1-Energy 2 ((A j)⁻¹*B j)))]

/-- A generic weighted moment inequality, avoiding any six-coordinate low-energy event. -/
theorem p4Q2PZ37ATG_weighted_moment
    (w q : G → ℝ) (hw : Continuous w) (hq : Continuous q)
    (hw0 : ∀ u, 0 ≤ w u) (hq0 : ∀ u, 0 ≤ q u)
    (c : ℝ) (hc : 0 ≤ c)
    (hcomp : ∀ u t, c*w t ≤ w u)
    (hm : 1 ≤ ∫ u : G, q u ∂η) :
    c*(∫ u : G, w u ∂η) ≤ ∫ u : G, q u*w u ∂η := by
  have hwi : Integrable w η :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hqi : Integrable q η :=
    hq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∀ u : G, c*(∫ t : G, w t ∂η) ≤ w u := by
    intro u
    calc
      _ = ∫ t : G, c*w t ∂η := (integral_const_mul c w).symm
      _ ≤ ∫ _ : G, w u ∂η := integral_mono
        (hwi.const_mul c) (integrable_const _) (fun t => hcomp u t)
      _ = _ := by simp
  have hz : 0 ≤ c*(∫ t : G, w t ∂η) :=
    mul_nonneg hc (integral_nonneg hw0)
  calc
    _ ≤ (∫ u : G, q u ∂η)*(c*(∫ t : G, w t ∂η)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hm hz
    _ = ∫ u : G, q u*(c*(∫ t : G, w t ∂η)) ∂η := (integral_mul_const _ q).symm
    _ ≤ _ := integral_mono (hqi.mul_const _) ((hq.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun u => mul_le_mul_of_nonneg_left (hmean u) (hq0 u))

theorem p4Q2PZ37ATG_fiber_harnack_sq (H : ℕ)
    (beta : ℝ) (hb : 0 ≤ beta) (A B : Cfg H 2) (e : Link H) (u t : G) :
    Real.exp (-16*beta) * (Kernel H 2 beta A (Function.update B e t))^2 ≤
      (Kernel H 2 beta A (Function.update B e u))^2 := by
  let x := Kernel H 2 beta A (Function.update B e t)
  let y := Kernel H 2 beta A (Function.update B e u)
  have hx : 0 ≤ x := (periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_pos
    H 2 beta A (Function.update B e t)).le
  have hy : 0 ≤ y := (periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_pos
    H 2 beta A (Function.update B e u)).le
  have h : x ≤ Real.exp (8*beta)*y :=
    periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_update_right_le_exp_eight_mul_update_right
      H 2 h2 beta hb A B e t u
  have hp : 0 ≤ Real.exp (8*beta)*y := mul_nonneg (Real.exp_nonneg _) hy
  have hs : x^2 ≤ (Real.exp (8*beta)*y)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hp hx)]
  have hi : Real.exp (-16*beta) * Real.exp (8*beta)^2 = 1 := by
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    rw [show -16*beta+(8*beta+8*beta) = 0 by ring,Real.exp_zero]
  change Real.exp (-16*beta)*x^2 ≤ y^2
  calc
    _ ≤ Real.exp (-16*beta)*(Real.exp (8*beta)*y)^2 :=
      mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
    _ = (Real.exp (-16*beta)*Real.exp (8*beta)^2)*y^2 := by ring
    _ = _ := by rw [hi,one_mul]

/-- Polynomial rather than exponential loss on a bounded action increment. -/
theorem p4Q2PZ37ATG_exp_abs_lower (beta d : ℝ) (hb : 0 ≤ beta)
    (hd : |d| ≤ 12) :
    beta*|d|/(1+12*beta) ≤ |Real.exp (-beta*d)-1| := by
  have hden : 0 < 1+12*beta := by linarith
  by_cases hs : 0 ≤ d
  · rw [abs_of_nonneg hs] at hd ⊢
    have ht : 0 ≤ beta*d := mul_nonneg hb hs
    have he : Real.exp (-beta*d) ≤ 1 := by
      calc
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = _ := Real.exp_zero
    rw [abs_of_nonpos (sub_nonpos.mpr he)]
    have h0 := Real.add_one_le_exp (beta*d)
    have hprod : Real.exp (-beta*d)*Real.exp (beta*d) = 1 := by
      rw [← Real.exp_add,show -beta*d+beta*d = 0 by ring,Real.exp_zero]
    have hm := mul_le_mul_of_nonneg_left h0 (Real.exp_nonneg (-beta*d))
    rw [hprod] at hm
    have h1 : beta*d ≤ (1+beta*d)*(1-Real.exp (-beta*d)) := by nlinarith
    apply (div_le_iff₀ hden).2
    calc
      _ ≤ (1+beta*d)*(1-Real.exp (-beta*d)) := h1
      _ ≤ (1+12*beta)*(1-Real.exp (-beta*d)) :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hb (sub_nonneg.mpr hd)])
          (sub_nonneg.mpr he)
      _ = _ := by ring
  · have hs' : d ≤ 0 := le_of_not_ge hs
    rw [abs_of_nonpos hs']
    have ht : 0 ≤ -beta*d := by nlinarith [mul_nonneg hb (neg_nonneg.mpr hs')]
    have he : 1 ≤ Real.exp (-beta*d) := Real.one_le_exp ht
    rw [abs_of_nonneg (sub_nonneg.mpr he)]
    apply (div_le_iff₀ hden).2
    have h0 := Real.add_one_le_exp (-beta*d)
    have h1 : -beta*d ≤ Real.exp (-beta*d)-1 := by linarith
    have h2' : Real.exp (-beta*d)-1 ≤
        (Real.exp (-beta*d)-1)*(1+12*beta) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr he) hb]
    linarith

theorem p4Q2PZ37ATG_relative_coefficient_pos (beta : ℝ) (hb : 0 < beta) :
    0 < (beta/(1+12*beta))^2 * Real.exp (-16*beta)/4 := by
  positivity

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_center_sq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_center_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_center_comm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_center_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_flipAt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_flipAt_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_star_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_starSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_star_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_star_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_link_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_link_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_link_delta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_score
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_cross_delta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_slab_delta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_score_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_score_event
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_kernel_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_kernel_event
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_patch_harnack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_star_harnack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_local_defect_sq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_descent_of_local_lower

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_chi_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_shifted_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_score_update
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_score_fiber_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_score_fiber_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_weighted_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_fiber_harnack_sq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_exp_abs_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATG_relative_coefficient_pos
