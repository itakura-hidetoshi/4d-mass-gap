import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalQuotientKernelOrthogonalDefectV5_PZ37ATE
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

/-! ATF R2A: actual checkerboard center witness, exact crossing action, continuous full-support L2 nonfixedness and strict quotient kernel decrease at positive beta. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATF_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATF_two_pos

local instance p4Q2PZ37ATF_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATF_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATF_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATF_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATF_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATF_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATF_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATF_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATF_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATF_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATF_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATF_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATFFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATFAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATF_freeProb (H : ℕ) : IsProbabilityMeasure (ATFFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATF_anchorProb (H : ℕ) : IsProbabilityMeasure (ATFAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATFFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATF_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATFFreeHaar H).prod (ATFFreeHaar H)
private abbrev p4Q2PZ37ATF_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATFAnchorHaar H).prod (ATFAnchorHaar H)
private abbrev p4Q2PZ37ATF_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATF_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "FPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATF_freePairHaar H)
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATF_originalPairHaar H)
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

local instance p4Q2PZ37ATF_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ATF_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance

local instance p4Q2PZ37ATF_pairOpen (H : ℕ) :
    Measure.IsOpenPosMeasure (PairMeasure H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSlicePairHaarMeasure
  infer_instance

private theorem p4Q2PZ37ATF_list_sum_const
    {X : Type*} (s : List X) (f : X → ℝ) (a : ℝ) (hf : ∀ x : X, f x = a) :
    (s.map f).sum = (s.length : ℝ)*a := by
  induction s with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,hf,ih]
      ring

theorem p4Q2PZ37ATF_energy_one : Energy 2 (1 : G) = 0 := by
  change 1 - (Matrix.trace (1 : Mat)).re / (2 : ℝ) = 0
  norm_num [Matrix.trace,Fin.sum_univ_two]

theorem p4Q2PZ37ATF_energy_center : Energy 2 Center = 2 := by
  unfold specialUnitaryWilsonPlaquetteEnergy
  rw [p4Q2PZ35D4_centralMinusOne_coe]
  norm_num [Matrix.trace,Fin.sum_univ_two]

theorem p4Q2PZ37ATF_energy_center_inv : Energy 2 Center⁻¹ = 2 := by
  rw [specialUnitaryWilsonPlaquetteEnergy_inv,p4Q2PZ37ATF_energy_center]

/-- Simultaneously flip the center element at all black vertices only. -/
def p4Q2PZ37ATF_flip (H : ℕ) : Gauge H 2 :=
  fun v => if Color H v = 0 then Center else 1

local notation "Flip" => p4Q2PZ37ATF_flip

theorem p4Q2PZ37ATF_flip_supported (H : ℕ) : Supported H (Flip H) := by
  intro v hv
  exact if_neg hv

theorem p4Q2PZ37ATF_one_supported (H : ℕ) : Supported H (1 : Gauge H 2) := by
  intro v hv
  rfl

def p4Q2PZ37ATF_identity (H : ℕ) : Cfg H 2 := fun _ => 1

local notation "IdCfg" => p4Q2PZ37ATF_identity

private theorem p4Q2PZ37ATF_color_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (show ∀ y : ZMod 2, y = 0 ∨ y = 1 from by decide) x

theorem p4Q2PZ37ATF_flip_link_energy (H : ℕ) (e : Link H) :
    Energy 2 (((GT H 2 (Flip H) (IdCfg H)) e)⁻¹ * IdCfg H e) = 2 := by
  classical
  change Energy 2 (((Flip H e.1 * 1 * (Flip H (Shift H e.1 e.2))⁻¹)⁻¹) * 1) = 2
  rcases p4Q2PZ37ATF_color_cases (Color H e.1) with hs | hs
  · have ht : Color H (Shift H e.1 e.2) ≠ 0 :=
      p4Q2PZ37ASY_target_white H e.1 hs e.2
    rw [show Flip H e.1 = Center from if_pos hs,
      show Flip H (Shift H e.1 e.2) = 1 from if_neg ht]
    simp only [mul_one,inv_one]
    exact p4Q2PZ37ATF_energy_center_inv
  · have hne : Color H e.1 ≠ 0 := by rw [hs]; exact one_ne_zero
    have ht : Color H (Shift H e.1 e.2) = 0 := by
      rw [p4Q2PZ37AST_color_shift,hs]
      decide
    rw [show Flip H e.1 = 1 from if_neg hne,
      show Flip H (Shift H e.1 e.2) = Center from if_pos ht]
    simp only [one_mul,mul_one,inv_inv]
    exact p4Q2PZ37ATF_energy_center

private theorem p4Q2PZ37ATF_univ_length {α : Type*} (ft : Fintype α) :
    (@Finset.univ α ft).toList.length = Nat.card α := by
  letI : Fintype α := ft
  calc
    _ = (@Finset.univ α ft).card := Finset.length_toList _
    _ = @Fintype.card α ft := @Finset.card_univ α ft
    _ = Nat.card α := (Nat.card_eq_fintype_card).symm

theorem p4Q2PZ37ATF_linkList_length (H : ℕ) :
    (L H).length = 24*(H+1)^3 := by
  classical
  unfold periodicHypercubicEvenSpatialSliceLinkList
  exact (p4Q2PZ37ATF_univ_length _).trans (p4Q2PZ37ASD_link_card H)

theorem p4Q2PZ37ATF_spatial_identity (H : ℕ) : SpatialAct H 2 (IdCfg H) = 0 := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceWilsonAction
  have h : ∀ p : PeriodicHypercubicEvenSpatialSlicePlaquette H,
      Energy 2 (periodicHypercubicEvenSpatialSlicePlaquetteHolonomy (IdCfg H) p) = 0 := by
    intro p
    have he : periodicHypercubicEvenSpatialSlicePlaquetteHolonomy (IdCfg H) p = (1 : G) := by
      simp [periodicHypercubicEvenSpatialSlicePlaquetteHolonomy,p4Q2PZ37ATF_identity]
    rw [he,p4Q2PZ37ATF_energy_one]
  rw [p4Q2PZ37ATF_list_sum_const _ _ 0 h,mul_zero]

theorem p4Q2PZ37ATF_cross_identity (H : ℕ) : CrossAct H 2 (IdCfg H) (IdCfg H) = 0 := by
  unfold periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingAction
  have h : ∀ e : Link H, Energy 2 (((IdCfg H) e)⁻¹ * (IdCfg H) e) = 0 := by
    intro e
    rw [inv_mul_cancel,p4Q2PZ37ATF_energy_one]
  rw [p4Q2PZ37ATF_list_sum_const _ _ 0 h,mul_zero]

theorem p4Q2PZ37ATF_cross_flip (H : ℕ) :
    CrossAct H 2 (GT H 2 (Flip H) (IdCfg H)) (IdCfg H) = 48*(H+1 : ℝ)^3 := by
  unfold periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingAction
  rw [p4Q2PZ37ATF_list_sum_const _ _ 2 (p4Q2PZ37ATF_flip_link_energy H),
    p4Q2PZ37ATF_linkList_length H]
  push_cast
  ring

theorem p4Q2PZ37ATF_slab_identity (H : ℕ) : SlabAct H 2 (IdCfg H) (IdCfg H) = 0 := by
  unfold periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabAction
  simp only [p4Q2PZ37ATF_spatial_identity,p4Q2PZ37ATF_cross_identity,mul_zero,add_zero]

theorem p4Q2PZ37ATF_slab_flip (H : ℕ) :
    SlabAct H 2 (GT H 2 (Flip H) (IdCfg H)) (IdCfg H) = 48*(H+1 : ℝ)^3 := by
  unfold periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabAction
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceWilsonAction_gaugeInvariant]
  simp only [p4Q2PZ37ATF_spatial_identity,p4Q2PZ37ATF_cross_flip,mul_zero,zero_add,add_zero]

theorem p4Q2PZ37ATF_kernel_identity (H : ℕ) (beta : ℝ) :
    Kernel H 2 beta (IdCfg H) (IdCfg H) = 1 := by
  rw [periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_eq_boltzmann,
    p4Q2PZ37ATF_slab_identity,mul_zero,Real.exp_zero]

theorem p4Q2PZ37ATF_kernel_flip (H : ℕ) (beta : ℝ) :
    Kernel H 2 beta (GT H 2 (Flip H) (IdCfg H)) (IdCfg H) =
      Real.exp (-beta * (48*(H+1 : ℝ)^3)) := by
  rw [periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_eq_boltzmann,
    p4Q2PZ37ATF_slab_flip]

theorem p4Q2PZ37ATF_kernel_flip_lt (H : ℕ) (beta : ℝ) (hb : 0 < beta) :
    Kernel H 2 beta (GT H 2 (Flip H) (IdCfg H)) (IdCfg H) <
      Kernel H 2 beta (IdCfg H) (IdCfg H) := by
  rw [p4Q2PZ37ATF_kernel_flip,p4Q2PZ37ATF_kernel_identity]
  have hp : 0 < 48*(H+1 : ℝ)^3 := by positivity
  calc
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hp)
    _ = 1 := Real.exp_zero

theorem p4Q2PZ37ATF_gauge_continuous (H : ℕ) (g : Gauge H 2) :
    Continuous (GT H 2 g) := by
  apply continuous_pi
  intro e
  change Continuous (fun A : Cfg H 2 => g e.1 * A e * (g (Shift H e.1 e.2))⁻¹)
  exact (continuous_const.mul (continuous_apply e)).mul continuous_const

theorem p4Q2PZ37ATF_pairGauge_continuous (H : ℕ) (g w : Gauge H 2) :
    Continuous (PAction H 2 g w) := by
  change Continuous (fun p : XP H => (GT H 2 g p.1,GT H 2 w p.2))
  exact ((p4Q2PZ37ATF_gauge_continuous H g).comp continuous_fst).prodMk
    ((p4Q2PZ37ATF_gauge_continuous H w).comp continuous_snd)

/-- Full support upgrades L2 fixedness of a continuous representative to pointwise fixedness. -/
private theorem p4Q2PZ37ATF_fixed_rep_aux
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (m : Measure X) [Measure.IsOpenPosMeasure m]
    (u : X → X) (k : X → ℝ) (hu : Continuous u) (hk : Continuous k)
    (he : (k ∘ u) =ᵐ[m] k) :
    ∀ p : X, k (u p) = k p := by
  have hfun := (Continuous.ae_eq_iff_eq m (hk.comp hu) hk).mp he
  intro p
  exact congrFun hfun p

theorem p4Q2PZ37ATF_raw_nonfixed (H : ℕ) (beta : ℝ) (hb : 0 < beta) :
    PUnit H 2 (Flip H) (1 : Gauge H 2) (Raw H 2 h2 beta hb.le) ≠ Raw H 2 h2 beta hb.le := by
  intro hf
  let k : XP H → ℝ := fun p => Kernel H 2 beta p.1 p.2
  let u : XP H → XP H := PAction H 2 (Flip H) (1 : Gauge H 2)
  let raw : PeriodicHypercubicEvenSpecialUnitarySpatialSlicePairHaarL2 H 2 :=
    Raw H 2 h2 beta hb.le
  have hr : (fun p : XP H => raw p) =ᵐ[PairMeasure H 2] k :=
    periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2_coeFn H 2 h2 beta hb.le
  have hp := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugePullbackLinearIsometry_coeFn
    H 2 (Flip H) (1 : Gauge H 2) raw
  have hm := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform_measurePreserving
    H 2 (Flip H) (1 : Gauge H 2)
  have ht := hm.quasiMeasurePreserving.ae_eq hr
  have hfix : PUnit H 2 (Flip H) (1 : Gauge H 2) raw = raw := hf
  rw [hfix] at hp
  have he : (k ∘ u) =ᵐ[PairMeasure H 2] k := by
    filter_upwards [hr,hp,ht] with p hpr hpp hpt
    exact hpt.symm.trans (hpp.symm.trans hpr)
  have hall := @p4Q2PZ37ATF_fixed_rep_aux (XP H) inferInstance inferInstance
    (PairMeasure H 2) inferInstance u k
    (p4Q2PZ37ATF_pairGauge_continuous H (Flip H) (1 : Gauge H 2))
    (periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_continuous H 2 beta) he
  have hw := hall (IdCfg H,IdCfg H)
  change Kernel H 2 beta (GT H 2 (Flip H) (IdCfg H)) (GT H 2 1 (IdCfg H)) =
    Kernel H 2 beta (IdCfg H) (IdCfg H) at hw
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_one] at hw
  exact (ne_of_lt (p4Q2PZ37ATF_kernel_flip_lt H beta hb)) hw

/-- Strict decrease of the actual Haar-averaged kernel, at every finite volume and beta > 0. -/
theorem p4Q2PZ37ATF_raw_strict (H : ℕ) (beta : ℝ) (hb : 0 < beta) :
    ‖AvgL2 H beta hb.le‖ < ‖Raw H 2 h2 beta hb.le‖ := by
  have hs := p4Q2PZ37ATE_strict_of_gauge_defect H (Flip H) (1 : Gauge H 2)
    (p4Q2PZ37ATF_flip_supported H) (p4Q2PZ37ATF_one_supported H)
    (Raw H 2 h2 beta hb.le) (p4Q2PZ37ATF_raw_nonfixed H beta hb)
  rw [p4Q2PZ37ATE_descend_raw] at hs
  exact hs

theorem p4Q2PZ37ATF_raw_residual_pos (H : ℕ) (beta : ℝ) (hb : 0 < beta) :
    0 < ‖Rem H (Raw H 2 h2 beta hb.le)‖ := by
  have hs : ‖Down H (Raw H 2 h2 beta hb.le)‖ < ‖Raw H 2 h2 beta hb.le‖ := by
    rw [p4Q2PZ37ATE_descend_raw]
    exact p4Q2PZ37ATF_raw_strict H beta hb
  exact norm_pos_iff.mpr ((p4Q2PZ37ATE_strict_iff H (Raw H 2 h2 beta hb.le)).mp hs)

private theorem p4Q2PZ37ATF_scale_strict_aux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a : E) (k : F) (c : ℝ) (hc : 0 < c) (he : ‖a‖ < ‖k‖) :
    ‖c • a‖ < ‖c • k‖ := by
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  exact mul_lt_mul_of_pos_left he hc

theorem p4Q2PZ37ATF_normalized_strict (H : ℕ) (beta : ℝ) (hb : 0 < beta) :
    ‖NA H beta hb.le‖ < ‖NK H beta hb.le‖ := by
  exact @p4Q2PZ37ATF_scale_strict_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance
    (AvgL2 H beta hb.le) (Raw H 2 h2 beta hb.le) (‖T H 2 h2 beta hb.le‖⁻¹)
    (inv_pos.mpr (periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator_norm_pos
      H 2 h2 beta hb.le)) (p4Q2PZ37ATF_raw_strict H beta hb)

theorem p4Q2PZ37ATF_normalized_residual_pos (H : ℕ) (beta : ℝ) (hb : 0 < beta) :
    0 < ‖Rem H (NK H beta hb.le)‖ := by
  have hs : ‖Down H (NK H beta hb.le)‖ < ‖NK H beta hb.le‖ := by
    rw [p4Q2PZ37ATE_descend_normalized]
    exact p4Q2PZ37ATF_normalized_strict H beta hb
  exact norm_pos_iff.mpr ((p4Q2PZ37ATE_strict_iff H (NK H beta hb.le)).mp hs)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_energy_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_energy_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_energy_center_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_flip_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_one_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_flip_link_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_linkList_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_spatial_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_cross_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_cross_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_slab_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_slab_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_kernel_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_kernel_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_kernel_flip_lt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_gauge_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_pairGauge_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_raw_nonfixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_raw_strict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_raw_residual_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_normalized_strict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATF_normalized_residual_pos
