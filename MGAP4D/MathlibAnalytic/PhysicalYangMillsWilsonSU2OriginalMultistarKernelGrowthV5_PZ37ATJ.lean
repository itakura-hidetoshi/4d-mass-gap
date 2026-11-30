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

/-! ATJ R2A: disjoint genuine black stars, exact factorized partial center averages, stable one-link Haar deficit and volume growth of the full normalized Wilson kernel. No physical gap claim. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATJ_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATJ_two_pos

local instance p4Q2PZ37ATJ_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATJ_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATJ_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATJ_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATJ_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATJ_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATJ_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATJ_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATJ_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATJ_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATJ_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATJ_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATJFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATJAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATJ_freeProb (H : ℕ) : IsProbabilityMeasure (ATJFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATJ_anchorProb (H : ℕ) : IsProbabilityMeasure (ATJAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATJFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATJ_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATJFreeHaar H).prod (ATJFreeHaar H)
private abbrev p4Q2PZ37ATJ_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATJAnchorHaar H).prod (ATJAnchorHaar H)
private abbrev p4Q2PZ37ATJ_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATJ_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "FPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATJ_freePairHaar H)
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATJ_originalPairHaar H)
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

local instance p4Q2PZ37ATJ_haarProb : IsProbabilityMeasure η :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "O" => PeriodicHypercubicEvenSpatialSliceOffTargetLink
private abbrev p4Q2PZ37ATJ_ctx (H : ℕ) (e : Link H) :=
  Cfg H 2 × (O H e → G)
local notation "Ctx" => p4Q2PZ37ATJ_ctx
private def p4Q2PZ37ATJ_outer (H : ℕ) (e : Link H) : Measure (Ctx H e) :=
  (Mu H 2).prod (Measure.pi (fun _ : O H e => η))
local notation "Outer" => p4Q2PZ37ATJ_outer
local notation "ESplit" => p4Q2CJ_directLinkJointMeasurableEquiv

/-- Every genuine oriented spatial link belongs to at most one black star. -/
theorem p4Q2PZ37ATJ_star_disjoint (H : ℕ) (v w : Vtx H)
    (hv : Color H v = 0) (hw : Color H w = 0) (hne : v ≠ w)
    (e : Link H) (he : e ∈ SS H v) : e ∉ SS H w := by
  intro hew
  rcases (p4Q2PZ37ATG_star_mem H v e).mp he with hs | ht
  · rcases (p4Q2PZ37ATG_star_mem H w e).mp hew with hs' | ht'
    · exact hne (hs.symm.trans hs')
    · have hc : Color H e.1 = 0 := by rw [hs,hv]
      exact p4Q2PZ37ASY_target_white H e.1 hc e.2 (by rw [ht',hw])
  · rcases (p4Q2PZ37ATG_star_mem H w e).mp hew with hs' | ht'
    · have hc : Color H e.1 = 0 := by rw [hs',hw]
      exact p4Q2PZ37ASY_target_white H e.1 hc e.2 (by rw [ht,hv])
    · exact hne (ht.symm.trans ht')

theorem p4Q2PZ37ATJ_score_other_flip (H : ℕ) (v w : Vtx H)
    (hv : Color H v = 0) (hw : Color H w = 0) (hne : v ≠ w)
    (A B : Cfg H 2) :
    Score H w A (GT H 2 (FlipAt H v) B) = Score H w A B := by
  unfold p4Q2PZ37ATG_score
  apply Finset.sum_congr rfl
  intro e he
  rw [p4Q2PZ37ATG_link_fixed H v B e
    (p4Q2PZ37ATJ_star_disjoint H w v hw hv (Ne.symm hne) e he)]

theorem p4Q2PZ37ATJ_score_off_update (H : ℕ) (w : Vtx H)
    (A B : Cfg H 2) (e : Link H) (he : e ∉ SS H w) (u : G) :
    Score H w A (Function.update B e u) = Score H w A B := by
  classical
  unfold p4Q2PZ37ATG_score
  apply Finset.sum_congr rfl
  intro j hj
  have hne : j ≠ e := by
    intro h
    subst j
    exact he hj
  rw [Function.update_of_ne hne]

def p4Q2PZ37ATJ_factor (H : ℕ) (v : Vtx H) (beta : ℝ) (p : XP H) : ℝ :=
  (1+Real.exp (-beta*Score H v p.1 p.2))/2
local notation "Fac" => p4Q2PZ37ATJ_factor

theorem p4Q2PZ37ATJ_factor_continuous (H : ℕ) (v : Vtx H) (beta : ℝ) :
    Continuous (Fac H v beta) := by
  have he : Continuous (fun p : XP H => Real.exp (-beta*Score H v p.1 p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul (p4Q2PZ37ATH_score_continuous H v))
  exact (continuous_const.add he).div_const 2

def p4Q2PZ37ATJ_weight (H : ℕ) (beta : ℝ) (s : Finset (Vtx H)) (p : XP H) : ℝ :=
  ∏ v ∈ s, Fac H v beta p
local notation "Wt" => p4Q2PZ37ATJ_weight

theorem p4Q2PZ37ATJ_weight_continuous (H : ℕ) (beta : ℝ) (s : Finset (Vtx H)) :
    Continuous (Wt H beta s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : Wt H beta ∅ = (fun _ : XP H => (1 : ℝ)) := by
      funext p
      simp [p4Q2PZ37ATJ_weight]
    rw [h]
    exact continuous_const
  | @insert v s hv ih =>
    have h : Wt H beta (insert v s) = (fun p : XP H => Fac H v beta p * Wt H beta s p) := by
      funext p
      exact Finset.prod_insert hv
    rw [h]
    exact (p4Q2PZ37ATJ_factor_continuous H v beta).mul ih

theorem p4Q2PZ37ATJ_weight_flip (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) (A B : Cfg H 2) :
    Wt H beta s (A,GT H 2 (FlipAt H v) B) = Wt H beta s (A,B) := by
  unfold p4Q2PZ37ATJ_weight
  apply Finset.prod_congr rfl
  intro w hw
  have hc : Color H w = 0 := (p4Q2PZ37AST_color_mem H 0 w).mp (hs hw)
  have hne : v ≠ w := fun h => hn (h.symm ▸ hw)
  change (1+Real.exp (-beta*Score H w A (GT H 2 (FlipAt H v) B)))/2 =
    (1+Real.exp (-beta*Score H w A B))/2
  rw [p4Q2PZ37ATJ_score_other_flip H v w hv hc hne]

theorem p4Q2PZ37ATJ_weight_update (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) (A B : Cfg H 2)
    (e : Link H) (he : e ∈ SS H v) (u : G) :
    Wt H beta s (A,Function.update B e u) = Wt H beta s (A,B) := by
  unfold p4Q2PZ37ATJ_weight
  apply Finset.prod_congr rfl
  intro w hw
  have hc : Color H w = 0 := (p4Q2PZ37AST_color_mem H 0 w).mp (hs hw)
  have hne : v ≠ w := fun h => hn (h.symm ▸ hw)
  change (1+Real.exp (-beta*Score H w A (Function.update B e u)))/2 =
    (1+Real.exp (-beta*Score H w A B))/2
  rw [p4Q2PZ37ATJ_score_off_update H w A B e
    (p4Q2PZ37ATJ_star_disjoint H v w hv hc hne e he)]

def p4Q2PZ37ATJ_partial (H : ℕ) (beta : ℝ) (s : Finset (Vtx H)) (p : XP H) : ℝ :=
  Wt H beta s p * Kernel H 2 beta p.1 p.2
local notation "Part" => p4Q2PZ37ATJ_partial

theorem p4Q2PZ37ATJ_partial_continuous (H : ℕ) (beta : ℝ) (s : Finset (Vtx H)) :
    Continuous (Part H beta s) :=
  (p4Q2PZ37ATJ_weight_continuous H beta s).mul
    (periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_continuous H 2 beta)

def p4Q2PZ37ATJ_flipPair (H : ℕ) (v : Vtx H) (p : XP H) : XP H :=
  (p.1,GT H 2 (FlipAt H v) p.2)
local notation "FlipPair" => p4Q2PZ37ATJ_flipPair

theorem p4Q2PZ37ATJ_flipPair_eq_action (H : ℕ) (v : Vtx H) (p : XP H) :
    PAction H 2 (1 : GaugeT H 2) (FlipAt H v) p = FlipPair H v p := by
  change (GT H 2 (1 : GaugeT H 2) p.1,GT H 2 (FlipAt H v) p.2) = _
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_one]
  rfl

theorem p4Q2PZ37ATJ_flipPair_continuous (H : ℕ) (v : Vtx H) :
    Continuous (FlipPair H v) :=
  continuous_fst.prodMk ((p4Q2PZ37ATF_gauge_continuous H (FlipAt H v)).comp continuous_snd)

theorem p4Q2PZ37ATJ_partial_flip (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) (p : XP H) :
    Part H beta s (FlipPair H v p) =
      Real.exp (-beta*Score H v p.1 p.2)*Part H beta s p := by
  change Wt H beta s (p.1,GT H 2 (FlipAt H v) p.2) *
    Kernel H 2 beta p.1 (GT H 2 (FlipAt H v) p.2) = _
  rw [p4Q2PZ37ATJ_weight_flip H v hv beta s hs hn,
    p4Q2PZ37ATG_kernel_ratio H v hv]
  change Wt H beta s p*(Real.exp (-beta*Score H v p.1 p.2)*Kernel H 2 beta p.1 p.2) =
    Real.exp (-beta*Score H v p.1 p.2)*(Wt H beta s p*Kernel H 2 beta p.1 p.2)
  ring

/-- The finite product is exactly the successive mean, not a surrogate kernel. -/
theorem p4Q2PZ37ATJ_partial_insert (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) (p : XP H) :
    Part H beta (insert v s) p =
      (Part H beta s p + Part H beta s (FlipPair H v p))/2 := by
  classical
  have h := p4Q2PZ37ATJ_partial_flip H v hv beta s hs hn p
  rw [h]
  have hw : Wt H beta (insert v s) p = Fac H v beta p*Wt H beta s p :=
    Finset.prod_insert hn
  change Wt H beta (insert v s) p * Kernel H 2 beta p.1 p.2 = _
  rw [hw]
  change ((1+Real.exp (-beta*Score H v p.1 p.2))/2 * Wt H beta s p)*
    Kernel H 2 beta p.1 p.2 =
    (Wt H beta s p*Kernel H 2 beta p.1 p.2 +
      Real.exp (-beta*Score H v p.1 p.2)*(Wt H beta s p*Kernel H 2 beta p.1 p.2))/2
  ring

private theorem p4Q2PZ37ATJ_scale_sq_aux (c x y z : ℝ) (h : c*x^2 ≤ y^2) :
    c*(z*x)^2 ≤ (z*y)^2 := by
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg z)
  nlinarith only [h']

/-- Same Harnack loss after averaging any disjoint set of other black stars. -/
theorem p4Q2PZ37ATJ_partial_harnack (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (hb : 0 ≤ beta) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) (A B : Cfg H 2)
    (e : Link H) (he : e ∈ SS H v) (u t : G) :
    Real.exp (-16*beta)*(Part H beta s (A,Function.update B e t))^2 ≤
      (Part H beta s (A,Function.update B e u))^2 := by
  change Real.exp (-16*beta)*(Wt H beta s (A,Function.update B e t) *
    Kernel H 2 beta A (Function.update B e t))^2 ≤
      (Wt H beta s (A,Function.update B e u)*Kernel H 2 beta A (Function.update B e u))^2
  rw [p4Q2PZ37ATJ_weight_update H v hv beta s hs hn A B e he t,
    p4Q2PZ37ATJ_weight_update H v hv beta s hs hn A B e he u]
  exact p4Q2PZ37ATJ_scale_sq_aux _ _ _ _
    (p4Q2PZ37ATG_fiber_harnack_sq H beta hb A B e u t)

theorem p4Q2PZ37ATJ_weighted_fiber (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (hb : 0 ≤ beta) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) (A B : Cfg H 2)
    (e : Link H) (he : e ∈ SS H v) :
    Real.exp (-16*beta)*(∫ u : G, (Part H beta s (A,Function.update B e u))^2 ∂η) ≤
      ∫ u : G, (Score H v A (Function.update B e u))^2 *
        (Part H beta s (A,Function.update B e u))^2 ∂η := by
  let lift : G → XP H := fun u => (A,Function.update B e u)
  have hc : Continuous lift :=
    continuous_const.prodMk (p4Q2PZ37ATH_update_continuous H B e)
  let w : G → ℝ := fun u => (Part H beta s (lift u))^2
  let q : G → ℝ := fun u => (Score H v (lift u).1 (lift u).2)^2
  have hW : Continuous (fun p : XP H => (Part H beta s p)^2) :=
    (p4Q2PZ37ATJ_partial_continuous H beta s).pow 2
  have hQ : Continuous (fun p : XP H => (Score H v p.1 p.2)^2) :=
    (p4Q2PZ37ATH_score_continuous H v).pow 2
  have hw : Continuous w := hW.comp hc
  have hq : Continuous q := hQ.comp hc
  have hcomp : ∀ u t, Real.exp (-16*beta)*w t ≤ w u :=
    fun u t => p4Q2PZ37ATJ_partial_harnack H v hv beta hb s hs hn A B e he u t
  have hm : 1 ≤ ∫ u : G, q u ∂η :=
    p4Q2PZ37ATG_score_fiber_lower H v A B e he
  exact p4Q2PZ37ATG_weighted_moment w q hw hq
    (fun u => sq_nonneg _) (fun u => sq_nonneg _) _ (Real.exp_nonneg _) hcomp hm

private theorem p4Q2PZ37ATJ_fubini_le_aux
    {C F X : Type*} [MeasurableSpace C] [MeasurableSpace F] [MeasurableSpace X]
    (m : Measure C) (n : Measure F) (p : Measure X) [SFinite m] [SFinite n]
    (e : C × F ≃ᵐ X) (hp : MeasurePreserving e (m.prod n) p)
    (f g : X → ℝ) (hf : Integrable f p) (hg : Integrable g p)
    (h : ∀ c, (∫ u, f (e (c,u)) ∂n) ≤ ∫ u, g (e (c,u)) ∂n) :
    (∫ z, f z ∂p) ≤ ∫ z, g z ∂p := by
  have hf' : Integrable (fun z : C × F => f (e z)) (m.prod n) :=
    hp.integrable_comp_of_integrable hf
  have hg' : Integrable (fun z : C × F => g (e z)) (m.prod n) :=
    hp.integrable_comp_of_integrable hg
  calc
    _ = ∫ z : C × F, f (e z) ∂(m.prod n) := (hp.integral_comp' f).symm
    _ = ∫ c, ∫ u, f (e (c,u)) ∂n ∂m := integral_prod _ hf'
    _ ≤ ∫ c, ∫ u, g (e (c,u)) ∂n ∂m :=
      integral_mono hf'.integral_prod_left hg'.integral_prod_left h
    _ = ∫ z : C × F, g (e z) ∂(m.prod n) := (integral_prod _ hg').symm
    _ = _ := hp.integral_comp' g


theorem p4Q2PZ37ATJ_weighted_global (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (hb : 0 ≤ beta) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) (e : Link H) (he : e ∈ SS H v) :
    Real.exp (-16*beta)*(∫ p : XP H, (Part H beta s p)^2 ∂(PairMeasure H 2)) ≤
      ∫ p : XP H, (Score H v p.1 p.2)^2*(Part H beta s p)^2 ∂(PairMeasure H 2) := by
  let m := Outer H e
  letI : SFinite m := by
    dsimp [m,p4Q2PZ37ATJ_outer]
    infer_instance
  let f : XP H → ℝ := fun p => Real.exp (-16*beta)*(Part H beta s p)^2
  let g : XP H → ℝ := fun p => (Score H v p.1 p.2)^2*(Part H beta s p)^2
  have hW : Continuous (fun p : XP H => (Part H beta s p)^2) :=
    (p4Q2PZ37ATJ_partial_continuous H beta s).pow 2
  have hQ : Continuous (fun p : XP H => (Score H v p.1 p.2)^2) :=
    (p4Q2PZ37ATH_score_continuous H v).pow 2
  have hf : Integrable f (PairMeasure H 2) :=
    (continuous_const.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g (PairMeasure H 2) :=
    (hQ.mul hW).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : ∀ c : Ctx H e, (∫ u : G, f (ESplit H 2 e (c,u)) ∂η) ≤
      ∫ u : G, g (ESplit H 2 e (c,u)) ∂η := by
    intro c
    let B : Cfg H 2 := (ESplit H 2 e (c,1)).2
    have heq (u : G) : ESplit H 2 e (c,u) = (c.1,Function.update B e u) :=
      p4Q2PZ37ATH_split_update H e c u
    have hF : (∫ u : G, f (ESplit H 2 e (c,u)) ∂η) =
        ∫ u : G, f (c.1,Function.update B e u) ∂η := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => congrArg f (heq u))
    have hG : (∫ u : G, g (ESplit H 2 e (c,u)) ∂η) =
        ∫ u : G, g (c.1,Function.update B e u) ∂η := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun u => congrArg g (heq u))
    rw [hF,hG]
    change (∫ u : G, Real.exp (-16*beta)*(Part H beta s
      (c.1,Function.update B e u))^2 ∂η) ≤
        ∫ u : G, (Score H v c.1 (Function.update B e u))^2 *
          (Part H beta s (c.1,Function.update B e u))^2 ∂η
    rw [integral_const_mul]
    exact p4Q2PZ37ATJ_weighted_fiber H v hv beta hb s hs hn c.1 B e he
  have h := p4Q2PZ37ATJ_fubini_le_aux m η (PairMeasure H 2)
    (ESplit H 2 e) (p4Q2PZ37ATH_split_preserving H e) f g hf hg hl
  change (∫ p : XP H, Real.exp (-16*beta)*(Part H beta s p)^2 ∂(PairMeasure H 2)) ≤ _ at h
  rw [integral_const_mul] at h
  exact h

def p4Q2PZ37ATJ_difference (H : ℕ) (v : Vtx H) (beta : ℝ)
    (s : Finset (Vtx H)) (p : XP H) : ℝ :=
  Part H beta s (FlipPair H v p)-Part H beta s p
local notation "PDiff" => p4Q2PZ37ATJ_difference

theorem p4Q2PZ37ATJ_difference_continuous (H : ℕ) (v : Vtx H)
    (beta : ℝ) (s : Finset (Vtx H)) : Continuous (PDiff H v beta s) :=
  ((p4Q2PZ37ATJ_partial_continuous H beta s).comp
    (p4Q2PZ37ATJ_flipPair_continuous H v)).sub (p4Q2PZ37ATJ_partial_continuous H beta s)

private theorem p4Q2PZ37ATJ_scale_pointwise_aux (r d k z w : ℝ)
    (h : r^2*(d^2*k^2) ≤ z^2) :
    r^2*(d^2*(w*k)^2) ≤ (w*z)^2 := by
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg w)
  nlinarith only [h']

theorem p4Q2PZ37ATJ_pointwise_lower (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (hb : 0 ≤ beta) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) (p : XP H) :
    (beta/(1+12*beta))^2*((Score H v p.1 p.2)^2*(Part H beta s p)^2) ≤
      (PDiff H v beta s p)^2 := by
  have hd : PDiff H v beta s p = Wt H beta s p*Diff H v beta p := by
    unfold p4Q2PZ37ATJ_difference p4Q2PZ37ATJ_partial p4Q2PZ37ATJ_flipPair
    rw [p4Q2PZ37ATJ_weight_flip H v hv beta s hs hn]
    change Wt H beta s p*Kernel H 2 beta p.1 (GT H 2 (FlipAt H v) p.2) -
      Wt H beta s p*Kernel H 2 beta p.1 p.2 =
        Wt H beta s p*(Kernel H 2 beta p.1 (GT H 2 (FlipAt H v) p.2)-
          Kernel H 2 beta p.1 p.2)
    ring
  rw [hd]
  exact p4Q2PZ37ATJ_scale_pointwise_aux _ _ _ _ _
    (p4Q2PZ37ATH_pointwise_lower H v hv beta hb p)

theorem p4Q2PZ37ATJ_global_difference_lower (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (hb : 0 ≤ beta) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) :
    4*Coeff beta*(∫ p : XP H, (Part H beta s p)^2 ∂(PairMeasure H 2)) ≤
      ∫ p : XP H, (PDiff H v beta s p)^2 ∂(PairMeasure H 2) := by
  let m := PairMeasure H 2
  let r := beta/(1+12*beta)
  let e : Link H := (v,Axis1)
  have he : e ∈ SS H v := (p4Q2PZ37ATG_star_mem H v e).mpr (Or.inl rfl)
  have h := p4Q2PZ37ATJ_weighted_global H v hv beta hb s hs hn e he
  have hW : Continuous (fun p : XP H => (Part H beta s p)^2) :=
    (p4Q2PZ37ATJ_partial_continuous H beta s).pow 2
  have hQ : Continuous (fun p : XP H => (Score H v p.1 p.2)^2) :=
    (p4Q2PZ37ATH_score_continuous H v).pow 2
  have hi : Integrable (fun p : XP H => r^2*((Score H v p.1 p.2)^2*(Part H beta s p)^2)) m :=
    (continuous_const.mul (hQ.mul hW)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun p : XP H => (PDiff H v beta s p)^2) m :=
    ((p4Q2PZ37ATJ_difference_continuous H v beta s).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = r^2*(Real.exp (-16*beta)*(∫ p : XP H, (Part H beta s p)^2 ∂m)) := by
      unfold p4Q2PZ37ATH_coefficient
      dsimp [r,m]
      ring
    _ ≤ r^2*(∫ p : XP H, (Score H v p.1 p.2)^2*(Part H beta s p)^2 ∂m) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg r)
    _ = ∫ p : XP H, r^2*((Score H v p.1 p.2)^2*(Part H beta s p)^2) ∂m :=
      (integral_const_mul _ _).symm
    _ ≤ _ := integral_mono hi hj (p4Q2PZ37ATJ_pointwise_lower H v hv beta hb s hs hn)

private theorem p4Q2PZ37ATJ_norm_integral_aux {X : Type*} [MeasurableSpace X]
    (m : Measure X) (k : Lp ℝ 2 m) (f : X → ℝ)
    (hf : (fun p => k p) =ᵐ[m] f) :
    ‖k‖^2 = ∫ p, (f p)^2 ∂m := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  change k x * k x = (f x)^2
  rw [hx,pow_two]


theorem p4Q2PZ37ATJ_partial_memLp (H : ℕ) (beta : ℝ) (s : Finset (Vtx H)) :
    MemLp (Part H beta s) 2 (PairMeasure H 2) :=
  (p4Q2PZ37ATJ_partial_continuous H beta s).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def p4Q2PZ37ATJ_partialL2 (H : ℕ) (beta : ℝ) (s : Finset (Vtx H)) : XPair H :=
  (p4Q2PZ37ATJ_partial_memLp H beta s).toLp (Part H beta s)
local notation "PL2" => p4Q2PZ37ATJ_partialL2

theorem p4Q2PZ37ATJ_partial_ae (H : ℕ) (beta : ℝ) (s : Finset (Vtx H)) :
    (fun p : XP H => PL2 H beta s p) =ᵐ[PairMeasure H 2] Part H beta s :=
  (p4Q2PZ37ATJ_partial_memLp H beta s).coeFn_toLp

theorem p4Q2PZ37ATJ_partial_norm (H : ℕ) (beta : ℝ) (s : Finset (Vtx H)) :
    ‖PL2 H beta s‖^2 = ∫ p : XP H, (Part H beta s p)^2 ∂(PairMeasure H 2) :=
  p4Q2PZ37ATJ_norm_integral_aux (PairMeasure H 2) (PL2 H beta s) (Part H beta s)
    (p4Q2PZ37ATJ_partial_ae H beta s)

theorem p4Q2PZ37ATJ_partial_empty (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    PL2 H beta ∅ = Raw H 2 h2 beta hb := by
  let raw : XPair H := Raw H 2 h2 beta hb
  have h1 := p4Q2PZ37ATJ_partial_ae H beta ∅
  have hr : (fun p : XP H => raw p) =ᵐ[PairMeasure H 2]
      (fun p => Kernel H 2 beta p.1 p.2) :=
    periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2_coeFn H 2 h2 beta hb
  change PL2 H beta ∅ = raw
  apply Lp.ext
  filter_upwards [h1,hr] with p hp hq
  change PL2 H beta ∅ p = raw p
  calc
    _ = Part H beta ∅ p := hp
    _ = Kernel H 2 beta p.1 p.2 := by
      simp [p4Q2PZ37ATJ_partial,p4Q2PZ37ATJ_weight]
    _ = _ := hq.symm

private abbrev p4Q2PZ37ATJ_actionL2 (H : ℕ) (v : Vtx H) :
    XPair H →ₗᵢ[ℝ] XPair H :=
  PUnit H 2 (1 : GaugeT H 2) (FlipAt H v)
local notation "Act" => p4Q2PZ37ATJ_actionL2

private theorem p4Q2PZ37ATJ_flip_ae (H : ℕ) (v : Vtx H) (k : XPair H)
    (f : XP H → ℝ) (hf : (fun p : XP H => k p) =ᵐ[PairMeasure H 2] f) :
    (fun p : XP H => Act H v k p) =ᵐ[PairMeasure H 2] (fun p => f (FlipPair H v p)) := by
  have hu := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugePullbackLinearIsometry_coeFn
    H 2 (1 : GaugeT H 2) (FlipAt H v) k
  have hm := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform_measurePreserving
    H 2 (1 : GaugeT H 2) (FlipAt H v)
  have ht := hm.quasiMeasurePreserving.ae_eq hf
  filter_upwards [hu,ht] with p hp hq
  change Act H v k p = k (PAction H 2 (1 : GaugeT H 2) (FlipAt H v) p) at hp
  change k (PAction H 2 (1 : GaugeT H 2) (FlipAt H v) p) =
    f (PAction H 2 (1 : GaugeT H 2) (FlipAt H v) p) at hq
  exact hp.trans (hq.trans (congrArg f (p4Q2PZ37ATJ_flipPair_eq_action H v p)))

private abbrev p4Q2PZ37ATJ_pairSub (H : ℕ) (x y : XPair H) : XPair H := x-y
local notation "SubP" => p4Q2PZ37ATJ_pairSub

def p4Q2PZ37ATJ_meanL2 (H : ℕ) (v : Vtx H) (k : XPair H) : XPair H :=
  let u : XPair H := Act H v k
  (1/2 : ℝ) • (k+u)
local notation "Mean" => p4Q2PZ37ATJ_meanL2

theorem p4Q2PZ37ATJ_partialL2_insert (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) :
    PL2 H beta (insert v s) = Mean H v (PL2 H beta s) := by
  classical
  let k : XPair H := PL2 H beta s
  let u : XPair H := Act H v k
  let a : XPair H := k+u
  have hk := p4Q2PZ37ATJ_partial_ae H beta s
  have hu := p4Q2PZ37ATJ_flip_ae H v k (Part H beta s) hk
  have hi := p4Q2PZ37ATJ_partial_ae H beta (insert v s)
  have ha := Lp.coeFn_add k u
  have hc := Lp.coeFn_smul (1/2 : ℝ) a
  apply Lp.ext
  filter_upwards [hk,hu,hi,ha,hc] with p hkp hup hip hap hcp
  change k p = Part H beta s p at hkp
  change u p = Part H beta s (FlipPair H v p) at hup
  change a p = k p+u p at hap
  change ((1/2 : ℝ) • a : XPair H) p = (1/2 : ℝ)*a p at hcp
  change PL2 H beta (insert v s) p = ((1/2 : ℝ) • a : XPair H) p
  calc
    _ = Part H beta (insert v s) p := hip
    _ = (Part H beta s p+Part H beta s (FlipPair H v p))/2 :=
      p4Q2PZ37ATJ_partial_insert H v hv beta s hs hn p
    _ = (k p+u p)/2 := by rw [hkp,hup]
    _ = (1/2 : ℝ)*a p := by rw [hap]; ring
    _ = _ := hcp.symm

theorem p4Q2PZ37ATJ_difference_norm (H : ℕ) (v : Vtx H) (beta : ℝ) (s : Finset (Vtx H)) :
    ‖SubP H (Act H v (PL2 H beta s)) (PL2 H beta s)‖^2 =
      ∫ p : XP H, (PDiff H v beta s p)^2 ∂(PairMeasure H 2) := by
  let k : XPair H := PL2 H beta s
  let u : XPair H := Act H v k
  have hk := p4Q2PZ37ATJ_partial_ae H beta s
  have hu := p4Q2PZ37ATJ_flip_ae H v k (Part H beta s) hk
  have hsub := Lp.coeFn_sub u k
  have ha : (fun p : XP H => SubP H u k p) =ᵐ[PairMeasure H 2] PDiff H v beta s := by
    filter_upwards [hk,hu,hsub] with p hp hq hr
    change k p = Part H beta s p at hp
    change u p = Part H beta s (FlipPair H v p) at hq
    change (u-k) p = u p-k p at hr
    change (u-k) p = PDiff H v beta s p
    rw [hr,hp,hq]
    rfl
  exact p4Q2PZ37ATJ_norm_integral_aux (PairMeasure H 2) _ _ ha

private theorem p4Q2PZ37ATJ_mean_norm_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : E) (u : E →ₗᵢ[ℝ] E) :
    ‖(1/2 : ℝ) • (k+u k)‖^2 + ‖u k-k‖^2/4 = ‖k‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ)),
    mul_pow,norm_add_sq_real,norm_sub_sq_real,u.norm_map,
    real_inner_comm (u k) k]
  ring

theorem p4Q2PZ37ATJ_mean_norm (H : ℕ) (v : Vtx H) (k : XPair H) :
    ‖Mean H v k‖^2 + ‖SubP H (Act H v k) k‖^2/4 = ‖k‖^2 :=
  @p4Q2PZ37ATJ_mean_norm_aux (XPair H) inferInstance inferInstance k (Act H v)

theorem p4Q2PZ37ATJ_partial_contraction (H : ℕ) (v : Vtx H)
    (hv : Color H v = 0) (beta : ℝ) (hb : 0 ≤ beta) (s : Finset (Vtx H))
    (hs : s ⊆ CS H 0) (hn : v ∉ s) :
    ‖PL2 H beta (insert v s)‖^2 ≤ (1-Coeff beta)*‖PL2 H beta s‖^2 := by
  have h := p4Q2PZ37ATJ_global_difference_lower H v hv beta hb s hs hn
  rw [← p4Q2PZ37ATJ_partial_norm,← p4Q2PZ37ATJ_difference_norm] at h
  have hm := p4Q2PZ37ATJ_mean_norm H v (PL2 H beta s)
  have hreal (a b d c : ℝ) (hl : 4*c*a ≤ d) (heq : b+d/4 = a) :
      b ≤ (1-c)*a := by nlinarith only [hl,heq]
  rw [p4Q2PZ37ATJ_partialL2_insert H v hv beta s hs hn]
  exact hreal _ _ _ _ h hm

private theorem p4Q2PZ37ATJ_mean_inner_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k t : E) (u : E →ₗᵢ[ℝ] E) (ht : u t = t) :
    inner ℝ ((1/2 : ℝ) • (k+u k)) t = inner ℝ k t := by
  have h : inner ℝ (u k) t = inner ℝ k t := by
    calc
      _ = inner ℝ (u k) (u t) := congrArg (fun z : E => inner ℝ (u k) z) ht.symm
      _ = _ := u.inner_map_map k t
  rw [real_inner_smul_left,inner_add_left,h]
  ring

private theorem p4Q2PZ37ATJ_inner_ext_aux {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (h : ∀ t : E, inner ℝ a t = inner ℝ b t) : a = b := by
  apply ext_inner_right ℝ
  exact h

theorem p4Q2PZ37ATJ_mean_descend (H : ℕ) (v : Vtx H) (hv : Color H v = 0) (k : XPair H) :
    Down H (Mean H v k) = Down H k := by
  apply @p4Q2PZ37ATJ_inner_ext_aux (FPair H) inferInstance inferInstance
  intro t
  rw [p4Q2PZ37ATE_descend_inner,p4Q2PZ37ATE_descend_inner]
  exact @p4Q2PZ37ATJ_mean_inner_aux (XPair H) inferInstance inferInstance k (PPull H t) (Act H v)
    (p4Q2PZ37ATE_pairPull_fixed H (1 : GaugeT H 2) (FlipAt H v)
      (p4Q2PZ37ATF_one_supported H) (p4Q2PZ37ATG_flipAt_supported H v hv) t)

theorem p4Q2PZ37ATJ_partial_descend (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (s : Finset (Vtx H)) (hs : s ⊆ CS H 0) :
    Down H (PL2 H beta s) = AvgL2 H beta hb := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [p4Q2PZ37ATJ_partial_empty H beta hb,p4Q2PZ37ATE_descend_raw]
  | @insert v s hn ih =>
    have hv : Color H v = 0 := (p4Q2PZ37AST_color_mem H 0 v).mp
      (hs (Finset.mem_insert_self v s))
    have hs' : s ⊆ CS H 0 := fun w hw => hs (Finset.mem_insert_of_mem hw)
    rw [p4Q2PZ37ATJ_partialL2_insert H v hv beta s hs' hn,
      p4Q2PZ37ATJ_mean_descend H v hv]
    exact ih hs'

theorem p4Q2PZ37ATJ_coefficient_bounds (beta : ℝ) (hb : 0 ≤ beta) :
    0 ≤ Coeff beta ∧ Coeff beta < 1 := by
  let r := beta/(1+12*beta)
  have hden : 0 < 1+12*beta := by linarith
  have hr0 : 0 ≤ r := div_nonneg hb hden.le
  have hr : r ≤ 1/12 := by
    apply (div_le_iff₀ hden).2
    linarith
  have hs : r^2 ≤ (1/12 : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 1/12+r by linarith)]
  have he : Real.exp (-16*beta) ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_zero
  have h := mul_le_mul_of_nonneg_left he (sq_nonneg r)
  change 0 ≤ r^2*Real.exp (-16*beta)/4 ∧ r^2*Real.exp (-16*beta)/4 < 1
  exact ⟨by positivity,by nlinarith only [hs,h]⟩

theorem p4Q2PZ37ATJ_partial_power (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (s : Finset (Vtx H)) (hs : s ⊆ CS H 0) :
    ‖PL2 H beta s‖^2 ≤ (1-Coeff beta)^s.card*‖Raw H 2 h2 beta hb‖^2 := by
  classical
  have hc : 0 ≤ 1-Coeff beta := sub_nonneg.mpr (p4Q2PZ37ATJ_coefficient_bounds beta hb).2.le
  induction s using Finset.induction_on with
  | empty =>
    rw [p4Q2PZ37ATJ_partial_empty H beta hb,Finset.card_empty,pow_zero,one_mul]
    exact le_rfl
  | @insert v s hn ih =>
    have hv : Color H v = 0 := (p4Q2PZ37AST_color_mem H 0 v).mp
      (hs (Finset.mem_insert_self v s))
    have hs' : s ⊆ CS H 0 := fun w hw => hs (Finset.mem_insert_of_mem hw)
    calc
      _ ≤ (1-Coeff beta)*‖PL2 H beta s‖^2 :=
        p4Q2PZ37ATJ_partial_contraction H v hv beta hb s hs' hn
      _ ≤ (1-Coeff beta)*((1-Coeff beta)^s.card*‖Raw H 2 h2 beta hb‖^2) :=
        mul_le_mul_of_nonneg_left (ih hs') hc
      _ = _ := by rw [Finset.card_insert_of_notMem hn,pow_succ]; ring

theorem p4Q2PZ37ATJ_raw_exponential (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖AvgL2 H beta hb‖^2 ≤ (1-Coeff beta)^(4*(H+1)^3)*‖Raw H 2 h2 beta hb‖^2 := by
  let s := CS H 0
  have h := p4Q2PZ37ATJ_partial_power H beta hb s (Finset.Subset.rfl)
  have hd := p4Q2PZ37ATE_normSq_identity H (PL2 H beta s)
  rw [p4Q2PZ37ATJ_partial_descend H beta hb s (Finset.Subset.rfl)] at hd
  have hn : ‖AvgL2 H beta hb‖^2 ≤ ‖PL2 H beta s‖^2 := by
    have hreal (a b c : ℝ) (he : b=a+c) (hc : 0 ≤ c) : a ≤ b := by linarith
    exact hreal _ _ _ hd (sq_nonneg ‖Rem H (PL2 H beta s)‖)
  change ‖PL2 H beta s‖^2 ≤ (1-Coeff beta)^((CS H 0).card)*‖Raw H 2 h2 beta hb‖^2 at h
  rw [p4Q2PZ37AST_black_card] at h
  exact hn.trans h

private theorem p4Q2PZ37ATJ_scale_aux
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E) (k : F) (r t : ℝ) (h : ‖a‖^2 ≤ r*‖k‖^2) :
    ‖t • a‖^2 ≤ r*‖t • k‖^2 := by
  rw [norm_smul,norm_smul,mul_pow,mul_pow]
  have hi := mul_le_mul_of_nonneg_left h (sq_nonneg ‖t‖)
  nlinarith only [hi]

theorem p4Q2PZ37ATJ_normalized_exponential (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖NA H beta hb‖^2 ≤ (1-Coeff beta)^(4*(H+1)^3)*‖NK H beta hb‖^2 := by
  exact @p4Q2PZ37ATJ_scale_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance (AvgL2 H beta hb) (Raw H 2 h2 beta hb)
    ((1-Coeff beta)^(4*(H+1)^3)) (‖T H 2 h2 beta hb‖⁻¹)
    (p4Q2PZ37ATJ_raw_exponential H beta hb)

theorem p4Q2PZ37ATJ_normalized_growth (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ((1-Coeff beta)⁻¹)^(4*(H+1)^3) ≤ ‖NK H beta hb‖^2 := by
  have h := p4Q2PZ37ATJ_normalized_exponential H beta hb
  have hc := p4Q2PZ37ATI_centered_normSq H beta hb
  have h1 : 1 ≤ ‖NA H beta hb‖^2 := by
    have hreal (a b : ℝ) (h : a=b-1) (ha : 0 ≤ a) : 1 ≤ b := by linarith
    exact hreal _ _ hc (sq_nonneg ‖CQ H beta hb‖)
  have hp : 0 < (1-Coeff beta)^(4*(H+1)^3) :=
    pow_pos (sub_pos.mpr (p4Q2PZ37ATJ_coefficient_bounds beta hb).2) _
  rw [inv_pow,← one_div]
  apply (div_le_iff₀ hp).2
  exact (h1.trans h).trans_eq (mul_comm _ _)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_star_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_score_other_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_score_off_update
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_factor_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_weight_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_weight_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_weight_update
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_flipPair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_flipPair_eq_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_flipPair_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_insert
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_harnack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_weighted_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_weighted_global
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_difference_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_pointwise_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_global_difference_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_memLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partialL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_empty
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_meanL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partialL2_insert
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_difference_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_mean_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_contraction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_mean_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_coefficient_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_partial_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_raw_exponential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_normalized_exponential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATJ_normalized_growth
