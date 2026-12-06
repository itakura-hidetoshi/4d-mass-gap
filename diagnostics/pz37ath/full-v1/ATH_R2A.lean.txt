import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalLocalStarHaarMomentV5_PZ37ATG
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

/-! ATH R2A: unconditional volume-uniform relative anchor quotient kernel defect via genuine one-link Haar Fubini and L2 representatives. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATH_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATH_two_pos

local instance p4Q2PZ37ATH_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATH_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATH_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATH_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATH_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATH_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATH_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATH_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATH_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATH_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATH_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATH_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ATHFreeHaar" => p4Q2PZ37ASZ_freeHaar
local notation "ATHAnchorHaar" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATH_freeProb (H : ℕ) : IsProbabilityMeasure (ATHFreeHaar H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATH_anchorProb (H : ℕ) : IsProbabilityMeasure (ATHAnchorHaar H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ATHFreeHaar H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv


local notation "FC" => fun H : ℕ => Free H → G
local notation "AC" => fun H : ℕ => Off H → G
local notation "FP" => fun H : ℕ => FC H × FC H
local notation "AP" => fun H : ℕ => AC H × AC H
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
private abbrev p4Q2PZ37ATH_freePairHaar (H : ℕ) : Measure (FP H) :=
  (ATHFreeHaar H).prod (ATHFreeHaar H)
private abbrev p4Q2PZ37ATH_anchorPairHaar (H : ℕ) : Measure (AP H) :=
  (ATHAnchorHaar H).prod (ATHAnchorHaar H)
private abbrev p4Q2PZ37ATH_originalPairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "Rec" => p4Q2PZ37ATA_reconstruct
local notation "QLift" => p4Q2PZ37ATC_lift
local notation "JE" => p4Q2PZ37ATC_equiv
local notation "QS" => p4Q2PZ37ATC_transfer
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator

local instance p4Q2PZ37ATH_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "FPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATH_freePairHaar H)
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (p4Q2PZ37ATH_originalPairHaar H)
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


local notation "SS" => p4Q2PZ37ATG_starSet
local notation "Score" => p4Q2PZ37ATG_score
local notation "FlipAt" => p4Q2PZ37ATG_flipAt

local instance p4Q2PZ37ATH_haarProb : IsProbabilityMeasure η :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "O" => PeriodicHypercubicEvenSpatialSliceOffTargetLink
private abbrev p4Q2PZ37ATH_ctx (H : ℕ) (e : Link H) :=
  Cfg H 2 × (O H e → G)
local notation "Ctx" => p4Q2PZ37ATH_ctx
private def p4Q2PZ37ATH_outer (H : ℕ) (e : Link H) : Measure (Ctx H e) :=
  (Mu H 2).prod (Measure.pi (fun _ : O H e => η))
local notation "Outer" => p4Q2PZ37ATH_outer

local notation "ESplit" => p4Q2CJ_directLinkJointMeasurableEquiv

theorem p4Q2PZ37ATH_split_preserving (H : ℕ) (e : Link H) :
    MeasurePreserving (ESplit H 2 e) ((Outer H e).prod η) (PairMeasure H 2) := by
  exact p4Q2CJ_directLinkJoint_measPreserving H 2 e

/-- The original CJ direct right-link coordinate really is a one-link update,
with no dependence of the other coordinates on the Haar fiber variable. -/
theorem p4Q2PZ37ATH_split_update (H : ℕ) (e : Link H) (ctx : Ctx H e) (u : G) :
    ESplit H 2 e (ctx,u) =
      (ctx.1,Function.update ((ESplit H 2 e (ctx,1)).2) e u) := by
  classical
  let sp := periodicHypercubicEvenSpatialSliceTargetOffTargetMeasurableEquiv
    (Gauge := G) e
  let ev := periodicHypercubicEvenSpatialSliceTargetEvaluationMeasurableEquiv
    (Gauge := G) e
  let B : Cfg H 2 := sp.symm (ev.symm 1,ctx.2)
  change (ctx.1,sp.symm (ev.symm u,ctx.2)) = (ctx.1,Function.update B e u)
  have hs : sp B = (ev.symm 1,ctx.2) := sp.apply_symm_apply _
  have ho : periodicHypercubicEvenSpatialSliceOffTargetRestriction e B = ctx.2 := by
    have h := periodicHypercubicEvenSpatialSliceTargetOffTargetMeasurableEquiv_snd e B
    change (sp B).2 = _ at h
    rw [hs] at h
    exact h.symm
  have hr := periodicHypercubicEvenSpatialSliceTargetOffTarget_symm_offTargetRestriction_eq_update
    e B (ev.symm u)
  change sp.symm (ev.symm u,periodicHypercubicEvenSpatialSliceOffTargetRestriction e B) =
    Function.update B e (ev (ev.symm u)) at hr
  rw [ho,ev.apply_symm_apply] at hr
  exact congrArg (fun X : Cfg H 2 => (ctx.1,X)) hr

private theorem p4Q2PZ37ATH_fubini_le_aux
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

theorem p4Q2PZ37ATH_update_continuous (H : ℕ) (B : Cfg H 2) (e : Link H) :
    Continuous (fun u : G => Function.update B e u) := by
  classical
  apply continuous_pi
  intro j
  by_cases hj : j = e
  · subst j
    simpa only [Function.update_self] using (continuous_id : Continuous (fun u : G => u))
  · simpa only [Function.update_of_ne hj] using
      (continuous_const : Continuous (fun _ : G => B j))

def p4Q2PZ37ATH_weight (H : ℕ) (beta : ℝ) (p : XP H) : ℝ :=
  (Kernel H 2 beta p.1 p.2)^2

local notation "Wsq" => p4Q2PZ37ATH_weight

theorem p4Q2PZ37ATH_weight_continuous (H : ℕ) (beta : ℝ) :
    Continuous (Wsq H beta) :=
  (periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_continuous H 2 beta).pow 2

theorem p4Q2PZ37ATH_score_continuous (H : ℕ) (v : Vtx H) :
    Continuous (fun p : XP H => Score H v p.1 p.2) := by
  unfold p4Q2PZ37ATG_score
  apply continuous_finset_sum
  intro e he
  exact continuous_const.mul (continuous_const.sub
    ((continuous_specialUnitaryWilsonPlaquetteEnergy 2).comp
      ((((continuous_apply e).comp continuous_fst).inv).mul
        ((continuous_apply e).comp continuous_snd))))

def p4Q2PZ37ATH_weightedScore (H : ℕ) (v : Vtx H) (beta : ℝ) (p : XP H) : ℝ :=
  (Score H v p.1 p.2)^2 * Wsq H beta p

local notation "WS" => p4Q2PZ37ATH_weightedScore

theorem p4Q2PZ37ATH_weightedScore_continuous (H : ℕ) (v : Vtx H) (beta : ℝ) :
    Continuous (WS H v beta) :=
  ((p4Q2PZ37ATH_score_continuous H v).pow 2).mul (p4Q2PZ37ATH_weight_continuous H beta)

theorem p4Q2PZ37ATH_weighted_fiber (H : ℕ) (v : Vtx H)
    (beta : ℝ) (hb : 0 ≤ beta) (A B : Cfg H 2) (e : Link H) (he : e ∈ SS H v) :
    Real.exp (-16*beta)*(∫ u : G, Wsq H beta (A,Function.update B e u) ∂η) ≤
      ∫ u : G, WS H v beta (A,Function.update B e u) ∂η := by
  let lift : G → XP H := fun u => (A,Function.update B e u)
  have hc : Continuous lift :=
    continuous_const.prodMk (p4Q2PZ37ATH_update_continuous H B e)
  let scoreSq : XP H → ℝ := fun p => (Score H v p.1 p.2)^2
  let w : G → ℝ := Wsq H beta ∘ lift
  let q : G → ℝ := scoreSq ∘ lift
  have hw : Continuous w := (p4Q2PZ37ATH_weight_continuous H beta).comp hc
  have hs : Continuous scoreSq := by
    change Continuous (fun p : XP H => (Score H v p.1 p.2)^2)
    exact (p4Q2PZ37ATH_score_continuous H v).pow 2
  have hq : Continuous q := hs.comp hc
  have hw0 : ∀ u, 0 ≤ w u := fun _ => sq_nonneg _
  have hq0 : ∀ u, 0 ≤ q u := fun _ => sq_nonneg _
  have hcomp : ∀ u t, Real.exp (-16*beta)*w t ≤ w u := by
    intro u t
    exact p4Q2PZ37ATG_fiber_harnack_sq H beta hb A B e u t
  have hm : 1 ≤ ∫ u : G, q u ∂η :=
    p4Q2PZ37ATG_score_fiber_lower H v A B e he
  change Real.exp (-16*beta)*(∫ u : G, w u ∂η) ≤
    ∫ u : G, q u*w u ∂η
  exact p4Q2PZ37ATG_weighted_moment w q hw hq hw0 hq0 _
    (Real.exp_nonneg _) hcomp hm

theorem p4Q2PZ37ATH_weighted_global (H : ℕ) (v : Vtx H)
    (beta : ℝ) (hb : 0 ≤ beta) (e : Link H) (he : e ∈ SS H v) :
    Real.exp (-16*beta)*(∫ p : XP H, Wsq H beta p ∂(PairMeasure H 2)) ≤
      ∫ p : XP H, WS H v beta p ∂(PairMeasure H 2) := by
  let m := Outer H e
  letI : SFinite m := by
    dsimp [m,p4Q2PZ37ATH_outer]
    infer_instance
  let f : XP H → ℝ := fun p => Real.exp (-16*beta)*Wsq H beta p
  let g : XP H → ℝ := WS H v beta
  have hf : Integrable f (PairMeasure H 2) :=
    (continuous_const.mul (p4Q2PZ37ATH_weight_continuous H beta)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hg : Integrable g (PairMeasure H 2) :=
    (p4Q2PZ37ATH_weightedScore_continuous H v beta).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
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
    change (∫ u : G, Real.exp (-16*beta)*Wsq H beta
      (c.1,Function.update B e u) ∂η) ≤
        ∫ u : G, WS H v beta (c.1,Function.update B e u) ∂η
    rw [integral_const_mul]
    exact p4Q2PZ37ATH_weighted_fiber H v beta hb c.1 B e he
  have h := p4Q2PZ37ATH_fubini_le_aux m η (PairMeasure H 2)
    (ESplit H 2 e) (p4Q2PZ37ATH_split_preserving H e) f g hf hg hl
  change (∫ p : XP H, Real.exp (-16*beta)*Wsq H beta p ∂(PairMeasure H 2)) ≤ _ at h
  rw [integral_const_mul] at h
  exact h

def p4Q2PZ37ATH_difference (H : ℕ) (v : Vtx H) (beta : ℝ) (p : XP H) : ℝ :=
  Kernel H 2 beta p.1 (GT H 2 (FlipAt H v) p.2) - Kernel H 2 beta p.1 p.2

local notation "Diff" => p4Q2PZ37ATH_difference

theorem p4Q2PZ37ATH_difference_continuous (H : ℕ) (v : Vtx H) (beta : ℝ) :
    Continuous (Diff H v beta) := by
  let k : XP H → ℝ := fun p => Kernel H 2 beta p.1 p.2
  have hk : Continuous k := periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel_continuous H 2 beta
  have hG : Continuous (fun p : XP H => (p.1,GT H 2 (FlipAt H v) p.2)) :=
    continuous_fst.prodMk ((p4Q2PZ37ATF_gauge_continuous H (FlipAt H v)).comp continuous_snd)
  exact (hk.comp hG).sub hk

def p4Q2PZ37ATH_coefficient (beta : ℝ) : ℝ :=
  (beta/(1+12*beta))^2 * Real.exp (-16*beta)/4

local notation "Coeff" => p4Q2PZ37ATH_coefficient

theorem p4Q2PZ37ATH_coefficient_pos (beta : ℝ) (hb : 0 < beta) : 0 < Coeff beta :=
  p4Q2PZ37ATG_relative_coefficient_pos beta hb

theorem p4Q2PZ37ATH_pointwise_lower (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (beta : ℝ) (hb : 0 ≤ beta) (p : XP H) :
    (beta/(1+12*beta))^2 * WS H v beta p ≤ (Diff H v beta p)^2 := by
  let d := Score H v p.1 p.2
  let k := Kernel H 2 beta p.1 p.2
  let r := beta/(1+12*beta)
  have hd : |d| ≤ 12 := abs_le.mpr (p4Q2PZ37ATG_score_bounds H v hv p.1 p.2)
  have h := p4Q2PZ37ATG_exp_abs_lower beta d hb hd
  have h' : r*|d| ≤ |Real.exp (-beta*d)-1| := by
    calc
      r*|d| = beta*|d|/(1+12*beta) := by dsimp [r]; ring
      _ ≤ _ := h
  have hr : 0 ≤ r := div_nonneg hb (by linarith)
  have hx : 0 ≤ r*|d| := mul_nonneg hr (abs_nonneg _)
  have hy : 0 ≤ |Real.exp (-beta*d)-1| := abs_nonneg _
  have hs : (r*|d|)^2 ≤ |Real.exp (-beta*d)-1|^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg hy hx)]
  rw [mul_pow,sq_abs,sq_abs] at hs
  have hk := mul_le_mul_of_nonneg_right hs (sq_nonneg k)
  have hf : Diff H v beta p = (Real.exp (-beta*d)-1)*k := by
    unfold p4Q2PZ37ATH_difference
    rw [p4Q2PZ37ATG_kernel_ratio H v hv beta p.1 p.2]
    change Real.exp (-beta*d)*k-k = _
    ring
  rw [hf,mul_pow]
  change r^2*(d^2*k^2) ≤ _
  nlinarith only [hk]

theorem p4Q2PZ37ATH_global_difference_lower (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (beta : ℝ) (hb : 0 ≤ beta) (e : Link H) (he : e ∈ SS H v) :
    4*Coeff beta*(∫ p : XP H, Wsq H beta p ∂(PairMeasure H 2)) ≤
      ∫ p : XP H, (Diff H v beta p)^2 ∂(PairMeasure H 2) := by
  let m := PairMeasure H 2
  let r := beta/(1+12*beta)
  have h := p4Q2PZ37ATH_weighted_global H v beta hb e he
  have hi : Integrable (fun p : XP H => r^2 * WS H v beta p) m :=
    (continuous_const.mul (p4Q2PZ37ATH_weightedScore_continuous H v beta)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun p : XP H => (Diff H v beta p)^2) m :=
    ((p4Q2PZ37ATH_difference_continuous H v beta).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = r^2*(Real.exp (-16*beta)*(∫ p : XP H, Wsq H beta p ∂m)) := by
      unfold p4Q2PZ37ATH_coefficient
      dsimp [r,m]
      ring
    _ ≤ r^2*(∫ p : XP H, WS H v beta p ∂m) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg r)
    _ = ∫ p : XP H, r^2*WS H v beta p ∂m := (integral_const_mul _ _).symm
    _ ≤ _ := integral_mono hi hj (p4Q2PZ37ATH_pointwise_lower H v hv beta hb)

private theorem p4Q2PZ37ATH_norm_integral_aux {X : Type*} [MeasurableSpace X]
    (m : Measure X) (k : Lp ℝ 2 m) (f : X → ℝ)
    (hf : (fun p => k p) =ᵐ[m] f) :
    ‖k‖^2 = ∫ p, (f p)^2 ∂m := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  change k x * k x = (f x)^2
  rw [hx,pow_two]

theorem p4Q2PZ37ATH_raw_norm_integral (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖Raw H 2 h2 beta hb‖^2 = ∫ p : XP H, Wsq H beta p ∂(PairMeasure H 2) := by
  exact p4Q2PZ37ATH_norm_integral_aux (PairMeasure H 2) (Raw H 2 h2 beta hb)
    (fun p : XP H => Kernel H 2 beta p.1 p.2)
    (periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2_coeFn H 2 h2 beta hb)

private abbrev p4Q2PZ37ATH_pairSub (H : ℕ) (k l : XPair H) : XPair H := k-l

theorem p4Q2PZ37ATH_difference_ae (H : ℕ) (v : Vtx H) (beta : ℝ) (hb : 0 ≤ beta) :
    (fun p : XP H => p4Q2PZ37ATH_pairSub H
      (PUnit H 2 (1 : GaugeT H 2) (FlipAt H v) (Raw H 2 h2 beta hb))
      (Raw H 2 h2 beta hb) p) =ᵐ[PairMeasure H 2] Diff H v beta := by
  let k : XPair H := Raw H 2 h2 beta hb
  let u : XPair H := PUnit H 2 (1 : GaugeT H 2) (FlipAt H v) k
  let Kf : XP H → ℝ := fun p => Kernel H 2 beta p.1 p.2
  have hr : (fun p : XP H => k p) =ᵐ[PairMeasure H 2] Kf :=
    periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2_coeFn H 2 h2 beta hb
  have hu := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugePullbackLinearIsometry_coeFn
    H 2 (1 : GaugeT H 2) (FlipAt H v) k
  have hm := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform_measurePreserving
    H 2 (1 : GaugeT H 2) (FlipAt H v)
  have ht := hm.quasiMeasurePreserving.ae_eq hr
  have hsub := Lp.coeFn_sub u k
  filter_upwards [hr,hu,ht,hsub] with p hp hpu hpt hps
  change (u-k) p = Diff H v beta p
  change (u-k) p = u p-k p at hps
  change u p = k (PAction H 2 (1 : GaugeT H 2) (FlipAt H v) p) at hpu
  change k (PAction H 2 (1 : GaugeT H 2) (FlipAt H v) p) =
    Kf (PAction H 2 (1 : GaugeT H 2) (FlipAt H v) p) at hpt
  calc
    _ = u p-k p := hps
    _ = k (PAction H 2 (1 : GaugeT H 2) (FlipAt H v) p)-k p :=
      congrArg (fun z : ℝ => z-k p) hpu
    _ = Kf (PAction H 2 (1 : GaugeT H 2) (FlipAt H v) p)-Kf p := by
      rw [hpt,hp]
    _ = Diff H v beta p := by
      change Kernel H 2 beta (GT H 2 (1 : GaugeT H 2) p.1) (GT H 2 (FlipAt H v) p.2) -
        Kernel H 2 beta p.1 p.2 =
          Kernel H 2 beta p.1 (GT H 2 (FlipAt H v) p.2)-Kernel H 2 beta p.1 p.2
      rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_one]

theorem p4Q2PZ37ATH_difference_norm_integral (H : ℕ) (v : Vtx H) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖p4Q2PZ37ATH_pairSub H
      (PUnit H 2 (1 : GaugeT H 2) (FlipAt H v) (Raw H 2 h2 beta hb))
      (Raw H 2 h2 beta hb)‖^2 =
        ∫ p : XP H, (Diff H v beta p)^2 ∂(PairMeasure H 2) := by
  exact p4Q2PZ37ATH_norm_integral_aux (PairMeasure H 2) _ (Diff H v beta)
    (p4Q2PZ37ATH_difference_ae H v beta hb)

theorem p4Q2PZ37ATH_black_exists (H : ℕ) : ∃ v : Vtx H, Color H v = 0 := by
  have hc : 0 < (CS H 0).card := by
    rw [p4Q2PZ37AST_black_card]
    positivity
  obtain ⟨v,hv⟩ := Finset.card_pos.mp hc
  exact ⟨v,(p4Q2PZ37AST_color_mem H 0 v).mp hv⟩

theorem p4Q2PZ37ATH_local_lower (H : ℕ) (v : Vtx H) (hv : Color H v = 0)
    (beta : ℝ) (hb : 0 ≤ beta) :
    4*Coeff beta*‖Raw H 2 h2 beta hb‖^2 ≤
      ‖p4Q2PZ37ATH_pairSub H
        (PUnit H 2 (1 : GaugeT H 2) (FlipAt H v) (Raw H 2 h2 beta hb))
        (Raw H 2 h2 beta hb)‖^2 := by
  have he : (v,Axis1) ∈ SS H v :=
    (p4Q2PZ37ATG_star_mem H v (v,Axis1)).mpr (Or.inl rfl)
  rw [p4Q2PZ37ATH_raw_norm_integral,p4Q2PZ37ATH_difference_norm_integral]
  exact p4Q2PZ37ATH_global_difference_lower H v hv beta hb (v,Axis1) he

theorem p4Q2PZ37ATH_raw_residual_lower (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    Coeff beta*‖Raw H 2 h2 beta hb‖^2 ≤ ‖Rem H (Raw H 2 h2 beta hb)‖^2 := by
  obtain ⟨v,hv⟩ := p4Q2PZ37ATH_black_exists H
  have h := p4Q2PZ37ATH_local_lower H v hv beta hb
  have hd := p4Q2PZ37ATG_local_defect_sq H v hv (Raw H 2 h2 beta hb)
  nlinarith only [h,hd]

theorem p4Q2PZ37ATH_raw_contraction (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖AvgL2 H beta hb‖^2 ≤ (1-Coeff beta)*‖Raw H 2 h2 beta hb‖^2 := by
  obtain ⟨v,hv⟩ := p4Q2PZ37ATH_black_exists H
  have h := p4Q2PZ37ATG_descent_of_local_lower H v hv
    (Raw H 2 h2 beta hb) (Coeff beta) (p4Q2PZ37ATH_local_lower H v hv beta hb)
  rw [p4Q2PZ37ATE_descend_raw] at h
  exact h

private theorem p4Q2PZ37ATH_scale_aux
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : E) (k : F) (c t : ℝ) (h : ‖a‖^2 ≤ (1-c)*‖k‖^2) :
    ‖t • a‖^2 ≤ (1-c)*‖t • k‖^2 := by
  rw [norm_smul,norm_smul,mul_pow,mul_pow]
  have hi := mul_le_mul_of_nonneg_left h (sq_nonneg ‖t‖)
  nlinarith only [hi]

theorem p4Q2PZ37ATH_normalized_contraction (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖NA H beta hb‖^2 ≤ (1-Coeff beta)*‖NK H beta hb‖^2 := by
  exact @p4Q2PZ37ATH_scale_aux (FPair H) (XPair H)
    inferInstance inferInstance inferInstance inferInstance
    (AvgL2 H beta hb) (Raw H 2 h2 beta hb) (Coeff beta) (‖T H 2 h2 beta hb‖⁻¹)
    (p4Q2PZ37ATH_raw_contraction H beta hb)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_split_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_split_update
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_update_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_weight_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_score_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_weightedScore
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_weightedScore_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_weighted_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_weighted_global
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_difference_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_coefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_coefficient_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_pointwise_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_global_difference_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_raw_norm_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_difference_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_difference_norm_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_black_exists
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_local_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_raw_residual_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_raw_contraction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATH_normalized_contraction
