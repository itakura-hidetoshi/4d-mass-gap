import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalRetainedGramKernelV5_PZ37ASV
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! ASW R2A: exact independent retained Gram-kernel pairs with safe remote spectators, disjoint union with other single-link pairs. No uniform spectral budget or mass gap asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASW_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASW_two_pos

local instance p4Q2PZ37ASW_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASW_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASW_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASW_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASW_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASW_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASW_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASW_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASW_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASW_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ASW_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ASW_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance






local notation "Dir" => PeriodicHypercubicEvenSpatialDirection
local notation "F" => ZMod 2
local notation "Side" => PeriodicHypercubicEvenSideLength
local notation "Keep" => p4Q2PZ37ASS_kept
local notation "Sq" => p4Q2PZ37ASO_squareIndex
local notation "Z" => p4Q2PZ37ASO_zeroIndex
local notation "Tot" => p4Q2PZ37ASM_total
local notation "Axis1" => p4Q2PZ37ASS_axisOne
local notation "Slot" => Bool × Dir


local notation "Deg" => p4Q2PZ37ASJ_degree
local notation "Mlt" => p4Q2PZ37ASL_localMultiplicity
local notation "Star" => p4Q2PZ37AST_star
local notation "Color" => p4Q2PZ37AST_color
local notation "CS" => p4Q2PZ37AST_colorSet
local notation "Back" => p4Q2PZ37AST_back
local notation "NP" => p4Q2PZ37ASL_pattern
local notation "Closed" => p4Q2PZ37ASB_closedPatterns
local notation "Inc" => p4Q2PZ37ASA_incidence
local notation "Bd" => p4Q2PZ37ASB_boundary



open Matrix

local notation "ES" => p4Q2PZ37ASR_evenSet
local notation "Safe" => p4Q2PZ37ASU_safe
local notation "Gamma" => p4Q2PZ37ASV_gamma
local notation "Ev" => p4Q2PZ37ASR_eval
local notation "B" => p4Q2PZ37ASR_raw
local notation "Proj" => p4Q2PZ37ASH_rightProjected
local notation "P" => p4Q2PZ37ASN_project
local notation "Fam" => p4Q2PZ37ASV_family
local notation "Gram" => p4Q2PZ37ASV_gram
local notation "Syn" => p4Q2PZ37ASV_synthesis
local notation "UnitC" => p4Q2PZ37ASV_unit

theorem p4Q2PZ37ASW_safe_spec (m : ℕ) (hm : 2 ≤ m) (x : ↥(Safe m hm)) :
    x.val ≠ Sq m hm 1 ∧ x.val ∈ ES m := by
  classical
  have h := x.property
  unfold p4Q2PZ37ASU_safe at h
  exact Finset.mem_erase.mp h

def p4Q2PZ37ASW_liftSafe (m : ℕ) (hm : 2 ≤ m) (x : ↥(Safe m hm)) : ↥(ES m) :=
  ⟨x.val,(p4Q2PZ37ASW_safe_spec m hm x).2⟩

local notation "LS" => p4Q2PZ37ASW_liftSafe

theorem p4Q2PZ37ASW_liftSafe_inj (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (LS m hm) := by
  intro x y h
  apply Subtype.ext
  have he : (LS m hm x).val = (LS m hm y).val :=
    congrArg (fun z : ↥(ES m) => z.val) h
  exact he

/-- Literal ASR normal indices with all remote spectators safe for ASS. -/
def p4Q2PZ37ASW_index (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → ↥(Safe m hm)) (q : Fin 3) : Link H → NIdx m :=
  p4Q2PZ37ASR_index H m hm a S (fun e => LS m hm (u e)) q

local notation "I" => p4Q2PZ37ASW_index

theorem p4Q2PZ37ASW_index_anchor (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → ↥(Safe m hm)) (q : Fin 3) :
    I H m hm a S u q a = Sq m hm q :=
  p4Q2PZ37ASR_index_anchor H m hm a S (fun e => LS m hm (u e)) q

theorem p4Q2PZ37ASW_index_kept (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → ↥(Safe m hm)) (q : Fin 3)
    (hq : Sq m hm q ≠ Sq m hm 1) : I H m hm a S u q ∈ Keep H m hm := by
  apply (p4Q2PZ37ASS_kept_mem H m hm _).mpr
  refine ⟨p4Q2PZ37ASR_index_mem H m hm a S (fun e => LS m hm (u e)) q,?_⟩
  intro e he
  have hh := he.1
  change I H m hm a S u q e = Sq m hm 1 at hh
  unfold p4Q2PZ37ASW_index p4Q2PZ37ASR_index at hh
  by_cases ha : e = a
  · rw [if_pos ha] at hh
    exact hq hh
  · rw [if_neg ha] at hh
    by_cases hs : e ∈ S
    · rw [dif_pos hs] at hh
      exact (p4Q2PZ37ASW_safe_spec m hm (u ⟨e,hs⟩)).1 hh
    · rw [dif_neg hs] at hh
      exact p4Q2PZ37ASS_square_nonconstant m hm 1 hh.symm

theorem p4Q2PZ37ASW_index_inj (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) (q : Fin 3) :
    Function.Injective (fun u : ↥S → ↥(Safe m hm) => I H m hm a S u q) := by
  intro u v h
  have he : (fun e : ↥S => LS m hm (u e)) = (fun e : ↥S => LS m hm (v e)) :=
    p4Q2PZ37ASR_index_injective H m hm a S hS q h
  funext e
  exact p4Q2PZ37ASW_liftSafe_inj m hm (congrFun he e)

def p4Q2PZ37ASW_idx0 (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → ↥(Safe m hm)) : ↥(Keep H m hm) :=
  ⟨I H m hm a S u 0,p4Q2PZ37ASW_index_kept H m hm a S u 0
    (p4Q2PZ37ASR_square_ne m hm)⟩

def p4Q2PZ37ASW_idx2 (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → ↥(Safe m hm)) : ↥(Keep H m hm) :=
  ⟨I H m hm a S u 2,p4Q2PZ37ASW_index_kept H m hm a S u 2
    (p4Q2PZ37ASV_square_two_ne_one m hm)⟩

local notation "I0" => p4Q2PZ37ASW_idx0
local notation "I2" => p4Q2PZ37ASW_idx2

theorem p4Q2PZ37ASW_idx0_inj (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    Function.Injective (I0 H m hm a S) := by
  intro u v h
  exact p4Q2PZ37ASW_index_inj H m hm a S hS 0 (congrArg Subtype.val h)

theorem p4Q2PZ37ASW_idx0_ne_idx2 (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u v : ↥S → ↥(Safe m hm)) :
    I0 H m hm a S u ≠ I2 H m hm a S v := by
  intro h
  have he : I H m hm a S u 0 = I H m hm a S v 2 := congrArg Subtype.val h
  have ha : I H m hm a S u 0 a = I H m hm a S v 2 a := congrFun he a
  rw [p4Q2PZ37ASW_index_anchor,p4Q2PZ37ASW_index_anchor] at ha
  exact p4Q2PZ37ASV_square_zero_ne_two m hm ha

theorem p4Q2PZ37ASW_remote_fixed (H : ℕ) (a e : Link H)
    (he : p4Q2PZ37ASQ_remote H a e) (A : Cfg H 2) :
    GT H 2 (Gamma H a) A e = A e := by
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply]
  rcases he with ⟨hs,ht⟩
  simp [p4Q2PZ37ASV_gamma,hs,ht]

theorem p4Q2PZ37ASW_weighted_swap (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → ↥(Safe m hm)) (A : Cfg H 2) :
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 0))
      (GT H 2 (Gamma H a) A) =
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 2)) A := by
  rw [p4Q2PZ37ASR_weighted,p4Q2PZ37ASR_weighted,
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  unfold p4Q2PZ37ASW_index p4Q2PZ37ASR_index
  by_cases he : e = a
  · subst e
    rw [if_pos rfl,if_pos rfl,p4Q2PZ37ASR_eval_square,p4Q2PZ37ASR_eval_square]
    exact p4Q2PZ37ASV_square_swap H a A
  · rw [if_neg he,if_neg he]
    by_cases hs : e ∈ S
    · rw [dif_pos hs,p4Q2PZ37ASW_remote_fixed H a e (hS e hs) A]
    · rw [dif_neg hs,p4Q2PZ37ASR_eval_zero,p4Q2PZ37ASR_eval_zero]

theorem p4Q2PZ37ASW_pull_swap (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → ↥(Safe m hm)) :
    Pull H 2 (Gamma H a) (B H beta m (I H m hm a S u 0)) =
      B H beta m (I H m hm a S u 2) := by
  let gamma := Gamma H a
  have hp := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 gamma
  have h0 := p4Q2PZ37ASR_raw_ae H beta m (I H m hm a S u 0)
  have h1 := p4Q2PZ37ASR_raw_ae H beta m (I H m hm a S u 2)
  have hpb : (fun A => Pull H 2 gamma (B H beta m (I H m hm a S u 0)) A) =ᵐ[Mu H 2]
      (fun A => B H beta m (I H m hm a S u 0) (GT H 2 gamma A)) :=
    Lp.coeFn_compMeasurePreserving _ hp
  have hcomp := hp.quasiMeasurePreserving.ae_eq h0
  apply Lp.ext
  filter_upwards [hpb,hcomp,h1] with A ha hb hc
  calc
    _ = B H beta m (I H m hm a S u 0) (GT H 2 gamma A) := ha
    _ = p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 0))
          (GT H 2 gamma A) := hb
    _ = p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 2)) A :=
      p4Q2PZ37ASW_weighted_swap H beta m hm a S hS u A
    _ = _ := hc.symm

theorem p4Q2PZ37ASW_family_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) (S : Finset (Link H))
    (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) (u : ↥S → ↥(Safe m hm)) :
    Fam H beta hb m hm (I0 H m hm a S u) =
      Fam H beta hb m hm (I2 H m hm a S u) := by
  change Proj H beta hb m (Lift H m (I H m hm a S u 0)) =
    Proj H beta hb m (Lift H m (I H m hm a S u 2))
  rw [← p4Q2PZ37ASN_project_right,← p4Q2PZ37ASN_project_right]
  change P H beta hb (B H beta m (I H m hm a S u 0)) =
    P H beta hb (B H beta m (I H m hm a S u 2))
  rw [← p4Q2PZ37ASW_pull_swap H beta m hm a S hS u,p4Q2PZ37ASN_project_gauge]

/-- The zero-spectator pair already occurs in ASV; do not count it twice. -/
def p4Q2PZ37ASW_safeZero (m : ℕ) (hm : 2 ≤ m) : ↥(Safe m hm) := by
  classical
  refine ⟨Z m,?_⟩
  unfold p4Q2PZ37ASU_safe
  apply Finset.mem_erase.mpr
  refine ⟨(p4Q2PZ37ASS_square_nonconstant m hm 1).symm,?_⟩
  unfold p4Q2PZ37ASR_evenSet
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩

theorem p4Q2PZ37ASW_index_const (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (q : Fin 3) :
    I H m hm a S (fun _ => p4Q2PZ37ASW_safeZero m hm) q =
      p4Q2PZ37ASO_index H m hm a q := by
  funext e
  unfold p4Q2PZ37ASW_index p4Q2PZ37ASR_index p4Q2PZ37ASO_index
  by_cases he : e = a
  · rw [if_pos he,if_pos he]
  · rw [if_neg he,if_neg he]
    by_cases hs : e ∈ S
    · rw [dif_pos hs]
      rfl
    · rw [dif_neg hs]

theorem p4Q2PZ37ASW_idx0_const (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) :
    I0 H m hm a S (fun _ => p4Q2PZ37ASW_safeZero m hm) =
      p4Q2PZ37ASV_idx0 H m hm a :=
  Subtype.ext (p4Q2PZ37ASW_index_const H m hm a S 0)

theorem p4Q2PZ37ASW_idx2_const (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) :
    I2 H m hm a S (fun _ => p4Q2PZ37ASW_safeZero m hm) =
      p4Q2PZ37ASV_idx2 H m hm a :=
  Subtype.ext (p4Q2PZ37ASW_index_const H m hm a S 2)

/-- Every spectator-family index is separated from each singleton at a
different link by evaluating the original normal index at the anchor. -/
theorem p4Q2PZ37ASW_not_single (H m : ℕ) (hm : 2 ≤ m)
    (a b : Link H) (hb : b ≠ a) (S : Finset (Link H))
    (u : ↥S → ↥(Safe m hm)) (q r : Fin 3) :
    I H m hm a S u q ≠ p4Q2PZ37ASO_index H m hm b r := by
  intro h
  have he : I H m hm a S u q a = p4Q2PZ37ASO_index H m hm b r a := congrFun h a
  have hz : p4Q2PZ37ASO_index H m hm b r a = Z m := by
    unfold p4Q2PZ37ASO_index
    exact if_neg (Ne.symm hb)
  rw [p4Q2PZ37ASW_index_anchor,hz] at he
  exact p4Q2PZ37ASS_square_nonconstant m hm q he

def p4Q2PZ37ASW_otherLinks (H : ℕ) (a : Link H) : Finset (Link H) := by
  classical
  exact Finset.univ.erase a

local notation "Other" => p4Q2PZ37ASW_otherLinks

theorem p4Q2PZ37ASW_other_ne (H : ℕ) (a : Link H) (b : ↥(Other H a)) :
    b.val ≠ a := by
  classical
  have h := b.property
  unfold p4Q2PZ37ASW_otherLinks at h
  exact (Finset.mem_erase.mp h).1

abbrev p4Q2PZ37ASW_labels (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) :=
  (↥S → ↥(Safe m hm)) ⊕ ↥(Other H a)

local notation "Labels" => p4Q2PZ37ASW_labels

def p4Q2PZ37ASW_pos (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) : Labels H m hm a S → ↥(Keep H m hm) :=
  Sum.elim (I0 H m hm a S) (fun b => p4Q2PZ37ASV_idx0 H m hm b.val)

def p4Q2PZ37ASW_neg (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) : Labels H m hm a S → ↥(Keep H m hm) :=
  Sum.elim (I2 H m hm a S) (fun b => p4Q2PZ37ASV_idx2 H m hm b.val)

local notation "PosI" => p4Q2PZ37ASW_pos
local notation "NegI" => p4Q2PZ37ASW_neg

theorem p4Q2PZ37ASW_pos_inj (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    Function.Injective (PosI H m hm a S) := by
  rintro (u|b) (v|c) h
  · exact congrArg Sum.inl (p4Q2PZ37ASW_idx0_inj H m hm a S hS h)
  · have he : I H m hm a S u 0 = p4Q2PZ37ASO_index H m hm c.val 0 :=
      congrArg Subtype.val h
    exact False.elim (p4Q2PZ37ASW_not_single H m hm a c.val
      (p4Q2PZ37ASW_other_ne H a c) S u 0 0 he)
  · have he : I H m hm a S v 0 = p4Q2PZ37ASO_index H m hm b.val 0 :=
      congrArg Subtype.val h.symm
    exact False.elim (p4Q2PZ37ASW_not_single H m hm a b.val
      (p4Q2PZ37ASW_other_ne H a b) S v 0 0 he)
  · have he : b.val = c.val := p4Q2PZ37ASV_idx0_inj H m hm h
    exact congrArg Sum.inr (Subtype.ext he)

theorem p4Q2PZ37ASW_pos_ne_neg (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (x y : Labels H m hm a S) :
    PosI H m hm a S x ≠ NegI H m hm a S y := by
  rintro h
  cases x with
  | inl u =>
    cases y with
    | inl v => exact p4Q2PZ37ASW_idx0_ne_idx2 H m hm a S u v h
    | inr c =>
      have he : I H m hm a S u 0 = p4Q2PZ37ASO_index H m hm c.val 2 :=
        congrArg Subtype.val h
      exact p4Q2PZ37ASW_not_single H m hm a c.val (p4Q2PZ37ASW_other_ne H a c) S u 0 2 he
  | inr b =>
    cases y with
    | inl v =>
      have he : I H m hm a S v 2 = p4Q2PZ37ASO_index H m hm b.val 0 :=
        congrArg Subtype.val h.symm
      exact p4Q2PZ37ASW_not_single H m hm a b.val (p4Q2PZ37ASW_other_ne H a b) S v 2 0 he
    | inr c => exact p4Q2PZ37ASV_idx0_ne_idx2 H m hm b.val c.val h

theorem p4Q2PZ37ASW_pair_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) (S : Finset (Link H))
    (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) (x : Labels H m hm a S) :
    Fam H beta hb m hm (PosI H m hm a S x) =
      Fam H beta hb m hm (NegI H m hm a S x) := by
  cases x with
  | inl u => exact p4Q2PZ37ASW_family_eq H beta hb m hm a S hS u
  | inr b => exact p4Q2PZ37ASV_family_eq H beta hb m hm b.val

/-- General independent coefficient relations for any injective positive
labels disjoint from every negative label. Negative labels need not be
injective; the positive coordinates recover every coefficient exactly. -/
def p4Q2PZ37ASW_relation {T J : Type*} (f g : T → J) (t : T) : J → ℝ :=
  UnitC (f t) - UnitC (g t)

local notation "Rel" => p4Q2PZ37ASW_relation

theorem p4Q2PZ37ASW_relation_eval {T J : Type*} (f g : T → J)
    (hf : Function.Injective f) (hfg : ∀ u v, f u ≠ g v) (a b : T) :
    Rel f g a (f b) = UnitC a b := by
  classical
  change UnitC (f a) (f b) - UnitC (g a) (f b) = UnitC a b
  unfold p4Q2PZ37ASV_unit
  rw [if_neg (hfg b a),sub_zero]
  by_cases h : b = a
  · subst b
    rw [if_pos rfl,if_pos rfl]
  · have hi : f b ≠ f a := fun he => h (hf he)
    rw [if_neg hi,if_neg h]

theorem p4Q2PZ37ASW_synthesis_eval {T J : Type*} [Fintype T] (f g : T → J)
    (hf : Function.Injective f) (hfg : ∀ u v, f u ≠ g v) (c : T → ℝ) (a : T) :
    Syn (Rel f g) c (f a) = c a := by
  classical
  change (∑ e : T, c e • Rel f g e) (f a) = c a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    p4Q2PZ37ASW_relation_eval f g hf hfg]
  rw [Finset.sum_eq_single a]
  · simp [p4Q2PZ37ASV_unit]
  · intro b _ hb
    have hn : a ≠ b := Ne.symm hb
    simp [p4Q2PZ37ASV_unit,hn]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

theorem p4Q2PZ37ASW_synthesis_inj {T J : Type*} [Fintype T] (f g : T → J)
    (hf : Function.Injective f) (hfg : ∀ u v, f u ≠ g v) :
    Function.Injective (Syn (Rel f g)) := by
  intro c d h
  funext a
  have he := congrFun h (f a)
  rw [p4Q2PZ37ASW_synthesis_eval f g hf hfg,
    p4Q2PZ37ASW_synthesis_eval f g hf hfg] at he
  exact he

theorem p4Q2PZ37ASW_relation_kernel {T J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : J → E) (f g : T → J)
    (he : ∀ t, v (f t) = v (g t)) (t : T) :
    Rel f g t ∈ LinearMap.ker (Gram v).mulVecLin := by
  rw [p4Q2PZ37ASV_gram_ker,LinearMap.mem_ker]
  unfold p4Q2PZ37ASW_relation
  rw [map_sub,p4Q2PZ37ASV_synthesis_unit,p4Q2PZ37ASV_synthesis_unit,he,sub_self]

theorem p4Q2PZ37ASW_pair_nullity {T J E : Type*} [Fintype T] [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : J → E) (f g : T → J)
    (hf : Function.Injective f) (hfg : ∀ u w, f u ≠ g w)
    (he : ∀ t, v (f t) = v (g t)) :
    Fintype.card T ≤ Module.finrank ℝ (LinearMap.ker (Gram v).mulVecLin) := by
  classical
  have hle : LinearMap.range (Syn (Rel f g)) ≤ LinearMap.ker (Gram v).mulVecLin := by
    rw [p4Q2PZ37ASV_synthesis_range]
    apply Submodule.span_le.mpr
    rintro x ⟨t,rfl⟩
    exact p4Q2PZ37ASW_relation_kernel v f g he t
  have h := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj (p4Q2PZ37ASW_synthesis_inj f g hf hfg),
    Module.finrank_pi] at h
  exact h

theorem p4Q2PZ37ASW_labels_card (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) :
    Fintype.card (Labels H m hm a S) =
      (Mlt m 0-1)^S.card+(24*(H+1)^3-1) := by
  classical
  unfold p4Q2PZ37ASW_labels
  rw [Fintype.card_sum,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    p4Q2PZ37ASU_safe_card]
  unfold p4Q2PZ37ASW_otherLinks
  rw [Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ,
    Fintype.card_eq_nat_card,p4Q2PZ37ASD_link_card]

theorem p4Q2PZ37ASW_nullity_ge (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) (S : Finset (Link H))
    (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    (Mlt m 0-1)^S.card+(24*(H+1)^3-1) ≤ Module.finrank ℝ
      (LinearMap.ker (Gram (Fam H beta hb m hm)).mulVecLin) := by
  have h := p4Q2PZ37ASW_pair_nullity (Fam H beta hb m hm)
    (PosI H m hm a S) (NegI H m hm a S)
    (p4Q2PZ37ASW_pos_inj H m hm a S hS)
    (p4Q2PZ37ASW_pos_ne_neg H m hm a S)
    (p4Q2PZ37ASW_pair_eq H beta hb m hm a S hS)
  rw [p4Q2PZ37ASW_labels_card H m hm a S] at h
  exact h

def p4Q2PZ37ASW_budget (H m : ℕ) : ℕ :=
  (Mlt m 0-1)^(24*(H+1)^3-6)+(24*(H+1)^3-1)

local notation "Budget" => p4Q2PZ37ASW_budget

theorem p4Q2PZ37ASW_safe_ge_eight (m : ℕ) (hm : 2 ≤ m) :
    8 ≤ Mlt m 0-1 := by
  have h := p4Q2PZ37ASL_local_ge_degree m 2 0 hm (by decide)
  omega

theorem p4Q2PZ37ASW_budget_ge_eight (H m : ℕ) (hm : 2 ≤ m) :
    8^(24*(H+1)^3-6)+(24*(H+1)^3-1) ≤ Budget H m :=
  Nat.add_le_add (Nat.pow_le_pow_left (p4Q2PZ37ASW_safe_ge_eight m hm) _) le_rfl

theorem p4Q2PZ37ASW_nullity_numeric (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Budget H m ≤ Module.finrank ℝ
      (LinearMap.ker (Gram (Fam H beta hb m hm)).mulVecLin) := by
  let v : Vtx H := ⟨fun _ => 0,by simp [periodicHypercubicEvenOnPrimaryReflectionPlane]⟩
  let a : Link H := (v,⟨1,by decide⟩)
  have h := p4Q2PZ37ASW_nullity_ge H beta hb m hm a
    (p4Q2PZ37ASQ_remoteSet H a) (p4Q2PZ37ASQ_remote_spec H a)
  have hc := p4Q2PZ37ASQ_remote_card H a
  have hbase : 0 < Mlt m 0-1 := lt_of_lt_of_le (by decide : 0 < (8:ℕ))
    (p4Q2PZ37ASW_safe_ge_eight m hm)
  exact (Nat.add_le_add (Nat.pow_le_pow_right hbase hc) le_rfl).trans h

theorem p4Q2PZ37ASW_rank_discount (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m)+Budget H m ≤ (Keep H m hm).card := by
  have h := p4Q2PZ37ASV_physical_nullity H beta hb m hm
  have hd := p4Q2PZ37ASW_nullity_numeric H beta hb m hm
  omega

theorem p4Q2PZ37ASW_rank_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) ≤
      (p4Q2PZ37ASU_E6 m-3)^(4*(H+1)^3)-Budget H m := by
  have h := (p4Q2PZ37ASW_rank_discount H beta hb m hm).trans
    (p4Q2PZ37ASU_kept_card_le H m hm)
  omega

theorem p4Q2PZ37ASW_count_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r ≤
      ((((p4Q2PZ37ASU_E6 m-3)^(4*(H+1)^3)-Budget H m : ℕ)) : ℝ≥0∞) := by
  have h := p4Q2PZ37ASW_rank_le H beta hb m hm
  exact (p4Q2PZ37ASH_count_le_span H beta hb basis rho he m r hr hc).trans (by exact_mod_cast h)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_safe_spec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_liftSafe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_liftSafe_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_index_anchor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_index_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_index_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_idx0
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_idx2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_idx0_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_idx0_ne_idx2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_remote_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_weighted_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_pull_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_family_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_safeZero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_index_const
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_idx0_const
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_idx2_const
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_not_single
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_otherLinks
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_other_ne
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_labels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_neg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_pos_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_pos_ne_neg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_pair_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_relation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_relation_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_synthesis_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_synthesis_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_relation_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_pair_nullity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_labels_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_nullity_ge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_safe_ge_eight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_budget_ge_eight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_nullity_numeric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_rank_discount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_rank_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASW_count_le
