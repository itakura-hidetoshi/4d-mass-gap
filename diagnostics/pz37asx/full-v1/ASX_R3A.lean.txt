import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalRemoteGramKernelV5_PZ37ASW
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! ASX R1A: global second quaternion rewrite preserving ASS, exact Gram nullity accounting, six forbidden even local tuples and simultaneous multi-anchor deletion. No uniform spectral bound or mass gap asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASX_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASX_two_pos

local instance p4Q2PZ37ASX_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASX_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASX_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASX_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASX_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASX_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASX_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASX_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASX_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASX_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ASX_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ASX_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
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


local notation "Rep" => p4Q2PZ37ASS_replace
local notation "OldEligible" => p4Q2PZ37ASS_eligible

/-- Second rewrite: the third-coordinate square at an isolated source. -/
def p4Q2PZ37ASX_eligible (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (k : Link H → NIdx m) : Prop :=
  k a = Sq m hm 2 ∧ ∀ e, e ≠ a → ¬ p4Q2PZ37ASQ_remote H a e → k e = Z m

local notation "Eligible" => p4Q2PZ37ASX_eligible

theorem p4Q2PZ37ASX_pattern_eq (H m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) (hk : Eligible H m hm a k) :
    NP H m (Rep H m hm a k) = NP H m k := by
  funext e
  change (Deg (Rep H m hm a k e) : F) = (Deg (k e) : F)
  by_cases he : e = a
  · subst e
    rw [p4Q2PZ37ASS_replace_self,hk.1]
    rfl
  · rw [p4Q2PZ37ASS_replace_other H m hm a e k he]

theorem p4Q2PZ37ASX_replace_mem (H m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) (hk : Eligible H m hm a k)
    (hs : k ∈ NS H m) : Rep H m hm a k ∈ NS H m := by
  apply (p4Q2PZ37ASL_mem H m _).2
  rw [p4Q2PZ37ASX_pattern_eq H m hm a k hk]
  exact (p4Q2PZ37ASL_mem H m k).1 hs

theorem p4Q2PZ37ASX_replaced_not_eligible (H m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) :
    ¬ Eligible H m hm a (Rep H m hm a k) := by
  intro h
  have he := h.1
  rw [p4Q2PZ37ASS_replace_self] at he
  exact p4Q2PZ37ASV_square_zero_ne_two m hm he

theorem p4Q2PZ37ASX_eligible_back (H m : ℕ) (hm : 2 ≤ m)
    (a b : Link H) (k : Link H → NIdx m)
    (hb : Eligible H m hm b (Rep H m hm a k)) : Eligible H m hm b k := by
  have hba : b ≠ a := by
    intro h
    subst b
    exact p4Q2PZ37ASX_replaced_not_eligible H m hm a k hb
  constructor
  · have h := hb.1
    rwa [p4Q2PZ37ASS_replace_other H m hm a b k hba] at h
  · intro e heb her
    have h := hb.2 e heb her
    by_cases hea : e = a
    · subst e
      rw [p4Q2PZ37ASS_replace_self] at h
      exact False.elim (p4Q2PZ37ASS_square_nonconstant m hm 0 h)
    · rwa [p4Q2PZ37ASS_replace_other H m hm a e k hea] at h

/-- Replacing a third-coordinate square cannot reintroduce an old ASS
redex. The existing ASS eligible-back theorem holds for every k. -/
theorem p4Q2PZ37ASX_replace_kept (H m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) (hk : Eligible H m hm a k)
    (hs : k ∈ Keep H m hm) : Rep H m hm a k ∈ Keep H m hm := by
  have h := (p4Q2PZ37ASS_kept_mem H m hm k).mp hs
  apply (p4Q2PZ37ASS_kept_mem H m hm _).mpr
  refine ⟨p4Q2PZ37ASX_replace_mem H m hm a k hk h.1,?_⟩
  intro b hb
  exact h.2 b (p4Q2PZ37ASS_eligible_back H m hm a b k hb)

theorem p4Q2PZ37ASX_weighted_replace (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) (hk : Eligible H m hm a k) (A : Cfg H 2) :
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (Rep H m hm a k))
      (GT H 2 (p4Q2PZ37ASV_gamma H a) A) =
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m k) A := by
  rw [p4Q2PZ37ASR_weighted,p4Q2PZ37ASR_weighted,
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e = a
  · subst e
    rw [p4Q2PZ37ASS_replace_self,hk.1,p4Q2PZ37ASR_eval_square,p4Q2PZ37ASR_eval_square]
    exact p4Q2PZ37ASV_square_swap H a A
  · rw [p4Q2PZ37ASS_replace_other H m hm a e k he]
    by_cases hr : p4Q2PZ37ASQ_remote H a e
    · rw [p4Q2PZ37ASW_remote_fixed H a e hr A]
    · rw [hk.2 e he hr,p4Q2PZ37ASR_eval_zero,p4Q2PZ37ASR_eval_zero]

theorem p4Q2PZ37ASX_pull_replace (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) (hk : Eligible H m hm a k) :
    Pull H 2 (p4Q2PZ37ASV_gamma H a) (B H beta m (Rep H m hm a k)) = B H beta m k := by
  let gamma := p4Q2PZ37ASV_gamma H a
  have hp := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 gamma
  have h0 := p4Q2PZ37ASR_raw_ae H beta m (Rep H m hm a k)
  have h1 := p4Q2PZ37ASR_raw_ae H beta m k
  have hpb : (fun A => Pull H 2 gamma (B H beta m (Rep H m hm a k)) A) =ᵐ[Mu H 2]
      (fun A => B H beta m (Rep H m hm a k) (GT H 2 gamma A)) :=
    Lp.coeFn_compMeasurePreserving _ hp
  have hcomp := hp.quasiMeasurePreserving.ae_eq h0
  apply Lp.ext
  filter_upwards [hpb,hcomp,h1] with A ha hb hc
  calc
    _ = B H beta m (Rep H m hm a k) (GT H 2 gamma A) := ha
    _ = p4Q2PZ37ASA_weightedRight H beta m (Lift H m (Rep H m hm a k))
          (GT H 2 gamma A) := hb
    _ = p4Q2PZ37ASA_weightedRight H beta m (Lift H m k) A :=
      p4Q2PZ37ASX_weighted_replace H beta m hm a k hk A
    _ = _ := hc.symm

theorem p4Q2PZ37ASX_project_replace (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) (k : Link H → NIdx m)
    (hk : Eligible H m hm a k) :
    Proj H beta hb m (Lift H m (Rep H m hm a k)) =
      Proj H beta hb m (Lift H m k) := by
  calc
    _ = P H beta hb (B H beta m (Rep H m hm a k)) :=
      (p4Q2PZ37ASN_project_right H beta hb m (Lift H m (Rep H m hm a k))).symm
    _ = P H beta hb (Pull H 2 (p4Q2PZ37ASV_gamma H a) (B H beta m (Rep H m hm a k))) :=
      (p4Q2PZ37ASN_project_gauge H beta hb (p4Q2PZ37ASV_gamma H a) _).symm
    _ = P H beta hb (B H beta m k) :=
      congrArg (P H beta hb) (p4Q2PZ37ASX_pull_replace H beta m hm a k hk)
    _ = _ := p4Q2PZ37ASN_project_right H beta hb m (Lift H m k)


/-- Normalize every requested anchor inside the already retained ASS set.
Previously processed anchors stay irreducible. -/
theorem p4Q2PZ37ASX_normalize_exists (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (A : Finset (Link H)) :
    ∀ k : Link H → NIdx m, k ∈ Keep H m hm →
      ∃ k' : Link H → NIdx m, k' ∈ Keep H m hm ∧
        Proj H beta hb m (Lift H m k') = Proj H beta hb m (Lift H m k) ∧
        ∀ a ∈ A, ¬ Eligible H m hm a k' := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    intro k hk
    refine ⟨k,hk,rfl,?_⟩
    simp
  | @insert a A ha ih =>
    intro k hk
    obtain ⟨k',hk',he,hA⟩ := ih k hk
    by_cases hd : Eligible H m hm a k'
    · refine ⟨Rep H m hm a k',p4Q2PZ37ASX_replace_kept H m hm a k' hd hk',?_,?_⟩
      · exact (p4Q2PZ37ASX_project_replace H beta hb m hm a k' hd).trans he
      · intro b hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · subst b
          exact p4Q2PZ37ASX_replaced_not_eligible H m hm a k'
        · intro hh
          exact hA b h (p4Q2PZ37ASX_eligible_back H m hm a b k' hh)
    · refine ⟨k',hk',he,?_⟩
      intro b hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · subst b
        exact hd
      · exact hA b h

def p4Q2PZ37ASX_kept (H m : ℕ) (hm : 2 ≤ m) : Finset (Link H → NIdx m) := by
  classical
  exact (Keep H m hm).filter (fun k => ∀ a : Link H, ¬ Eligible H m hm a k)

local notation "Keep2" => p4Q2PZ37ASX_kept

theorem p4Q2PZ37ASX_kept_mem (H m : ℕ) (hm : 2 ≤ m) (k : Link H → NIdx m) :
    k ∈ Keep2 H m hm ↔ k ∈ Keep H m hm ∧ ∀ a : Link H, ¬ Eligible H m hm a k := by
  classical
  unfold p4Q2PZ37ASX_kept
  exact Finset.mem_filter

theorem p4Q2PZ37ASX_kept_subset (H m : ℕ) (hm : 2 ≤ m) :
    Keep2 H m hm ⊆ Keep H m hm := by
  intro k hk
  exact ((p4Q2PZ37ASX_kept_mem H m hm k).mp hk).1

def p4Q2PZ37ASX_family (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) : ↥(Keep2 H m hm) → ↥(K H 2 h2 beta hb) :=
  fun k => Proj H beta hb m (Lift H m k.val)

local notation "Fam2" => p4Q2PZ37ASX_family

theorem p4Q2PZ37ASX_span_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Submodule.span ℝ (Set.range (Fam2 H beta hb m hm)) = V H beta hb m := by
  classical
  rw [p4Q2PZ37ASS_span_eq_kept H beta hb m hm]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨k,rfl⟩
    exact Submodule.subset_span ⟨⟨k.val,p4Q2PZ37ASX_kept_subset H m hm k.property⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro y ⟨k,rfl⟩
    obtain ⟨k',hk',he,hA⟩ := p4Q2PZ37ASX_normalize_exists H beta hb m hm
      (Finset.univ : Finset (Link H)) k.val k.property
    have hkeep := (p4Q2PZ37ASX_kept_mem H m hm k').mpr
      ⟨hk',fun a => hA a (Finset.mem_univ a)⟩
    exact Submodule.subset_span ⟨⟨k',hkeep⟩,he⟩

theorem p4Q2PZ37ASX_rank_le_kept (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) ≤ (Keep2 H m hm).card := by
  rw [← p4Q2PZ37ASX_span_eq H beta hb m hm]
  simpa only [Fintype.card_coe] using
    (finrank_range_le_card (R := ℝ) (Fam2 H beta hb m hm))

def p4Q2PZ37ASX_deleted (H m : ℕ) (hm : 2 ≤ m) : Finset (Link H → NIdx m) := by
  classical
  exact Keep H m hm \ Keep2 H m hm

local notation "Del" => p4Q2PZ37ASX_deleted

theorem p4Q2PZ37ASX_card_split (H m : ℕ) (hm : 2 ≤ m) :
    (Del H m hm).card+(Keep2 H m hm).card = (Keep H m hm).card := by
  classical
  unfold p4Q2PZ37ASX_deleted
  exact Finset.card_sdiff_add_card_eq_card (p4Q2PZ37ASX_kept_subset H m hm)

theorem p4Q2PZ37ASX_nullity (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) +
      Module.finrank ℝ (LinearMap.ker (Gram (Fam2 H beta hb m hm)).mulVecLin) =
      (Keep2 H m hm).card := by
  have h := p4Q2PZ37ASV_gram_rank_nullity (Fam2 H beta hb m hm)
  rw [p4Q2PZ37ASX_span_eq H beta hb m hm,Fintype.card_coe] at h
  exact h

/-- Exact accounting, not a sum of potentially overlapping lower bounds. -/
theorem p4Q2PZ37ASX_nullity_split (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (LinearMap.ker (Gram (Fam H beta hb m hm)).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (Gram (Fam2 H beta hb m hm)).mulVecLin) +
        (Del H m hm).card := by
  have h1 := p4Q2PZ37ASV_physical_nullity H beta hb m hm
  have h2' := p4Q2PZ37ASX_nullity H beta hb m hm
  have h3 := p4Q2PZ37ASX_card_split H m hm
  omega

theorem p4Q2PZ37ASX_rank_add_deleted (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m)+(Del H m hm).card ≤ (Keep H m hm).card := by
  have h := p4Q2PZ37ASX_rank_le_kept H beta hb m hm
  have hc := p4Q2PZ37ASX_card_split H m hm
  omega

local notation "S6" => p4Q2PZ37ASU_slots
local notation "ET" => p4Q2PZ37ASU_evenTuples
local notation "Pat6" => p4Q2PZ37ASU_pattern
local notation "Tuple" => p4Q2PZ37ASU_tuple

/-- Two kinds of forbidden isolated outgoing square at each of three directions. -/
def p4Q2PZ37ASX_badSlot (m : ℕ) (hm : 2 ≤ m) (q : Fin 3) (d : Dir) :
    Slot → NIdx m :=
  fun s => if s = (true,d) then Sq m hm q else Z m

local notation "BadSlot" => p4Q2PZ37ASX_badSlot

def p4Q2PZ37ASX_bad6 (m : ℕ) (hm : 2 ≤ m) (p : Slot) : Fin 6 → NIdx m :=
  fun j => BadSlot m hm (if p.1 then 2 else 1) p.2 (p4Q2PZ37ASU_slots.symm j)

local notation "Bad6" => p4Q2PZ37ASX_bad6

theorem p4Q2PZ37ASX_bad6_at (m : ℕ) (hm : 2 ≤ m) (p s : Slot) :
    Bad6 m hm p (S6 s) = BadSlot m hm (if p.1 then 2 else 1) p.2 s := by
  unfold p4Q2PZ37ASX_bad6
  rw [Equiv.symm_apply_apply]

theorem p4Q2PZ37ASX_bad_even (m : ℕ) (hm : 2 ≤ m) (p : Slot) :
    Bad6 m hm p ∈ ET m := by
  classical
  have hz : Pat6 m (Bad6 m hm p) = 0 := by
    funext j
    change (Deg (BadSlot m hm (if p.1 then 2 else 1) p.2
      (p4Q2PZ37ASU_slots.symm j)) : F) = 0
    unfold p4Q2PZ37ASX_badSlot
    by_cases h : p4Q2PZ37ASU_slots.symm j = (true,p.2)
    · rw [if_pos h]
      change (2:F) = 0
      decide
    · rw [if_neg h]
      rfl
  unfold p4Q2PZ37ASU_evenTuples
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rw [hz]
  simp [p4Q2PZ37ASU_evenPatterns]

theorem p4Q2PZ37ASX_bad_inj (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (Bad6 m hm) := by
  rintro ⟨b,d⟩ ⟨c,e⟩ h
  have hd : d = e := by
    by_contra hn
    have he := congrFun h (S6 (true,d))
    rw [p4Q2PZ37ASX_bad6_at,p4Q2PZ37ASX_bad6_at] at he
    change BadSlot m hm (if b then 2 else 1) d (true,d) =
      BadSlot m hm (if c then 2 else 1) e (true,d) at he
    have hne : (true,d) ≠ (true,e) := fun ht => hn (congrArg Prod.snd ht)
    unfold p4Q2PZ37ASX_badSlot at he
    rw [if_pos rfl,if_neg hne] at he
    exact p4Q2PZ37ASS_square_nonconstant m hm _ he
  subst e
  have he := congrFun h (S6 (true,d))
  rw [p4Q2PZ37ASX_bad6_at,p4Q2PZ37ASX_bad6_at] at he
  change BadSlot m hm (if b then 2 else 1) d (true,d) =
    BadSlot m hm (if c then 2 else 1) d (true,d) at he
  unfold p4Q2PZ37ASX_badSlot at he
  simp only at he
  cases b <;> cases c
  · rfl
  · exact False.elim (p4Q2PZ37ASV_square_two_ne_one m hm he.symm)
  · exact False.elim (p4Q2PZ37ASV_square_two_ne_one m hm he)
  · rfl

def p4Q2PZ37ASX_badSet (m : ℕ) (hm : 2 ≤ m) : Finset (Fin 6 → NIdx m) := by
  classical
  exact Finset.univ.image (Bad6 m hm)

def p4Q2PZ37ASX_allowed (m : ℕ) (hm : 2 ≤ m) : Finset (Fin 6 → NIdx m) := by
  classical
  exact ET m \ p4Q2PZ37ASX_badSet m hm

local notation "Allowed" => p4Q2PZ37ASX_allowed

theorem p4Q2PZ37ASX_bad_subset (m : ℕ) (hm : 2 ≤ m) :
    p4Q2PZ37ASX_badSet m hm ⊆ ET m := by
  classical
  intro k hk
  unfold p4Q2PZ37ASX_badSet at hk
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hk
  exact p4Q2PZ37ASX_bad_even m hm p

theorem p4Q2PZ37ASX_allowed_card (m : ℕ) (hm : 2 ≤ m) :
    (Allowed m hm).card = p4Q2PZ37ASU_E6 m-6 := by
  classical
  have h : (p4Q2PZ37ASX_badSet m hm).card = 6 := by
    unfold p4Q2PZ37ASX_badSet
    rw [Finset.card_image_of_injective _ (p4Q2PZ37ASX_bad_inj m hm),
      Finset.card_univ,p4Q2PZ37AST_star_card]
  unfold p4Q2PZ37ASX_allowed
  rw [Finset.card_sdiff_of_subset (p4Q2PZ37ASX_bad_subset m hm),
    p4Q2PZ37ASU_even_card,h]

theorem p4Q2PZ37ASX_bad_implies (H m : ℕ) (hm : 2 ≤ m)
    (v : Vtx H) (k : Link H → NIdx m) (q : Fin 3) (d : Dir)
    (he : (fun s : Slot => k (Star H v s)) = BadSlot m hm q d) :
    k (v,d) = Sq m hm q ∧
      ∀ e, e ≠ (v,d) → ¬ p4Q2PZ37ASQ_remote H (v,d) e → k e = Z m := by
  constructor
  · have hs := congrFun he (true,d)
    change k (Star H v (true,d)) = BadSlot m hm q d (true,d) at hs
    rw [p4Q2PZ37AST_star_out,p4Q2PZ37ASX_badSlot,if_pos rfl] at hs
    exact hs
  · intro e hne hr
    have hi : e.1 = v ∨ Shift H e.1 e.2 = v := by
      by_cases h : e.1 = v
      · exact Or.inl h
      · right
        by_contra ht
        exact hr ⟨h,ht⟩
    obtain ⟨s,hs⟩ := p4Q2PZ37AST_incident_slot H v e hi
    have hn : s ≠ (true,d) := by
      intro h
      subst s
      rw [p4Q2PZ37AST_star_out] at hs
      exact hne hs.symm
    have hf := congrFun he s
    change k (Star H v s) = BadSlot m hm q d s at hf
    rw [hs,p4Q2PZ37ASX_badSlot,if_neg hn] at hf
    exact hf

theorem p4Q2PZ37ASX_tuple_allowed (H m : ℕ) (hm : 2 ≤ m) (v : Vtx H)
    (k : ↥(Keep2 H m hm)) : Tuple H m v k.val ∈ Allowed m hm := by
  classical
  have hk := (p4Q2PZ37ASX_kept_mem H m hm k.val).mp k.property
  unfold p4Q2PZ37ASX_allowed
  apply Finset.mem_sdiff.mpr
  refine ⟨p4Q2PZ37ASU_tuple_even H m hm v ⟨k.val,hk.1⟩,?_⟩
  intro h
  unfold p4Q2PZ37ASX_badSet at h
  obtain ⟨⟨b,d⟩,_,he⟩ := Finset.mem_image.mp h
  have hslot : (fun s : Slot => k.val (Star H v s)) =
      BadSlot m hm (if b then 2 else 1) d := by
    funext s
    have hs := congrFun he (S6 s)
    rw [p4Q2PZ37ASX_bad6_at] at hs
    change BadSlot m hm (if b then 2 else 1) d s =
      k.val (Star H v (p4Q2PZ37ASU_slots.symm (S6 s))) at hs
    rw [Equiv.symm_apply_apply] at hs
    exact hs.symm
  have hb := p4Q2PZ37ASX_bad_implies H m hm v k.val (if b then 2 else 1) d hslot
  cases b
  · exact ((p4Q2PZ37ASS_kept_mem H m hm k.val).mp hk.1).2 (v,d) hb
  · exact hk.2 (v,d) hb

def p4Q2PZ37ASX_restrict (H m : ℕ) (hm : 2 ≤ m) (k : ↥(Keep2 H m hm)) :
    ↥(CS H 0) → ↥(Allowed m hm) :=
  fun v => ⟨Tuple H m v.val k.val,p4Q2PZ37ASX_tuple_allowed H m hm v.val k⟩

theorem p4Q2PZ37ASX_restrict_inj (H m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (p4Q2PZ37ASX_restrict H m hm) := by
  intro k l h
  apply Subtype.ext
  funext e
  obtain ⟨v,s,hs⟩ := p4Q2PZ37AST_cover H e
  have he := congrArg (fun x : ↥(CS H 0) → ↥(Allowed m hm) => (x v).val (S6 s)) h
  change k.val (Star H v.val (p4Q2PZ37ASU_slots.symm (S6 s))) =
    l.val (Star H v.val (p4Q2PZ37ASU_slots.symm (S6 s))) at he
  rw [Equiv.symm_apply_apply,hs] at he
  exact he

theorem p4Q2PZ37ASX_kept_card_le (H m : ℕ) (hm : 2 ≤ m) :
    (Keep2 H m hm).card ≤ (p4Q2PZ37ASU_E6 m-6)^(4*(H+1)^3) := by
  classical
  have h := Fintype.card_le_of_injective _ (p4Q2PZ37ASX_restrict_inj H m hm)
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    p4Q2PZ37ASX_allowed_card,p4Q2PZ37AST_black_card] at h
  exact h

theorem p4Q2PZ37ASX_rank_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) ≤ (p4Q2PZ37ASU_E6 m-6)^(4*(H+1)^3) :=
  (p4Q2PZ37ASX_rank_le_kept H beta hb m hm).trans (p4Q2PZ37ASX_kept_card_le H m hm)

/-- Both bounds remain available; no unjustified addition of ASW and ASX
kernel discounts. -/
theorem p4Q2PZ37ASX_rank_min (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) ≤
      min ((p4Q2PZ37ASU_E6 m-6)^(4*(H+1)^3))
        ((p4Q2PZ37ASU_E6 m-3)^(4*(H+1)^3)-p4Q2PZ37ASW_budget H m) :=
  le_min (p4Q2PZ37ASX_rank_le H beta hb m hm) (p4Q2PZ37ASW_rank_le H beta hb m hm)

theorem p4Q2PZ37ASX_count_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r ≤
      ((((p4Q2PZ37ASU_E6 m-6)^(4*(H+1)^3) : ℕ)) : ℝ≥0∞) := by
  have h := p4Q2PZ37ASX_rank_le H beta hb m hm
  exact (p4Q2PZ37ASH_count_le_span H beta hb basis rho he m r hr hc).trans (by exact_mod_cast h)

/-- Multi-anchor family: flips records which anchors have the third-coordinate
square. All spectators use the original even normal forms. -/
def p4Q2PZ37ASX_familyIndex (H m : ℕ) (hm : 2 ≤ m)
    (A S : Finset (Link H)) (flips : Finset (Link H)) (u : ↥S → ↥(Safe m hm)) :
    Link H → NIdx m :=
  fun e => if e ∈ A then Sq m hm (if e ∈ flips then 2 else 0)
    else if he : e ∈ S then (u ⟨e,he⟩).val else Z m

local notation "I" => p4Q2PZ37ASX_familyIndex

theorem p4Q2PZ37ASX_family_anchor (H m : ℕ) (hm : 2 ≤ m)
    (A S flips : Finset (Link H)) (u : ↥S → ↥(Safe m hm)) (e : Link H) (he : e ∈ A) :
    I H m hm A S flips u e = Sq m hm (if e ∈ flips then 2 else 0) := by
  unfold p4Q2PZ37ASX_familyIndex
  exact if_pos he

theorem p4Q2PZ37ASX_family_mem (H m : ℕ) (hm : 2 ≤ m)
    (A S flips : Finset (Link H)) (u : ↥S → ↥(Safe m hm)) :
    I H m hm A S flips u ∈ NS H m := by
  apply (p4Q2PZ37ASL_mem H m _).2
  have he : p4Q2PZ37ASL_pattern H m (I H m hm A S flips u) = 0 := by
    funext e
    change (Deg (I H m hm A S flips u e) : ZMod 2) = 0
    unfold p4Q2PZ37ASX_familyIndex
    by_cases ha : e ∈ A
    · rw [if_pos ha]
      change (2 : ZMod 2) = 0
      exact ZMod.natCast_eq_zero_iff_even.mpr (by decide : Even (2 : ℕ))
    · rw [if_neg ha]
      by_cases hs : e ∈ S
      · rw [dif_pos hs]
        exact p4Q2PZ37ASR_even_degree m (p4Q2PZ37ASW_liftSafe m hm (u ⟨e,hs⟩))
      · rw [dif_neg hs]
        rfl
  rw [he]
  simp [p4Q2PZ37ASB_closedPatterns]

/-- The anchors have distinct sources and no other anchor touches the
source of a selected anchor. Every spectator avoids every anchor source. -/
theorem p4Q2PZ37ASX_family_eligible (H m : ℕ) (hm : 2 ≤ m)
    (A S flips : Finset (Link H))
    (hA : ∀ a ∈ A, ∀ e ∈ A, e ≠ a → p4Q2PZ37ASQ_remote H a e)
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (hT : flips ⊆ A) (u : ↥S → ↥(Safe m hm)) (a : Link H) (ha : a ∈ flips) :
    Eligible H m hm a (I H m hm A S flips u) := by
  constructor
  · rw [p4Q2PZ37ASX_family_anchor H m hm A S flips u a (hT ha),if_pos ha]
  · intro e hne hr
    have hnA : e ∉ A := fun he => hr (hA a (hT ha) e he hne)
    have hnS : e ∉ S := fun he => hr (hS a (hT ha) e he)
    unfold p4Q2PZ37ASX_familyIndex
    rw [if_neg hnA,dif_neg hnS]

theorem p4Q2PZ37ASX_family_replace_insert (H m : ℕ) (hm : 2 ≤ m)
    (A S flips : Finset (Link H)) (u : ↥S → ↥(Safe m hm))
    (a : Link H) (ha : a ∈ A) (ht : a ∉ flips) :
    Rep H m hm a (I H m hm A S (insert a flips) u) = I H m hm A S flips u := by
  classical
  funext e
  by_cases he : e = a
  · subst e
    rw [p4Q2PZ37ASS_replace_self,p4Q2PZ37ASX_family_anchor H m hm A S flips u a ha,if_neg ht]
  · rw [p4Q2PZ37ASS_replace_other H m hm a e _ he]
    by_cases hA : e ∈ A
    · rw [p4Q2PZ37ASX_family_anchor H m hm A S (insert a flips) u e hA,
        p4Q2PZ37ASX_family_anchor H m hm A S flips u e hA]
      simp [Finset.mem_insert,he]
    · unfold p4Q2PZ37ASX_familyIndex
      simp only [if_neg hA]

/-- Every one of the 2^|A| binary anchor patterns has exactly the same
physical projection as the all-real pattern, for each fixed spectator. -/
theorem p4Q2PZ37ASX_family_project_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (A S : Finset (Link H))
    (hA : ∀ a ∈ A, ∀ e ∈ A, e ≠ a → p4Q2PZ37ASQ_remote H a e)
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → ↥(Safe m hm)) (flips : Finset (Link H)) :
    flips ⊆ A → Proj H beta hb m (Lift H m (I H m hm A S flips u)) =
      Proj H beta hb m (Lift H m (I H m hm A S ∅ u)) := by
  classical
  induction flips using Finset.induction_on with
  | empty => intro _; rfl
  | @insert a flips ha ih =>
    intro ht
    have haA : a ∈ A := ht (Finset.mem_insert_self a flips)
    have hTA : flips ⊆ A := fun e he => ht (Finset.mem_insert_of_mem he)
    have he := p4Q2PZ37ASX_family_eligible H m hm A S (insert a flips) hA hS ht u a
      (Finset.mem_insert_self a flips)
    have hp := p4Q2PZ37ASX_project_replace H beta hb m hm a _ he
    rw [p4Q2PZ37ASX_family_replace_insert H m hm A S flips u a haA ha] at hp
    exact hp.symm.trans (ih hTA)

theorem p4Q2PZ37ASX_family_index_inj (H m : ℕ) (hm : 2 ≤ m)
    (A S flips flipsNext : Finset (Link H))
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (ht : flips ⊆ A) (ht' : flipsNext ⊆ A) (u v : ↥S → ↥(Safe m hm))
    (he : I H m hm A S flips u = I H m hm A S flipsNext v) : flips = flipsNext ∧ u = v := by
  classical
  constructor
  · ext e
    by_cases ha : e ∈ A
    · have h := congrFun he e
      change I H m hm A S flips u e = I H m hm A S flipsNext v e at h
      rw [p4Q2PZ37ASX_family_anchor H m hm A S flips u e ha,
        p4Q2PZ37ASX_family_anchor H m hm A S flipsNext v e ha] at h
      constructor
      · intro hT
        by_contra hT'
        rw [if_pos hT,if_neg hT'] at h
        exact p4Q2PZ37ASV_square_zero_ne_two m hm h.symm
      · intro hT'
        by_contra hT
        rw [if_neg hT,if_pos hT'] at h
        exact p4Q2PZ37ASV_square_zero_ne_two m hm h
    · constructor
      · intro h; exact False.elim (ha (ht h))
      · intro h; exact False.elim (ha (ht' h))
  · funext e
    apply Subtype.ext
    have hn : e.val ∉ A := by
      intro ha
      exact (hS e.val ha e.val e.property).1 rfl
    have h := congrFun he e.val
    change I H m hm A S flips u e.val = I H m hm A S flipsNext v e.val at h
    unfold p4Q2PZ37ASX_familyIndex at h
    simp only [if_neg hn,dif_pos e.property] at h
    exact h

/-- All nonempty flips are redundant, while the flips=empty pattern is retained
within this family. The global Keep may remove additional indices. -/
def p4Q2PZ37ASX_productDeleted (H m : ℕ) (hm : 2 ≤ m)
    (A S : Finset (Link H)) : Finset (Link H → NIdx m) := by
  classical
  exact Finset.univ.image (fun p : ↥(A.powerset.erase ∅) × (↥S → ↥(Safe m hm)) =>
    I H m hm A S p.1.val p.2)

local notation "PD" => p4Q2PZ37ASX_productDeleted

theorem p4Q2PZ37ASX_productDeleted_card (H m : ℕ) (hm : 2 ≤ m)
    (A S : Finset (Link H))
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    (PD H m hm A S).card = (2^A.card-1)*(Mlt m 0-1)^S.card := by
  classical
  let f : ↥(A.powerset.erase ∅) × (↥S → ↥(Safe m hm)) → (Link H → NIdx m) :=
    fun p => I H m hm A S p.1.val p.2
  have hf : Function.Injective f := by
    intro x y h
    have hx : x.1.val ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp x.1.property).2
    have hy : y.1.val ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp y.1.property).2
    obtain ⟨ht,hu⟩ := p4Q2PZ37ASX_family_index_inj H m hm A S x.1.val y.1.val hS
      hx hy x.2 y.2 h
    exact Prod.ext (Subtype.ext ht) hu
  change (Finset.univ.image f).card = _
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset A),Finset.card_powerset,
    p4Q2PZ37ASU_safe_card]


/-- All multi-anchor patterns are still in the original ASS Keep.
None has the imaginary-square index, including at the remote spectators. -/
theorem p4Q2PZ37ASX_family_kept (H m : ℕ) (hm : 2 ≤ m)
    (A S flips : Finset (Link H)) (u : ↥S → ↥(Safe m hm)) :
    I H m hm A S flips u ∈ Keep H m hm := by
  apply (p4Q2PZ37ASS_kept_mem H m hm _).mpr
  refine ⟨p4Q2PZ37ASX_family_mem H m hm A S flips u,?_⟩
  intro e he
  have h := he.1
  change I H m hm A S flips u e = Sq m hm 1 at h
  unfold p4Q2PZ37ASX_familyIndex at h
  by_cases ha : e ∈ A
  · rw [if_pos ha] at h
    by_cases ht : e ∈ flips
    · rw [if_pos ht] at h
      exact p4Q2PZ37ASV_square_two_ne_one m hm h
    · rw [if_neg ht] at h
      exact p4Q2PZ37ASR_square_ne m hm h
  · rw [if_neg ha] at h
    by_cases hs : e ∈ S
    · rw [dif_pos hs] at h
      exact (p4Q2PZ37ASW_safe_spec m hm (u ⟨e,hs⟩)).1 h
    · rw [dif_neg hs] at h
      exact p4Q2PZ37ASS_square_nonconstant m hm 1 h.symm

theorem p4Q2PZ37ASX_productDeleted_subset (H m : ℕ) (hm : 2 ≤ m)
    (A S : Finset (Link H))
    (hA : ∀ a ∈ A, ∀ e ∈ A, e ≠ a → p4Q2PZ37ASQ_remote H a e)
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    PD H m hm A S ⊆ Del H m hm := by
  classical
  intro k hk
  unfold p4Q2PZ37ASX_productDeleted at hk
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hk
  have hT : p.1.val ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp p.1.property).2
  have hn : p.1.val ≠ ∅ := (Finset.mem_erase.mp p.1.property).1
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  unfold p4Q2PZ37ASX_deleted
  apply Finset.mem_sdiff.mpr
  refine ⟨p4Q2PZ37ASX_family_kept H m hm A S p.1.val p.2,?_⟩
  intro hkeep
  exact ((p4Q2PZ37ASX_kept_mem H m hm _).mp hkeep).2 a
    (p4Q2PZ37ASX_family_eligible H m hm A S p.1.val hA hS hT p.2 a ha)

theorem p4Q2PZ37ASX_deleted_ge_product (H m : ℕ) (hm : 2 ≤ m)
    (A S : Finset (Link H))
    (hA : ∀ a ∈ A, ∀ e ∈ A, e ≠ a → p4Q2PZ37ASQ_remote H a e)
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    (2^A.card-1)*(Mlt m 0-1)^S.card ≤ (Del H m hm).card := by
  have hd := Finset.card_le_card (p4Q2PZ37ASX_productDeleted_subset H m hm A S hA hS)
  rw [p4Q2PZ37ASX_productDeleted_card H m hm A S hS] at hd
  exact hd

theorem p4Q2PZ37ASX_deleted_ge_checkerboard (H m : ℕ) (hm : 2 ≤ m) :
    2^(4*(H+1)^3)-1 ≤ (Del H m hm).card := by
  have h := p4Q2PZ37ASX_deleted_ge_product H m hm (p4Q2PZ37AST_anchors H) ∅
    (p4Q2PZ37AST_anchors_remote H) (by simp)
  rw [p4Q2PZ37AST_anchors_card] at h
  simp only [Finset.card_empty,pow_zero,mul_one] at h
  exact h

theorem p4Q2PZ37ASX_nullity_ge_residual (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (LinearMap.ker (Gram (Fam2 H beta hb m hm)).mulVecLin) +
      (2^(4*(H+1)^3)-1) ≤
      Module.finrank ℝ (LinearMap.ker (Gram (Fam H beta hb m hm)).mulVecLin) := by
  rw [p4Q2PZ37ASX_nullity_split H beta hb m hm]
  exact Nat.add_le_add_left (p4Q2PZ37ASX_deleted_ge_checkerboard H m hm) _

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_eligible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_pattern_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_replace_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_replaced_not_eligible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_eligible_back
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_replace_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_weighted_replace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_pull_replace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_project_replace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_normalize_exists
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_kept_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_kept_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_span_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_rank_le_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_deleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_card_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_nullity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_nullity_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_rank_add_deleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_badSlot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_bad6
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_bad6_at
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_bad_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_bad_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_badSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_allowed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_bad_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_allowed_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_bad_implies
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_tuple_allowed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_restrict_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_kept_card_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_rank_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_rank_min
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_count_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_familyIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_family_anchor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_family_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_family_eligible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_family_replace_insert
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_family_project_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_family_index_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_productDeleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_productDeleted_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_family_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_productDeleted_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_deleted_ge_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_deleted_ge_checkerboard
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASX_nullity_ge_residual
