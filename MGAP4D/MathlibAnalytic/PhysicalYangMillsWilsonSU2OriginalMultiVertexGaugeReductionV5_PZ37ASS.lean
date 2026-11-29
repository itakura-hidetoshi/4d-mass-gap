import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGaugeQuotientGeneratorsV5_PZ37ASR
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! ASS R2A: global terminating eligible-anchor elimination on actual normal generators, multi-anchor product collapse, explicit noninterfering spatial plane. No uniform spectral budget asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASS_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASS_two_pos

local instance p4Q2PZ37ASS_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASS_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASS_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASS_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASS_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASS_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASS_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASS_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASS_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASS_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ASS_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ASS_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance





local notation "P" => p4Q2PZ37ASN_project
local notation "Proj" => p4Q2PZ37ASH_rightProjected
local notation "Mlt" => p4Q2PZ37ASL_localMultiplicity
local notation "Deg" => p4Q2PZ37ASJ_degree
local notation "Sq" => p4Q2PZ37ASO_squareIndex
local notation "Z" => p4Q2PZ37ASO_zeroIndex
local notation "E" => p4Q2PZ37ASR_evenSet
local notation "Ev" => p4Q2PZ37ASR_eval
local notation "B" => p4Q2PZ37ASR_raw
local notation "Dir" => PeriodicHypercubicEvenSpatialDirection

/-- Local gauge rewrite is allowed only when every other incident factor
is constant. All remote factors may be arbitrary original normal forms. -/
def p4Q2PZ37ASS_eligible (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (k : Link H → NIdx m) : Prop :=
  k a = Sq m hm 1 ∧ ∀ e, e ≠ a → ¬ p4Q2PZ37ASQ_remote H a e → k e = Z m

local notation "Eligible" => p4Q2PZ37ASS_eligible

def p4Q2PZ37ASS_replace (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (k : Link H → NIdx m) : Link H → NIdx m :=
  fun e => if e = a then Sq m hm 0 else k e

local notation "Rep" => p4Q2PZ37ASS_replace

theorem p4Q2PZ37ASS_replace_self (H m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) :
    Rep H m hm a k a = Sq m hm 0 := by
  unfold p4Q2PZ37ASS_replace
  exact if_pos rfl

theorem p4Q2PZ37ASS_replace_other (H m : ℕ) (hm : 2 ≤ m)
    (a e : Link H) (k : Link H → NIdx m) (he : e ≠ a) :
    Rep H m hm a k e = k e := by
  unfold p4Q2PZ37ASS_replace
  exact if_neg he

theorem p4Q2PZ37ASS_square_nonconstant (m : ℕ) (hm : 2 ≤ m) (q : Fin 3) :
    Sq m hm q ≠ Z m := by
  intro h
  have he := congrArg (fun k : NIdx m => Deg k) h
  change (2 : ℕ) = 0 at he
  omega

theorem p4Q2PZ37ASS_pattern_eq (H m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) (hk : Eligible H m hm a k) :
    p4Q2PZ37ASL_pattern H m (Rep H m hm a k) = p4Q2PZ37ASL_pattern H m k := by
  funext e
  change (Deg (Rep H m hm a k e) : ZMod 2) = (Deg (k e) : ZMod 2)
  by_cases he : e = a
  · subst e
    rw [p4Q2PZ37ASS_replace_self,hk.1]
    rfl
  · rw [p4Q2PZ37ASS_replace_other H m hm a e k he]

theorem p4Q2PZ37ASS_replace_mem (H m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) (hk : Eligible H m hm a k)
    (hs : k ∈ NS H m) : Rep H m hm a k ∈ NS H m := by
  apply (p4Q2PZ37ASL_mem H m _).2
  rw [p4Q2PZ37ASS_pattern_eq H m hm a k hk]
  exact (p4Q2PZ37ASL_mem H m k).1 hs

/-- Replacement makes the chosen anchor ineligible. -/
theorem p4Q2PZ37ASS_replaced_not_eligible (H m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) :
    ¬ Eligible H m hm a (Rep H m hm a k) := by
  intro h
  have he := h.1
  rw [p4Q2PZ37ASS_replace_self] at he
  exact p4Q2PZ37ASR_square_ne m hm he

/-- No new eligible anchor is created by a rewrite: the replacement is
not a constant factor, and all other coordinates are unchanged. -/
theorem p4Q2PZ37ASS_eligible_back (H m : ℕ) (hm : 2 ≤ m)
    (a b : Link H) (k : Link H → NIdx m)
    (hb : Eligible H m hm b (Rep H m hm a k)) : Eligible H m hm b k := by
  have hba : b ≠ a := by
    intro h
    subst b
    exact p4Q2PZ37ASS_replaced_not_eligible H m hm a k hb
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

theorem p4Q2PZ37ASS_weighted_replace (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) (hk : Eligible H m hm a k) (A : Cfg H 2) :
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (Rep H m hm a k))
      (GT H 2 (p4Q2PZ37ASO_gamma H a) A) =
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m k) A := by
  rw [p4Q2PZ37ASR_weighted,p4Q2PZ37ASR_weighted,
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : e = a
  · subst e
    rw [p4Q2PZ37ASS_replace_self,hk.1,p4Q2PZ37ASR_eval_square,p4Q2PZ37ASR_eval_square]
    exact p4Q2PZ37ASO_square_swap H a A
  · rw [p4Q2PZ37ASS_replace_other H m hm a e k he]
    by_cases hr : p4Q2PZ37ASQ_remote H a e
    · rw [p4Q2PZ37ASQ_remote_fixed H a e hr A]
    · rw [hk.2 e he hr,p4Q2PZ37ASR_eval_zero,p4Q2PZ37ASR_eval_zero]

theorem p4Q2PZ37ASS_pull_replace (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (k : Link H → NIdx m) (hk : Eligible H m hm a k) :
    Pull H 2 (p4Q2PZ37ASO_gamma H a) (B H beta m (Rep H m hm a k)) = B H beta m k := by
  let gamma := p4Q2PZ37ASO_gamma H a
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
      p4Q2PZ37ASS_weighted_replace H beta m hm a k hk A
    _ = _ := hc.symm

theorem p4Q2PZ37ASS_project_replace (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) (k : Link H → NIdx m)
    (hk : Eligible H m hm a k) :
    Proj H beta hb m (Lift H m (Rep H m hm a k)) =
      Proj H beta hb m (Lift H m k) := by
  calc
    _ = P H beta hb (B H beta m (Rep H m hm a k)) :=
      (p4Q2PZ37ASN_project_right H beta hb m (Lift H m (Rep H m hm a k))).symm
    _ = P H beta hb (Pull H 2 (p4Q2PZ37ASO_gamma H a) (B H beta m (Rep H m hm a k))) :=
      (p4Q2PZ37ASN_project_gauge H beta hb (p4Q2PZ37ASO_gamma H a) _).symm
    _ = P H beta hb (B H beta m k) :=
      congrArg (P H beta hb) (p4Q2PZ37ASS_pull_replace H beta m hm a k hk)
    _ = _ := p4Q2PZ37ASN_project_right H beta hb m (Lift H m k)

/-- Iterate across an arbitrary finite set of anchors. Eligibility cannot
reappear at a previously processed anchor. No global gauge stability of the
raw span is assumed. -/
theorem p4Q2PZ37ASS_normalize_exists (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (A : Finset (Link H)) :
    ∀ k : Link H → NIdx m, k ∈ NS H m →
      ∃ k' : Link H → NIdx m, k' ∈ NS H m ∧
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
    · refine ⟨Rep H m hm a k',p4Q2PZ37ASS_replace_mem H m hm a k' hd hk',?_,?_⟩
      · exact (p4Q2PZ37ASS_project_replace H beta hb m hm a k' hd).trans he
      · intro b hmem
        rcases Finset.mem_insert.mp hmem with h | h
        · subst b
          exact p4Q2PZ37ASS_replaced_not_eligible H m hm a k'
        · intro hh
          exact hA b h (p4Q2PZ37ASS_eligible_back H m hm a b k' hh)
    · refine ⟨k',hk',he,?_⟩
      intro b hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · subst b
        exact hd
      · exact hA b h

/-- Retain only globally irreducible original normal-survivor indices. -/
def p4Q2PZ37ASS_kept (H m : ℕ) (hm : 2 ≤ m) : Finset (Link H → NIdx m) := by
  classical
  exact (NS H m).filter (fun k => ∀ a : Link H, ¬ Eligible H m hm a k)

local notation "Keep" => p4Q2PZ37ASS_kept

theorem p4Q2PZ37ASS_kept_mem (H m : ℕ) (hm : 2 ≤ m) (k : Link H → NIdx m) :
    k ∈ Keep H m hm ↔ k ∈ NS H m ∧ ∀ a : Link H, ¬ Eligible H m hm a k := by
  classical
  unfold p4Q2PZ37ASS_kept
  exact Finset.mem_filter

theorem p4Q2PZ37ASS_kept_subset (H m : ℕ) (hm : 2 ≤ m) :
    Keep H m hm ⊆ NS H m := by
  intro k hk
  exact ((p4Q2PZ37ASS_kept_mem H m hm k).mp hk).1

theorem p4Q2PZ37ASS_span_eq_kept (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    V H beta hb m = Submodule.span ℝ (Set.range
      (fun k : ↥(Keep H m hm) => Proj H beta hb m (Lift H m k.val))) := by
  classical
  rw [p4Q2PZ37ASK_span_eq_normalSurvivors H beta hb m]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨k,rfl⟩
    obtain ⟨k',hk',he,hA⟩ := p4Q2PZ37ASS_normalize_exists H beta hb m hm
      (Finset.univ : Finset (Link H)) k.val k.property
    have hkeep := (p4Q2PZ37ASS_kept_mem H m hm k').mpr
      ⟨hk',fun a => hA a (Finset.mem_univ a)⟩
    exact Submodule.subset_span ⟨⟨k',hkeep⟩,he⟩
  · apply Submodule.span_le.mpr
    rintro y ⟨k,rfl⟩
    exact Submodule.subset_span ⟨⟨k.val,p4Q2PZ37ASS_kept_subset H m hm k.property⟩,rfl⟩

theorem p4Q2PZ37ASS_rank_le_kept (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) ≤ (Keep H m hm).card := by
  classical
  rw [p4Q2PZ37ASS_span_eq_kept H beta hb m hm]
  simpa only [Fintype.card_coe] using
    (finrank_range_le_card (R := ℝ)
      (fun k : ↥(Keep H m hm) => Proj H beta hb m (Lift H m k.val)))

/-- Global reduction deletes at least every ASR single-anchor deletion. -/
theorem p4Q2PZ37ASS_kept_subset_single (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    Keep H m hm ⊆ p4Q2PZ37ASR_kept H m hm a S := by
  classical
  intro k hk
  have hh := (p4Q2PZ37ASS_kept_mem H m hm k).mp hk
  unfold p4Q2PZ37ASR_kept
  apply Finset.mem_sdiff.mpr
  refine ⟨hh.1,?_⟩
  intro hd
  unfold p4Q2PZ37ASR_deleted at hd
  obtain ⟨u,_,he⟩ := Finset.mem_image.mp hd
  apply hh.2 a
  rw [← he]
  constructor
  · exact p4Q2PZ37ASR_index_anchor H m hm a S u 1
  · intro e hne hr
    have hs : e ∉ S := fun h => hr (hS e h)
    unfold p4Q2PZ37ASR_index
    rw [if_neg hne,dif_neg hs]

/-- Multi-anchor family: flips records which anchors have the imaginary
square. All spectators use the original even normal forms. -/
def p4Q2PZ37ASS_familyIndex (H m : ℕ) (hm : 2 ≤ m)
    (A S : Finset (Link H)) (flips : Finset (Link H)) (u : ↥S → ↥(E m)) :
    Link H → NIdx m :=
  fun e => if e ∈ A then Sq m hm (if e ∈ flips then 1 else 0)
    else if he : e ∈ S then (u ⟨e,he⟩).val else Z m

local notation "I" => p4Q2PZ37ASS_familyIndex

theorem p4Q2PZ37ASS_family_anchor (H m : ℕ) (hm : 2 ≤ m)
    (A S flips : Finset (Link H)) (u : ↥S → ↥(E m)) (e : Link H) (he : e ∈ A) :
    I H m hm A S flips u e = Sq m hm (if e ∈ flips then 1 else 0) := by
  unfold p4Q2PZ37ASS_familyIndex
  exact if_pos he

theorem p4Q2PZ37ASS_family_mem (H m : ℕ) (hm : 2 ≤ m)
    (A S flips : Finset (Link H)) (u : ↥S → ↥(E m)) :
    I H m hm A S flips u ∈ NS H m := by
  apply (p4Q2PZ37ASL_mem H m _).2
  have he : p4Q2PZ37ASL_pattern H m (I H m hm A S flips u) = 0 := by
    funext e
    change (Deg (I H m hm A S flips u e) : ZMod 2) = 0
    unfold p4Q2PZ37ASS_familyIndex
    by_cases ha : e ∈ A
    · rw [if_pos ha]
      change (2 : ZMod 2) = 0
      exact ZMod.natCast_eq_zero_iff_even.mpr (by decide : Even (2 : ℕ))
    · rw [if_neg ha]
      by_cases hs : e ∈ S
      · rw [dif_pos hs]
        exact p4Q2PZ37ASR_even_degree m (u ⟨e,hs⟩)
      · rw [dif_neg hs]
        rfl
  rw [he]
  simp [p4Q2PZ37ASB_closedPatterns]

/-- The anchors have distinct sources and no other anchor touches the
source of a selected anchor. Every spectator avoids every anchor source. -/
theorem p4Q2PZ37ASS_family_eligible (H m : ℕ) (hm : 2 ≤ m)
    (A S flips : Finset (Link H))
    (hA : ∀ a ∈ A, ∀ e ∈ A, e ≠ a → p4Q2PZ37ASQ_remote H a e)
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (hT : flips ⊆ A) (u : ↥S → ↥(E m)) (a : Link H) (ha : a ∈ flips) :
    Eligible H m hm a (I H m hm A S flips u) := by
  constructor
  · rw [p4Q2PZ37ASS_family_anchor H m hm A S flips u a (hT ha),if_pos ha]
  · intro e hne hr
    have hnA : e ∉ A := fun he => hr (hA a (hT ha) e he hne)
    have hnS : e ∉ S := fun he => hr (hS a (hT ha) e he)
    unfold p4Q2PZ37ASS_familyIndex
    rw [if_neg hnA,dif_neg hnS]

theorem p4Q2PZ37ASS_family_replace_insert (H m : ℕ) (hm : 2 ≤ m)
    (A S flips : Finset (Link H)) (u : ↥S → ↥(E m))
    (a : Link H) (ha : a ∈ A) (ht : a ∉ flips) :
    Rep H m hm a (I H m hm A S (insert a flips) u) = I H m hm A S flips u := by
  classical
  funext e
  by_cases he : e = a
  · subst e
    rw [p4Q2PZ37ASS_replace_self,p4Q2PZ37ASS_family_anchor H m hm A S flips u a ha,if_neg ht]
  · rw [p4Q2PZ37ASS_replace_other H m hm a e _ he]
    by_cases hA : e ∈ A
    · rw [p4Q2PZ37ASS_family_anchor H m hm A S (insert a flips) u e hA,
        p4Q2PZ37ASS_family_anchor H m hm A S flips u e hA]
      simp [Finset.mem_insert,he]
    · unfold p4Q2PZ37ASS_familyIndex
      simp only [if_neg hA]

/-- Every one of the 2^|A| binary anchor patterns has exactly the same
physical projection as the all-real pattern, for each fixed spectator. -/
theorem p4Q2PZ37ASS_family_project_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (A S : Finset (Link H))
    (hA : ∀ a ∈ A, ∀ e ∈ A, e ≠ a → p4Q2PZ37ASQ_remote H a e)
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → ↥(E m)) (flips : Finset (Link H)) :
    flips ⊆ A → Proj H beta hb m (Lift H m (I H m hm A S flips u)) =
      Proj H beta hb m (Lift H m (I H m hm A S ∅ u)) := by
  classical
  induction flips using Finset.induction_on with
  | empty => intro _; rfl
  | @insert a flips ha ih =>
    intro ht
    have haA : a ∈ A := ht (Finset.mem_insert_self a flips)
    have hTA : flips ⊆ A := fun e he => ht (Finset.mem_insert_of_mem he)
    have he := p4Q2PZ37ASS_family_eligible H m hm A S (insert a flips) hA hS ht u a
      (Finset.mem_insert_self a flips)
    have hp := p4Q2PZ37ASS_project_replace H beta hb m hm a _ he
    rw [p4Q2PZ37ASS_family_replace_insert H m hm A S flips u a haA ha] at hp
    exact hp.symm.trans (ih hTA)

theorem p4Q2PZ37ASS_family_index_inj (H m : ℕ) (hm : 2 ≤ m)
    (A S flips flipsNext : Finset (Link H))
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (ht : flips ⊆ A) (ht' : flipsNext ⊆ A) (u v : ↥S → ↥(E m))
    (he : I H m hm A S flips u = I H m hm A S flipsNext v) : flips = flipsNext ∧ u = v := by
  classical
  constructor
  · ext e
    by_cases ha : e ∈ A
    · have h := congrFun he e
      change I H m hm A S flips u e = I H m hm A S flipsNext v e at h
      rw [p4Q2PZ37ASS_family_anchor H m hm A S flips u e ha,
        p4Q2PZ37ASS_family_anchor H m hm A S flipsNext v e ha] at h
      constructor
      · intro hT
        by_contra hT'
        rw [if_pos hT,if_neg hT'] at h
        exact p4Q2PZ37ASR_square_ne m hm h.symm
      · intro hT'
        by_contra hT
        rw [if_neg hT,if_pos hT'] at h
        exact p4Q2PZ37ASR_square_ne m hm h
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
    unfold p4Q2PZ37ASS_familyIndex at h
    simp only [if_neg hn,dif_pos e.property] at h
    exact h

/-- All nonempty flips are redundant, while the flips=empty pattern is retained
within this family. The global Keep may remove additional indices. -/
def p4Q2PZ37ASS_productDeleted (H m : ℕ) (hm : 2 ≤ m)
    (A S : Finset (Link H)) : Finset (Link H → NIdx m) := by
  classical
  exact Finset.univ.image (fun p : ↥(A.powerset.erase ∅) × (↥S → ↥(E m)) =>
    I H m hm A S p.1.val p.2)

local notation "Del" => p4Q2PZ37ASS_productDeleted

theorem p4Q2PZ37ASS_productDeleted_card (H m : ℕ) (hm : 2 ≤ m)
    (A S : Finset (Link H))
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    (Del H m hm A S).card = (2^A.card-1)*(Mlt m 0)^S.card := by
  classical
  let f : ↥(A.powerset.erase ∅) × (↥S → ↥(E m)) → (Link H → NIdx m) :=
    fun p => I H m hm A S p.1.val p.2
  have hf : Function.Injective f := by
    intro x y h
    have hx : x.1.val ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp x.1.property).2
    have hy : y.1.val ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp y.1.property).2
    obtain ⟨ht,hu⟩ := p4Q2PZ37ASS_family_index_inj H m hm A S x.1.val y.1.val hS
      hx hy x.2 y.2 h
    exact Prod.ext (Subtype.ext ht) hu
  change (Finset.univ.image f).card = _
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset A),Finset.card_powerset,
    p4Q2PZ37ASR_even_card]

theorem p4Q2PZ37ASS_productDeleted_subset (H m : ℕ) (hm : 2 ≤ m)
    (A S : Finset (Link H))
    (hA : ∀ a ∈ A, ∀ e ∈ A, e ≠ a → p4Q2PZ37ASQ_remote H a e)
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    Del H m hm A S ⊆ NS H m \ Keep H m hm := by
  classical
  intro k hk
  unfold p4Q2PZ37ASS_productDeleted at hk
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hk
  have hT : p.1.val ⊆ A := Finset.mem_powerset.mp (Finset.mem_erase.mp p.1.property).2
  have hn : p.1.val ≠ ∅ := (Finset.mem_erase.mp p.1.property).1
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  apply Finset.mem_sdiff.mpr
  refine ⟨p4Q2PZ37ASS_family_mem H m hm A S p.1.val p.2,?_⟩
  intro hkeep
  exact ((p4Q2PZ37ASS_kept_mem H m hm _).mp hkeep).2 a
    (p4Q2PZ37ASS_family_eligible H m hm A S p.1.val hA hS hT p.2 a ha)

theorem p4Q2PZ37ASS_rank_product_discount (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (A S : Finset (Link H))
    (hA : ∀ a ∈ A, ∀ e ∈ A, e ≠ a → p4Q2PZ37ASQ_remote H a e)
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    Module.finrank ℝ (V H beta hb m) + (2^A.card-1)*(Mlt m 0)^S.card ≤ (NS H m).card := by
  classical
  have hr := p4Q2PZ37ASS_rank_le_kept H beta hb m hm
  have hd := Finset.card_le_card (p4Q2PZ37ASS_productDeleted_subset H m hm A S hA hS)
  rw [p4Q2PZ37ASS_productDeleted_card H m hm A S hS] at hd
  have hc := Finset.card_sdiff_add_card_eq_card (p4Q2PZ37ASS_kept_subset H m hm)
  omega

/-- Actual plane of anchor links: sources have spatial coordinate 1 equal
to zero, with the other two spatial coordinates arbitrary. All anchors
point in direction 1, so their distinct sources are never each other's
targets. -/
def p4Q2PZ37ASS_axisOne : Dir := ⟨1,by decide⟩

def p4Q2PZ37ASS_planeLink (H : ℕ)
    (p : ZMod (PeriodicHypercubicEvenSideLength H) × ZMod (PeriodicHypercubicEvenSideLength H)) :
    Link H :=
  (⟨![0,0,p.1,p.2],by simp [periodicHypercubicEvenOnPrimaryReflectionPlane]⟩,
    p4Q2PZ37ASS_axisOne)

theorem p4Q2PZ37ASS_planeLink_inj (H : ℕ) :
    Function.Injective (p4Q2PZ37ASS_planeLink H) := by
  intro x y h
  have he := congrArg (fun e : Link H => (e.1.1 2,e.1.1 3)) h
  change x = y at he
  exact he

def p4Q2PZ37ASS_plane (H : ℕ) : Finset (Link H) := by
  classical
  exact Finset.univ.image (p4Q2PZ37ASS_planeLink H)

theorem p4Q2PZ37ASS_plane_card (H : ℕ) :
    (p4Q2PZ37ASS_plane H).card = 4*(H+1)^2 := by
  classical
  unfold p4Q2PZ37ASS_plane
  rw [Finset.card_image_of_injective _ (p4Q2PZ37ASS_planeLink_inj H)]
  simp only [Finset.card_univ,Fintype.card_prod,ZMod.card,PeriodicHypercubicEvenSideLength]
  ring

theorem p4Q2PZ37ASS_plane_spec (H : ℕ) (e : Link H) (he : e ∈ p4Q2PZ37ASS_plane H) :
    e.2 = p4Q2PZ37ASS_axisOne ∧ e.1.1 1 = 0 := by
  classical
  unfold p4Q2PZ37ASS_plane at he
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
  exact ⟨rfl,rfl⟩

theorem p4Q2PZ37ASS_plane_remote (H : ℕ) :
    ∀ a ∈ p4Q2PZ37ASS_plane H, ∀ e ∈ p4Q2PZ37ASS_plane H,
      e ≠ a → p4Q2PZ37ASQ_remote H a e := by
  intro a ha e he hn
  obtain ⟨haD,ha0⟩ := p4Q2PZ37ASS_plane_spec H a ha
  obtain ⟨heD,he0⟩ := p4Q2PZ37ASS_plane_spec H e he
  constructor
  · intro h
    exact hn (Prod.ext h (heD.trans haD.symm))
  · intro h
    have hh := congrArg (fun v : Vtx H => v.1 1) h
    have hd : e.2.1 = (1 : PeriodicHypercubicAxis) :=
      congrArg (fun d : Dir => d.1) heD
    have hcoord : e.1.1 1 + (1 : ZMod (PeriodicHypercubicEvenSideLength H)) =
        a.1.1 1 := by
      simpa only [periodicHypercubicEvenSpatialSliceShift_coe,
        periodicHypercubicShift_apply,hd,if_pos rfl] using hh
    rw [he0,ha0,zero_add] at hcoord
    have hsize := ZMod.one_eq_zero_iff.mp hcoord
    change 2*(H+1) = 1 at hsize
    omega

/-- Explicit actual multi-anchor plane discount, for any verified common
remote spectator set. This is a subfamily count, not a claim that every
normal survivor lies in this product family. -/
theorem p4Q2PZ37ASS_rank_plane (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (S : Finset (Link H))
    (hS : ∀ a ∈ p4Q2PZ37ASS_plane H, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    Module.finrank ℝ (V H beta hb m) +
      (2^(4*(H+1)^2)-1)*(Mlt m 0)^S.card ≤ (NS H m).card := by
  have h := p4Q2PZ37ASS_rank_product_discount H beta hb m hm
    (p4Q2PZ37ASS_plane H) S (p4Q2PZ37ASS_plane_remote H) hS
  rw [p4Q2PZ37ASS_plane_card H] at h
  exact h

theorem p4Q2PZ37ASS_count_product_discount (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r)
    (A S : Finset (Link H))
    (hA : ∀ a ∈ A, ∀ e ∈ A, e ≠ a → p4Q2PZ37ASQ_remote H a e)
    (hS : ∀ a ∈ A, ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    p4Q2PZ37ARL_spectralCount rho r +
      (((2^A.card-1)*(Mlt m 0)^S.card : ℕ) : ℝ≥0∞) ≤ ((NS H m).card : ℝ≥0∞) := by
  have h := p4Q2PZ37ASS_rank_product_discount H beta hb m hm A S hA hS
  have hs := p4Q2PZ37ASH_count_le_span H beta hb basis rho he m r hr hc
  calc
    _ ≤ (Module.finrank ℝ (V H beta hb m) : ℝ≥0∞) +
        (((2^A.card-1)*(Mlt m 0)^S.card : ℕ) : ℝ≥0∞) := add_le_add hs le_rfl
    _ = ((Module.finrank ℝ (V H beta hb m) + (2^A.card-1)*(Mlt m 0)^S.card : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_add]
    _ ≤ _ := by exact_mod_cast h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_eligible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_replace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_replace_self
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_replace_other
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_square_nonconstant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_pattern_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_replace_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_replaced_not_eligible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_eligible_back
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_weighted_replace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_pull_replace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_project_replace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_normalize_exists
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_kept_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_kept_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_span_eq_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_rank_le_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_kept_subset_single
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_familyIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_family_anchor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_family_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_family_eligible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_family_replace_insert
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_family_project_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_family_index_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_productDeleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_productDeleted_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_productDeleted_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_rank_product_discount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_axisOne
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_planeLink
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_planeLink_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_plane
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_plane_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_plane_spec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_plane_remote
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_rank_plane
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASS_count_product_discount
