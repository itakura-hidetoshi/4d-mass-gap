import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalCheckerboardStarCompressionV5_PZ37AST
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! ASU R3A: genuine six-slot parity incidence, exact even tuple count minus three forbidden patterns, and retained-index growth obstruction. No physical rank lower bound or mass gap asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASU_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASU_two_pos

local instance p4Q2PZ37ASU_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASU_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASU_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASU_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASU_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASU_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASU_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASU_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASU_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASU_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ASU_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ASU_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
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

theorem p4Q2PZ37ASU_noLoop (H : ℕ) (e : Link H) :
    Shift H e.1 e.2 ≠ e.1 := by
  intro he
  have hc := congrArg (Color H) he
  rw [p4Q2PZ37AST_color_shift] at hc
  have h : Color H e.1 + 1 = Color H e.1 + 0 := by rwa [add_zero]
  exact one_ne_zero (add_left_cancel h)

theorem p4Q2PZ37ASU_back_ne (H : ℕ) (v : Vtx H) (d : Dir) :
    Back H v d ≠ v := by
  intro he
  have h := p4Q2PZ37AST_shift_back H v d
  rw [he] at h
  exact p4Q2PZ37ASU_noLoop H (v,d) h

theorem p4Q2PZ37ASU_star_injective (H : ℕ) (v : Vtx H) :
    Function.Injective (Star H v) := by
  rintro ⟨b,d⟩ ⟨c,e⟩ h
  have hs : ∀ s : Slot, (Star H v s).2 = s.2 := by
    rintro ⟨a,f⟩
    cases a <;> rfl
  have hd := congrArg (fun l : Link H => l.2) h
  change (Star H v (b,d)).2 = (Star H v (c,e)).2 at hd
  rw [hs (b,d),hs (c,e)] at hd
  change d = e at hd
  subst e
  cases b <;> cases c
  · rfl
  · exact False.elim (p4Q2PZ37ASU_back_ne H v d
      (congrArg (fun l : Link H => l.1) h))
  · exact False.elim (p4Q2PZ37ASU_back_ne H v d
      (congrArg (fun l : Link H => l.1) h).symm)
  · rfl

theorem p4Q2PZ37ASU_incidence_one (H : ℕ) (v : Vtx H) (e : Link H)
    (he : e.1 = v ∨ Shift H e.1 e.2 = v) : Inc H v e = 1 := by
  by_cases hs : e.1 = v
  · have ht : Shift H e.1 e.2 ≠ v := fun ht =>
      p4Q2PZ37ASU_noLoop H e (ht.trans hs.symm)
    unfold p4Q2PZ37ASA_incidence
    rw [if_pos hs,if_neg ht]
  · have ht := he.resolve_left hs
    unfold p4Q2PZ37ASA_incidence
    rw [if_neg hs,if_pos ht]

/-- Equality with the literal incidence map, not a new parity assumption. -/
theorem p4Q2PZ37ASU_star_boundary (H : ℕ) (v : Vtx H) (p : Link H → F) :
    (∑ s : Slot, p (Star H v s)) = Bd H p v := by
  classical
  let I : Finset (Link H) :=
    Finset.univ.filter (fun e => e.1 = v ∨ Shift H e.1 e.2 = v)
  change _ = ∑ e : Link H, (Inc H v e : F) * p e
  calc
    _ = ∑ e ∈ I, p e := by
      refine Finset.sum_bij (fun s _ => Star H v s) ?_ ?_ ?_ ?_
      · rintro ⟨b,d⟩ _
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        cases b
        · exact Or.inr (p4Q2PZ37AST_shift_back H v d)
        · exact Or.inl rfl
      · intro s _ t _ h
        exact p4Q2PZ37ASU_star_injective H v h
      · intro e he
        obtain ⟨s,hs⟩ := p4Q2PZ37AST_incident_slot H v e
          (Finset.mem_filter.mp he).2
        exact ⟨s,Finset.mem_univ _,hs⟩
      · intro s _
        rfl
    _ = _ := by
      unfold I
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : e.1 = v ∨ Shift H e.1 e.2 = v
      · rw [if_pos he,p4Q2PZ37ASU_incidence_one H v e he,Nat.cast_one,one_mul]
      · have hs : e.1 ≠ v := fun h => he (Or.inl h)
        have ht : Shift H e.1 e.2 ≠ v := fun h => he (Or.inr h)
        simp [p4Q2PZ37ASA_incidence,hs,ht]

def p4Q2PZ37ASU_slots : Slot ≃ Fin 6 :=
  Fintype.equivFinOfCardEq p4Q2PZ37AST_star_card

local notation "S6" => p4Q2PZ37ASU_slots
local notation "P6" => Fin 6 → F

def p4Q2PZ37ASU_pattern (m : ℕ) (k : Fin 6 → NIdx m) : P6 :=
  fun j => (Deg (k j) : F)

local notation "Pat6" => p4Q2PZ37ASU_pattern

def p4Q2PZ37ASU_evenPatterns : Finset P6 :=
  Finset.univ.filter (fun p => (∑ i : Fin 6, p i) = 0)

def p4Q2PZ37ASU_oddCount (p : P6) : ℕ :=
  (Finset.univ.filter (fun i : Fin 6 => p i = 1)).card

local notation "EP" => p4Q2PZ37ASU_evenPatterns
local notation "OC" => p4Q2PZ37ASU_oddCount

def p4Q2PZ37ASU_evenTuples (m : ℕ) : Finset (Fin 6 → NIdx m) := by
  classical
  exact Finset.univ.filter (fun k => Pat6 m k ∈ EP)

local notation "ET" => p4Q2PZ37ASU_evenTuples

def p4Q2PZ37ASU_E6 (m : ℕ) : ℕ :=
  (Mlt m 0)^6+15*(Mlt m 0)^4*(Mlt m 1)^2+
  15*(Mlt m 0)^2*(Mlt m 1)^4+(Mlt m 1)^6

theorem p4Q2PZ37ASU_fiber_card (m : ℕ) (p : P6) :
    (Finset.univ.filter (fun k : Fin 6 → NIdx m => Pat6 m k = p)).card =
      ∏ j : Fin 6, Mlt m (p j) := by
  classical
  have hs : Finset.univ.filter (fun k : Fin 6 → NIdx m => Pat6 m k = p) =
      Fintype.piFinset (fun j : Fin 6 =>
        Finset.univ.filter (fun k : NIdx m => (Deg k : F) = p j)) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    change (Pat6 m k = p) ↔ ∀ j, Pat6 m k j = p j
    exact funext_iff
  rw [hs,Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro j _
  rfl

theorem p4Q2PZ37ASU_weighted_card (m : ℕ) :
    (ET m).card = ∑ p ∈ EP, ∏ j : Fin 6, Mlt m (p j) := by
  classical
  unfold p4Q2PZ37ASU_evenTuples
  rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ EP (Pat6 m)]
  apply Finset.sum_congr rfl
  intro p _
  exact p4Q2PZ37ASU_fiber_card m p

theorem p4Q2PZ37ASU_oddCount_le (p : P6) : OC p ≤ 6 := by
  have h := Finset.card_le_card (Finset.filter_subset
    (fun i : Fin 6 => p i = 1) Finset.univ)
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact h

theorem p4Q2PZ37ASU_weight (m : ℕ) (p : P6) :
    (∏ j : Fin 6, Mlt m (p j)) = (Mlt m 1)^(OC p)*(Mlt m 0)^(6-OC p) := by
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 6))) (fun j => p j = 1)
  rw [Finset.card_univ,Fintype.card_fin] at hc
  have hz : (Finset.univ.filter (fun j : Fin 6 => ¬ p j = 1)).card = 6-OC p := by
    unfold p4Q2PZ37ASU_oddCount
    omega
  calc
    _ = ∏ j : Fin 6, if p j = 1 then Mlt m 1 else Mlt m 0 := by
      apply Finset.prod_congr rfl
      intro j _
      have h : ∀ x : F, x = 0 ∨ x = 1 := by decide
      rcases h (p j) with he | he
      · rw [he,if_neg (by decide : (0:F) ≠ 1)]
      · rw [he,if_pos rfl]
    _ = _ := by
      rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,hz]
      rfl

/-- The small finite parity-pattern enumeration is kernel-checked by decide,
independent of m. It does not enumerate the actual normal-form tuples. -/
theorem p4Q2PZ37ASU_coeff (n : ℕ) (hn : n < 7) :
    (p4Q2PZ37ASU_evenPatterns.filter (fun p => OC p = n)).card =
      (if n = 0 then 1 else if n = 2 then 15 else
        if n = 4 then 15 else if n = 6 then 1 else 0) := by
  interval_cases n <;> decide

theorem p4Q2PZ37ASU_even_card (m : ℕ) :
    (ET m).card = p4Q2PZ37ASU_E6 m := by
  rw [p4Q2PZ37ASU_weighted_card]
  simp only [p4Q2PZ37ASU_weight]
  let w : ℕ → ℕ := fun n => (Mlt m 1)^n*(Mlt m 0)^(6-n)
  change (∑ p ∈ EP, w (OC p)) = _
  have hm : ∀ p ∈ EP, OC p ∈ Finset.range 7 := by
    intro p _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (p4Q2PZ37ASU_oddCount_le p))
  rw [← Finset.sum_fiberwise_of_maps_to' (s := EP) (t := Finset.range 7)
    (g := OC) hm w]
  simp only [Finset.sum_const,Nat.nsmul_eq_mul]
  calc
    _ = ∑ n ∈ Finset.range 7,
        (if n = 0 then 1 else if n = 2 then 15 else
          if n = 4 then 15 else if n = 6 then 1 else 0)*w n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [p4Q2PZ37ASU_coeff n (Finset.mem_range.mp hn)]
    _ = _ := by
      unfold w p4Q2PZ37ASU_E6
      norm_num [Finset.sum_range_succ,Finset.sum_range_zero]
      ring

def p4Q2PZ37ASU_bad6 (m : ℕ) (hm : 2 ≤ m) (d : Dir) : Fin 6 → NIdx m :=
  fun j => p4Q2PZ37AST_bad m hm d (p4Q2PZ37ASU_slots.symm j)

local notation "Bad6" => p4Q2PZ37ASU_bad6

theorem p4Q2PZ37ASU_bad_even (m : ℕ) (hm : 2 ≤ m) (d : Dir) :
    Bad6 m hm d ∈ ET m := by
  classical
  have hz : Pat6 m (Bad6 m hm d) = 0 := by
    funext j
    change (Deg (p4Q2PZ37AST_bad m hm d (p4Q2PZ37ASU_slots.symm j)) : F) = 0
    unfold p4Q2PZ37AST_bad
    by_cases h : p4Q2PZ37ASU_slots.symm j = (true,d)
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

theorem p4Q2PZ37ASU_bad_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (Bad6 m hm) := by
  intro d e h
  apply p4Q2PZ37AST_bad_inj m hm
  funext s
  have he := congrFun h (S6 s)
  simpa only [p4Q2PZ37ASU_bad6,Equiv.symm_apply_apply] using he

def p4Q2PZ37ASU_badSet (m : ℕ) (hm : 2 ≤ m) : Finset (Fin 6 → NIdx m) := by
  classical
  exact Finset.univ.image (Bad6 m hm)

def p4Q2PZ37ASU_allowed (m : ℕ) (hm : 2 ≤ m) : Finset (Fin 6 → NIdx m) := by
  classical
  exact ET m \ p4Q2PZ37ASU_badSet m hm

local notation "Allowed6" => p4Q2PZ37ASU_allowed

theorem p4Q2PZ37ASU_bad_subset (m : ℕ) (hm : 2 ≤ m) :
    p4Q2PZ37ASU_badSet m hm ⊆ ET m := by
  classical
  intro k hk
  unfold p4Q2PZ37ASU_badSet at hk
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hk
  exact p4Q2PZ37ASU_bad_even m hm d

theorem p4Q2PZ37ASU_allowed_card (m : ℕ) (hm : 2 ≤ m) :
    (Allowed6 m hm).card = p4Q2PZ37ASU_E6 m-3 := by
  classical
  have h : (p4Q2PZ37ASU_badSet m hm).card = 3 := by
    unfold p4Q2PZ37ASU_badSet
    rw [Finset.card_image_of_injective _ (p4Q2PZ37ASU_bad_injective m hm),
      Finset.card_univ,p4Q2PZ37ASQ_direction_card]
  unfold p4Q2PZ37ASU_allowed
  rw [Finset.card_sdiff_of_subset (p4Q2PZ37ASU_bad_subset m hm),
    p4Q2PZ37ASU_even_card,h]

def p4Q2PZ37ASU_tuple (H m : ℕ) (v : Vtx H) (k : Link H → NIdx m) :
    Fin 6 → NIdx m := fun j => k (Star H v (p4Q2PZ37ASU_slots.symm j))

local notation "Tuple" => p4Q2PZ37ASU_tuple

theorem p4Q2PZ37ASU_tuple_even (H m : ℕ) (hm : 2 ≤ m) (v : Vtx H)
    (k : ↥(Keep H m hm)) : Tuple H m v k.val ∈ ET m := by
  classical
  have hk := ((p4Q2PZ37ASS_kept_mem H m hm k.val).mp k.property).1
  have hc := (p4Q2PZ37ASL_mem H m k.val).mp hk
  unfold p4Q2PZ37ASB_closedPatterns at hc
  have hb := (Finset.mem_filter.mp hc).2
  have hv := congrFun hb v
  unfold p4Q2PZ37ASU_evenTuples p4Q2PZ37ASU_evenPatterns
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  change (∑ j : Fin 6, NP H m k.val (Star H v (p4Q2PZ37ASU_slots.symm j))) = 0
  calc
    _ = ∑ s : Slot, NP H m k.val (Star H v s) :=
      Fintype.sum_equiv p4Q2PZ37ASU_slots.symm _ _ (fun _ => rfl)
    _ = _ := (p4Q2PZ37ASU_star_boundary H v (NP H m k.val)).trans hv

theorem p4Q2PZ37ASU_tuple_allowed (H m : ℕ) (hm : 2 ≤ m) (v : Vtx H)
    (k : ↥(Keep H m hm)) : Tuple H m v k.val ∈ Allowed6 m hm := by
  classical
  unfold p4Q2PZ37ASU_allowed
  apply Finset.mem_sdiff.mpr
  refine ⟨p4Q2PZ37ASU_tuple_even H m hm v k,?_⟩
  intro h
  unfold p4Q2PZ37ASU_badSet at h
  obtain ⟨d,_,he⟩ := Finset.mem_image.mp h
  apply p4Q2PZ37AST_restriction_ne_bad H m hm v k d
  funext s
  have hs := congrFun he (S6 s)
  simpa only [p4Q2PZ37ASU_bad6,p4Q2PZ37ASU_tuple,Equiv.symm_apply_apply] using hs.symm

def p4Q2PZ37ASU_restrict (H m : ℕ) (hm : 2 ≤ m) (k : ↥(Keep H m hm)) :
    ↥(CS H 0) → ↥(Allowed6 m hm) :=
  fun v => ⟨Tuple H m v.val k.val,p4Q2PZ37ASU_tuple_allowed H m hm v.val k⟩

theorem p4Q2PZ37ASU_restrict_injective (H m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (p4Q2PZ37ASU_restrict H m hm) := by
  intro k l h
  apply Subtype.ext
  funext e
  obtain ⟨v,s,hs⟩ := p4Q2PZ37AST_cover H e
  have he := congrArg (fun x : ↥(CS H 0) → ↥(Allowed6 m hm) => (x v).val (S6 s)) h
  change k.val (Star H v.val (p4Q2PZ37ASU_slots.symm (S6 s))) =
    l.val (Star H v.val (p4Q2PZ37ASU_slots.symm (S6 s))) at he
  rw [Equiv.symm_apply_apply,hs] at he
  exact he

theorem p4Q2PZ37ASU_kept_card_le (H m : ℕ) (hm : 2 ≤ m) :
    (Keep H m hm).card ≤ (p4Q2PZ37ASU_E6 m-3)^(4*(H+1)^3) := by
  classical
  have h := Fintype.card_le_of_injective _ (p4Q2PZ37ASU_restrict_injective H m hm)
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    p4Q2PZ37ASU_allowed_card,p4Q2PZ37AST_black_card] at h
  exact h

theorem p4Q2PZ37ASU_rank_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) ≤ (p4Q2PZ37ASU_E6 m-3)^(4*(H+1)^3) :=
  (p4Q2PZ37ASS_rank_le_kept H beta hb m hm).trans
    (p4Q2PZ37ASU_kept_card_le H m hm)

theorem p4Q2PZ37ASU_count_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r ≤
      ((((p4Q2PZ37ASU_E6 m-3)^(4*(H+1)^3) : ℕ)) : ℝ≥0∞) := by
  have h := p4Q2PZ37ASU_rank_le H beta hb m hm
  exact (p4Q2PZ37ASH_count_le_span H beta hb basis rho he m r hr hc).trans (by exact_mod_cast h)

/-- Excluding the imaginary-square index at every link guarantees that
no eligible ASS rewrite remains, while all degrees stay even. -/
def p4Q2PZ37ASU_safe (m : ℕ) (hm : 2 ≤ m) : Finset (NIdx m) := by
  classical
  exact (p4Q2PZ37ASR_evenSet m).erase (Sq m hm 1)

local notation "Safe" => p4Q2PZ37ASU_safe

theorem p4Q2PZ37ASU_safe_card (m : ℕ) (hm : 2 ≤ m) :
    (Safe m hm).card = Mlt m 0-1 := by
  classical
  have hs : Sq m hm 1 ∈ p4Q2PZ37ASR_evenSet m := by
    unfold p4Q2PZ37ASR_evenSet
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change (2:F) = 0
    decide
  unfold p4Q2PZ37ASU_safe
  rw [Finset.card_erase_of_mem hs,p4Q2PZ37ASR_even_card]

theorem p4Q2PZ37ASU_safe_mem_kept (H m : ℕ) (hm : 2 ≤ m)
    (u : Link H → ↥(Safe m hm)) : (fun e => (u e).val) ∈ Keep H m hm := by
  classical
  have hs : ∀ e : Link H, (u e).val ≠ Sq m hm 1 ∧
      (u e).val ∈ p4Q2PZ37ASR_evenSet m := by
    intro e
    have he := (u e).property
    unfold p4Q2PZ37ASU_safe at he
    exact Finset.mem_erase.mp he
  apply (p4Q2PZ37ASS_kept_mem H m hm _).mpr
  constructor
  · apply (p4Q2PZ37ASL_mem H m _).mpr
    have hz : NP H m (fun e => (u e).val) = 0 := by
      funext e
      exact p4Q2PZ37ASR_even_degree m ⟨(u e).val,(hs e).2⟩
    rw [hz]
    simp [p4Q2PZ37ASB_closedPatterns]
  · intro a ha
    exact (hs a).1 ha.1

def p4Q2PZ37ASU_safeFamily (H m : ℕ) (hm : 2 ≤ m) :
    (Link H → ↥(Safe m hm)) → ↥(Keep H m hm) :=
  fun u => ⟨fun e => (u e).val,p4Q2PZ37ASU_safe_mem_kept H m hm u⟩

theorem p4Q2PZ37ASU_safeFamily_injective (H m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (p4Q2PZ37ASU_safeFamily H m hm) := by
  intro u w h
  funext e
  apply Subtype.ext
  exact congrArg (fun k : ↥(Keep H m hm) => k.val e) h

theorem p4Q2PZ37ASU_kept_card_ge (H m : ℕ) (hm : 2 ≤ m) :
    (Mlt m 0-1)^(24*(H+1)^3) ≤ (Keep H m hm).card := by
  classical
  have h := Fintype.card_le_of_injective _ (p4Q2PZ37ASU_safeFamily_injective H m hm)
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
    Fintype.card_eq_nat_card,p4Q2PZ37ASD_link_card,p4Q2PZ37ASU_safe_card] at h
  exact h

theorem p4Q2PZ37ASU_kept_card_ge_eight (H m : ℕ) (hm : 2 ≤ m) :
    8^(24*(H+1)^3) ≤ (Keep H m hm).card := by
  have h := p4Q2PZ37ASL_local_ge_degree m 2 0 hm (by decide)
  have h8 : 8 ≤ Mlt m 0-1 := by omega
  exact (Nat.pow_le_pow_left h8 _).trans (p4Q2PZ37ASU_kept_card_ge H m hm)

private theorem p4Q2PZ37ASU_lt_two_pow (n : ℕ) : n < (2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- Fixed a*q^H budgets cannot bound the literal retained-index count
uniformly. This is not a lower bound on the physical span rank. -/
theorem p4Q2PZ37ASU_exponential_obstruction (a q H m : ℕ)
    (hH : a+q ≤ H) (hm : 2 ≤ m) : a*q^H < (Keep H m hm).card := by
  have ha : a ≤ H := by omega
  have hq : q ≤ H := by omega
  have hlin : a+q*H ≤ H+H*H :=
    Nat.add_le_add ha (Nat.mul_le_mul_right H hq)
  have hquad : H+H*H ≤ (H+1)^3 := by
    calc
      _ = H*(H+1) := by ring
      _ ≤ (H+1)*(H+1) := Nat.mul_le_mul_right _ (by omega)
      _ = (H+1)^2 := by ring
      _ = (H+1)^2*1 := (mul_one _).symm
      _ ≤ (H+1)^2*(H+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hpow : 0 < (H+1)^3 := by positivity
  have hd : a+q*H+1 ≤ 24*(H+1)^3 := by omega
  have hp : 0 < (2:ℕ)^(a+q*H) := by positivity
  have hstrict : (2:ℕ)^(a+q*H) < (2:ℕ)^(a+q*H+1) := by
    rw [pow_succ]
    omega
  calc
    a*q^H ≤ 2^a*(2^q)^H :=
      Nat.mul_le_mul (le_of_lt (p4Q2PZ37ASU_lt_two_pow a))
        (Nat.pow_le_pow_left (le_of_lt (p4Q2PZ37ASU_lt_two_pow q)) H)
    _ = 2^(a+q*H) := by rw [pow_add,pow_mul]
    _ < 2^(a+q*H+1) := hstrict
    _ ≤ 2^(24*(H+1)^3) := pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) hd
    _ ≤ 8^(24*(H+1)^3) := Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 8) _
    _ ≤ _ := p4Q2PZ37ASU_kept_card_ge_eight H m hm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_noLoop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_back_ne
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_star_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_incidence_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_star_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_slots
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_pattern
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_evenPatterns
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_oddCount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_evenTuples
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_E6
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_fiber_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_weighted_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_oddCount_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_even_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_bad6
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_bad_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_bad_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_badSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_allowed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_bad_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_allowed_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_tuple
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_tuple_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_tuple_allowed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_restrict_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_kept_card_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_rank_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_count_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_safe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_safe_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_safe_mem_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_safeFamily
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_safeFamily_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_kept_card_ge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_kept_card_ge_eight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASU_exponential_obstruction
