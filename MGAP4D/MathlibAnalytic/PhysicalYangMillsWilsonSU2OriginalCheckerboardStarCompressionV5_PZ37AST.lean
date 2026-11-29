import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalMultiVertexGaugeReductionV5_PZ37ASS
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! AST R2A: actual checkerboard colors, volume anchor family, six-slot local forbidden-pattern product upper bound for global ASS kept indices. No uniform spectral budget asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37AST_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37AST_two_pos

local instance p4Q2PZ37AST_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37AST_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37AST_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37AST_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37AST_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37AST_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37AST_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37AST_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37AST_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37AST_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37AST_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37AST_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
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

/-- Reduction from the genuine even side length to the field of two elements. -/
def p4Q2PZ37AST_parityHom (H : ℕ) : ZMod (Side H) →+* F :=
  ZMod.castHom (show 2 ∣ Side H from ⟨H+1,rfl⟩) F

def p4Q2PZ37AST_color (H : ℕ) (v : Vtx H) : F :=
  ∑ j : PeriodicHypercubicAxis, p4Q2PZ37AST_parityHom H (v.val j)

local notation "Color" => p4Q2PZ37AST_color

/-- Every actual spatial positive shift changes the checkerboard color. -/
theorem p4Q2PZ37AST_color_shift (H : ℕ) (v : Vtx H) (d : Dir) :
    Color H (Shift H v d) = Color H v + 1 := by
  classical
  unfold p4Q2PZ37AST_color
  simp only [periodicHypercubicEvenSpatialSliceShift_coe,
    periodicHypercubicShift_apply,map_add,Finset.sum_add_distrib]
  have h : (∑ j : PeriodicHypercubicAxis,
      p4Q2PZ37AST_parityHom H (if j = d.val then 1 else 0)) = 1 := by
    calc
      _ = ∑ j : PeriodicHypercubicAxis, if j = d.val then (1 : F) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j = d.val
        · rw [if_pos hj,if_pos hj,map_one]
        · rw [if_neg hj,if_neg hj,map_zero]
      _ = _ := by simp
  rw [h]

private theorem p4Q2PZ37AST_color_cases (x : F) : x = 0 ∨ x = 1 := by
  have h : ∀ y : F, y = 0 ∨ y = 1 := by decide
  exact h x

def p4Q2PZ37AST_colorSet (H : ℕ) (c : F) : Finset (Vtx H) := by
  classical
  exact Finset.univ.filter (fun v => Color H v = c)

local notation "CS" => p4Q2PZ37AST_colorSet

theorem p4Q2PZ37AST_color_mem (H : ℕ) (c : F) (v : Vtx H) :
    v ∈ CS H c ↔ Color H v = c := by
  classical
  simp [p4Q2PZ37AST_colorSet]

theorem p4Q2PZ37AST_colorCard_le (H : ℕ) (c : F) :
    (CS H c).card ≤ (CS H (c+1)).card := by
  classical
  let f : ↥(CS H c) → ↥(CS H (c+1)) := fun v =>
    ⟨Shift H v.val Axis1,(p4Q2PZ37AST_color_mem H (c+1) _).mpr (by
      rw [p4Q2PZ37AST_color_shift,(p4Q2PZ37AST_color_mem H c v.val).mp v.property])⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply p4Q2PZ37ASQ_shift_injective H Axis1
    exact congrArg (fun z : ↥(CS H (c+1)) => z.val) h
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem p4Q2PZ37AST_colorCard_eq (H : ℕ) :
    (CS H 0).card = (CS H 1).card := by
  have h0 := p4Q2PZ37AST_colorCard_le H 0
  have h1 := p4Q2PZ37AST_colorCard_le H 1
  rw [show (0 : F)+1 = 1 from by decide] at h0
  rw [show (1 : F)+1 = 0 from by decide] at h1
  omega

theorem p4Q2PZ37AST_colorCard_sum (H : ℕ) :
    (CS H 0).card + (CS H 1).card = Nat.card (Vtx H) := by
  classical
  have he : CS H 1 = Finset.univ.filter (fun v : Vtx H => ¬ Color H v = 0) := by
    ext v
    rw [p4Q2PZ37AST_color_mem]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rcases p4Q2PZ37AST_color_cases (Color H v) with h | h
    · rw [h]; decide
    · rw [h]; decide
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Vtx H))) (fun v => Color H v = 0)
  rw [← he,Finset.card_univ,Fintype.card_eq_nat_card] at h
  exact h

theorem p4Q2PZ37AST_black_card (H : ℕ) :
    (CS H 0).card = 4*(H+1)^3 := by
  have h := p4Q2PZ37AST_colorCard_sum H
  have he := p4Q2PZ37AST_colorCard_eq H
  rw [p4Q2PZ37ASD_vertex_card] at h
  omega


/-- One outgoing anchor per black vertex, using the actual ASS direction. -/
def p4Q2PZ37AST_anchor (H : ℕ) (v : ↥(CS H 0)) : Link H :=
  (v.val,Axis1)

def p4Q2PZ37AST_anchors (H : ℕ) : Finset (Link H) := by
  classical
  exact Finset.univ.image (p4Q2PZ37AST_anchor H)

theorem p4Q2PZ37AST_anchor_injective (H : ℕ) :
    Function.Injective (p4Q2PZ37AST_anchor H) := by
  intro x y h
  apply Subtype.ext
  exact congrArg (fun e : Link H => e.1) h

theorem p4Q2PZ37AST_anchors_card (H : ℕ) :
    (p4Q2PZ37AST_anchors H).card = 4*(H+1)^3 := by
  classical
  unfold p4Q2PZ37AST_anchors
  rw [Finset.card_image_of_injective _ (p4Q2PZ37AST_anchor_injective H),
    Finset.card_univ,Fintype.card_coe,p4Q2PZ37AST_black_card]

theorem p4Q2PZ37AST_anchors_remote (H : ℕ) :
    ∀ a ∈ p4Q2PZ37AST_anchors H, ∀ e ∈ p4Q2PZ37AST_anchors H,
      e ≠ a → p4Q2PZ37ASQ_remote H a e := by
  classical
  intro a ha e he hn
  unfold p4Q2PZ37AST_anchors at ha he
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp he
  constructor
  · intro h
    exact hn (Prod.ext h rfl)
  · intro h
    have hv := (p4Q2PZ37AST_color_mem H 0 v.val).mp v.property
    have hw := (p4Q2PZ37AST_color_mem H 0 w.val).mp w.property
    have hc := congrArg (Color H) h
    change Color H (Shift H w.val Axis1) = Color H v.val at hc
    rw [p4Q2PZ37AST_color_shift,hw,hv,zero_add] at hc
    exact one_ne_zero hc

/-- Actual predecessor of a spatial vertex, without changing the carrier. -/
def p4Q2PZ37AST_back (H : ℕ) (v : Vtx H) (d : Dir) : Vtx H :=
  ⟨fun j => v.val j - if j = d.val then 1 else 0,by
    have hn : (0 : PeriodicHypercubicAxis) ≠ d.val := Ne.symm d.property
    simpa [periodicHypercubicEvenOnPrimaryReflectionPlane,hn] using v.property⟩

local notation "Back" => p4Q2PZ37AST_back

theorem p4Q2PZ37AST_shift_back (H : ℕ) (v : Vtx H) (d : Dir) :
    Shift H (Back H v d) d = v := by
  apply Subtype.ext
  funext j
  change periodicHypercubicShift (Side H) (Back H v d).val d.val j = v.val j
  rw [periodicHypercubicShift_apply]
  change v.val j - (if j = d.val then 1 else 0) +
    (if j = d.val then 1 else 0) = v.val j
  exact sub_add_cancel _ _

theorem p4Q2PZ37AST_back_shift (H : ℕ) (v : Vtx H) (d : Dir) :
    Back H (Shift H v d) d = v := by
  apply p4Q2PZ37ASQ_shift_injective H d
  change Shift H (Back H (Shift H v d) d) d = Shift H v d
  exact p4Q2PZ37AST_shift_back H (Shift H v d) d

/-- Six slots at a black vertex: three outgoing, three incoming. -/
def p4Q2PZ37AST_star (H : ℕ) (v : Vtx H) (s : Slot) : Link H :=
  if s.1 then (v,s.2) else (Back H v s.2,s.2)

local notation "Star" => p4Q2PZ37AST_star

theorem p4Q2PZ37AST_star_out (H : ℕ) (v : Vtx H) (d : Dir) :
    Star H v (true,d) = (v,d) := by rfl

theorem p4Q2PZ37AST_star_in (H : ℕ) (v : Vtx H) (d : Dir) :
    Star H v (false,d) = (Back H v d,d) := by rfl

/-- Every incident link occurs in the six slots, even at the smallest
periodic volume where opposite geometric directions may share a neighbor. -/
theorem p4Q2PZ37AST_incident_slot (H : ℕ) (v : Vtx H) (e : Link H)
    (he : e.1 = v ∨ Shift H e.1 e.2 = v) :
    ∃ s : Slot, Star H v s = e := by
  rcases he with hs | ht
  · refine ⟨(true,e.2),?_⟩
    rw [p4Q2PZ37AST_star_out,← hs]
  · refine ⟨(false,e.2),?_⟩
    rw [p4Q2PZ37AST_star_in,← ht,p4Q2PZ37AST_back_shift]

/-- Every actual link is assigned to a black endpoint. -/
theorem p4Q2PZ37AST_cover (H : ℕ) (e : Link H) :
    ∃ v : ↥(CS H 0), ∃ s : Slot, Star H v.val s = e := by
  rcases p4Q2PZ37AST_color_cases (Color H e.1) with h | h
  · exact ⟨⟨e.1,(p4Q2PZ37AST_color_mem H 0 e.1).mpr h⟩,
      (true,e.2),p4Q2PZ37AST_star_out H e.1 e.2⟩
  · have hc : Color H (Shift H e.1 e.2) = 0 := by
      rw [p4Q2PZ37AST_color_shift,h]
      decide
    refine ⟨⟨Shift H e.1 e.2,(p4Q2PZ37AST_color_mem H 0 _).mpr hc⟩,(false,e.2),?_⟩
    rw [p4Q2PZ37AST_star_in,p4Q2PZ37AST_back_shift]

theorem p4Q2PZ37AST_star_card : Fintype.card Slot = 6 := by
  rw [Fintype.card_prod,Fintype.card_bool,p4Q2PZ37ASQ_direction_card]

/-- Local pattern with just one outgoing imaginary-square factor. Such
patterns cannot occur in the globally irreducible ASS generating set. -/
def p4Q2PZ37AST_bad (m : ℕ) (hm : 2 ≤ m) (d : Dir) : Slot → NIdx m :=
  fun s => if s = (true,d) then Sq m hm 1 else Z m

local notation "Bad" => p4Q2PZ37AST_bad

theorem p4Q2PZ37AST_bad_inj (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (Bad m hm) := by
  intro d e h
  by_contra hne
  have he := congrFun h (true,d)
  change Bad m hm d (true,d) = Bad m hm e (true,d) at he
  have hp : (true,d) ≠ (true,e) := by
    intro hp
    exact hne (congrArg (fun s : Slot => s.2) hp)
  unfold p4Q2PZ37AST_bad at he
  rw [if_pos rfl,if_neg hp] at he
  exact p4Q2PZ37ASS_square_nonconstant m hm 1 he

def p4Q2PZ37AST_badSet (m : ℕ) (hm : 2 ≤ m) : Finset (Slot → NIdx m) := by
  classical
  exact Finset.univ.image (Bad m hm)

def p4Q2PZ37AST_allowed (m : ℕ) (hm : 2 ≤ m) : Finset (Slot → NIdx m) := by
  classical
  exact Finset.univ \ p4Q2PZ37AST_badSet m hm

local notation "Allowed" => p4Q2PZ37AST_allowed

theorem p4Q2PZ37AST_bad_card (m : ℕ) (hm : 2 ≤ m) :
    (p4Q2PZ37AST_badSet m hm).card = 3 := by
  classical
  unfold p4Q2PZ37AST_badSet
  rw [Finset.card_image_of_injective _ (p4Q2PZ37AST_bad_inj m hm),
    Finset.card_univ,p4Q2PZ37ASQ_direction_card]

/-- Exact local cardinality after removing the three forbidden star
patterns, before imposing the other parity constraints. -/
theorem p4Q2PZ37AST_allowed_card (m : ℕ) (hm : 2 ≤ m) :
    (Allowed m hm).card = (Tot m)^6-3 := by
  classical
  unfold p4Q2PZ37AST_allowed
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
    Fintype.card_fun,p4Q2PZ37AST_star_card,p4Q2PZ37AST_bad_card,
    p4Q2PZ37ASJ_local_card,← p4Q2PZ37ASM_total_card]

theorem p4Q2PZ37AST_restriction_ne_bad (H m : ℕ) (hm : 2 ≤ m)
    (v : Vtx H) (k : ↥(Keep H m hm)) (d : Dir) :
    (fun s : Slot => k.val (Star H v s)) ≠ Bad m hm d := by
  intro he
  have hk := (p4Q2PZ37ASS_kept_mem H m hm k.val).mp k.property
  apply hk.2 (v,d)
  constructor
  · have hs := congrFun he (true,d)
    change k.val (Star H v (true,d)) = Bad m hm d (true,d) at hs
    rw [p4Q2PZ37AST_star_out,p4Q2PZ37AST_bad,if_pos rfl] at hs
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
    change k.val (Star H v s) = Bad m hm d s at hf
    rw [hs,p4Q2PZ37AST_bad,if_neg hn] at hf
    exact hf

theorem p4Q2PZ37AST_restriction_allowed (H m : ℕ) (hm : 2 ≤ m)
    (v : Vtx H) (k : ↥(Keep H m hm)) :
    (fun s : Slot => k.val (Star H v s)) ∈ Allowed m hm := by
  classical
  unfold p4Q2PZ37AST_allowed
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro he
  unfold p4Q2PZ37AST_badSet at he
  obtain ⟨d,_,hd⟩ := Finset.mem_image.mp he
  exact p4Q2PZ37AST_restriction_ne_bad H m hm v k d hd.symm

/-- Inject the literal globally reduced survivor indices into local star
tuples. No independence of monomials or physical projected generators. -/
def p4Q2PZ37AST_restrict (H m : ℕ) (hm : 2 ≤ m)
    (k : ↥(Keep H m hm)) : ↥(CS H 0) → ↥(Allowed m hm) :=
  fun v => ⟨fun s => k.val (Star H v.val s),
    p4Q2PZ37AST_restriction_allowed H m hm v.val k⟩

theorem p4Q2PZ37AST_restrict_injective (H m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (p4Q2PZ37AST_restrict H m hm) := by
  intro k k' h
  apply Subtype.ext
  funext e
  obtain ⟨v,s,hs⟩ := p4Q2PZ37AST_cover H e
  have he := congrArg (fun x : ↥(CS H 0) → ↥(Allowed m hm) => (x v).val s) h
  change k.val (Star H v.val s) = k'.val (Star H v.val s) at he
  rw [hs] at he
  exact he

/-- Direct multiplicative upper bound on the whole retained generating
set. Other parity constraints may reduce the count further. -/
theorem p4Q2PZ37AST_kept_card_le (H m : ℕ) (hm : 2 ≤ m) :
    (Keep H m hm).card ≤ ((Tot m)^6-3)^(4*(H+1)^3) := by
  classical
  have h := Fintype.card_le_of_injective _ (p4Q2PZ37AST_restrict_injective H m hm)
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    p4Q2PZ37AST_allowed_card,p4Q2PZ37AST_black_card] at h
  exact h

theorem p4Q2PZ37AST_rank_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) ≤ ((Tot m)^6-3)^(4*(H+1)^3) :=
  (p4Q2PZ37ASS_rank_le_kept H beta hb m hm).trans (p4Q2PZ37AST_kept_card_le H m hm)

theorem p4Q2PZ37AST_count_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r ≤
      (((((Tot m)^6-3)^(4*(H+1)^3)) : ℕ) : ℝ≥0∞) := by
  have h := p4Q2PZ37AST_rank_le H beta hb m hm
  exact (p4Q2PZ37ASH_count_le_span H beta hb basis rho he m r hr hc).trans (by exact_mod_cast h)

/-- Pairwise-remote genuine anchor family now has volume-proportional size. -/
theorem p4Q2PZ37AST_rank_anchor_volume (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) + (2^(4*(H+1)^3)-1) ≤ (NS H m).card := by
  have h := p4Q2PZ37ASS_rank_product_discount H beta hb m hm
    (p4Q2PZ37AST_anchors H) ∅ (p4Q2PZ37AST_anchors_remote H) (by simp)
  rw [p4Q2PZ37AST_anchors_card] at h
  simp only [Finset.card_empty,pow_zero,mul_one] at h
  exact h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_parityHom
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_color
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_color_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_colorSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_color_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_colorCard_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_colorCard_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_colorCard_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_black_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_anchor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_anchors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_anchor_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_anchors_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_anchors_remote
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_back
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_shift_back
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_back_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_star
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_star_out
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_star_in
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_incident_slot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_star_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_bad
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_bad_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_badSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_allowed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_bad_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_allowed_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_restriction_ne_bad
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_restriction_allowed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_restrict_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_kept_card_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_rank_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_count_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AST_rank_anchor_volume
