import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalExponentialGaugeKernelV5_PZ37ASQ
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! ASR R2A: direct projected-generator quotient by genuine anchor-gauge pairs, arbitrary even normal spectators, exact deleted-index cardinality. No uniform spectral budget asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASR_two_pos : 0 < (2 : ℕ) := by decide

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Cfg" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceConfiguration
local notation "Mu" => periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
local notation "K" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonal
local notation "Phys" => PeriodicHypercubicEvenSpecialUnitaryTransferWordPhysicalHilbert
local notation "Emb" => periodicHypercubicEvenSpecialUnitaryPhysicalExcitationL2LinearIsometry
local notation "Step" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonalTransferOperator
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator
local notation "Raw" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2
local notation "Kernel" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel
local notation "L" => periodicHypercubicEvenSpatialSliceLinkList
local notation "NK" => p4Q2PZ37ARA_normalizedKernel
local notation "h2" => p4Q2PZ37ASR_two_pos

local instance p4Q2PZ37ASR_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASR_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASR_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASR_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASR_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASR_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASR_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASR_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASR_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASR_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ASR_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ASR_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance




local notation "C" => p4Q2PZ37ASO_coord
local notation "P" => p4Q2PZ37ASN_project
local notation "Proj" => p4Q2PZ37ASH_rightProjected
local notation "Mlt" => p4Q2PZ37ASL_localMultiplicity
local notation "Deg" => p4Q2PZ37ASJ_degree
local notation "Sq" => p4Q2PZ37ASO_squareIndex
local notation "Z" => p4Q2PZ37ASO_zeroIndex

/-- All even local normal forms, not just the two binary probe factors. -/
def p4Q2PZ37ASR_evenSet (m : ℕ) : Finset (NIdx m) := by
  classical
  exact Finset.univ.filter (fun k : NIdx m => (Deg k : ZMod 2) = 0)

local notation "E" => p4Q2PZ37ASR_evenSet

theorem p4Q2PZ37ASR_even_card (m : ℕ) : (E m).card = Mlt m 0 := by
  rfl

theorem p4Q2PZ37ASR_even_degree (m : ℕ) (k : ↥(E m)) :
    (Deg k.val : ZMod 2) = 0 := by
  classical
  have h := k.property
  change k.val ∈ Finset.univ.filter (fun j : NIdx m => (Deg j : ZMod 2) = 0) at h
  exact (Finset.mem_filter.mp h).2

/-- Actual local monomial after the two verified coordinate lifts. -/
def p4Q2PZ37ASR_eval (m : ℕ) (k : NIdx m) (g : G) : ℝ :=
  ((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift k)).2.val.map
    (fun j => p4Q2PZ37ARZ_coord j g)).prod

local notation "Ev" => p4Q2PZ37ASR_eval

theorem p4Q2PZ37ASR_eval_square (m : ℕ) (hm : 2 ≤ m) (q : Fin 3) (g : G) :
    Ev m (Sq m hm q) g = (C q g)^2 := by
  change ((Multiset.map (fun j => p4Q2PZ37ARZ_coord j g)
    (Multiset.map p4Q2PZ37ASI_liftCoord
      (Multiset.map p4Q2PZ37ASJ_smallCoord (q ::ₘ q ::ₘ 0)))).prod) = (C q g)^2
  simp [Multiset.map_cons,Multiset.prod_cons,p4Q2PZ37ASO_coord,pow_two]

theorem p4Q2PZ37ASR_eval_zero (m : ℕ) (g : G) :
    Ev m (Z m) g = 1 := by rfl

theorem p4Q2PZ37ASR_square_ne (m : ℕ) (hm : 2 ≤ m) :
    Sq m hm 0 ≠ Sq m hm 1 := by
  intro h
  have he := congrArg (fun k : NIdx m => Ev m k (1 : G)) h
  change Ev m (Sq m hm 0) (1 : G) = Ev m (Sq m hm 1) (1 : G) at he
  rw [p4Q2PZ37ASR_eval_square,p4Q2PZ37ASR_eval_square,
    p4Q2PZ37ASQ_coord_one_zero,p4Q2PZ37ASQ_coord_one_one] at he
  exact one_ne_zero he

/-- Use an arbitrary even normal index at each remote spectator. All other
incident links are constant. Only the anchor real/imaginary square differs. -/
def p4Q2PZ37ASR_index (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → ↥(E m)) (q : Fin 3) : Link H → NIdx m :=
  fun e => if e = a then Sq m hm q
    else if he : e ∈ S then (u ⟨e,he⟩).val else Z m

local notation "I" => p4Q2PZ37ASR_index

theorem p4Q2PZ37ASR_index_anchor (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → ↥(E m)) (q : Fin 3) :
    I H m hm a S u q a = Sq m hm q := by
  unfold p4Q2PZ37ASR_index
  exact if_pos rfl

theorem p4Q2PZ37ASR_index_mem (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → ↥(E m)) (q : Fin 3) :
    I H m hm a S u q ∈ NS H m := by
  apply (p4Q2PZ37ASL_mem H m _).2
  have he : p4Q2PZ37ASL_pattern H m (I H m hm a S u q) = 0 := by
    funext e
    change (Deg (I H m hm a S u q e) : ZMod 2) = 0
    unfold p4Q2PZ37ASR_index
    by_cases ha : e = a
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

theorem p4Q2PZ37ASR_index_injective (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) (q : Fin 3) :
    Function.Injective (fun u : ↥S → ↥(E m) => I H m hm a S u q) := by
  intro u v h
  funext e
  apply Subtype.ext
  have hn : e.val ≠ a := by
    intro he
    exact (hS e.val e.property).1 (congrArg (fun z : Link H => z.1) he)
  have he := congrFun h e.val
  change I H m hm a S u q e.val = I H m hm a S v q e.val at he
  unfold p4Q2PZ37ASR_index at he
  rw [if_neg hn,if_neg hn,dif_pos e.property,dif_pos e.property] at he
  exact he

/-- The actual weighted normal generator, expanded only into its original
local monomial products. -/
theorem p4Q2PZ37ASR_weighted (H : ℕ) (beta : ℝ) (m : ℕ)
    (k : Link H → NIdx m) (A : Cfg H 2) :
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m k) A =
      W H 2 beta A * ∏ e : Link H, Ev m (k e) (A e) := by
  rfl

theorem p4Q2PZ37ASR_weighted_swap (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → ↥(E m)) (A : Cfg H 2) :
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 0))
      (GT H 2 (p4Q2PZ37ASO_gamma H a) A) =
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 1)) A := by
  rw [p4Q2PZ37ASR_weighted,p4Q2PZ37ASR_weighted,
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  unfold p4Q2PZ37ASR_index
  by_cases he : e = a
  · subst e
    rw [if_pos rfl,if_pos rfl,p4Q2PZ37ASR_eval_square,p4Q2PZ37ASR_eval_square]
    exact p4Q2PZ37ASO_square_swap H a A
  · rw [if_neg he,if_neg he]
    by_cases hs : e ∈ S
    · rw [dif_pos hs,p4Q2PZ37ASQ_remote_fixed H a e (hS e hs) A]
    · rw [dif_neg hs,p4Q2PZ37ASR_eval_zero,p4Q2PZ37ASR_eval_zero]

/-- Exact unprojected Haar L2 class of an original normal index. -/
def p4Q2PZ37ASR_raw (H : ℕ) (beta : ℝ) (m : ℕ)
    (k : Link H → NIdx m) : Y H :=
  p4Q2PZ37ASA_rightLp H beta m (Lift H m k)

local notation "B" => p4Q2PZ37ASR_raw

theorem p4Q2PZ37ASR_raw_ae (H : ℕ) (beta : ℝ) (m : ℕ) (k : Link H → NIdx m) :
    (fun A => B H beta m k A) =ᵐ[Mu H 2]
      p4Q2PZ37ASA_weightedRight H beta m (Lift H m k) := by
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (Mu H 2)
    ⟨p4Q2PZ37ASA_weightedRight H beta m (Lift H m k),
      p4Q2PZ37ASA_weightedRight_cont H beta m (Lift H m k)⟩

theorem p4Q2PZ37ASR_pull_swap (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → ↥(E m)) :
    Pull H 2 (p4Q2PZ37ASO_gamma H a) (B H beta m (I H m hm a S u 0)) =
      B H beta m (I H m hm a S u 1) := by
  let gamma := p4Q2PZ37ASO_gamma H a
  have hp := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 gamma
  have h0 := p4Q2PZ37ASR_raw_ae H beta m (I H m hm a S u 0)
  have h1 := p4Q2PZ37ASR_raw_ae H beta m (I H m hm a S u 1)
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
    _ = p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 1)) A :=
      p4Q2PZ37ASR_weighted_swap H beta m hm a S hS u A
    _ = _ := hc.symm

/-- Gauge-identical projected generators; no independence assumption on
either the whole raw family or the deleted subfamily is needed. -/
theorem p4Q2PZ37ASR_project_pair (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) (S : Finset (Link H))
    (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) (u : ↥S → ↥(E m)) :
    Proj H beta hb m (Lift H m (I H m hm a S u 1)) =
      Proj H beta hb m (Lift H m (I H m hm a S u 0)) := by
  calc
    _ = P H beta hb (B H beta m (I H m hm a S u 1)) :=
      (p4Q2PZ37ASN_project_right H beta hb m (Lift H m (I H m hm a S u 1))).symm
    _ = P H beta hb (Pull H 2 (p4Q2PZ37ASO_gamma H a) (B H beta m (I H m hm a S u 0))) :=
      congrArg (P H beta hb) (p4Q2PZ37ASR_pull_swap H beta m hm a S hS u).symm
    _ = P H beta hb (B H beta m (I H m hm a S u 0)) :=
      p4Q2PZ37ASN_project_gauge H beta hb (p4Q2PZ37ASO_gamma H a) _
    _ = _ := p4Q2PZ37ASN_project_right H beta hb m (Lift H m (I H m hm a S u 0))

/-- Delete only the imaginary-square side of every proved pair. -/
def p4Q2PZ37ASR_deleted (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) : Finset (Link H → NIdx m) := by
  classical
  exact Finset.univ.image (fun u : ↥S → ↥(E m) => I H m hm a S u 1)

local notation "Del" => p4Q2PZ37ASR_deleted

def p4Q2PZ37ASR_kept (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) : Finset (Link H → NIdx m) := by
  classical
  exact NS H m \ Del H m hm a S

local notation "Keep" => p4Q2PZ37ASR_kept

theorem p4Q2PZ37ASR_deleted_subset (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) : Del H m hm a S ⊆ NS H m := by
  classical
  intro k hk
  unfold p4Q2PZ37ASR_deleted at hk
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hk
  exact p4Q2PZ37ASR_index_mem H m hm a S u 1

theorem p4Q2PZ37ASR_real_kept (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → ↥(E m)) :
    I H m hm a S u 0 ∈ Keep H m hm a S := by
  classical
  unfold p4Q2PZ37ASR_kept
  apply Finset.mem_sdiff.mpr
  refine ⟨p4Q2PZ37ASR_index_mem H m hm a S u 0,?_⟩
  intro h
  unfold p4Q2PZ37ASR_deleted at h
  obtain ⟨v,_,he⟩ := Finset.mem_image.mp h
  have ha := congrFun he a
  change I H m hm a S v 1 a = I H m hm a S u 0 a at ha
  rw [p4Q2PZ37ASR_index_anchor,p4Q2PZ37ASR_index_anchor] at ha
  exact p4Q2PZ37ASR_square_ne m hm ha.symm

theorem p4Q2PZ37ASR_deleted_card (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    (Del H m hm a S).card = (Mlt m 0)^S.card := by
  classical
  unfold p4Q2PZ37ASR_deleted
  rw [Finset.card_image_of_injective _ (p4Q2PZ37ASR_index_injective H m hm a S hS 1),
    Finset.card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
    p4Q2PZ37ASR_even_card]

theorem p4Q2PZ37ASR_kept_card (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    (Keep H m hm a S).card = (NS H m).card - (Mlt m 0)^S.card := by
  classical
  unfold p4Q2PZ37ASR_kept
  rw [Finset.card_sdiff_of_subset (p4Q2PZ37ASR_deleted_subset H m hm a S),
    p4Q2PZ37ASR_deleted_card H m hm a S hS]

/-- The reduced family generates exactly the same physical excitation span.
This is a direct image-generator quotient, not subtraction of an
unverified raw-span dimension. -/
theorem p4Q2PZ37ASR_span_eq_kept (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) (S : Finset (Link H))
    (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    V H beta hb m = Submodule.span ℝ (Set.range
      (fun k : ↥(Keep H m hm a S) => Proj H beta hb m (Lift H m k.val))) := by
  classical
  rw [p4Q2PZ37ASK_span_eq_normalSurvivors H beta hb m]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨k,rfl⟩
    by_cases hd : k.val ∈ Del H m hm a S
    · unfold p4Q2PZ37ASR_deleted at hd
      obtain ⟨u,_,he⟩ := Finset.mem_image.mp hd
      have hk := p4Q2PZ37ASR_real_kept H m hm a S u
      refine Submodule.subset_span ⟨⟨I H m hm a S u 0,hk⟩,?_⟩
      change Proj H beta hb m (Lift H m (I H m hm a S u 0)) =
        Proj H beta hb m (Lift H m k.val)
      rw [← he]
      exact (p4Q2PZ37ASR_project_pair H beta hb m hm a S hS u).symm
    · have hk : k.val ∈ Keep H m hm a S := by
        unfold p4Q2PZ37ASR_kept
        exact Finset.mem_sdiff.mpr ⟨k.property,hd⟩
      exact Submodule.subset_span ⟨⟨k.val,hk⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro y ⟨k,rfl⟩
    have hk : k.val ∈ NS H m := by
      have he := k.property
      change k.val ∈ NS H m \ Del H m hm a S at he
      exact (Finset.mem_sdiff.mp he).1
    exact Submodule.subset_span ⟨⟨k.val,hk⟩,rfl⟩

theorem p4Q2PZ37ASR_rank_le_kept (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) (S : Finset (Link H))
    (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    Module.finrank ℝ (V H beta hb m) ≤ (Keep H m hm a S).card := by
  classical
  rw [p4Q2PZ37ASR_span_eq_kept H beta hb m hm a S hS]
  simpa only [Fintype.card_coe] using
    (finrank_range_le_card (R := ℝ)
      (fun k : ↥(Keep H m hm a S) => Proj H beta hb m (Lift H m k.val)))

theorem p4Q2PZ37ASR_rank_add_deleted (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) (S : Finset (Link H))
    (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    Module.finrank ℝ (V H beta hb m) + (Mlt m 0)^S.card ≤ (NS H m).card := by
  classical
  have h := p4Q2PZ37ASR_rank_le_kept H beta hb m hm a S hS
  have hc : (Keep H m hm a S).card + (Del H m hm a S).card = (NS H m).card := by
    unfold p4Q2PZ37ASR_kept
    exact Finset.card_sdiff_add_card_eq_card (p4Q2PZ37ASR_deleted_subset H m hm a S)
  rw [p4Q2PZ37ASR_deleted_card H m hm a S hS] at hc
  omega

/-- At least all nine degree-two even normal forms can be used at every
remote link. The exact local even count is retained in the main result. -/
theorem p4Q2PZ37ASR_even_ge_nine (m : ℕ) (hm : 2 ≤ m) :
    9 ≤ Mlt m 0 := by
  exact p4Q2PZ37ASL_local_ge_degree m 2 0 hm (by decide)

theorem p4Q2PZ37ASR_rank_numeric (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) + (Mlt m 0)^(24*(H+1)^3-6) ≤ (NS H m).card := by
  let v : Vtx H := ⟨fun _ => 0,by simp [periodicHypercubicEvenOnPrimaryReflectionPlane]⟩
  let a : Link H := (v,⟨1,by decide⟩)
  let S := p4Q2PZ37ASQ_remoteSet H a
  have h := p4Q2PZ37ASR_rank_add_deleted H beta hb m hm a S (p4Q2PZ37ASQ_remote_spec H a)
  have hc := p4Q2PZ37ASQ_remote_card H a
  have hp : 0 < Mlt m 0 := by
    have he := p4Q2PZ37ASR_even_ge_nine m hm
    omega
  have hd : (Mlt m 0)^(24*(H+1)^3-6) ≤ (Mlt m 0)^S.card :=
    Nat.pow_le_pow_right hp hc
  exact (add_le_add le_rfl hd).trans h

theorem p4Q2PZ37ASR_count_numeric (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r + (((Mlt m 0)^(24*(H+1)^3-6) : ℕ) : ℝ≥0∞) ≤
      ((NS H m).card : ℝ≥0∞) := by
  have h := p4Q2PZ37ASR_rank_numeric H beta hb m hm
  have hs := p4Q2PZ37ASH_count_le_span H beta hb basis rho he m r hr hc
  calc
    _ ≤ (Module.finrank ℝ (V H beta hb m) : ℝ≥0∞) +
        (((Mlt m 0)^(24*(H+1)^3-6) : ℕ) : ℝ≥0∞) := add_le_add hs le_rfl
    _ = ((Module.finrank ℝ (V H beta hb m) + (Mlt m 0)^(24*(H+1)^3-6) : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_add]
    _ ≤ _ := by exact_mod_cast h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_evenSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_even_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_even_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_eval_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_eval_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_square_ne
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_index_anchor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_index_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_index_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_weighted_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_raw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_raw_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_pull_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_project_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_deleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_deleted_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_real_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_deleted_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_kept_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_span_eq_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_rank_le_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_rank_add_deleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_even_ge_nine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_rank_numeric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASR_count_numeric
