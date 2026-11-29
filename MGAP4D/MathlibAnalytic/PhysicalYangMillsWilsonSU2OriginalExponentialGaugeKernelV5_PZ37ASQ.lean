import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalIndependentGaugeKernelDirectionsV5_PZ37ASP
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! ASQ R3A: anchored products of actual quadratic normal-survivor factors, remote-link binary probes, exponential independent gauge differences. No uniform spectral budget asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASQ_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASQ_two_pos

local instance p4Q2PZ37ASQ_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASQ_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASQ_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASQ_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASQ_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASQ_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASQ_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASQ_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASQ_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASQ_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ASQ_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ASQ_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance



local notation "C" => p4Q2PZ37ASO_coord
local notation "QK" => p4Q2PZ35B_quaternionK
local notation "Dir" => PeriodicHypercubicEvenSpatialDirection
/-- The actual link has neither endpoint at the anchor source vertex. -/
def p4Q2PZ37ASQ_remote (H : ℕ) (a e : Link H) : Prop :=
  e.1 ≠ a.1 ∧ Shift H e.1 e.2 ≠ a.1

local instance p4Q2PZ37ASQ_remoteDecidable (H : ℕ) (a e : Link H) :
    Decidable (p4Q2PZ37ASQ_remote H a e) := by
  unfold p4Q2PZ37ASQ_remote
  infer_instance

/-- The spectators need not form a matching: they only avoid the one
vertex at which the anchor gauge acts. -/
def p4Q2PZ37ASQ_remoteSet (H : ℕ) (a : Link H) : Finset (Link H) :=
  Finset.univ.filter (p4Q2PZ37ASQ_remote H a)

theorem p4Q2PZ37ASQ_remote_spec (H : ℕ) (a : Link H) :
    ∀ e ∈ p4Q2PZ37ASQ_remoteSet H a, p4Q2PZ37ASQ_remote H a e := by
  intro e he
  change e ∈ Finset.univ.filter (p4Q2PZ37ASQ_remote H a) at he
  exact (Finset.mem_filter.mp he).2

def p4Q2PZ37ASQ_bitCoord (b : Bool) : Fin 3 := if b then 1 else 0

def p4Q2PZ37ASQ_bitPoint (b : Bool) : G := if b then QK else 1

local notation "bc" => p4Q2PZ37ASQ_bitCoord
local notation "bp" => p4Q2PZ37ASQ_bitPoint

theorem p4Q2PZ37ASQ_coord_one_zero : (C 0 (1 : G))^2 = 1 := by
  norm_num [p4Q2PZ37ASO_coord,p4Q2PZ37ASI_liftCoord,
    p4Q2PZ37ASJ_smallCoord,p4Q2PZ37ARZ_coord]

theorem p4Q2PZ37ASQ_coord_one_one : (C 1 (1 : G))^2 = 0 := by
  norm_num [p4Q2PZ37ASO_coord,p4Q2PZ37ASI_liftCoord,
    p4Q2PZ37ASJ_smallCoord,p4Q2PZ37ARZ_coord]

theorem p4Q2PZ37ASQ_coord_K_zero : (C 0 QK)^2 = 0 := by
  change ((p4Q2PZ35A_pauliQ2 0 0).re)^2 = 0
  norm_num [p4Q2PZ35A_pauliQ2]

theorem p4Q2PZ37ASQ_coord_K_one : (C 1 QK)^2 = 1 := by
  change ((p4Q2PZ35A_pauliQ2 0 0).im)^2 = 1
  norm_num [p4Q2PZ35A_pauliQ2]

theorem p4Q2PZ37ASQ_bit_eval (u v : Bool) :
    (C (bc u) (bp v))^2 = if u = v then 1 else 0 := by
  cases u <;> cases v <;>
    simp [p4Q2PZ37ASQ_bitCoord,p4Q2PZ37ASQ_bitPoint,
      p4Q2PZ37ASQ_coord_one_zero,p4Q2PZ37ASQ_coord_one_one,
      p4Q2PZ37ASQ_coord_K_zero,p4Q2PZ37ASQ_coord_K_one]

/-- Genuine degree-two normal indices at the anchor and spectators, zero
elsewhere. Each separate local degree is at most m; no total-degree cap
is substituted for the existing per-link cutoff. -/
def p4Q2PZ37ASQ_index (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → Bool) (q : Fin 3) : Link H → NIdx m :=
  fun e => if e = a then p4Q2PZ37ASO_squareIndex m hm q
    else if he : e ∈ S then p4Q2PZ37ASO_squareIndex m hm (bc (u ⟨e,he⟩))
    else p4Q2PZ37ASO_zeroIndex m

local notation "I" => p4Q2PZ37ASQ_index

theorem p4Q2PZ37ASQ_index_mem (H m : ℕ) (hm : 2 ≤ m) (a : Link H)
    (S : Finset (Link H)) (u : ↥S → Bool) (q : Fin 3) :
    I H m hm a S u q ∈ NS H m := by
  apply (p4Q2PZ37ASL_mem H m _).2
  have he : p4Q2PZ37ASL_pattern H m (I H m hm a S u q) = 0 := by
    funext e
    change (p4Q2PZ37ASJ_degree (I H m hm a S u q e) : ZMod 2) = 0
    unfold p4Q2PZ37ASQ_index
    by_cases ha : e = a
    · rw [if_pos ha]
      change (2 : ZMod 2) = 0
      exact ZMod.natCast_eq_zero_iff_even.mpr (by decide : Even (2 : ℕ))
    · rw [if_neg ha]
      by_cases hs : e ∈ S
      · rw [dif_pos hs]
        change (2 : ZMod 2) = 0
        exact ZMod.natCast_eq_zero_iff_even.mpr (by decide : Even (2 : ℕ))
      · rw [dif_neg hs]
        rfl
  rw [he]
  simp [p4Q2PZ37ASB_closedPatterns]

private theorem p4Q2PZ37ASQ_local_square (m : ℕ) (hm : 2 ≤ m) (q : Fin 3) (g : G) :
    ((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift
      (p4Q2PZ37ASO_squareIndex m hm q))).2.val.map
      (fun j => p4Q2PZ37ARZ_coord j g)).prod = (C q g)^2 := by
  change ((Multiset.map (fun j => p4Q2PZ37ARZ_coord j g)
    (Multiset.map p4Q2PZ37ASI_liftCoord
      (Multiset.map p4Q2PZ37ASJ_smallCoord (q ::ₘ q ::ₘ 0)))).prod) = (C q g)^2
  simp [Multiset.map_cons,Multiset.prod_cons,p4Q2PZ37ASO_coord,pow_two]

private theorem p4Q2PZ37ASQ_local_zero (m : ℕ) (g : G) :
    ((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift
      (p4Q2PZ37ASO_zeroIndex m))).2.val.map
      (fun j => p4Q2PZ37ARZ_coord j g)).prod = 1 := by rfl

def p4Q2PZ37ASQ_term (H : ℕ) (a : Link H) (S : Finset (Link H))
    (u : ↥S → Bool) (q : Fin 3) (e : Link H) (A : Cfg H 2) : ℝ :=
  if e = a then (C q (A e))^2
  else if he : e ∈ S then (C (bc (u ⟨e,he⟩)) (A e))^2 else 1

local notation "Term" => p4Q2PZ37ASQ_term

theorem p4Q2PZ37ASQ_weighted (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (u : ↥S → Bool) (q : Fin 3) (A : Cfg H 2) :
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u q)) A =
      W H 2 beta A * ∏ e : Link H, Term H a S u q e A := by
  classical
  change W H 2 beta A * (∏ e : Link H, ((Lift H m (I H m hm a S u q) e).2.val.map
    (fun j => p4Q2PZ37ARZ_coord j (A e))).prod) = _
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  change ((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift (I H m hm a S u q e))).2.val.map
    (fun j => p4Q2PZ37ARZ_coord j (A e))).prod = _
  unfold p4Q2PZ37ASQ_index p4Q2PZ37ASQ_term
  by_cases ha : e = a
  · rw [if_pos ha,if_pos ha]
    exact p4Q2PZ37ASQ_local_square m hm q (A e)
  · rw [if_neg ha,if_neg ha]
    by_cases hs : e ∈ S
    · rw [dif_pos hs,dif_pos hs]
      exact p4Q2PZ37ASQ_local_square m hm (bc (u ⟨e,hs⟩)) (A e)
    · rw [dif_neg hs,dif_neg hs]
      exact p4Q2PZ37ASQ_local_zero m (A e)

def p4Q2PZ37ASQ_reprGenerator (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (u : ↥S → Bool) (q : Fin 3) :
    ContinuousMap (Cfg H 2) ℝ :=
  ⟨p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u q)),
    p4Q2PZ37ASA_weightedRight_cont H beta m (Lift H m (I H m hm a S u q))⟩

local notation "RG" => p4Q2PZ37ASQ_reprGenerator

def p4Q2PZ37ASQ_generator (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (u : ↥S → Bool) (q : Fin 3) : Y H :=
  p4Q2PZ37ASN_rawFactor H beta m
    ⟨I H m hm a S u q,p4Q2PZ37ASQ_index_mem H m hm a S u q⟩

local notation "B" => p4Q2PZ37ASQ_generator

theorem p4Q2PZ37ASQ_generator_mem (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (u : ↥S → Bool) (q : Fin 3) :
    B H beta m hm a S u q ∈ U H beta m := by
  apply Submodule.subset_span
  exact ⟨⟨I H m hm a S u q,p4Q2PZ37ASQ_index_mem H m hm a S u q⟩,rfl⟩

theorem p4Q2PZ37ASQ_generator_toLp (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (u : ↥S → Bool) (q : Fin 3) :
    ContinuousMap.toLp 2 (Mu H 2) ℝ (RG H beta m hm a S u q) = B H beta m hm a S u q := by
  rfl

theorem p4Q2PZ37ASQ_remote_fixed (H : ℕ) (a e : Link H) (he : p4Q2PZ37ASQ_remote H a e)
    (A : Cfg H 2) : GT H 2 (p4Q2PZ37ASO_gamma H a) A e = A e := by
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply]
  rcases he with ⟨hs,ht⟩
  simp [p4Q2PZ37ASO_gamma,hs,ht]

theorem p4Q2PZ37ASQ_weighted_swap (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → Bool) (A : Cfg H 2) :
    RG H beta m hm a S u 0 (GT H 2 (p4Q2PZ37ASO_gamma H a) A) =
      RG H beta m hm a S u 1 A := by
  change p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 0))
      (GT H 2 (p4Q2PZ37ASO_gamma H a) A) =
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 1)) A
  rw [p4Q2PZ37ASQ_weighted,p4Q2PZ37ASQ_weighted,
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  unfold p4Q2PZ37ASQ_term
  by_cases he : e = a
  · subst e
    rw [if_pos rfl,if_pos rfl]
    exact p4Q2PZ37ASO_square_swap H a A
  · rw [if_neg he,if_neg he]
    by_cases hs : e ∈ S
    · rw [dif_pos hs,dif_pos hs,p4Q2PZ37ASQ_remote_fixed H a e (hS e hs) A]
    · rw [dif_neg hs,dif_neg hs]

theorem p4Q2PZ37ASQ_pull_swap (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → Bool) :
    Pull H 2 (p4Q2PZ37ASO_gamma H a) (B H beta m hm a S u 0) =
      B H beta m hm a S u 1 := by
  let gamma := p4Q2PZ37ASO_gamma H a
  have hp := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 gamma
  have h0 : (fun A => B H beta m hm a S u 0 A) =ᵐ[Mu H 2] RG H beta m hm a S u 0 := by
    rw [← p4Q2PZ37ASQ_generator_toLp]
    exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (Mu H 2) _
  have h1 : (fun A => B H beta m hm a S u 1 A) =ᵐ[Mu H 2] RG H beta m hm a S u 1 := by
    rw [← p4Q2PZ37ASQ_generator_toLp]
    exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (Mu H 2) _
  have hpb : (fun A => Pull H 2 gamma (B H beta m hm a S u 0) A) =ᵐ[Mu H 2]
      (fun A => B H beta m hm a S u 0 (GT H 2 gamma A)) :=
    Lp.coeFn_compMeasurePreserving _ hp
  have hcomp := hp.quasiMeasurePreserving.ae_eq h0
  apply Lp.ext
  filter_upwards [hpb,hcomp,h1] with A ha hb hc
  calc
    _ = B H beta m hm a S u 0 (GT H 2 gamma A) := ha
    _ = RG H beta m hm a S u 0 (GT H 2 gamma A) := hb
    _ = RG H beta m hm a S u 1 A := p4Q2PZ37ASQ_weighted_swap H beta m hm a S hS u A
    _ = _ := hc.symm

def p4Q2PZ37ASQ_difference (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (u : ↥S → Bool) : Y H :=
  B H beta m hm a S u 1 - B H beta m hm a S u 0

local notation "F" => p4Q2PZ37ASQ_difference

theorem p4Q2PZ37ASQ_difference_raw (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (u : ↥S → Bool) :
    F H beta m hm a S u ∈ U H beta m :=
  (U H beta m).sub_mem (p4Q2PZ37ASQ_generator_mem H beta m hm a S u 1)
    (p4Q2PZ37ASQ_generator_mem H beta m hm a S u 0)

theorem p4Q2PZ37ASQ_difference_gauge (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → Bool) : F H beta m hm a S u ∈ D H := by
  unfold p4Q2PZ37ASN_gaugeDifferences
  apply Submodule.subset_span
  refine ⟨(p4Q2PZ37ASO_gamma H a,B H beta m hm a S u 0),?_⟩
  change Pull H 2 (p4Q2PZ37ASO_gamma H a) (B H beta m hm a S u 0) -
    B H beta m hm a S u 0 = F H beta m hm a S u
  rw [p4Q2PZ37ASQ_pull_swap H beta m hm a S hS u]
  rfl

def p4Q2PZ37ASQ_repr (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (u : ↥S → Bool) :
    ContinuousMap (Cfg H 2) ℝ :=
  RG H beta m hm a S u 1 - RG H beta m hm a S u 0

local notation "R" => p4Q2PZ37ASQ_repr

theorem p4Q2PZ37ASQ_repr_toLp (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (u : ↥S → Bool) :
    ContinuousMap.toLp 2 (Mu H 2) ℝ (R H beta m hm a S u) = F H beta m hm a S u := by
  unfold p4Q2PZ37ASQ_repr p4Q2PZ37ASQ_difference
  rw [map_sub,p4Q2PZ37ASQ_generator_toLp,p4Q2PZ37ASQ_generator_toLp]

/-- Actual configurations probe all bit assignments on the untouched links,
while the anchor is fixed to quaternion K. -/
def p4Q2PZ37ASQ_probe (H : ℕ) (a : Link H) (S : Finset (Link H))
    (v : ↥S → Bool) : Cfg H 2 :=
  fun e => if e = a then QK else if he : e ∈ S then bp (v ⟨e,he⟩) else 1

local notation "Probe" => p4Q2PZ37ASQ_probe

theorem p4Q2PZ37ASQ_anchor_term (H : ℕ) (a : Link H) (S : Finset (Link H))
    (u v : ↥S → Bool) (q : Fin 3) :
    Term H a S u q a (Probe H a S v) = (C q QK)^2 := by
  have hp : Probe H a S v a = QK := by
    unfold p4Q2PZ37ASQ_probe
    exact if_pos rfl
  unfold p4Q2PZ37ASQ_term
  rw [if_pos rfl,hp]

theorem p4Q2PZ37ASQ_spectator_term (H : ℕ) (a : Link H) (S : Finset (Link H))
    (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) (u v : ↥S → Bool) (q : Fin 3) (e : ↥S) :
    Term H a S u q e.val (Probe H a S v) = if u e = v e then 1 else 0 := by
  have hne : e.val ≠ a := by
    intro h
    exact (hS e.val e.property).1 (congrArg (fun z : Link H => z.1) h)
  have hp : Probe H a S v e.val = bp (v e) := by
    unfold p4Q2PZ37ASQ_probe
    rw [if_neg hne,dif_pos e.property]
  unfold p4Q2PZ37ASQ_term
  rw [if_neg hne,dif_pos e.property,hp]
  exact p4Q2PZ37ASQ_bit_eval (u e) (v e)

theorem p4Q2PZ37ASQ_probe_prod_zero (H : ℕ) (a : Link H) (S : Finset (Link H))
    (u v : ↥S → Bool) :
    (∏ e : Link H, Term H a S u 0 e (Probe H a S v)) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  rw [p4Q2PZ37ASQ_anchor_term,p4Q2PZ37ASQ_coord_K_zero]

theorem p4Q2PZ37ASQ_probe_prod_one (H : ℕ) (a : Link H) (S : Finset (Link H))
    (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) (u v : ↥S → Bool) :
    (∏ e : Link H, Term H a S u 1 e (Probe H a S v)) = if u = v then 1 else 0 := by
  classical
  by_cases huv : u = v
  · subst u
    rw [if_pos rfl]
    calc
      _ = ∏ _e : Link H, (1 : ℝ) := by
        apply Finset.prod_congr rfl
        intro e _
        by_cases ha : e = a
        · subst e
          rw [p4Q2PZ37ASQ_anchor_term,p4Q2PZ37ASQ_coord_K_one]
        · by_cases hs : e ∈ S
          · have ht := p4Q2PZ37ASQ_spectator_term H a S hS v v 1 ⟨e,hs⟩
            simpa using ht
          · unfold p4Q2PZ37ASQ_term
            rw [if_neg ha,dif_neg hs]
      _ = _ := by simp
  · rw [if_neg huv]
    have hn : ∃ e : ↥S, u e ≠ v e := by
      by_contra h
      apply huv
      funext e
      by_contra he
      exact h ⟨e,he⟩
    obtain ⟨e,he⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ e.val)
    rw [p4Q2PZ37ASQ_spectator_term H a S hS u v 1 e,if_neg he]

theorem p4Q2PZ37ASQ_repr_eval (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u v : ↥S → Bool) :
    R H beta m hm a S u (Probe H a S v) =
      W H 2 beta (Probe H a S v) * (if u = v then 1 else 0) := by
  change p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 1))
      (Probe H a S v) -
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a S u 0))
      (Probe H a S v) = _
  rw [p4Q2PZ37ASQ_weighted,p4Q2PZ37ASQ_weighted,
    p4Q2PZ37ASQ_probe_prod_one H a S hS u v,
    p4Q2PZ37ASQ_probe_prod_zero H a S u v,mul_zero,sub_zero]

/-- Each of the 2^|S| genuine orbit differences is distinguished by a
different genuine configuration. Pointwise separation is transferred by
injectivity of the continuous representative map, not by evaluating L2
equivalence classes at a point. -/
theorem p4Q2PZ37ASQ_independent (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    LinearIndependent ℝ (F H beta m hm a S) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc v
  let T0 : ContinuousMap (Cfg H 2) ℝ →L[ℝ] Y H :=
    ContinuousMap.toLp 2 (Mu H 2) ℝ
  have ht : Function.Injective T0 :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (Mu H 2)
  have he : (∑ u : ↥S → Bool, c u • R H beta m hm a S u) = 0 := by
    apply ht
    rw [map_sum,map_zero]
    simpa only [map_smul,T0,p4Q2PZ37ASQ_repr_toLp] using hc
  have hh := congrArg (fun f : ContinuousMap (Cfg H 2) ℝ => f (Probe H a S v)) he
  change (∑ u : ↥S → Bool, c u • R H beta m hm a S u) (Probe H a S v) = 0 at hh
  rw [ContinuousMap.sum_apply] at hh
  simp only [ContinuousMap.smul_apply,smul_eq_mul,p4Q2PZ37ASQ_repr_eval H beta m hm a S hS] at hh
  let w := W H 2 beta (Probe H a S v)
  have hs : (∑ u : ↥S → Bool, c u * (w * (if u = v then 1 else 0))) = c v * w := by
    calc
      _ = ∑ u : ↥S → Bool, if u = v then c v * w else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : u = v
        · subst u
          simp
        · simp [hu]
      _ = _ := by simp
  change (∑ u : ↥S → Bool, c u * (w * (if u = v then 1 else 0))) = 0 at hh
  rw [hs] at hh
  exact (mul_eq_zero.mp hh).resolve_right
    (ne_of_gt (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_pos H 2 beta (Probe H a S v)))

def p4Q2PZ37ASQ_family (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e)
    (u : ↥S → Bool) : DG H beta m :=
  ⟨⟨F H beta m hm a S u,p4Q2PZ37ASQ_difference_raw H beta m hm a S u⟩,
    p4Q2PZ37ASQ_difference_gauge H beta m hm a S hS u⟩

theorem p4Q2PZ37ASQ_family_independent (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    LinearIndependent ℝ (p4Q2PZ37ASQ_family H beta m hm a S hS) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply (Fintype.linearIndependent_iff.mp
    (p4Q2PZ37ASQ_independent H beta m hm a S hS)) c
  let L0 : ↥(DG H beta m) →ₗ[ℝ] Y H :=
    (U H beta m).subtype.comp (DG H beta m).subtype
  have he := congrArg L0 hc
  rw [map_sum,map_zero] at he
  have hmap (u : ↥S → Bool) :
      L0 (p4Q2PZ37ASQ_family H beta m hm a S hS u) = F H beta m hm a S u := rfl
  simpa only [map_smul,hmap] using he

theorem p4Q2PZ37ASQ_gauge_dim (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) (S : Finset (Link H)) (hS : ∀ e ∈ S, p4Q2PZ37ASQ_remote H a e) :
    2^S.card ≤ Module.finrank ℝ (DG H beta m) := by
  classical
  letI : Module.Finite ℝ (U H beta m) := (p4Q2PZ37ASN_raw_finite H beta m).some
  have h := (p4Q2PZ37ASQ_family_independent H beta m hm a S hS).fintype_card_le_finrank
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at h
  exact h

/-- Shift in a fixed spatial direction is injective on the actual torus. -/
theorem p4Q2PZ37ASQ_shift_injective (H : ℕ) (d : Dir) :
    Function.Injective (fun v : Vtx H => Shift H v d) := by
  intro x y h
  apply Subtype.ext
  funext j
  have hh := congrArg (fun v : Vtx H => v.1 j) h
  by_cases hj : j = d.1
  · have he : x.1 j + (1 : ZMod (PeriodicHypercubicEvenSideLength H)) =
        y.1 j + 1 := by
      simpa only [periodicHypercubicEvenSpatialSliceShift_coe,
        periodicHypercubicShift_apply,if_pos hj] using hh
    exact add_right_cancel he
  · simpa only [periodicHypercubicEvenSpatialSliceShift_coe,
      periodicHypercubicShift_apply,if_neg hj,add_zero] using hh

def p4Q2PZ37ASQ_incidentSet (H : ℕ) (a : Link H) : Finset (Link H) :=
  Finset.univ.filter (fun e => ¬ p4Q2PZ37ASQ_remote H a e)

theorem p4Q2PZ37ASQ_direction_card : Fintype.card Dir = 3 := by
  let e : Dir ≃ Fin 3 :=
    { toFun := fun d => ⟨d.1.val - 1, by
        have hd := d.1.isLt
        change d.1.val < 4 at hd
        omega⟩
      invFun := fun i => ⟨⟨i.val + 1, by
        have hi := i.isLt
        change i.val + 1 < 4
        omega⟩, by
        intro h
        have hh := congrArg Fin.val h
        change i.val + 1 = 0 at hh
        omega⟩
      left_inv := by
        intro d
        have hd : d.1.val ≠ 0 := by
          intro h
          apply d.2
          apply Fin.ext
          exact h
        apply Subtype.ext
        apply Fin.ext
        change d.1.val - 1 + 1 = d.1.val
        omega
      right_inv := by
        intro i
        apply Fin.ext
        change i.val + 1 - 1 = i.val
        omega }
  exact (Fintype.card_congr e).trans (by simp)

/-- At most three outgoing and three incoming genuine oriented links. -/
theorem p4Q2PZ37ASQ_incident_le_six (H : ℕ) (a : Link H) :
    (p4Q2PZ37ASQ_incidentSet H a).card ≤ 6 := by
  classical
  let f : ↥(p4Q2PZ37ASQ_incidentSet H a) → Bool × Dir :=
    fun e => (if e.val.1 = a.1 then true else false,e.val.2)
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hd : x.val.2 = y.val.2 := congrArg (fun z : Bool × Dir => z.2) h
    have hb : (if x.val.1 = a.1 then true else false) =
        (if y.val.1 = a.1 then true else false) := congrArg (fun z : Bool × Dir => z.1) h
    have hx : ¬ p4Q2PZ37ASQ_remote H a x.val := by
      have hx' := x.property
      change x.val ∈ Finset.univ.filter (fun e : Link H => ¬ p4Q2PZ37ASQ_remote H a e) at hx'
      exact (Finset.mem_filter.mp hx').2
    have hy : ¬ p4Q2PZ37ASQ_remote H a y.val := by
      have hy' := y.property
      change y.val ∈ Finset.univ.filter (fun e : Link H => ¬ p4Q2PZ37ASQ_remote H a e) at hy'
      exact (Finset.mem_filter.mp hy').2
    have hv : x.val.1 = y.val.1 := by
      by_cases hxs : x.val.1 = a.1
      · by_cases hys : y.val.1 = a.1
        · exact hxs.trans hys.symm
        · simp [hxs,hys] at hb
      · by_cases hys : y.val.1 = a.1
        · simp [hxs,hys] at hb
        · have hxt : Shift H x.val.1 x.val.2 = a.1 := by
            by_contra hn
            exact hx ⟨hxs,hn⟩
          have hyt : Shift H y.val.1 y.val.2 = a.1 := by
            by_contra hn
            exact hy ⟨hys,hn⟩
          apply p4Q2PZ37ASQ_shift_injective H x.val.2
          change Shift H x.val.1 x.val.2 = Shift H y.val.1 x.val.2
          calc
            _ = a.1 := hxt
            _ = Shift H y.val.1 y.val.2 := hyt.symm
            _ = Shift H y.val.1 x.val.2 := congrArg (fun d : Dir => Shift H y.val.1 d) hd.symm
    exact Prod.ext hv hd
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_bool,p4Q2PZ37ASQ_direction_card] at h
  exact h

theorem p4Q2PZ37ASQ_remote_card (H : ℕ) (a : Link H) :
    24*(H+1)^3 - 6 ≤ (p4Q2PZ37ASQ_remoteSet H a).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Link H))) (p4Q2PZ37ASQ_remote H a)
  change (p4Q2PZ37ASQ_remoteSet H a).card +
    (p4Q2PZ37ASQ_incidentSet H a).card = (Finset.univ : Finset (Link H)).card at h
  rw [Finset.card_univ,Fintype.card_eq_nat_card,p4Q2PZ37ASD_link_card] at h
  have hi := p4Q2PZ37ASQ_incident_le_six H a
  omega

/-- Explicit volume-exponential lower bound, for the same per-link cutoff. -/
theorem p4Q2PZ37ASQ_gauge_dim_numeric (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    2^(24*(H+1)^3-6) ≤ Module.finrank ℝ (DG H beta m) := by
  let v : Vtx H := ⟨fun _ => 0,by simp [periodicHypercubicEvenOnPrimaryReflectionPlane]⟩
  let a : Link H := (v,⟨1,by decide⟩)
  have h := p4Q2PZ37ASQ_gauge_dim H beta m hm a
    (p4Q2PZ37ASQ_remoteSet H a) (p4Q2PZ37ASQ_remote_spec H a)
  have hc := p4Q2PZ37ASQ_remote_card H a
  exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hc).trans h

theorem p4Q2PZ37ASQ_rank_discount (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ)
    (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) + 2^(24*(H+1)^3-6) ≤
      Module.finrank ℝ (U H beta m) := by
  exact (add_le_add le_rfl (p4Q2PZ37ASQ_gauge_dim_numeric H beta m hm)).trans
    (p4Q2PZ37ASN_rank_add_gauge_le_raw H beta hb m)

theorem p4Q2PZ37ASQ_count_discount (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r + ((2^(24*(H+1)^3-6) : ℕ) : ℝ≥0∞) ≤
      (Module.finrank ℝ (U H beta m) : ℝ≥0∞) := by
  have h := p4Q2PZ37ASN_count_add_gauge_le_raw H beta hb basis rho he m r hr hc
  have hd : ((2^(24*(H+1)^3-6) : ℕ) : ℝ≥0∞) ≤
      (Module.finrank ℝ (DG H beta m) : ℝ≥0∞) := by
    exact_mod_cast p4Q2PZ37ASQ_gauge_dim_numeric H beta m hm
  exact (add_le_add le_rfl hd).trans h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_remote
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_remoteSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_remote_spec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_bitCoord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_bitPoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_coord_one_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_coord_one_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_coord_K_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_coord_K_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_bit_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_index_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_term
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_reprGenerator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_generator_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_generator_toLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_remote_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_weighted_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_pull_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_difference_raw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_difference_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_repr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_repr_toLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_probe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_anchor_term
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_spectator_term
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_probe_prod_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_probe_prod_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_repr_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_independent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_family_independent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_gauge_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_shift_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_incidentSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_direction_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_incident_le_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_remote_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_gauge_dim_numeric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_rank_discount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASQ_count_discount
