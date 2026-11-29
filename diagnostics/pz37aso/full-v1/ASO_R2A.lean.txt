import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGaugeOrbitKernelV5_PZ37ASN
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! ASO R2A: actual quadratic gauge-orbit difference in the finite raw span. No new axioms or uniform spectral budget. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASO_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASO_two_pos

local instance p4Q2PZ37ASO_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASO_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASO_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASO_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASO_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASO_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASO_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASO_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASO_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASO_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ASO_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ASO_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance

/-- Every actual spatial edge has distinct endpoints. -/
theorem p4Q2PZ37ASO_no_loop (H : ℕ) (l : Link H) :
    Shift H l.1 l.2 ≠ l.1 := by
  intro he
  have hh := congrArg (fun v : Vtx H => v.1 l.2.1) he
  have ha : l.1.1 l.2.1 + (1 : ZMod (PeriodicHypercubicEvenSideLength H)) =
      l.1.1 l.2.1 := by
    simpa only [periodicHypercubicEvenSpatialSliceShift_coe,
      periodicHypercubicShift_apply, if_pos rfl] using hh
  have hz : (1 : ZMod (PeriodicHypercubicEvenSideLength H)) = 0 :=
    add_left_cancel (ha.trans (add_zero _).symm)
  have hs := ZMod.one_eq_zero_iff.mp hz
  change 2 * (H + 1) = 1 at hs
  omega

/-- A genuine single-vertex quaternion K action, reusing the verified SU(2) carrier. -/
def p4Q2PZ37ASO_gamma (H : ℕ) (l : Link H) : Gauge H 2 :=
  fun v => if v = l.1 then p4Q2PZ35B_quaternionK else 1

def p4Q2PZ37ASO_coord (q : Fin 3) (g : G) : ℝ :=
  p4Q2PZ37ARZ_coord (p4Q2PZ37ASI_liftCoord (p4Q2PZ37ASJ_smallCoord q)) g

local notation "C" => p4Q2PZ37ASO_coord

theorem p4Q2PZ37ASO_square_swap (H : ℕ) (l : Link H) (A : Cfg H 2) :
    (C 0 (GT H 2 (p4Q2PZ37ASO_gamma H l) A l))^2 = (C 1 (A l))^2 := by
  have hl : GT H 2 (p4Q2PZ37ASO_gamma H l) A l =
      p4Q2PZ35B_quaternionK * A l := by
    rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply]
    simp [p4Q2PZ37ASO_gamma,p4Q2PZ37ASO_no_loop H l]
  rw [hl]
  change (((p4Q2PZ35A_pauliQ2 * (A l : Mat)) 0 0).re)^2 =
    (((A l : Mat) 0 0).im)^2
  simp [p4Q2PZ35A_pauliQ2,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re]

def p4Q2PZ37ASO_zeroIndex (m : ℕ) : NIdx m :=
  Sum.inl ⟨⟨0,Nat.zero_lt_succ m⟩,Sym.nil⟩

def p4Q2PZ37ASO_squareIndex (m : ℕ) (hm : 2 ≤ m) (q : Fin 3) : NIdx m :=
  Sum.inl ⟨⟨2,by omega⟩,Sym.cons q (Sym.cons q Sym.nil)⟩

def p4Q2PZ37ASO_index (H m : ℕ) (hm : 2 ≤ m) (l : Link H) (q : Fin 3) :
    Link H → NIdx m :=
  fun e => if e = l then p4Q2PZ37ASO_squareIndex m hm q else p4Q2PZ37ASO_zeroIndex m

local notation "I" => p4Q2PZ37ASO_index

theorem p4Q2PZ37ASO_index_mem (H m : ℕ) (hm : 2 ≤ m) (l : Link H) (q : Fin 3) :
    I H m hm l q ∈ NS H m := by
  apply (p4Q2PZ37ASL_mem H m _).2
  have he : p4Q2PZ37ASL_pattern H m (I H m hm l q) = 0 := by
    funext e
    change (p4Q2PZ37ASJ_degree (I H m hm l q e) : ZMod 2) = 0
    by_cases h : e = l
    · simp [p4Q2PZ37ASO_index,h,p4Q2PZ37ASO_squareIndex,p4Q2PZ37ASJ_degree]
      exact ZMod.natCast_eq_zero_iff_even.mpr (by decide : Even (2 : ℕ))
    · simp [p4Q2PZ37ASO_index,h,p4Q2PZ37ASO_zeroIndex,p4Q2PZ37ASJ_degree]
  rw [he]
  simp [p4Q2PZ37ASB_closedPatterns]

/-- The original ASA weighted factor, not a substitute polynomial carrier. -/
theorem p4Q2PZ37ASO_weighted (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) (q : Fin 3) (A : Cfg H 2) :
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm l q)) A =
      W H 2 beta A * (C q (A l))^2 := by
  classical
  change W H 2 beta A * (∏ e : Link H, ((Lift H m (I H m hm l q) e).2.val.map
    (fun j => p4Q2PZ37ARZ_coord j (A e))).prod) = _
  have he (e : Link H) :
      ((Lift H m (I H m hm l q) e).2.val.map
        (fun j => p4Q2PZ37ARZ_coord j (A e))).prod =
        if e = l then (C q (A l))^2 else 1 := by
    by_cases h : e = l
    · subst e
      rw [if_pos rfl]
      have hi : I H m hm l q l = p4Q2PZ37ASO_squareIndex m hm q := by
        unfold p4Q2PZ37ASO_index
        exact if_pos rfl
      change (((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift (I H m hm l q l))).2.val.map
        (fun j => p4Q2PZ37ARZ_coord j (A l))).prod) = (C q (A l))^2
      rw [hi]
      change ((Multiset.map (fun j => p4Q2PZ37ARZ_coord j (A l))
        (Multiset.map p4Q2PZ37ASI_liftCoord
          (Multiset.map p4Q2PZ37ASJ_smallCoord (q ::ₘ q ::ₘ 0)))).prod) = (C q (A l))^2
      simp [Multiset.map_cons,Multiset.prod_cons,p4Q2PZ37ASO_coord,pow_two]
    · rw [if_neg h]
      have hi : I H m hm l q e = p4Q2PZ37ASO_zeroIndex m := by
        unfold p4Q2PZ37ASO_index
        exact if_neg h
      change (((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift (I H m hm l q e))).2.val.map
        (fun j => p4Q2PZ37ARZ_coord j (A e))).prod) = 1
      rw [hi]
      rfl
  simp_rw [he]
  simp

def p4Q2PZ37ASO_generator (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) (q : Fin 3) : Y H :=
  p4Q2PZ37ASN_rawFactor H beta m
    ⟨I H m hm l q,p4Q2PZ37ASO_index_mem H m hm l q⟩

local notation "B" => p4Q2PZ37ASO_generator

theorem p4Q2PZ37ASO_generator_mem (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) (q : Fin 3) : B H beta m hm l q ∈ U H beta m := by
  apply Submodule.subset_span
  exact ⟨⟨I H m hm l q,p4Q2PZ37ASO_index_mem H m hm l q⟩,rfl⟩

theorem p4Q2PZ37ASO_generator_ae (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) (q : Fin 3) :
    (fun A => B H beta m hm l q A) =ᵐ[Mu H 2]
      p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm l q)) := by
  exact ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (Mu H 2)
    ⟨p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm l q)),
      p4Q2PZ37ASA_weightedRight_cont H beta m (Lift H m (I H m hm l q))⟩

/-- The actual Haar pullback sends the real-square generator to the imaginary-square one. -/
theorem p4Q2PZ37ASO_pull_swap (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) :
    Pull H 2 (p4Q2PZ37ASO_gamma H l) (B H beta m hm l 0) = B H beta m hm l 1 := by
  let gamma := p4Q2PZ37ASO_gamma H l
  have hmp := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 gamma
  have h1 : (fun A => Pull H 2 gamma (B H beta m hm l 0) A) =ᵐ[Mu H 2]
      (fun A => B H beta m hm l 0 (GT H 2 gamma A)) :=
    Lp.coeFn_compMeasurePreserving _ hmp
  have h2' := hmp.quasiMeasurePreserving.ae_eq (p4Q2PZ37ASO_generator_ae H beta m hm l 0)
  have h3 := p4Q2PZ37ASO_generator_ae H beta m hm l 1
  apply Lp.ext
  filter_upwards [h1,h2',h3] with A ha hb hc
  calc
    _ = B H beta m hm l 0 (GT H 2 gamma A) := ha
    _ = p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm l 0))
          (GT H 2 gamma A) := hb
    _ = W H 2 beta A * (C 1 (A l))^2 := by
      rw [p4Q2PZ37ASO_weighted,
        periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant,
        p4Q2PZ37ASO_square_swap]
    _ = _ := (p4Q2PZ37ASO_weighted H beta m hm l 1 A).symm.trans hc.symm

def p4Q2PZ37ASO_difference (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) : Y H :=
  B H beta m hm l 1 - B H beta m hm l 0

local notation "F" => p4Q2PZ37ASO_difference

theorem p4Q2PZ37ASO_difference_raw (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) : F H beta m hm l ∈ U H beta m :=
  (U H beta m).sub_mem (p4Q2PZ37ASO_generator_mem H beta m hm l 1)
    (p4Q2PZ37ASO_generator_mem H beta m hm l 0)

theorem p4Q2PZ37ASO_difference_gauge (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) : F H beta m hm l ∈ D H := by
  unfold p4Q2PZ37ASN_gaugeDifferences
  apply Submodule.subset_span
  refine ⟨(p4Q2PZ37ASO_gamma H l,B H beta m hm l 0),?_⟩
  change Pull H 2 (p4Q2PZ37ASO_gamma H l) (B H beta m hm l 0) -
    B H beta m hm l 0 = F H beta m hm l
  rw [p4Q2PZ37ASO_pull_swap]
  rfl

/-- Nonzero as an actual L2 equivalence class, by continuous representatives and full support. -/
theorem p4Q2PZ37ASO_difference_ne_zero (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) : F H beta m hm l ≠ 0 := by
  intro hz
  have he : B H beta m hm l 1 = B H beta m hm l 0 := sub_eq_zero.mp hz
  have h1 := p4Q2PZ37ASO_generator_ae H beta m hm l 1
  have h0 := p4Q2PZ37ASO_generator_ae H beta m hm l 0
  rw [he] at h1
  have hfun := (Continuous.ae_eq_iff_eq (Mu H 2)
    (p4Q2PZ37ASA_weightedRight_cont H beta m (Lift H m (I H m hm l 1)))
    (p4Q2PZ37ASA_weightedRight_cont H beta m (Lift H m (I H m hm l 0)))).mp
      (h1.symm.trans h0)
  let A : Cfg H 2 := fun _ => 1
  have hA := congrFun hfun A
  rw [p4Q2PZ37ASO_weighted,p4Q2PZ37ASO_weighted] at hA
  have hp := periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_pos H 2 beta A
  simp [p4Q2PZ37ASO_coord,p4Q2PZ37ASI_liftCoord,p4Q2PZ37ASJ_smallCoord,
    p4Q2PZ37ARZ_coord,A] at hA
  linarith

/-- Positive dimension of the genuine raw-span gauge-difference comap. -/
theorem p4Q2PZ37ASO_gauge_pos_at_link (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) : 1 ≤ Module.finrank ℝ (DG H beta m) := by
  letI : Module.Finite ℝ (U H beta m) := (p4Q2PZ37ASN_raw_finite H beta m).some
  let b : U H beta m := ⟨F H beta m hm l,p4Q2PZ37ASO_difference_raw H beta m hm l⟩
  have hb : b ∈ DG H beta m := p4Q2PZ37ASO_difference_gauge H beta m hm l
  apply Nat.succ_le_of_lt
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨b,hb⟩,?_⟩
  intro he
  apply p4Q2PZ37ASO_difference_ne_zero H beta m hm l
  exact congrArg (fun x : DG H beta m => x.val.val) he

theorem p4Q2PZ37ASO_gauge_pos (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ Module.finrank ℝ (DG H beta m) := by
  let v : Vtx H := ⟨fun _ => 0,by simp [periodicHypercubicEvenOnPrimaryReflectionPlane]⟩
  let l : Link H := (v,⟨1,by decide⟩)
  exact p4Q2PZ37ASO_gauge_pos_at_link H beta m hm l

theorem p4Q2PZ37ASO_rank_strict (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ)
    (hm : 2 ≤ m) : Module.finrank ℝ (V H beta hb m) + 1 ≤
      Module.finrank ℝ (U H beta m) := by
  have h := p4Q2PZ37ASN_rank_add_gauge_le_raw H beta hb m
  have hp := p4Q2PZ37ASO_gauge_pos H beta m hm
  omega

theorem p4Q2PZ37ASO_count_strict (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r + 1 ≤
      (Module.finrank ℝ (U H beta m) : ℝ≥0∞) := by
  have h := p4Q2PZ37ASN_count_add_gauge_le_raw H beta hb basis rho he m r hr hc
  have hp : (1 : ℝ≥0∞) ≤ (Module.finrank ℝ (DG H beta m) : ℝ≥0∞) := by
    exact_mod_cast p4Q2PZ37ASO_gauge_pos H beta m hm
  exact (add_le_add le_rfl hp).trans h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_no_loop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_gamma
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_coord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_square_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_zeroIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_squareIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_index_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_generator_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_generator_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_pull_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_difference_raw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_difference_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_difference_ne_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_gauge_pos_at_link
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_gauge_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_rank_strict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASO_count_strict
