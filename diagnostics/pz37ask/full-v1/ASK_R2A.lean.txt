import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSphereNormalFormV5_PZ37ASJ
import Mathlib.Tactic

/-!
# P4-Q2-PZ37ASK — literal projected sphere-normal-form span
Use ASJ's certified local coefficients, keeping the actual ASA halfweight
and ASI signed reindexing. A finite product gives a single configuration-
independent global coefficient vector. Nonzero terms retain each link's
parity and do not increase its degree. Transport the equality through the
original Haar L2 map and the actual ASH adjoint projection. Identify the
actual survivor span with the span of the lifted parity-surviving normal
forms, not a replacement model. The unchanged ARW error gate yields a
spectral counting bound. No uniform exponential growth budget is asserted.
-/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASK_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASK_two_pos

local instance p4Q2PZ37ASK_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASK_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASK_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASK_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASK_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASK_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASK_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASK_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASK_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASK_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00

local notation "Gauge" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
local notation "Pull" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugePullbackLinearIsometry
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Idx" => PZ37ARXLocalIndex
local notation "Vtx" => PeriodicHypercubicEvenSpatialSliceVertex
local notation "All" => fun H m : ℕ => Link H → Idx m
local notation "Surv" => p4Q2PZ37ASB_survivors
local notation "Err" => p4Q2PZ37ARW_normalizedError


local notation "J8" => ((Fin 2 × Fin 2) × Bool)
local notation "J4" => (Fin 2 × Bool)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "W" => periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight
local notation "Proj" => p4Q2PZ37ASH_rightProjected
local notation "V" => p4Q2PZ37ASH_survivorSpan



local notation "NIdx" => PZ37ASJNormalIndex
local notation "Normal" => fun H m : ℕ => Link H → NIdx m

/-- Actual ASA indices of sphere normal forms, link by link. -/
def p4Q2PZ37ASK_normalLift (H m : ℕ) (k : Normal H m) : All H m :=
  fun l => p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift (k l))

local notation "Lift" => p4Q2PZ37ASK_normalLift

def p4Q2PZ37ASK_supported (H m : ℕ) (j : All H m) (k : Normal H m) : Prop :=
  ∀ l : Link H, p4Q2PZ37ASJ_degree (k l) ≤ (j l).1.val ∧
    p4Q2PZ37ASJ_degree (k l) % 2 = (j l).1.val % 2

local notation "Supported" => p4Q2PZ37ASK_supported

theorem p4Q2PZ37ASK_lift_degree (H m : ℕ) (k : Normal H m) (l : Link H) :
    (Lift H m k l).1.val = p4Q2PZ37ASJ_degree (k l) := by
  change (p4Q2PZ37ASJ_lift (k l)).1.val = _
  exact p4Q2PZ37ASJ_lift_degree (k l)

theorem p4Q2PZ37ASK_pattern_eq (H m : ℕ) (j : All H m)
    (k : Normal H m) (hs : Supported H m j k) :
    p4Q2PZ37ASB_pattern H m (Lift H m k) = p4Q2PZ37ASB_pattern H m j := by
  funext l
  change ((Lift H m k l).1.val : ZMod 2) = ((j l).1.val : ZMod 2)
  rw [p4Q2PZ37ASK_lift_degree]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (hs l).2

theorem p4Q2PZ37ASK_survives (H m : ℕ) (j : All H m) (k : Normal H m)
    (hj : j ∈ Surv H m) (hs : Supported H m j k) : Lift H m k ∈ Surv H m := by
  simp only [p4Q2PZ37ASB_survivors,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
  rw [p4Q2PZ37ASK_pattern_eq H m j k hs]
  exact hj

/-- Keep the actual central parity filter on the smaller alphabet. -/
def p4Q2PZ37ASK_normalSurvivors (H m : ℕ) : Finset (Normal H m) := by
  classical
  exact Finset.univ.filter (fun k => Lift H m k ∈ Surv H m)

local notation "NS" => p4Q2PZ37ASK_normalSurvivors

theorem p4Q2PZ37ASK_mem_normalSurvivors (H m : ℕ) (k : Normal H m) :
    k ∈ NS H m ↔ Lift H m k ∈ Surv H m := by
  classical
  simp [p4Q2PZ37ASK_normalSurvivors]

-- Abstract finite product transport before specialization to the lattice.
private theorem p4Q2PZ37ASK_weightedAux
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (s w : ℝ) (a : I → ℝ) (u b : I → J → ℝ)
    (h : ∀ l, a l = ∑ k, u l k*b l k) :
    s*(w*(∏ l, a l)) =
      ∑ k : I → J, (s*∏ l, u l (k l))*(w*∏ l, b l (k l)) := by
  classical
  have hp : (∏ l, a l) = ∏ l, ∑ k, u l k*b l k :=
    Finset.prod_congr rfl (fun l _ => h l)
  rw [hp,Fintype.prod_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.prod_mul_distrib]
  ring

/-- Configuration-independent global coefficients for the exact original
weighted right factor. The support gate is at every original link. -/
theorem p4Q2PZ37ASK_weighted_expansion
    (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m) :
    ∃ w : Normal H m → ℝ,
      (∀ A : Cfg H 2, p4Q2PZ37ASA_weightedRight H beta m j A =
        ∑ k : Normal H m, w k * p4Q2PZ37ASA_weightedRight H beta m (Lift H m k) A) ∧
      (∀ k : Normal H m, w k ≠ 0 → Supported H m j k) := by
  classical
  have hloc := fun l : Link H =>
    p4Q2PZ37ASJ_local_expansion m (p4Q2PZ37ASI_foldIndex (j l))
  choose u hu hs using hloc
  refine ⟨fun k => p4Q2PZ37ASI_scale H m j * ∏ l, u l (k l),?_,?_⟩
  · intro A
    rw [p4Q2PZ37ASI_weightedRight_eq H beta m j A]
    change p4Q2PZ37ASI_scale H m j *
        (W H 2 beta A * ∏ l : Link H,
          (((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASI_foldIndex (j l))).2.val).map
            (fun q => p4Q2PZ37ARZ_coord q (A l))).prod) =
      ∑ k : Normal H m, (p4Q2PZ37ASI_scale H m j * ∏ l, u l (k l)) *
        (W H 2 beta A * ∏ l : Link H, ((Lift H m k l).2.val.map
          (fun q => p4Q2PZ37ARZ_coord q (A l))).prod)
    exact p4Q2PZ37ASK_weightedAux (p4Q2PZ37ASI_scale H m j) (W H 2 beta A)
      (fun l : Link H => (((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASI_foldIndex (j l))).2.val).map
        (fun q => p4Q2PZ37ARZ_coord q (A l))).prod)
      u
      (fun (l : Link H) (k : NIdx m) =>
        ((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift k)).2.val.map
          (fun q => p4Q2PZ37ARZ_coord q (A l))).prod)
      (fun l => hu l (A l))
  · intro k hn l
    have hlocal : u l (k l) ≠ 0 := by
      intro hz
      apply hn
      change p4Q2PZ37ASI_scale H m j * (∏ q : Link H, u q (k q)) = 0
      have hp : (∏ q : Link H, u q (k q)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) hz
      rw [hp,mul_zero]
    constructor
    · exact le_of_not_gt (fun hh => hlocal (hs l (k l) (Or.inl hh)))
    · by_contra hne
      exact hlocal (hs l (k l) (Or.inr hne))

/-- Use the same genuine continuous-map-to-Haar-L2 linear map as ASA. -/
theorem p4Q2PZ37ASK_rightLp_expansion
    (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m) :
    ∃ w : Normal H m → ℝ,
      p4Q2PZ37ASA_rightLp H beta m j =
        ∑ k : Normal H m, w k • p4Q2PZ37ASA_rightLp H beta m (Lift H m k) ∧
      (∀ k : Normal H m, w k ≠ 0 → Supported H m j k) := by
  obtain ⟨w,hw,hs⟩ := p4Q2PZ37ASK_weighted_expansion H beta m j
  let f : ContinuousMap (Cfg H 2) ℝ :=
    ⟨p4Q2PZ37ASA_weightedRight H beta m j,p4Q2PZ37ASA_weightedRight_cont H beta m j⟩
  let g : Normal H m → ContinuousMap (Cfg H 2) ℝ := fun k =>
    ⟨p4Q2PZ37ASA_weightedRight H beta m (Lift H m k),
      p4Q2PZ37ASA_weightedRight_cont H beta m (Lift H m k)⟩
  have he : f = ∑ k : Normal H m, w k • g k := by
    apply ContinuousMap.ext
    intro A
    rw [ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    exact hw A
  refine ⟨w,?_,hs⟩
  change ContinuousMap.toLp 2 (Mu H 2) ℝ f =
    ∑ k : Normal H m, w k • ContinuousMap.toLp 2 (Mu H 2) ℝ (g k)
  rw [he,map_sum]
  simp only [map_smul]

/-- The literal ASH adjoint projection preserves the finite expansion. -/
theorem p4Q2PZ37ASK_projected_expansion
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) (j : All H m) :
    ∃ w : Normal H m → ℝ,
      Proj H beta hb m j =
        ∑ k : Normal H m, w k • Proj H beta hb m (Lift H m k) ∧
      (∀ k : Normal H m, w k ≠ 0 → Supported H m j k) := by
  obtain ⟨w,he,hs⟩ := p4Q2PZ37ASK_rightLp_expansion H beta m j
  refine ⟨w,?_,hs⟩
  simp only [p4Q2PZ37ASH_rightProjected,he,map_sum,map_smul]

private theorem p4Q2PZ37ASK_sum_memAux
    {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
    (S : Submodule ℝ E) (w : I → ℝ) (f : I → E)
    (h : ∀ k, w k ≠ 0 → f k ∈ S) :
    (∑ k, w k • f k) ∈ S := by
  classical
  apply Submodule.sum_mem
  intro k _
  by_cases hz : w k = 0
  · rw [hz,zero_smul]
    exact S.zero_mem
  · exact S.smul_mem (w k) (h k hz)

/-- The compressed, parity-filtered span is EXACTLY the old physical span. -/
theorem p4Q2PZ37ASK_span_eq_normalSurvivors
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    V H beta hb m = Submodule.span ℝ (Set.range
      (fun k : ↥(NS H m) => Proj H beta hb m (Lift H m k.val))) := by
  classical
  apply le_antisymm
  · unfold p4Q2PZ37ASH_survivorSpan
    apply Submodule.span_le.mpr
    rintro y ⟨j,rfl⟩
    obtain ⟨w,he,hs⟩ := p4Q2PZ37ASK_projected_expansion H beta hb m j.val
    change Proj H beta hb m j.val ∈ Submodule.span ℝ (Set.range
      (fun k : ↥(NS H m) => Proj H beta hb m (Lift H m k.val)))
    rw [he]
    apply p4Q2PZ37ASK_sum_memAux
    intro k hn
    have hk : k ∈ NS H m :=
      (p4Q2PZ37ASK_mem_normalSurvivors H m k).mpr
        (p4Q2PZ37ASK_survives H m j.val k j.property (hs k hn))
    exact Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro y ⟨k,rfl⟩
    have hk := (p4Q2PZ37ASK_mem_normalSurvivors H m k.val).mp k.property
    unfold p4Q2PZ37ASH_survivorSpan
    exact Submodule.subset_span ⟨⟨Lift H m k.val,hk⟩,rfl⟩

private theorem p4Q2PZ37ASK_cardAux
    {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I] (f : I → E) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ Fintype.card I :=
  finrank_range_le_card (R := ℝ) f

theorem p4Q2PZ37ASK_span_le_normalSurvivors
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Module.finrank ℝ (V H beta hb m) ≤ (NS H m).card := by
  classical
  rw [p4Q2PZ37ASK_span_eq_normalSurvivors H beta hb m]
  simpa only [Fintype.card_coe] using
    (p4Q2PZ37ASK_cardAux
      (fun k : ↥(NS H m) => Proj H beta hb m (Lift H m k.val)))

theorem p4Q2PZ37ASK_normalSurvivors_le (H m : ℕ) :
    (NS H m).card ≤ ((m+3).choose 3+(m+2).choose 3)^(Nat.card (Link H)) := by
  classical
  calc
    _ ≤ Fintype.card (Normal H m) := Finset.card_le_univ _
    _ = _ := by
      rw [Fintype.card_fun,p4Q2PZ37ASJ_local_card,Fintype.card_eq_nat_card]

theorem p4Q2PZ37ASK_span_le_normal
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Module.finrank ℝ (V H beta hb m) ≤
      ((m+3).choose 3+(m+2).choose 3)^(Nat.card (Link H)) :=
  (p4Q2PZ37ASK_span_le_normalSurvivors H beta hb m).trans
    (p4Q2PZ37ASK_normalSurvivors_le H m)

theorem p4Q2PZ37ASK_count_le_normalSurvivors
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (B : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (B k) = rho k • B k)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hclose : Err H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r ≤ ((NS H m).card : ℝ≥0∞) := by
  have hd := p4Q2PZ37ASK_span_le_normalSurvivors H beta hb m
  exact (p4Q2PZ37ASH_count_le_span H beta hb B rho he m r hr hclose).trans
    (by exact_mod_cast hd)

theorem p4Q2PZ37ASK_count_le_normal
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (B : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (B k) = rho k • B k)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hclose : Err H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r ≤
      ((((m+3).choose 3+(m+2).choose 3)^(Nat.card (Link H)) : ℕ) : ℝ≥0∞) := by
  have hd := p4Q2PZ37ASK_span_le_normal H beta hb m
  exact (p4Q2PZ37ASH_count_le_span H beta hb B rho he m r hr hclose).trans
    (by exact_mod_cast hd)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_normalLift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_lift_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_pattern_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_survives
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_normalSurvivors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_mem_normalSurvivors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_weighted_expansion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_rightLp_expansion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_projected_expansion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_span_eq_normalSurvivors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_span_le_normalSurvivors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_normalSurvivors_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_span_le_normal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_count_le_normalSurvivors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASK_count_le_normal
