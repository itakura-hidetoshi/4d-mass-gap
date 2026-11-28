import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSurvivorGrowthObstructionV5_PZ37ASG
import Mathlib.Tactic

/-!
# P4-Q2-PZ37ASH — literal projected survivor feature span

Retain the actual projected right factors of the ASB indexed Taylor
approximation. All parity-excluded factors project to zero. The full
projected span is exactly the span of the surviving projected factors,
and its true finite dimension bounds the genuine excitation spectral count
under the unchanged ARW normalized-error gate. A smaller spanning family
would give a smaller rank budget; no such uniform family is asserted.
ASG's obstruction is to index counting, not to this span dimension.
-/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASH_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASH_two_pos

local instance p4Q2PZ37ASH_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASH_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASH_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASH_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASH_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASH_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASH_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASH_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASH_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASH_nontrivial : Nontrivial G := by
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

-- Elaborate the adjoint and its pairing before specializing to the concrete
-- dependent physical Hilbert type (as in the certified ARY abstract lemma).
private def p4Q2PZ37ASH_adjointAux
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (J : X →ₗᵢ[ℝ] Y) : Y →L[ℝ] X :=
  J.toContinuousLinearMap.adjoint

private theorem p4Q2PZ37ASH_adjointAux_inner
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (J : X →ₗᵢ[ℝ] Y) (b : Y) (x : X) :
    inner ℝ (p4Q2PZ37ASH_adjointAux J b) x = inner ℝ b (J x) :=
  ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap x b

-- Discharge orthogonality-to-zero before specializing the Hilbert instances.
private theorem p4Q2PZ37ASH_adjointAux_zero
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (J : X →ₗᵢ[ℝ] Y) (b : Y) (hz : ∀ x : X, inner ℝ b (J x) = 0) :
    p4Q2PZ37ASH_adjointAux J b = 0 := by
  have hi : inner ℝ (p4Q2PZ37ASH_adjointAux J b)
      (p4Q2PZ37ASH_adjointAux J b) = 0 :=
    (p4Q2PZ37ASH_adjointAux_inner J b _).trans (hz _)
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp hi

private theorem p4Q2PZ37ASH_coverAux
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Submodule ℝ X) (d : ℕ) (c : Fin d → X)
    (h : S ≤ Submodule.span ℝ (Set.range c)) :
    Module.finrank ℝ S ≤ d := by
  classical
  let U := Submodule.span ℝ (Set.range c)
  haveI : Module.Finite ℝ U := Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hU : Module.finrank ℝ U ≤ d := by
    simpa only [U, Fintype.card_fin] using (finrank_range_le_card (R := ℝ) c)
  exact (Submodule.finrank_mono h).trans hU

/-- The actual Taylor right factor, projected into the genuine excitation space. -/
def p4Q2PZ37ASH_rightProjected
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) (j : All H m) :
    ↥(K H 2 h2 beta hb) := by
  letI : CompleteSpace (Phys H 2) :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeInvariantL2Submodule_isClosed H 2).completeSpace_coe
  letI : CompleteSpace (K H 2 h2 beta hb) :=
    ((periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspace
      H 2 h2 beta hb).isClosed_orthogonal).completeSpace_coe
  exact (@p4Q2PZ37ASH_adjointAux
      ↥(K H 2 h2 beta hb) (Lp ℝ 2 (Mu H 2))
      inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance (Emb H 2 h2 beta hb))
    (p4Q2PZ37ASA_rightLp H beta m j)

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_rightProjected

local notation "Proj" => p4Q2PZ37ASH_rightProjected

/-- The literal finite span, rather than the number of its generators. -/
def p4Q2PZ37ASH_survivorSpan
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Submodule ℝ ↥(K H 2 h2 beta hb) :=
  Submodule.span ℝ (Set.range (fun j : ↥(Surv H m) =>
    Proj H beta hb m j.val))

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_survivorSpan

local notation "V" => p4Q2PZ37ASH_survivorSpan

theorem p4Q2PZ37ASH_rightProjected_zero
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ)
    (j : All H m) (hj : j ∉ Surv H m) :
    Proj H beta hb m j = 0 := by
  letI : CompleteSpace (Phys H 2) :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeInvariantL2Submodule_isClosed H 2).completeSpace_coe
  letI : CompleteSpace (K H 2 h2 beta hb) :=
    ((periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspace
      H 2 h2 beta hb).isClosed_orthogonal).completeSpace_coe
  have hn : ¬ ∀ w : Vtx H, Even (p4Q2PZ37ASA_vertexDegree H m w j) :=
    fun hh => hj ((p4Q2PZ37ASB_mem_survivors H m j).mpr hh)
  push Not at hn
  obtain ⟨w,hw⟩ := hn
  have ho : Odd (p4Q2PZ37ASA_vertexDegree H m w j) :=
    (Nat.not_even_iff_odd).mp hw
  have hzero (x : K H 2 h2 beta hb) :
      inner ℝ (p4Q2PZ37ASA_rightLp H beta m j) (Emb H 2 h2 beta hb x) = 0 :=
    p4Q2PZ37ARZ_gaugeOdd_inner H beta hb (p4Q2PZ37ASA_rightLp H beta m j)
      (p4Q2PZ37ASA_vertexFlip H w) (p4Q2PZ37ASA_rightLp_odd H beta m j w ho) x
  exact @p4Q2PZ37ASH_adjointAux_zero
    ↥(K H 2 h2 beta hb) (Lp ℝ 2 (Mu H 2))
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (Emb H 2 h2 beta hb)
    (p4Q2PZ37ASA_rightLp H beta m j) hzero

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_rightProjected_zero

/-- Filtering does not change the full projected span. -/
theorem p4Q2PZ37ASH_span_eq_all
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Submodule.span ℝ (Set.range (Proj H beta hb m)) = V H beta hb m := by
  classical
  unfold p4Q2PZ37ASH_survivorSpan
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨j,rfl⟩
    by_cases hj : j ∈ Surv H m
    · exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
    · rw [p4Q2PZ37ASH_rightProjected_zero H beta hb m j hj]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro y ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j.val,rfl⟩

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_span_eq_all

theorem p4Q2PZ37ASH_span_finite
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Nonempty (Module.Finite ℝ (V H beta hb m)) := by
  unfold p4Q2PZ37ASH_survivorSpan
  exact ⟨Module.Finite.span_of_finite ℝ (Set.finite_range _)⟩

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_span_finite

theorem p4Q2PZ37ASH_span_le_survivors
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Module.finrank ℝ (V H beta hb m) ≤ (Surv H m).card := by
  classical
  unfold p4Q2PZ37ASH_survivorSpan
  simpa only [Fintype.card_coe] using
    (finrank_range_le_card (R := ℝ) (fun j : ↥(Surv H m) => Proj H beta hb m j.val))

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_span_le_survivors

/-- Any proved spanning-family cover gives a rank budget independent of
the literal index count. The cover itself is not assumed automatically. -/
theorem p4Q2PZ37ASH_span_le_of_cover
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m d : ℕ)
    (c : Fin d → ↥(K H 2 h2 beta hb))
    (hc : ∀ j ∈ Surv H m, Proj H beta hb m j ∈ Submodule.span ℝ (Set.range c)) :
    Module.finrank ℝ (V H beta hb m) ≤ d := by
  have hVU : V H beta hb m ≤ Submodule.span ℝ (Set.range c) := by
    unfold p4Q2PZ37ASH_survivorSpan
    apply Submodule.span_le.mpr
    rintro y ⟨j,rfl⟩
    exact hc j.val j.property
  exact @p4Q2PZ37ASH_coverAux ↥(K H 2 h2 beta hb)
    inferInstance inferInstance (V H beta hb m) d c hVU

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_span_le_of_cover

-- Perform the index equivalence, span containment and operator-norm
-- transport in abstract Hilbert spaces, before specialization.
private theorem p4Q2PZ37ASH_indexedApproxAux
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {I : Type*} [Fintype I]
    (J : X →ₗᵢ[ℝ] Lp ℝ 2 μ) (op : X →L[ℝ] X)
    (ker : Lp ℝ 2 (μ.prod μ))
    (hpair : ∀ x y : X, inner ℝ (op x) y =
      inner ℝ (realL2ExternalTensor (J x) (J y)) ker)
    (a b : I → Lp ℝ 2 μ) (S : Submodule ℝ X) (eps : ℝ)
    (hfinite : Nonempty (Module.Finite ℝ S))
    (hmem : ∀ j, p4Q2PZ37ASH_adjointAux J (b j) ∈ S)
    (herr : ‖ker - ∑ j, realL2ExternalTensor (a j) (b j)‖ ≤ eps) :
    ∃ F : X →L[ℝ] X,
      Nonempty (Module.Finite ℝ (LinearMap.range F.toLinearMap)) ∧
      LinearMap.range F.toLinearMap ≤ S ∧
      Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ Module.finrank ℝ S ∧
      ‖op-F‖ ≤ eps := by
  classical
  letI : Module.Finite ℝ S := hfinite.some
  let d := Fintype.card I
  let e : Fin d ≃ I := (Fintype.equivFin I).symm
  let u : Fin d → Lp ℝ 2 μ := fun j => a (e j)
  let v : Fin d → Lp ℝ 2 μ := fun j => b (e j)
  obtain ⟨F,hf,hr,_,_,hF⟩ :=
    p4Q2PZ37ARY_projected_approx J op ker hpair d u v
  have hW : Submodule.span ℝ (Set.range (fun j : Fin d =>
      J.toContinuousLinearMap.adjoint (v j))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro y ⟨j,rfl⟩
    exact hmem (e j)
  have hFS : LinearMap.range F.toLinearMap ≤ S := hr.trans hW
  have hs : (∑ j : Fin d, realL2ExternalTensor (u j) (v j)) =
      ∑ j : I, realL2ExternalTensor (a j) (b j) :=
    e.sum_comp (fun j : I => realL2ExternalTensor (a j) (b j))
  rw [hs] at hF
  exact ⟨F,hf,hFS,Submodule.finrank_mono hFS,hF.trans herr⟩

private theorem p4Q2PZ37ASH_all_mem
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) (j : All H m) :
    Proj H beta hb m j ∈ V H beta hb m := by
  rw [← p4Q2PZ37ASH_span_eq_all H beta hb m]
  exact Submodule.subset_span ⟨j,rfl⟩

/-- The actual ASB indexed approximant lands in this surviving span,
with the original normalized kernel error unchanged. -/
theorem p4Q2PZ37ASH_rankApprox
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    ∃ F : ↥(K H 2 h2 beta hb) →L[ℝ] ↥(K H 2 h2 beta hb),
      Nonempty (Module.Finite ℝ (LinearMap.range F.toLinearMap)) ∧
      LinearMap.range F.toLinearMap ≤ V H beta hb m ∧
      Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤
        Module.finrank ℝ (V H beta hb m) ∧
      ‖Step H 2 h2 beta hb-F‖ ≤ Err H beta hb m := by

  classical
  letI : CompleteSpace (Phys H 2) :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeInvariantL2Submodule_isClosed H 2).completeSpace_coe
  letI : CompleteSpace (K H 2 h2 beta hb) :=
    ((periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspace
      H 2 h2 beta hb).isClosed_orthogonal).completeSpace_coe
  let a : All H m → Lp ℝ 2 (Mu H 2) := fun j =>
    ‖T H 2 h2 beta hb‖⁻¹ • p4Q2PZ37ASB_leftLp H beta m j
  let b : All H m → Lp ℝ 2 (Mu H 2) := p4Q2PZ37ASA_rightLp H beta m
  refine @p4Q2PZ37ASH_indexedApproxAux
    ↥(K H 2 h2 beta hb) inferInstance inferInstance inferInstance
    _ inferInstance (Mu H 2) inferInstance
    (All H m) inferInstance
    (Emb H 2 h2 beta hb) (Step H 2 h2 beta hb) (NK H beta hb)
    ?_ a b (V H beta hb m) (Err H beta hb m)
    (p4Q2PZ37ASH_span_finite H beta hb m) ?_ ?_
  · intro x y
    exact (p4Q2PZ37ARA_kernel_inner H beta hb x y).symm
  · intro j
    change Proj H beta hb m j ∈ V H beta hb m
    exact p4Q2PZ37ASH_all_mem H beta hb m j
  · exact p4Q2PZ37ASB_normalized_indexed H beta hb m

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_rankApprox

theorem p4Q2PZ37ASH_count_le_span
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (B : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (B k) = rho k • B k)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hclose : Err H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r ≤
      (Module.finrank ℝ (V H beta hb m) : ℝ≥0∞) := by
  obtain ⟨F,hfinite,_,hd,hF⟩ := p4Q2PZ37ASH_rankApprox H beta hb m
  letI : Module.Finite ℝ (LinearMap.range F.toLinearMap) := hfinite.some
  rw [p4Q2PZ37ARL_count_eq_thresholdCard H beta hb B rho he r hr]
  exact_mod_cast (p4Q2PZ37ARN_thresholdCard_le_rank H beta hb B rho he r hr F
    (hF.trans_lt hclose)).trans hd

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_count_le_span

theorem p4Q2PZ37ASH_count_le_cover
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (B : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (B k) = rho k • B k)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hclose : Err H beta hb m < r)
    (d : ℕ) (c : Fin d → ↥(K H 2 h2 beta hb))
    (hc : ∀ j ∈ Surv H m, Proj H beta hb m j ∈ Submodule.span ℝ (Set.range c)) :
    p4Q2PZ37ARL_spectralCount rho r ≤ (d : ℝ≥0∞) := by
  have hd := p4Q2PZ37ASH_span_le_of_cover H beta hb m d c hc
  have hd' : (Module.finrank ℝ (V H beta hb m) : ℝ≥0∞) ≤ (d : ℝ≥0∞) := by
    exact_mod_cast hd
  exact (p4Q2PZ37ASH_count_le_span H beta hb B rho he m r hr hclose).trans hd'

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASH_count_le_cover

end
end MGAP4D.MathlibAnalytic
