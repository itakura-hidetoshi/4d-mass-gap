import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSphereNormalParityImbalanceV5_PZ37ASM
import Mathlib.Tactic

/-!
# P4-Q2-PZ37ASN — literal gauge orbit differences in the physical projection kernel
Use the very same adjoint of the genuine excitation embedding as ASH.
Every genuine gauge pullback fixes the embedded excitations, so the
adjoint is unchanged on any gauge orbit and annihilates every orbit
difference. Restrict to the actual ASK normal-survivor Haar L2 span,
identify its image exactly with the ASH physical span, and retain its
kernel in rank-nullity. Only the intersection of the gauge-difference
span with this finite raw span counts as a dimension discount. No
invariance of the raw span under gauge transformations is assumed.
No positive kernel dimension or uniform ARS budget is asserted.
-/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASN_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASN_two_pos

local instance p4Q2PZ37ASN_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASN_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASN_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASN_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASN_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASN_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASN_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASN_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASN_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASN_nontrivial : Nontrivial G := by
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


local notation "Lift" => p4Q2PZ37ASK_normalLift
local notation "NS" => p4Q2PZ37ASK_normalSurvivors
local notation "Closed" => p4Q2PZ37ASB_closedPatterns
local notation "Dim" => p4Q2PZ37ASC_cycleDim
local notation "Deg" => p4Q2PZ37ASJ_degree



local notation "Y" => fun H : ℕ => Lp ℝ 2 (Mu H 2)

private def p4Q2PZ37ASN_adjointAux
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (J : E →ₗᵢ[ℝ] F) : F →L[ℝ] E :=
  J.toContinuousLinearMap.adjoint

private theorem p4Q2PZ37ASN_adjointAux_gauge
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (J : E →ₗᵢ[ℝ] F) (U : F →ₗᵢ[ℝ] F)
    (hfix : ∀ x : E, U (J x) = J x) (b : F) :
    p4Q2PZ37ASN_adjointAux J (U b) = p4Q2PZ37ASN_adjointAux J b := by
  apply ext_inner_right ℝ
  intro x
  calc
    _ = inner ℝ (U b) (J x) :=
      ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap x (U b)
    _ = inner ℝ (U b) (U (J x)) := by rw [hfix x]
    _ = inner ℝ b (J x) := U.inner_map_map b (J x)
    _ = _ := (ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap x b).symm

/-- Literal ASH adjoint, extended to all of the original Haar Hilbert space. -/
def p4Q2PZ37ASN_project
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) : Y H →L[ℝ] ↥(K H 2 h2 beta hb) := by
  letI : CompleteSpace (Phys H 2) :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeInvariantL2Submodule_isClosed H 2).completeSpace_coe
  letI : CompleteSpace (K H 2 h2 beta hb) :=
    ((periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspace
      H 2 h2 beta hb).isClosed_orthogonal).completeSpace_coe
  exact @p4Q2PZ37ASN_adjointAux
    (↥(K H 2 h2 beta hb)) (Y H) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (Emb H 2 h2 beta hb)

local notation "P" => p4Q2PZ37ASN_project

theorem p4Q2PZ37ASN_project_right
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) (j : All H m) :
    P H beta hb (p4Q2PZ37ASA_rightLp H beta m j) = Proj H beta hb m j := by
  rfl

/-- Every actual gauge transformation, not only a central vertex flip,
fixes the entire embedded excitation subspace. -/
theorem p4Q2PZ37ASN_embedding_fixed
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (gamma : Gauge H 2)
    (x : ↥(K H 2 h2 beta hb)) :
    Pull H 2 gamma (Emb H 2 h2 beta hb x) = Emb H 2 h2 beta hb x := by
  let x0 : Phys H 2 := x
  change Pull H 2 gamma (x0 : Y H) = (x0 : Y H)
  exact (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeInvariantL2Submodule_mem
    H 2 (x0 : Y H)).mp x0.property gamma

theorem p4Q2PZ37ASN_project_gauge
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (gamma : Gauge H 2) (b : Y H) :
    P H beta hb (Pull H 2 gamma b) = P H beta hb b := by
  letI : CompleteSpace (Phys H 2) :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeInvariantL2Submodule_isClosed H 2).completeSpace_coe
  letI : CompleteSpace (K H 2 h2 beta hb) :=
    ((periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspace
      H 2 h2 beta hb).isClosed_orthogonal).completeSpace_coe
  exact @p4Q2PZ37ASN_adjointAux_gauge
    (↥(K H 2 h2 beta hb)) (Y H) inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (Emb H 2 h2 beta hb) (Pull H 2 gamma)
    (p4Q2PZ37ASN_embedding_fixed H beta hb gamma) b

theorem p4Q2PZ37ASN_project_difference
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (gamma : Gauge H 2) (b : Y H) :
    P H beta hb (Pull H 2 gamma b-b) = 0 := by
  rw [map_sub,p4Q2PZ37ASN_project_gauge,sub_self]

/-- Algebraic span of all genuine gauge-orbit differences in Haar L2. -/
def p4Q2PZ37ASN_gaugeDifferences (H : ℕ) : Submodule ℝ (Y H) :=
  Submodule.span ℝ (Set.range (fun t : Gauge H 2 × Y H => Pull H 2 t.1 t.2-t.2))

local notation "D" => p4Q2PZ37ASN_gaugeDifferences

theorem p4Q2PZ37ASN_differences_le_ker (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    D H ≤ LinearMap.ker (P H beta hb).toLinearMap := by
  unfold p4Q2PZ37ASN_gaugeDifferences
  apply Submodule.span_le.mpr
  rintro y ⟨t,rfl⟩
  change P H beta hb (Pull H 2 t.1 t.2-t.2) = 0
  exact p4Q2PZ37ASN_project_difference H beta hb t.1 t.2

/-- The raw family is the literal unprojected ASK normal-survivor family. -/
def p4Q2PZ37ASN_rawFactor (H : ℕ) (beta : ℝ) (m : ℕ)
    (k : ↥(NS H m)) : Y H :=
  p4Q2PZ37ASA_rightLp H beta m (Lift H m k.val)

local notation "bRaw" => p4Q2PZ37ASN_rawFactor

def p4Q2PZ37ASN_rawSpan (H : ℕ) (beta : ℝ) (m : ℕ) : Submodule ℝ (Y H) :=
  Submodule.span ℝ (Set.range (bRaw H beta m))

local notation "U" => p4Q2PZ37ASN_rawSpan

theorem p4Q2PZ37ASN_raw_finite (H : ℕ) (beta : ℝ) (m : ℕ) :
    Nonempty (Module.Finite ℝ (U H beta m)) := by
  unfold p4Q2PZ37ASN_rawSpan
  exact ⟨Module.Finite.span_of_finite ℝ (Set.finite_range _)⟩

theorem p4Q2PZ37ASN_raw_le_count (H : ℕ) (beta : ℝ) (m : ℕ) :
    Module.finrank ℝ (U H beta m) ≤ (NS H m).card := by
  classical
  unfold p4Q2PZ37ASN_rawSpan
  simpa only [Fintype.card_coe] using
    (finrank_range_le_card (R := ℝ) (bRaw H beta m))

def p4Q2PZ37ASN_restricted (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    ↥(U H beta m) →ₗ[ℝ] ↥(K H 2 h2 beta hb) :=
  (P H beta hb).toLinearMap.comp (U H beta m).subtype

local notation "Q" => p4Q2PZ37ASN_restricted

private theorem p4Q2PZ37ASN_rangeAux
    {E F I : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (P0 : E →ₗ[ℝ] F) (b : I → E) :
    LinearMap.range (P0.comp (Submodule.span ℝ (Set.range b)).subtype) =
      Submodule.span ℝ (Set.range (fun i => P0 (b i))) := by
  rw [LinearMap.range_comp,Submodule.range_subtype,Submodule.map_span,← Set.range_comp']

/-- The restricted image is exactly the already certified physical span. -/
theorem p4Q2PZ37ASN_range_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    LinearMap.range (Q H beta hb m) = V H beta hb m := by
  rw [p4Q2PZ37ASK_span_eq_normalSurvivors H beta hb m]
  calc
    _ = Submodule.span ℝ (Set.range (fun k : ↥(NS H m) =>
        P H beta hb (bRaw H beta m k))) :=
      p4Q2PZ37ASN_rangeAux (P H beta hb).toLinearMap (bRaw H beta m)
    _ = _ := by
      have he : (fun k : ↥(NS H m) => P H beta hb (bRaw H beta m k)) =
          (fun k : ↥(NS H m) => Proj H beta hb m (Lift H m k.val)) := by
        funext k
        exact p4Q2PZ37ASN_project_right H beta hb m (Lift H m k.val)
      rw [he]

/-- Keep the gauge differences only where they lie in the actual finite raw
span. This comap is not assumed to be the whole restricted kernel. -/
def p4Q2PZ37ASN_rawGaugeDifferences (H : ℕ) (beta : ℝ) (m : ℕ) :
    Submodule ℝ ↥(U H beta m) :=
  (D H).comap (U H beta m).subtype

local notation "DG" => p4Q2PZ37ASN_rawGaugeDifferences

theorem p4Q2PZ37ASN_rawDifferences_le_ker
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    DG H beta m ≤ LinearMap.ker (Q H beta hb m) := by
  intro b hb'
  have hmem : b.val ∈ D H := hb'
  have hk := p4Q2PZ37ASN_differences_le_ker H beta hb hmem
  exact hk

theorem p4Q2PZ37ASN_rank_nullity
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Module.finrank ℝ (V H beta hb m) +
      Module.finrank ℝ (LinearMap.ker (Q H beta hb m)) =
        Module.finrank ℝ (U H beta m) := by
  letI : Module.Finite ℝ (U H beta m) := (p4Q2PZ37ASN_raw_finite H beta m).some
  have h := (Q H beta hb m).finrank_range_add_finrank_ker
  rw [p4Q2PZ37ASN_range_eq H beta hb m] at h
  exact h

theorem p4Q2PZ37ASN_rank_add_gauge_le_raw
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Module.finrank ℝ (V H beta hb m) + Module.finrank ℝ (DG H beta m) ≤
      Module.finrank ℝ (U H beta m) := by
  letI : Module.Finite ℝ (U H beta m) := (p4Q2PZ37ASN_raw_finite H beta m).some
  have hd := Submodule.finrank_mono (p4Q2PZ37ASN_rawDifferences_le_ker H beta hb m)
  have h := p4Q2PZ37ASN_rank_nullity H beta hb m
  omega

theorem p4Q2PZ37ASN_rank_add_gauge_le_count
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Module.finrank ℝ (V H beta hb m) + Module.finrank ℝ (DG H beta m) ≤
      (NS H m).card :=
  (p4Q2PZ37ASN_rank_add_gauge_le_raw H beta hb m).trans
    (p4Q2PZ37ASN_raw_le_count H beta m)

/-- A dimension budget discounted by proved gauge differences, conditional
on the same genuine ARW error threshold and Hilbert eigenbasis. -/
theorem p4Q2PZ37ASN_count_add_gauge_le_raw
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (B : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (B k) = rho k • B k)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hclose : Err H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r + (Module.finrank ℝ (DG H beta m) : ℝ≥0∞) ≤
      (Module.finrank ℝ (U H beta m) : ℝ≥0∞) := by
  have hc := p4Q2PZ37ASH_count_le_span H beta hb B rho he m r hr hclose
  have hd := p4Q2PZ37ASN_rank_add_gauge_le_raw H beta hb m
  calc
    _ ≤ (Module.finrank ℝ (V H beta hb m) : ℝ≥0∞) +
        (Module.finrank ℝ (DG H beta m) : ℝ≥0∞) := add_le_add hc le_rfl
    _ = ((Module.finrank ℝ (V H beta hb m)+Module.finrank ℝ (DG H beta m) : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_add]
    _ ≤ _ := by exact_mod_cast hd

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_project_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_embedding_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_project_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_project_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_gaugeDifferences
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_differences_le_ker
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_rawFactor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_rawSpan
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_raw_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_raw_le_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_restricted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_range_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_rawGaugeDifferences
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_rawDifferences_le_ker
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_rank_nullity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_rank_add_gauge_le_raw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_rank_add_gauge_le_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASN_count_add_gauge_le_raw
