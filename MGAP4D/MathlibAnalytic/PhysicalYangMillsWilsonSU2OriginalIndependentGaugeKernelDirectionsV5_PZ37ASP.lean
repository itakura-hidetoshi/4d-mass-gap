import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalNonzeroGaugeKernelV5_PZ37ASO
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-! ASP R1A: genuine ASO gauge differences are linearly independent across all spatial links. No uniform spectral budget asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASP_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASP_two_pos

local instance p4Q2PZ37ASP_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASP_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASP_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASP_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASP_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASP_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASP_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASP_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASP_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASP_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ASP_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ASP_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance


local notation "I" => p4Q2PZ37ASO_index
local notation "C" => p4Q2PZ37ASO_coord
local notation "F" => p4Q2PZ37ASO_difference
local notation "QK" => p4Q2PZ35B_quaternionK

/-- The actual quadratic orbit difference without its common positive halfweight. -/
def p4Q2PZ37ASP_localValue (g : G) : ℝ := (C 1 g)^2 - (C 0 g)^2

local notation "d" => p4Q2PZ37ASP_localValue

theorem p4Q2PZ37ASP_value_one : d (1 : G) = -1 := by
  norm_num [p4Q2PZ37ASP_localValue,p4Q2PZ37ASO_coord,
    p4Q2PZ37ASI_liftCoord,p4Q2PZ37ASJ_smallCoord,p4Q2PZ37ARZ_coord]

theorem p4Q2PZ37ASP_value_K : d QK = 1 := by
  change ((p4Q2PZ35A_pauliQ2 0 0).im)^2 -
    ((p4Q2PZ35A_pauliQ2 0 0).re)^2 = 1
  norm_num [p4Q2PZ35A_pauliQ2]

/-- Continuous representatives of the exact ASO right factors. -/
def p4Q2PZ37ASP_reprGenerator (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) (q : Fin 3) : ContinuousMap (Cfg H 2) ℝ :=
  ⟨p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm l q)),
    p4Q2PZ37ASA_weightedRight_cont H beta m (Lift H m (I H m hm l q))⟩

def p4Q2PZ37ASP_repr (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) : ContinuousMap (Cfg H 2) ℝ :=
  p4Q2PZ37ASP_reprGenerator H beta m hm l 1 -
    p4Q2PZ37ASP_reprGenerator H beta m hm l 0

local notation "R" => p4Q2PZ37ASP_repr

theorem p4Q2PZ37ASP_repr_apply (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) (A : Cfg H 2) :
    R H beta m hm l A = W H 2 beta A * d (A l) := by
  change p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm l 1)) A -
    p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm l 0)) A = _
  rw [p4Q2PZ37ASO_weighted,p4Q2PZ37ASO_weighted,p4Q2PZ37ASP_localValue]
  ring

theorem p4Q2PZ37ASP_repr_toLp (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) :
    ContinuousMap.toLp 2 (Mu H 2) ℝ (R H beta m hm l) = F H beta m hm l := by
  unfold p4Q2PZ37ASP_repr
  rw [map_sub]
  rfl

/-- A relation in the genuine Haar L2 classes descends to the pointwise
unweighted finite relation using injectivity of the continuous-map L2
embedding and strict positivity of the original Wilson halfweight. -/
theorem p4Q2PZ37ASP_relation_pointwise (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (c : Link H → ℝ) (hc : ∑ l, c l • F H beta m hm l = 0)
    (A : Cfg H 2) : ∑ l, c l * d (A l) = 0 := by
  let T0 : ContinuousMap (Cfg H 2) ℝ →L[ℝ] Y H :=
    ContinuousMap.toLp 2 (Mu H 2) ℝ
  have ht : Function.Injective T0 :=
    ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (Mu H 2)
  have he : (∑ l : Link H, c l • R H beta m hm l) = 0 := by
    apply ht
    rw [map_sum,map_zero]
    simpa only [map_smul,T0,p4Q2PZ37ASP_repr_toLp] using hc
  have hh := congrArg (fun f : ContinuousMap (Cfg H 2) ℝ => f A) he
  change (∑ l : Link H, c l • R H beta m hm l) A = 0 at hh
  rw [ContinuousMap.sum_apply] at hh
  simp only [ContinuousMap.smul_apply,smul_eq_mul,p4Q2PZ37ASP_repr_apply] at hh
  have heq : (∑ l : Link H, c l * (W H 2 beta A * d (A l))) =
      W H 2 beta A * ∑ l : Link H, c l * d (A l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [heq] at hh
  exact (mul_eq_zero.mp hh).resolve_left
    (ne_of_gt (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_pos H 2 beta A))

/-- Change exactly one genuine link; no assertion about gauge-fixing or
independence of the full raw span is used. -/
def p4Q2PZ37ASP_probe (H : ℕ) (j : Link H) : Cfg H 2 :=
  fun l => if l = j then QK else 1

theorem p4Q2PZ37ASP_probe_difference (H : ℕ) (c : Link H → ℝ) (j : Link H) :
    (∑ l : Link H, c l * d (p4Q2PZ37ASP_probe H j l)) -
      (∑ l : Link H, c l * d (1 : G)) = 2 * c j := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ l : Link H, if l = j then 2 * c j else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : l = j
      · subst l
        rw [p4Q2PZ37ASP_probe,if_pos rfl,p4Q2PZ37ASP_value_K,
          p4Q2PZ37ASP_value_one,if_pos rfl]
        ring
      · rw [p4Q2PZ37ASP_probe,if_neg hl,if_neg hl,sub_self]
    _ = _ := by simp

/-- All ASO witnesses, one per genuine link, are linearly independent. -/
theorem p4Q2PZ37ASP_independent (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    LinearIndependent ℝ (F H beta m hm) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have h0 := p4Q2PZ37ASP_relation_pointwise H beta m hm c hc (fun _ => 1)
  have hj := p4Q2PZ37ASP_relation_pointwise H beta m hm c hc (p4Q2PZ37ASP_probe H j)
  change (∑ l : Link H, c l * d (1 : G)) = 0 at h0
  have hd := p4Q2PZ37ASP_probe_difference H c j
  rw [hj,h0,sub_zero] at hd
  linarith

/-- The witnesses live in the exact finite raw-span gauge difference comap. -/
def p4Q2PZ37ASP_family (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (l : Link H) : DG H beta m :=
  ⟨⟨F H beta m hm l,p4Q2PZ37ASO_difference_raw H beta m hm l⟩,
    p4Q2PZ37ASO_difference_gauge H beta m hm l⟩

theorem p4Q2PZ37ASP_family_independent (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    LinearIndependent ℝ (p4Q2PZ37ASP_family H beta m hm) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply (Fintype.linearIndependent_iff.mp
    (p4Q2PZ37ASP_independent H beta m hm)) c
  let L0 : ↥(DG H beta m) →ₗ[ℝ] Y H :=
    (U H beta m).subtype.comp (DG H beta m).subtype
  have he := congrArg L0 hc
  rw [map_sum,map_zero] at he
  have hmap (l : Link H) : L0 (p4Q2PZ37ASP_family H beta m hm l) = F H beta m hm l := rfl
  simpa only [map_smul,hmap] using he

theorem p4Q2PZ37ASP_gauge_dim (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m) :
    24*(H+1)^3 ≤ Module.finrank ℝ (DG H beta m) := by
  letI : Module.Finite ℝ (U H beta m) := (p4Q2PZ37ASN_raw_finite H beta m).some
  have h := (p4Q2PZ37ASP_family_independent H beta m hm).fintype_card_le_finrank
  rw [Fintype.card_eq_nat_card,p4Q2PZ37ASD_link_card] at h
  exact h

theorem p4Q2PZ37ASP_rank_discount (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ)
    (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) + 24*(H+1)^3 ≤
      Module.finrank ℝ (U H beta m) := by
  exact (add_le_add le_rfl (p4Q2PZ37ASP_gauge_dim H beta m hm)).trans
    (p4Q2PZ37ASN_rank_add_gauge_le_raw H beta hb m)

theorem p4Q2PZ37ASP_count_discount (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r + ((24*(H+1)^3 : ℕ) : ℝ≥0∞) ≤
      (Module.finrank ℝ (U H beta m) : ℝ≥0∞) := by
  have h := p4Q2PZ37ASN_count_add_gauge_le_raw H beta hb basis rho he m r hr hc
  have hd : ((24*(H+1)^3 : ℕ) : ℝ≥0∞) ≤
      (Module.finrank ℝ (DG H beta m) : ℝ≥0∞) := by
    exact_mod_cast p4Q2PZ37ASP_gauge_dim H beta m hm
  exact (add_le_add le_rfl hd).trans h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_localValue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_value_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_value_K
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_reprGenerator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_repr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_repr_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_repr_toLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_relation_pointwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_probe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_probe_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_independent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_family_independent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_gauge_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_rank_discount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASP_count_discount
