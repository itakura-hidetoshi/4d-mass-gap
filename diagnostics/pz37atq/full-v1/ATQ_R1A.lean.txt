import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalDoublePhysicalTaylorFactorsV5_PZ37ATP
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalParitySurvivorRankV5_PZ37ASB
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATQ R1A: exact annihilation of odd vertex Taylor features under the literal vertex Haar average. Reuse ASA symmetric indices and ASB parity survivors; exact finite physical kernel sum over these candidates, not an exact nonzero support or rank claim. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATQ_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATQ_two_pos

local instance p4Q2PZ37ATQ_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATQ_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATQ_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATQ_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATQ_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATQ_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATQ_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATQ_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATQ_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATQ_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00






local notation "GaugeT" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
local notation "GT" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
local notation "Nu" => p4Q2PZ37ATM_gaugeHaar
local notation "Avg" => p4Q2PZ37ATO_averageRight
local notation "WA" => p4Q2PZ37ATO_weightedAverage
local notation "GA" => p4Q2PZ37ATM_average
local notation "PW" => p4Q2PZ37ATN_pairWeight
local notation "PS" => p4Q2PZ37ARU_partialSlab
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Vtx" => PeriodicHypercubicEvenSpatialSliceVertex
local notation "Shift" => periodicHypercubicEvenSpatialSliceShift
local notation "Idx" => PZ37ARXLocalIndex
local notation "All" => fun H m : ℕ => Link H → Idx m
local notation "LF" => p4Q2PZ37ASA_weightedLeft
local notation "RF" => p4Q2PZ37ASA_weightedRight
local notation "Deg" => p4Q2PZ37ASA_vertexDegree
local notation "Flip" => p4Q2PZ37ASA_vertexFlip
local notation "Surv" => p4Q2PZ37ASB_survivors
local notation "E" => p4Q2PZ37ARU_tail

local instance p4Q2PZ37ATQ_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)

private theorem p4Q2PZ37ATQ_gaugeFiber_continuous (H : ℕ) (B : Cfg H 2) :
    Continuous (fun g : GaugeT H 2 => GT H 2 g B) := by
  apply continuous_pi
  intro e
  change Continuous (fun g : GaugeT H 2 => g e.1 * B e * (g (Shift H e.1 e.2))⁻¹)
  fun_prop

private theorem p4Q2PZ37ATQ_integral_odd_aux
    {X : Type*} [MeasurableSpace X] (nu : Measure X)
    (r : X → X) (hr : MeasurePreserving r nu nu)
    (f : X → ℝ) (hf : Measurable f) (ho : ∀ x, f (r x) = -f x) :
    (∫ x, f x ∂nu) = 0 := by
  have h := integral_map_of_stronglyMeasurable (μ := nu)
    (f := f) hr.measurable hf.stronglyMeasurable
  rw [hr.map_eq] at h
  have he : (∫ x, f (r x) ∂nu) = -(∫ x, f x ∂nu) := by
    calc
      _ = ∫ x, -f x ∂nu := integral_congr_ae (ae_of_all _ ho)
      _ = _ := integral_neg f
  linarith only [h,he]

private theorem p4Q2PZ37ATQ_left_action (H : ℕ)
    (a g : GaugeT H 2) (B : Cfg H 2) :
    GT H 2 (a*g*1) B = GT H 2 a (GT H 2 g B) := by
  rw [mul_one]
  exact periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_mul H 2 a g B

/-- A function odd under a single genuine gauge transformation has zero
literal Haar average. No pointwise positivity or integrability is assumed
beyond measurability; this uses the actual Bochner integral transport. -/
theorem p4Q2PZ37ATQ_average_odd_zero (H : ℕ) (f : Cfg H 2 → ℝ)
    (hf : Measurable f) (a : GaugeT H 2)
    (ho : ∀ B : Cfg H 2, f (GT H 2 a B) = -f B) (B : Cfg H 2) :
    Avg H f B = 0 := by
  let q : GaugeT H 2 → ℝ := fun g => f (GT H 2 g B)
  have hq : Measurable q :=
    hf.comp (p4Q2PZ37ATQ_gaugeFiber_continuous H B).measurable
  let r : GaugeT H 2 → GaugeT H 2 := fun g => a*g*1
  have hr : MeasurePreserving r (Nu H) (Nu H) :=
    normalizedCompactHaar_measurePreserving_mul_left_right (GaugeT H 2) a 1
  have he (g : GaugeT H 2) : q (r g) = -q g := by
    calc
      _ = f (GT H 2 a (GT H 2 g B)) :=
        congrArg f (p4Q2PZ37ATQ_left_action H a g B)
      _ = _ := ho (GT H 2 g B)
  exact p4Q2PZ37ATQ_integral_odd_aux (Nu H) r hr q hq he

def p4Q2PZ37ATQ_leftAverage (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m) :
    Cfg H 2 → ℝ := Avg H (LF H beta m j)
local notation "LA" => p4Q2PZ37ATQ_leftAverage

def p4Q2PZ37ATQ_rightAverage (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m) :
    Cfg H 2 → ℝ := Avg H (RF H beta m j)
local notation "RA" => p4Q2PZ37ATQ_rightAverage

theorem p4Q2PZ37ATQ_left_measurable (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m) :
    Measurable (LA H beta m j) :=
  p4Q2PZ37ATO_averageRight_measurable H _ (p4Q2PZ37ASA_weightedLeft_cont H beta m j).measurable

theorem p4Q2PZ37ATQ_right_measurable (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m) :
    Measurable (RA H beta m j) :=
  p4Q2PZ37ATO_averageRight_measurable H _ (p4Q2PZ37ASA_weightedRight_cont H beta m j).measurable

theorem p4Q2PZ37ATQ_left_invariant (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m)
    (g : GaugeT H 2) (A : Cfg H 2) :
    LA H beta m j (GT H 2 g A) = LA H beta m j A :=
  p4Q2PZ37ATO_averageRight_invariant H _ (p4Q2PZ37ASA_weightedLeft_cont H beta m j).measurable g A

theorem p4Q2PZ37ATQ_right_invariant (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m)
    (g : GaugeT H 2) (B : Cfg H 2) :
    RA H beta m j (GT H 2 g B) = RA H beta m j B :=
  p4Q2PZ37ATO_averageRight_invariant H _ (p4Q2PZ37ASA_weightedRight_cont H beta m j).measurable g B

theorem p4Q2PZ37ATQ_right_odd_zero (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m)
    (v : Vtx H) (ho : Odd (Deg H m v j)) (B : Cfg H 2) :
    RA H beta m j B = 0 := by
  apply p4Q2PZ37ATQ_average_odd_zero H (RF H beta m j)
    (p4Q2PZ37ASA_weightedRight_cont H beta m j).measurable (Flip H v) _ B
  intro A
  rw [p4Q2PZ37ASA_weightedRight_flip H beta m j v A,ho.neg_one_pow,neg_one_mul]

theorem p4Q2PZ37ATQ_right_nonsurvivor_zero (H : ℕ) (beta : ℝ) (m : ℕ)
    (j : All H m) (hj : j ∉ Surv H m) (B : Cfg H 2) :
    RA H beta m j B = 0 := by
  classical
  have hn : ¬ ∀ v : Vtx H, Even (Deg H m v j) :=
    fun h => hj ((p4Q2PZ37ASB_mem_survivors H m j).mpr h)
  push Not at hn
  obtain ⟨v,hv⟩ := hn
  exact p4Q2PZ37ATQ_right_odd_zero H beta m j v (Nat.not_even_iff_odd.mp hv) B

theorem p4Q2PZ37ATQ_nonzero_requires_survivor (H : ℕ) (beta : ℝ) (m : ℕ)
    (j : All H m) (B : Cfg H 2) (hn : RA H beta m j B ≠ 0) :
    j ∈ Surv H m := by
  classical
  by_contra hj
  exact hn (p4Q2PZ37ATQ_right_nonsurvivor_zero H beta m j hj B)

private theorem p4Q2PZ37ATQ_sum_integral_left_aux
    {X I : Type*} [MeasurableSpace X] [Fintype I]
    (nu : Measure X) (a : I → ℝ) (b : I → X → ℝ)
    (hb : ∀ i, Integrable (b i) nu) :
    (∫ x, ∑ i, a i*b i x ∂nu) = ∑ i, a i*(∫ x, b i x ∂nu) := by
  classical
  calc
    _ = ∑ i, (∫ x, a i*b i x ∂nu) :=
      integral_finset_sum _ (fun i _ => (hb i).const_mul (a i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_const_mul _ _

private theorem p4Q2PZ37ATQ_sum_integral_right_aux
    {X I : Type*} [MeasurableSpace X] [Fintype I]
    (nu : Measure X) (a : I → X → ℝ) (b : I → ℝ)
    (ha : ∀ i, Integrable (a i) nu) :
    (∫ x, ∑ i, a i x*b i ∂nu) = ∑ i, (∫ x, a i x ∂nu)*b i := by
  classical
  calc
    _ = ∑ i, (∫ x, a i x*b i ∂nu) :=
      integral_finset_sum _ (fun i _ => (ha i).mul_const (b i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_mul_const _ _

/-- Exact symmetric indexed expansion of the right Haar average. -/
theorem p4Q2PZ37ATQ_right_indexed (H : ℕ) (beta : ℝ) (m : ℕ) (p : XP H) :
    WA H beta m p =
      ∑ j : All H m, LF H beta m j p.1 * RA H beta m j p.2 := by
  classical
  rw [p4Q2PZ37ATO_weighted_eq_slab_average]
  let I := All H m
  let v : I → GaugeT H 2 → ℝ := fun j g => RF H beta m j (GT H 2 g p.2)
  have hB : Continuous (fun g : GaugeT H 2 => GT H 2 g p.2) :=
    p4Q2PZ37ATQ_gaugeFiber_continuous H p.2
  have hi (j : I) : Integrable (v j) (Nu H) := by
    have hc : Continuous (v j) := (p4Q2PZ37ASA_weightedRight_cont H beta m j).comp hB
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (g : GaugeT H 2) : PS H beta m p.1 (GT H 2 g p.2) =
      ∑ j : I, LF H beta m j p.1 * v j g :=
    p4Q2PZ37ASA_partialSlab_indexed H beta m p.1 (GT H 2 g p.2)
  calc
    _ = ∫ g : GaugeT H 2, ∑ j : I, LF H beta m j p.1 * v j g ∂(Nu H) :=
      integral_congr_ae (ae_of_all _ he)
    _ = ∑ j : I, LF H beta m j p.1 * (∫ g : GaugeT H 2, v j g ∂(Nu H)) :=
      p4Q2PZ37ATQ_sum_integral_left_aux (Nu H) (fun j : I => LF H beta m j p.1) v hi
    _ = _ := rfl

theorem p4Q2PZ37ATQ_double_indexed (H : ℕ) (beta : ℝ) (m : ℕ) (p : XP H) :
    WA H beta m p =
      ∑ j : All H m, LA H beta m j p.1 * RA H beta m j p.2 := by
  classical
  let I := All H m
  let v : I → GaugeT H 2 → ℝ := fun j g => LF H beta m j (GT H 2 g p.1)
  have hA : Continuous (fun g : GaugeT H 2 => GT H 2 g p.1) :=
    p4Q2PZ37ATQ_gaugeFiber_continuous H p.1
  have hi (j : I) : Integrable (v j) (Nu H) := by
    have hc : Continuous (v j) := (p4Q2PZ37ASA_weightedLeft_cont H beta m j).comp hA
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (g : GaugeT H 2) : WA H beta m p =
      ∑ j : I, v j g * RA H beta m j p.2 := by
    calc
      _ = WA H beta m (GT H 2 g p.1,p.2) :=
        (p4Q2PZ37ATP_left_invariant H beta m g p.1 p.2).symm
      _ = _ := p4Q2PZ37ATQ_right_indexed H beta m (GT H 2 g p.1,p.2)
  calc
    _ = ∫ _g : GaugeT H 2, WA H beta m p ∂(Nu H) := by simp
    _ = ∫ g : GaugeT H 2, ∑ j : I, v j g * RA H beta m j p.2 ∂(Nu H) :=
      integral_congr_ae (ae_of_all _ he)
    _ = ∑ j : I, (∫ g : GaugeT H 2, v j g ∂(Nu H)) * RA H beta m j p.2 :=
      p4Q2PZ37ATQ_sum_integral_right_aux (Nu H) v (fun j : I => RA H beta m j p.2) hi
    _ = _ := rfl

private theorem p4Q2PZ37ATQ_sum_filter_aux
    {I : Type*} [Fintype I] (s : Finset I) (f : I → ℝ)
    (hz : ∀ j, j ∉ s → f j = 0) :
    (∑ j : I, f j) = ∑ j ∈ s, f j := by
  classical
  symm
  exact Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hz j hj)

/-- Literal physical finite Taylor kernel, with all vertex-odd terms deleted.
The retained set is an upper support only; even terms may still vanish. -/
theorem p4Q2PZ37ATQ_filtered_indexed (H : ℕ) (beta : ℝ) (m : ℕ) (p : XP H) :
    WA H beta m p =
      ∑ j ∈ Surv H m, LA H beta m j p.1 * RA H beta m j p.2 := by
  classical
  rw [p4Q2PZ37ATQ_double_indexed H beta m p]
  apply p4Q2PZ37ATQ_sum_filter_aux
  intro j hj
  rw [p4Q2PZ37ATQ_right_nonsurvivor_zero H beta m j hj p.2,mul_zero]

theorem p4Q2PZ37ATQ_filtered_tail (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) (p : XP H) :
    |GA H beta p - ∑ j ∈ Surv H m, LA H beta m j p.1 * RA H beta m j p.2| ≤
      PW H beta p * (((L H).length : ℝ)*E beta m) := by
  rw [← p4Q2PZ37ATQ_filtered_indexed H beta m p]
  exact p4Q2PZ37ATO_weighted_tail H beta hb m p

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_average_odd_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_leftAverage
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_rightAverage
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_left_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_right_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_left_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_right_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_right_odd_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_right_nonsurvivor_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_nonzero_requires_survivor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_right_indexed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_double_indexed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_filtered_indexed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATQ_filtered_tail
