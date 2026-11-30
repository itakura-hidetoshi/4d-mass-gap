import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalCrossingTaylorHaarApproximationV5_PZ37ATO
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATP R1A: diagonal gauge invariance of the actual finite Taylor kernel, independent endpoint invariance after right Haar averaging, double physical separability and exact L2 carrier membership. No volume-uniform normalized bound. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATP_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATP_two_pos

local instance p4Q2PZ37ATP_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATP_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATP_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATP_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATP_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATP_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATP_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATP_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATP_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATP_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00





local notation "GaugeT" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
local notation "GT" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform
local notation "XP" => fun H : ℕ => Cfg H 2 × Cfg H 2
local notation "W" => periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight
local notation "Nu" => p4Q2PZ37ATM_gaugeHaar
local notation "RMap" => p4Q2PZ37ATM_rightMap
local notation "PW" => p4Q2PZ37ATN_pairWeight
local notation "PC" => p4Q2PZ37ATO_partialCross
local notation "PA" => p4Q2PZ37ATO_partialAverage
local notation "WA" => p4Q2PZ37ATO_weightedAverage
local notation "Avg" => p4Q2PZ37ATO_averageRight
local notation "kp" => specialUnitaryWilsonRelativeKernelPartial
local notation "Tr" => specialUnitaryNormalizedTraceRelativeKernel
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Shift" => periodicHypercubicEvenSpatialSliceShift
local notation "PAction" => periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform
local notation "Carrier" => periodicHypercubicEvenSpecialUnitaryPhysicalPairCarrier
local notation "QG" => periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection

local instance p4Q2PZ37ATP_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)
local instance p4Q2PZ37ATP_sliceProb (H : ℕ) : IsProbabilityMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance

theorem p4Q2PZ37ATP_trace_conj (u v : G) :
    normalizedSpecialUnitaryRealTrace 2 (u*v*u⁻¹) =
      normalizedSpecialUnitaryRealTrace 2 v := by
  have he := specialUnitaryWilsonPlaquetteEnergy_conjInvariant (N := 2) u v
  simp only [specialUnitaryWilsonPlaquetteEnergy_eq] at he
  linarith only [he]

theorem p4Q2PZ37ATP_local_trace_diagonal (H : ℕ)
    (g : GaugeT H 2) (A B : Cfg H 2) (e : Link H) :
    Tr 2 (GT H 2 g A e) (GT H 2 g B e) = Tr 2 (A e) (B e) := by
  unfold specialUnitaryNormalizedTraceRelativeKernel
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_relative H 2 g A B e]
  exact p4Q2PZ37ATP_trace_conj (g (Shift H e.1 e.2)) ((A e)⁻¹*B e)

theorem p4Q2PZ37ATP_local_partial_diagonal (H : ℕ) (beta : ℝ) (m : ℕ)
    (g : GaugeT H 2) (A B : Cfg H 2) (e : Link H) :
    kp 2 beta m (GT H 2 g A e) (GT H 2 g B e) = kp 2 beta m (A e) (B e) := by
  have ht := p4Q2PZ37ATP_local_trace_diagonal H g A B e
  simp only [specialUnitaryWilsonRelativeKernelPartial,
    RealHilbertKernelFeature.exponentialPartialKernel_eq_sum,ht]

theorem p4Q2PZ37ATP_partialCross_diagonal (H : ℕ) (beta : ℝ) (m : ℕ)
    (g : GaugeT H 2) (A B : Cfg H 2) :
    PC H beta m (GT H 2 g A, GT H 2 g B) = PC H beta m (A,B) := by
  have h : (fun e : Link H => kp 2 beta m (GT H 2 g A e) (GT H 2 g B e)) =
      (fun e : Link H => kp 2 beta m (A e) (B e)) :=
    funext (p4Q2PZ37ATP_local_partial_diagonal H beta m g A B)
  exact congrArg (fun f : Link H → ℝ => ((L H).map f).prod) h

private theorem p4Q2PZ37ATP_action_transport (H : ℕ)
    (a b g : GaugeT H 2) (B : Cfg H 2) :
    GT H 2 a (GT H 2 (a⁻¹*g*b) B) = GT H 2 g (GT H 2 b B) := by
  have hg : a * (a⁻¹*g*b) = g*b := by group
  calc
    _ = GT H 2 (a*(a⁻¹*g*b)) B :=
      (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_mul H 2 a (a⁻¹*g*b) B).symm
    _ = GT H 2 (g*b) B := congrArg (fun q : GaugeT H 2 => GT H 2 q B) hg
    _ = _ := periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_mul H 2 g b B

theorem p4Q2PZ37ATP_integrand_transport (H : ℕ) (beta : ℝ) (m : ℕ)
    (a b g : GaugeT H 2) (p : XP H) :
    PC H beta m (RMap H (PAction H 2 a b p,g)) =
      PC H beta m (RMap H (p,a⁻¹*g*b)) := by
  change PC H beta m (GT H 2 a p.1,GT H 2 g (GT H 2 b p.2)) =
    PC H beta m (p.1,GT H 2 (a⁻¹*g*b) p.2)
  rw [← p4Q2PZ37ATP_action_transport H a b g p.2]
  exact p4Q2PZ37ATP_partialCross_diagonal H beta m a p.1 (GT H 2 (a⁻¹*g*b) p.2)

private theorem p4Q2PZ37ATP_integral_preserving_aux
    {X : Type*} [MeasurableSpace X] (nu : Measure X)
    (r : X → X) (hr : MeasurePreserving r nu nu)
    (f : X → ℝ) (hf : Measurable f) :
    (∫ x, f (r x) ∂nu) = ∫ x, f x ∂nu := by
  have h := integral_map_of_stronglyMeasurable (μ := nu)
    (f := f) hr.measurable hf.stronglyMeasurable
  rw [hr.map_eq] at h
  exact h.symm

theorem p4Q2PZ37ATP_partialAverage_invariant (H : ℕ) (beta : ℝ) (m : ℕ)
    (a b : GaugeT H 2) (p : XP H) :
    PA H beta m (PAction H 2 a b p) = PA H beta m p := by
  let f : GaugeT H 2 → ℝ := fun g => PC H beta m (RMap H (p,g))
  have hf : Measurable f := (p4Q2PZ37ATO_partialCross_continuous H beta m).measurable.comp
    ((p4Q2PZ37ATM_rightMap_continuous H).measurable.comp
      (measurable_const.prodMk measurable_id))
  have hr : MeasurePreserving (fun g : GaugeT H 2 => a⁻¹*g*b) (Nu H) (Nu H) :=
    normalizedCompactHaar_measurePreserving_mul_left_right (GaugeT H 2) a⁻¹ b
  calc
    _ = ∫ g : GaugeT H 2, f (a⁻¹*g*b) ∂(Nu H) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun g => p4Q2PZ37ATP_integrand_transport H beta m a b g p)
    _ = _ := p4Q2PZ37ATP_integral_preserving_aux (Nu H) _ hr f hf

theorem p4Q2PZ37ATP_weighted_invariant (H : ℕ) (beta : ℝ) (m : ℕ)
    (a b : GaugeT H 2) (p : XP H) :
    WA H beta m (PAction H 2 a b p) = WA H beta m p := by
  unfold p4Q2PZ37ATO_weightedAverage
  rw [p4Q2PZ37ATN_pairWeight_invariant H beta a b p,
    p4Q2PZ37ATP_partialAverage_invariant H beta m a b p]

theorem p4Q2PZ37ATP_left_invariant (H : ℕ) (beta : ℝ) (m : ℕ)
    (a : GaugeT H 2) (A B : Cfg H 2) :
    WA H beta m (GT H 2 a A,B) = WA H beta m (A,B) := by
  have h := p4Q2PZ37ATP_weighted_invariant H beta m a 1 (A,B)
  change WA H beta m (GT H 2 a A,GT H 2 1 B) = WA H beta m (A,B) at h
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_one] at h
  exact h

private theorem p4Q2PZ37ATP_gaugeFiber_continuous (H : ℕ) (B : Cfg H 2) :
    Continuous (fun g : GaugeT H 2 => GT H 2 g B) := by
  apply continuous_pi
  intro e
  change Continuous (fun g : GaugeT H 2 => g e.1 * B e * (g (Shift H e.1 e.2))⁻¹)
  fun_prop

private theorem p4Q2PZ37ATP_sum_integral_right_aux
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

/-- Both endpoint factors are independently gauge invariant without increasing
the original finite index budget. This is not a minimal-rank statement. -/
theorem p4Q2PZ37ATP_double_separable (H : ℕ) (beta : ℝ) (m : ℕ) :
    ∃ a b : Fin (p4Q2PZ37ARV_slabTerms H m) → Cfg H 2 → ℝ,
      (∀ i, Measurable (a i)) ∧ (∀ i, Measurable (b i)) ∧
      (∀ i (g : GaugeT H 2) A, a i (GT H 2 g A) = a i A) ∧
      (∀ i (g : GaugeT H 2) B, b i (GT H 2 g B) = b i B) ∧
      ∀ p : XP H, WA H beta m p = ∑ i, a i p.1*b i p.2 := by
  classical
  obtain ⟨a,b,ha,hb,hbi,he⟩ := p4Q2PZ37ATO_weighted_separable H beta m
  refine ⟨fun i => Avg H (a i),b,
    fun i => p4Q2PZ37ATO_averageRight_measurable H (a i) (ha i).measurable,hb,
    fun i g A => p4Q2PZ37ATO_averageRight_invariant H (a i) (ha i).measurable g A,hbi,?_⟩
  intro p
  let I := Fin (p4Q2PZ37ARV_slabTerms H m)
  let v : I → GaugeT H 2 → ℝ := fun i g => a i (GT H 2 g p.1)
  have hA : Continuous (fun g : GaugeT H 2 => GT H 2 g p.1) :=
    p4Q2PZ37ATP_gaugeFiber_continuous H p.1
  have hi (i : I) : Integrable (v i) (Nu H) := by
    have hc : Continuous (v i) := (ha i).comp hA
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (g : GaugeT H 2) : WA H beta m p = ∑ i : I, v i g*b i p.2 := by
    calc
      _ = WA H beta m (GT H 2 g p.1,p.2) :=
        (p4Q2PZ37ATP_left_invariant H beta m g p.1 p.2).symm
      _ = _ := he (GT H 2 g p.1,p.2)
  calc
    _ = ∫ _g : GaugeT H 2, WA H beta m p ∂(Nu H) := by simp
    _ = ∫ g : GaugeT H 2, ∑ i : I, v i g*b i p.2 ∂(Nu H) :=
      integral_congr_ae (ae_of_all _ heq)
    _ = ∑ i : I, (∫ g : GaugeT H 2, v i g ∂(Nu H))*b i p.2 :=
      p4Q2PZ37ATP_sum_integral_right_aux (Nu H) v (fun i : I => b i p.2) hi
    _ = _ := rfl

theorem p4Q2PZ37ATP_weighted_measurable (H : ℕ) (beta : ℝ) (m : ℕ) :
    Measurable (WA H beta m) := by
  have hw : Measurable (W H 2 beta) :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_continuous H 2 beta).measurable
  have hl : Measurable (fun p : XP H => W H 2 beta p.1) := hw.comp measurable_fst
  have hr : Measurable (fun p : XP H => W H 2 beta p.2) := hw.comp measurable_snd
  change Measurable (fun p : XP H => (W H 2 beta p.1*W H 2 beta p.2)*PA H beta m p)
  exact (hl.mul hr).mul (p4Q2PZ37ATO_partialAverage_measurable H beta m)

theorem p4Q2PZ37ATP_weighted_abs (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ)
    (p : XP H) : |WA H beta m p| ≤ 1 := by
  have hwa : W H 2 beta p.1 ≤ 1 :=
    GroundStatePosteriorJoint.p4Q2PZ37AIU_originalSpatialHalfweight_le_one H beta hb p.1
  have hwb : W H 2 beta p.2 ≤ 1 :=
    GroundStatePosteriorJoint.p4Q2PZ37AIU_originalSpatialHalfweight_le_one H beta hb p.2
  have hw : PW H beta p ≤ 1 := by
    change W H 2 beta p.1*W H 2 beta p.2 ≤ 1
    calc
      _ ≤ (1 : ℝ)*1 := mul_le_mul hwa hwb
        (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_pos H 2 beta p.2).le (by norm_num)
      _ = _ := one_mul 1
  unfold p4Q2PZ37ATO_weightedAverage
  rw [abs_mul,abs_of_pos (p4Q2PZ37ATN_pairWeight_pos H beta p)]
  calc
    _ ≤ (1 : ℝ)*1 := mul_le_mul hw (p4Q2PZ37ATO_partialAverage_abs H beta hb m p)
      (abs_nonneg _) (by norm_num)
    _ = _ := one_mul 1

private abbrev p4Q2PZ37ATP_pairHaar (H : ℕ) : Measure (XP H) :=
  (Mu H 2).prod (Mu H 2)
local notation "PM" => p4Q2PZ37ATP_pairHaar
local notation "XPair" => fun H : ℕ => Lp ℝ 2 (PM H)

theorem p4Q2PZ37ATP_weighted_memLp (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    MemLp (WA H beta m) 2 (PM H) := by
  apply MemLp.of_bound (p4Q2PZ37ATP_weighted_measurable H beta m).aestronglyMeasurable 1
  apply ae_of_all
  intro p
  rw [Real.norm_eq_abs]
  exact p4Q2PZ37ATP_weighted_abs H beta hb m p

def p4Q2PZ37ATP_weightedL2 (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) : XPair H :=
  (p4Q2PZ37ATP_weighted_memLp H beta hb m).toLp (WA H beta m)

local notation "WL" => p4Q2PZ37ATP_weightedL2

theorem p4Q2PZ37ATP_weighted_ae (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    (fun p => WL H beta hb m p) =ᵐ[PM H] WA H beta m :=
  (p4Q2PZ37ATP_weighted_memLp H beta hb m).coeFn_toLp

theorem p4Q2PZ37ATP_weighted_physical (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    WL H beta hb m ∈ Carrier H 2 := by
  apply (periodicHypercubicEvenSpecialUnitary_mem_physicalPairCarrier_iff_independentGaugeFixed
    H 2 (WL H beta hb m)).2
  intro a b
  have he := periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugePullbackLinearIsometry_coeFn
    H 2 a b (WL H beta hb m)
  have ha := p4Q2PZ37ATP_weighted_ae H beta hb m
  have hp := (periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform_measurePreserving
    H 2 a b).quasiMeasurePreserving.ae_eq ha
  apply Lp.ext
  filter_upwards [he,ha,hp] with p h₀ h₁ h₃
  calc
    _ = WL H beta hb m (PAction H 2 a b p) := h₀
    _ = WA H beta m (PAction H 2 a b p) := h₃
    _ = WA H beta m p := p4Q2PZ37ATP_weighted_invariant H beta m a b p
    _ = _ := h₁.symm

theorem p4Q2PZ37ATP_weighted_gauss_fixed (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    QG H 2 (WL H beta hb m) = WL H beta hb m :=
  (periodicHypercubicEvenSpecialUnitarySpatialSlicePairCompletedGaussProjection_eq_self_iff
    H 2 (WL H beta hb m)).2 (p4Q2PZ37ATP_weighted_physical H beta hb m)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_trace_conj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_local_trace_diagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_local_partial_diagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_partialCross_diagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_integrand_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_partialAverage_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_weighted_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_left_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_double_separable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_weighted_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_weighted_abs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_weighted_memLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_weightedL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_weighted_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_weighted_physical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATP_weighted_gauss_fixed
