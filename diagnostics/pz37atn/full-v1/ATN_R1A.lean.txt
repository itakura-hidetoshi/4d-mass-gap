import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalRightHaarGaussAverageV5_PZ37ATM
import MGAP4D.MathlibAnalytic.PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeAction
import MGAP4D.MathlibAnalytic.PeriodicHypercubicEvenSpecialUnitaryOneSlabHaarL2Transfer
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATN R1A: exact spatial half-weight factorization of the genuine right-Haar Gauss average and physical overlap. No volume-uniform bound. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATN_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATN_two_pos

local instance p4Q2PZ37ATN_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATN_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATN_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATN_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATN_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATN_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATN_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATN_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATN_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATN_nontrivial : Nontrivial G := by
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
local notation "Cross" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingKernel
local notation "Nu" => p4Q2PZ37ATM_gaugeHaar
local notation "RMap" => p4Q2PZ37ATM_rightMap
local notation "GA" => p4Q2PZ37ATM_average
local notation "KF" => p4Q2PZ37ATD_rawFunction
local notation "PAction" => periodicHypercubicEvenSpecialUnitarySpatialSlicePairIndependentGaugeTransform
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator
local notation "PK" => p4Q2PZ37ARC_projectedKernel

local instance p4Q2PZ37ATN_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)

def p4Q2PZ37ATN_pairWeight (H : ℕ) (beta : ℝ) (p : XP H) : ℝ :=
  W H 2 beta p.1 * W H 2 beta p.2
local notation "PW" => p4Q2PZ37ATN_pairWeight

def p4Q2PZ37ATN_crossFunction (H : ℕ) (beta : ℝ) (p : XP H) : ℝ :=
  Cross H 2 beta p.1 p.2
local notation "CF" => p4Q2PZ37ATN_crossFunction

def p4Q2PZ37ATN_crossAverage (H : ℕ) (beta : ℝ) (p : XP H) : ℝ :=
  ∫ g : GaugeT H 2, CF H beta (RMap H (p,g)) ∂(Nu H)
local notation "CA" => p4Q2PZ37ATN_crossAverage

theorem p4Q2PZ37ATN_pairWeight_pos (H : ℕ) (beta : ℝ) (p : XP H) :
    0 < PW H beta p :=
  mul_pos (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_pos H 2 beta p.1)
    (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_pos H 2 beta p.2)

theorem p4Q2PZ37ATN_pairWeight_invariant (H : ℕ) (beta : ℝ)
    (a b : GaugeT H 2) (p : XP H) :
    PW H beta (PAction H 2 a b p) = PW H beta p := by
  change W H 2 beta (GT H 2 a p.1) * W H 2 beta (GT H 2 b p.2) =
    W H 2 beta p.1 * W H 2 beta p.2
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta a p.1,
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta b p.2]

theorem p4Q2PZ37ATN_cross_measurable (H : ℕ) (beta : ℝ) :
    Measurable (CF H beta) :=
  (periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingKernel_continuous H 2 beta).measurable

theorem p4Q2PZ37ATN_crossAverage_measurable (H : ℕ) (beta : ℝ) :
    Measurable (CA H beta) := by
  exact (((p4Q2PZ37ATN_cross_measurable H beta).comp
    (p4Q2PZ37ATM_rightMap_continuous H).measurable).stronglyMeasurable.integral_prod_right'
      (ν := Nu H)).measurable

theorem p4Q2PZ37ATN_cross_bounds (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (p : XP H) :
    0 ≤ CF H beta p ∧ CF H beta p ≤ 1 := by
  change 0 ≤ Cross H 2 beta p.1 p.2 ∧ Cross H 2 beta p.1 p.2 ≤ 1
  refine ⟨(periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingKernel_pos
    H 2 beta p.1 p.2).le, ?_⟩
  rw [periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingKernel_eq_boltzmann]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb)
    (periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingAction_nonneg H 2 h2 p.1 p.2))

theorem p4Q2PZ37ATN_crossAverage_bounds (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (p : XP H) :
    0 ≤ CA H beta p ∧ CA H beta p ≤ 1 := by
  unfold p4Q2PZ37ATN_crossAverage
  have hl : ∀ g : GaugeT H 2, 0 ≤ CF H beta (RMap H (p,g)) :=
    fun g => (p4Q2PZ37ATN_cross_bounds H beta hb (RMap H (p,g))).1
  have hu : ∀ g : GaugeT H 2, CF H beta (RMap H (p,g)) ≤ 1 :=
    fun g => (p4Q2PZ37ATN_cross_bounds H beta hb (RMap H (p,g))).2
  refine ⟨integral_nonneg_of_ae (ae_of_all _ hl), ?_⟩
  have h := integral_mono_of_nonneg (ae_of_all (Nu H) hl)
    (integrable_const (μ := Nu H) (1 : ℝ)) (ae_of_all (Nu H) hu)
  simpa using h

theorem p4Q2PZ37ATN_raw_factor (H : ℕ) (beta : ℝ) (p : XP H) :
    KF H beta p = PW H beta p * CF H beta p := by
  change W H 2 beta p.1 * Cross H 2 beta p.1 p.2 * W H 2 beta p.2 =
    (W H 2 beta p.1 * W H 2 beta p.2) * Cross H 2 beta p.1 p.2
  ring

theorem p4Q2PZ37ATN_right_factor (H : ℕ) (beta : ℝ) (p : XP H) (g : GaugeT H 2) :
    KF H beta (RMap H (p,g)) = PW H beta p * CF H beta (RMap H (p,g)) := by
  rw [p4Q2PZ37ATN_raw_factor]
  have hw : PW H beta (RMap H (p,g)) = PW H beta p := by
    change W H 2 beta p.1 * W H 2 beta (GT H 2 g p.2) =
      W H 2 beta p.1 * W H 2 beta p.2
    rw [periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta g p.2]
  rw [hw]

theorem p4Q2PZ37ATN_average_factor (H : ℕ) (beta : ℝ) (p : XP H) :
    GA H beta p = PW H beta p * CA H beta p := by
  unfold p4Q2PZ37ATM_average p4Q2PZ37ATN_crossAverage
  calc
    _ = ∫ g : GaugeT H 2, PW H beta p * CF H beta (RMap H (p,g)) ∂(Nu H) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun g => p4Q2PZ37ATN_right_factor H beta p g)
    _ = _ := integral_const_mul _ _

theorem p4Q2PZ37ATN_crossAverage_invariant (H : ℕ) (beta : ℝ)
    (a b : GaugeT H 2) (p : XP H) :
    CA H beta (PAction H 2 a b p) = CA H beta p := by
  have h := p4Q2PZ37ATM_average_invariant H beta a b p
  rw [p4Q2PZ37ATN_average_factor H beta (PAction H 2 a b p),
    p4Q2PZ37ATN_average_factor H beta p,
    p4Q2PZ37ATN_pairWeight_invariant H beta a b p] at h
  exact mul_left_cancel₀ (ne_of_gt (p4Q2PZ37ATN_pairWeight_pos H beta p)) h

theorem p4Q2PZ37ATN_crossAverage_linkProduct (H : ℕ) (beta : ℝ) (p : XP H) :
    CA H beta p =
      ∫ g : GaugeT H 2, ((L H).map fun e =>
        specialUnitaryWilsonRelativeKernel 2 beta (p.1 e) (GT H 2 g p.2 e)).prod ∂(Nu H) := by
  rfl

theorem p4Q2PZ37ATN_overlap_factor (H : ℕ) (beta : ℝ) (p : XP H) (g : GaugeT H 2) :
    KF H beta (RMap H (p,g)) * KF H beta p =
      (PW H beta p)^2 * (CF H beta (RMap H (p,g)) * CF H beta p) := by
  rw [p4Q2PZ37ATN_right_factor H beta p g, p4Q2PZ37ATN_raw_factor H beta p]
  ring

theorem p4Q2PZ37ATN_physical_integral_budget (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    1 + ‖PK H beta hb‖^2 =
      (‖T H 2 h2 beta hb‖⁻¹)^2 *
        (∫ g : GaugeT H 2, (∫ p : XP H,
          (PW H beta p)^2 * (CF H beta (RMap H (p,g)) * CF H beta p)
          ∂((Mu H 2).prod (Mu H 2))) ∂(Nu H)) := by
  rw [p4Q2PZ37ATM_physical_integral_budget H beta hb]
  apply congrArg (fun z : ℝ => (‖T H 2 h2 beta hb‖⁻¹)^2 * z)
  apply integral_congr_ae
  exact ae_of_all _ (fun g => integral_congr_ae
    (ae_of_all _ (fun p => p4Q2PZ37ATN_overlap_factor H beta p g)))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_pairWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_crossFunction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_crossAverage
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_pairWeight_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_pairWeight_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_cross_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_crossAverage_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_cross_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_crossAverage_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_raw_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_right_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_average_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_crossAverage_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_crossAverage_linkProduct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_overlap_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATN_physical_integral_budget
