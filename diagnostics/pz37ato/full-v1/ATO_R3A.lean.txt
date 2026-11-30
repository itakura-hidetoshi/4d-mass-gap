import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSpatialHalfWeightCrossingAverageV5_PZ37ATN
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalFiniteSeparableTaylorSlabV5_PZ37ARV
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATO R3A: local Wilson Taylor truncation transported through the literal vertex Haar average. Finite-volume uniform absolute error and right-averaged finite separability. No normalized volume-uniform bound. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATO_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATO_two_pos

local instance p4Q2PZ37ATO_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATO_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATO_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATO_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATO_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATO_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATO_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATO_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATO_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATO_nontrivial : Nontrivial G := by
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
local notation "GA" => p4Q2PZ37ATM_average
local notation "PW" => p4Q2PZ37ATN_pairWeight
local notation "CF" => p4Q2PZ37ATN_crossFunction
local notation "CA" => p4Q2PZ37ATN_crossAverage
local notation "kp" => specialUnitaryWilsonRelativeKernelPartial
local notation "k" => specialUnitaryWilsonRelativeKernel
local notation "E" => p4Q2PZ37ARU_tail
local notation "PS" => p4Q2PZ37ARU_partialSlab
local instance p4Q2PZ37ATO_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)

private theorem p4Q2PZ37ATO_listProd_abs
    {I : Type} (f : I → ℝ) (hf : ∀ i, |f i| ≤ 1) (s : List I) :
    |(s.map f).prod| ≤ 1 := by
  induction s with
  | nil => simp
  | cons i s ih =>
      simp only [List.map_cons,List.prod_cons,abs_mul]
      exact (mul_le_mul (hf i) ih (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)

private theorem p4Q2PZ37ATO_listProd_error
    {I : Type} (f g : I → ℝ) (e : ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (he : ∀ i, |f i-g i| ≤ e) (s : List I) :
    |(s.map f).prod-(s.map g).prod| ≤ (s.length : ℝ)*e := by
  induction s with
  | nil => simp
  | cons i s ih =>
      have hp := p4Q2PZ37ATO_listProd_abs g hg s
      simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.cast_succ]
      calc
        _ = |f i*((s.map f).prod-(s.map g).prod)+(f i-g i)*(s.map g).prod| := by congr 1; ring
        _ ≤ |f i*((s.map f).prod-(s.map g).prod)|+|(f i-g i)*(s.map g).prod| := abs_add_le _ _
        _ ≤ (s.length : ℝ)*e+e := by
          rw [abs_mul,abs_mul]
          have h1 := mul_le_mul_of_nonneg_right (hf i) (abs_nonneg ((s.map f).prod-(s.map g).prod))
          have hprod2 := mul_le_mul_of_nonneg_left hp (abs_nonneg (f i-g i))
          simp only [one_mul] at h1
          simp only [mul_one] at hprod2
          exact add_le_add (h1.trans ih) (hprod2.trans (he i))
        _ = _ := by ring


def p4Q2PZ37ATO_partialCross (H : ℕ) (beta : ℝ) (m : ℕ) (p : XP H) : ℝ :=
  ((L H).map fun e => kp 2 beta m (p.1 e) (p.2 e)).prod
local notation "PC" => p4Q2PZ37ATO_partialCross

def p4Q2PZ37ATO_partialAverage (H : ℕ) (beta : ℝ) (m : ℕ) (p : XP H) : ℝ :=
  ∫ g : GaugeT H 2, PC H beta m (RMap H (p,g)) ∂(Nu H)
local notation "PA" => p4Q2PZ37ATO_partialAverage

def p4Q2PZ37ATO_weightedAverage (H : ℕ) (beta : ℝ) (m : ℕ) (p : XP H) : ℝ :=
  PW H beta p * PA H beta m p
local notation "WA" => p4Q2PZ37ATO_weightedAverage

private theorem p4Q2PZ37ATO_local_continuous (beta : ℝ) (m : ℕ) :
    Continuous (fun p : G × G => kp 2 beta m p.1 p.2) := by
  obtain ⟨a,b,ha,hb,he⟩ := p4Q2PZ37ARV_local_separable beta m
  have h : (fun p : G × G => kp 2 beta m p.1 p.2) =
      fun p => ∑ i, a i p.1 * b i p.2 := funext (fun p => he p.1 p.2)
  rw [h]
  apply continuous_finset_sum
  intro i _
  exact ((ha i).comp continuous_fst).mul ((hb i).comp continuous_snd)

private theorem p4Q2PZ37ATO_cont_list {X I : Type*} [TopologicalSpace X]
    (f : I → X → ℝ) (hf : ∀ i, Continuous (f i)) (s : List I) :
    Continuous (fun x => (s.map fun i => f i x).prod) := by
  induction s with
  | nil => simpa using (continuous_const : Continuous (fun _ : X => (1 : ℝ)))
  | cons i s ih =>
    simpa only [List.map_cons,List.prod_cons] using (hf i).mul ih

theorem p4Q2PZ37ATO_partialCross_continuous (H : ℕ) (beta : ℝ) (m : ℕ) :
    Continuous (PC H beta m) := by
  unfold p4Q2PZ37ATO_partialCross
  apply p4Q2PZ37ATO_cont_list
  intro e
  have hl : Continuous (fun p : XP H => p.1 e) :=
    (continuous_apply e).comp continuous_fst
  have hr : Continuous (fun p : XP H => p.2 e) :=
    (continuous_apply e).comp continuous_snd
  have hc : Continuous (fun p : XP H => (p.1 e,p.2 e)) := hl.prodMk hr
  exact (p4Q2PZ37ATO_local_continuous beta m).comp hc

theorem p4Q2PZ37ATO_partialAverage_measurable (H : ℕ) (beta : ℝ) (m : ℕ) :
    Measurable (PA H beta m) := by
  exact (((p4Q2PZ37ATO_partialCross_continuous H beta m).measurable.comp
    (p4Q2PZ37ATM_rightMap_continuous H).measurable).stronglyMeasurable.integral_prod_right'
      (ν := Nu H)).measurable

theorem p4Q2PZ37ATO_partialCross_abs (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (p : XP H) : |PC H beta m p| ≤ 1 := by
  unfold p4Q2PZ37ATO_partialCross
  exact p4Q2PZ37ATO_listProd_abs _
    (fun e => specialUnitaryWilsonRelativeKernelPartial_abs_le_one h2 beta hb m (p.1 e) (p.2 e)) (L H)

theorem p4Q2PZ37ATO_cross_tail (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (p : XP H) :
    |CF H beta p-PC H beta m p| ≤ ((L H).length : ℝ)*E beta m := by
  unfold p4Q2PZ37ATN_crossFunction
    periodicHypercubicEvenSpecialUnitaryTemporalGaugeCrossingKernel p4Q2PZ37ATO_partialCross
  apply p4Q2PZ37ATO_listProd_error
  · intro e
    have h := specialUnitaryWilsonRelativeKernel_mem_Icc h2 hb (p.1 e) (p.2 e)
    rw [abs_of_nonneg ((Real.exp_pos _).le.trans h.1)]
    exact h.2
  · intro e
    exact specialUnitaryWilsonRelativeKernelPartial_abs_le_one h2 beta hb m (p.1 e) (p.2 e)
  · intro e
    exact p4Q2PZ37ARU_local_tail_bound beta hb m (p.1 e) (p.2 e)

private theorem p4Q2PZ37ATO_integral_abs_aux {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsProbabilityMeasure mu] (f : X → ℝ) (c : ℝ)
    (h : ∀ x, |f x| ≤ c) : |∫ x, f x ∂mu| ≤ c := by
  calc
    _ = ‖∫ x, f x ∂mu‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖f x‖ ∂mu := norm_integral_le_integral_norm f
    _ ≤ ∫ _x : X, c ∂mu := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun x => norm_nonneg (f x)))
        (integrable_const (μ := mu) c)
      exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using h x)
    _ = c := by simp

private theorem p4Q2PZ37ATO_integrable_bound_aux {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsProbabilityMeasure mu] (f : X → ℝ) (hf : Measurable f)
    (h : ∀ x, |f x| ≤ 1) : Integrable f mu := by
  apply (integrable_const (μ := mu) (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using h x)

theorem p4Q2PZ37ATO_partialAverage_abs (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (p : XP H) : |PA H beta m p| ≤ 1 := by
  unfold p4Q2PZ37ATO_partialAverage
  exact p4Q2PZ37ATO_integral_abs_aux (Nu H) _ 1
    (fun g => p4Q2PZ37ATO_partialCross_abs H beta hb m (RMap H (p,g)))

theorem p4Q2PZ37ATO_average_tail (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (p : XP H) :
    |CA H beta p-PA H beta m p| ≤ ((L H).length : ℝ)*E beta m := by
  let f : GaugeT H 2 → ℝ := fun g => CF H beta (RMap H (p,g))
  let q : GaugeT H 2 → ℝ := fun g => PC H beta m (RMap H (p,g))
  have hr : Measurable (fun g : GaugeT H 2 => RMap H (p,g)) :=
    (p4Q2PZ37ATM_rightMap_continuous H).measurable.comp (measurable_const.prodMk measurable_id)
  have hf : Integrable f (Nu H) :=
    p4Q2PZ37ATO_integrable_bound_aux (Nu H) f
      ((p4Q2PZ37ATN_cross_measurable H beta).comp hr)
      (fun g => by
        have h := p4Q2PZ37ATN_cross_bounds H beta hb (RMap H (p,g))
        simpa only [f,abs_of_nonneg h.1] using h.2)
  have hq : Integrable q (Nu H) :=
    p4Q2PZ37ATO_integrable_bound_aux (Nu H) q
      ((p4Q2PZ37ATO_partialCross_continuous H beta m).measurable.comp hr)
      (fun g => p4Q2PZ37ATO_partialCross_abs H beta hb m (RMap H (p,g)))
  change |(∫ g, f g ∂(Nu H))-(∫ g, q g ∂(Nu H))| ≤ _
  rw [← integral_sub hf hq]
  exact p4Q2PZ37ATO_integral_abs_aux (Nu H) _ _
    (fun g => p4Q2PZ37ATO_cross_tail H beta hb m (RMap H (p,g)))

theorem p4Q2PZ37ATO_weighted_tail (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (p : XP H) :
    |GA H beta p-WA H beta m p| ≤
      PW H beta p * (((L H).length : ℝ)*E beta m) := by
  rw [p4Q2PZ37ATN_average_factor H beta p]
  unfold p4Q2PZ37ATO_weightedAverage
  rw [← mul_sub,abs_mul,abs_of_pos (p4Q2PZ37ATN_pairWeight_pos H beta p)]
  exact mul_le_mul_of_nonneg_left (p4Q2PZ37ATO_average_tail H beta hb m p)
    (p4Q2PZ37ATN_pairWeight_pos H beta p).le

theorem p4Q2PZ37ATO_weighted_eq_slab_average (H : ℕ) (beta : ℝ) (m : ℕ) (p : XP H) :
    WA H beta m p = ∫ g : GaugeT H 2, PS H beta m p.1 (GT H 2 g p.2) ∂(Nu H) := by
  unfold p4Q2PZ37ATO_weightedAverage p4Q2PZ37ATO_partialAverage
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change (W H 2 beta p.1 * W H 2 beta p.2) *
    ((L H).map fun e => kp 2 beta m (p.1 e) (GT H 2 g p.2 e)).prod =
    W H 2 beta p.1 * ((L H).map fun e =>
      kp 2 beta m (p.1 e) (GT H 2 g p.2 e)).prod * W H 2 beta (GT H 2 g p.2)
  rw [periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta g p.2]
  ring

theorem p4Q2PZ37ATO_average_tendsto (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (p : XP H) : Tendsto (fun m => PA H beta m p) atTop (𝓝 (CA H beta p)) := by
  have h := p4Q2PZ37ARU_tail_tendsto_zero beta
  have hl : Tendsto (fun n => ((L H).length : ℝ)*E beta n) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul ((L H).length : ℝ)
  apply Metric.tendsto_atTop.2
  intro r hr
  obtain ⟨d,hd⟩ := eventually_atTop.1 ((tendsto_order.mp hl).2 r hr)
  refine ⟨d,fun n hn => ?_⟩
  rw [Real.dist_eq,abs_sub_comm]
  exact (p4Q2PZ37ATO_average_tail H beta hb n p).trans_lt (hd n hn)

private theorem p4Q2PZ37ATO_gaugeMap_continuous (H : ℕ) :
    Continuous (fun p : Cfg H 2 × GaugeT H 2 => GT H 2 p.2 p.1) := by
  have h : Continuous (fun p : Cfg H 2 × GaugeT H 2 => ((p.1,p.1),p.2)) :=
    (continuous_fst.prodMk continuous_fst).prodMk continuous_snd
  exact continuous_snd.comp ((p4Q2PZ37ATM_rightMap_continuous H).comp h)

def p4Q2PZ37ATO_averageRight (H : ℕ) (f : Cfg H 2 → ℝ) (B : Cfg H 2) : ℝ :=
  ∫ g : GaugeT H 2, f (GT H 2 g B) ∂(Nu H)

theorem p4Q2PZ37ATO_averageRight_measurable (H : ℕ) (f : Cfg H 2 → ℝ)
    (hf : Measurable f) : Measurable (p4Q2PZ37ATO_averageRight H f) := by
  exact ((hf.comp (p4Q2PZ37ATO_gaugeMap_continuous H).measurable).stronglyMeasurable.integral_prod_right'
    (ν := Nu H)).measurable

private theorem p4Q2PZ37ATO_gaugeFiber_continuous (H : ℕ) (B : Cfg H 2) :
    Continuous (fun g : GaugeT H 2 => GT H 2 g B) := by
  apply continuous_pi
  intro e
  change Continuous (fun g : GaugeT H 2 =>
    g e.1 * B e * (g (periodicHypercubicEvenSpatialSliceShift H e.1 e.2))⁻¹)
  fun_prop

private theorem p4Q2PZ37ATO_integral_preserving_aux
    {X : Type*} [MeasurableSpace X] (nu : Measure X)
    (r : X → X) (hr : MeasurePreserving r nu nu)
    (f : X → ℝ) (hf : Measurable f) :
    (∫ x, f (r x) ∂nu) = ∫ x, f x ∂nu := by
  have h := integral_map_of_stronglyMeasurable (μ := nu)
    (f := f) hr.measurable hf.stronglyMeasurable
  rw [hr.map_eq] at h
  exact h.symm

private theorem p4Q2PZ37ATO_action_comp_right (H : ℕ)
    (g b : GaugeT H 2) (B : Cfg H 2) :
    GT H 2 g (GT H 2 b B) = GT H 2 ((1 : GaugeT H 2)*g*b) B := by
  rw [one_mul]
  exact (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_mul H 2 g b B).symm

theorem p4Q2PZ37ATO_averageRight_invariant (H : ℕ) (f : Cfg H 2 → ℝ)
    (hf : Measurable f) (b : GaugeT H 2) (B : Cfg H 2) :
    p4Q2PZ37ATO_averageRight H f (GT H 2 b B) =
      p4Q2PZ37ATO_averageRight H f B := by
  let q : GaugeT H 2 → ℝ := fun g => f (GT H 2 g B)
  have hq : Measurable q :=
    hf.comp (p4Q2PZ37ATO_gaugeFiber_continuous H B).measurable
  let r : GaugeT H 2 → GaugeT H 2 := fun g => (1 : GaugeT H 2)*g*b
  have hp : MeasurePreserving r (Nu H) (Nu H) :=
    normalizedCompactHaar_measurePreserving_mul_left_right (GaugeT H 2) 1 b
  have he (g : GaugeT H 2) : f (GT H 2 g (GT H 2 b B)) = q (r g) :=
    congrArg f (p4Q2PZ37ATO_action_comp_right H g b B)
  change (∫ g : GaugeT H 2, f (GT H 2 g (GT H 2 b B)) ∂(Nu H)) =
    ∫ g : GaugeT H 2, q g ∂(Nu H)
  calc
    _ = ∫ g : GaugeT H 2, q (r g) ∂(Nu H) :=
      integral_congr_ae (ae_of_all _ he)
    _ = _ := p4Q2PZ37ATO_integral_preserving_aux (Nu H) r hp q hq

private theorem p4Q2PZ37ATO_sum_integral_aux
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

/-- Existing finite Taylor factors survive one-sided averaging with no increase
in their index budget. Only the right factors are asserted gauge invariant. -/
theorem p4Q2PZ37ATO_weighted_separable (H : ℕ) (beta : ℝ) (m : ℕ) :
    ∃ a b : Fin (p4Q2PZ37ARV_slabTerms H m) → Cfg H 2 → ℝ,
      (∀ i, Continuous (a i)) ∧ (∀ i, Measurable (b i)) ∧
      (∀ i (g : GaugeT H 2) B, b i (GT H 2 g B) = b i B) ∧
      ∀ p : XP H, WA H beta m p = ∑ i, a i p.1*b i p.2 := by
  classical
  obtain ⟨a,b,ha,hb,he⟩ := p4Q2PZ37ARV_slab_separable H beta m
  refine ⟨a,fun i => p4Q2PZ37ATO_averageRight H (b i),ha,
    fun i => p4Q2PZ37ATO_averageRight_measurable H (b i) (hb i).measurable,
    fun i g B => p4Q2PZ37ATO_averageRight_invariant H (b i) (hb i).measurable g B,?_⟩
  intro p
  rw [p4Q2PZ37ATO_weighted_eq_slab_average]
  let I := Fin (p4Q2PZ37ARV_slabTerms H m)
  let v : I → GaugeT H 2 → ℝ := fun i g => b i (GT H 2 g p.2)
  have hB : Continuous (fun g : GaugeT H 2 => GT H 2 g p.2) :=
    p4Q2PZ37ATO_gaugeFiber_continuous H p.2
  have hi (i : I) : Integrable (v i) (Nu H) := by
    have hc : Continuous (v i) := (hb i).comp hB
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (g : GaugeT H 2) :
      PS H beta m p.1 (GT H 2 g p.2) = ∑ i : I, a i p.1*v i g :=
    he p.1 (GT H 2 g p.2)
  calc
    _ = ∫ g : GaugeT H 2, ∑ i : I, a i p.1*v i g ∂(Nu H) :=
      integral_congr_ae (ae_of_all _ heq)
    _ = ∑ i : I, a i p.1*(∫ g : GaugeT H 2, v i g ∂(Nu H)) :=
      p4Q2PZ37ATO_sum_integral_aux (Nu H) (fun i : I => a i p.1) v hi
    _ = _ := rfl

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_partialCross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_partialAverage
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_weightedAverage
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_partialCross_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_partialAverage_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_partialCross_abs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_cross_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_partialAverage_abs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_average_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_weighted_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_weighted_eq_slab_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_average_tendsto
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_averageRight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_averageRight_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_averageRight_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATO_weighted_separable
