import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFiniteMeasureInvarianceV5_PZ37AYZ
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Uniform random scan of the actual AYY joint kernels. The finite
measure mean is used for both scan and Cesaro averaging. The empty
scan is the identity. Exact marginal preservation and the additive
Cesaro balance do not assume a stationary coupling. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

def p4Q2PZ37AZA_mean {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (m : I → Measure X) : Measure X :=
  (s.card : ℝ≥0∞)⁻¹ • (∑ i ∈ s, m i)
local notation "Mean" => p4Q2PZ37AZA_mean

theorem p4Q2PZ37AZA_mean_apply {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (m : I → Measure X) (t : Set X) :
    Mean s m t = (s.card : ℝ≥0∞)⁻¹ * ∑ i ∈ s, m i t := by
  unfold p4Q2PZ37AZA_mean
  rw [Measure.smul_apply, smul_eq_mul, Measure.finset_sum_apply]

theorem p4Q2PZ37AZA_mean_constant {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (hs : s.Nonempty) (m : I → Measure X) (v : Measure X)
    (h : ∀ i ∈ s, m i = v) : Mean s m = v := by
  have hn : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have ht : (s.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  ext t _
  rw [p4Q2PZ37AZA_mean_apply]
  calc
    _ = (s.card : ℝ≥0∞)⁻¹ * (∑ i ∈ s, v t) := by
      congr 1
      exact Finset.sum_congr rfl (fun i hi => congrArg (fun q : Measure X => q t) (h i hi))
    _ = (s.card : ℝ≥0∞)⁻¹ * ((s.card : ℝ≥0∞) * v t) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = _ := ENNReal.inv_mul_cancel_left hn ht

theorem p4Q2PZ37AZA_mean_probability {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (hs : s.Nonempty) (m : I → Measure X)
    (h : ∀ i ∈ s, IsProbabilityMeasure (m i)) : IsProbabilityMeasure (Mean s m) := by
  have hn : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  constructor
  rw [p4Q2PZ37AZA_mean_apply]
  have he : (∑ i ∈ s, m i univ) = (s.card : ℝ≥0∞) := by
    calc
      _ = ∑ i ∈ s, (1 : ℝ≥0∞) := Finset.sum_congr rfl (fun i hi => (h i hi).measure_univ)
      _ = _ := by simp
  rw [he]
  exact ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _)

theorem p4Q2PZ37AZA_mean_map {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset I) (m : I → Measure X) (f : X → Y) (hf : Measurable f) :
    Measure.map f (Mean s m) = Mean s (fun i => Measure.map f (m i)) := by
  ext t ht
  rw [Measure.map_apply hf ht,p4Q2PZ37AZA_mean_apply,p4Q2PZ37AZA_mean_apply]
  simp_rw [Measure.map_apply hf ht]

theorem p4Q2PZ37AZA_mean_bind_left {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset I) (m : I → Measure X) (k : Kernel X Y) :
    (Mean s m).bind k = Mean s (fun i => (m i).bind k) := by
  ext t ht
  rw [Measure.bind_apply ht k.aemeasurable,p4Q2PZ37AZA_mean_apply]
  unfold p4Q2PZ37AZA_mean
  rw [lintegral_smul_measure,lintegral_finset_sum_measure,smul_eq_mul]
  simp_rw [Measure.bind_apply ht k.aemeasurable]

def p4Q2PZ37AZA_meanKernel {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset I) (k : I → Kernel X Y) : Kernel X Y where
  toFun := fun x => Mean s (fun i => k i x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro t ht
    simp_rw [p4Q2PZ37AZA_mean_apply]
    exact (s.measurable_fun_sum (fun i _ => (k i).measurable_coe ht)).const_mul _
local notation "MK" => p4Q2PZ37AZA_meanKernel

theorem p4Q2PZ37AZA_meanKernel_markov {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset I) (hs : s.Nonempty) (k : I → Kernel X Y)
    (hk : ∀ i ∈ s, IsMarkovKernel (k i)) : IsMarkovKernel (MK s k) := by
  constructor
  intro x
  exact p4Q2PZ37AZA_mean_probability s hs (fun i => k i x)
    (fun i hi => (hk i hi).isProbabilityMeasure x)

theorem p4Q2PZ37AZA_mean_bind_right {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset I) (k : I → Kernel X Y) (m : Measure X) :
    m.bind (MK s k) = Mean s (fun i => m.bind (k i)) := by
  ext t ht
  rw [Measure.bind_apply ht (Kernel.aemeasurable _),p4Q2PZ37AZA_mean_apply]
  change (∫⁻ x, Mean s (fun i => k i x) t ∂m) = _
  simp_rw [p4Q2PZ37AZA_mean_apply]
  have hm : ∀ i ∈ s, Measurable (fun x => k i x t) := fun i _ => (k i).measurable_coe ht
  rw [lintegral_const_mul _ (s.measurable_fun_sum hm),lintegral_finset_sum s hm]
  simp_rw [Measure.bind_apply ht (Kernel.aemeasurable _)]

theorem p4Q2PZ37AZA_mean_integral {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (m : I → Measure X) (f : X → ℝ)
    (hf : ∀ i ∈ s, Integrable f (m i)) :
    (∫ x, f x ∂Mean s m) = ((s.card : ℝ≥0∞)⁻¹).toReal * ∑ i ∈ s, ∫ x, f x ∂m i := by
  unfold p4Q2PZ37AZA_mean
  rw [integral_smul_measure, integral_finset_sum_measure hf, smul_eq_mul]

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "P" => (Cfg × Cfg)
local notation "Single" => p4Q2PZ37AYY_single
local notation "Joint" => p4Q2PZ37AYY_joint
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AZA_scan (beta : ℝ) (S : Finset IE) : Kernel P P :=
  if S.Nonempty then MK S (fun e => Joint beta {e}) else Kernel.id
local notation "Scan" => p4Q2PZ37AZA_scan

theorem p4Q2PZ37AZA_scan_markov (beta : ℝ) (S : Finset IE) :
    IsMarkovKernel (Scan beta S) := by
  unfold p4Q2PZ37AZA_scan
  split
  · rename_i h
    exact p4Q2PZ37AZA_meanKernel_markov S h _ (fun e _ => p4Q2PZ37AYY_joint_markov beta {e})
  · infer_instance

theorem p4Q2PZ37AZA_scan_empty (beta : ℝ) : Scan beta ∅ = Kernel.id := by
  simp [p4Q2PZ37AZA_scan]

theorem p4Q2PZ37AZA_scan_bind_probability (beta : ℝ) (S : Finset IE)
    (gamma : Measure P) [IsProbabilityMeasure gamma] :
    IsProbabilityMeasure (gamma.bind (Scan beta S)) := by
  letI := p4Q2PZ37AZA_scan_markov beta S
  apply isProbabilityMeasure_bind (Kernel.aemeasurable _)
  exact ae_of_all gamma (fun p => inferInstanceAs (IsProbabilityMeasure (Scan beta S p)))

theorem p4Q2PZ37AZA_scan_marginals (beta : ℝ) (S : Finset IE)
    (A B : Cfg) (gamma : Measure P)
    (hA : Measure.map Prod.fst gamma = Single beta S A)
    (hB : Measure.map Prod.snd gamma = Single beta S B) :
    Measure.map Prod.fst (gamma.bind (Scan beta S)) = Single beta S A ∧
      Measure.map Prod.snd (gamma.bind (Scan beta S)) = Single beta S B := by
  by_cases hS : S.Nonempty
  · rw [p4Q2PZ37AZA_scan,if_pos hS,p4Q2PZ37AZA_mean_bind_right]
    have hm (e : IE) (he : e ∈ S) :=
      p4Q2PZ37AYZ_joint_preserves_gibbs beta {e} S
        (Finset.singleton_subset_iff.mpr he) A B gamma hA hB
    constructor
    · rw [p4Q2PZ37AZA_mean_map S _ Prod.fst measurable_fst]
      exact p4Q2PZ37AZA_mean_constant S hS _ _ (fun e he => (hm e he).1)
    · rw [p4Q2PZ37AZA_mean_map S _ Prod.snd measurable_snd]
      exact p4Q2PZ37AZA_mean_constant S hS _ _ (fun e he => (hm e he).2)
  · rw [p4Q2PZ37AZA_scan,if_neg hS]
    have he : gamma.bind (Kernel.id : Kernel P P) = gamma := by
      exact Measure.bind_dirac (m := gamma)
    rw [he]
    exact ⟨hA,hB⟩

theorem p4Q2PZ37AZA_scan_expectation_cont (beta : ℝ) (S : Finset IE)
    (F : P → ℝ) (hf : Continuous F) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖F z‖ ≤ C) :
    Continuous (fun p : P => ∫ z, F z ∂Scan beta S p) := by
  by_cases hS : S.Nonempty
  · simp only [p4Q2PZ37AZA_scan,if_pos hS]
    have he (p : P) :
        (∫ z, F z ∂MK S (fun e => Joint beta {e}) p) =
          ((S.card : ℝ≥0∞)⁻¹).toReal * ∑ e ∈ S, ∫ z, F z ∂Joint beta {e} p := by
      change (∫ z, F z ∂Mean S (fun e => Joint beta {e} p)) = _
      apply p4Q2PZ37AZA_mean_integral
      intro e _
      letI := p4Q2PZ37AYY_joint_markov beta {e}
      exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [he]
    exact continuous_const.mul (continuous_finset_sum _ (fun e _ =>
      p4Q2PZ37AYY_joint_expectation_cont beta {e} F hf C hC hb))
  · simp only [p4Q2PZ37AZA_scan,if_neg hS,Kernel.id_apply,integral_dirac]
    exact hf

def p4Q2PZ37AZA_iterate (beta : ℝ) (S : Finset IE) (gamma : Measure P) (n : ℕ) : Measure P :=
  Nat.rec gamma (fun _ m => m.bind (Scan beta S)) n
local notation "Iter" => p4Q2PZ37AZA_iterate

theorem p4Q2PZ37AZA_iterate_probability (beta : ℝ) (S : Finset IE)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (n : ℕ) :
    IsProbabilityMeasure (Iter beta S gamma n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure gamma)
  | succ n ih =>
    letI := ih
    exact p4Q2PZ37AZA_scan_bind_probability beta S (Iter beta S gamma n)

theorem p4Q2PZ37AZA_iterate_marginals (beta : ℝ) (S : Finset IE)
    (A B : Cfg) (gamma : Measure P)
    (hA : Measure.map Prod.fst gamma = Single beta S A)
    (hB : Measure.map Prod.snd gamma = Single beta S B) (n : ℕ) :
    Measure.map Prod.fst (Iter beta S gamma n) = Single beta S A ∧
      Measure.map Prod.snd (Iter beta S gamma n) = Single beta S B := by
  induction n with
  | zero => exact ⟨hA,hB⟩
  | succ n ih =>
    exact p4Q2PZ37AZA_scan_marginals beta S A B (Iter beta S gamma n) ih.1 ih.2

def p4Q2PZ37AZA_cesaro (beta : ℝ) (S : Finset IE) (gamma : Measure P) (n : ℕ) : Measure P :=
  Mean (Finset.range (n+1)) (Iter beta S gamma)
local notation "Ces" => p4Q2PZ37AZA_cesaro

theorem p4Q2PZ37AZA_cesaro_probability (beta : ℝ) (S : Finset IE)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (n : ℕ) :
    IsProbabilityMeasure (Ces beta S gamma n) := by
  apply p4Q2PZ37AZA_mean_probability
  · exact ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩
  · intro i _
    exact p4Q2PZ37AZA_iterate_probability beta S gamma i

theorem p4Q2PZ37AZA_cesaro_marginals (beta : ℝ) (S : Finset IE)
    (A B : Cfg) (gamma : Measure P)
    (hA : Measure.map Prod.fst gamma = Single beta S A)
    (hB : Measure.map Prod.snd gamma = Single beta S B) (n : ℕ) :
    Measure.map Prod.fst (Ces beta S gamma n) = Single beta S A ∧
      Measure.map Prod.snd (Ces beta S gamma n) = Single beta S B := by
  have hs : (Finset.range (n+1)).Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩
  unfold p4Q2PZ37AZA_cesaro
  constructor
  · rw [p4Q2PZ37AZA_mean_map _ _ Prod.fst measurable_fst]
    exact p4Q2PZ37AZA_mean_constant _ hs _ _ (fun i _ =>
      (p4Q2PZ37AZA_iterate_marginals beta S A B gamma hA hB i).1)
  · rw [p4Q2PZ37AZA_mean_map _ _ Prod.snd measurable_snd]
    exact p4Q2PZ37AZA_mean_constant _ hs _ _ (fun i _ =>
      (p4Q2PZ37AZA_iterate_marginals beta S A B gamma hA hB i).2)

theorem p4Q2PZ37AZA_sum_shift {X : Type*} [MeasurableSpace X]
    (m : ℕ → Measure X) (n : ℕ) :
    (∑ i ∈ Finset.range n, m (i+1)) + m 0 =
      (∑ i ∈ Finset.range n, m i) + m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    calc
      _ = ((∑ i ∈ Finset.range n, m (i+1)) + m 0) + m (n+1) := by ac_rfl
      _ = _ := by rw [ih]

theorem p4Q2PZ37AZA_cesaro_balance (beta : ℝ) (S : Finset IE)
    (gamma : Measure P) (n : ℕ) :
    (Ces beta S gamma n).bind (Scan beta S) + ((n+1 : ℕ) : ℝ≥0∞)⁻¹ • gamma =
      Ces beta S gamma n + ((n+1 : ℕ) : ℝ≥0∞)⁻¹ • Iter beta S gamma (n+1) := by
  unfold p4Q2PZ37AZA_cesaro
  rw [p4Q2PZ37AZA_mean_bind_left]
  change Mean (Finset.range (n+1)) (fun i => Iter beta S gamma (i+1)) +
      ((n+1 : ℕ) : ℝ≥0∞)⁻¹ • Iter beta S gamma 0 = _
  unfold p4Q2PZ37AZA_mean
  rw [Finset.card_range,← smul_add,← smul_add,p4Q2PZ37AZA_sum_shift]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_mean_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_mean_constant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_mean_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_mean_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_mean_bind_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_meanKernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_meanKernel_markov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_mean_bind_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_mean_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_scan
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_scan_markov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_scan_empty
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_scan_bind_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_scan_marginals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_scan_expectation_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_iterate_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_iterate_marginals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_cesaro
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_cesaro_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_cesaro_marginals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_sum_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZA_cesaro_balance
