import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFiniteUpdateInvarianceV5_PZ37AYY
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-! Genuine finite-volume Wilson measure invariance and exact coupling transport.
Upgrade AYY's continuous-observable identity to equality of probability
measures. Initial product coupling and iterated joint updates preserve
the two genuine finite-volume Gibbs marginals. Stationary random-scan
coupling and spatial comparison are subsequent targets. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "P" => (Cfg × Cfg)
local notation "Single" => p4Q2PZ37AYY_single
local notation "SK" => p4Q2PZ37AYY_singleKernel
local notation "Joint" => p4Q2PZ37AYY_joint
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AYZ_single_bind_probability (beta : ℝ) (D : Finset IE)
    (mu : Measure Cfg) [IsProbabilityMeasure mu] :
    IsProbabilityMeasure (mu.bind (Single beta D)) := by
  apply isProbabilityMeasure_bind (p4Q2PZ37AYY_single_measurable beta D).aemeasurable
  exact ae_of_all mu (p4Q2PZ37AYY_single_probability beta D)

theorem p4Q2PZ37AYZ_joint_bind_probability (beta : ℝ) (D : Finset IE)
    (mu : Measure P) [IsProbabilityMeasure mu] :
    IsProbabilityMeasure (mu.bind (Joint beta D)) := by
  letI := p4Q2PZ37AYY_joint_markov beta D
  apply isProbabilityMeasure_bind (Kernel.measurable (Joint beta D)).aemeasurable
  exact ae_of_all mu (fun p => inferInstanceAs (IsProbabilityMeasure (Joint beta D p)))

theorem p4Q2PZ37AYZ_finite_bind_observable (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ U, f U ∂((Single beta S A).bind (Single beta D))) =
      ∫ U, f U ∂Single beta S A := by
  let mu := Single beta S A
  let k := SK beta D
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  letI : IsMarkovKernel k := p4Q2PZ37AYY_single_markov beta D
  letI : IsProbabilityMeasure (mu.bind (Single beta D)) :=
    p4Q2PZ37AYZ_single_bind_probability beta D mu
  have hc : mu.bind (Single beta D) = (k ∘ₖ Kernel.const Unit mu) () :=
    Measure.comp_eq_comp_const_apply (κ := k) (μ := mu)
  have hi : Integrable f ((k ∘ₖ Kernel.const Unit mu) ()) := by
    rw [← hc]
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ U, (∫ V, f V ∂Single beta D U) ∂Single beta S A := by
      change (∫ U, f U ∂(mu.bind (Single beta D))) = _
      rw [hc, Kernel.integral_comp hi, Kernel.const_apply]
      rfl
    _ = _ := p4Q2PZ37AYY_finite_observable_invariance beta D S hDS A f hf

theorem p4Q2PZ37AYZ_finite_measure_invariance (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) :
    (Single beta S A).bind (Single beta D) = Single beta S A := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  letI := p4Q2PZ37AYZ_single_bind_probability beta D (Single beta S A)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact p4Q2PZ37AYZ_finite_bind_observable beta D S hDS A f f.continuous

theorem p4Q2PZ37AYZ_single_edge_invariance (beta : ℝ) (S : Finset IE)
    (e : IE) (he : e ∈ S) (A : Cfg) :
    (Single beta S A).bind (Single beta {e}) = Single beta S A :=
  p4Q2PZ37AYZ_finite_measure_invariance beta {e} S
    (Finset.singleton_subset_iff.mpr he) A

theorem p4Q2PZ37AYZ_joint_preserves_gibbs (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A B : Cfg) (gamma : Measure P)
    (hA : Measure.map Prod.fst gamma = Single beta S A)
    (hB : Measure.map Prod.snd gamma = Single beta S B) :
    Measure.map Prod.fst (gamma.bind (Joint beta D)) = Single beta S A ∧
      Measure.map Prod.snd (gamma.bind (Joint beta D)) = Single beta S B := by
  obtain ⟨ha,hb⟩ := p4Q2PZ37AYY_bind_marginals beta D gamma
  constructor
  · rw [ha,hA]
    exact p4Q2PZ37AYZ_finite_measure_invariance beta D S hDS A
  · rw [hb,hB]
    exact p4Q2PZ37AYZ_finite_measure_invariance beta D S hDS B

def p4Q2PZ37AYZ_initial (beta : ℝ) (S : Finset IE) (A B : Cfg) : Measure P :=
  (Single beta S A).prod (Single beta S B)
local notation "Init" => p4Q2PZ37AYZ_initial

theorem p4Q2PZ37AYZ_initial_probability (beta : ℝ) (S : Finset IE) (A B : Cfg) :
    IsProbabilityMeasure (Init beta S A B) := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  letI := p4Q2PZ37AYY_single_probability beta S B
  unfold p4Q2PZ37AYZ_initial
  infer_instance

theorem p4Q2PZ37AYZ_initial_marginals (beta : ℝ) (S : Finset IE) (A B : Cfg) :
    Measure.map Prod.fst (Init beta S A B) = Single beta S A ∧
      Measure.map Prod.snd (Init beta S A B) = Single beta S B := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  letI := p4Q2PZ37AYY_single_probability beta S B
  unfold p4Q2PZ37AYZ_initial
  constructor
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]

def p4Q2PZ37AYZ_iterate (beta : ℝ) (D : Finset IE) (gamma : Measure P) (n : ℕ) : Measure P :=
  Nat.rec gamma (fun _ m => m.bind (Joint beta D)) n
local notation "Iter" => p4Q2PZ37AYZ_iterate

theorem p4Q2PZ37AYZ_iterate_probability (beta : ℝ) (D : Finset IE)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (n : ℕ) :
    IsProbabilityMeasure (Iter beta D gamma n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure gamma)
  | succ n ih =>
    letI := ih
    exact p4Q2PZ37AYZ_joint_bind_probability beta D (Iter beta D gamma n)

theorem p4Q2PZ37AYZ_iterate_marginals (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A B : Cfg) (gamma : Measure P)
    (hA : Measure.map Prod.fst gamma = Single beta S A)
    (hB : Measure.map Prod.snd gamma = Single beta S B) (n : ℕ) :
    Measure.map Prod.fst (Iter beta D gamma n) = Single beta S A ∧
      Measure.map Prod.snd (Iter beta D gamma n) = Single beta S B := by
  induction n with
  | zero => exact ⟨hA,hB⟩
  | succ n ih =>
    exact p4Q2PZ37AYZ_joint_preserves_gibbs beta D S hDS A B
      (Iter beta D gamma n) ih.1 ih.2

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_single_bind_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_joint_bind_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_finite_bind_observable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_finite_measure_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_single_edge_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_joint_preserves_gibbs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_initial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_initial_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_initial_marginals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_iterate_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYZ_iterate_marginals
