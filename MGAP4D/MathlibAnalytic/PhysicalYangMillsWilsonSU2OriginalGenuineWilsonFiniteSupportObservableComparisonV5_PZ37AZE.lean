import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonBoundarySourceSpatialComparisonV5_PZ37AZD
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Transfer the certified Wilson coupling mismatch decay to bounded continuous
finite-support observables. A boundary envelope independent of the two boundary
configurations provides the uniform comparison needed for conditioning.
No assertion about a continuum limit or a physical spectral gap is made. -/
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
local notation "Bad" => p4Q2PZ37AZC_bad
local notation "Nbr" => p4Q2PZ37AZC_neighbors
local notation "V" => p4Q2PZ37AZD_mismatch
local notation "Q" => p4Q2PZ37AYV_rate
local notation "D" => p4Q2PZ37AZD_boundary
local notation "Reach" => p4Q2PZ37AYV_reach
local notation "Single" => p4Q2PZ37AYY_single
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AZE_local (F : Finset IE) (O : Cfg → ℝ) : Prop :=
  ∀ A B : Cfg, (∀ e ∈ F, A e = B e) → O A = O B
local notation "Local" => p4Q2PZ37AZE_local

def p4Q2PZ37AZE_indicator (M : ℝ) (e : IE) : P → ℝ :=
  (Bad e).indicator (fun _ => 2*M)
local notation "I" => p4Q2PZ37AZE_indicator

theorem p4Q2PZ37AZE_indicator_nonneg (M : ℝ) (hM : 0 ≤ M) (e : IE) (p : P) :
    0 ≤ I M e p := by
  unfold p4Q2PZ37AZE_indicator
  by_cases hp : p ∈ Bad e
  · rw [Set.indicator_of_mem hp]
    positivity
  · rw [Set.indicator_of_notMem hp]

theorem p4Q2PZ37AZE_point_bound (F : Finset IE) (O : Cfg → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ A, |O A| ≤ M) (hlocal : Local F O) (p : P) :
    |O p.1 - O p.2| ≤ ∑ e ∈ F, I M e p := by
  by_cases hb : ∃ e ∈ F, p.1 e ≠ p.2 e
  · obtain ⟨e,he,hne⟩ := hb
    have hp : p ∈ Bad e := hne
    have h1 := abs_le.mp (hO p.1)
    have h2 := abs_le.mp (hO p.2)
    have hab : |O p.1 - O p.2| ≤ 2*M := by
      apply abs_le.mpr
      constructor <;> linarith
    calc
      _ ≤ 2*M := hab
      _ = I M e p := by rw [p4Q2PZ37AZE_indicator,Set.indicator_of_mem hp]
      _ ≤ _ := Finset.single_le_sum (fun f _ => p4Q2PZ37AZE_indicator_nonneg M hM f p) he
  · have hEq : ∀ e ∈ F, p.1 e = p.2 e := by
      intro e he
      by_contra hn
      exact hb ⟨e,he,hn⟩
    rw [hlocal p.1 p.2 hEq,sub_self,abs_zero]
    exact Finset.sum_nonneg (fun e _ => p4Q2PZ37AZE_indicator_nonneg M hM e p)

theorem p4Q2PZ37AZE_indicator_integral (M : ℝ) (e : IE) (gamma : ProbabilityMeasure P) :
    (∫ p, I M e p ∂(gamma : Measure P)) = (2*M) * V gamma e := by
  unfold p4Q2PZ37AZE_indicator
  rw [integral_indicator_const _ (p4Q2PZ37AZC_bad_measurable e)]
  change V gamma e * (2*M) = (2*M) * V gamma e
  exact mul_comm _ _

theorem p4Q2PZ37AZE_coupling_observable (beta : ℝ) (S F : Finset IE)
    (A B : Cfg) (gamma : ProbabilityMeasure P)
    (hA : Measure.map Prod.fst (gamma : Measure P) = Single beta S A)
    (hB : Measure.map Prod.snd (gamma : Measure P) = Single beta S B)
    (O : Cfg → ℝ) (hcont : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ x, |O x| ≤ M) (hloc : Local F O) :
    |(∫ x, O x ∂Single beta S A) - (∫ x, O x ∂Single beta S B)| ≤
      (2*M) * ∑ e ∈ F, V gamma e := by
  let mu : Measure P := gamma
  have hIA : Integrable (fun p : P => O p.1) mu :=
    (integrable_const M).mono' (hcont.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hO p.1))
  have hIB : Integrable (fun p : P => O p.2) mu :=
    (integrable_const M).mono' (hcont.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ (fun p => by simpa only [Real.norm_eq_abs] using hO p.2))
  have hmA : (∫ x, O x ∂Single beta S A) = ∫ p : P, O p.1 ∂mu := by
    rw [← hA]
    exact integral_map_of_stronglyMeasurable measurable_fst hcont.stronglyMeasurable
  have hmB : (∫ x, O x ∂Single beta S B) = ∫ p : P, O p.2 ∂mu := by
    rw [← hB]
    exact integral_map_of_stronglyMeasurable measurable_snd hcont.stronglyMeasurable
  have hi (e : IE) : Integrable (I M e) mu := by
    unfold p4Q2PZ37AZE_indicator
    exact (integrable_const (2*M)).indicator (p4Q2PZ37AZC_bad_measurable e)
  have hs : Integrable (fun p : P => ∑ e ∈ F, I M e p) mu :=
    integrable_finset_sum F (fun e _ => hi e)
  rw [hmA,hmB,← integral_sub hIA hIB]
  calc
    _ ≤ ∫ p : P, ∑ e ∈ F, I M e p ∂mu := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le hs
      filter_upwards [] with p
      rw [Real.norm_eq_abs]
      exact p4Q2PZ37AZE_point_bound F O M hM hO hloc p
    _ = ∑ e ∈ F, ∫ p : P, I M e p ∂mu :=
      integral_finset_sum F (fun e _ => hi e)
    _ = (2*M) * ∑ e ∈ F, V gamma e := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => p4Q2PZ37AZE_indicator_integral M e gamma)

def p4Q2PZ37AZE_envelope (S : Finset IE) : Finset IE :=
  S.filter (fun e => ∃ f ∈ Nbr e, f ∉ S)
local notation "E" => p4Q2PZ37AZE_envelope

theorem p4Q2PZ37AZE_boundary_subset (S : Finset IE) (A B : Cfg) :
    D S A B ⊆ E S := by
  intro e he
  obtain ⟨hs,f,hf,hout,_⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hs,f,hf,hout⟩

theorem p4Q2PZ37AZE_reach_mono (S B C : Finset IE) (hBC : B ⊆ C) (n : ℕ) (e : IE) :
    Reach S B n e → Reach S C n e := by
  induction n generalizing e with
  | zero =>
    change e ∈ B → e ∈ C
    exact fun he => hBC he
  | succ n ih =>
    intro h
    obtain ⟨f,hf,hc,hr⟩ := h
    exact ⟨f,hf,hc,ih f hr⟩

theorem p4Q2PZ37AZE_genuine_observable_comparison (beta : ℝ) (S F : Finset IE)
    (A B : Cfg) (hq : Q beta < 1) (hFS : F ⊆ S)
    (O : Cfg → ℝ) (hcont : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ x, |O x| ≤ M) (hloc : Local F O) (d : IE → ℕ)
    (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach S (D S A B) k e) :
    |(∫ x, O x ∂Single beta S A) - (∫ x, O x ∂Single beta S B)| ≤
      (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta) := by
  obtain ⟨gamma,_,hA,hB,hg⟩ := p4Q2PZ37AZD_genuine_spatial_comparison beta S A B hq
  calc
    _ ≤ (2*M) * ∑ e ∈ F, V gamma e :=
      p4Q2PZ37AZE_coupling_observable beta S F A B gamma hA hB O hcont M hM hO hloc
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun e he => hg e (d e) (hFS he) (hr e he))) (by positivity)

theorem p4Q2PZ37AZE_uniform_observable_comparison (beta : ℝ) (S F : Finset IE)
    (hq : Q beta < 1) (hFS : F ⊆ S)
    (O : Cfg → ℝ) (hcont : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ x, |O x| ≤ M) (hloc : Local F O) (d : IE → ℕ)
    (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach S (E S) k e) :
    ∀ A B : Cfg,
      |(∫ x, O x ∂Single beta S A) - (∫ x, O x ∂Single beta S B)| ≤
        (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta) := by
  intro A B
  apply p4Q2PZ37AZE_genuine_observable_comparison beta S F A B hq hFS O hcont M hM hO hloc d
  intro e he k hk h
  exact hr e he k hk (p4Q2PZ37AZE_reach_mono S (D S A B) (E S)
    (p4Q2PZ37AZE_boundary_subset S A B) k e h)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_indicator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_indicator_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_point_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_indicator_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_coupling_observable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_envelope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_boundary_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_reach_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_genuine_observable_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZE_uniform_observable_comparison
