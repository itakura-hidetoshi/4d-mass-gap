import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineCharacterMomentsV5_PZ37AWI
import MGAP4D.MathlibAnalytic.PeriodicHypercubicSpecialUnitaryWilsonSystem
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The genuine finite-volume Wilson exponential expansion in ordered
plaquette occurrences. Every coefficient uses the unrestricted AWI
tensor moment with the actual mixed Haar/Dirac product measure.
Terms with an odd number of occurrences at any integrated physical link
vanish. The degree-by-degree series is absolutely convergent for every
finite lattice and real coupling. This does not claim volume-uniform
cluster estimates, a continuum limit, or a mass gap. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "eta" => normalizedCompactHaar G
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Hol" => periodicHypercubicPlaquetteHolonomy
local notation "Step" => periodicHypercubicBoundaryStep
local notation "Mu" => p4Q2PZ37AWH_measure
local notation "Chain" => p4Q2PZ37AWI_Chain
local notation "Deg" => p4Q2PZ37AWI_degree
local notation "Weight" => p4Q2PZ37AWI_weight

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AWH_link_probability p4Q2PZ37AWH_measure_probability

theorem p4Q2PZ37AWJ_char_abs (g : G) : |chi g| ≤ 1 := by
  unfold p4Q2PZ35C_originalOneLinkCharacter
  have h := specialUnitaryWilsonPlaquetteEnergy_mem_Icc (N := 2) (by omega) g
  exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩

theorem p4Q2PZ37AWJ_char_cont : Continuous chi := by
  exact continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)

variable {n : ℕ}

theorem p4Q2PZ37AWJ_hol_cont (p : Plaquette n) :
    Continuous (fun U : Edge n → G => Hol U p) := by
  have h (k : Fin 4) : Continuous (fun U : Edge n → G =>
      periodicHypercubicStepValue U (Step n p k)) := by
    unfold periodicHypercubicStepValue
    cases (Step n p k).orientation
    · exact continuous_apply _
    · exact (continuous_apply _).inv
  exact (((h 0).mul (h 1)).mul (h 2)).mul (h 3)

theorem p4Q2PZ37AWJ_face_cont (p : Plaquette n) :
    Continuous (fun U : Edge n → G => chi (Hol U p)) := by
  exact p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AWJ_hol_cont p)

def p4Q2PZ37AWJ_total [NeZero n] (U : Edge n → G) : ℝ :=
  ∑ p : Plaquette n, chi (Hol U p)

local notation "Total" => p4Q2PZ37AWJ_total

theorem p4Q2PZ37AWJ_total_abs [NeZero n] (U : Edge n → G) :
    |Total U| ≤ (Fintype.card (Plaquette n) : ℝ) := by
  unfold p4Q2PZ37AWJ_total
  calc
    _ ≤ ∑ p : Plaquette n, |chi (Hol U p)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Plaquette n, (1 : ℝ) :=
      Finset.sum_le_sum (fun p _ => p4Q2PZ37AWJ_char_abs (Hol U p))
    _ = _ := by simp

theorem p4Q2PZ37AWJ_total_cont [NeZero n] :
    Continuous (fun U : Edge n → G => Total U) := by
  exact continuous_finset_sum _ (fun p _ => p4Q2PZ37AWJ_face_cont p)

def p4Q2PZ37AWJ_term [NeZero n] (beta : ℝ) (k : ℕ) (U : Edge n → G) : ℝ :=
  (beta * Total U)^k / (Nat.factorial k : ℝ)

local notation "Term" => p4Q2PZ37AWJ_term

def p4Q2PZ37AWJ_majorant (n : ℕ) [NeZero n] (beta : ℝ) (k : ℕ) : ℝ :=
  (|beta| * (Fintype.card (Plaquette n) : ℝ))^k / (Nat.factorial k : ℝ)

local notation "Bound" => p4Q2PZ37AWJ_majorant

theorem p4Q2PZ37AWJ_term_cont [NeZero n] (beta : ℝ) (k : ℕ) :
    Continuous (fun U : Edge n → G => Term beta k U) := by
  exact ((continuous_const.mul p4Q2PZ37AWJ_total_cont).pow k).div_const _

theorem p4Q2PZ37AWJ_term_bound [NeZero n] (beta : ℝ) (k : ℕ)
    (U : Edge n → G) : ‖Term beta k U‖ ≤ Bound n beta k := by
  unfold p4Q2PZ37AWJ_term p4Q2PZ37AWJ_majorant
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial k : ℝ))]
  gcongr
  exact p4Q2PZ37AWJ_total_abs U

theorem p4Q2PZ37AWJ_majorant_summable (n : ℕ) [NeZero n] (beta : ℝ) :
    Summable (Bound n beta) := by
  exact NormedSpace.expSeries_div_summable _

/-- An ordered list of k plaquette occurrences is a map from Fin k.
The factorial is retained globally rather than dividing by orbit sizes. -/
def p4Q2PZ37AWJ_tensorMoment {k : ℕ} [NeZero n]
    (C : Fin k → Plaquette n) (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  ∑ x : Fin k → Chain, ∏ e : Edge n, Weight C x S A e

local notation "TM" => p4Q2PZ37AWJ_tensorMoment

def p4Q2PZ37AWJ_bad {k : ℕ} (S : Finset (Edge n))
    (C : Fin k → Plaquette n) : Prop :=
  ∃ e ∈ S, Odd (Deg C e)

local notation "Bad" => p4Q2PZ37AWJ_bad

theorem p4Q2PZ37AWJ_moment_cont {k : ℕ} (C : Fin k → Plaquette n) :
    Continuous (fun U : Edge n → G => ∏ t : Fin k, chi (Hol U (C t))) := by
  exact continuous_finset_prod _ (fun t _ => p4Q2PZ37AWJ_face_cont (C t))

theorem p4Q2PZ37AWJ_tensorMoment_eq_integral {k : ℕ} [NeZero n]
    (C : Fin k → Plaquette n) (S : Finset (Edge n)) (A : Edge n → G) :
    (∫ U : Edge n → G, (∏ t : Fin k, chi (Hol U (C t))) ∂Mu S A) =
      TM C S A := by
  unfold p4Q2PZ37AWJ_tensorMoment
  rw [p4Q2PZ37AWI_character_moment C S A]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_univ]

theorem p4Q2PZ37AWJ_bad_zero {k : ℕ} [NeZero n]
    (C : Fin k → Plaquette n) (S : Finset (Edge n)) (A : Edge n → G)
    (hb : Bad S C) : TM C S A = 0 := by
  obtain ⟨e,he,ho⟩ := hb
  rw [← p4Q2PZ37AWJ_tensorMoment_eq_integral C S A]
  exact p4Q2PZ37AWI_odd_internal_zero C S A e he ho

theorem p4Q2PZ37AWJ_parity_sum [NeZero n] (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ C : Fin k → Plaquette n, TM C S A) =
      ∑ C ∈ (Finset.univ : Finset (Fin k → Plaquette n)).filter
        (fun C => ¬ Bad S C), TM C S A := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro C _
  by_cases hb : Bad S C
  · simp [hb,p4Q2PZ37AWJ_bad_zero C S A hb]
  · simp [hb]

def p4Q2PZ37AWJ_orderCoefficient [NeZero n] (beta : ℝ) (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  (beta^k / (Nat.factorial k : ℝ)) *
    ∑ C ∈ (Finset.univ : Finset (Fin k → Plaquette n)).filter
      (fun C => ¬ Bad S C), TM C S A

local notation "OC" => p4Q2PZ37AWJ_orderCoefficient

theorem p4Q2PZ37AWJ_term_expansion [NeZero n] (beta : ℝ) (k : ℕ)
    (U : Edge n → G) :
    Term beta k U = (beta^k / (Nat.factorial k : ℝ)) *
      ∑ C : Fin k → Plaquette n, ∏ t : Fin k, chi (Hol U (C t)) := by
  unfold p4Q2PZ37AWJ_term p4Q2PZ37AWJ_total
  rw [mul_pow,Fintype.sum_pow]
  ring

theorem p4Q2PZ37AWJ_integral_term [NeZero n] (beta : ℝ) (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∫ U : Edge n → G, Term beta k U ∂Mu S A) = OC beta k S A := by
  calc
    _ = ∫ U : Edge n → G, (beta^k / (Nat.factorial k : ℝ)) *
        (∑ C : Fin k → Plaquette n, ∏ t : Fin k, chi (Hol U (C t))) ∂Mu S A :=
      integral_congr_ae (Filter.Eventually.of_forall (p4Q2PZ37AWJ_term_expansion beta k))
    _ = (beta^k / (Nat.factorial k : ℝ)) *
        ∑ C : Fin k → Plaquette n,
          (∫ U : Edge n → G, (∏ t : Fin k, chi (Hol U (C t))) ∂Mu S A) := by
      rw [integral_const_mul,integral_finset_sum _ (fun C _ =>
        (p4Q2PZ37AWJ_moment_cont C).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    _ = (beta^k / (Nat.factorial k : ℝ)) *
        ∑ C : Fin k → Plaquette n, TM C S A := by
      simp only [p4Q2PZ37AWJ_tensorMoment_eq_integral]
    _ = _ := by
      unfold p4Q2PZ37AWJ_orderCoefficient
      rw [p4Q2PZ37AWJ_parity_sum]

theorem p4Q2PZ37AWJ_coefficient_bound [NeZero n] (beta : ℝ) (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    ‖OC beta k S A‖ ≤ Bound n beta k := by
  rw [← p4Q2PZ37AWJ_integral_term]
  simpa [measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ := Mu S A)
      (Filter.Eventually.of_forall (p4Q2PZ37AWJ_term_bound beta k)))

theorem p4Q2PZ37AWJ_absolute_series [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun k => ‖OC beta k S A‖) := by
  exact (p4Q2PZ37AWJ_majorant_summable n beta).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => p4Q2PZ37AWJ_coefficient_bound beta k S A)

theorem p4Q2PZ37AWJ_hasSum_integral [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    HasSum (fun k => ∫ U : Edge n → G, Term beta k U ∂Mu S A)
      (∫ U : Edge n → G, Real.exp (beta * Total U) ∂Mu S A) := by
  refine hasSum_integral_of_dominated_convergence (μ := Mu S A)
    (fun k _ => Bound n beta k) ?_ ?_ ?_ ?_ ?_
  · exact fun k => (p4Q2PZ37AWJ_term_cont beta k).aestronglyMeasurable
  · exact fun k => Filter.Eventually.of_forall (p4Q2PZ37AWJ_term_bound beta k)
  · exact Filter.Eventually.of_forall (fun _ => p4Q2PZ37AWJ_majorant_summable n beta)
  · exact integrable_const _
  · refine Filter.Eventually.of_forall (fun U => ?_)
    unfold p4Q2PZ37AWJ_term
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _

theorem p4Q2PZ37AWJ_hasSum_coefficients [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    HasSum (fun k => OC beta k S A)
      (∫ U : Edge n → G, Real.exp (beta * Total U) ∂Mu S A) := by
  simpa only [p4Q2PZ37AWJ_integral_term] using
    p4Q2PZ37AWJ_hasSum_integral beta S A

def p4Q2PZ37AWJ_action [NeZero n] (U : Edge n → G) : ℝ :=
  ∑ p : Plaquette n, specialUnitaryWilsonPlaquetteEnergy 2 (Hol U p)

local notation "Action" => p4Q2PZ37AWJ_action

theorem p4Q2PZ37AWJ_action_eq [NeZero n] (U : Edge n → G) :
    Action U = (Fintype.card (Plaquette n) : ℝ) - Total U := by
  unfold p4Q2PZ37AWJ_action p4Q2PZ37AWJ_total
  calc
    _ = ∑ p : Plaquette n, (1 - chi (Hol U p)) := by
      apply Finset.sum_congr rfl
      intro p _
      unfold p4Q2PZ35C_originalOneLinkCharacter
      ring
    _ = _ := by simp [Finset.sum_sub_distrib]

theorem p4Q2PZ37AWJ_boltzmann_factor [NeZero n] (beta : ℝ) (U : Edge n → G) :
    Real.exp (-beta * Action U) =
      Real.exp (-beta * (Fintype.card (Plaquette n) : ℝ)) *
        Real.exp (beta * Total U) := by
  rw [p4Q2PZ37AWJ_action_eq,← Real.exp_add]
  congr 1
  ring

theorem p4Q2PZ37AWJ_partition_series [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∫ U : Edge n → G, Real.exp (-beta * Action U) ∂Mu S A) =
      Real.exp (-beta * (Fintype.card (Plaquette n) : ℝ)) *
        ∑' k : ℕ, OC beta k S A := by
  simp_rw [p4Q2PZ37AWJ_boltzmann_factor]
  rw [integral_const_mul]
  rw [(p4Q2PZ37AWJ_hasSum_coefficients beta S A).tsum_eq]

/-- Specialization to the exact canonical signed periodic SU(2) Wilson
action with the original product Haar measure. -/
theorem p4Q2PZ37AWJ_original_partition [NeZero n] [Nontrivial G]
    (beta : ℝ) (hb : 0 ≤ beta) :
    (∫ U : Edge n → G, Real.exp (-beta *
      (periodicHypercubicSpecialUnitaryWilsonSystem n 2 (by omega) beta hb).base.wilsonAction U)
      ∂Measure.pi (fun _ : Edge n => eta)) =
      Real.exp (-beta * (Fintype.card (Plaquette n) : ℝ)) *
        ∑' k : ℕ,
          OC beta k (Finset.univ : Finset (Edge n))
            (fun _ : Edge n => (1 : G)) := by
  simp_rw [periodicHypercubicSpecialUnitaryWilsonSystem_wilsonAction]
  rw [← p4Q2PZ37AWH_measure_univ (fun _ : Edge n => (1:G))]
  exact p4Q2PZ37AWJ_partition_series beta
    (Finset.univ : Finset (Edge n)) (fun _ : Edge n => (1 : G))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_char_abs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_char_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_hol_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_face_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_total_abs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_total_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_term
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_majorant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_term_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_term_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_majorant_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_tensorMoment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_bad
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_moment_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_tensorMoment_eq_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_bad_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_parity_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_orderCoefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_term_expansion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_integral_term
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_coefficient_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_absolute_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_hasSum_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_hasSum_coefficients
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_action_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_boltzmann_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_partition_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWJ_original_partition
