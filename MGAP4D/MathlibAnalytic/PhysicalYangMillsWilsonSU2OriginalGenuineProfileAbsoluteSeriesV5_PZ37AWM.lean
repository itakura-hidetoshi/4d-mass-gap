import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineLabelledMultiplicityCountV5_PZ37AWL
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! Absolute summability of each genuine multiplicity profile, rather than
merely the degree-grouped coefficients. Keep the original mixed Haar/Dirac
moments and physical edge parity. The exact finite-volume sum is reindexed
by the actual total multiplicity. No volume-uniform estimate is asserted. -/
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
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "Hol" => periodicHypercubicPlaquetteHolonomy
local notation "Mu" => p4Q2PZ37AWH_measure
local notation "Mult" => p4Q2PZ37AWK_multiplicity
local notation "Profiles" => p4Q2PZ37AWK_profiles
local notation "FC" => p4Q2PZ37AWK_fiberCount
local notation "MM" => p4Q2PZ37AWK_moment
local notation "MBad" => p4Q2PZ37AWK_bad
local notation "WC" => p4Q2PZ37AWL_coefficient
local notation "Bound" => p4Q2PZ37AWJ_majorant
local notation "Action" => p4Q2PZ37AWJ_action

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AWH_link_probability p4Q2PZ37AWH_measure_probability

variable {n : ℕ}

def p4Q2PZ37AWM_mass [NeZero n] (m : Plaquette n → ℕ) : ℕ :=
  ∑ p : Plaquette n, m p

local notation "Mass" => p4Q2PZ37AWM_mass

def p4Q2PZ37AWM_term [NeZero n] (beta : ℝ) (m : Plaquette n → ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  (beta ^ Mass m / ∏ p : Plaquette n, (Nat.factorial (m p) : ℝ)) * MM m S A

local notation "Term" => p4Q2PZ37AWM_term

abbrev p4Q2PZ37AWM_Stratum (n : ℕ) [NeZero n] (k : ℕ) :=
  {m : Plaquette n → ℕ // m ∈ Profiles n k}

local notation "Stratum" => p4Q2PZ37AWM_Stratum

abbrev p4Q2PZ37AWM_Index (n : ℕ) [NeZero n] :=
  Σ k : ℕ, Stratum n k

local notation "Index" => p4Q2PZ37AWM_Index

def p4Q2PZ37AWM_indexEquiv (n : ℕ) [NeZero n] :
    Index n ≃ (Plaquette n → ℕ) := by
  refine ⟨fun x => x.2.1, fun m => ⟨Mass m, ⟨m, (p4Q2PZ37AWL_profiles_iff m).2 rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨k, ⟨m, hm⟩⟩
    have h : Mass m = k := p4Q2PZ37AWK_profile_mass m hm
    subst k
    rfl
  · intro m
    rfl

theorem p4Q2PZ37AWM_product_bound [NeZero n] (m : Plaquette n → ℕ)
    (U : Edge n → G) :
    ‖∏ p : Plaquette n, chi (Hol U p) ^ m p‖ ≤ 1 := by
  rw [Real.norm_eq_abs, Finset.abs_prod]
  simp only [abs_pow]
  apply Finset.prod_le_one
  · intro p _
    positivity
  · intro p _
    calc
      |chi (Hol U p)| ^ m p ≤ (1 : ℝ) ^ m p :=
        pow_le_pow_left₀ (abs_nonneg _) (p4Q2PZ37AWJ_char_abs _) _
      _ = 1 := one_pow _

theorem p4Q2PZ37AWM_moment_bound [NeZero n] (m : Plaquette n → ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) : ‖MM m S A‖ ≤ 1 := by
  unfold p4Q2PZ37AWK_moment
  simpa [measureReal_def] using
    (norm_integral_le_of_norm_le_const (μ := Mu S A)
      (Filter.Eventually.of_forall (p4Q2PZ37AWM_product_bound m)))

theorem p4Q2PZ37AWM_bad_zero [NeZero n] (beta : ℝ) (m : Plaquette n → ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) (hb : MBad S m) :
    Term beta m S A = 0 := by
  have hm : m ∈ Profiles n (Mass m) := (p4Q2PZ37AWL_profiles_iff m).2 rfl
  unfold p4Q2PZ37AWM_term
  rw [p4Q2PZ37AWK_profile_bad_zero m hm S A hb, mul_zero]

theorem p4Q2PZ37AWM_fiber_count_sum [NeZero n] (k : ℕ) :
    (∑ m ∈ Profiles n k, (FC k m : ℝ)) = (Fintype.card (Plaquette n) : ℝ) ^ k := by
  calc
    _ = ∑ m ∈ Profiles n k,
        ∑ C ∈ (Finset.univ : Finset (Fin k → Plaquette n)) with Mult C = m, (1 : ℝ) := by
      simp [p4Q2PZ37AWK_fiberCount]
    _ = ∑ _C : Fin k → Plaquette n, (1 : ℝ) := by
      apply Finset.sum_fiberwise_of_maps_to'
      intro C hC
      exact Finset.mem_image.mpr ⟨C, hC, rfl⟩
    _ = _ := by simp

theorem p4Q2PZ37AWM_term_bound [NeZero n] (beta : ℝ) (k : ℕ)
    (m : Plaquette n → ℕ) (hm : m ∈ Profiles n k)
    (S : Finset (Edge n)) (A : Edge n → G) :
    ‖Term beta m S A‖ ≤ (|beta| ^ k / (Nat.factorial k : ℝ)) * (FC k m : ℝ) := by
  have hden : 0 ≤ ∏ p : Plaquette n, (Nat.factorial (m p) : ℝ) := by positivity
  unfold p4Q2PZ37AWM_term p4Q2PZ37AWM_mass
  rw [p4Q2PZ37AWK_profile_mass m hm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg hden]
  calc
    _ ≤ (|beta| ^ k / ∏ p : Plaquette n, (Nat.factorial (m p) : ℝ)) * 1 := by
      apply mul_le_mul_of_nonneg_left
      · rw [← Real.norm_eq_abs]
        exact p4Q2PZ37AWM_moment_bound m S A
      · positivity
    _ = _ := by
      rw [mul_one]
      exact (p4Q2PZ37AWL_factorial_weight |beta| m hm).symm

theorem p4Q2PZ37AWM_stratum_bound [NeZero n] (beta : ℝ) (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑' m : Stratum n k, ‖Term beta m.1 S A‖) ≤ Bound n beta k := by
  have hs : (∑' m : Stratum n k, ‖Term beta m.1 S A‖) =
      ∑ m ∈ Profiles n k, ‖Term beta m S A‖ :=
    Finset.tsum_subtype (Profiles n k) (fun m => ‖Term beta m S A‖)
  rw [hs]
  calc
    _ ≤ ∑ m ∈ Profiles n k,
        (|beta| ^ k / (Nat.factorial k : ℝ)) * (FC k m : ℝ) :=
      Finset.sum_le_sum (fun m hm => p4Q2PZ37AWM_term_bound beta k m hm S A)
    _ = (|beta| ^ k / (Nat.factorial k : ℝ)) *
        (Fintype.card (Plaquette n) : ℝ) ^ k := by
      rw [← Finset.mul_sum, p4Q2PZ37AWM_fiber_count_sum]
    _ = Bound n beta k := by
      unfold p4Q2PZ37AWJ_majorant
      rw [mul_pow]
      ring

theorem p4Q2PZ37AWM_stratum_eq [NeZero n] (beta : ℝ) (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑' m : Stratum n k, Term beta m.1 S A) = WC beta k S A := by
  have hs : (∑' m : Stratum n k, Term beta m.1 S A) =
      ∑ m ∈ Profiles n k, Term beta m S A :=
    Finset.tsum_subtype (Profiles n k) (fun m => Term beta m S A)
  rw [hs]
  unfold p4Q2PZ37AWL_coefficient
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hb : MBad S m
  · simp [hb, p4Q2PZ37AWM_bad_zero beta m S A hb]
  · unfold p4Q2PZ37AWM_term p4Q2PZ37AWM_mass
    rw [p4Q2PZ37AWK_profile_mass m hm]
    simp [hb]

theorem p4Q2PZ37AWM_sigma_absolute [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun x : Index n => ‖Term beta x.2.1 S A‖) := by
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
  constructor
  · intro k
    exact Summable.of_finite
  · exact (p4Q2PZ37AWJ_majorant_summable n beta).of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
      (fun k => p4Q2PZ37AWM_stratum_bound beta k S A)

theorem p4Q2PZ37AWM_absolute_series [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : Plaquette n → ℕ => ‖Term beta m S A‖) := by
  apply (p4Q2PZ37AWM_indexEquiv n).summable_iff.mp
  exact p4Q2PZ37AWM_sigma_absolute beta S A

theorem p4Q2PZ37AWM_partition_series [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∫ U : Edge n → G, Real.exp (-beta * Action U) ∂Mu S A) =
      Real.exp (-beta * (Fintype.card (Plaquette n) : ℝ)) *
        ∑' m : Plaquette n → ℕ, Term beta m S A := by
  have hs : Summable (fun x : Index n => Term beta x.2.1 S A) :=
    (p4Q2PZ37AWM_sigma_absolute beta S A).of_norm
  rw [p4Q2PZ37AWL_partition_series]
  apply congrArg (fun x : ℝ => Real.exp (-beta * (Fintype.card (Plaquette n) : ℝ)) * x)
  calc
    (∑' k : ℕ, WC beta k S A) =
        ∑' k : ℕ, ∑' m : Stratum n k, Term beta m.1 S A :=
      tsum_congr (fun k => (p4Q2PZ37AWM_stratum_eq beta k S A).symm)
    _ = ∑' x : Index n, Term beta x.2.1 S A := hs.tsum_sigma.symm
    _ = ∑' m : Plaquette n → ℕ, Term beta m S A :=
      (p4Q2PZ37AWM_indexEquiv n).tsum_eq (fun m => Term beta m S A)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_term
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_Stratum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_Index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_indexEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_product_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_moment_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_bad_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_fiber_count_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_term_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_stratum_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_stratum_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_sigma_absolute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_absolute_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWM_partition_series
