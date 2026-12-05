import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineComponentMomentFactorizationV5_PZ37AWO
import Mathlib.Tactic

/-! Exact factorization of the original finite-volume multiplicity activity
over genuine physical-edge connected components. No positivity of signed
activities, convergence of a cluster expansion, or uniform limit is assumed. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Mass" => p4Q2PZ37AWM_mass
local notation "Term" => p4Q2PZ37AWM_term
local notation "MM" => p4Q2PZ37AWK_moment
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Comp" => p4Q2PZ37AWN_component
local notation "Comps" => p4Q2PZ37AWN_components
local notation "Restr" => p4Q2PZ37AWN_restrict
local notation "Edges" => p4Q2PZ37AWN_edgeSupport

variable {n : ℕ}

theorem p4Q2PZ37AWP_point_factorial [NeZero n] (m : Plaquette n → ℕ)
    (p : Plaquette n) :
    (∏ c ∈ Comps m, (Nat.factorial (Restr m c p) : ℝ)) =
      (Nat.factorial (m p) : ℝ) := by
  by_cases hp : p ∈ Supp m
  · have hc := p4Q2PZ37AWN_component_mem m p hp
    have hs := p4Q2PZ37AWN_self_mem m p hp
    calc
      _ = (Nat.factorial (Restr m (Comp m p) p) : ℝ) := by
        apply Finset.prod_eq_single (Comp m p)
        · intro c hcm hne
          have hnp : p ∉ c := fun hpc =>
            hne (p4Q2PZ37AWN_component_member_eq m c hcm p hpc)
          simp [p4Q2PZ37AWN_restrict, hnp]
        · intro hn
          exact (hn hc).elim
      _ = _ := by simp [p4Q2PZ37AWN_restrict, hs]
  · have hz : m p = 0 := Nat.eq_zero_of_not_pos
      (fun hm => hp ((p4Q2PZ37AWN_mem_support m p).2 hm))
    simp [p4Q2PZ37AWN_restrict, hz]

theorem p4Q2PZ37AWP_factorial_decomposition [NeZero n] (m : Plaquette n → ℕ) :
    (∏ p : Plaquette n, (Nat.factorial (m p) : ℝ)) =
      ∏ c ∈ Comps m, ∏ p : Plaquette n, (Nat.factorial (Restr m c p) : ℝ) := by
  calc
    _ = ∏ p : Plaquette n, ∏ c ∈ Comps m, (Nat.factorial (Restr m c p) : ℝ) := by
      apply Finset.prod_congr rfl
      intro p _
      exact (p4Q2PZ37AWP_point_factorial m p).symm
    _ = _ := Finset.prod_comm

theorem p4Q2PZ37AWP_power_decomposition [NeZero n] (beta : ℝ)
    (m : Plaquette n → ℕ) :
    beta ^ Mass m = ∏ c ∈ Comps m, beta ^ Mass (Restr m c) := by
  rw [p4Q2PZ37AWN_mass_decomposition]
  exact (Finset.prod_pow_eq_pow_sum (Comps m) (fun c => Mass (Restr m c)) beta).symm

theorem p4Q2PZ37AWP_weight_factorization [NeZero n] (beta : ℝ)
    (m : Plaquette n → ℕ) :
    (beta ^ Mass m / ∏ p : Plaquette n, (Nat.factorial (m p) : ℝ)) =
      ∏ c ∈ Comps m, (beta ^ Mass (Restr m c) /
        ∏ p : Plaquette n, (Nat.factorial (Restr m c p) : ℝ)) := by
  rw [p4Q2PZ37AWP_power_decomposition beta m, p4Q2PZ37AWP_factorial_decomposition m,
    Finset.prod_div_distrib]

theorem p4Q2PZ37AWP_activity_factorization [NeZero n] (beta : ℝ)
    (m : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    Term beta m S A = ∏ c ∈ Comps m, Term beta (Restr m c) S A := by
  unfold p4Q2PZ37AWM_term
  rw [p4Q2PZ37AWP_weight_factorization beta m,
    p4Q2PZ37AWO_moment_factorization m S A, Finset.prod_mul_distrib]

theorem p4Q2PZ37AWP_zero_components [NeZero n] :
    Comps (0 : Plaquette n → ℕ) = ∅ := by
  simp [p4Q2PZ37AWN_components, p4Q2PZ37AWN_support]

theorem p4Q2PZ37AWP_zero_activity [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Term beta (0 : Plaquette n → ℕ) S A = 1 := by
  rw [p4Q2PZ37AWP_activity_factorization, p4Q2PZ37AWP_zero_components]
  simp

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWP_point_factorial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWP_factorial_decomposition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWP_power_decomposition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWP_weight_factorization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWP_activity_factorization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWP_zero_components
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWP_zero_activity
