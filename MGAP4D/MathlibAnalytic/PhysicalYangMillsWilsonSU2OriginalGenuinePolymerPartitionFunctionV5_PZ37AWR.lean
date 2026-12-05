import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuinePolymerFamilyEquivalenceV5_PZ37AWQ
import Mathlib.Tactic

/-! Exact reindexing of the original finite-volume mixed Haar/Dirac Wilson
partition series by compatible finite families of nonempty genuine polymers.
Keep signed activities and transport absolute summability through the actual
AWQ equivalence. The index type need not be finite. No cluster expansion
convergence or volume-uniform estimate is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Term" => p4Q2PZ37AWM_term
local notation "Family" => p4Q2PZ37AWQ_family
local notation "Join" => p4Q2PZ37AWQ_join
local notation "Compat" => p4Q2PZ37AWQ_compatible
local notation "Mu" => p4Q2PZ37AWH_measure
local notation "Action" => p4Q2PZ37AWJ_action

local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2

variable {n : ℕ}

def p4Q2PZ37AWR_familyActivity [NeZero n] (beta : ℝ)
    (C : Finset (Plaquette n → ℕ)) (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  ∏ r ∈ C, Term beta r S A

local notation "FamilyActivity" => p4Q2PZ37AWR_familyActivity

theorem p4Q2PZ37AWR_family_activity_factorization [NeZero n] (beta : ℝ)
    (m : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    Term beta m S A = FamilyActivity beta (Family m) S A := by
  unfold p4Q2PZ37AWR_familyActivity p4Q2PZ37AWQ_family
  rw [Finset.prod_image (p4Q2PZ37AWQ_restrict_injective m)]
  exact p4Q2PZ37AWP_activity_factorization beta m S A

theorem p4Q2PZ37AWR_join_activity [NeZero n] (beta : ℝ)
    (C : Finset (Plaquette n → ℕ)) (hC : Compat C)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Term beta (Join C) S A = FamilyActivity beta C S A := by
  rw [p4Q2PZ37AWR_family_activity_factorization beta (Join C) S A,
    p4Q2PZ37AWQ_family_join C hC]

theorem p4Q2PZ37AWR_family_absolute_series [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun C : {C : Finset (Plaquette n → ℕ) // Compat C} =>
      ‖FamilyActivity beta C.1 S A‖) := by
  apply (p4Q2PZ37AWQ_equiv n).summable_iff.mp
  change Summable (fun m : Plaquette n → ℕ => ‖FamilyActivity beta (Family m) S A‖)
  simpa only [← p4Q2PZ37AWR_family_activity_factorization] using
    p4Q2PZ37AWM_absolute_series beta S A

theorem p4Q2PZ37AWR_family_series_eq [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑' m : Plaquette n → ℕ, Term beta m S A) =
      ∑' C : {C : Finset (Plaquette n → ℕ) // Compat C}, FamilyActivity beta C.1 S A := by
  calc
    _ = ∑' m : Plaquette n → ℕ, FamilyActivity beta (Family m) S A :=
      tsum_congr (fun m => p4Q2PZ37AWR_family_activity_factorization beta m S A)
    _ = _ := (p4Q2PZ37AWQ_equiv n).tsum_eq
      (fun C : {C : Finset (Plaquette n → ℕ) // Compat C} => FamilyActivity beta C.1 S A)

theorem p4Q2PZ37AWR_empty_activity [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    FamilyActivity beta (∅ : Finset (Plaquette n → ℕ)) S A = 1 := by
  simp [p4Q2PZ37AWR_familyActivity]

theorem p4Q2PZ37AWR_partition_function [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∫ U : Edge n → G, Real.exp (-beta * Action U) ∂Mu S A) =
      Real.exp (-beta * (Fintype.card (Plaquette n) : ℝ)) *
        ∑' C : {C : Finset (Plaquette n → ℕ) // Compat C}, FamilyActivity beta C.1 S A := by
  rw [p4Q2PZ37AWM_partition_series, p4Q2PZ37AWR_family_series_eq]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWR_familyActivity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWR_family_activity_factorization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWR_join_activity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWR_family_absolute_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWR_family_series_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWR_empty_activity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWR_partition_function
