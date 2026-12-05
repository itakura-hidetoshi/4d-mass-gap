import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuinePolymerPartitionFunctionV5_PZ37AWR
import Mathlib.Tactic

/-! Local absolute bounds for the original signed multiplicity activity.
The exact support fiber is bounded by a finite rectangular majorant with
one exponential-series factor per occupied plaquette and unit factors
elsewhere. No truncation of the actual infinite index is assumed.
All bounds hold for the original mixed Haar/Dirac measure, including
boundary data, without positivity of the signed activity. The result
is local in support size, not yet a bound on the number of connected supports. -/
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
local notation "Mass" => p4Q2PZ37AWM_mass
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Poly" => p4Q2PZ37AWQ_isPolymer

variable {n : ℕ}

def p4Q2PZ37AWS_pointWeight (beta : ℝ) (k : ℕ) : ℝ :=
  |beta| ^ k / (Nat.factorial k : ℝ)

local notation "PointWeight" => p4Q2PZ37AWS_pointWeight

theorem p4Q2PZ37AWS_point_zero (beta : ℝ) : PointWeight beta 0 = 1 := by
  simp [p4Q2PZ37AWS_pointWeight]

theorem p4Q2PZ37AWS_point_nonneg (beta : ℝ) (k : ℕ) :
    0 ≤ PointWeight beta k := by
  unfold p4Q2PZ37AWS_pointWeight
  positivity

theorem p4Q2PZ37AWS_positive_sum_bound (beta : ℝ) (t : Finset ℕ)
    (ht : 0 ∉ t) :
    (∑ k ∈ t, PointWeight beta k) ≤ Real.exp |beta| - 1 := by
  have hs : HasSum (PointWeight beta) (Real.exp |beta|) := by
    unfold p4Q2PZ37AWS_pointWeight
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h := sum_le_hasSum (insert 0 t)
    (fun k _ => p4Q2PZ37AWS_point_nonneg beta k) hs
  rw [Finset.sum_insert ht, p4Q2PZ37AWS_point_zero] at h
  linarith

theorem p4Q2PZ37AWS_profile_bound [NeZero n] (beta : ℝ)
    (m : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    ‖Term beta m S A‖ ≤ ∏ p : Plaquette n, PointWeight beta (m p) := by
  have hden : 0 ≤ ∏ p : Plaquette n, (Nat.factorial (m p) : ℝ) := by positivity
  unfold p4Q2PZ37AWM_term
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg hden]
  calc
    _ ≤ (|beta| ^ Mass m / ∏ p : Plaquette n, (Nat.factorial (m p) : ℝ)) * 1 := by
      apply mul_le_mul_of_nonneg_left
      · rw [← Real.norm_eq_abs]
        exact p4Q2PZ37AWM_moment_bound m S A
      · positivity
    _ = _ := by
      rw [mul_one]
      unfold p4Q2PZ37AWM_mass p4Q2PZ37AWS_pointWeight
      rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]

theorem p4Q2PZ37AWS_profile_support_bound [NeZero n] (beta : ℝ)
    (m : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    ‖Term beta m S A‖ ≤ (Real.exp |beta| - 1) ^ (Supp m).card := by
  calc
    _ ≤ ∏ p : Plaquette n, PointWeight beta (m p) :=
      p4Q2PZ37AWS_profile_bound beta m S A
    _ = ∏ p ∈ Supp m, PointWeight beta (m p) := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro p _ hp
      have hz : m p = 0 := Nat.eq_zero_of_not_pos
        (fun h => hp ((p4Q2PZ37AWN_mem_support m p).2 h))
      rw [hz, p4Q2PZ37AWS_point_zero]
    _ ≤ ∏ p ∈ Supp m, (Real.exp |beta| - 1) := by
      apply Finset.prod_le_prod
      · intro p _
        exact p4Q2PZ37AWS_point_nonneg beta (m p)
      · intro p hp
        have hpos := (p4Q2PZ37AWN_mem_support m p).1 hp
        have hz : (0 : ℕ) ∉ ({m p} : Finset ℕ) := by
          simp [Ne.symm (Nat.ne_of_gt hpos)]
        simpa only [Finset.sum_singleton] using
          p4Q2PZ37AWS_positive_sum_bound beta {m p} hz
    _ = _ := Finset.prod_const _

theorem p4Q2PZ37AWS_finite_support_bound [NeZero n] (beta : ℝ)
    (c : Finset (Plaquette n)) (u : Finset (Plaquette n → ℕ))
    (hc : ∀ m ∈ u, Supp m = c) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ m ∈ u, ‖Term beta m S A‖) ≤ (Real.exp |beta| - 1) ^ c.card := by
  let t : Plaquette n → Finset ℕ := fun p => u.image (fun m => m p)
  have ht : u ⊆ Fintype.piFinset t := by
    intro m hm
    exact Fintype.mem_piFinset.mpr (fun p => Finset.mem_image.mpr ⟨m, hm, rfl⟩)
  have hb : ∀ p : Plaquette n, (∑ k ∈ t p, PointWeight beta k) ≤
      if p ∈ c then Real.exp |beta| - 1 else 1 := by
    intro p
    by_cases hp : p ∈ c
    · rw [if_pos hp]
      apply p4Q2PZ37AWS_positive_sum_bound
      intro hz
      obtain ⟨m, hm, hm0⟩ := Finset.mem_image.mp hz
      have hs : p ∈ Supp m := by rw [hc m hm]; exact hp
      exact (Nat.ne_of_gt ((p4Q2PZ37AWN_mem_support m p).1 hs)) hm0
    · rw [if_neg hp]
      have hsub : t p ⊆ {0} := by
        intro k hk
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
        have hnp : p ∉ Supp m := by rw [hc m hm]; exact hp
        have hz : m p = 0 := Nat.eq_zero_of_not_pos
          (fun h => hnp ((p4Q2PZ37AWN_mem_support m p).2 h))
        simp [hz]
      calc
        _ ≤ ∑ k ∈ ({0} : Finset ℕ), PointWeight beta k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => p4Q2PZ37AWS_point_nonneg beta k)
        _ = 1 := by rw [Finset.sum_singleton, p4Q2PZ37AWS_point_zero]
  calc
    _ ≤ ∑ m ∈ u, ∏ p : Plaquette n, PointWeight beta (m p) :=
      Finset.sum_le_sum (fun m _ => p4Q2PZ37AWS_profile_bound beta m S A)
    _ ≤ ∑ m ∈ Fintype.piFinset t, ∏ p : Plaquette n, PointWeight beta (m p) :=
      Finset.sum_le_sum_of_subset_of_nonneg ht
        (fun m _ _ => Finset.prod_nonneg (fun p _ => p4Q2PZ37AWS_point_nonneg beta (m p)))
    _ = ∏ p : Plaquette n, ∑ k ∈ t p, PointWeight beta k :=
      (Finset.prod_univ_sum t (fun _ k => PointWeight beta k)).symm
    _ ≤ ∏ p : Plaquette n, (if p ∈ c then Real.exp |beta| - 1 else 1) :=
      Finset.prod_le_prod
        (fun p _ => Finset.sum_nonneg (fun k _ => p4Q2PZ37AWS_point_nonneg beta k))
        (fun p _ => hb p)
    _ = _ := by
      rw [Finset.prod_ite_mem_eq, Finset.prod_const]

theorem p4Q2PZ37AWS_subfamily_finite_bound [NeZero n] (beta : ℝ)
    (c : Finset (Plaquette n)) (P : (Plaquette n → ℕ) → Prop)
    (hP : ∀ m, P m → Supp m = c)
    (u : Finset {m : Plaquette n → ℕ // P m})
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ m ∈ u, ‖Term beta m.1 S A‖) ≤ (Real.exp |beta| - 1) ^ c.card := by
  have hinj : Set.InjOn (fun m : {m : Plaquette n → ℕ // P m} => m.1)
      (↑u : Set {m : Plaquette n → ℕ // P m}) := by
    intro x _ y _ h
    exact Subtype.ext h
  have hc : ∀ m ∈ u.image (fun m => m.1), Supp m = c := by
    intro m hm
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
    exact hP a.1 a.2
  have h := p4Q2PZ37AWS_finite_support_bound beta c (u.image (fun m => m.1)) hc S A
  rw [Finset.sum_image hinj] at h
  exact h

theorem p4Q2PZ37AWS_subfamily_absolute_bound [NeZero n] (beta : ℝ)
    (c : Finset (Plaquette n)) (P : (Plaquette n → ℕ) → Prop)
    (hP : ∀ m, P m → Supp m = c) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // P m} => ‖Term beta m.1 S A‖) ∧
      (∑' m : {m : Plaquette n → ℕ // P m}, ‖Term beta m.1 S A‖) ≤
        (Real.exp |beta| - 1) ^ c.card := by
  have hb : ∀ u : Finset {m : Plaquette n → ℕ // P m},
      (∑ m ∈ u, ‖Term beta m.1 S A‖) ≤ (Real.exp |beta| - 1) ^ c.card :=
    fun u => p4Q2PZ37AWS_subfamily_finite_bound beta c P hP u S A
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hb⟩

theorem p4Q2PZ37AWS_support_fiber_absolute_bound [NeZero n] (beta : ℝ)
    (c : Finset (Plaquette n)) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Supp m = c} => ‖Term beta m.1 S A‖) ∧
      (∑' m : {m : Plaquette n → ℕ // Supp m = c}, ‖Term beta m.1 S A‖) ≤
        (Real.exp |beta| - 1) ^ c.card := by
  exact p4Q2PZ37AWS_subfamily_absolute_bound beta c
    (fun m => Supp m = c) (fun _ h => h) S A

theorem p4Q2PZ37AWS_polymer_fiber_absolute_bound [NeZero n] (beta : ℝ)
    (c : Finset (Plaquette n)) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ Supp m = c} =>
      ‖Term beta m.1 S A‖) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ Supp m = c}, ‖Term beta m.1 S A‖) ≤
        (Real.exp |beta| - 1) ^ c.card := by
  exact p4Q2PZ37AWS_subfamily_absolute_bound beta c
    (fun m => Poly m ∧ Supp m = c) (fun _ h => h.2) S A

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_pointWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_point_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_point_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_positive_sum_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_profile_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_profile_support_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_finite_support_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_subfamily_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_subfamily_absolute_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_support_fiber_absolute_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWS_polymer_fiber_absolute_bound
