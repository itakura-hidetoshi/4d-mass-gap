import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedPolymerSupportCountV5_PZ37AWU
import Mathlib.Tactic

/-! Volume-independent rooted absolute activity for the actual AWQ polymers
and original AWM signed activity. Partition finite partial sums by the
actual support and then its positive size, apply the certified AWS fiber
bound and AWU rooted support count, and compare with a geometric series.
The original mixed Haar/Dirac boundary data remain arbitrary. No cluster
expansion convergence, infinite volume limit or mass gap is asserted. -/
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
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Rooted" => p4Q2PZ37AWU_rootedSupports

variable {n : ℕ}

def p4Q2PZ37AWV_scale (beta : ℝ) : ℝ :=
  Real.exp |beta| - 1

local notation "Scale" => p4Q2PZ37AWV_scale

theorem p4Q2PZ37AWV_scale_nonneg (beta : ℝ) : 0 ≤ Scale beta := by
  unfold p4Q2PZ37AWV_scale
  have he : Real.exp 0 ≤ Real.exp |beta| := Real.exp_le_exp.mpr (abs_nonneg beta)
  rw [Real.exp_zero] at he
  linarith

theorem p4Q2PZ37AWV_shell_bound [NeZero n] (a : ℝ) (ha : 0 ≤ a)
    (p : Plaquette n) (j : ℕ) (t : Finset (Finset (Plaquette n)))
    (ht : t ⊆ Rooted p (j + 1)) :
    (∑ c ∈ t, a ^ c.card) ≤ a * (400 * a) ^ j := by
  have hcount : t.card ≤ 400 ^ j := by
    have h := (Finset.card_le_card ht).trans (p4Q2PZ37AWU_rooted_count p (j + 1))
    have hj : j + 1 - 1 = j := by omega
    rw [hj] at h
    exact h
  have hreal : (t.card : ℝ) ≤ (400 : ℝ) ^ j := by exact_mod_cast hcount
  calc
    _ = ∑ _c ∈ t, a ^ (j + 1) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [((p4Q2PZ37AWU_rooted_mem p (j + 1) c).1 (ht hc)).2.1]
    _ = (t.card : ℝ) * a ^ (j + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (400 : ℝ) ^ j * a ^ (j + 1) :=
      mul_le_mul_of_nonneg_right hreal (pow_nonneg ha _)
    _ = a * (400 * a) ^ j := by
      rw [pow_succ, mul_pow]
      ring

theorem p4Q2PZ37AWV_support_sum_bound [NeZero n] (a : ℝ) (ha : 0 ≤ a)
    (h : 400 * a < 1) (p : Plaquette n) (t : Finset (Finset (Plaquette n)))
    (ht : ∀ c ∈ t, p ∈ c ∧ ∃ m : Plaquette n → ℕ, Poly m ∧ Supp m = c) :
    (∑ c ∈ t, a ^ c.card) ≤ a / (1 - 400 * a) := by
  let level : Finset (Plaquette n) → ℕ := fun c => c.card - 1
  have hlevel : ∀ j ∈ t.image level,
      t.filter (fun c => level c = j) ⊆ Rooted p (j + 1) := by
    intro j _ c hc
    obtain ⟨hct, hj⟩ := Finset.mem_filter.mp hc
    obtain ⟨hp, hw⟩ := ht c hct
    have hcpos : 0 < c.card := Finset.card_pos.mpr ⟨p, hp⟩
    have heq : c.card = j + 1 := by
      change c.card - 1 = j at hj
      omega
    exact (p4Q2PZ37AWU_rooted_mem p (j + 1) c).2 ⟨hp, heq, hw⟩
  have hn : 0 ≤ 400 * a := by positivity
  have hg : HasSum (fun j : ℕ => a * (400 * a) ^ j) (a / (1 - 400 * a)) := by
    simpa only [div_eq_mul_inv] using
      HasSum.mul_left a (hasSum_geometric_of_lt_one hn h)
  calc
    _ = ∑ j ∈ t.image level, ∑ c ∈ t.filter (fun c => level c = j), a ^ c.card :=
      (Finset.sum_fiberwise_of_maps_to (g := level)
        (fun c hc => Finset.mem_image_of_mem level hc) (fun c => a ^ c.card)).symm
    _ ≤ ∑ j ∈ t.image level, a * (400 * a) ^ j :=
      Finset.sum_le_sum (fun j hj => p4Q2PZ37AWV_shell_bound a ha p j _ (hlevel j hj))
    _ ≤ a / (1 - 400 * a) :=
      sum_le_hasSum _ (fun j _ => mul_nonneg ha (pow_nonneg hn j)) hg

theorem p4Q2PZ37AWV_finite_profile_bound [NeZero n] (beta : ℝ)
    (p : Plaquette n) (h : 400 * Scale beta < 1) (u : Finset (Plaquette n → ℕ))
    (hu : ∀ m ∈ u, Poly m ∧ p ∈ Supp m) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ m ∈ u, ‖Term beta m S A‖) ≤ Scale beta / (1 - 400 * Scale beta) := by
  let t : Finset (Finset (Plaquette n)) := u.image Supp
  have ht : ∀ c ∈ t, p ∈ c ∧ ∃ m : Plaquette n → ℕ, Poly m ∧ Supp m = c := by
    intro c hc
    obtain ⟨m, hm, hmc⟩ := Finset.mem_image.mp hc
    refine ⟨?_, ⟨m, (hu m hm).1, hmc⟩⟩
    rw [← hmc]
    exact (hu m hm).2
  calc
    _ = ∑ c ∈ t, ∑ m ∈ u.filter (fun m => Supp m = c), ‖Term beta m S A‖ :=
      (Finset.sum_fiberwise_of_maps_to (g := fun m : Plaquette n → ℕ => Supp m)
        (fun m hm => Finset.mem_image_of_mem Supp hm) (fun m => ‖Term beta m S A‖)).symm
    _ ≤ ∑ c ∈ t, Scale beta ^ c.card :=
      Finset.sum_le_sum (fun c _ => p4Q2PZ37AWS_finite_support_bound beta c _
        (fun m hm => (Finset.mem_filter.mp hm).2) S A)
    _ ≤ Scale beta / (1 - 400 * Scale beta) :=
      p4Q2PZ37AWV_support_sum_bound (Scale beta) (p4Q2PZ37AWV_scale_nonneg beta) h p t ht

theorem p4Q2PZ37AWV_rooted_activity_absolute_bound [NeZero n] (beta : ℝ)
    (p : Plaquette n) (h : 400 * Scale beta < 1) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ p ∈ Supp m} => ‖Term beta m.1 S A‖) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ p ∈ Supp m}, ‖Term beta m.1 S A‖) ≤
        Scale beta / (1 - 400 * Scale beta) := by
  have hb : ∀ u : Finset {m : Plaquette n → ℕ // Poly m ∧ p ∈ Supp m},
      (∑ m ∈ u, ‖Term beta m.1 S A‖) ≤ Scale beta / (1 - 400 * Scale beta) := by
    intro u
    have hinj : Set.InjOn (fun m : {m : Plaquette n → ℕ // Poly m ∧ p ∈ Supp m} => m.1)
        (↑u : Set {m : Plaquette n → ℕ // Poly m ∧ p ∈ Supp m}) := by
      intro x _ y _ heq
      exact Subtype.ext heq
    have hu : ∀ m ∈ u.image (fun m => m.1), Poly m ∧ p ∈ Supp m := by
      intro m hm
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
      exact a.2
    have hh := p4Q2PZ37AWV_finite_profile_bound beta p h (u.image (fun m => m.1)) hu S A
    rw [Finset.sum_image hinj] at hh
    exact hh
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hb,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hb⟩

theorem p4Q2PZ37AWV_log_threshold (beta : ℝ)
    (hb : |beta| < Real.log (1 + (1 : ℝ) / 400)) : 400 * Scale beta < 1 := by
  have he : Real.exp |beta| < 1 + (1 : ℝ) / 400 := by
    calc
      _ < Real.exp (Real.log (1 + (1 : ℝ) / 400)) := Real.exp_lt_exp.mpr hb
      _ = _ := Real.exp_log (by norm_num)
  unfold p4Q2PZ37AWV_scale
  linarith

theorem p4Q2PZ37AWV_rooted_activity_small_beta [NeZero n] (beta : ℝ)
    (p : Plaquette n) (hb : |beta| < Real.log (1 + (1 : ℝ) / 400))
    (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ p ∈ Supp m} => ‖Term beta m.1 S A‖) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ p ∈ Supp m}, ‖Term beta m.1 S A‖) ≤
        Scale beta / (1 - 400 * Scale beta) := by
  exact p4Q2PZ37AWV_rooted_activity_absolute_bound beta p
    (p4Q2PZ37AWV_log_threshold beta hb) S A

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWV_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWV_scale_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWV_shell_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWV_support_sum_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWV_finite_profile_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWV_rooted_activity_absolute_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWV_log_threshold
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWV_rooted_activity_small_beta
