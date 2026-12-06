import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWeightedIncompatiblePolymerSumV5_PZ37AWW
import Mathlib.Tactic

/-! Explicit positive coupling thresholds for the genuine AWW activity
criterion. Separate the available budget from the exponential weight,
so a strictly positive additional weight can be retained. The tail
estimate concerns individual incompatible polymer activities by support
size; no cluster convergence, correlation bound or continuum limit
is asserted. All boundary data remain arbitrary. -/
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
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "BScale" => p4Q2PZ37AWW_scale

variable {n : ℕ}

def p4Q2PZ37AWX_capacity (budget : ℝ) : ℝ :=
  budget / (21 + 400 * budget)

local notation "Cap" => p4Q2PZ37AWX_capacity

def p4Q2PZ37AWX_threshold (theta budget : ℝ) : ℝ :=
  Real.log (1 + Cap budget * Real.exp (-theta))

local notation "Threshold" => p4Q2PZ37AWX_threshold

theorem p4Q2PZ37AWX_capacity_pos (budget : ℝ) (hb : 0 < budget) :
    0 < Cap budget := by
  unfold p4Q2PZ37AWX_capacity
  exact div_pos hb (by linarith)

theorem p4Q2PZ37AWX_capacity_subcritical (budget : ℝ) (hb : 0 < budget) :
    400 * Cap budget < 1 := by
  unfold p4Q2PZ37AWX_capacity
  have hd : 0 < 21 + 400 * budget := by linarith
  calc
    _ = (400 * budget) / (21 + 400 * budget) := by ring
    _ < 1 := (div_lt_iff₀ hd).2 (by linarith)

theorem p4Q2PZ37AWX_threshold_pos (theta budget : ℝ) (hb : 0 < budget) :
    0 < Threshold theta budget := by
  unfold p4Q2PZ37AWX_threshold
  apply Real.log_pos
  have h := mul_pos (p4Q2PZ37AWX_capacity_pos budget hb) (Real.exp_pos (-theta))
  linarith

theorem p4Q2PZ37AWX_threshold_scale (beta theta budget : ℝ)
    (hb : 0 < budget) (hbeta : |beta| ≤ Threshold theta budget) :
    BScale beta theta ≤ Cap budget := by
  have hp : 0 < Cap budget * Real.exp (-theta) :=
    mul_pos (p4Q2PZ37AWX_capacity_pos budget hb) (Real.exp_pos (-theta))
  have he : Real.exp |beta| ≤ 1 + Cap budget * Real.exp (-theta) := by
    calc
      _ ≤ Real.exp (Threshold theta budget) := Real.exp_le_exp.mpr hbeta
      _ = _ := Real.exp_log (by linarith)
  have hd : Real.exp |beta| - 1 ≤ Cap budget * Real.exp (-theta) := by linarith
  calc
    BScale beta theta = (Real.exp |beta| - 1) * Real.exp theta := rfl
    _ ≤ (Cap budget * Real.exp (-theta)) * Real.exp theta :=
      mul_le_mul_of_nonneg_right hd (Real.exp_nonneg theta)
    _ = Cap budget := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

theorem p4Q2PZ37AWX_capacity_criterion (b budget : ℝ) (hb : 0 < budget)
    (hc : b ≤ Cap budget) :
    400 * b < 1 ∧ 21 * (b / (1 - 400 * b)) ≤ budget := by
  have hsub : 400 * b < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 400))
    (p4Q2PZ37AWX_capacity_subcritical budget hb)
  have hd : 0 < 21 + 400 * budget := by linarith
  have hl : b * (21 + 400 * budget) ≤ budget :=
    (le_div_iff₀ hd).1 hc
  refine ⟨hsub, ?_⟩
  calc
    _ = (21 * b) / (1 - 400 * b) := by ring
    _ ≤ budget := (div_le_iff₀ (by linarith : 0 < 1 - 400 * b)).2 (by nlinarith only [hl])

theorem p4Q2PZ37AWX_numerical_criterion (beta theta budget : ℝ)
    (hb : 0 < budget) (hbeta : |beta| ≤ Threshold theta budget) :
    400 * BScale beta theta < 1 ∧
      21 * (BScale beta theta / (1 - 400 * BScale beta theta)) ≤ budget := by
  exact p4Q2PZ37AWX_capacity_criterion (BScale beta theta) budget hb
    (p4Q2PZ37AWX_threshold_scale beta theta budget hb hbeta)

theorem p4Q2PZ37AWX_budget_finite_bound [NeZero n] (beta theta budget : ℝ)
    (hb : 0 < budget) (hbeta : |beta| ≤ Threshold theta budget)
    (r : Plaquette n → ℕ) (u : Finset (Plaquette n → ℕ))
    (hu : ∀ m ∈ u, Poly m ∧ Incompat r m) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ m ∈ u, Weight beta theta m S A) ≤ budget * ((Supp r).card : ℝ) := by
  obtain ⟨hs, hc⟩ := p4Q2PZ37AWX_numerical_criterion beta theta budget hb hbeta
  calc
    _ ≤ 21 * ((Supp r).card : ℝ) * (BScale beta theta / (1 - 400 * BScale beta theta)) :=
      p4Q2PZ37AWW_incompatible_finite_bound beta theta r hs u hu S A
    _ = (21 * (BScale beta theta / (1 - 400 * BScale beta theta))) * ((Supp r).card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem p4Q2PZ37AWX_budget_absolute_bound [NeZero n] (beta theta budget : ℝ)
    (hb : 0 < budget) (hbeta : |beta| ≤ Threshold theta budget)
    (r : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m} => Weight beta theta m.1 S A) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m}, Weight beta theta m.1 S A) ≤
        budget * ((Supp r).card : ℝ) := by
  exact p4Q2PZ37AWW_subfamily_absolute_bound beta theta _ _ S A
    (fun u hu => p4Q2PZ37AWX_budget_finite_bound beta theta budget hb hbeta r u hu S A)

theorem p4Q2PZ37AWX_kp_threshold [NeZero n] (beta alpha : ℝ)
    (ha : 0 < alpha) (hbeta : |beta| ≤ Threshold alpha alpha)
    (r : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m} => Weight beta alpha m.1 S A) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m}, Weight beta alpha m.1 S A) ≤
        alpha * ((Supp r).card : ℝ) := by
  exact p4Q2PZ37AWX_budget_absolute_bound beta alpha alpha ha hbeta r S A

theorem p4Q2PZ37AWX_margin_threshold [NeZero n] (beta alpha eta : ℝ)
    (ha : 0 < alpha) (hbeta : |beta| ≤ Threshold (alpha + eta) alpha)
    (r : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m} =>
      Weight beta (alpha + eta) m.1 S A) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m},
        Weight beta (alpha + eta) m.1 S A) ≤ alpha * ((Supp r).card : ℝ) := by
  exact p4Q2PZ37AWX_budget_absolute_bound beta (alpha + eta) alpha ha hbeta r S A

theorem p4Q2PZ37AWX_weight_tail_le [NeZero n] (beta alpha eta : ℝ)
    (he : 0 ≤ eta) (m : Plaquette n → ℕ) (k : ℕ) (hk : k ≤ (Supp m).card)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Weight beta alpha m S A ≤ Weight beta (alpha + eta) m S A * Real.exp (-eta * (k : ℝ)) := by
  have hk' : (k : ℝ) ≤ ((Supp m).card : ℝ) := by exact_mod_cast hk
  have harg : ((Supp m).card : ℝ) * (alpha + eta) + -eta * ((Supp m).card : ℝ) =
      ((Supp m).card : ℝ) * alpha := by ring
  have heq : Weight beta (alpha + eta) m S A * Real.exp (-eta * ((Supp m).card : ℝ)) =
      Weight beta alpha m S A := by
    rw [p4Q2PZ37AWW_weight_exp beta (alpha + eta) m S A,
      p4Q2PZ37AWW_weight_exp beta alpha m S A, mul_assoc, ← Real.exp_add, harg]
  calc
    _ = Weight beta (alpha + eta) m S A * Real.exp (-eta * ((Supp m).card : ℝ)) := heq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hk' (neg_nonpos.mpr he)))
      (p4Q2PZ37AWW_weight_nonneg beta (alpha + eta) m S A)

theorem p4Q2PZ37AWX_tail_finite_bound [NeZero n] (beta alpha eta : ℝ)
    (ha : 0 < alpha) (he : 0 ≤ eta) (hbeta : |beta| ≤ Threshold (alpha + eta) alpha)
    (r : Plaquette n → ℕ) (k : ℕ) (u : Finset (Plaquette n → ℕ))
    (hu : ∀ m ∈ u, Poly m ∧ Incompat r m ∧ k ≤ (Supp m).card)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ m ∈ u, Weight beta alpha m S A) ≤
      alpha * ((Supp r).card : ℝ) * Real.exp (-eta * (k : ℝ)) := by
  calc
    _ ≤ ∑ m ∈ u, Weight beta (alpha + eta) m S A * Real.exp (-eta * (k : ℝ)) :=
      Finset.sum_le_sum (fun m hm => p4Q2PZ37AWX_weight_tail_le beta alpha eta he m k
        (hu m hm).2.2 S A)
    _ = (∑ m ∈ u, Weight beta (alpha + eta) m S A) * Real.exp (-eta * (k : ℝ)) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (p4Q2PZ37AWX_budget_finite_bound beta (alpha + eta) alpha ha hbeta r u
        (fun m hm => ⟨(hu m hm).1, (hu m hm).2.1⟩) S A) (Real.exp_nonneg _)

theorem p4Q2PZ37AWX_tail_absolute_bound [NeZero n] (beta alpha eta : ℝ)
    (ha : 0 < alpha) (he : 0 < eta) (hbeta : |beta| ≤ Threshold (alpha + eta) alpha)
    (r : Plaquette n → ℕ) (k : ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m ∧ k ≤ (Supp m).card} =>
      Weight beta alpha m.1 S A) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m ∧ k ≤ (Supp m).card},
        Weight beta alpha m.1 S A) ≤
      alpha * ((Supp r).card : ℝ) * Real.exp (-eta * (k : ℝ)) := by
  exact p4Q2PZ37AWW_subfamily_absolute_bound beta alpha _ _ S A
    (fun u hu => p4Q2PZ37AWX_tail_finite_bound beta alpha eta ha he.le hbeta r k u hu S A)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_capacity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_threshold
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_capacity_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_capacity_subcritical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_threshold_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_threshold_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_capacity_criterion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_numerical_criterion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_budget_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_budget_absolute_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_kp_threshold
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_margin_threshold
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_weight_tail_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_tail_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWX_tail_absolute_bound
