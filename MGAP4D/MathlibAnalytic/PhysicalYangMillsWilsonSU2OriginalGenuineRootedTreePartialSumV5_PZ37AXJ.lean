import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedForestNormalizationV5_PZ37AXI
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Exact finite coefficient reindexing and summability at fixed finite
polymer set. AXI supplies the actual rooted tree recurrence. Resize
finite profile bounds only on terms supported by their actual total
size. Sum each profile over total size at most once and use nonnegative
genuine activities, AXA's exponential degree bound and its genuine
budget. No infinite polymer-label limit or continuum assertion. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

section Profiles
variable {d : ℕ}

def p4Q2PZ37AXJ_profileTerm (B : ℕ → ℝ) (m : ℕ) (s : Fin d → ℕ) : ℝ :=
  if (∑ i : Fin d, (s i+1)) = m then
    (∏ i : Fin d, B (s i)) / (Nat.factorial d : ℝ) else 0
local notation "Term" => p4Q2PZ37AXJ_profileTerm

theorem p4Q2PZ37AXJ_term_support (B : ℕ → ℝ) (m : ℕ) (s : Fin d → ℕ)
    (h : Term B m s ≠ 0) : (∑ i : Fin d, (s i+1)) = m := by
  by_contra hn
  exact h (by simp [p4Q2PZ37AXJ_profileTerm,hn])

theorem p4Q2PZ37AXJ_size_lt {m : ℕ} (s : Fin d → ℕ)
    (h : (∑ i : Fin d, (s i+1)) = m) (i : Fin d) : s i < m := by
  have hi : s i+1 ≤ ∑ j : Fin d, (s j+1) :=
    Finset.single_le_sum (f := fun j : Fin d => s j+1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem p4Q2PZ37AXJ_degree_le {m : ℕ} (s : Fin d → ℕ)
    (h : (∑ i : Fin d, (s i+1)) = m) : d ≤ m := by
  calc
    d = ∑ _i : Fin d, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin d, (s i+1) := Finset.sum_le_sum (fun i _ => by omega)
    _ = m := h

theorem p4Q2PZ37AXJ_profile_resize (B : ℕ → ℝ) (m a c : ℕ)
    (ha : m ≤ a) (hc : m ≤ c) :
    (∑ p : Fin d → Fin a, Term B m (fun i => (p i).val)) =
      ∑ p : Fin d → Fin c, Term B m (fun i => (p i).val) := by
  let f (p : Fin d → Fin a) := Term B m (fun i => (p i).val)
  let g (p : Fin d → Fin c) := Term B m (fun i => (p i).val)
  change (∑ p, f p) = ∑ p, g p
  let lift (p : Fin d → Fin a) (hp : f p ≠ 0) : Fin d → Fin c :=
    fun i => ⟨(p i).val, lt_of_lt_of_le
      (p4Q2PZ37AXJ_size_lt (fun j => (p j).val)
        (p4Q2PZ37AXJ_term_support B m (fun j => (p j).val) hp) i) hc⟩
  refine Finset.sum_bij_ne_zero (fun p _ hp => lift p hp) ?_ ?_ ?_ ?_
  · intro p _ hp
    exact Finset.mem_univ (lift p hp)
  · intro p _ hp q _ hq h
    funext i
    apply Fin.ext
    exact congrArg (fun z : Fin d → Fin c => (z i).val) h
  · intro p _ hp
    let q : Fin d → Fin a := fun i => ⟨(p i).val, lt_of_lt_of_le
      (p4Q2PZ37AXJ_size_lt (fun j => (p j).val)
        (p4Q2PZ37AXJ_term_support B m (fun j => (p j).val) hp) i) ha⟩
    have hq : f q ≠ 0 := hp
    refine ⟨q,Finset.mem_univ q,hq,?_⟩
    funext i
    apply Fin.ext
    rfl
  · intro p _ hp
    change f p = g (lift p hp)
    rfl

def p4Q2PZ37AXJ_degreeTerm (B : ℕ → ℝ) (N m j : ℕ) : ℝ :=
  ∑ p : Fin j → Fin N, Term B m (fun i => (p i).val)
local notation "DT" => p4Q2PZ37AXJ_degreeTerm

theorem p4Q2PZ37AXJ_degree_zero (B : ℕ → ℝ) (N m j : ℕ) (h : m < j) :
    DT B N m j = 0 := by
  unfold p4Q2PZ37AXJ_degreeTerm
  apply Finset.sum_eq_zero
  intro p _
  by_contra hn
  have hh := p4Q2PZ37AXJ_degree_le (fun i => (p i).val)
    (p4Q2PZ37AXJ_term_support B m (fun i => (p i).val) hn)
  omega

theorem p4Q2PZ37AXJ_common_bound (B : ℕ → ℝ) (m N : ℕ) (hm : m ≤ N) :
    (∑ j : Fin (m+1), ∑ p : Fin j.val → Fin (m+1),
        Term B m (fun i => (p i).val)) =
      ∑ j ∈ Finset.range (N+1), DT B N m j := by
  calc
    _ = ∑ j : Fin (m+1), DT B N m j.val := by
      apply Finset.sum_congr rfl
      intro j _
      exact p4Q2PZ37AXJ_profile_resize B m (m+1) N (by omega) hm
    _ = ∑ j ∈ Finset.range (m+1), DT B N m j :=
      Fin.sum_univ_eq_sum_range (DT B N m) (m+1)
    _ = _ := by
      apply Finset.sum_subset
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢
        omega
      · intro j _ hj
        apply p4Q2PZ37AXJ_degree_zero
        simp only [Finset.mem_range] at hj
        omega

theorem p4Q2PZ37AXJ_sum_total_le (B : ℕ → ℝ) (hB : ∀ t, 0 ≤ B t)
    (N : ℕ) (s : Fin d → ℕ) :
    (∑ m ∈ Finset.range (N+1), Term B m s) ≤
      (∏ i : Fin d, B (s i)) / (Nat.factorial d : ℝ) := by
  let t := ∑ i : Fin d, (s i+1)
  by_cases ht : t ∈ Finset.range (N+1)
  · have he : (∑ m ∈ Finset.range (N+1), Term B m s) = Term B t s := by
      apply Finset.sum_eq_single_of_mem t ht
      intro m _ hm
      exact if_neg (fun h => hm h.symm)
    rw [he]
    exact le_of_eq (if_pos rfl)
  · have he : (∑ m ∈ Finset.range (N+1), Term B m s) = 0 := by
      apply Finset.sum_eq_zero
      intro m hm
      have hn : (∑ i : Fin d, (s i+1)) ≠ m := by
        intro h
        apply ht
        change (∑ i : Fin d, (s i+1)) ∈ Finset.range (N+1)
        rw [h]
        exact hm
      exact if_neg hn
    rw [he]
    exact div_nonneg (Finset.prod_nonneg (fun i _ => hB (s i))) (by positivity)

theorem p4Q2PZ37AXJ_sum_products (B : ℕ → ℝ) (N j : ℕ) :
    (∑ p : Fin j → Fin N, ∏ i : Fin j, B (p i).val) =
      (∑ t : Fin N, B t.val) ^ j := by
  calc
    _ = ∏ _i : Fin j, ∑ t : Fin N, B t.val :=
      (Fintype.prod_sum (fun (_i : Fin j) (t : Fin N) => B t.val)).symm
    _ = _ := by simp

end Profiles

section Genuine
local notation "Term" => p4Q2PZ37AXJ_profileTerm
local notation "DT" => p4Q2PZ37AXJ_degreeTerm
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "L" => p4Q2PZ37AXE_Label
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "RM" => p4Q2PZ37AXE_rootedMajorant
local notation "IB" => p4Q2PZ37AXI_branch
local notation "Branch" => p4Q2PZ37AXA_branch
local notation "Degree" => p4Q2PZ37AXA_degree
variable {n : ℕ} [NeZero n]
variable (u : Finset (Plaquette n → ℕ)) (beta eta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G)

def p4Q2PZ37AXJ_coeff (m : ℕ) (root : Plaquette n → ℕ) : ℝ :=
  RM u (0 : Fin (m+1)) root beta eta S A
local notation "Coeff" => p4Q2PZ37AXJ_coeff

theorem p4Q2PZ37AXJ_coeff_nonneg (m : ℕ) (root : Plaquette n → ℕ) :
    0 ≤ Coeff u beta eta S A m root := by
  unfold p4Q2PZ37AXJ_coeff p4Q2PZ37AXE_rootedMajorant
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro f _
  apply mul_nonneg (by positivity)
  unfold p4Q2PZ37AXE_labelWeight
  exact Finset.prod_nonneg (fun v _ => p4Q2PZ37AWW_weight_nonneg beta eta (f v).1 S A)

theorem p4Q2PZ37AXJ_branch_nonneg (root : Plaquette n → ℕ) (m : ℕ) :
    0 ≤ IB u root beta eta S A m := by
  unfold p4Q2PZ37AXI_branch
  apply Finset.sum_nonneg
  intro p _
  by_cases h : Incompat root p.1
  · rw [if_pos h]
    exact mul_nonneg (p4Q2PZ37AWW_weight_nonneg beta eta p.1 S A)
      (p4Q2PZ37AXJ_coeff_nonneg u beta eta S A m p.1)
  · rw [if_neg h]

theorem p4Q2PZ37AXJ_common_recursion (m N : ℕ) (hm : m ≤ N)
    (root : Plaquette n → ℕ) :
    Coeff u beta eta S A m root =
      ∑ j ∈ Finset.range (N+1), DT (IB u root beta eta S A) N m j := by
  calc
    _ = ∑ j : Fin (m+1), ∑ p : Fin j.val → Fin (m+1),
        Term (IB u root beta eta S A) m (fun i => (p i).val) := by
      simpa only [p4Q2PZ37AXJ_coeff, p4Q2PZ37AXJ_profileTerm,
        p4Q2PZ37AXI_values, Nat.add_sub_cancel] using
        (p4Q2PZ37AXI_rooted_recursion (0 : Fin (m+1)) u root beta eta S A)
    _ = _ := p4Q2PZ37AXJ_common_bound (IB u root beta eta S A) m N hm

theorem p4Q2PZ37AXJ_coeff_zero (root : Plaquette n → ℕ) :
    Coeff u beta eta S A 0 root = 1 := by
  rw [p4Q2PZ37AXJ_common_recursion u beta eta S A 0 0 (Nat.le_refl 0) root]
  simp [p4Q2PZ37AXJ_degreeTerm,p4Q2PZ37AXJ_profileTerm]

def p4Q2PZ37AXJ_partial (M : ℕ) (root : Plaquette n → ℕ) : ℝ :=
  ∑ m ∈ Finset.range (M+1), Coeff u beta eta S A m root
local notation "Partial" => p4Q2PZ37AXJ_partial

theorem p4Q2PZ37AXJ_partial_nonneg (M : ℕ) (root : Plaquette n → ℕ) :
    0 ≤ Partial u beta eta S A M root := by
  exact Finset.sum_nonneg (fun m _ => p4Q2PZ37AXJ_coeff_nonneg u beta eta S A m root)

theorem p4Q2PZ37AXJ_branch_sum (M : ℕ) (root : Plaquette n → ℕ) :
    (∑ t : Fin (M+1), IB u root beta eta S A t.val) =
      Branch u Incompat (fun p => Weight beta eta p S A)
        (Partial u beta eta S A M) root := by
  rw [Fin.sum_univ_eq_sum_range (IB u root beta eta S A) (M+1)]
  unfold p4Q2PZ37AXI_branch
  rw [Finset.sum_comm]
  calc
    _ = ∑ p : L u, if Incompat root p.1 then
        Weight beta eta p.1 S A * Partial u beta eta S A M p.1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : Incompat root p.1
      · simp only [if_pos hp, p4Q2PZ37AXJ_partial, p4Q2PZ37AXJ_coeff, Finset.mul_sum]
      · simp [hp]
    _ = ∑ p ∈ u, if Incompat root p then
        Weight beta eta p S A * Partial u beta eta S A M p else 0 :=
      Finset.sum_coe_sort u (fun p : Plaquette n → ℕ => if Incompat root p then
        Weight beta eta p S A * Partial u beta eta S A M p else 0)
    _ = _ := by
      rw [p4Q2PZ37AXA_branch,Finset.sum_filter]

theorem p4Q2PZ37AXJ_partial_step (M : ℕ) (root : Plaquette n → ℕ) :
    Partial u beta eta S A (M+1) root ≤
      Degree (M+2) (Branch u Incompat (fun p => Weight beta eta p S A)
        (Partial u beta eta S A M) root) := by
  let B := IB u root beta eta S A
  change (∑ m ∈ Finset.range (M+2), Coeff u beta eta S A m root) ≤ _
  calc
    _ = ∑ m ∈ Finset.range (M+2), ∑ j ∈ Finset.range (M+2),
        ∑ p : Fin j → Fin (M+1), Term B m (fun i => (p i).val) := by
      apply Finset.sum_congr rfl
      intro m hm
      have h : m ≤ M+1 := by
        simp only [Finset.mem_range] at hm
        omega
      exact p4Q2PZ37AXJ_common_recursion u beta eta S A m (M+1) h root
    _ = ∑ j ∈ Finset.range (M+2), ∑ p : Fin j → Fin (M+1),
        ∑ m ∈ Finset.range (M+2), Term B m (fun i => (p i).val) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range (M+2), ∑ p : Fin j → Fin (M+1),
        (∏ i : Fin j, B (p i).val) / (Nat.factorial j : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro p _
      exact p4Q2PZ37AXJ_sum_total_le B
        (p4Q2PZ37AXJ_branch_nonneg u beta eta S A root) (M+1) (fun i => (p i).val)
    _ = ∑ j ∈ Finset.range (M+2),
        (∑ t : Fin (M+1), B t.val) ^ j / (Nat.factorial j : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_div, p4Q2PZ37AXJ_sum_products B (M+1) j]
    _ = _ := by
      unfold p4Q2PZ37AXA_degree
      change (∑ j ∈ Finset.range (M+2), (∑ t : Fin (M+1), IB u root beta eta S A t.val) ^ j /
        (Nat.factorial j : ℝ)) = _
      rw [p4Q2PZ37AXJ_branch_sum u beta eta S A M root]

theorem p4Q2PZ37AXJ_partial_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (hu : ∀ p ∈ u, Poly p) (M : ℕ) (root : Plaquette n → ℕ) :
    Partial u beta eta S A M root ≤ Real.exp (alpha * ((Supp root).card : ℝ)) := by
  induction M generalizing root with
  | zero =>
    rw [p4Q2PZ37AXJ_partial,Finset.sum_range_one,p4Q2PZ37AXJ_coeff_zero]
    exact Real.one_le_exp_iff.mpr (mul_nonneg ha.le (by positivity))
  | succ M ih =>
    refine (p4Q2PZ37AXJ_partial_step u beta eta S A M root).trans ?_
    have hn : 0 ≤ Branch u Incompat (fun p => Weight beta eta p S A)
        (Partial u beta eta S A M) root := by
      unfold p4Q2PZ37AXA_branch
      exact Finset.sum_nonneg (fun p _ =>
        mul_nonneg (p4Q2PZ37AWW_weight_nonneg beta eta p S A)
          (p4Q2PZ37AXJ_partial_nonneg u beta eta S A M p))
    refine (p4Q2PZ37AXA_degree_le_exp (M+2) _ hn).trans (Real.exp_le_exp.mpr ?_)
    refine le_trans ?_ (p4Q2PZ37AXA_genuine_budget beta alpha eta ha hbeta u hu S A root)
    unfold p4Q2PZ37AXA_branch
    exact Finset.sum_le_sum (fun p _ =>
      mul_le_mul_of_nonneg_left (ih p) (p4Q2PZ37AWW_weight_nonneg beta eta p S A))

theorem p4Q2PZ37AXJ_range_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (hu : ∀ p ∈ u, Poly p) (N : ℕ) (root : Plaquette n → ℕ) :
    (∑ m ∈ Finset.range N, Coeff u beta eta S A m root) ≤
      Real.exp (alpha * ((Supp root).card : ℝ)) := by
  cases N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact Real.exp_nonneg _
  | succ M =>
    exact p4Q2PZ37AXJ_partial_bound u beta eta S A alpha ha hbeta hu M root

theorem p4Q2PZ37AXJ_summable (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (hu : ∀ p ∈ u, Poly p) (root : Plaquette n → ℕ) :
    Summable (fun m => Coeff u beta eta S A m root) := by
  exact summable_of_sum_range_le
    (fun m => p4Q2PZ37AXJ_coeff_nonneg u beta eta S A m root)
    (fun N => p4Q2PZ37AXJ_range_bound u beta eta S A alpha ha hbeta hu N root)

theorem p4Q2PZ37AXJ_tsum_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (hu : ∀ p ∈ u, Poly p) (root : Plaquette n → ℕ) :
    (∑' m, Coeff u beta eta S A m root) ≤ Real.exp (alpha * ((Supp root).card : ℝ)) := by
  exact Real.tsum_le_of_sum_range_le
    (fun m => p4Q2PZ37AXJ_coeff_nonneg u beta eta S A m root)
    (fun N => p4Q2PZ37AXJ_range_bound u beta eta S A alpha ha hbeta hu N root)

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_profileTerm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_term_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_size_lt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_degree_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_profile_resize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_degreeTerm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_degree_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_common_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_sum_total_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_sum_products
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_coeff_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_branch_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_common_recursion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_coeff_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_partial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_partial_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_branch_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_partial_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_partial_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_range_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXJ_tsum_bound
