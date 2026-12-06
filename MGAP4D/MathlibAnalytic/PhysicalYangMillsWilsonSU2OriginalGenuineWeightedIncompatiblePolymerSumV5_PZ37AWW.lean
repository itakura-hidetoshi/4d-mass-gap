import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedPolymerActivitySumV5_PZ37AWV
import Mathlib.Tactic

/-! Exponentially weighted absolute activity of actual AWQ polymers.
The incompatibility relation is exactly non-disjoint physical-edge support.
The closed plaquette neighborhood has at most 21 choices per occupied
plaquette, and it covers the support of every incompatible polymer at a
root. Retain arbitrary mixed Haar/Dirac boundary data. The last estimate
is a numerical input for a cluster criterion, not a cluster theorem. -/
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
local notation "Edges" => p4Q2PZ37AWN_edgeSupport
local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity
local notation "Neighbors" => p4Q2PZ37AWT_neighbors
local notation "Scale" => p4Q2PZ37AWV_scale

variable {n : ℕ}

def p4Q2PZ37AWW_scale (beta alpha : ℝ) : ℝ :=
  Scale beta * Real.exp alpha

local notation "BScale" => p4Q2PZ37AWW_scale

def p4Q2PZ37AWW_weight [NeZero n] (beta alpha : ℝ)
    (m : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  ‖Term beta m S A‖ * Real.exp alpha ^ (Supp m).card

local notation "Weight" => p4Q2PZ37AWW_weight

def p4Q2PZ37AWW_closed [NeZero n] (c : Finset (Plaquette n)) :
    Finset (Plaquette n) :=
  c.biUnion (fun p => insert p (Neighbors p))

local notation "Closed" => p4Q2PZ37AWW_closed

def p4Q2PZ37AWW_incompatible [NeZero n] (r s : Plaquette n → ℕ) : Prop :=
  ¬ Disjoint (Edges (Supp r)) (Edges (Supp s))

local notation "Incompat" => p4Q2PZ37AWW_incompatible

theorem p4Q2PZ37AWW_scale_nonneg (beta alpha : ℝ) : 0 ≤ BScale beta alpha := by
  exact mul_nonneg (p4Q2PZ37AWV_scale_nonneg beta) (Real.exp_nonneg alpha)

theorem p4Q2PZ37AWW_weight_nonneg [NeZero n] (beta alpha : ℝ)
    (m : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    0 ≤ Weight beta alpha m S A := by
  unfold p4Q2PZ37AWW_weight
  positivity

theorem p4Q2PZ37AWW_weight_exp [NeZero n] (beta alpha : ℝ)
    (m : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    Weight beta alpha m S A = ‖Term beta m S A‖ * Real.exp ((Supp m).card * alpha) := by
  rw [p4Q2PZ37AWW_weight, Real.exp_nat_mul]

theorem p4Q2PZ37AWW_finite_fiber_bound [NeZero n] (beta alpha : ℝ)
    (c : Finset (Plaquette n)) (u : Finset (Plaquette n → ℕ))
    (hc : ∀ m ∈ u, Supp m = c) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ m ∈ u, Weight beta alpha m S A) ≤ BScale beta alpha ^ c.card := by
  calc
    _ = (∑ m ∈ u, ‖Term beta m S A‖) * Real.exp alpha ^ c.card := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m hm
      rw [p4Q2PZ37AWW_weight, hc m hm]
    _ ≤ (Real.exp |beta| - 1) ^ c.card * Real.exp alpha ^ c.card :=
      mul_le_mul_of_nonneg_right (p4Q2PZ37AWS_finite_support_bound beta c u hc S A)
        (pow_nonneg (Real.exp_nonneg alpha) _)
    _ = BScale beta alpha ^ c.card := by
      rw [p4Q2PZ37AWW_scale, p4Q2PZ37AWV_scale, mul_pow]

theorem p4Q2PZ37AWW_rooted_finite_bound [NeZero n] (beta alpha : ℝ)
    (p : Plaquette n) (h : 400 * BScale beta alpha < 1)
    (u : Finset (Plaquette n → ℕ)) (hu : ∀ m ∈ u, Poly m ∧ p ∈ Supp m)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ m ∈ u, Weight beta alpha m S A) ≤ BScale beta alpha / (1 - 400 * BScale beta alpha) := by
  let t : Finset (Finset (Plaquette n)) := u.image Supp
  have ht : ∀ c ∈ t, p ∈ c ∧ ∃ m : Plaquette n → ℕ, Poly m ∧ Supp m = c := by
    intro c hc
    obtain ⟨m, hm, hmc⟩ := Finset.mem_image.mp hc
    refine ⟨?_, ⟨m, (hu m hm).1, hmc⟩⟩
    rw [← hmc]
    exact (hu m hm).2
  calc
    _ = ∑ c ∈ t, ∑ m ∈ u.filter (fun m => Supp m = c), Weight beta alpha m S A :=
      (Finset.sum_fiberwise_of_maps_to (g := fun m : Plaquette n → ℕ => Supp m)
        (fun m hm => Finset.mem_image_of_mem Supp hm) (fun m => Weight beta alpha m S A)).symm
    _ ≤ ∑ c ∈ t, BScale beta alpha ^ c.card :=
      Finset.sum_le_sum (fun c _ => p4Q2PZ37AWW_finite_fiber_bound beta alpha c _
        (fun m hm => (Finset.mem_filter.mp hm).2) S A)
    _ ≤ BScale beta alpha / (1 - 400 * BScale beta alpha) :=
      p4Q2PZ37AWV_support_sum_bound _ (p4Q2PZ37AWW_scale_nonneg beta alpha) h p t ht

theorem p4Q2PZ37AWW_closed_bound [NeZero n] (c : Finset (Plaquette n)) :
    (Closed c).card ≤ 21 * c.card := by
  unfold p4Q2PZ37AWW_closed
  calc
    _ ≤ ∑ p ∈ c, (insert p (Neighbors p)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ c, 21 := Finset.sum_le_sum (fun p _ => by
      have hi := Finset.card_insert_le p (Neighbors p)
      have hn := p4Q2PZ37AWT_neighbor_bound p
      omega)
    _ = 21 * c.card := by simp [Nat.mul_comm]

theorem p4Q2PZ37AWW_incompatible_iff [NeZero n] (r s : Plaquette n → ℕ) :
    Incompat r s ↔ ∃ q ∈ Closed (Supp r), q ∈ Supp s := by
  constructor
  · intro hi
    by_contra hnone
    apply hi
    apply Finset.disjoint_left.mpr
    intro e her hes
    obtain ⟨p, hp, hpe⟩ := (Finset.mem_filter.mp her).2
    obtain ⟨q, hq, hqe⟩ := (Finset.mem_filter.mp hes).2
    apply hnone
    refine ⟨q, Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩, hq⟩
    by_cases heq : q = p
    · subst q
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((p4Q2PZ37AWT_neighbor_mem p q).2 ⟨heq, e, hpe, hqe⟩)
  · rintro ⟨q, hq, hqs⟩ hd
    obtain ⟨p, hp, hpq⟩ := Finset.mem_biUnion.mp hq
    have hex : ∃ e : Edge n, 0 < BM p e ∧ 0 < BM q e := by
      rcases Finset.mem_insert.mp hpq with heq | hnear
      · subst q
        exact ⟨(periodicHypercubicBoundaryStep n p (0 : Fin 4)).edge,
          p4Q2PZ37AWO_slot_positive p 0, p4Q2PZ37AWO_slot_positive p 0⟩
      · exact ((p4Q2PZ37AWT_neighbor_mem p q).1 hnear).2
    obtain ⟨e, hpe, hqe⟩ := hex
    have her : e ∈ Edges (Supp r) := Finset.mem_filter.mpr ⟨Finset.mem_univ e, p, hp, hpe⟩
    have hes : e ∈ Edges (Supp s) := Finset.mem_filter.mpr ⟨Finset.mem_univ e, q, hqs, hqe⟩
    exact (Finset.disjoint_left.mp hd) her hes

theorem p4Q2PZ37AWW_incompatible_finite_bound [NeZero n] (beta alpha : ℝ)
    (r : Plaquette n → ℕ) (h : 400 * BScale beta alpha < 1)
    (u : Finset (Plaquette n → ℕ)) (hu : ∀ m ∈ u, Poly m ∧ Incompat r m)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ m ∈ u, Weight beta alpha m S A) ≤
      21 * ((Supp r).card : ℝ) * (BScale beta alpha / (1 - 400 * BScale beta alpha)) := by
  let t := Closed (Supp r)
  let w : (Plaquette n → ℕ) → ℝ := fun m => Weight beta alpha m S A
  let b := BScale beta alpha / (1 - 400 * BScale beta alpha)
  have hb : 0 ≤ b := div_nonneg (p4Q2PZ37AWW_scale_nonneg beta alpha) (by linarith)
  have hcover : ∀ m ∈ u, w m ≤ ∑ q ∈ t, if q ∈ Supp m then w m else 0 := by
    intro m hm
    obtain ⟨q, hqt, hqm⟩ := (p4Q2PZ37AWW_incompatible_iff r m).1 (hu m hm).2
    calc
      _ = ∑ x ∈ ({q} : Finset (Plaquette n)), if x ∈ Supp m then w m else 0 := by simp [hqm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hqt)
        (fun x _ _ => by
          split
          · exact p4Q2PZ37AWW_weight_nonneg beta alpha m S A
          · exact le_rfl)
  have hcard : (t.card : ℝ) ≤ 21 * ((Supp r).card : ℝ) := by
    exact_mod_cast p4Q2PZ37AWW_closed_bound (Supp r)
  calc
    _ ≤ ∑ m ∈ u, ∑ q ∈ t, if q ∈ Supp m then w m else 0 := Finset.sum_le_sum hcover
    _ = ∑ q ∈ t, ∑ m ∈ u, if q ∈ Supp m then w m else 0 := Finset.sum_comm
    _ = ∑ q ∈ t, ∑ m ∈ u.filter (fun m => q ∈ Supp m), w m := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_filter]
    _ ≤ ∑ _q ∈ t, b := by
      apply Finset.sum_le_sum
      intro q _
      exact p4Q2PZ37AWW_rooted_finite_bound beta alpha q h _
        (fun m hm => ⟨(hu m (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩) S A
    _ = (t.card : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hb

theorem p4Q2PZ37AWW_subfamily_absolute_bound [NeZero n] (beta alpha : ℝ)
    (P : (Plaquette n → ℕ) → Prop) (c : ℝ) (S : Finset (Edge n)) (A : Edge n → G)
    (hb : ∀ u : Finset (Plaquette n → ℕ), (∀ m ∈ u, P m) →
      (∑ m ∈ u, Weight beta alpha m S A) ≤ c) :
    Summable (fun m : {m : Plaquette n → ℕ // P m} => Weight beta alpha m.1 S A) ∧
      (∑' m : {m : Plaquette n → ℕ // P m}, Weight beta alpha m.1 S A) ≤ c := by
  have hsum : ∀ u : Finset {m : Plaquette n → ℕ // P m},
      (∑ m ∈ u, Weight beta alpha m.1 S A) ≤ c := by
    intro u
    have hinj : Set.InjOn (fun m : {m : Plaquette n → ℕ // P m} => m.1)
        (↑u : Set {m : Plaquette n → ℕ // P m}) := by
      intro x _ y _ heq
      exact Subtype.ext heq
    have hu : ∀ m ∈ u.image (fun m => m.1), P m := by
      intro m hm
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hm
      exact a.2
    have hh := hb (u.image (fun m => m.1)) hu
    rw [Finset.sum_image hinj] at hh
    exact hh
  exact ⟨summable_of_sum_le (fun m => p4Q2PZ37AWW_weight_nonneg beta alpha m.1 S A) hsum,
    Real.tsum_le_of_sum_le (fun m => p4Q2PZ37AWW_weight_nonneg beta alpha m.1 S A) hsum⟩

theorem p4Q2PZ37AWW_rooted_absolute_bound [NeZero n] (beta alpha : ℝ)
    (p : Plaquette n) (h : 400 * BScale beta alpha < 1) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ p ∈ Supp m} => Weight beta alpha m.1 S A) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ p ∈ Supp m}, Weight beta alpha m.1 S A) ≤
        BScale beta alpha / (1 - 400 * BScale beta alpha) := by
  exact p4Q2PZ37AWW_subfamily_absolute_bound beta alpha _ _ S A
    (fun u hu => p4Q2PZ37AWW_rooted_finite_bound beta alpha p h u hu S A)

theorem p4Q2PZ37AWW_incompatible_absolute_bound [NeZero n] (beta alpha : ℝ)
    (r : Plaquette n → ℕ) (h : 400 * BScale beta alpha < 1) (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m} => Weight beta alpha m.1 S A) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m}, Weight beta alpha m.1 S A) ≤
        21 * ((Supp r).card : ℝ) * (BScale beta alpha / (1 - 400 * BScale beta alpha)) := by
  exact p4Q2PZ37AWW_subfamily_absolute_bound beta alpha _ _ S A
    (fun u hu => p4Q2PZ37AWW_incompatible_finite_bound beta alpha r h u hu S A)

theorem p4Q2PZ37AWW_criterion_bound [NeZero n] (beta alpha : ℝ)
    (r : Plaquette n → ℕ) (h : 400 * BScale beta alpha < 1)
    (hc : 21 * (BScale beta alpha / (1 - 400 * BScale beta alpha)) ≤ alpha)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m} => Weight beta alpha m.1 S A) ∧
      (∑' m : {m : Plaquette n → ℕ // Poly m ∧ Incompat r m}, Weight beta alpha m.1 S A) ≤
        alpha * ((Supp r).card : ℝ) := by
  obtain ⟨hs, hb⟩ := p4Q2PZ37AWW_incompatible_absolute_bound beta alpha r h S A
  refine ⟨hs, hb.trans ?_⟩
  calc
    _ = (21 * (BScale beta alpha / (1 - 400 * BScale beta alpha))) * ((Supp r).card : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_incompatible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_scale_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_weight_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_weight_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_finite_fiber_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_rooted_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_closed_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_incompatible_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_incompatible_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_subfamily_absolute_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_rooted_absolute_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_incompatible_absolute_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWW_criterion_bound
