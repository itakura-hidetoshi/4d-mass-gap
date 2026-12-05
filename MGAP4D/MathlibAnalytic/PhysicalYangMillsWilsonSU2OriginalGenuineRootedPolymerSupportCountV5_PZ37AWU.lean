import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuinePhysicalIncidenceDegreeBoundV5_PZ37AWT
import Mathlib.Tactic

/-! Rooted support counting for actual AWQ polymers. A visited support is
recovered from a finite walk. Add an unvisited neighbor by a two-step
detour at a visited vertex. Each step has at most twenty choices by AWT.
The walk image covers the genuine rooted support family, not an assumed
abstract set of bounded degree. No cluster convergence is asserted. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Adj" => p4Q2PZ37AWN_adjacent
local notation "Neighbors" => p4Q2PZ37AWT_neighbors

variable {n : ℕ}

def p4Q2PZ37AWU_visited (p : Plaquette n) (xs : List (Plaquette n)) :
    Finset (Plaquette n) :=
  insert p xs.toFinset

local notation "Visited" => p4Q2PZ37AWU_visited

def p4Q2PZ37AWU_valid [NeZero n] (p : Plaquette n) : List (Plaquette n) → Prop
  | [] => True
  | q :: xs => q ∈ Neighbors p ∧ p4Q2PZ37AWU_valid q xs

local notation "Valid" => p4Q2PZ37AWU_valid

def p4Q2PZ37AWU_walks [NeZero n] : ℕ → Plaquette n → Finset (List (Plaquette n))
  | 0, _ => {[]}
  | k + 1, p => (Neighbors p).biUnion
      (fun q => (p4Q2PZ37AWU_walks k q).image (List.cons q))

local notation "Walks" => p4Q2PZ37AWU_walks

def p4Q2PZ37AWU_rootedSupports [NeZero n] (p : Plaquette n) (k : ℕ) :
    Finset (Finset (Plaquette n)) :=
  (Finset.univ : Finset (Plaquette n)).powerset.filter
    (fun c => p ∈ c ∧ c.card = k ∧ ∃ m : Plaquette n → ℕ, Poly m ∧ Supp m = c)

local notation "Rooted" => p4Q2PZ37AWU_rootedSupports

theorem p4Q2PZ37AWU_neighbor_symm [NeZero n] (p q : Plaquette n)
    (h : q ∈ Neighbors p) : p ∈ Neighbors q := by
  obtain ⟨hne, e, hpe, hqe⟩ := (p4Q2PZ37AWT_neighbor_mem p q).1 h
  exact (p4Q2PZ37AWT_neighbor_mem q p).2 ⟨Ne.symm hne, e, hqe, hpe⟩

theorem p4Q2PZ37AWU_root_mem (p : Plaquette n) (xs : List (Plaquette n)) :
    p ∈ Visited p xs := by
  simp [p4Q2PZ37AWU_visited]

theorem p4Q2PZ37AWU_detour [NeZero n] (p : Plaquette n) (xs : List (Plaquette n))
    (hw : Valid p xs) (v q : Plaquette n) (hv : v ∈ Visited p xs)
    (hq : q ∈ Neighbors v) (hback : v ∈ Neighbors q) :
    ∃ ys : List (Plaquette n), Valid p ys ∧ Visited p ys = insert q (Visited p xs) ∧
      ys.length = xs.length + 2 := by
  induction xs generalizing p with
  | nil =>
    have hp : v = p := by simpa [p4Q2PZ37AWU_visited] using hv
    subst v
    refine ⟨[q, p], ⟨hq, hback, trivial⟩, ?_, by simp⟩
    ext a
    simp [p4Q2PZ37AWU_visited, or_comm]
  | cons x xs ih =>
    by_cases hp : v = p
    · subst v
      refine ⟨q :: p :: x :: xs, ⟨hq, hback, hw⟩, ?_, by simp⟩
      ext a
      simp [p4Q2PZ37AWU_visited, or_left_comm, or_comm]
    · have hv' : v ∈ Visited x xs := by
        simpa [p4Q2PZ37AWU_visited, hp] using hv
      obtain ⟨ys, hy, hset, hlen⟩ := ih x hw.2 hv'
      refine ⟨x :: ys, ⟨hw.1, hy⟩, ?_, ?_⟩
      · simp only [p4Q2PZ37AWU_visited, List.toFinset_cons] at hset ⊢
        rw [hset, Finset.insert_comm p q]
      · simp only [List.length_cons]
        omega

theorem p4Q2PZ37AWU_frontier [NeZero n] (m : Plaquette n → ℕ) (hm : Poly m)
    (p : Plaquette n) (hp : p ∈ Supp m) (c : Finset (Plaquette n))
    (hc : p ∈ c) (hs : c ⊆ Supp m) (hne : c ≠ Supp m) :
    ∃ v ∈ c, ∃ q ∈ Supp m, q ∉ c ∧ q ∈ Neighbors v := by
  by_contra h
  have hstep : ∀ x y, x ∈ c → Adj m x y → y ∈ c ∧ Adj m x y := by
    intro x y hx hxy
    refine ⟨?_, hxy⟩
    by_contra hy
    have hys : y ∈ Supp m := (p4Q2PZ37AWN_mem_support m y).2 hxy.2.1
    have hne : y ≠ x := by
      intro he
      subst y
      exact hy hx
    exact h ⟨x, hx, y, hys, hy, p4Q2PZ37AWT_adjacent_neighbor m x y hne hxy⟩
  have hall : Supp m ⊆ c := by
    intro y hy
    exact ((p4Q2PZ37AWQ_closed_transfer m m c hstep p y
      (hm.2 p hp y hy)).1 hc).1
  exact hne (Finset.Subset.antisymm hs hall)

theorem p4Q2PZ37AWU_extend_cover [NeZero n] (m : Plaquette n → ℕ) (hm : Poly m)
    (p : Plaquette n) (hp : p ∈ Supp m) (xs : List (Plaquette n))
    (hw : Valid p xs) (hs : Visited p xs ⊆ Supp m)
    (hl : xs.length = 2 * ((Visited p xs).card - 1)) :
    ∃ ys : List (Plaquette n), Valid p ys ∧ Visited p ys = Supp m ∧
      ys.length = 2 * ((Supp m).card - 1) := by
  have go : ∀ k : ℕ, ∀ xs : List (Plaquette n),
      Valid p xs → Visited p xs ⊆ Supp m →
      xs.length = 2 * ((Visited p xs).card - 1) →
      (Supp m).card - (Visited p xs).card = k →
      ∃ ys : List (Plaquette n), Valid p ys ∧ Visited p ys = Supp m ∧
        ys.length = 2 * ((Supp m).card - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro xs hw hs hl hk
      by_cases heq : Visited p xs = Supp m
      · exact ⟨xs, hw, heq, by simpa only [heq] using hl⟩
      obtain ⟨v, hv, q, hq, hqn, hnear⟩ :=
        p4Q2PZ37AWU_frontier m hm p hp (Visited p xs)
          (p4Q2PZ37AWU_root_mem p xs) hs heq
      obtain ⟨ys, hy, hset, hlen⟩ :=
        p4Q2PZ37AWU_detour p xs hw v q hv hnear
          (p4Q2PZ37AWU_neighbor_symm v q hnear)
      have hcard : (Visited p ys).card = (Visited p xs).card + 1 := by
        rw [hset, Finset.card_insert_of_notMem hqn]
      have hsub : Visited p ys ⊆ Supp m := by
        rw [hset]
        exact Finset.insert_subset_iff.mpr ⟨hq, hs⟩
      have hle := Finset.card_le_card hsub
      have hpos : 0 < (Visited p xs).card :=
        Finset.card_pos.mpr ⟨p, p4Q2PZ37AWU_root_mem p xs⟩
      have hklt : (Supp m).card - (Visited p ys).card < k := by omega
      exact ih _ hklt ys hy hsub (by omega) rfl
  exact go _ xs hw hs hl rfl

theorem p4Q2PZ37AWU_cover [NeZero n] (m : Plaquette n → ℕ) (hm : Poly m)
    (p : Plaquette n) (hp : p ∈ Supp m) :
    ∃ xs : List (Plaquette n), Valid p xs ∧ Visited p xs = Supp m ∧
      xs.length = 2 * ((Supp m).card - 1) := by
  apply p4Q2PZ37AWU_extend_cover m hm p hp []
  · trivial
  · simpa [p4Q2PZ37AWU_visited] using hp
  · simp [p4Q2PZ37AWU_visited]

theorem p4Q2PZ37AWU_valid_mem [NeZero n] (p : Plaquette n) (xs : List (Plaquette n))
    (hw : Valid p xs) : xs ∈ Walks xs.length p := by
  induction xs generalizing p with
  | nil => simp [p4Q2PZ37AWU_walks]
  | cons q xs ih =>
    change q :: xs ∈ (Neighbors p).biUnion
      (fun a => (Walks xs.length a).image (List.cons a))
    exact Finset.mem_biUnion.mpr ⟨q, hw.1,
      Finset.mem_image.mpr ⟨xs, ih q hw.2, rfl⟩⟩

theorem p4Q2PZ37AWU_walk_count [NeZero n] (k : ℕ) (p : Plaquette n) :
    (Walks k p).card ≤ 20 ^ k := by
  induction k generalizing p with
  | zero => simp [p4Q2PZ37AWU_walks]
  | succ k ih =>
    change ((Neighbors p).biUnion (fun q => (Walks k q).image (List.cons q))).card ≤
      20 ^ (k + 1)
    calc
      _ ≤ ∑ q ∈ Neighbors p, ((Walks k q).image (List.cons q)).card := by
        apply Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ Neighbors p, 20 ^ k :=
        Finset.sum_le_sum (fun q _ => Finset.card_image_le.trans (ih q))
      _ = (Neighbors p).card * 20 ^ k := by simp
      _ ≤ 20 ^ (k + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ (p4Q2PZ37AWT_neighbor_bound p)

theorem p4Q2PZ37AWU_rooted_mem [NeZero n] (p : Plaquette n) (k : ℕ)
    (c : Finset (Plaquette n)) :
    c ∈ Rooted p k ↔ p ∈ c ∧ c.card = k ∧
      ∃ m : Plaquette n → ℕ, Poly m ∧ Supp m = c := by
  simp [p4Q2PZ37AWU_rootedSupports]

theorem p4Q2PZ37AWU_rooted_count [NeZero n] (p : Plaquette n) (k : ℕ) :
    (Rooted p k).card ≤ 400 ^ (k - 1) := by
  have hsub : Rooted p k ⊆ (Walks (2 * (k - 1)) p).image (Visited p) := by
    intro c hc
    obtain ⟨hp, hcard, m, hm, heq⟩ := (p4Q2PZ37AWU_rooted_mem p k c).1 hc
    have hps : p ∈ Supp m := by rw [heq]; exact hp
    obtain ⟨xs, hv, hs, hl⟩ := p4Q2PZ37AWU_cover m hm p hps
    have hlen : xs.length = 2 * (k - 1) := by rw [hl, heq, hcard]
    exact Finset.mem_image.mpr ⟨xs, by
      simpa only [hlen] using p4Q2PZ37AWU_valid_mem p xs hv, hs.trans heq⟩
  calc
    _ ≤ ((Walks (2 * (k - 1)) p).image (Visited p)).card :=
      Finset.card_le_card hsub
    _ ≤ (Walks (2 * (k - 1)) p).card := Finset.card_image_le
    _ ≤ 20 ^ (2 * (k - 1)) := p4Q2PZ37AWU_walk_count (2 * (k - 1)) p
    _ = 400 ^ (k - 1) := by rw [pow_mul]; rfl

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_visited
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_valid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_walks
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_rootedSupports
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_neighbor_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_root_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_detour
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_frontier
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_extend_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_valid_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_walk_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_rooted_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWU_rooted_count
