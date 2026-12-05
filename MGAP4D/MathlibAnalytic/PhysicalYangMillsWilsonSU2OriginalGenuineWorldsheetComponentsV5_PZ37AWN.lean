import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineProfileAbsoluteSeriesV5_PZ37AWM
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! Genuine connected components of the positive multiplicity support.
Adjacency uses positive multiplicity of actual physical boundary links,
including coincident periodic boundary slots. No factorization is assumed. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity
local notation "Mass" => p4Q2PZ37AWM_mass
local notation "Deg" => p4Q2PZ37AWK_degree
variable {n : ℕ} [NeZero n]

def p4Q2PZ37AWN_support (m : Plaquette n → ℕ) : Finset (Plaquette n) :=
  Finset.univ.filter (fun p => 0 < m p)

local notation "Supp" => p4Q2PZ37AWN_support

def p4Q2PZ37AWN_adjacent (m : Plaquette n → ℕ) (p q : Plaquette n) : Prop :=
  0 < m p ∧ 0 < m q ∧ ∃ e : Edge n, 0 < BM p e ∧ 0 < BM q e

local notation "Adj" => p4Q2PZ37AWN_adjacent

def p4Q2PZ37AWN_connected (m : Plaquette n → ℕ) (p q : Plaquette n) : Prop :=
  Relation.EqvGen (Adj m) p q

local notation "Conn" => p4Q2PZ37AWN_connected

def p4Q2PZ37AWN_component (m : Plaquette n → ℕ) (p : Plaquette n) :
    Finset (Plaquette n) :=
  (Supp m).filter (fun q => Conn m p q)

local notation "Comp" => p4Q2PZ37AWN_component

def p4Q2PZ37AWN_components (m : Plaquette n → ℕ) :
    Finset (Finset (Plaquette n)) :=
  (Supp m).image (Comp m)

local notation "Comps" => p4Q2PZ37AWN_components

def p4Q2PZ37AWN_restrict (m : Plaquette n → ℕ) (c : Finset (Plaquette n)) :
    Plaquette n → ℕ := fun p => if p ∈ c then m p else 0

local notation "Restr" => p4Q2PZ37AWN_restrict

def p4Q2PZ37AWN_edgeSupport (c : Finset (Plaquette n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e => ∃ p ∈ c, 0 < BM p e)

local notation "Edges" => p4Q2PZ37AWN_edgeSupport

theorem p4Q2PZ37AWN_mem_support (m : Plaquette n → ℕ) (p : Plaquette n) :
    p ∈ Supp m ↔ 0 < m p := by
  simp [p4Q2PZ37AWN_support]

theorem p4Q2PZ37AWN_mem_component (m : Plaquette n → ℕ) (p q : Plaquette n) :
    q ∈ Comp m p ↔ q ∈ Supp m ∧ Conn m p q := by
  exact Finset.mem_filter

theorem p4Q2PZ37AWN_self_mem (m : Plaquette n → ℕ) (p : Plaquette n)
    (hp : p ∈ Supp m) : p ∈ Comp m p := by
  exact (p4Q2PZ37AWN_mem_component m p p).2 ⟨hp, Relation.EqvGen.refl p⟩

theorem p4Q2PZ37AWN_component_eq_of_connected (m : Plaquette n → ℕ)
    (p q : Plaquette n) (h : Conn m p q) : Comp m p = Comp m q := by
  ext x
  rw [p4Q2PZ37AWN_mem_component, p4Q2PZ37AWN_mem_component]
  constructor
  · rintro ⟨hx, hpx⟩
    exact ⟨hx, Relation.EqvGen.trans q p x (Relation.EqvGen.symm p q h) hpx⟩
  · rintro ⟨hx, hqx⟩
    exact ⟨hx, Relation.EqvGen.trans p q x h hqx⟩

theorem p4Q2PZ37AWN_component_mem (m : Plaquette n → ℕ) (p : Plaquette n)
    (hp : p ∈ Supp m) : Comp m p ∈ Comps m := by
  exact Finset.mem_image.mpr ⟨p, hp, rfl⟩

theorem p4Q2PZ37AWN_member_support (m : Plaquette n → ℕ)
    (c : Finset (Plaquette n)) (hc : c ∈ Comps m) (p : Plaquette n)
    (hp : p ∈ c) : p ∈ Supp m := by
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hc
  exact ((p4Q2PZ37AWN_mem_component m q p).1 hp).1

theorem p4Q2PZ37AWN_component_nonempty (m : Plaquette n → ℕ)
    (c : Finset (Plaquette n)) (hc : c ∈ Comps m) : c.Nonempty := by
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hc
  exact ⟨q, p4Q2PZ37AWN_self_mem m q hq⟩

theorem p4Q2PZ37AWN_component_member_eq (m : Plaquette n → ℕ)
    (c : Finset (Plaquette n)) (hc : c ∈ Comps m) (p : Plaquette n)
    (hp : p ∈ c) : c = Comp m p := by
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hc
  exact p4Q2PZ37AWN_component_eq_of_connected m q p
    ((p4Q2PZ37AWN_mem_component m q p).1 hp).2

theorem p4Q2PZ37AWN_cover (m : Plaquette n → ℕ) (p : Plaquette n) :
    p ∈ Supp m ↔ ∃ c ∈ Comps m, p ∈ c := by
  constructor
  · intro hp
    exact ⟨Comp m p, p4Q2PZ37AWN_component_mem m p hp, p4Q2PZ37AWN_self_mem m p hp⟩
  · rintro ⟨c, hc, hp⟩
    exact p4Q2PZ37AWN_member_support m c hc p hp

theorem p4Q2PZ37AWN_unique_component (m : Plaquette n → ℕ) (p : Plaquette n)
    (hp : p ∈ Supp m) : ∃! c : Finset (Plaquette n), c ∈ Comps m ∧ p ∈ c := by
  refine ⟨Comp m p, ⟨p4Q2PZ37AWN_component_mem m p hp,
    p4Q2PZ37AWN_self_mem m p hp⟩, ?_⟩
  intro c hc
  exact p4Q2PZ37AWN_component_member_eq m c hc.1 p hc.2

theorem p4Q2PZ37AWN_components_disjoint (m : Plaquette n → ℕ)
    (c d : Finset (Plaquette n)) (hc : c ∈ Comps m) (hd : d ∈ Comps m)
    (hne : c ≠ d) : Disjoint c d := by
  apply Finset.disjoint_left.mpr
  intro p hpc hpd
  exact hne ((p4Q2PZ37AWN_component_member_eq m c hc p hpc).trans
    (p4Q2PZ37AWN_component_member_eq m d hd p hpd).symm)

theorem p4Q2PZ37AWN_component_closed (m : Plaquette n → ℕ)
    (c : Finset (Plaquette n)) (hc : c ∈ Comps m) (p q : Plaquette n)
    (hp : p ∈ c) (h : Adj m p q) : q ∈ c := by
  rw [p4Q2PZ37AWN_component_member_eq m c hc p hp]
  exact (p4Q2PZ37AWN_mem_component m p q).2
    ⟨(p4Q2PZ37AWN_mem_support m q).2 h.2.1, Relation.EqvGen.rel p q h⟩

theorem p4Q2PZ37AWN_edge_support_disjoint (m : Plaquette n → ℕ)
    (c d : Finset (Plaquette n)) (hc : c ∈ Comps m) (hd : d ∈ Comps m)
    (hne : c ≠ d) : Disjoint (Edges c) (Edges d) := by
  apply Finset.disjoint_left.mpr
  intro e hec hed
  obtain ⟨_, p, hp, hpe⟩ := Finset.mem_filter.mp hec
  obtain ⟨_, q, hq, hqe⟩ := Finset.mem_filter.mp hed
  have hp0 := (p4Q2PZ37AWN_mem_support m p).1
    (p4Q2PZ37AWN_member_support m c hc p hp)
  have hq0 := (p4Q2PZ37AWN_mem_support m q).1
    (p4Q2PZ37AWN_member_support m d hd q hq)
  have ha : Adj m p q := ⟨hp0, hq0, e, hpe, hqe⟩
  have h := p4Q2PZ37AWN_component_eq_of_connected m p q
    (Relation.EqvGen.rel p q ha)
  exact hne ((p4Q2PZ37AWN_component_member_eq m c hc p hp).trans
    (h.trans (p4Q2PZ37AWN_component_member_eq m d hd q hq).symm))

theorem p4Q2PZ37AWN_restrict_support (m : Plaquette n → ℕ)
    (c : Finset (Plaquette n)) (hc : c ∈ Comps m) : Supp (Restr m c) = c := by
  ext p
  rw [p4Q2PZ37AWN_mem_support]
  constructor
  · intro hp
    by_contra hn
    simp [p4Q2PZ37AWN_restrict, hn] at hp
  · intro hp
    simpa [p4Q2PZ37AWN_restrict, hp] using
      (p4Q2PZ37AWN_mem_support m p).1 (p4Q2PZ37AWN_member_support m c hc p hp)

theorem p4Q2PZ37AWN_restrict_sum (m : Plaquette n → ℕ) (p : Plaquette n) :
    (∑ c ∈ Comps m, Restr m c p) = m p := by
  by_cases hp : p ∈ Supp m
  · have hc := p4Q2PZ37AWN_component_mem m p hp
    have hs := p4Q2PZ37AWN_self_mem m p hp
    calc
      _ = Restr m (Comp m p) p := by
        apply Finset.sum_eq_single (Comp m p)
        · intro c hcm hne
          have hnp : p ∉ c := fun hpc =>
            hne (p4Q2PZ37AWN_component_member_eq m c hcm p hpc)
          simp [p4Q2PZ37AWN_restrict, hnp]
        · intro hn
          exact (hn hc).elim
      _ = m p := by simp [p4Q2PZ37AWN_restrict, hs]
  · have hz : m p = 0 := Nat.eq_zero_of_not_pos
      (fun hm => hp ((p4Q2PZ37AWN_mem_support m p).2 hm))
    rw [hz]
    apply Finset.sum_eq_zero
    intro c _
    simp [p4Q2PZ37AWN_restrict, hz]

theorem p4Q2PZ37AWN_profile_decomposition (m : Plaquette n → ℕ) :
    (∑ c ∈ Comps m, Restr m c) = m := by
  funext p
  simpa only [Finset.sum_apply] using p4Q2PZ37AWN_restrict_sum m p

theorem p4Q2PZ37AWN_mass_decomposition (m : Plaquette n → ℕ) :
    Mass m = ∑ c ∈ Comps m, Mass (Restr m c) := by
  unfold p4Q2PZ37AWM_mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  exact (p4Q2PZ37AWN_restrict_sum m p).symm

theorem p4Q2PZ37AWN_degree_decomposition (m : Plaquette n → ℕ) (e : Edge n) :
    Deg m e = ∑ c ∈ Comps m, Deg (Restr m c) e := by
  unfold p4Q2PZ37AWK_degree
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_mul, p4Q2PZ37AWN_restrict_sum]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_adjacent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_connected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_component
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_components
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_edgeSupport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_mem_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_mem_component
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_self_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_component_eq_of_connected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_component_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_member_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_component_nonempty
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_component_member_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_unique_component
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_components_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_component_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_edge_support_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_restrict_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_restrict_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_profile_decomposition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_mass_decomposition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWN_degree_decomposition
