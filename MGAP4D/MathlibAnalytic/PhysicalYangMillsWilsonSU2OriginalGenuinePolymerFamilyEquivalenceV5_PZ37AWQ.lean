import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuinePolymerActivityFactorizationV5_PZ37AWP
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! Exact finite-volume correspondence between multiplicity profiles and
finite compatible families of nonempty genuinely connected profiles.
Compatibility means disjoint physical-edge support, not merely disjoint
plaquettes. No cluster expansion or volume-uniform estimate is asserted. -/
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
local notation "Step" => periodicHypercubicBoundaryStep
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Adj" => p4Q2PZ37AWN_adjacent
local notation "Conn" => p4Q2PZ37AWN_connected
local notation "Comp" => p4Q2PZ37AWN_component
local notation "Comps" => p4Q2PZ37AWN_components
local notation "Restr" => p4Q2PZ37AWN_restrict
local notation "Edges" => p4Q2PZ37AWN_edgeSupport

variable {n : ℕ}

def p4Q2PZ37AWQ_isPolymer [NeZero n] (r : Plaquette n → ℕ) : Prop :=
  (Supp r).Nonempty ∧ ∀ p ∈ Supp r, ∀ q ∈ Supp r, Conn r p q

local notation "Poly" => p4Q2PZ37AWQ_isPolymer

def p4Q2PZ37AWQ_compatible [NeZero n] (C : Finset (Plaquette n → ℕ)) : Prop :=
  (∀ r ∈ C, Poly r) ∧
    ∀ r ∈ C, ∀ s ∈ C, r ≠ s → Disjoint (Edges (Supp r)) (Edges (Supp s))

local notation "Compat" => p4Q2PZ37AWQ_compatible

def p4Q2PZ37AWQ_family [NeZero n] (m : Plaquette n → ℕ) :
    Finset (Plaquette n → ℕ) :=
  (Comps m).image (Restr m)

local notation "Family" => p4Q2PZ37AWQ_family

def p4Q2PZ37AWQ_join (C : Finset (Plaquette n → ℕ)) : Plaquette n → ℕ :=
  ∑ r ∈ C, r

local notation "Join" => p4Q2PZ37AWQ_join

theorem p4Q2PZ37AWQ_adj_symm [NeZero n] (m : Plaquette n → ℕ)
    (p q : Plaquette n) (h : Adj m p q) : Adj m q p := by
  obtain ⟨hp, hq, e, hpe, hqe⟩ := h
  exact ⟨hq, hp, e, hqe, hpe⟩

theorem p4Q2PZ37AWQ_closed_transfer [NeZero n] (m k : Plaquette n → ℕ)
    (c : Finset (Plaquette n))
    (step : ∀ x y, x ∈ c → Adj m x y → y ∈ c ∧ Adj k x y)
    (p q : Plaquette n) (h : Conn m p q) :
    (p ∈ c → q ∈ c ∧ Conn k p q) ∧
      (q ∈ c → p ∈ c ∧ Conn k p q) := by
  unfold p4Q2PZ37AWN_connected at h ⊢
  induction h with
  | rel x y hxy =>
    constructor
    · intro hx
      obtain ⟨hy, hk⟩ := step x y hx hxy
      exact ⟨hy, Relation.EqvGen.rel x y hk⟩
    · intro hy
      obtain ⟨hx, hk⟩ := step y x hy (p4Q2PZ37AWQ_adj_symm m x y hxy)
      exact ⟨hx, Relation.EqvGen.symm y x (Relation.EqvGen.rel y x hk)⟩
  | refl x =>
    exact ⟨fun hx => ⟨hx, Relation.EqvGen.refl x⟩,
      fun hx => ⟨hx, Relation.EqvGen.refl x⟩⟩
  | symm x y _ ih =>
    constructor
    · intro hy
      obtain ⟨hx, hk⟩ := ih.2 hy
      exact ⟨hx, Relation.EqvGen.symm x y hk⟩
    · intro hx
      obtain ⟨hy, hk⟩ := ih.1 hx
      exact ⟨hy, Relation.EqvGen.symm x y hk⟩
  | trans x y z _ _ ihxy ihyz =>
    constructor
    · intro hx
      obtain ⟨hy, hxy⟩ := ihxy.1 hx
      obtain ⟨hz, hyz⟩ := ihyz.1 hy
      exact ⟨hz, Relation.EqvGen.trans x y z hxy hyz⟩
    · intro hz
      obtain ⟨hy, hyz⟩ := ihyz.2 hz
      obtain ⟨hx, hxy⟩ := ihxy.2 hy
      exact ⟨hx, Relation.EqvGen.trans x y z hxy hyz⟩

theorem p4Q2PZ37AWQ_restrict_polymer [NeZero n] (m : Plaquette n → ℕ)
    (c : Finset (Plaquette n)) (hc : c ∈ Comps m) : Poly (Restr m c) := by
  refine ⟨?_, ?_⟩
  · rw [p4Q2PZ37AWN_restrict_support m c hc]
    exact p4Q2PZ37AWN_component_nonempty m c hc
  · intro p hp q hq
    rw [p4Q2PZ37AWN_restrict_support m c hc] at hp hq
    have hcp := p4Q2PZ37AWN_component_member_eq m c hc p hp
    have hq' : q ∈ Comp m p := by rw [← hcp]; exact hq
    have hpq := ((p4Q2PZ37AWN_mem_component m p q).1 hq').2
    have hstep : ∀ x y, x ∈ c → Adj m x y → y ∈ c ∧ Adj (Restr m c) x y := by
      intro x y hx hxy
      have hy := p4Q2PZ37AWN_component_closed m c hc x y hx hxy
      obtain ⟨hx0, hy0, e, hxe, hye⟩ := hxy
      exact ⟨hy, by
        exact ⟨by simpa [p4Q2PZ37AWN_restrict, hx] using hx0,
          by simpa [p4Q2PZ37AWN_restrict, hy] using hy0, e, hxe, hye⟩⟩
    exact ((p4Q2PZ37AWQ_closed_transfer m (Restr m c) c hstep p q hpq).1 hp).2

theorem p4Q2PZ37AWQ_restrict_injective [NeZero n] (m : Plaquette n → ℕ) :
    Set.InjOn (Restr m) (↑(Comps m) : Set (Finset (Plaquette n))) := by
  intro c hc d hd h
  change c ∈ Comps m at hc
  change d ∈ Comps m at hd
  calc
    c = Supp (Restr m c) := (p4Q2PZ37AWN_restrict_support m c hc).symm
    _ = Supp (Restr m d) := congrArg Supp h
    _ = d := p4Q2PZ37AWN_restrict_support m d hd

theorem p4Q2PZ37AWQ_family_compatible [NeZero n] (m : Plaquette n → ℕ) :
    Compat (Family m) := by
  constructor
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    exact p4Q2PZ37AWQ_restrict_polymer m c hc
  · intro r hr s hs hne
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    rw [p4Q2PZ37AWN_restrict_support m c hc, p4Q2PZ37AWN_restrict_support m d hd]
    exact p4Q2PZ37AWN_edge_support_disjoint m c d hc hd
      (fun h => hne (congrArg (Restr m) h))

theorem p4Q2PZ37AWQ_join_family [NeZero n] (m : Plaquette n → ℕ) :
    Join (Family m) = m := by
  unfold p4Q2PZ37AWQ_join p4Q2PZ37AWQ_family
  rw [Finset.sum_image (p4Q2PZ37AWQ_restrict_injective m)]
  exact p4Q2PZ37AWN_profile_decomposition m

theorem p4Q2PZ37AWQ_face_support_disjoint [NeZero n]
    (C : Finset (Plaquette n → ℕ)) (hC : Compat C)
    (r s : Plaquette n → ℕ) (hr : r ∈ C) (hs : s ∈ C) (hne : r ≠ s) :
    Disjoint (Supp r) (Supp s) := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  let e := (Step n p (0 : Fin 4)).edge
  have he : 0 < BM p e := p4Q2PZ37AWO_slot_positive p 0
  have her : e ∈ Edges (Supp r) := Finset.mem_filter.mpr ⟨Finset.mem_univ e, p, hp, he⟩
  have hes : e ∈ Edges (Supp s) := Finset.mem_filter.mpr ⟨Finset.mem_univ e, p, hq, he⟩
  exact (Finset.disjoint_left.mp (hC.2 r hr s hs hne)) her hes

theorem p4Q2PZ37AWQ_join_apply (C : Finset (Plaquette n → ℕ)) (p : Plaquette n) :
    Join C p = ∑ r ∈ C, r p := by
  simp only [p4Q2PZ37AWQ_join, Finset.sum_apply]

theorem p4Q2PZ37AWQ_join_agrees [NeZero n] (C : Finset (Plaquette n → ℕ))
    (hC : Compat C) (r : Plaquette n → ℕ) (hr : r ∈ C)
    (p : Plaquette n) (hp : p ∈ Supp r) : Join C p = r p := by
  rw [p4Q2PZ37AWQ_join_apply]
  apply Finset.sum_eq_single r
  · intro s hs hne
    have hnp : p ∉ Supp s := fun hs' =>
      (Finset.disjoint_left.mp (p4Q2PZ37AWQ_face_support_disjoint C hC s r hs hr hne)) hs' hp
    exact Nat.eq_zero_of_not_pos (fun h => hnp ((p4Q2PZ37AWN_mem_support s p).2 h))
  · intro hn
    exact (hn hr).elim

theorem p4Q2PZ37AWQ_join_support [NeZero n] (C : Finset (Plaquette n → ℕ))
    (hC : Compat C) (p : Plaquette n) :
    p ∈ Supp (Join C) ↔ ∃ r ∈ C, p ∈ Supp r := by
  constructor
  · intro hp
    by_contra h
    have hz : Join C p = 0 := by
      rw [p4Q2PZ37AWQ_join_apply]
      apply Finset.sum_eq_zero
      intro r hr
      exact Nat.eq_zero_of_not_pos (fun hh => h ⟨r, hr, (p4Q2PZ37AWN_mem_support r p).2 hh⟩)
    exact (Nat.ne_of_gt ((p4Q2PZ37AWN_mem_support (Join C) p).1 hp)) hz
  · rintro ⟨r, hr, hp⟩
    apply (p4Q2PZ37AWN_mem_support (Join C) p).2
    rw [p4Q2PZ37AWQ_join_agrees C hC r hr p hp]
    exact (p4Q2PZ37AWN_mem_support r p).1 hp

theorem p4Q2PZ37AWQ_join_closed [NeZero n] (C : Finset (Plaquette n → ℕ))
    (hC : Compat C) (r : Plaquette n → ℕ) (hr : r ∈ C)
    (x y : Plaquette n) (hx : x ∈ Supp r) (hxy : Adj (Join C) x y) :
    y ∈ Supp r := by
  obtain ⟨_, hy0, e, hxe, hye⟩ := hxy
  obtain ⟨s, hs, hy⟩ := (p4Q2PZ37AWQ_join_support C hC y).1
    ((p4Q2PZ37AWN_mem_support (Join C) y).2 hy0)
  by_cases heq : r = s
  · subst s
    exact hy
  · have her : e ∈ Edges (Supp r) := Finset.mem_filter.mpr ⟨Finset.mem_univ e, x, hx, hxe⟩
    have hes : e ∈ Edges (Supp s) := Finset.mem_filter.mpr ⟨Finset.mem_univ e, y, hy, hye⟩
    exact ((Finset.disjoint_left.mp (hC.2 r hr s hs heq)) her hes).elim

theorem p4Q2PZ37AWQ_join_adj [NeZero n] (C : Finset (Plaquette n → ℕ))
    (hC : Compat C) (r : Plaquette n → ℕ) (hr : r ∈ C)
    (x y : Plaquette n) (hxy : Adj r x y) : Adj (Join C) x y := by
  obtain ⟨hx, hy, e, hxe, hye⟩ := hxy
  refine ⟨?_, ?_, e, hxe, hye⟩
  · exact (p4Q2PZ37AWN_mem_support (Join C) x).1
      ((p4Q2PZ37AWQ_join_support C hC x).2 ⟨r, hr, (p4Q2PZ37AWN_mem_support r x).2 hx⟩)
  · exact (p4Q2PZ37AWN_mem_support (Join C) y).1
      ((p4Q2PZ37AWQ_join_support C hC y).2 ⟨r, hr, (p4Q2PZ37AWN_mem_support r y).2 hy⟩)

theorem p4Q2PZ37AWQ_join_component [NeZero n] (C : Finset (Plaquette n → ℕ))
    (hC : Compat C) (r : Plaquette n → ℕ) (hr : r ∈ C)
    (p : Plaquette n) (hp : p ∈ Supp r) : Comp (Join C) p = Supp r := by
  ext q
  constructor
  · intro hq
    have hconn := ((p4Q2PZ37AWN_mem_component (Join C) p q).1 hq).2
    have hstep : ∀ x y, x ∈ Supp r → Adj (Join C) x y →
        y ∈ Supp r ∧ Adj (Join C) x y := by
      intro x y hx hxy
      exact ⟨p4Q2PZ37AWQ_join_closed C hC r hr x y hx hxy, hxy⟩
    exact ((p4Q2PZ37AWQ_closed_transfer (Join C) (Join C) (Supp r) hstep p q hconn).1 hp).1
  · intro hq
    apply (p4Q2PZ37AWN_mem_component (Join C) p q).2
    refine ⟨(p4Q2PZ37AWQ_join_support C hC q).2 ⟨r, hr, hq⟩, ?_⟩
    have hconn := (hC.1 r hr).2 p hp q hq
    exact Relation.EqvGen.mono (p4Q2PZ37AWQ_join_adj C hC r hr) hconn

theorem p4Q2PZ37AWQ_restrict_join [NeZero n] (C : Finset (Plaquette n → ℕ))
    (hC : Compat C) (r : Plaquette n → ℕ) (hr : r ∈ C) :
    Restr (Join C) (Supp r) = r := by
  funext p
  by_cases hp : p ∈ Supp r
  · simpa [p4Q2PZ37AWN_restrict, hp] using p4Q2PZ37AWQ_join_agrees C hC r hr p hp
  · have hz : r p = 0 := Nat.eq_zero_of_not_pos
      (fun h => hp ((p4Q2PZ37AWN_mem_support r p).2 h))
    simp [p4Q2PZ37AWN_restrict, hp, hz]

theorem p4Q2PZ37AWQ_family_join [NeZero n] (C : Finset (Plaquette n → ℕ))
    (hC : Compat C) : Family (Join C) = C := by
  ext r
  constructor
  · intro hr
    obtain ⟨c, hc, hre⟩ := Finset.mem_image.mp hr
    obtain ⟨p, hp⟩ := p4Q2PZ37AWN_component_nonempty (Join C) c hc
    have hpj := p4Q2PZ37AWN_member_support (Join C) c hc p hp
    obtain ⟨s, hs, hps⟩ := (p4Q2PZ37AWQ_join_support C hC p).1 hpj
    have hcs : c = Supp s :=
      (p4Q2PZ37AWN_component_member_eq (Join C) c hc p hp).trans
        (p4Q2PZ37AWQ_join_component C hC s hs p hps)
    have hsr : s = r := by
      calc
        s = Restr (Join C) (Supp s) := (p4Q2PZ37AWQ_restrict_join C hC s hs).symm
        _ = Restr (Join C) c := congrArg (Restr (Join C)) hcs.symm
        _ = r := hre
    exact hsr ▸ hs
  · intro hr
    obtain ⟨p, hp⟩ := (hC.1 r hr).1
    have hpj := (p4Q2PZ37AWQ_join_support C hC p).2 ⟨r, hr, hp⟩
    apply Finset.mem_image.mpr
    refine ⟨Comp (Join C) p, p4Q2PZ37AWN_component_mem (Join C) p hpj, ?_⟩
    rw [p4Q2PZ37AWQ_join_component C hC r hr p hp, p4Q2PZ37AWQ_restrict_join C hC r hr]

def p4Q2PZ37AWQ_equiv (n : ℕ) [NeZero n] :
    (Plaquette n → ℕ) ≃ {C : Finset (Plaquette n → ℕ) // Compat C} := by
  refine ⟨fun m => ⟨Family m, p4Q2PZ37AWQ_family_compatible m⟩,
    fun C => Join C.1, ?_, ?_⟩
  · intro m
    exact p4Q2PZ37AWQ_join_family m
  · intro C
    apply Subtype.ext
    exact p4Q2PZ37AWQ_family_join C.1 C.2

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_isPolymer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_compatible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_join
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_adj_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_closed_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_restrict_polymer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_restrict_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_family_compatible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_join_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_face_support_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_join_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_join_agrees
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_join_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_join_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_join_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_join_component
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_restrict_join
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_family_join
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWQ_equiv
