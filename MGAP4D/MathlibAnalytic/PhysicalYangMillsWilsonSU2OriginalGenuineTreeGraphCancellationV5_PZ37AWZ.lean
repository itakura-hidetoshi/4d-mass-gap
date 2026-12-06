import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineLabelledClusterGraphUrsellV5_PZ37AWY
import Mathlib.Tactic

/-! Tree-graph cancellation on the exact AWY ordered edge codes.
An injective natural rank fixes a total edge order. An edge of the ambient
graph is active if its endpoints are joined by strictly earlier selected
edges, irrespective of whether the active edge itself is selected.
Toggle the least active edge; earlier reachability witnesses and the
least active edge are preserved, as is connectedness. The signed terms
cancel in pairs. A surviving connected edge set has no active edge and
is acyclic by insertion in increasing rank order. Thus its contribution
is bounded by the actual number of spanning trees.
No infinite cluster convergence or continuum limit is asserted. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

variable {k : ℕ}

local notation "EType" => (Fin k × Fin k)
local notation "OE" => p4Q2PZ37AWY_orderedEdges
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "CE" => p4Q2PZ37AWY_connectedEdges
local notation "TE" => p4Q2PZ37AWY_treeEdges
local notation "Ursell" => p4Q2PZ37AWY_ursell

def p4Q2PZ37AWZ_rank (e : EType) : ℕ :=
  Encodable.encode e

local notation "Rank" => p4Q2PZ37AWZ_rank

def p4Q2PZ37AWZ_lower (E : Finset EType) (e : EType) : Finset EType :=
  E.filter (fun f => Rank f < Rank e)

local notation "Lower" => p4Q2PZ37AWZ_lower

def p4Q2PZ37AWZ_active (H : SimpleGraph (Fin k)) (E : Finset EType) : Finset EType :=
  (OE H).filter (fun e => (EG (Lower E e)).Reachable e.1 e.2)

local notation "Active" => p4Q2PZ37AWZ_active

def p4Q2PZ37AWZ_toggle (E : Finset EType) (e : EType) : Finset EType :=
  if e ∈ E then E.erase e else insert e E

local notation "Toggle" => p4Q2PZ37AWZ_toggle

def p4Q2PZ37AWZ_least (H : SimpleGraph (Fin k)) (E : Finset EType) (e : EType) : Prop :=
  e ∈ Active H E ∧ ∀ f ∈ Active H E, Rank e ≤ Rank f

local notation "Least" => p4Q2PZ37AWZ_least

def p4Q2PZ37AWZ_pick (H : SimpleGraph (Fin k)) (E : Finset EType)
    (h : (Active H E).Nonempty) : EType :=
  Classical.choose (Finset.exists_min_image (Active H E) Rank h)

local notation "Pick" => p4Q2PZ37AWZ_pick

def p4Q2PZ37AWZ_cancelled (H : SimpleGraph (Fin k)) : Finset (Finset EType) :=
  (CE H).filter (fun E => (Active H E).Nonempty)

local notation "Cancelled" => p4Q2PZ37AWZ_cancelled

def p4Q2PZ37AWZ_survivors (H : SimpleGraph (Fin k)) : Finset (Finset EType) :=
  (CE H).filter (fun E => ¬ (Active H E).Nonempty)

local notation "Survivors" => p4Q2PZ37AWZ_survivors

theorem p4Q2PZ37AWZ_rank_injective : Function.Injective (Rank : EType → ℕ) := by
  exact Encodable.encode_injective

theorem p4Q2PZ37AWZ_edgeGraph_mono (E F : Finset EType) (h : E ⊆ F) :
    EG E ≤ EG F := by
  intro i j ha
  change i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E) at ha
  change i ≠ j ∧ ((i, j) ∈ F ∨ (j, i) ∈ F)
  exact ⟨ha.1, ha.2.elim (fun x => Or.inl (h x)) (fun x => Or.inr (h x))⟩

theorem p4Q2PZ37AWZ_edgeGraph_insert (E : Finset EType) (e : EType) :
    EG (insert e E) = EG E ⊔ SimpleGraph.edge e.1 e.2 := by
  rcases e with ⟨a, b⟩
  ext i j
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  change i ≠ j ∧ ((i, j) ∈ insert (a, b) E ∨ (j, i) ∈ insert (a, b) E) ↔
    (i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E)) ∨
      ((i = a ∧ j = b ∨ i = b ∧ j = a) ∧ i ≠ j)
  simp only [Finset.mem_insert, Prod.mk.injEq]
  tauto

theorem p4Q2PZ37AWZ_edgeGraph_empty : EG (∅ : Finset EType) = (⊥ : SimpleGraph (Fin k)) := by
  ext i j
  change i ≠ j ∧ ((i, j) ∈ (∅ : Finset EType) ∨ (j, i) ∈ (∅ : Finset EType)) ↔ False
  simp

theorem p4Q2PZ37AWZ_lower_mono (E F : Finset EType) (e : EType) (h : E ⊆ F) :
    Lower E e ⊆ Lower F e := by
  intro f hf
  obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨h hm, hr⟩

theorem p4Q2PZ37AWZ_lower_erase_subset (E : Finset EType) (e : EType) :
    Lower E e ⊆ E.erase e := by
  intro f hf
  obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_erase.mpr ⟨fun he => (lt_irrefl _ : ¬ Rank e < Rank e) (he ▸ hr), hm⟩

theorem p4Q2PZ37AWZ_toggle_subset (E F : Finset EType) (e : EType)
    (hs : E ⊆ F) (he : e ∈ F) : Toggle E e ⊆ F := by
  unfold p4Q2PZ37AWZ_toggle
  split
  · exact (Finset.erase_subset _ _).trans hs
  · exact Finset.insert_subset_iff.mpr ⟨he, hs⟩

theorem p4Q2PZ37AWZ_toggle_twice (E : Finset EType) (e : EType) :
    Toggle (Toggle E e) e = E := by
  by_cases he : e ∈ E
  · have h1 : Toggle E e = E.erase e := if_pos he
    rw [h1]
    have h2 : Toggle (E.erase e) e = insert e (E.erase e) := if_neg (Finset.notMem_erase _ _)
    rw [h2, Finset.insert_erase he]
  · have h1 : Toggle E e = insert e E := if_neg he
    rw [h1]
    have h2 : Toggle (insert e E) e = (insert e E).erase e := if_pos (Finset.mem_insert_self _ _)
    rw [h2, Finset.erase_insert he]

theorem p4Q2PZ37AWZ_toggle_ne (E : Finset EType) (e : EType) :
    Toggle E e ≠ E := by
  intro h
  by_cases he : e ∈ E
  · have h1 : Toggle E e = E.erase e := if_pos he
    rw [h1] at h
    exact (Finset.notMem_erase _ _) (h.symm ▸ he)
  · have h1 : Toggle E e = insert e E := if_neg he
    rw [h1] at h
    exact he (h ▸ Finset.mem_insert_self e E)

theorem p4Q2PZ37AWZ_toggle_sign (E : Finset EType) (e : EType) :
    (-1 : ℝ) ^ (Toggle E e).card = -((-1 : ℝ) ^ E.card) := by
  by_cases he : e ∈ E
  · have h1 : Toggle E e = E.erase e := if_pos he
    rw [h1, ← Finset.card_erase_add_one he, pow_succ]
    ring
  · have h1 : Toggle E e = insert e E := if_neg he
    rw [h1, Finset.card_insert_of_notMem he, pow_succ]
    ring

theorem p4Q2PZ37AWZ_lower_toggle (E : Finset EType) (e f : EType)
    (h : Rank f ≤ Rank e) : Lower (Toggle E e) f = Lower E f := by
  ext x
  by_cases hx : x = e
  · subst x
    have hn : ¬ Rank e < Rank f := not_lt_of_ge h
    simp [p4Q2PZ37AWZ_lower, hn]
  · by_cases he : e ∈ E
    · simp [p4Q2PZ37AWZ_lower, p4Q2PZ37AWZ_toggle, he, hx]
    · simp [p4Q2PZ37AWZ_lower, p4Q2PZ37AWZ_toggle, he, hx]

theorem p4Q2PZ37AWZ_active_mem (H : SimpleGraph (Fin k)) (E : Finset EType) (e : EType) :
    e ∈ Active H E ↔ e ∈ OE H ∧ (EG (Lower E e)).Reachable e.1 e.2 := by
  exact Finset.mem_filter

theorem p4Q2PZ37AWZ_active_toggle_iff (H : SimpleGraph (Fin k))
    (E : Finset EType) (e f : EType) (h : Rank f ≤ Rank e) :
    f ∈ Active H (Toggle E e) ↔ f ∈ Active H E := by
  rw [p4Q2PZ37AWZ_active_mem, p4Q2PZ37AWZ_active_mem, p4Q2PZ37AWZ_lower_toggle E e f h]

theorem p4Q2PZ37AWZ_reachable_insert (E : Finset EType) (e : EType)
    (he : (EG E).Reachable e.1 e.2) (u v : Fin k) :
    (EG (insert e E)).Reachable u v ↔ (EG E).Reachable u v := by
  rw [p4Q2PZ37AWZ_edgeGraph_insert]
  constructor
  · intro hr
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr ⊢
    refine Relation.reflTransGen_closed ?_ hr
    intro a b ha
    rw [SimpleGraph.sup_adj] at ha
    rcases ha with ha | ha
    · exact Relation.ReflTransGen.single ha
    · rw [SimpleGraph.edge_adj] at ha
      rcases ha.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (SimpleGraph.reachable_iff_reflTransGen _ _).1 he
      · exact (SimpleGraph.reachable_iff_reflTransGen _ _).1 he.symm
  · exact fun hr => hr.mono le_sup_left

theorem p4Q2PZ37AWZ_reachable_toggle (E : Finset EType) (e : EType)
    (he : (EG (Lower E e)).Reachable e.1 e.2) (u v : Fin k) :
    (EG (Toggle E e)).Reachable u v ↔ (EG E).Reachable u v := by
  by_cases hm : e ∈ E
  · have hr := he.mono (p4Q2PZ37AWZ_edgeGraph_mono _ _ (p4Q2PZ37AWZ_lower_erase_subset E e))
    have hi := p4Q2PZ37AWZ_reachable_insert (E.erase e) e hr u v
    rw [Finset.insert_erase hm] at hi
    have h1 : Toggle E e = E.erase e := if_pos hm
    rw [h1]
    exact hi.symm
  · have hr := he.mono (p4Q2PZ37AWZ_edgeGraph_mono _ _ (Finset.filter_subset _ _))
    have h1 : Toggle E e = insert e E := if_neg hm
    rw [h1]
    exact p4Q2PZ37AWZ_reachable_insert E e hr u v

theorem p4Q2PZ37AWZ_connected_toggle (H : SimpleGraph (Fin k))
    (E : Finset EType) (e : EType) (hE : E ∈ CE H) (he : e ∈ Active H E) :
    Toggle E e ∈ CE H := by
  obtain ⟨hs, hc⟩ := (p4Q2PZ37AWY_connected_mem H E).1 hE
  obtain ⟨hem, hr⟩ := (p4Q2PZ37AWZ_active_mem H E e).1 he
  refine (p4Q2PZ37AWY_connected_mem H (Toggle E e)).2 ⟨p4Q2PZ37AWZ_toggle_subset E _ e hs hem, ?_⟩
  letI : Nonempty (Fin k) := hc.nonempty
  exact ⟨fun u v => (p4Q2PZ37AWZ_reachable_toggle E e hr u v).2 (hc.preconnected u v)⟩

theorem p4Q2PZ37AWZ_pick_least (H : SimpleGraph (Fin k)) (E : Finset EType)
    (h : (Active H E).Nonempty) : Least H E (Pick H E h) := by
  exact Classical.choose_spec (Finset.exists_min_image (Active H E) Rank h)

theorem p4Q2PZ37AWZ_least_unique (H : SimpleGraph (Fin k)) (E : Finset EType)
    (e f : EType) (he : Least H E e) (hf : Least H E f) : e = f := by
  exact p4Q2PZ37AWZ_rank_injective (le_antisymm (he.2 f hf.1) (hf.2 e he.1))

theorem p4Q2PZ37AWZ_least_toggle (H : SimpleGraph (Fin k)) (E : Finset EType)
    (e : EType) (he : Least H E e) : Least H (Toggle E e) e := by
  refine ⟨(p4Q2PZ37AWZ_active_toggle_iff H E e e le_rfl).2 he.1, ?_⟩
  intro f hf
  by_contra hn
  have hlt : Rank f < Rank e := lt_of_not_ge hn
  have hf' := (p4Q2PZ37AWZ_active_toggle_iff H E e f hlt.le).1 hf
  exact hn (he.2 f hf')

theorem p4Q2PZ37AWZ_cancel_mem (H : SimpleGraph (Fin k)) (E : Finset EType) (h : E ∈ Cancelled H) :
    Toggle E (Pick H E (Finset.mem_filter.mp h).2) ∈ Cancelled H := by
  obtain ⟨hE, ha⟩ := Finset.mem_filter.mp h
  let e := Pick H E ha
  have hl : Least H E e := p4Q2PZ37AWZ_pick_least H E ha
  have ht := p4Q2PZ37AWZ_least_toggle H E e hl
  exact Finset.mem_filter.mpr ⟨p4Q2PZ37AWZ_connected_toggle H E e hE hl.1, ⟨e, ht.1⟩⟩

theorem p4Q2PZ37AWZ_cancel_involution (H : SimpleGraph (Fin k)) (E : Finset EType)
    (h : E ∈ Cancelled H) :
    Toggle (Toggle E (Pick H E (Finset.mem_filter.mp h).2))
      (Pick H _ (Finset.mem_filter.mp (p4Q2PZ37AWZ_cancel_mem H E h)).2) = E := by
  let e := Pick H E (Finset.mem_filter.mp h).2
  let hnew := (Finset.mem_filter.mp (p4Q2PZ37AWZ_cancel_mem H E h)).2
  have h1 : Least H E e := p4Q2PZ37AWZ_pick_least H E _
  have h2 : Least H (Toggle E e) e := p4Q2PZ37AWZ_least_toggle H E e h1
  have hp : Pick H (Toggle E e) hnew = e :=
    p4Q2PZ37AWZ_least_unique H _ _ _ (p4Q2PZ37AWZ_pick_least H _ hnew) h2
  change Toggle (Toggle E e) (Pick H (Toggle E e) hnew) = E
  rw [hp]
  exact p4Q2PZ37AWZ_toggle_twice E e

theorem p4Q2PZ37AWZ_cancel_sum (H : SimpleGraph (Fin k)) :
    (∑ E ∈ Cancelled H, (-1 : ℝ) ^ E.card) = 0 := by
  let g : ∀ E ∈ Cancelled H, Finset EType :=
    fun E h => Toggle E (Pick H E (Finset.mem_filter.mp h).2)
  refine Finset.sum_involution g ?_ ?_ (p4Q2PZ37AWZ_cancel_mem H) ?_
  · intro E h
    change (-1 : ℝ) ^ E.card + (-1 : ℝ) ^ (Toggle E (Pick H E (Finset.mem_filter.mp h).2)).card = 0
    rw [p4Q2PZ37AWZ_toggle_sign]
    exact add_neg_cancel _
  · intro E h _
    exact p4Q2PZ37AWZ_toggle_ne E _
  · intro E h
    exact p4Q2PZ37AWZ_cancel_involution H E h

theorem p4Q2PZ37AWZ_acyclic_of_inactive (E : Finset EType)
    (hn : ∀ e ∈ E, ¬ (EG (Lower E e)).Reachable e.1 e.2) :
    (EG E).IsAcyclic := by
  induction E using Finset.induction_on_max_value Rank with
  | empty =>
    rw [p4Q2PZ37AWZ_edgeGraph_empty]
    exact SimpleGraph.isAcyclic_bot
  | insert e E he hmax ih =>
    have hlt : ∀ f ∈ E, Rank f < Rank e := by
      intro f hf
      apply lt_of_le_of_ne (hmax f hf)
      intro hr
      exact he ((p4Q2PZ37AWZ_rank_injective hr) ▸ hf)
    have hlo : Lower (insert e E) e = E := by
      ext f
      simp only [p4Q2PZ37AWZ_lower, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hf | hf, hfe⟩
        · subst f
          exact (lt_irrefl _ hfe).elim
        · exact hf
      · intro hf
        exact ⟨Or.inr hf, hlt f hf⟩
    have hnE : ∀ f ∈ E, ¬ (EG (Lower E f)).Reachable f.1 f.2 := by
      intro f hf hr
      apply hn f (Finset.mem_insert_of_mem hf)
      exact hr.mono (p4Q2PZ37AWZ_edgeGraph_mono _ _
        (p4Q2PZ37AWZ_lower_mono E (insert e E) f (fun _ h => Finset.mem_insert_of_mem h)))
    have ha := ih hnE
    have hno := hn e (Finset.mem_insert_self e E)
    rw [hlo] at hno
    rw [p4Q2PZ37AWZ_edgeGraph_insert]
    exact ha.sup_edge_of_not_reachable hno

theorem p4Q2PZ37AWZ_survivors_subset_trees (H : SimpleGraph (Fin k)) :
    Survivors H ⊆ TE H := by
  intro E hE
  obtain ⟨hc, hnone⟩ := Finset.mem_filter.mp hE
  obtain ⟨hs, hconn⟩ := (p4Q2PZ37AWY_connected_mem H E).1 hc
  have hinactive : ∀ e ∈ E, ¬ (EG (Lower E e)).Reachable e.1 e.2 := by
    intro e he hr
    exact hnone ⟨e, (p4Q2PZ37AWZ_active_mem H E e).2 ⟨hs he, hr⟩⟩
  exact (p4Q2PZ37AWY_tree_mem H E).2 ⟨hs, ⟨hconn, p4Q2PZ37AWZ_acyclic_of_inactive E hinactive⟩⟩

theorem p4Q2PZ37AWZ_ursell_survivors (H : SimpleGraph (Fin k)) :
    Ursell H = ∑ E ∈ Survivors H, (-1 : ℝ) ^ E.card := by
  have h := Finset.sum_filter_add_sum_filter_not (CE H)
    (fun E => (Active H E).Nonempty) (fun E => (-1 : ℝ) ^ E.card)
  change (∑ E ∈ Cancelled H, (-1 : ℝ) ^ E.card) +
    (∑ E ∈ Survivors H, (-1 : ℝ) ^ E.card) = Ursell H at h
  rw [p4Q2PZ37AWZ_cancel_sum H, zero_add] at h
  exact h.symm

theorem p4Q2PZ37AWZ_tree_graph_bound (H : SimpleGraph (Fin k)) :
    |Ursell H| ≤ ((TE H).card : ℝ) := by
  rw [p4Q2PZ37AWZ_ursell_survivors H]
  calc
    _ ≤ ∑ E ∈ Survivors H, |(-1 : ℝ) ^ E.card| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ((Survivors H).card : ℝ) := by simp [abs_pow]
    _ ≤ ((TE H).card : ℝ) := by exact_mod_cast Finset.card_le_card (p4Q2PZ37AWZ_survivors_subset_trees H)

theorem p4Q2PZ37AWZ_genuine_tree_graph_bound {n : ℕ} [NeZero n]
    (gamma : Fin k → PeriodicHypercubicPlaquette n → ℕ) :
    |p4Q2PZ37AWY_clusterCoefficient gamma| ≤
      ((TE (p4Q2PZ37AWY_graph gamma)).card : ℝ) := by
  exact p4Q2PZ37AWZ_tree_graph_bound (p4Q2PZ37AWY_graph gamma)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_active
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_toggle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_least
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_pick
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_cancelled
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_survivors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_rank_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_edgeGraph_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_edgeGraph_insert
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_edgeGraph_empty
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_lower_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_lower_erase_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_toggle_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_toggle_twice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_toggle_ne
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_toggle_sign
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_lower_toggle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_active_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_active_toggle_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_reachable_insert
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_reachable_toggle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_connected_toggle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_pick_least
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_least_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_least_toggle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_cancel_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_cancel_involution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_cancel_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_acyclic_of_inactive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_survivors_subset_trees
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_ursell_survivors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_tree_graph_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWZ_genuine_tree_graph_bound
