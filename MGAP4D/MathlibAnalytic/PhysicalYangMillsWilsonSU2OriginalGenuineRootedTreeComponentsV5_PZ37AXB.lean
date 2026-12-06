import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedTreeMajorantV5_PZ37AXA
import Mathlib.Tactic

/-! Root removal in actual simple graph trees: the neighbors of the
root are equivalent to the connected components of the induced
nonroot graph. Each component is a tree, with its unique attachment
vertex, no cross-component edge, and an exact vertex weight partition.
The ordering of the distinct components has factorial multiplicity.
Specialize to the actual AWY edge codes and AWW incompatibility.
The reverse assembly and infinite rooted sum are not asserted. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

section RootRemoval
variable {V : Type}

abbrev p4Q2PZ37AXB_Nonroot (r : V) := {v : V // v ≠ r}
local notation "NR" => p4Q2PZ37AXB_Nonroot

abbrev p4Q2PZ37AXB_Neighbor (T : SimpleGraph V) (r : V) :=
  {v : V // T.Adj r v}
local notation "NB" => p4Q2PZ37AXB_Neighbor

def p4Q2PZ37AXB_deleted (T : SimpleGraph V) (r : V) : SimpleGraph (NR r) :=
  T.induce {v | v ≠ r}
local notation "Del" => p4Q2PZ37AXB_deleted

def p4Q2PZ37AXB_inclusion (T : SimpleGraph V) (r : V) : Del T r →g T where
  toFun := Subtype.val
  map_rel' := id

def p4Q2PZ37AXB_childVertex (T : SimpleGraph V) (r : V) (u : NB T r) : NR r :=
  ⟨u.1, u.2.ne.symm⟩
local notation "CV" => p4Q2PZ37AXB_childVertex

def p4Q2PZ37AXB_childComponent (T : SimpleGraph V) (r : V) (u : NB T r) :
    (Del T r).ConnectedComponent :=
  (Del T r).connectedComponentMk (CV T r u)
local notation "CC" => p4Q2PZ37AXB_childComponent

theorem p4Q2PZ37AXB_deleted_adj (T : SimpleGraph V) (r : V) (u v : NR r) :
    (Del T r).Adj u v ↔ T.Adj u.1 v.1 := by
  rfl

theorem p4Q2PZ37AXB_map_avoids_root (T : SimpleGraph V) (r : V)
    {u v : NR r} (p : (Del T r).Walk u v) :
    r ∉ (p.map (p4Q2PZ37AXB_inclusion T r)).support := by
  rw [SimpleGraph.Walk.support_map]
  intro h
  obtain ⟨x, _, hx⟩ := List.mem_map.mp h
  exact x.2 hx

theorem p4Q2PZ37AXB_neighbor_separation (T : SimpleGraph V) (r : V)
    (ht : T.IsAcyclic) (u v : NB T r)
    (hr : (Del T r).Reachable (CV T r u) (CV T r v)) : u = v := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  let q : T.Walk u.1 v.1 := p.map (p4Q2PZ37AXB_inclusion T r)
  have hi : Function.Injective (p4Q2PZ37AXB_inclusion T r) :=
    Subtype.val_injective
  have hq : q.IsPath := SimpleGraph.Walk.map_isPath_of_injective hi hp
  have hn : r ∉ q.support := p4Q2PZ37AXB_map_avoids_root T r p
  let a : T.Path r v.1 := ⟨SimpleGraph.Walk.cons u.2 q, hq.cons hn⟩
  let b : T.Path r v.1 := SimpleGraph.Path.singleton v.2
  have he : a = b := ht.path_unique a b
  have hm : u.1 ∈ (a : T.Walk r v.1).support := by
    change u.1 ∈ r :: q.support
    exact List.mem_cons_of_mem _ q.start_mem_support
  rw [he] at hm
  change u.1 ∈ [r, v.1] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact Subtype.ext (hm.resolve_left u.2.ne.symm)

theorem p4Q2PZ37AXB_child_injective (T : SimpleGraph V) (r : V)
    (ht : T.IsAcyclic) : Function.Injective (CC T r) := by
  intro u v h
  exact p4Q2PZ37AXB_neighbor_separation T r ht u v
    (SimpleGraph.ConnectedComponent.exact h)

theorem p4Q2PZ37AXB_path_child (T : SimpleGraph V) (r : V)
    {v : V} (hv : v ≠ r) (p : T.Walk r v) (hp : p.IsPath) :
    ∃ u : NB T r, (Del T r).Reachable (CV T r u) ⟨v, hv⟩ := by
  cases p with
  | nil => exact (hv rfl).elim
  | cons e q =>
    have hn := (SimpleGraph.Walk.cons_isPath_iff e q).1 hp
    have hs : ∀ x ∈ q.support, x ∈ ({x : V | x ≠ r} : Set V) := by
      intro x hx he
      exact hn.2 (he ▸ hx)
    exact ⟨⟨_, e⟩, (q.induce {x : V | x ≠ r} hs).reachable⟩

theorem p4Q2PZ37AXB_vertex_child (T : SimpleGraph V) (r : V)
    (ht : T.Connected) (v : NR r) :
    ∃ u : NB T r, (Del T r).Reachable (CV T r u) v := by
  obtain ⟨p, hp⟩ := (ht.preconnected r v.1).exists_isPath
  exact p4Q2PZ37AXB_path_child T r v.2 p hp

theorem p4Q2PZ37AXB_child_surjective (T : SimpleGraph V) (r : V)
    (ht : T.Connected) : Function.Surjective (CC T r) := by
  intro c
  refine SimpleGraph.ConnectedComponent.ind ?_ c
  intro v
  obtain ⟨u, hu⟩ := p4Q2PZ37AXB_vertex_child T r ht v
  exact ⟨u, SimpleGraph.ConnectedComponent.sound hu⟩

def p4Q2PZ37AXB_childEquiv (T : SimpleGraph V) (r : V) (ht : T.IsTree) :
    NB T r ≃ (Del T r).ConnectedComponent :=
  Equiv.ofBijective (CC T r)
    ⟨p4Q2PZ37AXB_child_injective T r ht.isAcyclic,
      p4Q2PZ37AXB_child_surjective T r ht.connected⟩
local notation "CE" => p4Q2PZ37AXB_childEquiv

def p4Q2PZ37AXB_componentRoot (T : SimpleGraph V) (r : V) (ht : T.IsTree)
    (c : (Del T r).ConnectedComponent) : NB T r :=
  (CE T r ht).symm c
local notation "CR" => p4Q2PZ37AXB_componentRoot

theorem p4Q2PZ37AXB_root_component (T : SimpleGraph V) (r : V) (ht : T.IsTree)
    (c : (Del T r).ConnectedComponent) : CC T r (CR T r ht c) = c := by
  exact (CE T r ht).apply_symm_apply c

theorem p4Q2PZ37AXB_root_unique (T : SimpleGraph V) (r : V) (ht : T.IsTree)
    (c : (Del T r).ConnectedComponent) :
    ∃! u : NB T r, CC T r u = c := by
  refine ⟨CR T r ht c, p4Q2PZ37AXB_root_component T r ht c, ?_⟩
  intro u hu
  exact p4Q2PZ37AXB_child_injective T r ht.isAcyclic
    (hu.trans (p4Q2PZ37AXB_root_component T r ht c).symm)

theorem p4Q2PZ37AXB_component_tree (T : SimpleGraph V) (r : V)
    (ht : T.IsTree) (c : (Del T r).ConnectedComponent) :
    c.toSimpleGraph.IsTree := by
  exact (ht.isAcyclic.induce {v : V | v ≠ r}).isTree_connectedComponent c

theorem p4Q2PZ37AXB_nonroot_edge_component (T : SimpleGraph V) (r : V)
    (u v : NR r) (h : T.Adj u.1 v.1) :
    (Del T r).connectedComponentMk u = (Del T r).connectedComponentMk v := by
  exact SimpleGraph.ConnectedComponent.sound
    ((p4Q2PZ37AXB_deleted_adj T r u v).2 h).reachable

theorem p4Q2PZ37AXB_no_cross_edge (T : SimpleGraph V) (r : V)
    (u v : NR r)
    (h : (Del T r).connectedComponentMk u ≠ (Del T r).connectedComponentMk v) :
    ¬ T.Adj u.1 v.1 := by
  intro ha
  exact h (p4Q2PZ37AXB_nonroot_edge_component T r u v ha)

theorem p4Q2PZ37AXB_inner_adj (T : SimpleGraph V) (r : V)
    (c : (Del T r).ConnectedComponent) (u v : c) :
    c.toSimpleGraph.Adj u v ↔ T.Adj u.1.1 v.1.1 := by
  rfl

def p4Q2PZ37AXB_componentPartition (T : SimpleGraph V) (r : V) :
    (Σ c : (Del T r).ConnectedComponent, c) ≃ NR r where
  toFun s := s.2.1
  invFun v := ⟨(Del T r).connectedComponentMk v, ⟨v, rfl⟩⟩
  left_inv := by
    rintro ⟨c, v, hv⟩
    change (Del T r).connectedComponentMk v = c at hv
    subst c
    rfl
  right_inv := by
    intro v
    rfl

local instance (T : SimpleGraph V) (r : V) [Fintype V] :
    Fintype (Del T r).ConnectedComponent := Fintype.ofFinite _

local instance (T : SimpleGraph V) (r : V) [Fintype V]
    (c : (Del T r).ConnectedComponent) : Fintype c := Fintype.ofFinite _

theorem p4Q2PZ37AXB_component_card [Fintype V] (T : SimpleGraph V) (r : V) :
    (∑ c : (Del T r).ConnectedComponent, Fintype.card c) = Fintype.card (NR r) := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (p4Q2PZ37AXB_componentPartition T r)

theorem p4Q2PZ37AXB_child_count [Fintype V] (T : SimpleGraph V) (r : V)
    (ht : T.IsTree) : Fintype.card (NB T r) = Fintype.card (Del T r).ConnectedComponent := by
  exact Fintype.card_congr (CE T r ht)

theorem p4Q2PZ37AXB_component_weights [Fintype V] (T : SimpleGraph V) (r : V)
    (w : NR r → ℝ) :
    (∏ c : (Del T r).ConnectedComponent, ∏ v : c, w v.1) = ∏ v : NR r, w v := by
  rw [← Fintype.prod_sigma']
  exact (p4Q2PZ37AXB_componentPartition T r).prod_comp w

def p4Q2PZ37AXB_orderingEquiv {C : Type} {d : ℕ} (e : Fin d ≃ C) :
    Equiv.Perm (Fin d) ≃ (Fin d ≃ C) where
  toFun p := p.trans e
  invFun f := f.trans e.symm
  left_inv := by
    intro p
    ext i
    simp
  right_inv := by
    intro f
    ext i
    simp

theorem p4Q2PZ37AXB_ordering_free {C : Type} {d : ℕ} (e : Fin d ≃ C) :
    Function.Injective (fun p : Equiv.Perm (Fin d) => p.trans e) := by
  exact (p4Q2PZ37AXB_orderingEquiv e).injective

theorem p4Q2PZ37AXB_ordering_count [Fintype V] (T : SimpleGraph V) (r : V)
    (d : ℕ) (e : Fin d ≃ (Del T r).ConnectedComponent) :
    Fintype.card (Fin d ≃ (Del T r).ConnectedComponent) = Nat.factorial d := by
  rw [Fintype.card_equiv e, Fintype.card_fin]

end RootRemoval

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "TE" => p4Q2PZ37AWY_treeEdges
local notation "Graph" => p4Q2PZ37AWY_graph
variable {n k : ℕ}

def p4Q2PZ37AXB_genuine_children [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (E : Finset (Fin k × Fin k))
    (hE : E ∈ TE (Graph gamma)) (r : Fin k) :
    p4Q2PZ37AXB_Neighbor (EG E) r ≃
      (p4Q2PZ37AXB_deleted (EG E) r).ConnectedComponent :=
  p4Q2PZ37AXB_childEquiv (EG E) r
    ((p4Q2PZ37AWY_tree_mem (Graph gamma) E).1 hE).2

theorem p4Q2PZ37AXB_genuine_attachment [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (E : Finset (Fin k × Fin k))
    (hE : E ∈ TE (Graph gamma)) (r : Fin k)
    (u : p4Q2PZ37AXB_Neighbor (EG E) r) :
    Incompat (gamma r) (gamma u.1) := by
  have hs := ((p4Q2PZ37AWY_tree_mem (Graph gamma) E).1 hE).1
  have ha := p4Q2PZ37AWY_edgeGraph_le (Graph gamma) E hs u.2
  exact ((p4Q2PZ37AWY_graph_adj gamma r u.1).1 ha).2

theorem p4Q2PZ37AXB_genuine_subtree [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (E : Finset (Fin k × Fin k))
    (hE : E ∈ TE (Graph gamma)) (r : Fin k)
    (c : (p4Q2PZ37AXB_deleted (EG E) r).ConnectedComponent) :
    c.toSimpleGraph.IsTree := by
  exact p4Q2PZ37AXB_component_tree (EG E) r
    ((p4Q2PZ37AWY_tree_mem (Graph gamma) E).1 hE).2 c

theorem p4Q2PZ37AXB_genuine_inner_incompat [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (E : Finset (Fin k × Fin k))
    (hE : E ∈ TE (Graph gamma)) (r : Fin k)
    (c : (p4Q2PZ37AXB_deleted (EG E) r).ConnectedComponent)
    (u v : c) (h : c.toSimpleGraph.Adj u v) :
    Incompat (gamma u.1.1) (gamma v.1.1) := by
  have hs := ((p4Q2PZ37AWY_tree_mem (Graph gamma) E).1 hE).1
  have he := (p4Q2PZ37AXB_inner_adj (EG E) r c u v).1 h
  have ha := p4Q2PZ37AWY_edgeGraph_le (Graph gamma) E hs he
  exact ((p4Q2PZ37AWY_graph_adj gamma u.1.1 v.1.1).1 ha).2

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_Nonroot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_Neighbor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_deleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_inclusion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_childVertex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_childComponent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_deleted_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_map_avoids_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_neighbor_separation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_child_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_path_child
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_vertex_child
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_child_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_childEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_componentRoot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_root_component
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_root_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_component_tree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_nonroot_edge_component
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_no_cross_edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_inner_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_componentPartition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_component_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_child_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_component_weights
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_orderingEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_ordering_free
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_ordering_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_genuine_children
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_genuine_attachment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_genuine_subtree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXB_genuine_inner_incompat
