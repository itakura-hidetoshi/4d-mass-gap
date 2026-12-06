import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedTreeComponentsV5_PZ37AXB
import Mathlib.Tactic

/-! Inverse reconstruction on the original labelled vertex type.
An acyclic graph on nonroot vertices and one chosen vertex of each
connected component determine a tree by adjoining one root edge per
component. A finite partial assembly never reaches an unjoined
component from the root. Restore the deleted graph and attachment
data, and reconstruct every original tree exactly. The construction
preserves inclusion in the actual incompatibility graph.
No normalized infinite tree sum or cluster convergence is asserted. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

section Assembly
variable {V : Type}
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "Del" => p4Q2PZ37AXB_deleted

def p4Q2PZ37AXC_embed (r : V) : NR r ↪ V :=
  ⟨Subtype.val, Subtype.val_injective⟩
local notation "Emb" => p4Q2PZ37AXC_embed

abbrev p4Q2PZ37AXC_Choice {r : V} (F : SimpleGraph (NR r)) :=
  ∀ c : F.ConnectedComponent, c
local notation "Choice" => p4Q2PZ37AXC_Choice

def p4Q2PZ37AXC_endpoint {r : V} {F : SimpleGraph (NR r)}
    (a : Choice F) (c : F.ConnectedComponent) : V :=
  (a c).1.1
local notation "End" => p4Q2PZ37AXC_endpoint

def p4Q2PZ37AXC_base {r : V} (F : SimpleGraph (NR r)) : SimpleGraph V :=
  F.map (Emb r)
local notation "Base" => p4Q2PZ37AXC_base

def p4Q2PZ37AXC_inside {r : V} (F : SimpleGraph (NR r))
    (c : F.ConnectedComponent) (v : V) : Prop :=
  ∃ x : NR r, x.1 = v ∧ F.connectedComponentMk x = c
local notation "Inside" => p4Q2PZ37AXC_inside

def p4Q2PZ37AXC_partial {r : V} (F : SimpleGraph (NR r)) (a : Choice F)
    (s : Finset F.ConnectedComponent) : SimpleGraph V :=
  Base F ⊔ s.sup (fun c => SimpleGraph.edge r (End a c))
local notation "Part" => p4Q2PZ37AXC_partial

local instance {r : V} [Fintype V] (F : SimpleGraph (NR r)) :
    Fintype F.ConnectedComponent := Fintype.ofFinite _

def p4Q2PZ37AXC_full {r : V} [Fintype V] (F : SimpleGraph (NR r))
    (a : Choice F) : SimpleGraph V :=
  Part F a Finset.univ
local notation "Full" => p4Q2PZ37AXC_full

theorem p4Q2PZ37AXC_endpoint_ne {r : V} {F : SimpleGraph (NR r)}
    (a : Choice F) (c : F.ConnectedComponent) : End a c ≠ r := by
  exact (a c).1.2

theorem p4Q2PZ37AXC_inside_nonroot {r : V} (F : SimpleGraph (NR r))
    (c : F.ConnectedComponent) (x : NR r) :
    Inside F c x.1 ↔ F.connectedComponentMk x = c := by
  constructor
  · rintro ⟨y, hy, hc⟩
    have he : y = x := Subtype.ext hy
    exact he ▸ hc
  · intro h
    exact ⟨x, rfl, h⟩

theorem p4Q2PZ37AXC_inside_root {r : V} (F : SimpleGraph (NR r))
    (c : F.ConnectedComponent) : ¬ Inside F c r := by
  rintro ⟨x, hx, _⟩
  exact x.2 hx

theorem p4Q2PZ37AXC_inside_endpoint {r : V} {F : SimpleGraph (NR r)}
    (a : Choice F) (c d : F.ConnectedComponent) :
    Inside F c (End a d) ↔ d = c := by
  change Inside F c (a d).1.1 ↔ d = c
  rw [p4Q2PZ37AXC_inside_nonroot F c (a d).1]
  have hd : F.connectedComponentMk (a d).1 = d := (a d).2
  rw [hd]

theorem p4Q2PZ37AXC_base_no_root {r : V} (F : SimpleGraph (NR r)) (v : V) :
    ¬ (Base F).Adj r v := by
  intro h
  obtain ⟨x, y, _, hx, _⟩ := (SimpleGraph.map_adj (Emb r) F r v).1 h
  exact x.2 hx

theorem p4Q2PZ37AXC_base_nonroot {r : V} (F : SimpleGraph (NR r)) (u v : NR r) :
    (Base F).Adj u.1 v.1 ↔ F.Adj u v := by
  exact SimpleGraph.map_adj_apply (f := Emb r)

theorem p4Q2PZ37AXC_base_deleted {r : V} (F : SimpleGraph (NR r)) :
    Del (Base F) r = F := by
  ext u v
  exact p4Q2PZ37AXC_base_nonroot F u v

theorem p4Q2PZ37AXC_base_acyclic {r : V} (F : SimpleGraph (NR r))
    (hF : F.IsAcyclic) : (Base F).IsAcyclic := by
  intro v p hp
  have hs : ∀ x ∈ p.support, x ∈ ({x : V | x ≠ r} : Set V) := by
    intro x hx he
    obtain ⟨y, _, hy⟩ := SimpleGraph.adj_of_mem_walk_support p hp.not_nil hx
    exact p4Q2PZ37AXC_base_no_root F y (he ▸ hy)
  let q := p.induce {x : V | x ≠ r} hs
  have hq : q.IsCycle := by
    apply (SimpleGraph.Walk.map_isCycle_iff_of_injective
      (f := (SimpleGraph.Embedding.induce {x : V | x ≠ r}).toHom)
      Subtype.val_injective).1
    exact (SimpleGraph.Walk.map_induce p hs).symm ▸ hp
  have ha : ((Base F).induce {x : V | x ≠ r}).IsAcyclic := by
    change (Del (Base F) r).IsAcyclic
    rw [p4Q2PZ37AXC_base_deleted]
    exact hF
  exact ha q hq

theorem p4Q2PZ37AXC_partial_empty {r : V} (F : SimpleGraph (NR r)) (a : Choice F) :
    Part F a ∅ = Base F := by
  simp [p4Q2PZ37AXC_partial]

theorem p4Q2PZ37AXC_partial_insert {r : V} (F : SimpleGraph (NR r)) (a : Choice F)
    (s : Finset F.ConnectedComponent) (c : F.ConnectedComponent) :
    Part F a (insert c s) = Part F a s ⊔ SimpleGraph.edge r (End a c) := by
  simp [p4Q2PZ37AXC_partial, sup_comm, sup_left_comm]

theorem p4Q2PZ37AXC_partial_adj {r : V} (F : SimpleGraph (NR r)) (a : Choice F)
    (s : Finset F.ConnectedComponent) (u v : V) :
    (Part F a s).Adj u v ↔
      (Base F).Adj u v ∨ ∃ c ∈ s, (SimpleGraph.edge r (End a c)).Adj u v := by
  induction s using Finset.induction_on with
  | empty => simp [p4Q2PZ37AXC_partial_empty]
  | insert c s _ ih =>
    rw [p4Q2PZ37AXC_partial_insert, SimpleGraph.sup_adj, ih]
    simp only [Finset.mem_insert]
    aesop

theorem p4Q2PZ37AXC_base_preserves {r : V} (F : SimpleGraph (NR r))
    (c : F.ConnectedComponent) {u v : V} (h : (Base F).Adj u v) :
    Inside F c u ↔ Inside F c v := by
  obtain ⟨x, y, hxy, hx, hy⟩ := (SimpleGraph.map_adj (Emb r) F u v).1 h
  change x.1 = u at hx
  change y.1 = v at hy
  rw [← hx, ← hy, p4Q2PZ37AXC_inside_nonroot, p4Q2PZ37AXC_inside_nonroot,
    SimpleGraph.ConnectedComponent.sound hxy.reachable]

theorem p4Q2PZ37AXC_partial_preserves {r : V} (F : SimpleGraph (NR r)) (a : Choice F)
    (s : Finset F.ConnectedComponent) (c : F.ConnectedComponent) (hc : c ∉ s)
    {u v : V} (h : (Part F a s).Adj u v) :
    Inside F c u ↔ Inside F c v := by
  rcases (p4Q2PZ37AXC_partial_adj F a s u v).1 h with hb | ⟨d, hd, he⟩
  · exact p4Q2PZ37AXC_base_preserves F c hb
  · have hn : d ≠ c := fun hdc => hc (hdc ▸ hd)
    have h1 := p4Q2PZ37AXC_inside_root F c
    have h2 : ¬ Inside F c (End a d) :=
      fun hmem => hn ((p4Q2PZ37AXC_inside_endpoint a c d).1 hmem)
    rw [SimpleGraph.edge_adj] at he
    rcases he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact iff_of_false h1 h2
    · exact iff_of_false h2 h1

theorem p4Q2PZ37AXC_reachable_preserves {r : V} (F : SimpleGraph (NR r))
    (a : Choice F) (s : Finset F.ConnectedComponent) (c : F.ConnectedComponent)
    (hc : c ∉ s) {u v : V} (h : (Part F a s).Reachable u v) :
    Inside F c u ↔ Inside F c v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Iff.rfl
  | tail _ hstep ih => exact ih.trans (p4Q2PZ37AXC_partial_preserves F a s c hc hstep)

theorem p4Q2PZ37AXC_unjoined {r : V} (F : SimpleGraph (NR r)) (a : Choice F)
    (s : Finset F.ConnectedComponent) (c : F.ConnectedComponent) (hc : c ∉ s) :
    ¬ (Part F a s).Reachable r (End a c) := by
  intro h
  have he := p4Q2PZ37AXC_reachable_preserves F a s c hc h
  exact p4Q2PZ37AXC_inside_root F c
    (he.2 ((p4Q2PZ37AXC_inside_endpoint a c c).2 rfl))

theorem p4Q2PZ37AXC_partial_acyclic {r : V} (F : SimpleGraph (NR r))
    (a : Choice F) (s : Finset F.ConnectedComponent) (hF : F.IsAcyclic) :
    (Part F a s).IsAcyclic := by
  induction s using Finset.induction_on with
  | empty =>
    rw [p4Q2PZ37AXC_partial_empty]
    exact p4Q2PZ37AXC_base_acyclic F hF
  | insert c s hc ih =>
    rw [p4Q2PZ37AXC_partial_insert]
    exact SimpleGraph.IsAcyclic.sup_edge_of_not_reachable
      (p4Q2PZ37AXC_unjoined F a s c hc) ih

theorem p4Q2PZ37AXC_full_base_le {r : V} [Fintype V] (F : SimpleGraph (NR r)) (a : Choice F) :
    Base F ≤ Full F a := by
  exact le_sup_left

theorem p4Q2PZ37AXC_full_root_adj {r : V} [Fintype V] (F : SimpleGraph (NR r))
    (a : Choice F) (v : V) :
    (Full F a).Adj r v ↔ ∃ c : F.ConnectedComponent, End a c = v := by
  change (Part F a Finset.univ).Adj r v ↔ _
  rw [p4Q2PZ37AXC_partial_adj]
  constructor
  · rintro (hb | ⟨c, _, hc⟩)
    · exact (p4Q2PZ37AXC_base_no_root F v hb).elim
    · rw [SimpleGraph.edge_adj] at hc
      rcases hc.1 with ⟨_, he⟩ | ⟨he, _⟩
      · exact ⟨c, he.symm⟩
      · exact (p4Q2PZ37AXC_endpoint_ne a c he.symm).elim
  · rintro ⟨c, rfl⟩
    right
    refine ⟨c, Finset.mem_univ _, ?_⟩
    exact (SimpleGraph.edge_adj _ _ _ _).2
      ⟨Or.inl ⟨rfl, rfl⟩, (p4Q2PZ37AXC_endpoint_ne a c).symm⟩

theorem p4Q2PZ37AXC_full_nonroot_adj {r : V} [Fintype V] (F : SimpleGraph (NR r))
    (a : Choice F) (u v : NR r) :
    (Full F a).Adj u.1 v.1 ↔ F.Adj u v := by
  change (Part F a Finset.univ).Adj u.1 v.1 ↔ _
  rw [p4Q2PZ37AXC_partial_adj]
  constructor
  · rintro (hb | ⟨c, _, hc⟩)
    · exact (p4Q2PZ37AXC_base_nonroot F u v).1 hb
    · rw [SimpleGraph.edge_adj] at hc
      rcases hc.1 with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact (u.2 hu).elim
      · exact (v.2 hv).elim
  · intro h
    exact Or.inl ((p4Q2PZ37AXC_base_nonroot F u v).2 h)

theorem p4Q2PZ37AXC_full_deleted {r : V} [Fintype V] (F : SimpleGraph (NR r))
    (a : Choice F) : Del (Full F a) r = F := by
  ext u v
  exact p4Q2PZ37AXC_full_nonroot_adj F a u v

theorem p4Q2PZ37AXC_full_connected {r : V} [Fintype V] (F : SimpleGraph (NR r))
    (a : Choice F) : (Full F a).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (Full F a)).2
  refine ⟨r, ?_⟩
  intro v
  by_cases hv : v = r
  · subst v
    exact SimpleGraph.Reachable.rfl
  · let x : NR r := ⟨v, hv⟩
    let c := F.connectedComponentMk x
    have hc : F.connectedComponentMk (a c).1 = c := (a c).2
    have hreach : F.Reachable (a c).1 x := SimpleGraph.ConnectedComponent.exact hc
    have hb := hreach.map (SimpleGraph.Embedding.map (Emb r) F).toHom
    have hroot : (Full F a).Adj r (End a c) :=
      (p4Q2PZ37AXC_full_root_adj F a _).2 ⟨c, rfl⟩
    exact hroot.reachable.trans (hb.mono (p4Q2PZ37AXC_full_base_le F a))

theorem p4Q2PZ37AXC_full_tree {r : V} [Fintype V] (F : SimpleGraph (NR r))
    (a : Choice F) (hF : F.IsAcyclic) : (Full F a).IsTree := by
  exact ⟨p4Q2PZ37AXC_full_connected F a,
    p4Q2PZ37AXC_partial_acyclic F a Finset.univ hF⟩

theorem p4Q2PZ37AXC_endpoint_injective {r : V} {F : SimpleGraph (NR r)}
    (a : Choice F) : Function.Injective (End a) := by
  intro c d h
  have hc := (p4Q2PZ37AXC_inside_endpoint a c c).2 rfl
  rw [h] at hc
  exact ((p4Q2PZ37AXC_inside_endpoint a c d).1 hc).symm

theorem p4Q2PZ37AXC_choice_unique {r : V} [Fintype V] (F : SimpleGraph (NR r))
    (a b : Choice F) (h : Full F a = Full F b) : a = b := by
  funext c
  have ha := (p4Q2PZ37AXC_full_root_adj F a (End a c)).2 ⟨c, rfl⟩
  rw [h] at ha
  obtain ⟨d, hd⟩ := (p4Q2PZ37AXC_full_root_adj F b (End a c)).1 ha
  have hc := (p4Q2PZ37AXC_inside_endpoint a c c).2 rfl
  rw [← hd] at hc
  have he : d = c := (p4Q2PZ37AXC_inside_endpoint b c d).1 hc
  subst d
  exact Subtype.ext (Subtype.ext hd.symm)

def p4Q2PZ37AXC_extractChoice (T : SimpleGraph V) (r : V) (ht : T.IsTree) :
    Choice (Del T r) :=
  fun c => ⟨p4Q2PZ37AXB_childVertex T r (p4Q2PZ37AXB_componentRoot T r ht c),
    p4Q2PZ37AXB_root_component T r ht c⟩
local notation "Extract" => p4Q2PZ37AXC_extractChoice

theorem p4Q2PZ37AXC_extract_root_iff (T : SimpleGraph V) (r : V) (ht : T.IsTree)
    (v : V) : T.Adj r v ↔ ∃ c : (Del T r).ConnectedComponent,
      End (Extract T r ht) c = v := by
  constructor
  · intro h
    let u : p4Q2PZ37AXB_Neighbor T r := ⟨v, h⟩
    let c := p4Q2PZ37AXB_childComponent T r u
    have he := (p4Q2PZ37AXB_childEquiv T r ht).symm_apply_apply u
    exact ⟨c, congrArg Subtype.val he⟩
  · rintro ⟨c, rfl⟩
    exact (p4Q2PZ37AXB_componentRoot T r ht c).2

theorem p4Q2PZ37AXC_reconstruct_original [Fintype V] (T : SimpleGraph V) (r : V)
    (ht : T.IsTree) : Full (Del T r) (Extract T r ht) = T := by
  ext u v
  by_cases hu : u = r
  · subst u
    exact (p4Q2PZ37AXC_full_root_adj _ _ v).trans
      (p4Q2PZ37AXC_extract_root_iff T r ht v).symm
  · by_cases hv : v = r
    · subst v
      rw [SimpleGraph.adj_comm (G := Full (Del T r) (Extract T r ht)),
        SimpleGraph.adj_comm (G := T)]
      exact (p4Q2PZ37AXC_full_root_adj _ _ u).trans
        (p4Q2PZ37AXC_extract_root_iff T r ht u).symm
    · exact (p4Q2PZ37AXC_full_nonroot_adj _ _ ⟨u, hu⟩ ⟨v, hv⟩).trans
        (p4Q2PZ37AXB_deleted_adj T r ⟨u, hu⟩ ⟨v, hv⟩)

theorem p4Q2PZ37AXC_full_le {r : V} [Fintype V] (F : SimpleGraph (NR r))
    (a : Choice F) (H : SimpleGraph V)
    (hinner : ∀ u v : NR r, F.Adj u v → H.Adj u.1 v.1)
    (hroot : ∀ c, H.Adj r (End a c)) : Full F a ≤ H := by
  intro u v huv
  by_cases hu : u = r
  · subst u
    obtain ⟨c, hc⟩ := (p4Q2PZ37AXC_full_root_adj F a v).1 huv
    exact hc ▸ hroot c
  · by_cases hv : v = r
    · subst v
      obtain ⟨c, hc⟩ := (p4Q2PZ37AXC_full_root_adj F a u).1 huv.symm
      exact (hc ▸ hroot c).symm
    · exact hinner ⟨u, hu⟩ ⟨v, hv⟩
        ((p4Q2PZ37AXC_full_nonroot_adj F a ⟨u, hu⟩ ⟨v, hv⟩).1 huv)

end Assembly

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "OE" => p4Q2PZ37AWY_orderedEdges
local notation "TE" => p4Q2PZ37AWY_treeEdges
local notation "Graph" => p4Q2PZ37AWY_graph
variable {n k : ℕ}

theorem p4Q2PZ37AXC_genuine_reconstruction [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (r : Fin k)
    (F : SimpleGraph (p4Q2PZ37AXB_Nonroot r))
    (a : p4Q2PZ37AXC_Choice F) (hF : F.IsAcyclic)
    (hi : ∀ u v : p4Q2PZ37AXB_Nonroot r,
      F.Adj u v → Incompat (gamma u.1) (gamma v.1))
    (hr : ∀ c, Incompat (gamma r) (gamma (p4Q2PZ37AXC_endpoint a c))) :
    OE (p4Q2PZ37AXC_full F a) ∈ TE (Graph gamma) := by
  have hle : p4Q2PZ37AXC_full F a ≤ Graph gamma := by
    apply p4Q2PZ37AXC_full_le F a (Graph gamma)
    · intro u v h
      exact (p4Q2PZ37AWY_graph_adj gamma u.1 v.1).2
        ⟨fun e => h.ne (Subtype.ext e), hi u v h⟩
    · intro c
      exact (p4Q2PZ37AWY_graph_adj gamma r (p4Q2PZ37AXC_endpoint a c)).2
        ⟨(p4Q2PZ37AXC_endpoint_ne a c).symm, hr c⟩
  apply (p4Q2PZ37AWY_tree_mem (Graph gamma) _).2
  refine ⟨p4Q2PZ37AWY_ordered_mono _ _ hle, ?_⟩
  rw [p4Q2PZ37AWY_edgeGraph_ordered]
  exact p4Q2PZ37AXC_full_tree F a hF

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_Choice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_base
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_inside
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_partial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_full
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_endpoint_ne
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_inside_nonroot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_inside_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_inside_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_base_no_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_base_nonroot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_base_deleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_base_acyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_partial_empty
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_partial_insert
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_partial_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_base_preserves
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_partial_preserves
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_reachable_preserves
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_unjoined
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_partial_acyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_full_base_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_full_root_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_full_nonroot_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_full_deleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_full_connected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_full_tree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_endpoint_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_choice_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_extractChoice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_extract_root_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_reconstruct_original
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_full_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXC_genuine_reconstruction
