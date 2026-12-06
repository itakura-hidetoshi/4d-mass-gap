import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedTreeSizeProfileV5_PZ37AXF
import Mathlib.Tactic

/-! A fixed positive ordered size profile and an actual vertex coordinate
equivalence specify disjoint blocks. Reconstruct an acyclic graph from
genuine AWY codes, recover its true connected components and the root
frames, and prove the inverse on each graph and each code. Coordinates
are retained as decorations. No quotient by equal sizes or labels.
The global normalization of all ordered rooted forests remains open. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "TopG" => p4Q2PZ37AXE_ambient
local notation "Code" => p4Q2PZ37AXD_Code
local notation "OE" => p4Q2PZ37AWY_orderedEdges
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "TG" => p4Q2PZ37AXF_TreeGraph

section Fibers
variable {V I : Type}
def p4Q2PZ37AXG_fiberGraph (G : SimpleGraph V) (f : V → I) (i : I) :
    SimpleGraph {v : V // f v = i} :=
  G.comap Subtype.val
local notation "FG" => p4Q2PZ37AXG_fiberGraph

theorem p4Q2PZ37AXG_liftWalk (G : SimpleGraph V) (f : V → I)
    (h : ∀ {u v : V}, G.Adj u v → f u = f v) (i : I) {u v : V}
    (p : G.Walk u v) (hu : f u = i) (hv : f v = i) :
    ∃ q : (FG G f i).Walk ⟨u,hu⟩ ⟨v,hv⟩,
      q.map (SimpleGraph.Hom.comap (Subtype.val : {v : V // f v = i} → V) G) = p := by
  revert hu hv
  induction p with
  | nil =>
    intro hu hv
    exact ⟨SimpleGraph.Walk.nil,rfl⟩
  | @cons u w v h' p ih =>
    intro hu hv
    have hw : f w = i := (h h').symm.trans hu
    obtain ⟨q,hq⟩ := ih hw hv
    refine ⟨SimpleGraph.Walk.cons (show (FG G f i).Adj ⟨u,hu⟩ ⟨w,hw⟩ from h') q, ?_⟩
    change SimpleGraph.Walk.cons h'
      (q.map (SimpleGraph.Hom.comap (Subtype.val : {v : V // f v = i} → V) G)) =
      SimpleGraph.Walk.cons h' p
    exact congrArg (fun t : G.Walk w v => SimpleGraph.Walk.cons h' t) hq

theorem p4Q2PZ37AXG_acyclic_of_fibers (G : SimpleGraph V) (f : V → I)
    (h : ∀ {u v : V}, G.Adj u v → f u = f v)
    (hf : ∀ i, (FG G f i).IsAcyclic) : G.IsAcyclic := by
  intro v p hp
  obtain ⟨q,hq⟩ := p4Q2PZ37AXG_liftWalk G f h (f v) p rfl rfl
  apply hf (f v) q
  apply (SimpleGraph.Walk.map_isCycle_iff_of_injective
    (f := SimpleGraph.Hom.comap (Subtype.val : {w : V // f w = f v} → V) G)
    Subtype.val_injective).mp
  rw [hq]
  exact hp

theorem p4Q2PZ37AXG_reachable_fiber (G : SimpleGraph V) (f : V → I)
    (h : ∀ {u v : V}, G.Adj u v → f u = f v) {u v : V}
    (hr : G.Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons h' _ ih => exact (h h').trans ih

end Fibers

section Blocks
variable {I : Type} {B : I → Type}

def p4Q2PZ37AXG_blocks (T : ∀ i, SimpleGraph (B i)) : SimpleGraph (Σ i, B i) where
  Adj u v := ∃ h : u.1 = v.1, (T v.1).Adj (h ▸ u.2) v.2
  symm := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨h,hxy⟩
    change i = j at h
    subst j
    exact ⟨rfl,hxy.symm⟩
  loopless := ⟨by
    rintro ⟨i,x⟩ ⟨h,hx⟩
    exact (T i).loopless.irrefl x hx⟩
local notation "BG" => p4Q2PZ37AXG_blocks

theorem p4Q2PZ37AXG_blocks_same (T : ∀ i, SimpleGraph (B i))
    (i : I) (x y : B i) :
    (BG T).Adj (⟨i,x⟩ : Σ i, B i) ⟨i,y⟩ ↔ (T i).Adj x y := by
  constructor
  · rintro ⟨h,hxy⟩
    exact hxy
  · intro h
    exact ⟨rfl,h⟩

theorem p4Q2PZ37AXG_blocks_index (T : ∀ i, SimpleGraph (B i))
    {u v : Σ i, B i} (h : (BG T).Adj u v) : u.1 = v.1 := by
  obtain ⟨h',_⟩ := h
  exact h'

def p4Q2PZ37AXG_fiberEquiv (i : I) : B i ≃ {v : (Σ i, B i) // v.1 = i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun v := v.2 ▸ v.1.2
  left_inv x := rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,h⟩
    change j = i at h
    subst j
    rfl

def p4Q2PZ37AXG_fiberIso (T : ∀ i, SimpleGraph (B i)) (i : I) :
    T i ≃g p4Q2PZ37AXG_fiberGraph (BG T) Sigma.fst i where
  toEquiv := p4Q2PZ37AXG_fiberEquiv i
  map_rel_iff' := by
    intro x y
    exact p4Q2PZ37AXG_blocks_same T i x y

def p4Q2PZ37AXG_blockHom (T : ∀ i, SimpleGraph (B i)) (i : I) :
    T i →g BG T where
  toFun := Sigma.mk i
  map_rel' := fun h => ⟨rfl,h⟩

theorem p4Q2PZ37AXG_blocks_acyclic (T : ∀ i, SimpleGraph (B i))
    (hT : ∀ i, (T i).IsAcyclic) : (BG T).IsAcyclic := by
  apply p4Q2PZ37AXG_acyclic_of_fibers (BG T) Sigma.fst (fun h => p4Q2PZ37AXG_blocks_index T h)
  intro i
  exact (p4Q2PZ37AXG_fiberIso T i).isAcyclic_iff.mp (hT i)

theorem p4Q2PZ37AXG_blocks_reachable (T : ∀ i, SimpleGraph (B i))
    (hT : ∀ i, (T i).Connected) (u v : Σ i, B i) :
    (BG T).Reachable u v ↔ u.1 = v.1 := by
  constructor
  · exact p4Q2PZ37AXG_reachable_fiber (BG T) Sigma.fst (fun h => p4Q2PZ37AXG_blocks_index T h)
  · rcases u with ⟨i,x⟩
    rcases v with ⟨j,y⟩
    intro h
    change i = j at h
    subst j
    exact ((hT i) x y).map (p4Q2PZ37AXG_blockHom T i)

end Blocks

section Profile
variable {V : Type} {d : ℕ} (s : Fin d → ℕ)

abbrev p4Q2PZ37AXG_Vertices (s : Fin d → ℕ) := Σ i : Fin d, Fin (s i+1)
local notation "PV" => p4Q2PZ37AXG_Vertices

abbrev p4Q2PZ37AXG_ChildCodes (s : Fin d → ℕ) := ∀ i : Fin d, Code (TopG (s i+1))
local notation "CCodes" => p4Q2PZ37AXG_ChildCodes

abbrev p4Q2PZ37AXG_ProfileForest (s : Fin d → ℕ) (e : PV s ≃ V) :=
  {F : SimpleGraph V // F.IsAcyclic ∧
    ∀ x y : PV s, F.Reachable (e x) (e y) ↔ x.1 = y.1}
local notation "PF" => p4Q2PZ37AXG_ProfileForest

def p4Q2PZ37AXG_childGraph (E : CCodes s) (i : Fin d) :
    SimpleGraph (Fin (s i+1)) := EG (E i).1
local notation "CG" => p4Q2PZ37AXG_childGraph

theorem p4Q2PZ37AXG_child_tree (E : CCodes s) (i : Fin d) :
    (CG s E i).IsTree := by
  exact ((p4Q2PZ37AWY_tree_mem (TopG (s i+1)) _).1 (E i).2).2

def p4Q2PZ37AXG_rebuild (e : PV s ≃ V) (E : CCodes s) : PF s e := by
  let T := CG s E
  let B := p4Q2PZ37AXG_blocks T
  let F := B.comap e.symm.toEmbedding
  let iso : F ≃g B := SimpleGraph.Iso.comap e.symm B
  refine ⟨F, ?_, ?_⟩
  · exact iso.isAcyclic_iff.mpr
      (p4Q2PZ37AXG_blocks_acyclic T (fun i => (p4Q2PZ37AXG_child_tree s E i).isAcyclic))
  · intro x y
    have h : B.Reachable (iso (e x)) (iso (e y)) ↔ F.Reachable (e x) (e y) :=
      SimpleGraph.Iso.reachable_iff (φ := iso)
    have hx : iso (e x) = x := e.symm_apply_apply x
    have hy : iso (e y) = y := e.symm_apply_apply y
    rw [hx,hy] at h
    exact h.symm.trans (p4Q2PZ37AXG_blocks_reachable T (fun i => (p4Q2PZ37AXG_child_tree s E i).connected) x y)
local notation "Rebuild" => p4Q2PZ37AXG_rebuild

theorem p4Q2PZ37AXG_rebuild_same (e : PV s ≃ V) (E : CCodes s) (i : Fin d)
    (x y : Fin (s i+1)) :
    (Rebuild s e E).1.Adj (e ⟨i,x⟩) (e ⟨i,y⟩) ↔ (CG s E i).Adj x y := by
  change (p4Q2PZ37AXG_blocks (CG s E)).Adj (e.symm (e ⟨i,x⟩)) (e.symm (e ⟨i,y⟩)) ↔ _
  simp only [Equiv.symm_apply_apply]
  exact p4Q2PZ37AXG_blocks_same (B := fun j : Fin d => Fin (s j+1)) (CG s E) i x y

def p4Q2PZ37AXG_component (e : PV s ≃ V) (F : PF s e) (i : Fin d) :
    F.1.ConnectedComponent :=
  F.1.connectedComponentMk (e ⟨i,0⟩)
local notation "Comp" => p4Q2PZ37AXG_component

theorem p4Q2PZ37AXG_component_mem (e : PV s ≃ V) (F : PF s e)
    (x : PV s) (i : Fin d) :
    F.1.connectedComponentMk (e x) = Comp s e F i ↔ x.1 = i := by
  change F.1.connectedComponentMk (e x) = F.1.connectedComponentMk (e ⟨i,0⟩) ↔ x.1 = i
  exact SimpleGraph.ConnectedComponent.eq.trans (F.2.2 x ⟨i,0⟩)

def p4Q2PZ37AXG_componentOrder (e : PV s ≃ V) (F : PF s e) :
    Fin d ≃ F.1.ConnectedComponent :=
  Equiv.ofBijective (Comp s e F) ⟨by
    intro i j h
    exact (p4Q2PZ37AXG_component_mem s e F ⟨i,0⟩ j).mp h, by
    intro c
    obtain ⟨v,hv⟩ := c.exists_rep
    let x := e.symm v
    refine ⟨x.1, ?_⟩
    have h : F.1.connectedComponentMk (e x) = Comp s e F x.1 :=
      (p4Q2PZ37AXG_component_mem s e F x x.1).mpr rfl
    have hx : e x = v := e.apply_symm_apply v
    change F.1.connectedComponentMk v = c at hv
    rw [hx] at h
    exact h.symm.trans hv⟩

def p4Q2PZ37AXG_componentFrame (e : PV s ≃ V) (F : PF s e) (i : Fin d) :
    Fin (s i+1) ≃ Comp s e F i :=
  Equiv.ofBijective
    (fun j => ⟨e ⟨i,j⟩, (p4Q2PZ37AXG_component_mem s e F ⟨i,j⟩ i).mpr rfl⟩)
    ⟨by
      intro j k h
      have hh : (⟨i,j⟩ : PV s) = ⟨i,k⟩ := e.injective (congrArg Subtype.val h)
      exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2, by
      intro v
      obtain ⟨⟨j,x⟩,hx⟩ := e.surjective v.1
      have hm : F.1.connectedComponentMk (e ⟨j,x⟩) = Comp s e F i :=
        (congrArg F.1.connectedComponentMk hx).trans v.2
      have hji := (p4Q2PZ37AXG_component_mem s e F ⟨j,x⟩ i).mp hm
      change j = i at hji
      subst j
      exact ⟨x,Subtype.ext hx⟩⟩
local notation "CF" => p4Q2PZ37AXG_componentFrame

def p4Q2PZ37AXG_componentRootFrame (e : PV s ≃ V) (F : PF s e) (i : Fin d) :
    p4Q2PZ37AXF_Frame (s i) (CF s e F i 0) :=
  ⟨CF s e F i,rfl⟩

theorem p4Q2PZ37AXG_component_size (e : PV s ≃ V) (F : PF s e) (i : Fin d) :
    Nat.card (Comp s e F i) = s i+1 := by
  rw [← Nat.card_congr (CF s e F i), Nat.card_fin]

def p4Q2PZ37AXG_extract (e : PV s ≃ V) (F : PF s e) : CCodes s :=
  fun i => p4Q2PZ37AXF_treeCode (CF s e F i)
    (⟨(Comp s e F i).toSimpleGraph,
      F.2.1.isTree_connectedComponent (Comp s e F i)⟩ : TG (Comp s e F i))
local notation "Extract" => p4Q2PZ37AXG_extract

theorem p4Q2PZ37AXG_extract_same (e : PV s ≃ V) (F : PF s e) (i : Fin d)
    (x y : Fin (s i+1)) :
    (CG s (Extract s e F) i).Adj x y ↔ F.1.Adj (e ⟨i,x⟩) (e ⟨i,y⟩) := by
  unfold p4Q2PZ37AXG_childGraph p4Q2PZ37AXG_extract
  rw [p4Q2PZ37AXF_treeCode_graph]
  rfl

theorem p4Q2PZ37AXG_rebuild_extract (e : PV s ≃ V) (F : PF s e) :
    Rebuild s e (Extract s e F) = F := by
  apply Subtype.ext
  ext u v
  obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective u
  obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective v
  by_cases h : i = j
  · subst j
    exact (p4Q2PZ37AXG_rebuild_same s e (Extract s e F) i x y).trans (p4Q2PZ37AXG_extract_same s e F i x y)
  · constructor
    · intro ha
      exact False.elim (h (((Rebuild s e (Extract s e F)).2.2 ⟨i,x⟩ ⟨j,y⟩).mp ha.reachable))
    · intro ha
      exact False.elim (h ((F.2.2 ⟨i,x⟩ ⟨j,y⟩).mp ha.reachable))

theorem p4Q2PZ37AXG_extract_rebuild (e : PV s ≃ V) (E : CCodes s) :
    Extract s e (Rebuild s e E) = E := by
  funext i
  apply Subtype.ext
  have h : CG s (Extract s e (Rebuild s e E)) i = CG s E i := by
    ext x y
    exact (p4Q2PZ37AXG_extract_same s e (Rebuild s e E) i x y).trans (p4Q2PZ37AXG_rebuild_same s e E i x y)
  have code_eq (D : Code (TopG (s i+1))) : OE (EG D.1) = D.1 := by
    apply p4Q2PZ37AWY_ordered_edgeGraph
    intro a ha
    exact ((p4Q2PZ37AWY_ordered_mem (TopG (s i+1)) a).1
      (((p4Q2PZ37AWY_tree_mem (TopG (s i+1)) _).1 D.2).1 ha)).1
  change (Extract s e (Rebuild s e E) i).1 = (E i).1
  calc
    _ = OE (EG (Extract s e (Rebuild s e E) i).1) :=
      (code_eq (Extract s e (Rebuild s e E) i)).symm
    _ = OE (EG (E i).1) := congrArg OE h
    _ = _ := code_eq (E i)

def p4Q2PZ37AXG_profileEquiv (e : PV s ≃ V) : PF s e ≃ CCodes s where
  toFun := Extract s e
  invFun := Rebuild s e
  left_inv := p4Q2PZ37AXG_rebuild_extract s e
  right_inv := p4Q2PZ37AXG_extract_rebuild s e

abbrev p4Q2PZ37AXG_Decorated (s : Fin d → ℕ) (V : Type) := Σ e : PV s ≃ V, PF s e
local notation "Decorated" => p4Q2PZ37AXG_Decorated

def p4Q2PZ37AXG_decoratedEquiv : Decorated s V ≃ ((PV s ≃ V) × CCodes s) where
  toFun z := (z.1,Extract s z.1 z.2)
  invFun z := ⟨z.1,Rebuild s z.1 z.2⟩
  left_inv := by
    rintro ⟨e,F⟩
    exact congrArg (fun G : PF s e => (⟨e,G⟩ : Decorated s V)) (p4Q2PZ37AXG_rebuild_extract s e F)
  right_inv := by
    rintro ⟨e,E⟩
    exact Prod.ext rfl (p4Q2PZ37AXG_extract_rebuild s e E)

theorem p4Q2PZ37AXG_vertex_card :
    Fintype.card (PV s) = ∑ i : Fin d, (s i+1) := by
  change Fintype.card (Σ i : Fin d, Fin (s i+1)) = _
  simp

theorem p4Q2PZ37AXG_coordinate_count [Fintype V] (e : PV s ≃ V) :
    Fintype.card (PV s ≃ V) = Nat.factorial (∑ i : Fin d, (s i+1)) := by
  rw [Fintype.card_equiv e, p4Q2PZ37AXG_vertex_card]

end Profile

section ActualForest
variable {d k : ℕ} (s : Fin d → ℕ) (r : Fin k)
local notation "PV" => p4Q2PZ37AXG_Vertices
local notation "PF" => p4Q2PZ37AXG_ProfileForest
local notation "Comp" => p4Q2PZ37AXG_component
local notation "CF" => p4Q2PZ37AXG_componentFrame
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "Data" => p4Q2PZ37AXD_Data
local notation "Forest" => p4Q2PZ37AXD_Forest

def p4Q2PZ37AXG_actualForest (e : PV s ≃ NR r) (F : PF s e) :
    Forest (TopG k) r := by
  refine ⟨F.1,F.2.1,?_⟩
  intro u v h
  apply (p4Q2PZ37AXB_deleted_adj (TopG k) r u v).mpr
  change u.1 ≠ v.1
  exact fun he => h.ne (Subtype.ext he)

def p4Q2PZ37AXG_actualData (e : PV s ≃ NR r) (F : PF s e) :
    Data (TopG k) r := by
  let forest := p4Q2PZ37AXG_actualForest s r e F
  refine ⟨forest,?_⟩
  intro c
  change F.1.ConnectedComponent at c
  let o := p4Q2PZ37AXG_componentOrder s e F
  let i := o.symm c
  have hc : Comp s e F i = c := o.apply_symm_apply c
  let a : c := ⟨e ⟨i,0⟩, by
    change F.1.connectedComponentMk (e ⟨i,0⟩) = c
    exact hc⟩
  refine ⟨a,?_⟩
  change r ≠ a.1.1
  exact a.1.2.symm

theorem p4Q2PZ37AXG_actualData_graph (e : PV s ≃ NR r) (F : PF s e) :
    (p4Q2PZ37AXG_actualData s r e F).1.1 = F.1 := by
  rfl

theorem p4Q2PZ37AXG_actualData_root (e : PV s ≃ NR r) (F : PF s e) (i : Fin d) :
    ((p4Q2PZ37AXG_actualData s r e F).2 (Comp s e F i)).1.1 = e ⟨i,0⟩ := by
  change e ⟨(p4Q2PZ37AXG_componentOrder s e F).symm (Comp s e F i),0⟩ = e ⟨i,0⟩
  exact congrArg (fun j : Fin d => e ⟨j,0⟩)
    ((p4Q2PZ37AXG_componentOrder s e F).symm_apply_apply i)

end ActualForest
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_fiberGraph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_liftWalk
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_acyclic_of_fibers
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_reachable_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_blocks
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_blocks_same
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_blocks_index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_fiberEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_fiberIso
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_blockHom
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_blocks_acyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_blocks_reachable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_Vertices
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_ChildCodes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_ProfileForest
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_childGraph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_child_tree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_rebuild
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_rebuild_same
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_component
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_component_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_componentOrder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_componentFrame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_componentRootFrame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_component_size
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_extract_same
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_rebuild_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_extract_rebuild
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_profileEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_Decorated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_decoratedEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_vertex_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_coordinate_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_actualForest
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_actualData
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_actualData_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXG_actualData_root
