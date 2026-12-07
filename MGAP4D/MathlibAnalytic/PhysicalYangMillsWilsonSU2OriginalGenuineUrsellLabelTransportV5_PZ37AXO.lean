import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineDecoratedPartitionSumV5_PZ37AXN
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! Exact transport of AXN local connected edge sums to the original
AWY Ursell coefficients. Increasing finite enumeration of each block
preserves ordered edge orientation, original labels, edge multiplicity
and connectivity. Blocks are nonempty; the outer partition may be empty.
No exponential or partition-log identity is asserted here. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

variable {k : ℕ}
local notation "V" => Fin k
local notation "ET" => (V × V)
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "OE" => p4Q2PZ37AWY_orderedEdges
local notation "CE" => p4Q2PZ37AWY_connectedEdges
local notation "Local" => p4Q2PZ37AXN_Local
local notation "Part" => p4Q2PZ37AXN_Partition
local notation "Graph" => p4Q2PZ37AWY_graph

def p4Q2PZ37AXO_order (B : Finset V) : Fin B.card ≃o B :=
  B.orderIsoOfFin rfl
local notation "Ord" => p4Q2PZ37AXO_order

def p4Q2PZ37AXO_vertex (B : Finset V) (i : Fin B.card) : V :=
  (Ord B i).1
local notation "Vertex" => p4Q2PZ37AXO_vertex

theorem p4Q2PZ37AXO_vertex_mem (B : Finset V) (i : Fin B.card) :
    Vertex B i ∈ B := by
  exact (Ord B i).2

theorem p4Q2PZ37AXO_vertex_injective (B : Finset V) :
    Function.Injective (Vertex B) := by
  exact Subtype.val_injective.comp (Ord B).injective

theorem p4Q2PZ37AXO_vertex_lt (B : Finset V) (i j : Fin B.card) :
    Vertex B i < Vertex B j ↔ i < j := by
  change Ord B i < Ord B j ↔ i < j
  exact (Ord B).lt_iff_lt

theorem p4Q2PZ37AXO_vertex_inv (B : Finset V) (u : V) (hu : u ∈ B) :
    Vertex B ((Ord B).symm ⟨u,hu⟩) = u := by
  exact congrArg Subtype.val ((Ord B).apply_symm_apply ⟨u,hu⟩)

theorem p4Q2PZ37AXO_inverse_vertex (B : Finset V) (i : Fin B.card) :
    (Ord B).symm ⟨Vertex B i,p4Q2PZ37AXO_vertex_mem B i⟩ = i := by
  exact (Ord B).symm_apply_apply i

def p4Q2PZ37AXO_pair (B : Finset V) :
    (Fin B.card × Fin B.card) ↪ ET where
  toFun e := (Vertex B e.1,Vertex B e.2)
  inj' := by
    intro e f h
    exact Prod.ext (p4Q2PZ37AXO_vertex_injective B (congrArg Prod.fst h))
      (p4Q2PZ37AXO_vertex_injective B (congrArg Prod.snd h))
local notation "Pair" => p4Q2PZ37AXO_pair

def p4Q2PZ37AXO_restrict (H : SimpleGraph V) (B : Finset V) :
    SimpleGraph (Fin B.card) :=
  H.comap (Vertex B)
local notation "Restrict" => p4Q2PZ37AXO_restrict

def p4Q2PZ37AXO_push (B : Finset V) (R : Finset (Fin B.card × Fin B.card)) :
    Finset ET := R.map (Pair B)
local notation "Push" => p4Q2PZ37AXO_push

def p4Q2PZ37AXO_pull (B : Finset V) (D : Finset ET) :
    Finset (Fin B.card × Fin B.card) :=
  Finset.univ.filter (fun e => Pair B e ∈ D)
local notation "Pull" => p4Q2PZ37AXO_pull

theorem p4Q2PZ37AXO_mem_pull (B : Finset V) (D : Finset ET)
    (e : Fin B.card × Fin B.card) : e ∈ Pull B D ↔ Pair B e ∈ D := by
  simp [p4Q2PZ37AXO_pull]

theorem p4Q2PZ37AXO_pull_push (B : Finset V)
    (R : Finset (Fin B.card × Fin B.card)) : Pull B (Push B R) = R := by
  ext e
  rw [p4Q2PZ37AXO_mem_pull]
  change Pair B e ∈ R.map (Pair B) ↔ e ∈ R
  simp

theorem p4Q2PZ37AXO_push_pull (B : Finset V) (D : Finset ET)
    (hD : ∀ e ∈ D, e.1 ∈ B ∧ e.2 ∈ B) : Push B (Pull B D) = D := by
  ext e
  change e ∈ (Pull B D).map (Pair B) ↔ e ∈ D
  constructor
  · intro he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp he
    exact (p4Q2PZ37AXO_mem_pull B D q).1 hq
  · intro he
    obtain ⟨h₁,h₂⟩ := hD e he
    let q : Fin B.card × Fin B.card :=
      ((Ord B).symm ⟨e.1,h₁⟩,(Ord B).symm ⟨e.2,h₂⟩)
    have hq : Pair B q = e := by
      apply Prod.ext
      · exact p4Q2PZ37AXO_vertex_inv B e.1 h₁
      · exact p4Q2PZ37AXO_vertex_inv B e.2 h₂
    refine Finset.mem_map.mpr ⟨q,(p4Q2PZ37AXO_mem_pull B D q).2 ?_,hq⟩
    rw [hq]
    exact he

theorem p4Q2PZ37AXO_push_card (B : Finset V)
    (R : Finset (Fin B.card × Fin B.card)) : (Push B R).card = R.card := by
  exact Finset.card_map (Pair B)

theorem p4Q2PZ37AXO_ordered_transport (H : SimpleGraph V) (B : Finset V)
    (e : Fin B.card × Fin B.card) :
    e ∈ OE (Restrict H B) ↔ Pair B e ∈ OE H := by
  rw [p4Q2PZ37AWY_ordered_mem,p4Q2PZ37AWY_ordered_mem]
  change (e.1 < e.2 ∧ H.Adj (Vertex B e.1) (Vertex B e.2)) ↔
    (Vertex B e.1 < Vertex B e.2 ∧ H.Adj (Vertex B e.1) (Vertex B e.2))
  rw [p4Q2PZ37AXO_vertex_lt]

theorem p4Q2PZ37AXO_pull_adj (B : Finset V) (D : Finset ET)
    (i j : Fin B.card) :
    (EG (Pull B D)).Adj i j ↔ (EG D).Adj (Vertex B i) (Vertex B j) := by
  change (i ≠ j ∧ ((i,j) ∈ Pull B D ∨ (j,i) ∈ Pull B D)) ↔
    (Vertex B i ≠ Vertex B j ∧ ((Vertex B i,Vertex B j) ∈ D ∨ (Vertex B j,Vertex B i) ∈ D))
  rw [p4Q2PZ37AXO_mem_pull,p4Q2PZ37AXO_mem_pull]
  change (i ≠ j ∧ ((Vertex B i,Vertex B j) ∈ D ∨ (Vertex B j,Vertex B i) ∈ D)) ↔
    (Vertex B i ≠ Vertex B j ∧ ((Vertex B i,Vertex B j) ∈ D ∨ (Vertex B j,Vertex B i) ∈ D))
  exact ⟨fun h => ⟨(p4Q2PZ37AXO_vertex_injective B).ne h.1,h.2⟩,
    fun h => ⟨fun he => h.1 (congrArg (Vertex B) he),h.2⟩⟩

theorem p4Q2PZ37AXO_adj_endpoints (B : Finset V) (D : Finset ET)
    (hD : ∀ e ∈ D, e.1 ∈ B ∧ e.2 ∈ B) {u v : V}
    (h : (EG D).Adj u v) : u ∈ B ∧ v ∈ B := by
  change u ≠ v ∧ ((u,v) ∈ D ∨ (v,u) ∈ D) at h
  rcases h.2 with he | he
  · exact hD (u,v) he
  · exact ⟨(hD (v,u) he).2,(hD (v,u) he).1⟩

theorem p4Q2PZ37AXO_walk_pull (B : Finset V) (D : Finset ET)
    (hD : ∀ e ∈ D, e.1 ∈ B ∧ e.2 ∈ B) {u v : V}
    (p : (EG D).Walk u v) :
    ∀ (hu : u ∈ B) (hv : v ∈ B),
      (EG (Pull B D)).Reachable ((Ord B).symm ⟨u,hu⟩) ((Ord B).symm ⟨v,hv⟩) := by
  induction p with
  | nil =>
    intro hu hv
    exact ⟨SimpleGraph.Walk.nil⟩
  | @cons u v w h p ih =>
    intro hu hw
    have hv := (p4Q2PZ37AXO_adj_endpoints B D hD h).2
    have ha : (EG (Pull B D)).Adj ((Ord B).symm ⟨u,hu⟩) ((Ord B).symm ⟨v,hv⟩) := by
      apply (p4Q2PZ37AXO_pull_adj B D _ _).2
      simpa only [p4Q2PZ37AXO_vertex_inv] using h
    exact ha.reachable.trans (ih hv hw)

abbrev p4Q2PZ37AXO_Connected (H : SimpleGraph V) (B : Finset V) :=
  {R : Finset (Fin B.card × Fin B.card) // R ∈ CE (Restrict H B)}
local notation "Conn" => p4Q2PZ37AXO_Connected

def p4Q2PZ37AXO_toConnected (H : SimpleGraph V) (B : Finset V)
    (hB : B.Nonempty) (D : Local H B) : Conn H B := by
  refine ⟨Pull B D.1,(p4Q2PZ37AWY_connected_mem (Restrict H B) _).2 ⟨?_,?_⟩⟩
  · intro e he
    apply (p4Q2PZ37AXO_ordered_transport H B e).2
    exact (D.2.1 (Pair B e) ((p4Q2PZ37AXO_mem_pull B D.1 e).1 he)).1
  · obtain ⟨u,hu⟩ := hB
    letI : Nonempty (Fin B.card) := ⟨(Ord B).symm ⟨u,hu⟩⟩
    refine ⟨?_⟩
    intro i j
    have hi := p4Q2PZ37AXO_vertex_mem B i
    have hj := p4Q2PZ37AXO_vertex_mem B j
    obtain ⟨p⟩ := D.2.2 (Vertex B i) hi (Vertex B j) hj
    have hr := p4Q2PZ37AXO_walk_pull B D.1 (fun e he => (D.2.1 e he).2) p hi hj
    simpa only [p4Q2PZ37AXO_inverse_vertex] using hr
local notation "ToConn" => p4Q2PZ37AXO_toConnected

def p4Q2PZ37AXO_toLocal (H : SimpleGraph V) (B : Finset V)
    (R : Conn H B) : Local H B := by
  refine ⟨Push B R.1,?_⟩
  obtain ⟨hsub,hconn⟩ := (p4Q2PZ37AWY_connected_mem (Restrict H B) R.1).1 R.2
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp he
    exact ⟨(p4Q2PZ37AXO_ordered_transport H B q).1 (hsub hq),
      p4Q2PZ37AXO_vertex_mem B q.1,p4Q2PZ37AXO_vertex_mem B q.2⟩
  · intro i hi j hj
    let a := (Ord B).symm ⟨i,hi⟩
    let b := (Ord B).symm ⟨j,hj⟩
    let f : EG R.1 →g EG (Push B R.1) :=
      { toFun := Vertex B
        map_rel' := by
          intro u v h
          apply (p4Q2PZ37AXO_pull_adj B (Push B R.1) u v).1
          rw [p4Q2PZ37AXO_pull_push]
          exact h }
    have hr := (hconn.preconnected a b).map f
    change (EG (Push B R.1)).Reachable (Vertex B a) (Vertex B b) at hr
    simpa only [a,b,p4Q2PZ37AXO_vertex_inv] using hr
local notation "ToLocal" => p4Q2PZ37AXO_toLocal

def p4Q2PZ37AXO_equiv (H : SimpleGraph V) (B : Finset V)
    (hB : B.Nonempty) : Conn H B ≃ Local H B where
  toFun := ToLocal H B
  invFun := ToConn H B hB
  left_inv R := by
    apply Subtype.ext
    exact p4Q2PZ37AXO_pull_push B R.1
  right_inv D := by
    apply Subtype.ext
    exact p4Q2PZ37AXO_push_pull B D.1 (fun e he => (D.2.1 e he).2)

theorem p4Q2PZ37AXO_localSum_ursell (H : SimpleGraph V) (B : Finset V)
    (hB : B.Nonempty) :
    p4Q2PZ37AXN_localSum H B = p4Q2PZ37AWY_ursell (Restrict H B) := by
  symm
  change (∑ R ∈ CE (Restrict H B), (-1 : ℝ) ^ R.card) =
    ∑ D : Local H B, (-1 : ℝ) ^ D.1.card
  calc
    _ = ∑ R : Conn H B, (-1 : ℝ) ^ R.1.card :=
      Finset.sum_subtype (CE (Restrict H B)) (fun _ => Iff.rfl)
        (fun R => (-1 : ℝ) ^ R.card)
    _ = _ := Fintype.sum_equiv (p4Q2PZ37AXO_equiv H B hB)
      (fun R : Conn H B => (-1 : ℝ) ^ R.1.card)
      (fun D : Local H B => (-1 : ℝ) ^ D.1.card) (fun R => by
        change (-1 : ℝ) ^ R.1.card = (-1 : ℝ) ^ (Push B R.1).card
        rw [p4Q2PZ37AXO_push_card])

theorem p4Q2PZ37AXO_restrict_graph {n : ℕ} [NeZero n]
    (gamma : V → PeriodicHypercubicPlaquette n → ℕ) (B : Finset V) :
    Restrict (Graph gamma) B = Graph (fun i => gamma (Vertex B i)) := by
  ext i j
  change (Graph gamma).Adj (Vertex B i) (Vertex B j) ↔
    (Graph (fun i => gamma (Vertex B i))).Adj i j
  rw [p4Q2PZ37AWY_graph_adj,p4Q2PZ37AWY_graph_adj]
  exact ⟨fun h => ⟨fun he => h.1 (congrArg (Vertex B) he),h.2⟩,
    fun h => ⟨(p4Q2PZ37AXO_vertex_injective B).ne h.1,h.2⟩⟩

theorem p4Q2PZ37AXO_localSum_clusterCoefficient {n : ℕ} [NeZero n]
    (gamma : V → PeriodicHypercubicPlaquette n → ℕ) (B : Finset V)
    (hB : B.Nonempty) :
    p4Q2PZ37AXN_localSum (Graph gamma) B =
      p4Q2PZ37AWY_clusterCoefficient (fun i => gamma (Vertex B i)) := by
  unfold p4Q2PZ37AWY_clusterCoefficient
  rw [p4Q2PZ37AXO_localSum_ursell (Graph gamma) B hB,p4Q2PZ37AXO_restrict_graph]

theorem p4Q2PZ37AXO_mayer_ursell_partition {n : ℕ} [NeZero n]
    (gamma : V → PeriodicHypercubicPlaquette n → ℕ) :
    p4Q2PZ37AWY_pairProduct gamma =
      ∑ F : Part k, ∏ B : {B : Finset V // B ∈ F.1},
        p4Q2PZ37AWY_clusterCoefficient (fun i => gamma (Vertex B.1 i)) := by
  rw [p4Q2PZ37AXN_mayer_partition_sum]
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.prod_congr rfl
  intro B _
  exact p4Q2PZ37AXO_localSum_clusterCoefficient gamma B.1 (F.2.2.1 B.1 B.2)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_order
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_vertex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_vertex_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_vertex_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_vertex_lt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_vertex_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_inverse_vertex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_push
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_mem_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_pull_push
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_push_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_push_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_ordered_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_pull_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_adj_endpoints
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_walk_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_Connected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_toConnected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_toLocal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_equiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_localSum_ursell
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_restrict_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_localSum_clusterCoefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXO_mayer_ursell_partition
