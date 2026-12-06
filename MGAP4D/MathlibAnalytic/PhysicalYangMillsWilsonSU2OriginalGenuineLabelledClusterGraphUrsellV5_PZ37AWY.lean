import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineExplicitActivityCriterionMarginV5_PZ37AWX
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! Labelled cluster graphs from the actual AWQ polymer gas. Distinct labels
may carry identical profiles, and such labels are incompatible for genuine
polymers. Ordered edge codes represent each undirected edge exactly once.
The exact hard-core Mayer product is expanded over finite edge subsets.
The connected signed sum is the unnormalized Ursell coefficient; its
tree case and disconnected case are evaluated, and each connected subset
contains an actual spanning tree. General tree-graph cancellation and
infinite cluster convergence remain separate tasks. -/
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
local notation "Compat" => p4Q2PZ37AWQ_compatible
local notation "Incompat" => p4Q2PZ37AWW_incompatible

variable {n k : ℕ}

def p4Q2PZ37AWY_graph [NeZero n] (gamma : Fin k → Plaquette n → ℕ) :
    SimpleGraph (Fin k) :=
  SimpleGraph.fromRel (fun i j => Incompat (gamma i) (gamma j))

local notation "Graph" => p4Q2PZ37AWY_graph

def p4Q2PZ37AWY_orderedEdges (H : SimpleGraph (Fin k)) : Finset (Fin k × Fin k) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ H.Adj e.1 e.2)

local notation "OE" => p4Q2PZ37AWY_orderedEdges

def p4Q2PZ37AWY_edgeGraph (E : Finset (Fin k × Fin k)) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel (fun i j => (i, j) ∈ E)

local notation "EG" => p4Q2PZ37AWY_edgeGraph

def p4Q2PZ37AWY_connectedEdges (H : SimpleGraph (Fin k)) :
    Finset (Finset (Fin k × Fin k)) :=
  (OE H).powerset.filter (fun E => (EG E).Connected)

local notation "CE" => p4Q2PZ37AWY_connectedEdges

def p4Q2PZ37AWY_treeEdges (H : SimpleGraph (Fin k)) :
    Finset (Finset (Fin k × Fin k)) :=
  (OE H).powerset.filter (fun E => (EG E).IsTree)

local notation "TE" => p4Q2PZ37AWY_treeEdges

def p4Q2PZ37AWY_ursell (H : SimpleGraph (Fin k)) : ℝ :=
  ∑ E ∈ CE H, (-1 : ℝ) ^ E.card

local notation "Ursell" => p4Q2PZ37AWY_ursell

def p4Q2PZ37AWY_clusterCoefficient [NeZero n] (gamma : Fin k → Plaquette n → ℕ) : ℝ :=
  Ursell (Graph gamma)

def p4Q2PZ37AWY_mayerFactor [NeZero n] (gamma : Fin k → Plaquette n → ℕ)
    (e : Fin k × Fin k) : ℝ :=
  if (Graph gamma).Adj e.1 e.2 then -1 else 0

local notation "Factor" => p4Q2PZ37AWY_mayerFactor

def p4Q2PZ37AWY_pairProduct [NeZero n] (gamma : Fin k → Plaquette n → ℕ) : ℝ :=
  ∏ e ∈ OE (⊤ : SimpleGraph (Fin k)), (Factor gamma e + 1)

local notation "PairProduct" => p4Q2PZ37AWY_pairProduct

theorem p4Q2PZ37AWY_incompatible_symm [NeZero n] (r s : Plaquette n → ℕ)
    (h : Incompat r s) : Incompat s r := by
  unfold p4Q2PZ37AWW_incompatible at *
  exact fun hd => h hd.symm

theorem p4Q2PZ37AWY_incompatible_self [NeZero n] (r : Plaquette n → ℕ)
    (hr : Poly r) : Incompat r r := by
  obtain ⟨p, hp⟩ := hr.1
  apply (p4Q2PZ37AWW_incompatible_iff r r).2
  exact ⟨p, Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_insert_self _ _⟩, hp⟩

theorem p4Q2PZ37AWY_graph_adj [NeZero n] (gamma : Fin k → Plaquette n → ℕ)
    (i j : Fin k) : (Graph gamma).Adj i j ↔ i ≠ j ∧ Incompat (gamma i) (gamma j) := by
  change i ≠ j ∧ (Incompat (gamma i) (gamma j) ∨ Incompat (gamma j) (gamma i)) ↔ _
  constructor
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, h⟩
    · exact ⟨hne, p4Q2PZ37AWY_incompatible_symm _ _ h⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, Or.inl h⟩

theorem p4Q2PZ37AWY_repeated_adj [NeZero n] (gamma : Fin k → Plaquette n → ℕ)
    (i j : Fin k) (hne : i ≠ j) (heq : gamma i = gamma j) (hp : Poly (gamma i)) :
    (Graph gamma).Adj i j := by
  apply (p4Q2PZ37AWY_graph_adj gamma i j).2
  refine ⟨hne, ?_⟩
  rw [← heq]
  exact p4Q2PZ37AWY_incompatible_self _ hp

theorem p4Q2PZ37AWY_compatible_iff [NeZero n] (gamma : Fin k → Plaquette n → ℕ)
    (hg : ∀ i, Poly (gamma i)) :
    (∀ i j, i ≠ j → ¬ Incompat (gamma i) (gamma j)) ↔
      Function.Injective gamma ∧ Compat ((Finset.univ : Finset (Fin k)).image gamma) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j he
      by_contra hn
      apply h i j hn
      rw [← he]
      exact p4Q2PZ37AWY_incompatible_self _ (hg i)
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact hg i
    · intro r hr s hs hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
      by_contra hd
      exact h i j (fun he => hne (congrArg gamma he)) hd
  · rintro ⟨hinj, hc⟩ i j hne hi
    exact hi (hc.2 (gamma i) (Finset.mem_image_of_mem gamma (Finset.mem_univ i))
      (gamma j) (Finset.mem_image_of_mem gamma (Finset.mem_univ j)) (hinj.ne hne))

theorem p4Q2PZ37AWY_ordered_mem (H : SimpleGraph (Fin k)) (e : Fin k × Fin k) :
    e ∈ OE H ↔ e.1 < e.2 ∧ H.Adj e.1 e.2 := by
  simp [p4Q2PZ37AWY_orderedEdges]

theorem p4Q2PZ37AWY_ordered_mono (H K : SimpleGraph (Fin k)) (h : H ≤ K) :
    OE H ⊆ OE K := by
  intro e he
  obtain ⟨hlt, ha⟩ := (p4Q2PZ37AWY_ordered_mem H e).1 he
  exact (p4Q2PZ37AWY_ordered_mem K e).2 ⟨hlt, h ha⟩

theorem p4Q2PZ37AWY_edgeGraph_ordered (H : SimpleGraph (Fin k)) :
    EG (OE H) = H := by
  ext i j
  change i ≠ j ∧ ((i, j) ∈ OE H ∨ (j, i) ∈ OE H) ↔ H.Adj i j
  constructor
  · rintro ⟨_, h | h⟩
    · exact ((p4Q2PZ37AWY_ordered_mem H (i, j)).1 h).2
    · exact (((p4Q2PZ37AWY_ordered_mem H (j, i)).1 h).2).symm
  · intro h
    refine ⟨h.ne, ?_⟩
    rcases lt_or_gt_of_ne h.ne with hlt | hgt
    · exact Or.inl ((p4Q2PZ37AWY_ordered_mem H (i, j)).2 ⟨hlt, h⟩)
    · exact Or.inr ((p4Q2PZ37AWY_ordered_mem H (j, i)).2 ⟨hgt, h.symm⟩)

theorem p4Q2PZ37AWY_ordered_edgeGraph (E : Finset (Fin k × Fin k))
    (hE : ∀ e ∈ E, e.1 < e.2) : OE (EG E) = E := by
  ext e
  rcases e with ⟨i, j⟩
  rw [p4Q2PZ37AWY_ordered_mem]
  change i < j ∧ (i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E)) ↔ (i, j) ∈ E
  constructor
  · rintro ⟨hlt, _, h | h⟩
    · exact h
    · exact (lt_asymm hlt (hE (j, i) h)).elim
  · intro he
    have hlt := hE (i, j) he
    exact ⟨hlt, ne_of_lt hlt, Or.inl he⟩

theorem p4Q2PZ37AWY_edgeGraph_le (H : SimpleGraph (Fin k))
    (E : Finset (Fin k × Fin k)) (h : E ⊆ OE H) : EG E ≤ H := by
  intro i j ha
  change i ≠ j ∧ ((i, j) ∈ E ∨ (j, i) ∈ E) at ha
  rcases ha.2 with he | he
  · exact ((p4Q2PZ37AWY_ordered_mem H (i, j)).1 (h he)).2
  · exact (((p4Q2PZ37AWY_ordered_mem H (j, i)).1 (h he)).2).symm

theorem p4Q2PZ37AWY_connected_mem (H : SimpleGraph (Fin k))
    (E : Finset (Fin k × Fin k)) : E ∈ CE H ↔ E ⊆ OE H ∧ (EG E).Connected := by
  simp [p4Q2PZ37AWY_connectedEdges]

theorem p4Q2PZ37AWY_tree_mem (H : SimpleGraph (Fin k))
    (E : Finset (Fin k × Fin k)) : E ∈ TE H ↔ E ⊆ OE H ∧ (EG E).IsTree := by
  simp [p4Q2PZ37AWY_treeEdges]

theorem p4Q2PZ37AWY_tree_subset_connected (H : SimpleGraph (Fin k)) :
    TE H ⊆ CE H := by
  intro E hE
  obtain ⟨hs, ht⟩ := (p4Q2PZ37AWY_tree_mem H E).1 hE
  exact (p4Q2PZ37AWY_connected_mem H E).2 ⟨hs, ht.connected⟩

theorem p4Q2PZ37AWY_tree_cover (H : SimpleGraph (Fin k))
    (E : Finset (Fin k × Fin k)) (hE : E ∈ CE H) :
    ∃ T ∈ TE H, T ⊆ E := by
  obtain ⟨hs, hc⟩ := (p4Q2PZ37AWY_connected_mem H E).1 hE
  obtain ⟨T, hTle, htree⟩ := hc.exists_isTree_le
  have ho : OE (EG E) = E := p4Q2PZ37AWY_ordered_edgeGraph E
    (fun e he => ((p4Q2PZ37AWY_ordered_mem H e).1 (hs he)).1)
  have hsub : OE T ⊆ E := by
    rw [← ho]
    exact p4Q2PZ37AWY_ordered_mono T (EG E) hTle
  refine ⟨OE T, (p4Q2PZ37AWY_tree_mem H (OE T)).2 ⟨hsub.trans hs, ?_⟩, hsub⟩
  rw [p4Q2PZ37AWY_edgeGraph_ordered]
  exact htree

theorem p4Q2PZ37AWY_tree_nonempty_iff (H : SimpleGraph (Fin k)) :
    (TE H).Nonempty ↔ H.Connected := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨hs, ht⟩ := (p4Q2PZ37AWY_tree_mem H T).1 hT
    exact ht.connected.mono (p4Q2PZ37AWY_edgeGraph_le H T hs)
  · intro hc
    have he : OE H ∈ CE H := (p4Q2PZ37AWY_connected_mem H (OE H)).2
      ⟨Finset.Subset.rfl, by rw [p4Q2PZ37AWY_edgeGraph_ordered]; exact hc⟩
    obtain ⟨T, hT, _⟩ := p4Q2PZ37AWY_tree_cover H (OE H) he
    exact ⟨T, hT⟩

theorem p4Q2PZ37AWY_ursell_disconnected (H : SimpleGraph (Fin k))
    (hc : ¬ H.Connected) : Ursell H = 0 := by
  unfold p4Q2PZ37AWY_ursell
  apply Finset.sum_eq_zero
  intro E hE
  obtain ⟨hs, hconn⟩ := (p4Q2PZ37AWY_connected_mem H E).1 hE
  exact (hc (hconn.mono (p4Q2PZ37AWY_edgeGraph_le H E hs))).elim

theorem p4Q2PZ37AWY_ursell_tree (H : SimpleGraph (Fin k)) (ht : H.IsTree) :
    Ursell H = (-1 : ℝ) ^ (OE H).card := by
  have heq : CE H = {OE H} := by
    ext E
    constructor
    · intro he
      obtain ⟨hs, hc⟩ := (p4Q2PZ37AWY_connected_mem H E).1 he
      have hle := p4Q2PZ37AWY_edgeGraph_le H E hs
      have hmin := SimpleGraph.isTree_iff_minimal_connected.1 ht
      have hrev : H ≤ EG E := hmin.2 hc hle
      have hgraph : EG E = H := le_antisymm hle hrev
      have he' := p4Q2PZ37AWY_ordered_edgeGraph E
        (fun e hmem => ((p4Q2PZ37AWY_ordered_mem H e).1 (hs hmem)).1)
      rw [hgraph] at he'
      exact Finset.mem_singleton.mpr he'.symm
    · intro he
      obtain rfl := Finset.mem_singleton.mp he
      exact (p4Q2PZ37AWY_connected_mem H (OE H)).2
        ⟨Finset.Subset.rfl, by rw [p4Q2PZ37AWY_edgeGraph_ordered]; exact ht.connected⟩
  rw [p4Q2PZ37AWY_ursell, heq, Finset.sum_singleton]

theorem p4Q2PZ37AWY_ursell_singleton (H : SimpleGraph (Fin 1)) : Ursell H = 1 := by
  have ht : H.IsTree := SimpleGraph.IsTree.of_subsingleton
  have he : OE H = ∅ := by
    ext e
    have hn : ¬ e.1 < e.2 := by rw [Subsingleton.elim e.1 e.2]; exact lt_irrefl _
    simp [p4Q2PZ37AWY_ordered_mem, hn]
  rw [p4Q2PZ37AWY_ursell_tree H ht, he]
  simp

theorem p4Q2PZ37AWY_cluster_disconnected [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (hc : ¬ (Graph gamma).Connected) :
    p4Q2PZ37AWY_clusterCoefficient gamma = 0 := by
  exact p4Q2PZ37AWY_ursell_disconnected (Graph gamma) hc

theorem p4Q2PZ37AWY_pair_product_expansion [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) :
    PairProduct gamma = ∑ E ∈ (OE (Graph gamma)).powerset, (-1 : ℝ) ^ E.card := by
  unfold p4Q2PZ37AWY_pairProduct
  have hsub := p4Q2PZ37AWY_ordered_mono (Graph gamma) (⊤ : SimpleGraph (Fin k)) le_top
  calc
    _ = ∏ e ∈ OE (Graph gamma), (Factor gamma e + 1) := by
      symm
      apply Finset.prod_subset hsub
      intro e he hn
      have hlt := ((p4Q2PZ37AWY_ordered_mem _ e).1 he).1
      have ha : ¬ (Graph gamma).Adj e.1 e.2 :=
        fun ha => hn ((p4Q2PZ37AWY_ordered_mem _ e).2 ⟨hlt, ha⟩)
      simp [p4Q2PZ37AWY_mayerFactor, ha]
    _ = ∏ _e ∈ OE (Graph gamma), ((-1 : ℝ) + 1) := by
      apply Finset.prod_congr rfl
      intro e he
      rw [p4Q2PZ37AWY_mayerFactor, if_pos ((p4Q2PZ37AWY_ordered_mem _ e).1 he).2]
    _ = _ := by
      simpa only [Finset.prod_const] using
        (Finset.prod_add_one (f := fun _ : Fin k × Fin k => (-1 : ℝ)) (OE (Graph gamma)))

theorem p4Q2PZ37AWY_pair_product_indicator [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (hg : ∀ i, Poly (gamma i)) :
    PairProduct gamma =
      if Function.Injective gamma ∧ Compat ((Finset.univ : Finset (Fin k)).image gamma)
      then 1 else 0 := by
  by_cases h : Function.Injective gamma ∧ Compat ((Finset.univ : Finset (Fin k)).image gamma)
  · rw [if_pos h]
    unfold p4Q2PZ37AWY_pairProduct
    apply Finset.prod_eq_one
    intro e he
    have hn : ¬ (Graph gamma).Adj e.1 e.2 := by
      intro ha
      obtain ⟨hne, hi⟩ := (p4Q2PZ37AWY_graph_adj gamma e.1 e.2).1 ha
      exact ((p4Q2PZ37AWY_compatible_iff gamma hg).2 h) e.1 e.2 hne hi
    simp [p4Q2PZ37AWY_mayerFactor, hn]
  · rw [if_neg h]
    unfold p4Q2PZ37AWY_pairProduct
    have hex : ∃ e ∈ OE (⊤ : SimpleGraph (Fin k)), (Graph gamma).Adj e.1 e.2 := by
      by_contra hn
      apply h
      apply (p4Q2PZ37AWY_compatible_iff gamma hg).1
      intro i j hne hi
      have ha := (p4Q2PZ37AWY_graph_adj gamma i j).2 ⟨hne, hi⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hn ⟨(i, j), (p4Q2PZ37AWY_ordered_mem _ _).2
          ⟨hlt, (SimpleGraph.top_adj i j).mpr hne⟩, ha⟩
      · exact hn ⟨(j, i), (p4Q2PZ37AWY_ordered_mem _ _).2
          ⟨hgt, (SimpleGraph.top_adj j i).mpr hne.symm⟩, ha.symm⟩
    obtain ⟨e, he, ha⟩ := hex
    exact Finset.prod_eq_zero he (by simp [p4Q2PZ37AWY_mayerFactor, ha])

theorem p4Q2PZ37AWY_mayer_family_indicator [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (hg : ∀ i, Poly (gamma i)) :
    (∑ E ∈ (OE (Graph gamma)).powerset, (-1 : ℝ) ^ E.card) =
      if Function.Injective gamma ∧ Compat ((Finset.univ : Finset (Fin k)).image gamma)
      then 1 else 0 := by
  rw [← p4Q2PZ37AWY_pair_product_expansion]
  exact p4Q2PZ37AWY_pair_product_indicator gamma hg

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_orderedEdges
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_edgeGraph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_connectedEdges
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_treeEdges
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_ursell
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_clusterCoefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_mayerFactor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_pairProduct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_incompatible_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_incompatible_self
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_graph_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_repeated_adj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_compatible_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_ordered_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_ordered_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_edgeGraph_ordered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_ordered_edgeGraph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_edgeGraph_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_connected_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_tree_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_tree_subset_connected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_tree_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_tree_nonempty_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_ursell_disconnected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_ursell_tree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_ursell_singleton
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_cluster_disconnected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_pair_product_expansion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_pair_product_indicator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWY_mayer_family_indicator
