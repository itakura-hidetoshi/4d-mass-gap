import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedTreeReindexingV5_PZ37AXD
import Mathlib.Tactic

/-! Exact finite sums over genuine labelled ambient tree codes and their
forest attachment data. Transport the nonroot labels along the actual
component partition and split the weight and compatibility constraints.
Keep the actual distinct components in the ordering count. The full
recursive identification with AXA and infinite convergence remain open. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

variable {k : ℕ}
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "TE" => p4Q2PZ37AWY_treeEdges
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "OE" => p4Q2PZ37AWY_orderedEdges
local notation "Code" => p4Q2PZ37AXD_Code
local notation "Forest" => p4Q2PZ37AXD_Forest
local notation "Local" => p4Q2PZ37AXD_Local
local notation "Attach" => p4Q2PZ37AXD_Attach
local notation "Data" => p4Q2PZ37AXD_Data
local notation "Pack" => p4Q2PZ37AXD_pack
local notation "Assemble" => p4Q2PZ37AXD_assemble
local notation "Forget" => p4Q2PZ37AXD_forget
local notation "Choice" => p4Q2PZ37AXC_Choice
local notation "Full" => p4Q2PZ37AXC_full
local notation "End" => p4Q2PZ37AXC_endpoint

local instance (H : SimpleGraph (Fin k)) (r : Fin k) : Fintype (Forest H r) :=
  Fintype.ofFinite _

local instance {r : Fin k} (F : SimpleGraph (NR r)) :
    Fintype F.ConnectedComponent := Fintype.ofFinite _

local instance {r : Fin k} (F : SimpleGraph (NR r))
    (c : F.ConnectedComponent) : Fintype c := Fintype.ofFinite _

local instance (H : SimpleGraph (Fin k)) (r : Fin k) (F : Forest H r)
    (c : F.1.ConnectedComponent) : Fintype (Local H r F c) :=
  Fintype.ofFinite _

local instance (H : SimpleGraph (Fin k)) (r : Fin k) (F : Forest H r) :
    Fintype (Attach H r F) := by
  unfold p4Q2PZ37AXD_Attach
  infer_instance

local instance (H : SimpleGraph (Fin k)) (r : Fin k) :
    Fintype (Data H r) := by
  unfold p4Q2PZ37AXD_Data
  infer_instance

local instance (H : SimpleGraph (Fin k)) : Fintype (Code H) :=
  Fintype.ofFinite _

section Components
variable {r : Fin k}

def p4Q2PZ37AXE_labelEquiv (F : SimpleGraph (NR r)) (P : Type) :
    (NR r → P) ≃ (∀ c : F.ConnectedComponent, c → P) where
  toFun f c v := f v.1
  invFun f v := f (F.connectedComponentMk v) ⟨v,rfl⟩
  left_inv := by
    intro f
    funext v
    rfl
  right_inv := by
    intro f
    funext c v
    rcases v with ⟨v,hv⟩
    change F.connectedComponentMk v = c at hv
    subst c
    rfl

local notation "Labels" => p4Q2PZ37AXE_labelEquiv

theorem p4Q2PZ37AXE_component_label_sum (F : SimpleGraph (NR r))
    (P : Type) [Fintype P] (K : ∀ c : F.ConnectedComponent, (c → P) → ℝ) :
    (∑ f : NR r → P, ∏ c : F.ConnectedComponent, K c (Labels F P f c)) =
      ∏ c : F.ConnectedComponent, ∑ g : c → P, K c g := by
  calc
    _ = ∑ g : (∀ c : F.ConnectedComponent, c → P), ∏ c : F.ConnectedComponent, K c (g c) :=
      (Labels F P).sum_comp _
    _ = _ := (Fintype.prod_sum K).symm

def p4Q2PZ37AXE_rootLabelEquiv {C P : Type} (v : C) :
    (C → P) ≃ (P × ({x : C // x ≠ v} → P)) where
  toFun f := (f v, fun x => f x.1)
  invFun g x := if h : x = v then g.1 else g.2 ⟨x,h⟩
  left_inv := by
    intro f
    funext x
    by_cases h : x = v
    · subst x
      simp
    · simp [h]
  right_inv := by
    intro g
    apply Prod.ext
    · simp
    · funext x
      simp [x.2]

theorem p4Q2PZ37AXE_root_label_sum {C P : Type} [Fintype C] [Fintype P]
    (v : C) (K : P × ({x : C // x ≠ v} → P) → ℝ) :
    (∑ f : C → P, K (p4Q2PZ37AXE_rootLabelEquiv v f)) =
      ∑ g : P × ({x : C // x ≠ v} → P), K g := by
  exact (p4Q2PZ37AXE_rootLabelEquiv v).sum_comp K

theorem p4Q2PZ37AXE_component_size_sum (F : SimpleGraph (NR r)) :
    (∑ c : F.ConnectedComponent, Fintype.card c) = Fintype.card (NR r) := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (p4Q2PZ37AXD_partition F)

theorem p4Q2PZ37AXE_ordered_size_sum (F : SimpleGraph (NR r))
    {d : ℕ} (e : Fin d ≃ F.ConnectedComponent) :
    (∑ i : Fin d, Fintype.card (e i)) = Fintype.card (NR r) := by
  calc
    _ = ∑ c : F.ConnectedComponent, Fintype.card c := e.sum_comp _
    _ = _ := p4Q2PZ37AXE_component_size_sum F

theorem p4Q2PZ37AXE_ordering_count (F : SimpleGraph (NR r))
    {d : ℕ} (e : Fin d ≃ F.ConnectedComponent) :
    Fintype.card (Fin d ≃ F.ConnectedComponent) = Nat.factorial d := by
  rw [Fintype.card_equiv e, Fintype.card_fin]

theorem p4Q2PZ37AXE_ordering_sum (F : SimpleGraph (NR r))
    {d : ℕ} (e : Fin d ≃ F.ConnectedComponent) (g : F.ConnectedComponent → ℝ) :
    (∑ o : Fin d ≃ F.ConnectedComponent, ∏ i : Fin d, g (o i)) =
      (Nat.factorial d : ℝ) * (∏ c : F.ConnectedComponent, g c) := by
  calc
    _ = ∑ _o : Fin d ≃ F.ConnectedComponent, ∏ c : F.ConnectedComponent, g c :=
      Finset.sum_congr rfl (fun o _ => o.prod_comp g)
    _ = _ := by
      rw [← p4Q2PZ37AXE_ordering_count F e]
      simp

theorem p4Q2PZ37AXE_ordering_normalized (F : SimpleGraph (NR r))
    {d : ℕ} (e : Fin d ≃ F.ConnectedComponent) (g : F.ConnectedComponent → ℝ) :
    (∑ o : Fin d ≃ F.ConnectedComponent, ∏ i : Fin d, g (o i)) /
      (Nat.factorial d : ℝ) = ∏ c : F.ConnectedComponent, g c := by
  rw [p4Q2PZ37AXE_ordering_sum F e g]
  apply (div_eq_iff (by positivity : (Nat.factorial d : ℝ) ≠ 0)).2
  ring

def p4Q2PZ37AXE_sizeMinus (F : SimpleGraph (NR r))
    {d : ℕ} (e : Fin d ≃ F.ConnectedComponent) (i : Fin d) : ℕ :=
  Fintype.card (e i) - 1

theorem p4Q2PZ37AXE_size_succ (F : SimpleGraph (NR r))
    (a : Choice F) {d : ℕ} (e : Fin d ≃ F.ConnectedComponent) (i : Fin d) :
    p4Q2PZ37AXE_sizeMinus F e i + 1 = Fintype.card (e i) := by
  have hp : 0 < Fintype.card (e i) := Fintype.card_pos_iff.mpr ⟨a (e i)⟩
  exact Nat.sub_add_cancel (Nat.succ_le_of_lt hp)

theorem p4Q2PZ37AXE_profile_normalization (F : SimpleGraph (NR r))
    (a : Choice F) {d : ℕ} (e : Fin d ≃ F.ConnectedComponent) :
    ((Nat.multinomial Finset.univ (fun i => Fintype.card (e i)) : ℕ) : ℝ) *
      (∏ i : Fin d, (Fintype.card (e i) : ℝ)) /
      ((Nat.factorial (∑ i : Fin d, Fintype.card (e i)) : ℝ) *
        (Nat.factorial d : ℝ)) =
    1 / ((∏ i : Fin d, (Nat.factorial (p4Q2PZ37AXE_sizeMinus F e i) : ℝ)) *
        (Nat.factorial d : ℝ)) := by
  simpa only [p4Q2PZ37AXE_size_succ F a e] using
    (p4Q2PZ37AXA_factorial_normalization (p4Q2PZ37AXE_sizeMinus F e))

theorem p4Q2PZ37AXE_inner_components (F : SimpleGraph (NR r))
    (H : SimpleGraph (Fin k)) :
    (∀ u v : NR r, F.Adj u v → H.Adj u.1 v.1) ↔
      ∀ c : F.ConnectedComponent, ∀ u v : c,
        c.toSimpleGraph.Adj u v → H.Adj u.1.1 v.1.1 := by
  constructor
  · intro h c u v huv
    exact h u.1 v.1 huv
  · intro h u v huv
    let c := F.connectedComponentMk u
    have hv : F.connectedComponentMk v = c :=
      (SimpleGraph.ConnectedComponent.sound huv.reachable).symm
    exact h c ⟨u,rfl⟩ ⟨v,hv⟩ huv

theorem p4Q2PZ37AXE_assemble_components (F : SimpleGraph (NR r))
    (a : Choice F) (H : SimpleGraph (Fin k)) :
    Full F a ≤ H ↔ ∀ c : F.ConnectedComponent,
      (∀ u v : c, c.toSimpleGraph.Adj u v → H.Adj u.1.1 v.1.1) ∧
        H.Adj r (End a c) := by
  constructor
  · intro h c
    refine ⟨?_, ?_⟩
    · intro u v huv
      exact h ((p4Q2PZ37AXC_full_nonroot_adj F a u.1 v.1).2 huv)
    · exact h ((p4Q2PZ37AXC_full_root_adj F a (End a c)).2 ⟨c,rfl⟩)
  · intro h
    apply p4Q2PZ37AXC_full_le F a H
    · apply (p4Q2PZ37AXE_inner_components F H).2
      intro c
      exact (h c).1
    · intro c
      exact (h c).2

end Components

abbrev p4Q2PZ37AXE_ambient (k : ℕ) := (⊤ : SimpleGraph (Fin k))

local notation "TopG" => p4Q2PZ37AXE_ambient

theorem p4Q2PZ37AXE_tree_mono (H K : SimpleGraph (Fin k)) (h : H ≤ K) :
    TE H ⊆ TE K := by
  intro E hE
  obtain ⟨hs, ht⟩ := (p4Q2PZ37AWY_tree_mem H E).1 hE
  exact (p4Q2PZ37AWY_tree_mem K E).2 ⟨hs.trans (p4Q2PZ37AWY_ordered_mono H K h), ht⟩

theorem p4Q2PZ37AXE_ambient_mem_iff (H : SimpleGraph (Fin k))
    (E : Code (TopG k)) : E.1 ∈ TE H ↔ EG E.1 ≤ H := by
  constructor
  · intro h
    exact p4Q2PZ37AWY_edgeGraph_le H E.1 ((p4Q2PZ37AWY_tree_mem H E.1).1 h).1
  · intro h
    obtain ⟨hs, ht⟩ := (p4Q2PZ37AWY_tree_mem (TopG k) E.1).1 E.2
    refine (p4Q2PZ37AWY_tree_mem H E.1).2 ⟨?_, ht⟩
    have ho := p4Q2PZ37AWY_ordered_edgeGraph E.1
      (fun e he => ((p4Q2PZ37AWY_ordered_mem (TopG k) e).1 (hs he)).1)
    rw [← ho]
    exact p4Q2PZ37AWY_ordered_mono _ _ h

theorem p4Q2PZ37AXE_ambient_count (H : SimpleGraph (Fin k)) (w : ℝ) :
    ((TE H).card : ℝ) * w =
      ∑ E : Code (TopG k), if E.1 ∈ TE H then w else 0 := by
  calc
    _ = ∑ _E ∈ TE H, w := by simp
    _ = ∑ E ∈ TE (TopG k), if E ∈ TE H then w else 0 := by
      rw [← Finset.sum_filter]
      have hf : (TE (TopG k)).filter (fun E => E ∈ TE H) = TE H := by
        ext E
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨p4Q2PZ37AXE_tree_mono H (TopG k) le_top h, h⟩⟩
      rw [hf]
    _ = ∑ E : Code (TopG k), if E.1 ∈ TE H then w else 0 := by
      symm
      apply Finset.sum_bij (fun E _ => E.1)
      · intro E _
        exact E.2
      · intro E _ D _ h
        exact Subtype.ext h
      · intro E h
        exact ⟨⟨E,h⟩, Finset.mem_univ _, rfl⟩
      · intro E _
        rfl

theorem p4Q2PZ37AXE_ambient_reindex (H : SimpleGraph (Fin k))
    (r : Fin k) (w : ℝ) :
    ((TE H).card : ℝ) * w =
      ∑ d : Data (TopG k) r, if Assemble (TopG k) r d ≤ H then w else 0 := by
  calc
    _ = ∑ E : Code (TopG k), if E.1 ∈ TE H then w else 0 :=
      p4Q2PZ37AXE_ambient_count H w
    _ = ∑ d : Data (TopG k) r, if (Pack (TopG k) r d).1 ∈ TE H then w else 0 :=
      ((p4Q2PZ37AXD_equiv (TopG k) r).sum_comp
        (fun E : Code (TopG k) => if E.1 ∈ TE H then w else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      have he : (Pack (TopG k) r d).1 ∈ TE H ↔ Assemble (TopG k) r d ≤ H := by
        rw [p4Q2PZ37AXE_ambient_mem_iff, p4Q2PZ37AXD_pack_graph]
      by_cases hm : (Pack (TopG k) r d).1 ∈ TE H
      · rw [if_pos hm, if_pos (he.mp hm)]
      · rw [if_neg hm, if_neg (fun hh => hm (he.mpr hh))]

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "Graph" => p4Q2PZ37AWY_graph
local notation "FS" => p4Q2PZ37AXD_forestSum
local notation "Labels" => p4Q2PZ37AXE_labelEquiv
variable {n : ℕ}

abbrev p4Q2PZ37AXE_Label (u : Finset (Plaquette n → ℕ)) :=
  {p : Plaquette n → ℕ // p ∈ u}

local notation "L" => p4Q2PZ37AXE_Label

def p4Q2PZ37AXE_gamma {u : Finset (Plaquette n → ℕ)}
    (r : Fin k) (root : Plaquette n → ℕ) (f : NR r → L u) (v : Fin k) :
    Plaquette n → ℕ :=
  if h : v = r then root else (f ⟨v,h⟩).1

local notation "Gamma" => p4Q2PZ37AXE_gamma

theorem p4Q2PZ37AXE_gamma_root {u : Finset (Plaquette n → ℕ)}
    (r : Fin k) (root : Plaquette n → ℕ) (f : NR r → L u) :
    Gamma r root f r = root := by
  simp [p4Q2PZ37AXE_gamma]

theorem p4Q2PZ37AXE_gamma_nonroot {u : Finset (Plaquette n → ℕ)}
    (r : Fin k) (root : Plaquette n → ℕ) (f : NR r → L u) (v : NR r) :
    Gamma r root f v.1 = (f v).1 := by
  simp [p4Q2PZ37AXE_gamma, v.2]

def p4Q2PZ37AXE_labelWeight [NeZero n] {u : Finset (Plaquette n → ℕ)}
    (r : Fin k) (f : NR r → L u) (beta eta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) : ℝ :=
  ∏ v : NR r, Weight beta eta (f v).1 S A

local notation "LW" => p4Q2PZ37AXE_labelWeight

def p4Q2PZ37AXE_childAllowed [NeZero n] {u : Finset (Plaquette n → ℕ)}
    {r : Fin k} (F : SimpleGraph (NR r)) (a : Choice F)
    (root : Plaquette n → ℕ) (c : F.ConnectedComponent) (l : c → L u) : Prop :=
  (∀ x y : c, c.toSimpleGraph.Adj x y → Incompat (l x).1 (l y).1) ∧
    Incompat root (l (a c)).1

local notation "CA" => p4Q2PZ37AXE_childAllowed

def p4Q2PZ37AXE_childFactor [NeZero n] {u : Finset (Plaquette n → ℕ)}
    {r : Fin k} (F : SimpleGraph (NR r)) (a : Choice F)
    (root : Plaquette n → ℕ) (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)
    (c : F.ConnectedComponent) (l : c → L u) : ℝ :=
  if CA F a root c l then ∏ v : c, Weight beta eta (l v).1 S A else 0

local notation "CF" => p4Q2PZ37AXE_childFactor

theorem p4Q2PZ37AXE_allowed_labels [NeZero n] {u : Finset (Plaquette n → ℕ)}
    (r : Fin k) (d : Data (TopG k) r) (root : Plaquette n → ℕ) (f : NR r → L u) :
    Assemble (TopG k) r d ≤ Graph (Gamma r root f) ↔
      ∀ c : d.1.1.ConnectedComponent,
        CA d.1.1 (Forget (TopG k) r d.1 d.2) root c (Labels d.1.1 (L u) f c) := by
  let F := d.1.1
  let a := Forget (TopG k) r d.1 d.2
  change Full F a ≤ Graph (Gamma r root f) ↔
    ∀ c : F.ConnectedComponent, CA F a root c (Labels F (L u) f c)
  rw [p4Q2PZ37AXE_assemble_components]
  constructor
  · intro h c
    change (∀ x y : c, c.toSimpleGraph.Adj x y → Incompat (f x.1).1 (f y.1).1) ∧
      Incompat root (f (a c).1).1
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hi := ((p4Q2PZ37AWY_graph_adj (Gamma r root f) x.1.1 y.1.1).1
        ((h c).1 x y hxy)).2
      rw [p4Q2PZ37AXE_gamma_nonroot r root f x.1,
        p4Q2PZ37AXE_gamma_nonroot r root f y.1] at hi
      exact hi
    · have he : (Graph (Gamma r root f)).Adj r (a c).1.1 := (h c).2
      have hi := ((p4Q2PZ37AWY_graph_adj (Gamma r root f) r (a c).1.1).1 he).2
      rw [p4Q2PZ37AXE_gamma_root r root f,
        p4Q2PZ37AXE_gamma_nonroot r root f (a c).1] at hi
      exact hi
  · intro h c
    have hc : (∀ x y : c, c.toSimpleGraph.Adj x y → Incompat (f x.1).1 (f y.1).1) ∧
      Incompat root (f (a c).1).1 := h c
    refine ⟨?_, ?_⟩
    · intro x y hxy
      apply (p4Q2PZ37AWY_graph_adj (Gamma r root f) x.1.1 y.1.1).2
      refine ⟨fun he => hxy.ne (Subtype.ext (Subtype.ext he)), ?_⟩
      rw [p4Q2PZ37AXE_gamma_nonroot r root f x.1,
        p4Q2PZ37AXE_gamma_nonroot r root f y.1]
      exact hc.1 x y hxy
    · change (Graph (Gamma r root f)).Adj r (a c).1.1
      apply (p4Q2PZ37AWY_graph_adj (Gamma r root f) r (a c).1.1).2
      refine ⟨(a c).1.2.symm, ?_⟩
      rw [p4Q2PZ37AXE_gamma_root r root f, p4Q2PZ37AXE_gamma_nonroot r root f (a c).1]
      exact hc.2

theorem p4Q2PZ37AXE_label_factor [NeZero n] {u : Finset (Plaquette n → ℕ)}
    (r : Fin k) (d : Data (TopG k) r) (root : Plaquette n → ℕ) (f : NR r → L u)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (if Assemble (TopG k) r d ≤ Graph (Gamma r root f) then LW r f beta eta S A else 0) =
      ∏ c : d.1.1.ConnectedComponent,
        CF d.1.1 (Forget (TopG k) r d.1 d.2) root beta eta S A c
          (Labels d.1.1 (L u) f c) := by
  rw [p4Q2PZ37AXE_allowed_labels]
  by_cases h : ∀ c : d.1.1.ConnectedComponent,
      CA d.1.1 (Forget (TopG k) r d.1 d.2) root c (Labels d.1.1 (L u) f c)
  · rw [if_pos h]
    calc
      _ = ∏ c : d.1.1.ConnectedComponent, ∏ v : c, Weight beta eta (f v.1).1 S A :=
        (p4Q2PZ37AXD_partition_weight d.1.1 (fun v => Weight beta eta (f v).1 S A)).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro c _
        unfold p4Q2PZ37AXE_childFactor
        rw [if_pos (h c)]
        rfl
  · rw [if_neg h]
    obtain ⟨c,hc⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    exact if_neg hc

theorem p4Q2PZ37AXE_genuine_component_sum [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (r : Fin k) (d : Data (TopG k) r)
    (root : Plaquette n → ℕ) (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ f : NR r → L u, if Assemble (TopG k) r d ≤ Graph (Gamma r root f)
        then LW r f beta eta S A else 0) =
      ∏ c : d.1.1.ConnectedComponent, ∑ l : c → L u,
        CF d.1.1 (Forget (TopG k) r d.1 d.2) root beta eta S A c l := by
  calc
    _ = ∑ f : NR r → L u, ∏ c : d.1.1.ConnectedComponent,
        CF d.1.1 (Forget (TopG k) r d.1 d.2) root beta eta S A c (Labels d.1.1 (L u) f c) :=
      Finset.sum_congr rfl (fun f _ => p4Q2PZ37AXE_label_factor r d root f beta eta S A)
    _ = _ := p4Q2PZ37AXE_component_label_sum d.1.1 (L u) _

def p4Q2PZ37AXE_rootedMajorant [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (r : Fin k) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  (∑ f : NR r → L u, ((TE (Graph (Gamma r root f))).card : ℝ) *
      LW r f beta eta S A) / (Nat.factorial (k-1) : ℝ)

local notation "RM" => p4Q2PZ37AXE_rootedMajorant

theorem p4Q2PZ37AXE_genuine_axd_label_sum [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (r : Fin k) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    RM u r root beta eta S A =
      (∑ f : NR r → L u, FS (Graph (Gamma r root f)) r
        (fun v => Weight beta eta (Gamma r root f v.1) S A)) /
        (Nat.factorial (k-1) : ℝ) := by
  unfold p4Q2PZ37AXE_rootedMajorant
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [p4Q2PZ37AXD_weighted_reindex]
  simp only [p4Q2PZ37AXE_labelWeight, p4Q2PZ37AXE_gamma_nonroot]

theorem p4Q2PZ37AXE_genuine_ambient_sum [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (r : Fin k) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    RM u r root beta eta S A =
      (∑ d : Data (TopG k) r, ∑ f : NR r → L u,
        if Assemble (TopG k) r d ≤ Graph (Gamma r root f) then LW r f beta eta S A else 0) /
        (Nat.factorial (k-1) : ℝ) := by
  unfold p4Q2PZ37AXE_rootedMajorant
  congr 1
  calc
    _ = ∑ f : NR r → L u, ∑ d : Data (TopG k) r,
        if Assemble (TopG k) r d ≤ Graph (Gamma r root f) then LW r f beta eta S A else 0 :=
      Finset.sum_congr rfl (fun f _ =>
        p4Q2PZ37AXE_ambient_reindex (Graph (Gamma r root f)) r (LW r f beta eta S A))
    _ = _ := Finset.sum_comm

theorem p4Q2PZ37AXE_genuine_component_reindex [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (r : Fin k) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    RM u r root beta eta S A =
      (∑ d : Data (TopG k) r, ∏ c : d.1.1.ConnectedComponent, ∑ l : c → L u,
        CF d.1.1 (Forget (TopG k) r d.1 d.2) root beta eta S A c l) /
        (Nat.factorial (k-1) : ℝ) := by
  rw [p4Q2PZ37AXE_genuine_ambient_sum]
  congr 1
  exact Finset.sum_congr rfl (fun d _ =>
    p4Q2PZ37AXE_genuine_component_sum u r d root beta eta S A)

theorem p4Q2PZ37AXE_genuine_ursell_bound [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (r : Fin k) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ f : NR r → L u, |p4Q2PZ37AWY_clusterCoefficient (Gamma r root f)| *
      LW r f beta eta S A) / (Nat.factorial (k-1) : ℝ) ≤
      RM u r root beta eta S A := by
  unfold p4Q2PZ37AXE_rootedMajorant
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro f _
  apply mul_le_mul_of_nonneg_right (p4Q2PZ37AWZ_genuine_tree_graph_bound (Gamma r root f))
  exact Finset.prod_nonneg (fun v _ => p4Q2PZ37AWW_weight_nonneg beta eta (f v).1 S A)

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_labelEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_component_label_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_rootLabelEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_root_label_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_component_size_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_ordered_size_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_ordering_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_ordering_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_ordering_normalized
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_sizeMinus
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_size_succ
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_profile_normalization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_inner_components
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_assemble_components
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_ambient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_tree_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_ambient_mem_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_ambient_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_ambient_reindex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_Label
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_gamma
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_gamma_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_gamma_nonroot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_labelWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_childAllowed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_childFactor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_allowed_labels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_label_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_genuine_component_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_rootedMajorant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_genuine_axd_label_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_genuine_ambient_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_genuine_component_reindex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXE_genuine_ursell_bound
