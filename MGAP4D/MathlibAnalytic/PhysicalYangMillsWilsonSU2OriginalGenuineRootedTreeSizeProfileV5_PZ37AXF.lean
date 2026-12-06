import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedTreeLabelSumV5_PZ37AXE
import Mathlib.Tactic

/-! Rooted coordinate transport for the actual AXE component factors.
Use genuine AWY codes, not a new combinatorial tree count. The final
component-size profile bijection across forests remains a separate goal. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "TopG" => p4Q2PZ37AXE_ambient
local notation "Code" => p4Q2PZ37AXD_Code
local notation "OE" => p4Q2PZ37AWY_orderedEdges
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "TE" => p4Q2PZ37AWY_treeEdges

local instance {k : ℕ} : Fintype (Code (TopG k)) := Fintype.ofFinite _

local instance {k : ℕ} {r : Fin k} (F : SimpleGraph (NR r))
    (c : F.ConnectedComponent) : Fintype c := Fintype.ofFinite _

abbrev p4Q2PZ37AXF_Frame (s : ℕ) {C : Type} (a : C) :=
  {e : Fin (s+1) ≃ C // e 0 = a}
local notation "Frame" => p4Q2PZ37AXF_Frame

def p4Q2PZ37AXF_frame {s : ℕ} {C : Type} [Fintype C]
    (a : C) (h : Fintype.card C = s+1) : Frame s a :=
  let e := (Fintype.equivFinOfCardEq h).symm
  ⟨(Equiv.swap 0 (e.symm a)).trans e, by simp⟩

def p4Q2PZ37AXF_restrict {V W : Type} {r : V} {a : W}
    (e : V ≃ W) (h : e r = a) : NR r ≃ NR a where
  toFun v := ⟨e v.1, fun he => v.2 (e.injective (he.trans h.symm))⟩
  invFun w := ⟨e.symm w.1, fun he => w.2
    ((e.apply_symm_apply w.1).symm.trans ((congrArg e he).trans h))⟩
  left_inv v := Subtype.ext (e.symm_apply_apply v.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1)

def p4Q2PZ37AXF_extend {V W : Type} (r : V) (a : W) (f : NR r ≃ NR a) : V ≃ W :=
  (Equiv.optionSubtypeNe r).symm.trans ((Equiv.optionCongr f).trans (Equiv.optionSubtypeNe a))

theorem p4Q2PZ37AXF_extend_root {V W : Type} (r : V) (a : W) (f : NR r ≃ NR a) :
    p4Q2PZ37AXF_extend r a f r = a := by
  change (Equiv.optionSubtypeNe a) ((Equiv.optionCongr f) ((Equiv.optionSubtypeNe r).symm r)) = a
  rw [Equiv.optionSubtypeNe_symm_self]
  rfl

theorem p4Q2PZ37AXF_extend_nonroot {V W : Type} (r : V) (a : W) (f : NR r ≃ NR a)
    (v : NR r) : p4Q2PZ37AXF_extend r a f v.1 = (f v).1 := by
  change (Equiv.optionSubtypeNe a) ((Equiv.optionCongr f) ((Equiv.optionSubtypeNe r).symm v.1)) = (f v).1
  rw [Equiv.optionSubtypeNe_symm_of_ne v.2]
  rfl

def p4Q2PZ37AXF_frameEquiv {s : ℕ} {C : Type} (a : C) :
    Frame s a ≃ (NR (0 : Fin (s+1)) ≃ NR a) where
  toFun e := p4Q2PZ37AXF_restrict e.1 e.2
  invFun f := ⟨p4Q2PZ37AXF_extend 0 a f, p4Q2PZ37AXF_extend_root 0 a f⟩
  left_inv := by
    intro e
    apply Subtype.ext
    apply Equiv.ext
    intro v
    by_cases h : v = 0
    · subst v
      exact (p4Q2PZ37AXF_extend_root 0 a (p4Q2PZ37AXF_restrict e.1 e.2)).trans e.2.symm
    · exact p4Q2PZ37AXF_extend_nonroot 0 a (p4Q2PZ37AXF_restrict e.1 e.2) ⟨v,h⟩
  right_inv := by
    intro f
    apply Equiv.ext
    intro v
    apply Subtype.ext
    exact p4Q2PZ37AXF_extend_nonroot 0 a f v

def p4Q2PZ37AXF_labelEquiv {V W P : Type} (e : V ≃ W) :
    (W → P) ≃ (V → P) where
  toFun l := fun v => l (e v)
  invFun l := fun w => l (e.symm w)
  left_inv l := by funext w; simp
  right_inv l := by funext v; simp

theorem p4Q2PZ37AXF_frame_card {s : ℕ} {C : Type} [Fintype C]
    (a : C) (h : Fintype.card C = s+1) :
    Fintype.card (Frame s a) = Nat.factorial s := by
  let e := p4Q2PZ37AXF_frame a h
  calc
    _ = Fintype.card (NR (0 : Fin (s+1)) ≃ NR a) :=
      Fintype.card_congr (p4Q2PZ37AXF_frameEquiv a)
    _ = Nat.factorial (Fintype.card (NR (0 : Fin (s+1)))) :=
      Fintype.card_equiv (p4Q2PZ37AXF_restrict e.1 e.2)
    _ = _ := by
      rw [Fintype.card_subtype_compl (fun v : Fin (s+1) => v = 0),
        Fintype.card_subtype_eq, Fintype.card_fin]
      simp

abbrev p4Q2PZ37AXF_TreeGraph (C : Type) := {T : SimpleGraph C // T.IsTree}
local notation "TG" => p4Q2PZ37AXF_TreeGraph

def p4Q2PZ37AXF_treeCode {s : ℕ} {C : Type} (e : Fin s ≃ C) (T : TG C) :
    Code (TopG s) :=
  ⟨OE (T.1.comap e.toEmbedding), (p4Q2PZ37AWY_tree_mem (TopG s) _).2
    ⟨p4Q2PZ37AWY_ordered_mono _ _ le_top, by
      rw [p4Q2PZ37AWY_edgeGraph_ordered]
      exact (SimpleGraph.Iso.comap e T.1).isTree_iff.mpr T.2⟩⟩

theorem p4Q2PZ37AXF_treeCode_graph {s : ℕ} {C : Type} (e : Fin s ≃ C) (T : TG C) :
    EG (p4Q2PZ37AXF_treeCode e T).1 = T.1.comap e.toEmbedding := by
  exact p4Q2PZ37AWY_edgeGraph_ordered _

def p4Q2PZ37AXF_codeTree {s : ℕ} {C : Type} (e : Fin s ≃ C) (E : Code (TopG s)) :
    TG C :=
  ⟨(EG E.1).comap e.symm.toEmbedding, (SimpleGraph.Iso.comap e.symm (EG E.1)).isTree_iff.mpr
    ((p4Q2PZ37AWY_tree_mem (TopG s) _).1 E.2).2⟩

def p4Q2PZ37AXF_treeEquiv {s : ℕ} {C : Type} (e : Fin s ≃ C) :
    TG C ≃ Code (TopG s) where
  toFun := p4Q2PZ37AXF_treeCode e
  invFun := p4Q2PZ37AXF_codeTree e
  left_inv := by
    intro T
    apply Subtype.ext
    change (EG (p4Q2PZ37AXF_treeCode e T).1).comap e.symm.toEmbedding = T.1
    rw [p4Q2PZ37AXF_treeCode_graph]
    ext u v
    change T.1.Adj (e (e.symm u)) (e (e.symm v)) ↔ T.1.Adj u v
    simp
  right_inv := by
    intro E
    apply Subtype.ext
    change OE (((EG E.1).comap e.symm.toEmbedding).comap e.toEmbedding) = E.1
    have h : ((EG E.1).comap e.symm.toEmbedding).comap e.toEmbedding = EG E.1 := by
      ext u v
      change (EG E.1).Adj (e.symm (e u)) (e.symm (e v)) ↔ (EG E.1).Adj u v
      simp
    rw [h]
    apply p4Q2PZ37AWY_ordered_edgeGraph
    intro x hx
    exact ((p4Q2PZ37AWY_ordered_mem (TopG s) x).1
      (((p4Q2PZ37AWY_tree_mem (TopG s) _).1 E.2).1 hx)).1

def p4Q2PZ37AXF_componentTree {k : ℕ} {r : Fin k}
    (F : p4Q2PZ37AXD_Forest (TopG k) r) (c : F.1.ConnectedComponent) : TG c :=
  ⟨c.toSimpleGraph, F.2.1.isTree_connectedComponent c⟩

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "Graph" => p4Q2PZ37AWY_graph
local notation "L" => p4Q2PZ37AXE_Label
local notation "Gamma" => p4Q2PZ37AXE_gamma
local notation "LW" => p4Q2PZ37AXE_labelWeight
local notation "RM" => p4Q2PZ37AXE_rootedMajorant
variable {n s k : ℕ}


def p4Q2PZ37AXF_kernel [NeZero n] {C : Type} [Fintype C]
    {u : Finset (Plaquette n → ℕ)} (T : TG C) (a : C) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) (l : C → L u) : ℝ :=
  if (∀ x y, T.1.Adj x y → Incompat (l x).1 (l y).1) ∧ Incompat root (l a).1
  then ∏ v : C, Weight beta eta (l v).1 S A else 0
local notation "K" => p4Q2PZ37AXF_kernel

def p4Q2PZ37AXF_standard [NeZero n] {u : Finset (Plaquette n → ℕ)}
    (E : Code (TopG (s+1))) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) (l : Fin (s+1) → L u) : ℝ :=
  if (∀ x y, (EG E.1).Adj x y → Incompat (l x).1 (l y).1) ∧ Incompat root (l 0).1
  then ∏ v : Fin (s+1), Weight beta eta (l v).1 S A else 0
local notation "Std" => p4Q2PZ37AXF_standard

theorem p4Q2PZ37AXF_kernel_transport [NeZero n] {C : Type} [Fintype C]
    {u : Finset (Plaquette n → ℕ)} (T : TG C) (a : C) (e : Frame s a)
    (root : Plaquette n → ℕ) (beta eta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (l : C → L u) :
    K T a root beta eta S A l =
      Std (p4Q2PZ37AXF_treeCode e.1 T) root beta eta S A (p4Q2PZ37AXF_labelEquiv e.1 l) := by
  have h :
      ((∀ x y, T.1.Adj x y → Incompat (l x).1 (l y).1) ∧ Incompat root (l a).1) ↔
      ((∀ x y : Fin (s+1), (EG (p4Q2PZ37AXF_treeCode e.1 T).1).Adj x y →
         Incompat (l (e.1 x)).1 (l (e.1 y)).1) ∧ Incompat root (l (e.1 0)).1) := by
    rw [p4Q2PZ37AXF_treeCode_graph, e.2]
    constructor
    · intro h
      exact ⟨fun x y hxy => h.1 _ _ hxy, h.2⟩
    · intro h
      refine ⟨?_,h.2⟩
      intro x y hxy
      have hh : T.1.Adj (e.1 (e.1.symm x)) (e.1 (e.1.symm y)) := by simpa using hxy
      simpa using h.1 (e.1.symm x) (e.1.symm y) hh
  unfold p4Q2PZ37AXF_kernel p4Q2PZ37AXF_standard
  change (if (∀ x y, T.1.Adj x y → Incompat (l x).1 (l y).1) ∧ Incompat root (l a).1
    then ∏ v : C, Weight beta eta (l v).1 S A else 0) =
    (if (∀ x y : Fin (s+1), (EG (p4Q2PZ37AXF_treeCode e.1 T).1).Adj x y →
      Incompat (l (e.1 x)).1 (l (e.1 y)).1) ∧ Incompat root (l (e.1 0)).1
    then ∏ v : Fin (s+1), Weight beta eta (l (e.1 v)).1 S A else 0)
  by_cases hc : (∀ x y, T.1.Adj x y → Incompat (l x).1 (l y).1) ∧ Incompat root (l a).1
  · rw [if_pos hc, if_pos (h.mp hc)]
    exact (e.1.prod_comp (fun x => Weight beta eta (l x).1 S A)).symm
  · rw [if_neg hc, if_neg (fun hh => hc (h.mpr hh))]

theorem p4Q2PZ37AXF_kernel_label_sum [NeZero n] {C : Type} [Fintype C]
    (u : Finset (Plaquette n → ℕ)) (T : TG C) (a : C) (e : Frame s a)
    (root : Plaquette n → ℕ) (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ l : C → L u, K T a root beta eta S A l) =
      ∑ l : Fin (s+1) → L u, Std (p4Q2PZ37AXF_treeCode e.1 T) root beta eta S A l := by
  calc
    _ = ∑ l : C → L u, Std (p4Q2PZ37AXF_treeCode e.1 T) root beta eta S A (p4Q2PZ37AXF_labelEquiv e.1 l) :=
      Finset.sum_congr rfl (fun l _ => p4Q2PZ37AXF_kernel_transport T a e root beta eta S A l)
    _ = _ := (p4Q2PZ37AXF_labelEquiv e.1).sum_comp _

theorem p4Q2PZ37AXF_component_label_transport [NeZero n] {r : Fin k}
    (u : Finset (Plaquette n → ℕ)) (F : p4Q2PZ37AXD_Forest (TopG k) r)
    (a : p4Q2PZ37AXC_Choice F.1) (c : F.1.ConnectedComponent)
    (e : Frame s (a c)) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ l : c → L u, p4Q2PZ37AXE_childFactor F.1 a root beta eta S A c l) =
      ∑ l : Fin (s+1) → L u, Std (p4Q2PZ37AXF_treeCode e.1 (p4Q2PZ37AXF_componentTree F c)) root beta eta S A l := by
  calc
    _ = ∑ l : c → L u, Std (p4Q2PZ37AXF_treeCode e.1 (p4Q2PZ37AXF_componentTree F c)) root beta eta S A
        (p4Q2PZ37AXF_labelEquiv e.1 l) := by
      apply Finset.sum_congr rfl
      intro l _
      have hK : p4Q2PZ37AXE_childFactor F.1 a root beta eta S A c l =
          K (p4Q2PZ37AXF_componentTree F c) (a c) root beta eta S A l := by
        unfold p4Q2PZ37AXE_childFactor p4Q2PZ37AXE_childAllowed
          p4Q2PZ37AXF_kernel p4Q2PZ37AXF_componentTree
        by_cases h : (∀ x y : c, c.toSimpleGraph.Adj x y →
            Incompat (l x).1 (l y).1) ∧ Incompat root (l (a c)).1
        · calc
            _ = ∏ v : c, Weight beta eta (l v).1 S A :=
              (if_pos h).trans
                (Finset.prod_congr (by ext v; simp) (fun _ _ => rfl))
            _ = _ := (if_pos h).symm
        · exact (if_neg h).trans (if_neg h).symm
      exact hK.trans (p4Q2PZ37AXF_kernel_transport
        (p4Q2PZ37AXF_componentTree F c) (a c) e root beta eta S A l)
    _ = _ := (p4Q2PZ37AXF_labelEquiv (P := L u) e.1).sum_comp
      (fun l : Fin (s+1) → L u => Std (p4Q2PZ37AXF_treeCode e.1 (p4Q2PZ37AXF_componentTree F c)) root beta eta S A l)

def p4Q2PZ37AXF_separated [NeZero n] {u : Finset (Plaquette n → ℕ)}
    (E : Code (TopG (s+1))) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)
    (g : L u × (NR (0 : Fin (s+1)) → L u)) : ℝ :=
  if Incompat root g.1.1 then Weight beta eta g.1.1 S A *
    (if EG E.1 ≤ Graph (Gamma 0 g.1.1 g.2) then LW 0 g.2 beta eta S A else 0)
  else 0
local notation "Sep" => p4Q2PZ37AXF_separated

theorem p4Q2PZ37AXF_standard_split [NeZero n] {u : Finset (Plaquette n → ℕ)}
    (E : Code (TopG (s+1))) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) (l : Fin (s+1) → L u) :
    Std E root beta eta S A l =
      Sep E root beta eta S A (p4Q2PZ37AXE_rootLabelEquiv 0 l) := by
  let g := p4Q2PZ37AXE_rootLabelEquiv (0 : Fin (s+1)) l
  have hg : Gamma 0 g.1.1 g.2 = fun i => (l i).1 := by
    funext i
    by_cases hi : i = 0
    · subst i
      exact p4Q2PZ37AXE_gamma_root 0 _ _
    · exact p4Q2PZ37AXE_gamma_nonroot 0 _ _ ⟨i,hi⟩
  have hle : EG E.1 ≤ Graph (Gamma 0 g.1.1 g.2) ↔
      ∀ x y, (EG E.1).Adj x y → Incompat (l x).1 (l y).1 := by
    rw [hg]
    constructor
    · intro h x y hxy
      exact ((p4Q2PZ37AWY_graph_adj _ x y).1 (h hxy)).2
    · intro h x y hxy
      exact (p4Q2PZ37AWY_graph_adj _ x y).2 ⟨hxy.ne,h x y hxy⟩
  have hw : (∏ v : Fin (s+1), Weight beta eta (l v).1 S A) =
      Weight beta eta g.1.1 S A * LW 0 g.2 beta eta S A :=
    Fintype.prod_eq_mul_prod_subtype_ne (fun v => Weight beta eta (l v).1 S A) 0
  change Std E root beta eta S A l = Sep E root beta eta S A g
  unfold p4Q2PZ37AXF_standard p4Q2PZ37AXF_separated
  by_cases hi : ∀ x y, (EG E.1).Adj x y → Incompat (l x).1 (l y).1
  · by_cases hr : Incompat root (l 0).1
    · rw [if_pos ⟨hi,hr⟩, if_pos (show Incompat root g.1.1 from hr), if_pos (hle.mpr hi)]
      exact hw
    · rw [if_neg (fun h => hr h.2), if_neg (show ¬ Incompat root g.1.1 from hr)]
  · rw [if_neg (fun h => hi h.1)]
    by_cases hr : Incompat root g.1.1
    · rw [if_pos hr, if_neg (fun h => hi (hle.mp h)), mul_zero]
    · rw [if_neg hr]

theorem p4Q2PZ37AXF_standard_label_split [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (E : Code (TopG (s+1))) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ l : Fin (s+1) → L u, Std E root beta eta S A l) =
      ∑ g : L u × (NR (0 : Fin (s+1)) → L u), Sep E root beta eta S A g := by
  calc
    _ = ∑ l : Fin (s+1) → L u, Sep E root beta eta S A (p4Q2PZ37AXE_rootLabelEquiv 0 l) :=
      Finset.sum_congr rfl (fun l _ => p4Q2PZ37AXF_standard_split E root beta eta S A l)
    _ = _ := (p4Q2PZ37AXE_rootLabelEquiv (P := L u) (0 : Fin (s+1))).sum_comp
      (fun g : L u × (NR (0 : Fin (s+1)) → L u) => Sep E root beta eta S A g)

theorem p4Q2PZ37AXF_ambient_majorant [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ E : Code (TopG (s+1)), ∑ f : NR (0 : Fin (s+1)) → L u,
      if EG E.1 ≤ Graph (Gamma 0 root f) then LW 0 f beta eta S A else 0) =
      (Nat.factorial s : ℝ) * RM u (0 : Fin (s+1)) root beta eta S A := by
  rw [Finset.sum_comm]
  have h : (∑ f : NR (0 : Fin (s+1)) → L u, ∑ E : Code (TopG (s+1)),
      if EG E.1 ≤ Graph (Gamma 0 root f) then LW 0 f beta eta S A else 0) =
      ∑ f : NR (0 : Fin (s+1)) → L u,
        ((TE (Graph (Gamma 0 root f))).card : ℝ) * LW 0 f beta eta S A := by
    apply Finset.sum_congr rfl
    intro f _
    rw [p4Q2PZ37AXE_ambient_count]
    apply Finset.sum_congr rfl
    intro E _
    have he := p4Q2PZ37AXE_ambient_mem_iff (Graph (Gamma 0 root f)) E
    by_cases hm : E.1 ∈ TE (Graph (Gamma 0 root f))
    · rw [if_pos (he.mp hm), if_pos hm]
    · rw [if_neg (fun hh => hm (he.mpr hh)), if_neg hm]
  rw [h]
  unfold p4Q2PZ37AXE_rootedMajorant
  rw [Nat.add_sub_cancel]
  field_simp

theorem p4Q2PZ37AXF_standard_total [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (root : Plaquette n → ℕ)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ E : Code (TopG (s+1)), ∑ l : Fin (s+1) → L u, Std E root beta eta S A l) =
      ∑ p : L u, if Incompat root p.1 then
        Weight beta eta p.1 S A * ((Nat.factorial s : ℝ) *
          RM u (0 : Fin (s+1)) p.1 beta eta S A) else 0 := by
  calc
    _ = ∑ E : Code (TopG (s+1)), ∑ p : L u, ∑ f : NR (0 : Fin (s+1)) → L u,
        Sep E root beta eta S A (p,f) := by
      apply Finset.sum_congr rfl
      intro E _
      rw [p4Q2PZ37AXF_standard_label_split]
      exact Fintype.sum_prod_type _
    _ = ∑ p : L u, ∑ E : Code (TopG (s+1)), ∑ f : NR (0 : Fin (s+1)) → L u,
        Sep E root beta eta S A (p,f) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      unfold p4Q2PZ37AXF_separated
      by_cases hp : Incompat root p.1
      · simp only [if_pos hp, ← Finset.mul_sum]
        rw [p4Q2PZ37AXF_ambient_majorant]
      · simp [hp]

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_Frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_extend_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_extend_nonroot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_frameEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_labelEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_frame_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_TreeGraph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_treeCode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_treeCode_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_codeTree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_treeEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_componentTree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_standard
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_kernel_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_kernel_label_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_component_label_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_separated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_standard_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_standard_label_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_ambient_majorant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXF_standard_total
