import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedTreeReconstructionV5_PZ37AXC
import Mathlib.Tactic

/-! Exact finite reindexing of the AWY spanning-tree codes.
Use the actual deleted forest and a choice of a permitted attachment
vertex in every connected component. AXC assembly and recovery give
a bijection, including the converse through injectivity. Separate each
chosen child's weight from its other vertices and distribute the sum
over independent attachment choices. No infinite sum or convergence
claim is made, and no abstract tree counts replace the genuine codes. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

section Reindex
variable {k : ℕ}
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "Del" => p4Q2PZ37AXB_deleted
local notation "EG" => p4Q2PZ37AWY_edgeGraph
local notation "OE" => p4Q2PZ37AWY_orderedEdges
local notation "TE" => p4Q2PZ37AWY_treeEdges
local notation "Full" => p4Q2PZ37AXC_full
local notation "End" => p4Q2PZ37AXC_endpoint

abbrev p4Q2PZ37AXD_Code (H : SimpleGraph (Fin k)) :=
  {E : Finset (Fin k × Fin k) // E ∈ TE H}
local notation "Code" => p4Q2PZ37AXD_Code

abbrev p4Q2PZ37AXD_Forest (H : SimpleGraph (Fin k)) (r : Fin k) :=
  {F : SimpleGraph (NR r) // F.IsAcyclic ∧ F ≤ Del H r}
local notation "Forest" => p4Q2PZ37AXD_Forest

abbrev p4Q2PZ37AXD_Local (H : SimpleGraph (Fin k)) (r : Fin k)
    (F : Forest H r) (c : F.1.ConnectedComponent) :=
  {v : c // H.Adj r v.1.1}
local notation "Local" => p4Q2PZ37AXD_Local

abbrev p4Q2PZ37AXD_Attach (H : SimpleGraph (Fin k)) (r : Fin k)
    (F : Forest H r) :=
  ∀ c : F.1.ConnectedComponent, Local H r F c
local notation "Attach" => p4Q2PZ37AXD_Attach

abbrev p4Q2PZ37AXD_Data (H : SimpleGraph (Fin k)) (r : Fin k) :=
  Σ F : Forest H r, Attach H r F
local notation "Data" => p4Q2PZ37AXD_Data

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

def p4Q2PZ37AXD_forget (H : SimpleGraph (Fin k)) (r : Fin k)
    (F : Forest H r) (a : Attach H r F) : p4Q2PZ37AXC_Choice F.1 :=
  fun c => (a c).1
local notation "Forget" => p4Q2PZ37AXD_forget

theorem p4Q2PZ37AXD_forget_injective (H : SimpleGraph (Fin k)) (r : Fin k)
    (F : Forest H r) : Function.Injective (Forget H r F) := by
  intro a b h
  funext c
  exact Subtype.ext (congrFun h c)

def p4Q2PZ37AXD_assemble (H : SimpleGraph (Fin k)) (r : Fin k)
    (d : Data H r) : SimpleGraph (Fin k) :=
  Full d.1.1 (Forget H r d.1 d.2)
local notation "Assemble" => p4Q2PZ37AXD_assemble

theorem p4Q2PZ37AXD_assemble_tree (H : SimpleGraph (Fin k)) (r : Fin k)
    (d : Data H r) : (Assemble H r d).IsTree := by
  exact p4Q2PZ37AXC_full_tree _ _ d.1.2.1

theorem p4Q2PZ37AXD_assemble_le (H : SimpleGraph (Fin k)) (r : Fin k)
    (d : Data H r) : Assemble H r d ≤ H := by
  apply p4Q2PZ37AXC_full_le
  · intro u v huv
    exact (p4Q2PZ37AXB_deleted_adj H r u v).1 (d.1.2.2 huv)
  · intro c
    exact (d.2 c).2

theorem p4Q2PZ37AXD_assemble_deleted (H : SimpleGraph (Fin k)) (r : Fin k)
    (d : Data H r) : Del (Assemble H r d) r = d.1.1 := by
  exact p4Q2PZ37AXC_full_deleted _ _

def p4Q2PZ37AXD_pack (H : SimpleGraph (Fin k)) (r : Fin k)
    (d : Data H r) : Code H :=
  ⟨OE (Assemble H r d), (p4Q2PZ37AWY_tree_mem H _).2
    ⟨p4Q2PZ37AWY_ordered_mono _ _ (p4Q2PZ37AXD_assemble_le H r d),
      (p4Q2PZ37AWY_edgeGraph_ordered (Assemble H r d)).symm ▸
        p4Q2PZ37AXD_assemble_tree H r d⟩⟩
local notation "Pack" => p4Q2PZ37AXD_pack

theorem p4Q2PZ37AXD_pack_graph (H : SimpleGraph (Fin k)) (r : Fin k)
    (d : Data H r) : EG (Pack H r d).1 = Assemble H r d := by
  exact p4Q2PZ37AWY_edgeGraph_ordered _

theorem p4Q2PZ37AXD_pack_injective (H : SimpleGraph (Fin k)) (r : Fin k) :
    Function.Injective (Pack H r) := by
  intro d e h
  have hg : Assemble H r d = Assemble H r e := by
    have hh := congrArg (fun x : Code H => EG x.1) h
    simpa only [p4Q2PZ37AXD_pack_graph] using hh
  rcases d with ⟨F,a⟩
  rcases e with ⟨K,b⟩
  have hf : F = K := by
    apply Subtype.ext
    calc
      F.1 = Del (Assemble H r ⟨F,a⟩) r :=
        (p4Q2PZ37AXD_assemble_deleted H r ⟨F,a⟩).symm
      _ = Del (Assemble H r ⟨K,b⟩) r := congrArg (fun T => Del T r) hg
      _ = K.1 := p4Q2PZ37AXD_assemble_deleted H r ⟨K,b⟩
  subst K
  have ha : Forget H r F a = Forget H r F b :=
    p4Q2PZ37AXC_choice_unique F.1 _ _ hg
  have hab : a = b := p4Q2PZ37AXD_forget_injective H r F ha
  subst b
  rfl

theorem p4Q2PZ37AXD_code_tree (H : SimpleGraph (Fin k)) (E : Code H) :
    (EG E.1).IsTree := by
  exact ((p4Q2PZ37AWY_tree_mem H E.1).1 E.2).2

theorem p4Q2PZ37AXD_code_le (H : SimpleGraph (Fin k)) (E : Code H) :
    EG E.1 ≤ H := by
  exact p4Q2PZ37AWY_edgeGraph_le H E.1 ((p4Q2PZ37AWY_tree_mem H E.1).1 E.2).1

def p4Q2PZ37AXD_forestOf (H : SimpleGraph (Fin k)) (r : Fin k)
    (E : Code H) : Forest H r :=
  ⟨Del (EG E.1) r,
    (p4Q2PZ37AXD_code_tree H E).isAcyclic.induce {v | v ≠ r},
    fun _ _ h => p4Q2PZ37AXD_code_le H E h⟩
local notation "ForestOf" => p4Q2PZ37AXD_forestOf

def p4Q2PZ37AXD_extract (H : SimpleGraph (Fin k)) (r : Fin k)
    (E : Code H) : Data H r :=
  ⟨ForestOf H r E, fun c =>
    ⟨p4Q2PZ37AXC_extractChoice (EG E.1) r (p4Q2PZ37AXD_code_tree H E) c,
      p4Q2PZ37AXD_code_le H E
        (p4Q2PZ37AXB_componentRoot (EG E.1) r (p4Q2PZ37AXD_code_tree H E) c).2⟩⟩
local notation "Extract" => p4Q2PZ37AXD_extract

theorem p4Q2PZ37AXD_extract_assemble (H : SimpleGraph (Fin k)) (r : Fin k)
    (E : Code H) : Assemble H r (Extract H r E) = EG E.1 := by
  exact p4Q2PZ37AXC_reconstruct_original (EG E.1) r (p4Q2PZ37AXD_code_tree H E)

theorem p4Q2PZ37AXD_pack_extract (H : SimpleGraph (Fin k)) (r : Fin k)
    (E : Code H) : Pack H r (Extract H r E) = E := by
  apply Subtype.ext
  change OE (Assemble H r (Extract H r E)) = E.1
  rw [p4Q2PZ37AXD_extract_assemble]
  apply p4Q2PZ37AWY_ordered_edgeGraph
  intro e he
  exact ((p4Q2PZ37AWY_ordered_mem H e).1
    (((p4Q2PZ37AWY_tree_mem H E.1).1 E.2).1 he)).1

theorem p4Q2PZ37AXD_extract_pack (H : SimpleGraph (Fin k)) (r : Fin k)
    (d : Data H r) : Extract H r (Pack H r d) = d := by
  apply p4Q2PZ37AXD_pack_injective H r
  exact p4Q2PZ37AXD_pack_extract H r (Pack H r d)

def p4Q2PZ37AXD_equiv (H : SimpleGraph (Fin k)) (r : Fin k) :
    Data H r ≃ Code H where
  toFun := Pack H r
  invFun := Extract H r
  left_inv := p4Q2PZ37AXD_extract_pack H r
  right_inv := p4Q2PZ37AXD_pack_extract H r

theorem p4Q2PZ37AXD_card (H : SimpleGraph (Fin k)) (r : Fin k) :
    Fintype.card (Data H r) = (TE H).card := by
  calc
    _ = Fintype.card (Code H) := Fintype.card_congr (p4Q2PZ37AXD_equiv H r)
    _ = _ := Fintype.card_coe (TE H)

def p4Q2PZ37AXD_partition {r : Fin k} (F : SimpleGraph (NR r)) :
    (Σ c : F.ConnectedComponent, c) ≃ NR r where
  toFun s := s.2.1
  invFun v := ⟨F.connectedComponentMk v, ⟨v,rfl⟩⟩
  left_inv := by
    rintro ⟨c,v,hv⟩
    change F.connectedComponentMk v = c at hv
    subst c
    rfl
  right_inv := by
    intro v
    rfl

theorem p4Q2PZ37AXD_partition_weight {r : Fin k} (F : SimpleGraph (NR r))
    (w : NR r → ℝ) :
    (∏ c : F.ConnectedComponent, ∏ v : c, w v.1) = ∏ v : NR r, w v := by
  rw [← Fintype.prod_sigma']
  exact (p4Q2PZ37AXD_partition F).prod_comp w

def p4Q2PZ37AXD_childWeight {r : Fin k} (F : SimpleGraph (NR r))
    (c : F.ConnectedComponent) (v : c) (w : NR r → ℝ) : ℝ :=
  w v.1 * ∏ x : {x : c // x ≠ v}, w x.1.1
local notation "CW" => p4Q2PZ37AXD_childWeight

theorem p4Q2PZ37AXD_childWeight_eq {r : Fin k} (F : SimpleGraph (NR r))
    (c : F.ConnectedComponent) (v : c) (w : NR r → ℝ) :
    CW F c v w = ∏ x : c, w x.1 := by
  exact (Fintype.prod_eq_mul_prod_subtype_ne (fun x : c => w x.1) v).symm

def p4Q2PZ37AXD_dataWeight (H : SimpleGraph (Fin k)) (r : Fin k)
    (d : Data H r) (w : NR r → ℝ) : ℝ :=
  ∏ c : d.1.1.ConnectedComponent, CW d.1.1 c (d.2 c).1 w
local notation "DW" => p4Q2PZ37AXD_dataWeight

theorem p4Q2PZ37AXD_dataWeight_eq (H : SimpleGraph (Fin k)) (r : Fin k)
    (d : Data H r) (w : NR r → ℝ) :
    DW H r d w = ∏ v : NR r, w v := by
  unfold p4Q2PZ37AXD_dataWeight
  calc
    _ = ∏ c : d.1.1.ConnectedComponent, ∏ v : c, w v.1 := by
      apply Finset.prod_congr rfl
      intro c _
      exact p4Q2PZ37AXD_childWeight_eq d.1.1 c (d.2 c).1 w
    _ = _ := p4Q2PZ37AXD_partition_weight d.1.1 w

theorem p4Q2PZ37AXD_local_sum (H : SimpleGraph (Fin k)) (r : Fin k)
    (F : Forest H r) (w : NR r → ℝ) :
    (∑ a : Attach H r F, DW H r ⟨F,a⟩ w) =
      ∏ c : F.1.ConnectedComponent, ∑ v : Local H r F c, CW F.1 c v.1 w := by
  unfold p4Q2PZ37AXD_dataWeight
  exact (Fintype.prod_sum (fun c (v : Local H r F c) => CW F.1 c v.1 w)).symm

def p4Q2PZ37AXD_forestSum (H : SimpleGraph (Fin k)) (r : Fin k)
    (w : NR r → ℝ) : ℝ :=
  ∑ F : Forest H r,
    ∏ c : F.1.ConnectedComponent, ∑ v : Local H r F c, CW F.1 c v.1 w
local notation "FS" => p4Q2PZ37AXD_forestSum

theorem p4Q2PZ37AXD_weighted_reindex (H : SimpleGraph (Fin k)) (r : Fin k)
    (w : NR r → ℝ) :
    FS H r w = ((TE H).card : ℝ) * (∏ v : NR r, w v) := by
  calc
    _ = ∑ F : Forest H r, ∑ a : Attach H r F, DW H r ⟨F,a⟩ w := by
      unfold p4Q2PZ37AXD_forestSum
      apply Finset.sum_congr rfl
      intro F _
      exact (p4Q2PZ37AXD_local_sum H r F w).symm
    _ = ∑ d : Data H r, DW H r d w := (Fintype.sum_sigma' _).symm
    _ = ∑ _d : Data H r, ∏ v : NR r, w v := by
      apply Finset.sum_congr rfl
      intro d _
      exact p4Q2PZ37AXD_dataWeight_eq H r d w
    _ = _ := by simp [p4Q2PZ37AXD_card H r]

end Reindex

section Genuine
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "Graph" => p4Q2PZ37AWY_graph
local notation "FS" => p4Q2PZ37AXD_forestSum
variable {n k : ℕ}

theorem p4Q2PZ37AXD_genuine_weighted_bound [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (r : Fin k)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    |p4Q2PZ37AWY_clusterCoefficient gamma| *
      (∏ v : NR r, Weight beta eta (gamma v.1) S A) ≤
    FS (Graph gamma) r (fun v => Weight beta eta (gamma v.1) S A) := by
  rw [p4Q2PZ37AXD_weighted_reindex]
  exact mul_le_mul_of_nonneg_right (p4Q2PZ37AWZ_genuine_tree_graph_bound gamma)
    (Finset.prod_nonneg (fun v _ => p4Q2PZ37AWW_weight_nonneg beta eta (gamma v.1) S A))

theorem p4Q2PZ37AXD_genuine_normalized_bound [NeZero n]
    (gamma : Fin k → Plaquette n → ℕ) (r : Fin k)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) :
    (|p4Q2PZ37AWY_clusterCoefficient gamma| *
      (∏ v : NR r, Weight beta eta (gamma v.1) S A)) / (Nat.factorial (k-1) : ℝ) ≤
    FS (Graph gamma) r (fun v => Weight beta eta (gamma v.1) S A) /
      (Nat.factorial (k-1) : ℝ) := by
  exact div_le_div_of_nonneg_right
    (p4Q2PZ37AXD_genuine_weighted_bound gamma r beta eta S A) (by positivity)

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_Code
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_Forest
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_Local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_Attach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_Data
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_forget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_forget_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_assemble
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_assemble_tree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_assemble_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_assemble_deleted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_pack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_pack_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_pack_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_code_tree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_code_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_forestOf
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_extract_assemble
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_pack_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_extract_pack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_equiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_partition_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_childWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_childWeight_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_dataWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_dataWeight_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_local_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_forestSum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_weighted_reindex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_genuine_weighted_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXD_genuine_normalized_bound
