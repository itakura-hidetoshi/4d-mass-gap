import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRootedTreePartialSumV5_PZ37AXJ
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Infinite actual polymer labels, with arbitrary finite lists of nonroot
labels and the original genuine Wilson activities. Every finite subset
of the dependent cluster index is contained in a finite label/size
envelope. AXJ's uniform bound applies to that envelope. Retain actual
label multiplicities and the exact factorial normalization; no quotient
by permutations, no replacement of genuine graph coefficients.
The rooted cluster summability here does not identify the logarithm of
the partition function, nor establish a continuum limit. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Activity" => p4Q2PZ37AWM_term
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "Graph" => p4Q2PZ37AWY_graph
local notation "TE" => p4Q2PZ37AWY_treeEdges
local notation "Ursell" => p4Q2PZ37AWY_clusterCoefficient
local notation "L" => p4Q2PZ37AXE_Label
local notation "Coeff" => p4Q2PZ37AXJ_coeff

abbrev p4Q2PZ37AXK_Polymer (n : ℕ) [NeZero n] :=
  {p : Plaquette n → ℕ // Poly p}
local notation "P" => p4Q2PZ37AXK_Polymer

abbrev p4Q2PZ37AXK_Index (n : ℕ) [NeZero n] :=
  Σ m : ℕ, NR (0 : Fin (m+1)) → P n
local notation "Idx" => p4Q2PZ37AXK_Index

abbrev p4Q2PZ37AXK_LocalIndex {n : ℕ} (u : Finset (Plaquette n → ℕ)) (N : ℕ) :=
  Σ m : Fin N, NR (0 : Fin (m.val+1)) → L u
local notation "LI" => p4Q2PZ37AXK_LocalIndex

variable {n : ℕ} [NeZero n]

def p4Q2PZ37AXK_embed (u : Finset (Plaquette n → ℕ))
    (hu : ∀ p ∈ u, Poly p) (N : ℕ) : LI u N ↪ Idx n where
  toFun x := ⟨x.1.val, fun v => ⟨(x.2 v).1,hu _ (x.2 v).2⟩⟩
  inj' := by
    rintro ⟨m,f⟩ ⟨j,g⟩ h
    have hm : m.val = j.val := congrArg Sigma.fst h
    have he : m = j := Fin.ext hm
    subst j
    have hh : (fun v : NR (0 : Fin (m.val+1)) =>
        (⟨(f v).1,hu _ (f v).2⟩ : P n)) =
      (fun v : NR (0 : Fin (m.val+1)) =>
        (⟨(g v).1,hu _ (g v).2⟩ : P n)) :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hfg : f = g := by
      funext v
      apply Subtype.ext
      exact congrArg (fun q : NR (0 : Fin (m.val+1)) → P n => (q v).1) hh
    subst g
    rfl
local notation "Embed" => p4Q2PZ37AXK_embed

def p4Q2PZ37AXK_labels (F : Finset (Idx n)) : Finset (Plaquette n → ℕ) :=
  F.biUnion (fun x => Finset.univ.image (fun v : NR (0 : Fin (x.1+1)) => (x.2 v).1))
local notation "Labels" => p4Q2PZ37AXK_labels

theorem p4Q2PZ37AXK_label_mem (F : Finset (Idx n)) (x : Idx n) (hx : x ∈ F)
    (v : NR (0 : Fin (x.1+1))) : (x.2 v).1 ∈ Labels F := by
  unfold p4Q2PZ37AXK_labels
  exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩

theorem p4Q2PZ37AXK_labels_poly (F : Finset (Idx n)) (p : Plaquette n → ℕ)
    (hp : p ∈ Labels F) : Poly p := by
  unfold p4Q2PZ37AXK_labels at hp
  obtain ⟨x,_,hx⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hx
  rw [← hv]
  exact (x.2 v).2

def p4Q2PZ37AXK_cutoff (F : Finset (Idx n)) : ℕ :=
  (∑ x ∈ F, x.1)+1
local notation "Cut" => p4Q2PZ37AXK_cutoff

theorem p4Q2PZ37AXK_size_lt (F : Finset (Idx n)) (x : Idx n) (hx : x ∈ F) :
    x.1 < Cut F := by
  have h : x.1 ≤ ∑ y ∈ F, y.1 :=
    Finset.single_le_sum (f := fun y : Idx n => y.1) (fun _ _ => Nat.zero_le _) hx
  unfold p4Q2PZ37AXK_cutoff
  omega

theorem p4Q2PZ37AXK_cover (F : Finset (Idx n)) :
    F ⊆ (Finset.univ : Finset (LI (Labels F) (Cut F))).map
      (Embed (Labels F) (p4Q2PZ37AXK_labels_poly F) (Cut F)) := by
  intro x hx
  let y : LI (Labels F) (Cut F) :=
    ⟨⟨x.1,p4Q2PZ37AXK_size_lt F x hx⟩,
      fun v => ⟨(x.2 v).1,p4Q2PZ37AXK_label_mem F x hx v⟩⟩
  refine Finset.mem_map.mpr ⟨y,Finset.mem_univ _,?_⟩
  rcases x with ⟨m,f⟩
  apply Sigma.ext rfl
  apply heq_of_eq
  funext v
  apply Subtype.ext
  rfl

def p4Q2PZ37AXK_gamma (root : Plaquette n → ℕ) (x : Idx n)
    (v : Fin (x.1+1)) : Plaquette n → ℕ :=
  if h : v = 0 then root else (x.2 ⟨v,h⟩).1
local notation "Gamma" => p4Q2PZ37AXK_gamma

theorem p4Q2PZ37AXK_gamma_embed (u : Finset (Plaquette n → ℕ))
    (hu : ∀ p ∈ u, Poly p) (N : ℕ) (q : LI u N) (root : Plaquette n → ℕ) :
    Gamma root (Embed u hu N q) = p4Q2PZ37AXE_gamma (0 : Fin (q.1.val+1)) root q.2 := by
  rcases q with ⟨j,f⟩
  funext v
  change Fin (j.val+1) at v
  rfl

variable (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)

def p4Q2PZ37AXK_labelWeight (x : Idx n) : ℝ :=
  ∏ v : NR (0 : Fin (x.1+1)), Weight beta eta (x.2 v).1 S A
local notation "LW" => p4Q2PZ37AXK_labelWeight

theorem p4Q2PZ37AXK_labelWeight_nonneg (x : Idx n) :
    0 ≤ LW beta eta S A x := by
  exact Finset.prod_nonneg (fun v _ => p4Q2PZ37AWW_weight_nonneg beta eta (x.2 v).1 S A)

def p4Q2PZ37AXK_treeTerm (root : Plaquette n → ℕ) (x : Idx n) : ℝ :=
  ((TE (Graph (Gamma root x))).card : ℝ) * LW beta eta S A x /
    (Nat.factorial x.1 : ℝ)
local notation "Tree" => p4Q2PZ37AXK_treeTerm

theorem p4Q2PZ37AXK_tree_nonneg (root : Plaquette n → ℕ) (x : Idx n) :
    0 ≤ Tree beta eta S A root x := by
  unfold p4Q2PZ37AXK_treeTerm
  exact div_nonneg (mul_nonneg (by positivity)
    (p4Q2PZ37AXK_labelWeight_nonneg beta eta S A x)) (by positivity)

theorem p4Q2PZ37AXK_tree_embed (u : Finset (Plaquette n → ℕ))
    (hu : ∀ p ∈ u, Poly p) (N : ℕ) (q : LI u N) (root : Plaquette n → ℕ) :
    Tree beta eta S A root (Embed u hu N q) =
      ((TE (Graph (p4Q2PZ37AXE_gamma (0 : Fin (q.1.val+1)) root q.2))).card : ℝ) *
        p4Q2PZ37AXE_labelWeight (0 : Fin (q.1.val+1)) q.2 beta eta S A /
          (Nat.factorial q.1.val : ℝ) := by
  unfold p4Q2PZ37AXK_treeTerm
  rw [p4Q2PZ37AXK_gamma_embed u hu N q root]
  rfl

theorem p4Q2PZ37AXK_local_sum (u : Finset (Plaquette n → ℕ))
    (hu : ∀ p ∈ u, Poly p) (N : ℕ) (root : Plaquette n → ℕ) :
    (∑ q : LI u N, Tree beta eta S A root (Embed u hu N q)) =
      ∑ m ∈ Finset.range N, Coeff u beta eta S A m root := by
  calc
    _ = ∑ j : Fin N, ∑ f : NR (0 : Fin (j.val+1)) → L u,
        Tree beta eta S A root (Embed u hu N ⟨j,f⟩) :=
      Fintype.sum_sigma' (fun j f => Tree beta eta S A root (Embed u hu N ⟨j,f⟩))
    _ = ∑ j : Fin N, Coeff u beta eta S A j.val root := by
      apply Finset.sum_congr rfl
      intro j _
      unfold p4Q2PZ37AXJ_coeff p4Q2PZ37AXE_rootedMajorant
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro f _
      rw [p4Q2PZ37AXK_tree_embed beta eta S A u hu N ⟨j,f⟩ root]
      simp only [Nat.add_sub_cancel]
    _ = _ := Fin.sum_univ_eq_sum_range (fun m => Coeff u beta eta S A m root) N

theorem p4Q2PZ37AXK_finite_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (root : Plaquette n → ℕ) (F : Finset (Idx n)) :
    (∑ x ∈ F, Tree beta eta S A root x) ≤ Real.exp (alpha * ((Supp root).card : ℝ)) := by
  let u := Labels F
  let N := Cut F
  let hu := p4Q2PZ37AXK_labels_poly F
  calc
    _ ≤ ∑ x ∈ (Finset.univ : Finset (LI u N)).map (Embed u hu N),
        Tree beta eta S A root x :=
      Finset.sum_le_sum_of_subset_of_nonneg (p4Q2PZ37AXK_cover F)
        (fun x _ _ => p4Q2PZ37AXK_tree_nonneg beta eta S A root x)
    _ = ∑ q : LI u N, Tree beta eta S A root (Embed u hu N q) := by
      rw [Finset.sum_map]
    _ = ∑ m ∈ Finset.range N, Coeff u beta eta S A m root :=
      p4Q2PZ37AXK_local_sum beta eta S A u hu N root
    _ ≤ _ := p4Q2PZ37AXJ_range_bound u beta eta S A alpha ha hbeta hu N root

theorem p4Q2PZ37AXK_tree_summable (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (root : Plaquette n → ℕ) :
    Summable (Tree beta eta S A root) := by
  exact summable_of_sum_le (p4Q2PZ37AXK_tree_nonneg beta eta S A root)
    (p4Q2PZ37AXK_finite_bound beta eta S A alpha ha hbeta root)

theorem p4Q2PZ37AXK_tree_tsum_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (root : Plaquette n → ℕ) :
    (∑' x : Idx n, Tree beta eta S A root x) ≤ Real.exp (alpha * ((Supp root).card : ℝ)) := by
  exact Real.tsum_le_of_sum_le (p4Q2PZ37AXK_tree_nonneg beta eta S A root)
    (p4Q2PZ37AXK_finite_bound beta eta S A alpha ha hbeta root)

def p4Q2PZ37AXK_signedActivity (p : Plaquette n → ℕ) : ℝ :=
  Activity beta p S A * Real.exp eta ^ (Supp p).card
local notation "Signed" => p4Q2PZ37AXK_signedActivity

theorem p4Q2PZ37AXK_abs_activity (p : Plaquette n → ℕ) :
    |Signed beta eta S A p| = Weight beta eta p S A := by
  unfold p4Q2PZ37AXK_signedActivity p4Q2PZ37AWW_weight
  rw [abs_mul,abs_of_nonneg (pow_nonneg (Real.exp_nonneg eta) _),Real.norm_eq_abs]

def p4Q2PZ37AXK_clusterTerm (root : Plaquette n → ℕ) (x : Idx n) : ℝ :=
  Ursell (Gamma root x) *
    (∏ v : NR (0 : Fin (x.1+1)), Signed beta eta S A (x.2 v).1) /
      (Nat.factorial x.1 : ℝ)
local notation "Cluster" => p4Q2PZ37AXK_clusterTerm

theorem p4Q2PZ37AXK_abs_cluster_eq (root : Plaquette n → ℕ) (x : Idx n) :
    |Cluster beta eta S A root x| =
      |Ursell (Gamma root x)| * LW beta eta S A x / (Nat.factorial x.1 : ℝ) := by
  unfold p4Q2PZ37AXK_clusterTerm p4Q2PZ37AXK_labelWeight
  rw [abs_div,abs_mul,Finset.abs_prod,abs_of_nonneg (show 0 ≤ (Nat.factorial x.1 : ℝ) by positivity)]
  simp only [p4Q2PZ37AXK_abs_activity]

theorem p4Q2PZ37AXK_abs_cluster_le (root : Plaquette n → ℕ) (x : Idx n) :
    |Cluster beta eta S A root x| ≤ Tree beta eta S A root x := by
  rw [p4Q2PZ37AXK_abs_cluster_eq]
  unfold p4Q2PZ37AXK_treeTerm
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (p4Q2PZ37AWZ_genuine_tree_graph_bound (Gamma root x))
    (p4Q2PZ37AXK_labelWeight_nonneg beta eta S A x)

theorem p4Q2PZ37AXK_cluster_finite_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (root : Plaquette n → ℕ) (F : Finset (Idx n)) :
    (∑ x ∈ F, |Cluster beta eta S A root x|) ≤ Real.exp (alpha * ((Supp root).card : ℝ)) := by
  refine le_trans (Finset.sum_le_sum (fun x _ => p4Q2PZ37AXK_abs_cluster_le beta eta S A root x)) ?_
  exact p4Q2PZ37AXK_finite_bound beta eta S A alpha ha hbeta root F

theorem p4Q2PZ37AXK_cluster_abs_summable (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (root : Plaquette n → ℕ) :
    Summable (fun x : Idx n => |Cluster beta eta S A root x|) := by
  exact summable_of_sum_le (fun _ => abs_nonneg _)
    (p4Q2PZ37AXK_cluster_finite_bound beta eta S A alpha ha hbeta root)

theorem p4Q2PZ37AXK_cluster_abs_tsum_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (root : Plaquette n → ℕ) :
    (∑' x : Idx n, |Cluster beta eta S A root x|) ≤ Real.exp (alpha * ((Supp root).card : ℝ)) := by
  exact Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
    (p4Q2PZ37AXK_cluster_finite_bound beta eta S A alpha ha hbeta root)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_Polymer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_Index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_LocalIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_labels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_label_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_labels_poly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_cutoff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_size_lt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_gamma
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_gamma_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_labelWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_labelWeight_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_treeTerm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_tree_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_tree_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_local_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_tree_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_tree_tsum_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_signedActivity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_abs_activity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_clusterTerm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_abs_cluster_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_abs_cluster_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_cluster_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_cluster_abs_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXK_cluster_abs_tsum_bound
