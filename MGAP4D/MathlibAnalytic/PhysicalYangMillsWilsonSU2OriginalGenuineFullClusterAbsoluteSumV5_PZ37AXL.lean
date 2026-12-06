import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineInfiniteRootedClusterSumV5_PZ37AXK
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! Absolute summability of the full labelled nonempty genuine cluster
series, with the root activity restored and the exact (m+1)! denominator.
Every finite family is bounded using AXK rooted bounds and AWW finite
weighted polymer bounds over physical plaquettes. This gives the
analytic prerequisite for a partition-log identity, not that identity. -/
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
local notation "P" => p4Q2PZ37AXK_Polymer
local notation "Idx" => p4Q2PZ37AXK_Index
local notation "NR" => p4Q2PZ37AXB_Nonroot
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Weight" => p4Q2PZ37AWW_weight
local notation "Scale" => p4Q2PZ37AWW_scale
local notation "Signed" => p4Q2PZ37AXK_signedActivity
local notation "Cluster" => p4Q2PZ37AXK_clusterTerm
local notation "Gamma" => p4Q2PZ37AXK_gamma
local notation "Ursell" => p4Q2PZ37AWY_clusterCoefficient

abbrev p4Q2PZ37AXL_RootIndex (n : ℕ) [NeZero n] := P n × Idx n
local notation "RI" => p4Q2PZ37AXL_RootIndex

abbrev p4Q2PZ37AXL_FullIndex (n : ℕ) [NeZero n] :=
  Σ m : ℕ, Fin (m+1) → P n
local notation "FI" => p4Q2PZ37AXL_FullIndex

variable {n : ℕ} [NeZero n]

def p4Q2PZ37AXL_assemble (q : RI n) (v : Fin (q.2.1+1)) : P n :=
  if h : v = 0 then q.1 else q.2.2 ⟨v,h⟩
local notation "Assemble" => p4Q2PZ37AXL_assemble

def p4Q2PZ37AXL_fullEquiv (n : ℕ) [NeZero n] : RI n ≃ FI n where
  toFun q := ⟨q.2.1,Assemble q⟩
  invFun y := (y.2 0,⟨y.1,fun v => y.2 v.1⟩)
  left_inv := by
    rintro ⟨p,m,f⟩
    apply Prod.ext
    · simp [p4Q2PZ37AXL_assemble]
    · change (⟨m,fun v : NR (0 : Fin (m+1)) => Assemble (p,⟨m,f⟩) v.1⟩ : Idx n) = ⟨m,f⟩
      refine congrArg (fun g : NR (0 : Fin (m+1)) → P n => (⟨m,g⟩ : Idx n)) ?_
      funext v
      simp [p4Q2PZ37AXL_assemble,v.2]
  right_inv := by
    rintro ⟨m,f⟩
    change (⟨m,Assemble (f 0,⟨m,fun v : NR (0 : Fin (m+1)) => f v.1⟩)⟩ : FI n) = ⟨m,f⟩
    refine congrArg (fun g : Fin (m+1) → P n => (⟨m,g⟩ : FI n)) ?_
    funext v
    by_cases h : v = (0 : Fin (m+1))
    · subst v
      simp [p4Q2PZ37AXL_assemble]
    · simp [p4Q2PZ37AXL_assemble,h]

theorem p4Q2PZ37AXL_assemble_gamma (q : RI n) :
    (fun v => (Assemble q v).1) = Gamma q.1.1 q.2 := by
  rcases q with ⟨p,m,f⟩
  funext v
  by_cases h : v = (0 : Fin (m+1))
  · simp [p4Q2PZ37AXL_assemble,p4Q2PZ37AXK_gamma,h]
  · simp [p4Q2PZ37AXL_assemble,p4Q2PZ37AXK_gamma,h]

variable (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)

theorem p4Q2PZ37AXL_activity_product (q : RI n) :
    (∏ v : Fin (q.2.1+1), Signed beta eta S A (Assemble q v).1) =
      Signed beta eta S A q.1.1 *
        ∏ v : NR (0 : Fin (q.2.1+1)), Signed beta eta S A (q.2.2 v).1 := by
  let f := fun v : Fin (q.2.1+1) => Signed beta eta S A (Assemble q v).1
  have hz : f 0 = Signed beta eta S A q.1.1 := by
    simp [f,p4Q2PZ37AXL_assemble]
  have hn : (∏ v ∈ (Finset.univ : Finset (Fin (q.2.1+1))).erase 0, f v) =
      ∏ v : NR (0 : Fin (q.2.1+1)), Signed beta eta S A (q.2.2 v).1 := by
    calc
      _ = ∏ v : NR (0 : Fin (q.2.1+1)), f v.1 :=
        Finset.prod_subtype _ (fun v => by simp) f
      _ = _ := by
        apply Finset.prod_congr rfl
        intro v _
        simp [f,p4Q2PZ37AXL_assemble,v.2]
  change (∏ v, f v) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ 0),hz,hn]

def p4Q2PZ37AXL_rootTerm (q : RI n) : ℝ :=
  Signed beta eta S A q.1.1 * Cluster beta eta S A q.1.1 q.2 /
    (q.2.1+1 : ℕ)
local notation "RootTerm" => p4Q2PZ37AXL_rootTerm

def p4Q2PZ37AXL_fullTerm (y : FI n) : ℝ :=
  Ursell (fun v => (y.2 v).1) *
    (∏ v : Fin (y.1+1), Signed beta eta S A (y.2 v).1) /
      (Nat.factorial (y.1+1) : ℝ)
local notation "FullTerm" => p4Q2PZ37AXL_fullTerm

theorem p4Q2PZ37AXL_full_transport (q : RI n) :
    FullTerm beta eta S A (p4Q2PZ37AXL_fullEquiv n q) = RootTerm beta eta S A q := by
  change Ursell (fun v => (Assemble q v).1) *
    (∏ v : Fin (q.2.1+1), Signed beta eta S A (Assemble q v).1) /
      (Nat.factorial (q.2.1+1) : ℝ) = _
  rw [p4Q2PZ37AXL_assemble_gamma q,p4Q2PZ37AXL_activity_product beta eta S A q]
  unfold p4Q2PZ37AXL_rootTerm p4Q2PZ37AXK_clusterTerm
  rw [Nat.factorial_succ,Nat.cast_mul,← mul_div_assoc,div_div]
  ring

theorem p4Q2PZ37AXL_root_abs_le (q : RI n) :
    |RootTerm beta eta S A q| ≤
      Weight beta eta q.1.1 S A * |Cluster beta eta S A q.1.1 q.2| := by
  unfold p4Q2PZ37AXL_rootTerm
  have hd : (1 : ℝ) ≤ ((q.2.1+1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ q.2.1+1 by omega)
  rw [abs_div,abs_mul,p4Q2PZ37AXK_abs_activity,
    abs_of_nonneg (show 0 ≤ ((q.2.1+1 : ℕ) : ℝ) by positivity)]
  exact div_le_self (mul_nonneg (p4Q2PZ37AWW_weight_nonneg beta eta q.1.1 S A)
    (abs_nonneg _)) hd

theorem p4Q2PZ37AXL_polymer_finite_bound (theta : ℝ)
    (h : 400 * Scale beta theta < 1)
    (u : Finset (Plaquette n → ℕ)) (hu : ∀ p ∈ u, Poly p) :
    (∑ p ∈ u, Weight beta theta p S A) ≤
      (Fintype.card (Plaquette n) : ℝ) * (Scale beta theta / (1 - 400 * Scale beta theta)) := by
  let w := fun p : Plaquette n → ℕ => Weight beta theta p S A
  let b := Scale beta theta / (1 - 400 * Scale beta theta)
  calc
    _ ≤ ∑ p ∈ u, ∑ v : Plaquette n, if v ∈ Supp p then w p else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨v,hv⟩ := (hu p hp).1
      have hn : ∀ x : Plaquette n, 0 ≤ (if x ∈ Supp p then w p else 0) := by
        intro x
        split
        · exact p4Q2PZ37AWW_weight_nonneg beta theta p S A
        · exact le_refl 0
      calc
        w p = (if v ∈ Supp p then w p else 0) := (if_pos hv).symm
        _ ≤ _ := Finset.single_le_sum (fun x _ => hn x) (Finset.mem_univ v)
    _ = ∑ v : Plaquette n, ∑ p ∈ u.filter (fun p => v ∈ Supp p), w p := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ _v : Plaquette n, b := by
      apply Finset.sum_le_sum
      intro v _
      exact p4Q2PZ37AWW_rooted_finite_bound beta theta v h
        (u.filter (fun p => v ∈ Supp p))
        (fun p hp => ⟨hu p (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩) S A
    _ = _ := by simp [b]

theorem p4Q2PZ37AXL_root_finite_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha)
    (F : Finset (RI n)) :
    (∑ q ∈ F, |RootTerm beta eta S A q|) ≤
      (Fintype.card (Plaquette n) : ℝ) * (alpha / 21) := by
  let u := F.image Prod.fst
  let t := F.image Prod.snd
  have hsub : F ⊆ u.product t := by
    intro q hq
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hq,
      Finset.mem_image_of_mem Prod.snd hq⟩
  let w := fun p : P n => Weight beta eta p.1 S A
  let c := fun p : P n => Real.exp (alpha * ((Supp p.1).card : ℝ))
  obtain ⟨hs,hc⟩ := p4Q2PZ37AWX_numerical_criterion beta (alpha+eta) alpha ha hbeta
  calc
    _ ≤ ∑ q ∈ F, w q.1 * |Cluster beta eta S A q.1.1 q.2| :=
      Finset.sum_le_sum (fun q _ => p4Q2PZ37AXL_root_abs_le beta eta S A q)
    _ ≤ ∑ q ∈ u.product t, w q.1 * |Cluster beta eta S A q.1.1 q.2| := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro q _ _
      exact mul_nonneg (p4Q2PZ37AWW_weight_nonneg beta eta q.1.1 S A) (abs_nonneg _)
    _ = ∑ p ∈ u, w p * (∑ x ∈ t, |Cluster beta eta S A p.1 x|) := by
      calc
        _ = ∑ p ∈ u, ∑ x ∈ t, w p * |Cluster beta eta S A p.1 x| :=
          Finset.sum_product u t (fun q : RI n => w q.1 * |Cluster beta eta S A q.1.1 q.2|)
        _ = _ := by simp only [Finset.mul_sum]
    _ ≤ ∑ p ∈ u, w p * c p := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left
        (p4Q2PZ37AXK_cluster_finite_bound beta eta S A alpha ha hbeta p.1 t)
        (p4Q2PZ37AWW_weight_nonneg beta eta p.1 S A)
    _ = ∑ p ∈ u, Weight beta (alpha+eta) p.1 S A := by
      apply Finset.sum_congr rfl
      intro p _
      exact p4Q2PZ37AXA_weight_split beta alpha eta p.1 S A
    _ = ∑ p ∈ u.image Subtype.val, Weight beta (alpha+eta) p S A := by
      symm
      exact Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
    _ ≤ (Fintype.card (Plaquette n) : ℝ) *
        (Scale beta (alpha+eta) / (1 - 400 * Scale beta (alpha+eta))) := by
      apply p4Q2PZ37AXL_polymer_finite_bound beta S A (alpha+eta) hs
      intro p hp
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
      exact q.2
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hc]) (by positivity)

theorem p4Q2PZ37AXL_root_abs_summable (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha) :
    Summable (fun q : RI n => |RootTerm beta eta S A q|) := by
  exact summable_of_sum_le (fun _ => abs_nonneg _)
    (p4Q2PZ37AXL_root_finite_bound beta eta S A alpha ha hbeta)

theorem p4Q2PZ37AXL_root_abs_tsum_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha) :
    (∑' q : RI n, |RootTerm beta eta S A q|) ≤
      (Fintype.card (Plaquette n) : ℝ) * (alpha / 21) := by
  exact Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
    (p4Q2PZ37AXL_root_finite_bound beta eta S A alpha ha hbeta)

theorem p4Q2PZ37AXL_full_abs_summable (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha) :
    Summable (fun y : FI n => |FullTerm beta eta S A y|) := by
  apply (p4Q2PZ37AXL_fullEquiv n).summable_iff.mp
  change Summable (fun q : RI n => |FullTerm beta eta S A (p4Q2PZ37AXL_fullEquiv n q)|)
  simpa only [p4Q2PZ37AXL_full_transport] using
    p4Q2PZ37AXL_root_abs_summable beta eta S A alpha ha hbeta

theorem p4Q2PZ37AXL_full_abs_tsum_bound (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha) :
    (∑' y : FI n, |FullTerm beta eta S A y|) ≤
      (Fintype.card (Plaquette n) : ℝ) * (alpha / 21) := by
  calc
    _ = ∑' q : RI n, |FullTerm beta eta S A (p4Q2PZ37AXL_fullEquiv n q)| :=
      ((p4Q2PZ37AXL_fullEquiv n).tsum_eq (fun y => |FullTerm beta eta S A y|)).symm
    _ = ∑' q : RI n, |RootTerm beta eta S A q| :=
      tsum_congr (fun q => congrArg abs (p4Q2PZ37AXL_full_transport beta eta S A q))
    _ ≤ _ := p4Q2PZ37AXL_root_abs_tsum_bound beta eta S A alpha ha hbeta

theorem p4Q2PZ37AXL_full_summable (alpha : ℝ) (ha : 0 < alpha)
    (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha) :
    Summable (FullTerm beta eta S A) := by
  apply Summable.of_norm
  simpa only [Real.norm_eq_abs] using
    p4Q2PZ37AXL_full_abs_summable beta eta S A alpha ha hbeta

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_RootIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_FullIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_assemble
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_fullEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_assemble_gamma
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_activity_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_rootTerm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_fullTerm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_full_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_root_abs_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_polymer_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_root_finite_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_root_abs_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_root_abs_tsum_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_full_abs_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_full_abs_tsum_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXL_full_summable
