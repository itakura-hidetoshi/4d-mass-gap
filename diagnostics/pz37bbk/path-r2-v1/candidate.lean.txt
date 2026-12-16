import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonPositiveSubseriesYoshidaMixingV5_PZ37BBJ
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Single" => p4Q2PZ37AYY_single
local notation "Step" => (fun (b : ℝ) (K : Cfg → ℝ) (e : IE) => R b (Singleton.singleton e : Finset IE) K)

local notation "NextJ" => (fun (J : Finset IE) (e : IE) =>
  ite (e ∈ J) (Finset.erase J e ∪ p4Q2PZ37AZC_neighbors e) J)
local notation "Nbr" => p4Q2PZ37AZC_neighbors

/-- Select only the updates which carry this ancestry. Times are zero-based. -/
theorem p4Q2PZ37BBK_ancestor (J : Finset IE) (w : List IE) (y : IE)
    (hy : y ∈ w.foldl NextJ J) :
    ∃ (n : ℕ) (x : ℕ → IE) (τ : ℕ → ℕ), x 0 ∈ J ∧ x n = y ∧
      (StrictMono τ ∧ ∀ i < n, τ i < w.length ∧ w[τ i]? = some (x i) ∧
    x (i+1) ∈ Nbr (x i)) ∧ (∀ i < n, x i ∈ (w.take (τ i)).foldl NextJ J) := by
  induction w generalizing J with
  | nil =>
    exact ⟨0, fun _ => y, id, hy, rfl, ⟨strictMono_id, fun i hi => (Nat.not_lt_zero i hi).elim⟩,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | cons e w ih =>
    obtain ⟨n,x,τ,hx,heq,⟨hm,hs⟩,ha⟩ := ih (NextJ J e) hy
    have lift (i : ℕ) (hi : i < n) :
        τ i + 1 < (e :: w).length ∧ (e :: w)[τ i + 1]? = some (x i) ∧
        x (i+1) ∈ Nbr (x i) := by
      obtain ⟨hb,hg,hn⟩ := hs i hi
      exact ⟨Nat.succ_lt_succ hb, by simp only [List.getElem?_cons_succ, hg], hn⟩
    have act (i : ℕ) (hi : i < n) :
        x i ∈ ((e :: w).take (τ i + 1)).foldl NextJ J := by
      rw [List.take_succ_cons, List.foldl_cons]
      exact ha i hi
    by_cases h : x 0 ∈ J
    · exact ⟨n,x,fun i => τ i + 1,h,heq,⟨fun _ _ hij => Nat.succ_lt_succ (hm hij),
        lift⟩,act⟩
    change x 0 ∈ (if e ∈ J then J.erase e ∪ Nbr e else J) at hx
    split at hx
    · rename_i hj
      have hn : x 0 ∈ Nbr e := (Finset.mem_union.mp hx).resolve_left
        (fun he => h (Finset.mem_erase.mp he).2)
      let z : ℕ → IE := fun i => Nat.casesOn (motive := fun _ => IE) i e x
      let σ : ℕ → ℕ := fun i => Nat.casesOn (motive := fun _ => ℕ) i 0 (fun j => τ j + 1)
      have mono : StrictMono σ := by
        intro i j hij
        cases j with
        | zero => exact (Nat.not_lt_zero i hij).elim
        | succ j =>
          cases i with
          | zero => exact Nat.zero_lt_succ _
          | succ i => exact Nat.succ_lt_succ (hm (Nat.lt_of_succ_lt_succ hij))
      refine ⟨n+1,z,σ,hj,heq,⟨mono,?_⟩,?_⟩
      · intro i hi
        cases i with
        | zero => exact ⟨Nat.zero_lt_succ _,rfl,hn⟩
        | succ i => exact lift i (Nat.lt_of_succ_lt_succ hi)
      · intro i hi
        cases i with
        | zero => exact hj
        | succ i => exact act i (Nat.lt_of_succ_lt_succ hi)
    · exact (h hx).elim

/-- Each selected update advances the interaction ball by at most one. -/
theorem p4Q2PZ37BBK_ball (J : Finset IE) (w : List IE) (n : ℕ)
    (x : ℕ → IE) (τ : ℕ → ℕ) (hx : x 0 ∈ J) (ht : (StrictMono τ ∧ ∀ i < n, τ i < w.length ∧ w[τ i]? = some (x i) ∧
    x (i+1) ∈ Nbr (x i))) :
    x n ∈ Ball J n := by
  have aux (k : ℕ) (hk : k ≤ n) : x k ∈ Ball J k := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      exact p4Q2PZ37AZG_neighbor_step J k (x k) (x (k+1))
        (ih (by omega)) (ht.2 k hk).2.2
  exact aux n le_rfl

/-- The lower bound applies to the selected path, even with unrelated updates. -/
theorem p4Q2PZ37BBK_reach (J D : Finset IE) (w : List IE) (r : ℕ)
    (hd : Disjoint D (Ball J r)) (hit : ¬ Disjoint D (w.foldl NextJ J)) :
    ∃ (n : ℕ) (x : ℕ → IE) (τ : ℕ → ℕ), r < n ∧ x 0 ∈ J ∧ x n ∈ D ∧
      (StrictMono τ ∧ ∀ i < n, τ i < w.length ∧ w[τ i]? = some (x i) ∧
    x (i+1) ∈ Nbr (x i)) ∧ (∀ i < n, x i ∈ (w.take (τ i)).foldl NextJ J) := by
  obtain ⟨y,hy,hf⟩ := Finset.not_disjoint_iff.mp hit
  obtain ⟨n,x,τ,hx,heq,ht,ha⟩ := p4Q2PZ37BBK_ancestor J w y hf
  have hD : x n ∈ D := heq.symm ▸ hy
  refine ⟨n,x,τ,?_,hx,hD,ht,ha⟩
  by_contra! hle
  exact Finset.disjoint_left.mp hd hD (p4Q2PZ37AZG_ball_mono J n r hle
    (p4Q2PZ37BBK_ball J w n x τ hx ht))

/-- A nonzero unrefreshed Wilson residual forces an ordered active path. -/
theorem p4Q2PZ37BBK_residual (beta : ℝ) (D S J : Finset IE) (hDS : D ⊆ S)
    (A : Cfg) (w : List IE) (hw : ∀ e ∈ w, e ∈ S) (r : ℕ)
    (hd : Disjoint D (Ball J r)) (H O : Cfg → ℝ)
    (hc : Continuous H) (hl : Local J H) (ho : Continuous O)
    (hne : (∫ U, w.foldl (Step beta) H U * O U ∂Single beta S A) ≠
      ∫ U, w.foldl (Step beta) H U * R beta D O U ∂Single beta S A) :
    ∃ (n : ℕ) (x : ℕ → IE) (τ : ℕ → ℕ), r < n ∧ x 0 ∈ J ∧ x n ∈ D ∧
      (StrictMono τ ∧ ∀ i < n, τ i < w.length ∧ w[τ i]? = some (x i) ∧
    x (i+1) ∈ Nbr (x i)) ∧ (∀ i < n, x i ∈ (w.take (τ i)).foldl NextJ J) := by
  apply p4Q2PZ37BBK_reach J D w r hd
  intro hsep
  obtain ⟨hK,hJ,_⟩ := p4Q2PZ37BBI_active beta S A w hw J H hc hl
  let K := w.foldl (Step beta) H
  have h := p4Q2PZ37AZF_refresh_invariance beta D S hDS A
    (fun U => K U * O U) (hK.mul ho)
  have eq : R beta D (fun U => K U * O U) = (fun U => K U * R beta D O U) :=
    funext (p4Q2PZ37AZF_refresh_product beta D (w.foldl NextJ J) hsep O K ho hK hJ)
  rw [eq] at h
  exact hne h.symm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBK_ancestor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBK_ball
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBK_reach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBK_residual
