import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonOrderedActivePathsV5_PZ37BBK
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
local notation "IE" => IntegerHypercubicEdge
local notation "Nbr" => p4Q2PZ37AZC_neighbors

theorem p4Q2PZ37BBL_degree (e : IE) : (Nbr e).card ≤ 18 := by
  let S := p4Q2PZ37AYE_support (p4Q2PZ37AYE_incident {e})
  change (S.erase e).card ≤ 18
  apply le_trans _ (p4Q2PZ37AYU_row_count e S)
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro f hf
  obtain ⟨p,hp,hf'⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hf).2
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hf'⟩⟩

/-- The cover contains only the ordered labels of updates, without the last target. -/
theorem p4Q2PZ37BBL_cover (n : ℕ) (J : Finset IE) :
    ∃ P : Finset (List IE), P.card ≤ J.card * 18^n ∧
      (∀ p ∈ P, p.length = n+1) ∧
      ∀ x : ℕ → IE, x 0 ∈ J → (∀ i < n, x (i+1) ∈ Nbr (x i)) →
        List.ofFn (fun i : Fin (n+1) => x i.val) ∈ P := by
  induction n generalizing J with
  | zero =>
    refine ⟨J.image (fun e => [e]), by rw [pow_zero, Nat.mul_one]; exact Finset.card_image_le, ?_, ?_⟩
    · intro p hp
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
      rfl
    · intro x hx _
      exact Finset.mem_image.mpr ⟨x 0,hx,by simp [List.ofFn_succ]⟩
  | succ n ih =>
    choose P hcard hlen hmem using ih
    let Q := fun e : IE => (P (Nbr e)).image (List.cons e)
    refine ⟨J.biUnion Q, ?_, ?_, ?_⟩
    · calc
        _ ≤ ∑ e ∈ J, (Q e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ J, 18 * 18^n := by
          apply Finset.sum_le_sum
          intro e _
          exact Finset.card_image_le.trans ((hcard (Nbr e)).trans
            (Nat.mul_le_mul_right _ (p4Q2PZ37BBL_degree e)))
        _ = J.card * 18^(n+1) := by rw [Finset.sum_const, smul_eq_mul, pow_succ']
    · intro p hp
      obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
      exact congrArg Nat.succ (hlen (Nbr e) q hq)
    · intro x hx hn
      apply Finset.mem_biUnion.mpr
      refine ⟨x 0,hx,?_⟩
      rw [List.ofFn_succ]
      exact Finset.mem_image.mpr ⟨_, hmem (Nbr (x 0)) (fun i => x (i+1))
        (hn 0 (Nat.zero_lt_succ _)) (fun i hi => hn (i+1) (Nat.succ_lt_succ hi)), rfl⟩

local notation "NextJ" => (fun (J : Finset IE) (e : IE) =>
  ite (e ∈ J) (Finset.erase J e ∪ p4Q2PZ37AZC_neighbors e) J)
/-- Only the first r+1 updates are needed to witness crossing the r-ball. -/
theorem p4Q2PZ37BBL_prefix (J D : Finset IE) (r : ℕ)
    (hd : Disjoint D (p4Q2PZ37AZG_ball J r)) :
    ∃ P : Finset (List IE), P.card ≤ J.card * 18^r ∧
      (∀ p ∈ P, p.length = r+1) ∧
      ∀ w : List IE, ¬ Disjoint D (w.foldl NextJ J) →
        ∃ p ∈ P, ∃ τ : ℕ → ℕ, StrictMono τ ∧
          ∀ i < r+1, τ i < w.length ∧ w[τ i]? = p[i]? := by
  obtain ⟨P,hc,hl,hm⟩ := p4Q2PZ37BBL_cover r J
  refine ⟨P,hc,hl,?_⟩
  intro w hit
  obtain ⟨n,x,τ,hr,hx,_,⟨ht,hs⟩,_⟩ := p4Q2PZ37BBK_reach J D w r hd hit
  refine ⟨_,hm x hx (fun i hi => (hs i (lt_trans hi hr)).2.2),τ,ht,?_⟩
  intro i hi
  obtain ⟨hb,hg,_⟩ := hs i (by omega)
  refine ⟨hb,?_⟩
  rw [hg, List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]

/-- Finite union bound for a family of crossing words. The per-pattern
    multiplicity is left explicit for the subsequent weighted summation. -/
theorem p4Q2PZ37BBL_count (J D : Finset IE) (r : ℕ)
    (hd : Disjoint D (p4Q2PZ37AZG_ball J r)) (W : Finset (List IE))
    (hit : ∀ w ∈ W, ¬ Disjoint D (w.foldl NextJ J)) (K : ℕ)
    (cap : ∀ p : List IE, p.length = r+1 →
      (W.filter (fun w => ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∀ i < r+1, τ i < w.length ∧ w[τ i]? = p[i]?)).card ≤ K) :
    W.card ≤ J.card * 18^r * K := by
  obtain ⟨P,hc,hl,hm⟩ := p4Q2PZ37BBL_prefix J D r hd
  let Q := fun p : List IE => W.filter (fun w => ∃ τ : ℕ → ℕ, StrictMono τ ∧
    ∀ i < r+1, τ i < w.length ∧ w[τ i]? = p[i]?)
  have sub : W ⊆ P.biUnion Q := by
    intro w hw
    obtain ⟨p,hp,ht⟩ := hm w (hit w hw)
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hw,ht⟩⟩
  calc
    _ ≤ (P.biUnion Q).card := Finset.card_le_card sub
    _ ≤ ∑ p ∈ P, (Q p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, K := Finset.sum_le_sum (fun p hp => cap p (hl p hp))
    _ = P.card * K := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right K hc

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBL_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBL_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBL_prefix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBL_count
