import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonOrderedPrefixCountingV5_PZ37BBL
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 6000
local notation "IE" => IntegerHypercubicEdge
local notation "NextJ" => (fun (J : Finset IE) (e : IE) =>
  ite (e ∈ J) (Finset.erase J e ∪ p4Q2PZ37AZC_neighbors e) J)

/-- A finite cover for ordered embeddings. The two branches may overlap. -/
theorem p4Q2PZ37BBM_cover (S : Finset IE) (n : ℕ) (p : List IE) :
    ∃ C : Finset (List IE), C.card ≤ n.choose p.length * S.card^(n-p.length) ∧
      ∀ w : List IE, w.length = n → (∀ e ∈ w, e ∈ S) →
        (∃ τ : ℕ → ℕ, StrictMono τ ∧
          ∀ i < p.length, τ i < w.length ∧ w[τ i]? = p[i]?) → w ∈ C := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil =>
      refine ⟨{[]}, by simp, ?_⟩
      intro w hw _ _
      exact Finset.mem_singleton.mpr (List.length_eq_zero_iff.mp hw)
    | cons a p =>
      refine ⟨∅, by simp, ?_⟩
      rintro w hw _ ⟨τ,_,ht⟩
      have h := (ht 0 (Nat.zero_lt_succ _)).1
      omega
  | succ n ih =>
    obtain ⟨C,hC,hmem⟩ := ih p
    let U := S.biUnion (fun e => C.image (List.cons e))
    have hu : U.card ≤ S.card * (n.choose p.length * S.card^(n-p.length)) := by
      calc
        _ ≤ ∑ e ∈ S, (C.image (List.cons e)).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ S, n.choose p.length * S.card^(n-p.length) :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans hC)
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have skip (e : IE) (w : List IE) (hw : w.length = n)
        (he : ∀ f ∈ e :: w, f ∈ S) (τ : ℕ → ℕ) (hm : StrictMono τ)
        (ht : ∀ i < p.length, τ i < (e :: w).length ∧ (e :: w)[τ i]? = p[i]?)
        (hz : 0 < τ 0) : e :: w ∈ U := by
      refine Finset.mem_biUnion.mpr ⟨e,he e (List.mem_cons_self ..),
        Finset.mem_image.mpr ⟨w,?_,rfl⟩⟩
      refine hmem w hw (fun f hf => he f (List.mem_cons_of_mem _ hf))
        ⟨fun i => τ i - 1,?_,?_⟩
      · intro i j hij
        have h1 := hm hij
        have h2 := hm.monotone (Nat.zero_le i)
        change τ i - 1 < τ j - 1
        omega
      · intro i hi
        obtain ⟨hb,hg⟩ := ht i hi
        rw [List.length_cons] at hb
        have h2 := hm.monotone (Nat.zero_le i)
        rw [show τ i = (τ i - 1) + 1 by omega, List.getElem?_cons_succ] at hg
        exact ⟨by change τ i - 1 < w.length; omega,hg⟩
    cases p with
    | nil =>
      refine ⟨U,by simpa [pow_succ'] using hu,?_⟩
      intro w hw hS _
      cases w with
      | nil => simp at hw
      | cons e w =>
        exact skip e w (Nat.succ.inj hw) hS (fun i => i+1)
          (fun _ _ h => Nat.succ_lt_succ h) (fun i hi => (Nat.not_lt_zero i hi).elim)
          (Nat.zero_lt_succ _)
    | cons a p =>
      obtain ⟨D,hD,hsub⟩ := ih p
      refine ⟨U ∪ D.image (List.cons a),?_,?_⟩
      · apply le_trans (Finset.card_union_le _ _)
        apply le_trans (Nat.add_le_add hu (Finset.card_image_le.trans hD))
        rw [List.length_cons, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub]
        by_cases h : p.length < n
        · rw [show n - p.length = n - (p.length+1) + 1 by omega, pow_succ]
          exact le_of_eq (by ring)
        · rw [Nat.choose_eq_zero_of_lt (show n < p.length+1 by omega)]
          simp
      · rintro w hw hS ⟨τ,hm,ht⟩
        cases w with
        | nil => simp at hw
        | cons e w =>
          by_cases hz : τ 0 = 0
          · have he := (ht 0 (Nat.zero_lt_succ _)).2
            rw [hz] at he
            have hea : e = a := Option.some.inj he
            subst e
            apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨w,?_,rfl⟩
            refine hsub w (Nat.succ.inj hw) (fun f hf => hS f (List.mem_cons_of_mem _ hf))
              ⟨fun i => τ (i+1) - 1,?_,?_⟩
            · intro i j hij
              have h1 : τ (i+1) < τ (j+1) := hm (Nat.succ_lt_succ hij)
              have h2 : τ 0 < τ (i+1) := hm (Nat.zero_lt_succ i)
              change τ (i+1) - 1 < τ (j+1) - 1
              omega
            · intro i hi
              obtain ⟨hb,hg⟩ := ht (i+1) (Nat.succ_lt_succ hi)
              have h2 : τ 0 < τ (i+1) := hm (Nat.zero_lt_succ i)
              rw [List.length_cons] at hb
              rw [show τ (i+1) = (τ (i+1) - 1) + 1 by omega,
                List.getElem?_cons_succ, List.getElem?_cons_succ] at hg
              exact ⟨by change τ (i+1) - 1 < w.length; omega,hg⟩
          · exact Finset.mem_union_left _ (skip e w (Nat.succ.inj hw) hS τ hm ht
              (Nat.pos_of_ne_zero hz))

/-- Actual crossing words in a single layer, with no multiplicity premise. -/
theorem p4Q2PZ37BBM_layer (S J D : Finset IE) (r n : ℕ)
    (hd : Disjoint D (p4Q2PZ37AZG_ball J r)) (W : Finset (List IE))
    (hw : ∀ w ∈ W, w.length = n ∧ ∀ e ∈ w, e ∈ S)
    (hit : ∀ w ∈ W, ¬ Disjoint D (w.foldl NextJ J)) :
    W.card ≤ J.card * 18^r * (n.choose (r+1) * S.card^(n-(r+1))) := by
  apply p4Q2PZ37BBL_count J D r hd W hit
  intro p hp
  obtain ⟨C,hC,hmem⟩ := p4Q2PZ37BBM_cover S n p
  rw [hp] at hC hmem
  apply le_trans _ hC
  apply Finset.card_le_card
  intro w h
  obtain ⟨hW,ht⟩ := Finset.mem_filter.mp h
  exact hmem w (hw w hW).1 (hw w hW).2 ht

/-- Total scalar mass of normalized word layers. -/
theorem p4Q2PZ37BBM_mass (m t : ℝ) :
    HasSum (fun j : ℕ => Real.exp (-(m*t)) * ((m*t)^j / (j.factorial : ℝ))) 1 := by
  have h : HasSum (fun j : ℕ => (m*t)^j / (j.factorial : ℝ)) (Real.exp (m*t)) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (m*t))
  simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using
    h.mul_left (Real.exp (-(m*t)))

/-- After the first r+1 selected updates, sum over arbitrary free lengths.
    Every finite collection of crossing layers has a volume-free bound. -/
theorem p4Q2PZ37BBM_weight (S J D : Finset IE) (r : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hd : Disjoint D (p4Q2PZ37AZG_ball J r)) (I : Finset ℕ)
    (W : ℕ → Finset (List IE))
    (hw : ∀ j ∈ I, ∀ w ∈ W j, w.length = j+(r+1) ∧ ∀ e ∈ w, e ∈ S)
    (hit : ∀ j ∈ I, ∀ w ∈ W j, ¬ Disjoint D (w.foldl NextJ J)) :
    (∑ j ∈ I, ((W j).card : ℝ) * (Real.exp (-((S.card : ℝ)*t)) *
      (t^(j+(r+1)) / ((j+(r+1)).factorial : ℝ)))) ≤
      (J.card : ℝ) * 18^r * (t^(r+1) / ((r+1).factorial : ℝ)) := by
  let k := r+1
  let c : ℝ := (J.card : ℝ) * 18^r * (t^k / (k.factorial : ℝ))
  let f := fun j : ℕ => Real.exp (-((S.card : ℝ)*t)) *
    (((S.card : ℝ)*t)^j / (j.factorial : ℝ))
  have hs : HasSum f 1 := p4Q2PZ37BBM_mass S.card t
  have hsum : (∑ j ∈ I, f j) ≤ 1 := by
    exact (hs.summable.sum_le_tsum I (fun j _ => by unfold f; positivity)).trans_eq hs.tsum_eq
  apply le_trans _ (mul_le_of_le_one_right (show 0 ≤ c by unfold c; positivity) hsum)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h := p4Q2PZ37BBM_layer S J D r (j+k) hd (W j) (hw j hj) (hit j hj)
  change (W j).card ≤ J.card * 18^r * ((j+k).choose k * S.card^(j+k-k)) at h
  rw [Nat.add_sub_cancel] at h
  have hcast : ((W j).card : ℝ) ≤ (J.card : ℝ) * 18^r *
      (((j+k).choose k : ℝ) * (S.card : ℝ)^j) := by exact_mod_cast h
  refine le_trans (mul_le_mul_of_nonneg_right hcast ?_) ?_
  · positivity
  have he := Nat.choose_mul_factorial_mul_factorial (show k ≤ j+k by omega)
  rw [Nat.add_sub_cancel] at he
  have he' : ((j+k).choose k : ℝ) * k.factorial * j.factorial = (j+k).factorial := by
    exact_mod_cast he
  change _ * (Real.exp (-((S.card : ℝ)*t)) * (t^(j+k) / ((j+k).factorial : ℝ))) ≤ c * f j
  unfold c f
  rw [pow_add, mul_pow (S.card : ℝ) t]
  apply le_of_eq
  have hc : ((j+k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k ≤ j+k by omega)).ne'
  rw [← he']
  field_simp

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBM_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBM_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBM_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBM_weight
