import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonBoundaryIndependentLocalExpectationLimitsV5_PZ37BBS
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
local notation "Single" => p4Q2PZ37AYY_single
local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bbtProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Step" => (fun (b : ℝ) (K : Cfg → ℝ) (e : IE) => R b (Singleton.singleton e : Finset IE) K)
local notation "NextJ" => (fun (J : Finset IE) (e : IE) =>
  ite (e ∈ J) (Finset.erase J e ∪ p4Q2PZ37AZC_neighbors e) J)
local notation "Coef" => (fun (t : NNReal) (n : ℕ) => ((Nat.factorial n : ℝ)⁻¹) * (t : ℝ)^n)
local notation "Wt" => (fun (S : Finset IE) (t : NNReal) (w : List IE) =>
  Real.exp (-((t : ℝ)*(Finset.card S : ℝ))) * Coef t (List.length w))

local notation "Mass" => (fun (S : Finset IE) (t : NNReal) (n : ℕ) =>
  Real.exp (-((Finset.card S : ℝ)*(t : ℝ))) * ((t : ℝ)^n / (Nat.factorial n : ℝ)))


local notation "Pad" => (fun (b : ℝ) (S : Finset IE) (H : Cfg → ℝ) (e : IE) =>
  ite (e ∈ S) (Step b H e) H)

theorem p4Q2PZ37BBT_agree (beta : ℝ) (S K J : Finset IE) (hk : K ⊆ S)
    (f : Cfg → ℝ) (hc : Continuous f) (hl : Local J f) (w : List IE)
    (safe : ∀ u v : List IE, w = u ++ v → u.foldl NextJ J ⊆ K) :
    w.foldl (Pad beta S) f = w.foldl (Step beta) f ∧
    Continuous (w.foldl (Step beta) f) ∧ Local K (w.foldl (Step beta) f) := by
  induction w generalizing J f with
  | nil =>
    have hJ : J ⊆ K := safe [] [] rfl
    exact ⟨rfl,hc,fun U V h => hl U V (fun e he => h e (hJ he))⟩
  | cons e w ih =>
    have hJ : J ⊆ K := safe [] (e :: w) rfl
    have hs : Local (NextJ J e) (R beta {e} f) := by
      change Local (if e ∈ J then J.erase e ∪ p4Q2PZ37AZC_neighbors e else J) (R beta {e} f)
      by_cases he : e ∈ J
      · rw [if_pos he]
        exact p4Q2PZ37BBG_single_support beta e J f hc hl
      · rw [if_neg he,p4Q2PZ37BBG_outside beta e J he f hc hl]
        exact hl
    have hstep : Pad beta S f e = Step beta f e := by
      change (if e ∈ S then R beta {e} f else f) = R beta {e} f
      by_cases he : e ∈ S
      · exact if_pos he
      · rw [if_neg he]
        exact (p4Q2PZ37BBG_outside beta e J (fun h => he (hk (hJ h))) f hc hl).symm
    rw [List.foldl_cons,List.foldl_cons,hstep]
    apply ih (NextJ J e) _ (p4Q2PZ37AZF_refresh_cont beta {e} f hc) hs
    intro u v h
    exact safe (e :: u) v (by rw [h]; rfl)

theorem p4Q2PZ37BBT_layer (S J : Finset IE) (r n : ℕ)
    (W : Finset (List IE))
    (hw : ∀ w ∈ W, w.length = n ∧ ∀ e ∈ w, e ∈ S)
    (hit : ∀ w ∈ W, ¬ (∀ u v : List IE, w = u ++ v → u.foldl NextJ J ⊆ Ball J r)) :
    W.card ≤ J.card * 18^r * (n.choose (r+1) * S.card^(n-(r+1))) := by
  obtain ⟨P,hc,hl,hm⟩ := p4Q2PZ37BBL_cover r J
  choose C hC hmem using p4Q2PZ37BBM_cover S n
  have sub : W ⊆ P.biUnion C := by
    intro w hw'
    obtain ⟨u,hu⟩ := not_forall.mp (hit w hw')
    obtain ⟨v,hv⟩ := not_forall.mp hu
    obtain ⟨he,hs⟩ := Classical.not_imp.mp hv
    obtain ⟨y,hy,hn⟩ := Finset.not_subset.mp hs
    obtain ⟨k,x,τ,hx,hy',⟨ht,hseq⟩,_⟩ := p4Q2PZ37BBK_ancestor J u y hy
    have hr : r < k := by
      by_contra! h
      apply hn
      rw [← hy']
      exact p4Q2PZ37AZG_ball_mono J k r h
        (p4Q2PZ37BBK_ball J u k x τ hx ⟨ht,hseq⟩)
    let p := List.ofFn (fun i : Fin (r+1) => x i.val)
    have hp : p ∈ P := hm x hx (fun i hi => (hseq i (lt_trans hi hr)).2.2)
    refine Finset.mem_biUnion.mpr ⟨p,hp,hmem p w (hw w hw').1 (hw w hw').2 ⟨τ,ht,?_⟩⟩
    intro i hi
    rw [hl p hp] at hi
    obtain ⟨hb,hg,_⟩ := hseq i (by omega)
    rw [he]
    refine ⟨by rw [List.length_append]; omega,?_⟩
    unfold p
    rw [List.getElem?_append_left hb,hg,List.getElem?_eq_getElem (by simpa using hi),
      List.getElem_ofFn]
  calc
    _ ≤ (P.biUnion C).card := Finset.card_le_card sub
    _ ≤ ∑ p ∈ P, (C p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, n.choose (r+1) * S.card^(n-(r+1)) := by
      apply Finset.sum_le_sum
      intro p hp
      simpa only [hl p hp] using hC p
    _ = P.card * (n.choose (r+1) * S.card^(n-(r+1))) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem p4Q2PZ37BBT_weight (S J : Finset IE) (r : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (I : Finset ℕ)
    (W : ℕ → Finset (List IE))
    (hw : ∀ j ∈ I, ∀ w ∈ W j, w.length = j+(r+1) ∧ ∀ e ∈ w, e ∈ S)
    (hit : ∀ j ∈ I, ∀ w ∈ W j, ¬ (∀ u v : List IE, w = u ++ v → u.foldl NextJ J ⊆ Ball J r)) :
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
  have h := p4Q2PZ37BBT_layer S J r (j+k) (W j) (hw j hj) (hit j hj)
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
theorem p4Q2PZ37BBT_cross (S J : Finset IE) (r N : ℕ) (t : NNReal)
    (B : ℕ → Finset (List IE))
    (hw : ∀ n, ∀ w ∈ B n, w.length = n ∧ ∀ e ∈ w, e ∈ S)
    (hit : ∀ n, ∀ w ∈ B n, ¬ (∀ u v : List IE, w = u ++ v → u.foldl NextJ J ⊆ Ball J r)) :
    (∑ n ∈ Finset.range (r+1+N), ((B n).card : ℝ) * Mass S t n) ≤
      (J.card : ℝ) * 18^r * ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ)) := by
  have hz : (∑ n ∈ Finset.range (r+1), ((B n).card : ℝ) * Mass S t n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have h := p4Q2PZ37BBT_layer S J r n (B n) (hw n) (hit n)
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn), zero_mul, mul_zero] at h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul]
  rw [Finset.sum_range_add, hz, zero_add]
  have h := p4Q2PZ37BBT_weight S J r t t.property (Finset.range N)
    (fun j => B (j+(r+1))) (fun j _ => hw _) (fun j _ => hit _)
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm (r+1) j]

theorem p4Q2PZ37BBT_bound (beta : ℝ) (S : Finset IE) (f : Cfg → ℝ)
    (M : ℝ) (hf : ∀ U, |f U| ≤ M) (w : List IE) (U : Cfg) :
    |w.foldl (Pad beta S) f U| ≤ M := by
  induction w generalizing f with
  | nil => exact hf U
  | cons e w ih =>
    rw [List.foldl_cons]
    apply ih
    intro V
    change |(if e ∈ S then R beta {e} f else f) V| ≤ M
    split
    · unfold p4Q2PZ37AZF_refresh
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ∫ _ : Cfg, M ∂Single beta {e} V := by
          apply norm_integral_le_of_norm_le (integrable_const M)
          filter_upwards [] with X
          rw [Real.norm_eq_abs]
          exact hf X
        _ = M := by simp
    · exact hf V

local notation "Mom" => (fun (b : ℝ) (S : Finset IE) (A : Cfg) (f g : Cfg → ℝ)
  (w : List IE) => ∫ U, List.foldl (Pad b S) f w U * g U ∂Single b S A)

theorem p4Q2PZ37BBT_word (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (J F S T : Finset IE) (A B : Cfg) (r d : ℕ)
    (hs : Ball (Ball J r ∪ F) d ⊆ S) (ht : Ball (Ball J r ∪ F) d ⊆ T)
    (f g : Cfg → ℝ) (hc : Continuous f) (hg : Continuous g)
    (hl : Local J f) (hlg : Local F g) (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hf : ∀ U, |f U| ≤ a) (hgb : ∀ U, |g U| ≤ b) (w : List IE) :
    |Mom beta S A f g w - Mom beta T B f g w| ≤
      2*(a*b)*((Ball J r ∪ F).card : ℝ)*((Q beta)^d * Q beta / (1-Q beta)) +
      (if (∀ u v : List IE, w = u ++ v → u.foldl NextJ J ⊆ Ball J r) then 0 else 2*(a*b)) := by
  have hbound (V : Finset IE) (U : Cfg) :
      |w.foldl (Pad beta V) f U * g U| ≤ a*b := by
    rw [abs_mul]
    exact mul_le_mul (p4Q2PZ37BBT_bound beta V f a hf w U) (hgb U) (abs_nonneg _) ha
  split
  next h =>
    rw [add_zero]
    have hk : Ball J r ⊆ Ball (Ball J r ∪ F) d :=
      (show Ball J r ⊆ Ball J r ∪ F from Finset.subset_union_left).trans
        (p4Q2PZ37AZG_ball_mono (Ball J r ∪ F) 0 d (Nat.zero_le d))
    obtain ⟨e1,hc1,hl1⟩ := p4Q2PZ37BBT_agree beta S (Ball J r) J (hk.trans hs) f hc hl w h
    have e2 := (p4Q2PZ37BBT_agree beta T (Ball J r) J (hk.trans ht) f hc hl w h).1
    have hprod : Local (Ball J r ∪ F) (fun U => w.foldl (Step beta) f U * g U) := by
      intro U V huv
      exact congrArg₂ (· * ·) (hl1 U V (fun i hi => huv i (Finset.mem_union_left _ hi)))
        (hlg U V (fun i hi => huv i (Finset.mem_union_right _ hi)))
    have hfg := hbound S
    rw [e1] at hfg
    change |(∫ U, w.foldl (Pad beta S) f U * g U ∂Single beta S A) -
      (∫ U, w.foldl (Pad beta T) f U * g U ∂Single beta T B)| ≤ _
    rw [e1,e2]
    exact p4Q2PZ37BBS_compare beta hb _ _ (hc1.mul hg) (a*b) (mul_nonneg ha hb')
      hfg hprod S T A B d hs ht
  next =>
    have hnorm (V : Finset IE) (X : Cfg) : |Mom beta V X f g w| ≤ a*b := by
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ∫ _ : Cfg, a*b ∂Single beta V X := by
          apply norm_integral_le_of_norm_le (integrable_const (a*b))
          filter_upwards [] with U
          rw [Real.norm_eq_abs]
          exact hbound V U
        _ = a*b := by simp
    have hq : Q beta < 1 := by unfold p4Q2PZ37AYV_rate; linarith only [hb]
    have h0 := p4Q2PZ37AYV_rate_nonneg beta
    have hden := sub_pos.mpr hq
    refine le_trans (abs_sub _ _) (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
    linarith only [hnorm S A,hnorm T B]

theorem p4Q2PZ37BBT_compare (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (J F S T : Finset IE) (A B : Cfg) (r d : ℕ)
    (hs : Ball (Ball J r ∪ F) d ⊆ S) (ht : Ball (Ball J r ∪ F) d ⊆ T)
    (f g : Cfg → ℝ) (hc : Continuous f) (hg : Continuous g)
    (hl : Local J f) (hlg : Local F g) (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hf : ∀ U, |f U| ≤ a) (hgb : ∀ U, |g U| ≤ b)
    (U : Finset IE) (t : NNReal) (N : ℕ) (W : ℕ → Finset (List IE))
    (hw : ∀ n, ∀ w ∈ W n, w.length = n ∧ ∀ e ∈ w, e ∈ U)
    (hcard : ∀ n, (W n).card = U.card^n) :
    |∑ n ∈ Finset.range (r+1+N), ∑ w ∈ W n,
      Mass U t n * (Mom beta S A f g w - Mom beta T B f g w)| ≤
      2*(a*b)*((Ball J r ∪ F).card : ℝ)*((Q beta)^d * Q beta / (1-Q beta)) +
      2*(a*b)*((J.card : ℝ) * 18^r * ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ))) := by
  let I := Finset.range (r+1+N)
  let P := fun w : List IE => ∀ u v : List IE, w = u ++ v → u.foldl NextJ J ⊆ Ball J r
  let Z := fun n => (W n).filter (fun w => ¬ P w)
  let C := 2*(a*b)*((Ball J r ∪ F).card : ℝ)*((Q beta)^d * Q beta / (1-Q beta))
  let D := 2*(a*b)
  let m := fun n : ℕ => Real.exp (-((U.card : ℝ)*(t : ℝ))) *
    (((U.card : ℝ)*(t : ℝ))^n / (n.factorial : ℝ))
  have hm : HasSum m 1 := p4Q2PZ37BBM_mass U.card t
  have hsum : (∑ n ∈ I, m n) ≤ 1 :=
    (hm.summable.sum_le_tsum I (fun n _ => by unfold m; positivity)).trans_eq hm.tsum_eq
  have hz := p4Q2PZ37BBT_cross U J r N t Z
    (fun n w h => hw n w (Finset.mem_filter.mp h).1)
    (fun _ _ h => (Finset.mem_filter.mp h).2)
  have hq : Q beta < 1 := by unfold p4Q2PZ37AYV_rate; linarith only [hb]
  have h0 := p4Q2PZ37AYV_rate_nonneg beta
  have hden := sub_pos.mpr hq
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_
    (add_le_add (mul_le_of_le_one_right hC hsum) (mul_le_mul_of_nonneg_left hz hD)))
  unfold I
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have hmass : 0 ≤ Mass U t n := by positivity
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans
    (show (∑ w ∈ W n, |Mass U t n * (Mom beta S A f g w - Mom beta T B f g w)|) ≤
      ∑ w ∈ W n, (Mass U t n*C + (if ¬ P w then Mass U t n*D else 0)) from ?_) ?_)
  · apply Finset.sum_le_sum
    intro w _
    rw [abs_mul,abs_of_nonneg hmass]
    have h := p4Q2PZ37BBT_word beta hb J F S T A B r d hs ht f g hc hg hl hlg a b ha hb' hf hgb w
    change _ ≤ C + (if P w then 0 else D) at h
    refine le_trans (mul_le_mul_of_nonneg_left h hmass) ?_
    by_cases hp : P w <;> simp [hp,mul_add]
  · rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
      nsmul_eq_mul,nsmul_eq_mul,hcard,Nat.cast_pow]
    unfold Z m
    rw [mul_pow (U.card : ℝ) (t : ℝ)]
    exact le_of_eq (by ring)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBT_agree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBT_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBT_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBT_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBT_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBT_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBT_compare
