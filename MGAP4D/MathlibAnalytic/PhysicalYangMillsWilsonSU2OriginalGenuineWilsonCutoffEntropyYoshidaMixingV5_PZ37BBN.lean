import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonOrderedCrossingMassV5_PZ37BBM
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
local instance bbnProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

/-- Exact finite alphabet layers, including the empty word. -/
theorem p4Q2PZ37BBN_words (S : Finset IE) (n : ℕ) :
    ∃ W : Finset (List IE), W.card = S.card^n ∧
      ∀ w ∈ W, w.length = n ∧ ∀ e ∈ w, e ∈ S := by
  induction n with
  | zero => exact ⟨{[]}, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨W,hc,hw⟩ := ih
    let f : IE × List IE → List IE := fun p => p.1 :: p.2
    have hf : Function.Injective f := by
      rintro ⟨a,u⟩ ⟨b,v⟩ h
      change a :: u = b :: v at h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      rfl
    refine ⟨(S ×ˢ W).image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hf, Finset.card_product, hc, pow_succ']
    · intro w h
      obtain ⟨⟨e,v⟩,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨he,hv⟩ := Finset.mem_product.mp hp
      obtain ⟨hl,hs⟩ := hw v hv
      change (e :: v).length = n+1 ∧ ∀ a ∈ e :: v, a ∈ S
      refine ⟨congrArg Nat.succ hl, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | h'
      · exact he
      · exact hs a h'

/-- Uniform crossing bound on every initial segment of degrees. -/
theorem p4Q2PZ37BBN_cross (S J D : Finset IE) (r N : ℕ) (t : NNReal)
    (hd : Disjoint D (Ball J r)) (B : ℕ → Finset (List IE))
    (hw : ∀ n, ∀ w ∈ B n, w.length = n ∧ ∀ e ∈ w, e ∈ S)
    (hit : ∀ n, ∀ w ∈ B n, ¬ Disjoint D (w.foldl NextJ J)) :
    (∑ n ∈ Finset.range (r+1+N), ((B n).card : ℝ) * Mass S t n) ≤
      (J.card : ℝ) * 18^r * ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ)) := by
  have hz : (∑ n ∈ Finset.range (r+1), ((B n).card : ℝ) * Mass S t n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have h := p4Q2PZ37BBM_layer S J D r n hd (B n) (hw n) (hit n)
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn), zero_mul, mul_zero] at h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul]
  rw [Finset.sum_range_add, hz, zero_add]
  have h := p4Q2PZ37BBM_weight S J D r t t.property hd (Finset.range N)
    (fun j => B (j+(r+1))) (fun j _ => hw _) (fun j _ => hit _)
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm (r+1) j]

/-- Choose separated words with a quantitative error for the omitted layers. -/
theorem p4Q2PZ37BBN_cutoff (S J D : Finset IE) (r N : ℕ) (t : NNReal)
    (hd : Disjoint D (Ball J r)) :
    ∃ W : Finset (List IE), (∀ w ∈ W, ∀ e ∈ w, e ∈ S) ∧
      (∀ w ∈ W, Disjoint D (w.foldl NextJ J)) ∧
      1 - (∑ w ∈ W, Wt S t w) ≤
        1 - (∑ n ∈ Finset.range (r+1+N), Real.exp (-((S.card : ℝ)*(t : ℝ))) *
          (((S.card : ℝ)*(t : ℝ))^n / (n.factorial : ℝ))) +
        (J.card : ℝ) * 18^r * ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ)) := by
  choose U hc hu using p4Q2PZ37BBN_words S
  let P := fun w : List IE => Disjoint D (w.foldl NextJ J)
  let A := fun n => (U n).filter P
  let B := fun n => (U n).filter (fun w => ¬ P w)
  let I := Finset.range (r+1+N)
  have ha (n) (w) (h : w ∈ A n) := hu n w (Finset.mem_filter.mp h).1
  have hb (n) (w) (h : w ∈ B n) := hu n w (Finset.mem_filter.mp h).1
  have bound := p4Q2PZ37BBN_cross S J D r N t hd B hb
    (fun _ _ h => (Finset.mem_filter.mp h).2)
  refine ⟨I.biUnion A, ?_, ?_, ?_⟩
  · intro w h
    obtain ⟨n,_,hw⟩ := Finset.mem_biUnion.mp h
    exact (ha n w hw).2
  · intro w h
    obtain ⟨n,_,hw⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hw).2
  · have dis : (I : Set ℕ).PairwiseDisjoint A := by
      intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun w h1 h2 =>
        hij ((ha i w h1).1.symm.trans (ha j w h2).1)
    have eq : (∑ w ∈ I.biUnion A, Wt S t w) + (∑ n ∈ I, ((B n).card : ℝ) * Mass S t n) =
        ∑ n ∈ I, Real.exp (-((S.card : ℝ)*(t : ℝ))) *
          (((S.card : ℝ)*(t : ℝ))^n / (n.factorial : ℝ)) := by
      rw [Finset.sum_biUnion dis, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      have e : (∑ w ∈ A n, Wt S t w) = ∑ _w ∈ A n, Mass S t n := by
        apply Finset.sum_congr rfl
        intro w hw
        change Real.exp (-((t : ℝ)*(S.card : ℝ))) *
          (((w.length.factorial : ℝ)⁻¹) * (t : ℝ)^w.length) = _
        rw [(ha n w hw).1, mul_comm (t : ℝ) (S.card : ℝ)]
        ring
      have ce : ((A n).card : ℝ) + ((B n).card : ℝ) = (S.card : ℝ)^n := by
        exact_mod_cast (show (A n).card + (B n).card = S.card^n from
          by rw [← hc n]; exact Finset.card_filter_add_card_filter_not P)
      rw [e, Finset.sum_const, nsmul_eq_mul, ← add_mul, ce, mul_pow (S.card : ℝ) (t : ℝ)]
      ring
    dsimp only [I] at eq ⊢
    linarith only [eq, bound]

/-- Unrefreshed Wilson mixing with no arbitrary finite word set or volume factor
    in the propagation term. The ball must fit in the finite volume. -/
theorem p4Q2PZ37BBN_entropy_yoshida (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (hm : (∫ U, u U ∂Single beta S A) = 1)
    (hp : Integrable (fun U => Psi (u U)) (Single beta S A)) (t : NNReal)
    (F : Finset IE) (d : ℕ) (hD : Ball F d ⊆ S) (hq : Q beta < 1)
    (O : Cfg → ℝ) (hOc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ U, |O U| ≤ M) (hlocO : Local F O)
    (J : Finset IE) (H : Cfg → ℝ) (hc : Continuous H) (hl : Local J H)
    (hi : H =ᵐ[Single beta S A] (fun U => u U))
    (r : ℕ) (hd : Disjoint (Ball F d) (Ball J r)) :
    |(∫ U, T1 beta S A t u U * O U ∂Single beta S A) -
      (∫ U, O U ∂Single beta S A)| ≤
    min (M * (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
        Real.exp (-(7/40 : ℝ)*(t : ℝ))))
      (2*M * ((J.card : ℝ) * 18^r * ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ))) +
       ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
         Real.exp (-(7/40 : ℝ)*(t : ℝ)))) := by
  let a := fun n : ℕ => Real.exp (-((S.card : ℝ)*(t : ℝ))) *
    (((S.card : ℝ)*(t : ℝ))^n / (n.factorial : ℝ))
  let c := (J.card : ℝ) * 18^r * ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ))
  let z := ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
    (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
      Real.exp (-(7/40 : ℝ)*(t : ℝ)))
  have hs : HasSum a 1 := p4Q2PZ37BBM_mass S.card t
  have ht : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (r+1+N), a n) atTop (𝓝 1) :=
    hs.tendsto_sum_nat.comp (show Tendsto (fun N : ℕ => r+1+N) atTop atTop from
      tendsto_atTop_mono (fun N => Nat.le_add_left N (r+1)) tendsto_id)
  have lim : Tendsto (fun N : ℕ => 2*M * (1 -
      (∑ n ∈ Finset.range (r+1+N), a n) + c) + z) atTop (𝓝 (2*M*c+z)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).add_const c).const_mul (2*M)
    simpa only [sub_self, zero_add] using h.add_const z
  apply le_min
  · obtain ⟨W,hw,hsep,_⟩ := p4Q2PZ37BBN_cutoff S J (Ball F d) r 0 t hd
    exact (p4Q2PZ37BBJ_entropy_yoshida beta S hS hb A u hu hm hp t F d hD hq O hOc
      M hM hO hlocO J H hc hl hi W hw hsep).trans (min_le_left _ _)
  · apply ge_of_tendsto lim
    filter_upwards with N
    obtain ⟨W,hw,hsep,hcut⟩ := p4Q2PZ37BBN_cutoff S J (Ball F d) r N t hd
    have h := p4Q2PZ37BBJ_entropy_yoshida beta S hS hb A u hu hm hp t F d hD hq O hOc
      M hM hO hlocO J H hc hl hi W hw hsep
    exact (h.trans (min_le_right _ _)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hcut (by positivity)) le_rfl)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBN_words
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBN_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBN_cutoff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBN_entropy_yoshida
