import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonPrefixEscapeMixedMomentComparisonV5_PZ37BBT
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
local instance bbuProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "Mom" => (fun (b : ℝ) (S : Finset IE) (A : Cfg) (f g : Cfg → ℝ)
  (w : List IE) => ∫ U, List.foldl (Pad b S) f w U * g U ∂Single b S A)
local notation "Hil" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "RS" => p4Q2PZ37BAA_refreshSum
local notation "T2" => p4Q2PZ37BAA_semigroup
local notation "Embed" => p4Q2PZ37BAY_inclusion
local notation "Lift" => (fun (b : ℝ) (S : Finset IE) (A : Cfg) =>
  ContinuousMap.toLp (2 : ℝ≥0∞) (Single b S A) ℝ)
local notation "CStep" => (fun (b : ℝ) (f : C(Cfg,ℝ)) (e : IE) =>
  p4Q2PZ37AZS_refreshMap b (Singleton.singleton e : Finset IE) f)
local notation "CP" => (fun (b : ℝ) (S : Finset IE) (f : C(Cfg,ℝ)) (e : IE) =>
  ite (e ∈ S) (CStep b f e) f)
local notation "Gen" => p4Q2PZ37AZU_generator
local notation "Psum" => (fun (b : ℝ) (S U : Finset IE) (A : Cfg) =>
  Gen b S A + (Finset.card U : ℝ) • (1 : Hil (Single b S A) →L[ℝ] Hil (Single b S A)))

theorem p4Q2PZ37BBU_action (beta : ℝ) (S U : Finset IE) (hu : S ⊆ U)
    (A : Cfg) (f : C(Cfg,ℝ)) :
    (∑ e ∈ U, Lift beta S A (CP beta S f e)) =
      Psum beta S U A (Lift beta S A f) := by
  let I : C(Cfg,ℝ) →L[ℝ] Hil (Single beta S A) := Lift beta S A
  let Y := fun e : IE => I (CP beta S f e)
  have he : (∑ e ∈ S, Y e) = RS beta S A (I f) := by
    simp only [p4Q2PZ37BAA_refreshSum,ContinuousLinearMap.sum_apply]
    symm
    refine Finset.sum_bij (fun e _ => (e : IE)) (fun e _ => e.property)
      (fun _ _ _ _ h => Subtype.ext h) (fun e h => ⟨⟨e,h⟩,Finset.mem_univ _,rfl⟩) ?_
    intro e _
    change _ = I (if (e : IE) ∈ S then CStep beta f (e : IE) else f)
    rw [if_pos e.property]
    exact p4Q2PZ37AZS_refresh_toLp beta {(e : IE)} S
      (Finset.singleton_subset_iff.mpr e.property) A f
  have hd : (∑ e ∈ U \ S, Y e) = ((U.card : ℝ) - S.card) • I f := by
    have h : (∑ e ∈ U \ S, Y e) = ∑ _e ∈ U \ S, I f := by
      apply Finset.sum_congr rfl
      intro e he'
      exact congrArg I (if_neg (Finset.mem_sdiff.mp he').2)
    rw [h,Finset.sum_const,Finset.card_sdiff_of_subset hu,
      ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_sub (Finset.card_le_card hu)]
  change (∑ e ∈ U, Y e) = (Gen beta S A + (U.card : ℝ) • 1) (I f)
  rw [← Finset.sum_sdiff hu,hd,he,p4Q2PZ37BAA_generator_split,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,sub_smul]
  abel

theorem p4Q2PZ37BBU_layer (U : Finset IE) (n : ℕ) :
    ∃ W : Finset (List IE), W.card = U.card^n ∧
      (∀ w ∈ W, w.length = n ∧ ∀ e ∈ w, e ∈ U) ∧
      ∀ (beta : ℝ) (S : Finset IE), S ⊆ U → ∀ (A : Cfg) (f : C(Cfg,ℝ)),
        (∑ w ∈ W, Lift beta S A (w.foldl (CP beta S) f)) =
          ((Psum beta S U A)^n) (Lift beta S A f) := by
  induction n with
  | zero =>
    refine ⟨{[]},by simp,by simp,?_⟩
    intro beta S _ A f
    simp
  | succ n ih =>
    obtain ⟨W,hc,hw,he⟩ := ih
    let cons : IE × List IE → List IE := fun p => p.1 :: p.2
    have hinj : Function.Injective cons := by
      rintro ⟨a,u⟩ ⟨b,v⟩ h
      change a :: u = b :: v at h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      rfl
    refine ⟨(U ×ˢ W).image cons, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj,Finset.card_product,hc,pow_succ']
    · intro w h
      obtain ⟨⟨e,v⟩,hp,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha,hv⟩ := Finset.mem_product.mp hp
      obtain ⟨hl,hs⟩ := hw v hv
      change (e :: v).length = n+1 ∧ ∀ a ∈ e :: v, a ∈ U
      refine ⟨congrArg Nat.succ hl, ?_⟩
      intro a h'
      rcases List.mem_cons.mp h' with rfl | h''
      · exact ha
      · exact hs a h''
    · intro beta S hu A f
      rw [Finset.sum_image hinj.injOn,Finset.sum_product,pow_succ,
        ContinuousLinearMap.mul_apply,← p4Q2PZ37BBU_action beta S U hu A f,map_sum]
      apply Finset.sum_congr rfl
      intro e _
      exact he beta S hu A (CP beta S f e)

theorem p4Q2PZ37BBU_shift (beta : ℝ) (S U : Finset IE) (A : Cfg) (t : ℝ) :
    T2 beta S A t = Real.exp (-(t*(U.card : ℝ))) • NormedSpace.exp (t • Psum beta S U A) := by
  let B := t • Psum beta S U A
  let c : ℝ := -(t*(U.card : ℝ))
  have h : t • Gen beta S A = c • (1 : Hil (Single beta S A) →L[ℝ] Hil (Single beta S A)) + B := by
    dsimp only [c,B]
    rw [smul_add,smul_smul,neg_smul]
    abel
  have hc : Commute (c • (1 : Hil (Single beta S A) →L[ℝ] Hil (Single beta S A))) B :=
    (Commute.one_left B).smul_left c
  have he : NormedSpace.exp (c • (1 : Hil (Single beta S A) →L[ℝ] Hil (Single beta S A)) + B) =
      NormedSpace.exp (c • (1 : Hil (Single beta S A) →L[ℝ] Hil (Single beta S A))) *
        NormedSpace.exp B := by
    refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc ?_ ?_
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (Hil (Single beta S A) →L[ℝ] Hil (Single beta S A))]
      exact edist_lt_top _ _
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (Hil (Single beta S A) →L[ℝ] Hil (Single beta S A))]
      exact edist_lt_top _ _
  unfold p4Q2PZ37BAA_semigroup
  rw [h,he,p4Q2PZ37BAA_exp_scalar,smul_mul_assoc,one_mul]

theorem p4Q2PZ37BBU_series (beta : ℝ) (S U : Finset IE) (hu : S ⊆ U)
    (A : Cfg) (t : NNReal) (f g : C(Cfg,ℝ))
    (v : L (Single beta S A)) (hv : (fun X => f X) =ᵐ[Single beta S A] (fun X => v X))
    (W : ℕ → Finset (List IE))
    (hw : ∀ n, (∑ w ∈ W n, Lift beta S A (w.foldl (CP beta S) f)) =
      ((Psum beta S U A)^n) (Lift beta S A f)) :
    HasSum (fun n => ∑ w ∈ W n, Mass U t n * Mom beta S A f g w)
      (∫ X, T1 beta S A t v X * g X ∂Single beta S A) := by
  let mu := Single beta S A
  let I : C(Cfg,ℝ) →L[ℝ] Hil mu := Lift beta S A
  let B := Psum beta S U A
  let x := I f
  let D := (t : ℝ) • B
  let J := innerSL ℝ (I g)
  have hI (k : C(Cfg,ℝ)) : (fun X => I k X) =ᵐ[mu] (fun X => k X) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) k
  have hJ (y : Hil mu) : J y = ∫ X, y X * g X ∂mu := by
    change ⟪I g,y⟫_ℝ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hI g] with X h
    change y X * I g X = y X * g X
    rw [h]
  have word (w : List IE) (k : C(Cfg,ℝ)) :
      (fun X => w.foldl (CP beta S) k X) = w.foldl (Pad beta S) (fun X => k X) := by
    induction w generalizing k with
    | nil => rfl
    | cons e w ih =>
      rw [List.foldl_cons,List.foldl_cons,ih]
      by_cases he : e ∈ S
      · simp only [if_pos he]
        rfl
      · simp only [if_neg he]
  have pair (w : List IE) : J (I (w.foldl (CP beta S) f)) = Mom beta S A f g w := by
    rw [hJ]
    apply integral_congr_ae
    filter_upwards [hI (w.foldl (CP beta S) f)] with X h
    exact congrArg (fun y : ℝ => y * g X) (h.trans (congrFun (word w f) X))
  have he : v = Embed mu x := by
    apply Lp.ext
    exact ((p4Q2PZ37BAY_toL1_ae mu x).trans ((hI f).trans hv)).symm
  have ht : (fun X => T1 beta S A t v X) =ᵐ[mu]
      (fun X => T2 beta S A (t : ℝ) x X) := by
    rw [he,p4Q2PZ37BAY_semigroupL1_agrees]
    exact p4Q2PZ37BAY_toL1_ae mu _
  have hj : J (T2 beta S A (t : ℝ) x) = ∫ X, T1 beta S A t v X * g X ∂mu := by
    rw [hJ]
    apply integral_congr_ae
    filter_upwards [ht] with X h
    rw [h]
  have hh := (ContinuousLinearMap.apply ℝ (Hil mu) x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D)
  have hs : HasSum (fun n : ℕ => Coef t n • ((B^n) x)) (NormedSpace.exp D x) := by
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
      D,smul_pow,smul_smul] using hh
  have hscale : HasSum (fun n : ℕ => Mass U t n • ((B^n) x)) (T2 beta S A (t : ℝ) x) := by
    have hshift := p4Q2PZ37BBU_shift beta S (S ∪ U) A (t : ℝ)
    rw [show S ∪ U = U from sup_eq_right.mpr hu] at hshift
    rw [hshift,ContinuousLinearMap.smul_apply]
    have heq : (fun n : ℕ => Mass U t n • ((B^n) x)) =
        (fun n : ℕ => Real.exp (-((t : ℝ)*(U.card : ℝ))) • (Coef t n • ((B^n) x))) := by
      funext n
      rw [smul_smul]
      congr 1
      rw [mul_comm (t : ℝ) (U.card : ℝ)]
      ring
    rw [heq]
    exact hs.const_smul _
  have hseries := J.hasSum hscale
  rw [hj] at hseries
  have eq : (fun n => ∑ w ∈ W n, Mass U t n * Mom beta S A f g w) =
      (fun n => J (Mass U t n • ((B^n) x))) := by
    funext n
    have hW : (B^n) x = ∑ w ∈ W n, I (w.foldl (CP beta S) f) := (hw n).symm
    rw [hW,map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [pair]
  rw [eq]
  exact hseries

theorem p4Q2PZ37BBU_compare (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (J F S T : Finset IE) (A B : Cfg) (r d : ℕ)
    (hs : Ball (Ball J r ∪ F) d ⊆ S) (ht : Ball (Ball J r ∪ F) d ⊆ T)
    (f g : Cfg → ℝ) (hc : Continuous f) (hg : Continuous g)
    (hl : Local J f) (hlg : Local F g) (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hf : ∀ U, |f U| ≤ a) (hgb : ∀ U, |g U| ≤ b)
    (t : NNReal) (v : L (Single beta S A)) (u : L (Single beta T B))
    (hv : f =ᵐ[Single beta S A] (fun X => v X))
    (hu : f =ᵐ[Single beta T B] (fun X => u X)) :
    |(∫ X, T1 beta S A t v X * g X ∂Single beta S A) -
      (∫ X, T1 beta T B t u X * g X ∂Single beta T B)| ≤
      2*(a*b)*((Ball J r ∪ F).card : ℝ)*((Q beta)^d * Q beta / (1-Q beta)) +
      2*(a*b)*((J.card : ℝ) * 18^r * ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ))) := by
  let U := S ∪ T
  choose W hcard hw he using p4Q2PZ37BBU_layer U
  let f' : C(Cfg,ℝ) := ⟨f,hc⟩
  let g' : C(Cfg,ℝ) := ⟨g,hg⟩
  have h1 := p4Q2PZ37BBU_series beta S U Finset.subset_union_left A t f' g' v hv W
    (fun n => he n beta S Finset.subset_union_left A f')
  have h2 := p4Q2PZ37BBU_series beta T U Finset.subset_union_right B t f' g' u hu W
    (fun n => he n beta T Finset.subset_union_right B f')
  have hlm := (h1.sub h2).tendsto_sum_nat.comp
    (show Tendsto (fun N : ℕ => r+1+N) atTop atTop from
      tendsto_atTop_mono (fun N => Nat.le_add_left N (r+1)) tendsto_id)
  apply le_of_tendsto hlm.abs
  filter_upwards with N
  have h := p4Q2PZ37BBT_compare beta hb J F S T A B r d hs ht f g hc hg hl hlg
    a b ha hb' hf hgb U t N W hw hcard
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  simpa only [Function.comp_apply,Pi.sub_apply,Finset.sum_sub_distrib] using h

theorem p4Q2PZ37BBU_limit (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (J F : Finset IE) (f g : Cfg → ℝ) (hc : Continuous f) (hg : Continuous g)
    (hl : Local J f) (hlg : Local F g) (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hf : ∀ U, |f U| ≤ a) (hgb : ∀ U, |g U| ≤ b) (t : NNReal) :
    ∃ z : ℝ, ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ r d : ℕ, ∀ᶠ n in atTop, Ball (Ball J r ∪ F) d ⊆ S n) →
      ∀ (v : ∀ n, L (Single beta (S n) (A n))),
      (∀ n, f =ᵐ[Single beta (S n) (A n)] (fun X => v n X)) →
      Tendsto (fun n => ∫ X, T1 beta (S n) (A n) t (v n) X * g X
        ∂Single beta (S n) (A n)) atTop (𝓝 z) := by
  let K := fun r : ℕ => Ball J r ∪ F
  let err := fun r d : ℕ =>
    2*(a*b)*((K r).card : ℝ)*((Q beta)^d * Q beta / (1-Q beta)) +
      2*(a*b)*((J.card : ℝ) * 18^r * ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ)))
  have small (ε : ℝ) (hε : 0 < ε) : ∃ r d, err r d < ε := by
    have h0 := (p4Q2PZ37BBM_mass 18 t).summable.tendsto_atTop_zero
    have h1 := h0.comp (show Tendsto (fun r : ℕ => r+1) atTop atTop from
      tendsto_atTop_mono (fun r => Nat.le_add_right r 1) tendsto_id)
    let C := 2*(a*b)*(J.card : ℝ)*Real.exp (18*(t : ℝ))/18
    have h2 : Tendsto (fun r : ℕ => 2*(a*b)*((J.card : ℝ) * 18^r *
        ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ)))) atTop (𝓝 0) := by
      have h3 := h1.const_mul C
      rw [mul_zero] at h3
      apply h3.congr'
      filter_upwards with r
      dsimp [C]
      rw [Real.exp_neg,mul_pow (18 : ℝ),pow_succ (18 : ℝ)]
      have hne := (Real.exp_pos (18*(t : ℝ))).ne'
      field_simp
    obtain ⟨r,hr⟩ := (h2.eventually (gt_mem_nhds (half_pos hε))).exists
    obtain ⟨d,hd⟩ := ((p4Q2PZ37BBS_vanish beta hb (K r) (a*b)).eventually
      (gt_mem_nhds (half_pos hε))).exists
    exact ⟨r,d,(add_lt_add hd hr).trans_eq (add_halves ε)⟩
  let D := fun n : ℕ => (Finset.range (n+1)).biUnion
    (fun r => (Finset.range (n+1)).biUnion (fun d => Ball (K r) d))
  have cover (r d : ℕ) : ∀ᶠ n in atTop, Ball (K r) d ⊆ D n := by
    filter_upwards [eventually_ge_atTop r,eventually_ge_atTop d] with n hr hd
    intro e he
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr (by omega),he⟩⟩
  let mu := fun n => Single beta (D n) 1
  have hi (n : ℕ) : Integrable f (mu n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let u := fun n => (hi n).toL1 f
  have hu (n : ℕ) : f =ᵐ[mu n] (fun X => u n X) := (hi n).coeFn_toL1.symm
  let m := fun n => ∫ X, T1 beta (D n) 1 t (u n) X * g X ∂mu n
  have hC : CauchySeq m := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨r,d,h⟩ := small ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (cover r d)
    refine ⟨N,fun i hi' j hj => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (p4Q2PZ37BBU_compare beta hb J F (D i) (D j) 1 1 r d
      (hN i hi') (hN j hj) f g hc hg hl hlg a b ha hb' hf hgb t (u i) (u j) (hu i) (hu j)) h
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨z,?_⟩
  intro S A hs v hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,d,h⟩ := small (ε/2) (half_pos hε)
  filter_upwards [hs r d,cover r d,Metric.tendsto_nhds.mp hz (ε/2) (half_pos hε)]
    with n hn hd hm
  refine lt_of_le_of_lt (dist_triangle _ (m n) _) ((add_lt_add ?_ hm).trans_eq (add_halves ε))
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (p4Q2PZ37BBU_compare beta hb J F (S n) (D n) (A n) 1 r d
    hn hd f g hc hg hl hlg a b ha hb' hf hgb t (v n) (u n) (hv n) (hu n)) h

theorem p4Q2PZ37BBU_clustering (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (J F : Finset IE) (f g : Cfg → ℝ) (hc : Continuous f) (hg : Continuous g)
    (hl : Local J f) (hlg : Local F g) (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hf : ∀ U, |f U| ≤ a) (hgb : ∀ U, |g U| ≤ b) (t : NNReal)
    (k : ℕ) (hk : 0 < k) (hd : Disjoint (Ball F (k-1)) J) :
    ∃ c : ℝ, |c| ≤ 2*a*b*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *
      Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)) ∧
    ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ᶠ n in atTop, (S n).Nonempty) →
      (∀ D : Finset IE, ∀ᶠ n in atTop, D ⊆ S n) →
      ∀ (v : ∀ n, L (Single beta (S n) (A n))),
      (∀ n, f =ᵐ[Single beta (S n) (A n)] (fun X => v n X)) →
      Tendsto (fun n => (∫ X, T1 beta (S n) (A n) t (v n) X * g X ∂Single beta (S n) (A n)) -
        (∫ X, f X ∂Single beta (S n) (A n)) * (∫ X, g X ∂Single beta (S n) (A n)))
        atTop (𝓝 c) := by
  obtain ⟨x,hx⟩ := p4Q2PZ37BBS_limit beta hb J f hc a ha hf hl
  obtain ⟨y,hy⟩ := p4Q2PZ37BBS_limit beta hb F g hg b hb' hgb hlg
  obtain ⟨z,hz⟩ := p4Q2PZ37BBU_limit beta hb J F f g hc hg hl hlg a b ha hb' hf hgb t
  refine ⟨z-x*y,?_,?_⟩
  · let S := fun n : ℕ => insert (Classical.choice (inferInstance : Nonempty IE))
      (((Finset.range (n+1)).biUnion (fun r => (Finset.range (n+1)).biUnion
        (fun d => Ball (Ball J r ∪ F) d))) ∪ Ball J n ∪ Ball F n)
    have hs : ∀ᶠ n in atTop, (S n).Nonempty :=
      Filter.Eventually.of_forall fun n => Finset.insert_nonempty _ _
    have hj (d : ℕ) : ∀ᶠ n in atTop, Ball J d ⊆ S n := by
      filter_upwards [eventually_ge_atTop d] with n hn
      intro e he
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (p4Q2PZ37AZG_ball_mono J d n hn he)))
    have hF (d : ℕ) : ∀ᶠ n in atTop, Ball F d ⊆ S n := by
      filter_upwards [eventually_ge_atTop d] with n hn
      intro e he
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (p4Q2PZ37AZG_ball_mono F d n hn he))
    have hK (r d : ℕ) : ∀ᶠ n in atTop, Ball (Ball J r ∪ F) d ⊆ S n := by
      filter_upwards [eventually_ge_atTop r,eventually_ge_atTop d] with n hr hdn
      intro e he
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨r,Finset.mem_range.mpr (by omega),
          Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr (by omega),he⟩⟩)))
    let A := fun _ : ℕ => (1 : Cfg)
    have hi (n : ℕ) : Integrable f (Single beta (S n) (A n)) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let v := fun n => (hi n).toL1 f
    have hv (n : ℕ) : f =ᵐ[Single beta (S n) (A n)] (fun X => v n X) :=
      (hi n).coeFn_toL1.symm
    exact p4Q2PZ37BBQ_limit beta S hs hb A t F k hk (hF _) g hg b hb' hgb hlg J f hc hl a ha hf
      v hv J.card F.card le_rfl le_rfl hd z x y (hz S A hK v hv) (hx S A hj) (hy S A hF)
  · intro S A _ he v hv
    exact (hz S A (fun _ _ => he _) v hv).sub
      ((hx S A (fun _ => he _)).mul (hy S A (fun _ => he _)))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBU_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBU_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBU_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBU_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBU_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBU_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBU_clustering
