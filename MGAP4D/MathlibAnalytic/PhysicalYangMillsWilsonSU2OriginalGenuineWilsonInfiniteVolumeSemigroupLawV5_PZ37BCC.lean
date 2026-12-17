import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeContractionOperatorV5_PZ37BCB
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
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
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bccProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball


local notation "Obs" => C(Cfg, ℝ)

local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "T2" => p4Q2PZ37BAA_semigroup
local notation "Embed" => p4Q2PZ37BAY_inclusion
local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "Pair" => (fun (b : ℝ) (t : NNReal) (S : Finset IE) (A : Cfg) (f g : Obs) =>
  ⟪I2[Single b S A] g, T2 b S A (t : ℝ) (I2[Single b S A] f)⟫_ℝ)

local notation "Hil[" μ "]" => (Lp ℝ (2 : ℝ≥0∞) μ)

local notation "R" => p4Q2PZ37AZF_refresh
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
local notation "RS" => p4Q2PZ37BAA_refreshSum
local notation "Lift" => (fun (b : ℝ) (S : Finset IE) (A : Cfg) =>
  ContinuousMap.toLp (2 : ℝ≥0∞) (Single b S A) ℝ)
local notation "CStep" => (fun (b : ℝ) (f : C(Cfg,ℝ)) (e : IE) =>
  p4Q2PZ37AZS_refreshMap b (Singleton.singleton e : Finset IE) f)
local notation "CP" => (fun (b : ℝ) (S : Finset IE) (f : C(Cfg,ℝ)) (e : IE) =>
  ite (e ∈ S) (CStep b f e) f)
local notation "Gen" => p4Q2PZ37AZU_generator
local notation "Psum" => (fun (b : ℝ) (S U : Finset IE) (A : Cfg) =>
  Gen b S A + (Finset.card U : ℝ) • (1 : Hil[Single b S A] →L[ℝ] Hil[Single b S A]))

local notation "Op" => (Obs →L[ℝ] Obs)
local instance bccOperatorTopology : IsTopologicalRing Op := by
  have h (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
      IsTopologicalRing (E →L[ℝ] E) := by infer_instance
  exact h Obs

local notation "Aug" => (fun (B : Op) (U : Finset IE) =>
  B + (Finset.card U : ℝ) • (1 : Op))
local notation "Flow" => (fun (B : Op) (t : NNReal) => NormedSpace.exp ((t : ℝ) • B))

theorem p4Q2PZ37BCC_generator (beta : ℝ) (S : Finset IE) :
    ∃ B : Op, (∀ (U : Finset IE), S ⊆ U → ∀ f : Obs,
      (∑ e ∈ U, CP beta S f e) = Aug B U f) ∧
      ∀ (A : Cfg) (t : NNReal) (f : Obs),
        Lift beta S A (Flow B t f) = T2 beta S A t (Lift beta S A f) := by
  have ex (e : IE) : ∃ L : Op, ∀ f : Obs, L f = CStep beta f e := by
    let l : Obs →ₗ[ℝ] Obs := {
      toFun := fun f => CStep beta f e
      map_add' := by
        intro f g
        ext A
        change (∫ U, f U + g U ∂Single beta {e} A) =
          (∫ U, f U ∂Single beta {e} A) + ∫ U, g U ∂Single beta {e} A
        exact integral_add (f.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      map_smul' := by
        intro a f
        ext A
        change (∫ U, a * f U ∂Single beta {e} A) = a * ∫ U, f U ∂Single beta {e} A
        exact integral_const_mul _ _ }
    have hn (f : Obs) : ‖l f‖ ≤ 1 * ‖f‖ := by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
      intro A
      rw [Real.norm_eq_abs]
      exact p4Q2PZ37BBX_bound (Single beta {e} A) f
    exact ⟨l.mkContinuous 1 hn,fun _ => rfl⟩
  choose L hL using ex
  let B : Op := (∑ e ∈ S, L e) - (S.card : ℝ) • (1 : Op)
  have ha (U : Finset IE) (hu : S ⊆ U) (f : Obs) :
      (∑ e ∈ U, CP beta S f e) = Aug B U f := by
    have he : (∑ e ∈ S, CP beta S f e) = (∑ e ∈ S, L e) f := by
      rw [ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro e h
      rw [hL]
      exact if_pos h
    have hd : (∑ e ∈ U \ S, CP beta S f e) = ((U.card : ℝ) - S.card) • f := by
      have h : (∑ e ∈ U \ S, CP beta S f e) = ∑ _e ∈ U \ S, f := by
        apply Finset.sum_congr rfl
        intro e he'
        exact if_neg (Finset.mem_sdiff.mp he').2
      rw [h,Finset.sum_const,Finset.card_sdiff_of_subset hu,
        ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_sub (Finset.card_le_card hu)]
    change _ = (B + (U.card : ℝ) • (1 : Op)) f
    rw [← Finset.sum_sdiff hu,hd,he]
    simp only [B,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,sub_smul]
    abel
  refine ⟨B,ha,?_⟩
  intro A t f
  let I : Obs →L[ℝ] Hil[Single beta S A] := Lift beta S A
  have he (g : Obs) : I (B g) = Gen beta S A (I g) := by
    have h := p4Q2PZ37BBU_action beta S S (Finset.Subset.refl S) A g
    rw [← map_sum,ha S (Finset.Subset.refl S)] at h
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,map_add,map_smul] at h
    exact add_right_cancel h
  refine p4Q2PZ37BAA_exp_intertwine ((t : ℝ) • B) ((t : ℝ) • Gen beta S A) I ?_ f
  intro g
  rw [ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply,he]

theorem p4Q2PZ37BCC_layer (U : Finset IE) (n : ℕ) :
    ∃ W : Finset (List IE), W.card = U.card^n ∧
      (∀ w ∈ W, w.length = n ∧ ∀ e ∈ w, e ∈ U) ∧
      ∀ (beta : ℝ) (S : Finset IE) (B : Op),
        (∀ f : Obs, (∑ e ∈ U, CP beta S f e) = B f) → ∀ f : Obs,
        (∑ w ∈ W, w.foldl (CP beta S) f) = (B^n) f := by
  induction n with
  | zero =>
    refine ⟨{[]},by simp,by simp,?_⟩
    intro beta S B _ f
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
    · intro beta S B hB f
      rw [Finset.sum_image hinj.injOn,Finset.sum_product,pow_succ,
        ContinuousLinearMap.mul_apply,← hB f,map_sum]
      apply Finset.sum_congr rfl
      intro e _
      exact he beta S B hB (CP beta S f e)

theorem p4Q2PZ37BCC_series (beta : ℝ) (S U : Finset IE) (L : Op)
    (t : NNReal) (x : Obs) (W : ℕ → Finset (List IE))
    (hw : ∀ n, (∑ w ∈ W n, w.foldl (CP beta S) x) = ((Aug L U)^n) x) :
    HasSum (fun n => ∑ w ∈ W n, Mass U t n • w.foldl (CP beta S) x) (Flow L t x) := by
  have series (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (L : E →L[ℝ] E) (x : E) :
      HasSum (fun n : ℕ => Mass U t n • (((L + (U.card : ℝ) • (1 : E →L[ℝ] E))^n) x))
        (NormedSpace.exp ((t : ℝ) • L) x) := by
    have hshift (t : ℝ) : NormedSpace.exp (t • L) =
        Real.exp (-(t*(U.card : ℝ))) • NormedSpace.exp (t • (L + (U.card : ℝ) • (1 : (E →L[ℝ] E)))) := by
      let B := t • (L + (U.card : ℝ) • (1 : (E →L[ℝ] E)))
      let c : ℝ := -(t*(U.card : ℝ))
      have h : t • L = c • (1 : (E →L[ℝ] E)) + B := by
        dsimp only [c,B]
        rw [smul_add,smul_smul,neg_smul]
        abel
      have hc : Commute (c • (1 : (E →L[ℝ] E))) B :=
        (Commute.one_left B).smul_left c
      have he : NormedSpace.exp (c • (1 : (E →L[ℝ] E)) + B) =
          NormedSpace.exp (c • (1 : (E →L[ℝ] E))) *
            NormedSpace.exp B := by
        refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc ?_ ?_
        · rw [NormedSpace.expSeries_radius_eq_top ℝ ((E →L[ℝ] E))]
          exact edist_lt_top _ _
        · rw [NormedSpace.expSeries_radius_eq_top ℝ ((E →L[ℝ] E))]
          exact edist_lt_top _ _
      rw [h,he,p4Q2PZ37BAA_exp_scalar,smul_mul_assoc,one_mul]
    let B := (L + (U.card : ℝ) • (1 : (E →L[ℝ] E)))
    let D := (t : ℝ) • B
    have hh := (ContinuousLinearMap.apply ℝ E x).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D)
    have hs : HasSum (fun n : ℕ => Coef t n • ((B^n) x)) (NormedSpace.exp D x) := by
      simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
        D,smul_pow,smul_smul] using hh
    have hscale : HasSum (fun n : ℕ => Mass U t n • ((B^n) x)) (NormedSpace.exp ((t : ℝ) • L) x) := by
      rw [hshift (t : ℝ),ContinuousLinearMap.smul_apply]
      have heq : (fun n : ℕ => Mass U t n • ((B^n) x)) =
          (fun n : ℕ => Real.exp (-((t : ℝ)*(U.card : ℝ))) • (Coef t n • ((B^n) x))) := by
        funext n
        rw [smul_smul]
        congr 1
        rw [mul_comm (t : ℝ) (U.card : ℝ)]
        ring
      rw [heq]
      exact hs.const_smul _
    exact hscale
  simp_rw [← Finset.smul_sum,hw]
  exact series Obs L x

theorem p4Q2PZ37BCC_compare (beta : ℝ) (J S T : Finset IE) (r : ℕ)
    (hs : Ball J r ⊆ S) (ht : Ball J r ⊆ T) (f : Obs) (hl : Local J f)
    (B C : Op)
    (hB : ∀ (U : Finset IE), S ⊆ U → ∀ k : Obs, (∑ e ∈ U, CP beta S k e) = Aug B U k)
    (hC : ∀ (U : Finset IE), T ⊆ U → ∀ k : Obs, (∑ e ∈ U, CP beta T k e) = Aug C U k)
    (t : NNReal) :
    ‖Flow B t f - Flow C t f‖ ≤ 2*‖f‖*((J.card : ℝ) * 18^r *
      ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ))) := by
  let U := S ∪ T
  choose W _hwc hw he using p4Q2PZ37BCC_layer U
  have h1 := p4Q2PZ37BCC_series beta S U B t f W
    (fun n => he n beta S _ (hB U Finset.subset_union_left) f)
  have h2 := p4Q2PZ37BCC_series beta T U C t f W
    (fun n => he n beta T _ (hC U Finset.subset_union_right) f)
  have hlm := (h1.sub h2).tendsto_sum_nat.comp
    (show Tendsto (fun N : ℕ => r+1+N) atTop atTop from
      tendsto_atTop_mono (fun N => Nat.le_add_left N (r+1)) tendsto_id)
  have word (S : Finset IE) (w : List IE) (k : Obs) :
      (fun X => w.foldl (CP beta S) k X) = w.foldl (Pad beta S) (fun X => k X) := by
    induction w generalizing k with
    | nil => rfl
    | cons e w ih =>
      rw [List.foldl_cons,List.foldl_cons,ih]
      by_cases he : e ∈ S
      · simp only [if_pos he]
        rfl
      · simp only [if_neg he]
  have bound (V : Finset IE) (w : List IE) : ‖w.foldl (CP beta V) f‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro X
    rw [Real.norm_eq_abs,congrFun (word V w f) X]
    exact p4Q2PZ37BBT_bound beta V f ‖f‖
      (fun Y => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm Y) w X
  let P := fun w : List IE => ∀ u v : List IE, w = u ++ v → u.foldl NextJ J ⊆ Ball J r
  let Z := fun n => (W n).filter (fun w => ¬ P w)
  apply le_of_tendsto hlm.norm
  filter_upwards with N
  have hz := p4Q2PZ37BBT_cross U J r N t Z
    (fun n w h => hw n w (Finset.mem_filter.mp h).1)
    (fun _ _ h => (Finset.mem_filter.mp h).2)
  simp only [Function.comp_apply]
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (mul_le_mul_of_nonneg_left hz (by positivity)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  simp only [← Finset.sum_sub_distrib,← smul_sub]
  have hm : 0 ≤ Mass U t n := by positivity
  refine le_trans (norm_sum_le _ _) (le_trans
    (show (∑ w ∈ W n, ‖Mass U t n • (w.foldl (CP beta S) f - w.foldl (CP beta T) f)‖) ≤
      ∑ w ∈ W n, (if ¬ P w then Mass U t n * (2*‖f‖) else 0) from ?_) ?_)
  · apply Finset.sum_le_sum
    intro w _
    by_cases h : P w
    · have eq : w.foldl (CP beta S) f = w.foldl (CP beta T) f := by
        apply ContinuousMap.ext
        intro X
        rw [congrFun (word S w f) X,congrFun (word T w f) X,
          (p4Q2PZ37BBT_agree beta S _ J hs f f.continuous hl w h).1,
          (p4Q2PZ37BBT_agree beta T _ J ht f f.continuous hl w h).1]
      simp [eq,h]
    · rw [if_pos h,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add (bound S w) (bound T w)).trans_eq (two_mul _).symm)) hm
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    unfold Z
    exact le_of_eq (by ring)

theorem p4Q2PZ37BCC_approx (beta : ℝ) (J : Finset IE) (f : Obs) (hl : Local J f)
    (t : NNReal) (S : ℕ → Finset IE) (hs : ∀ K : Finset IE, ∀ᶠ n in atTop, K ⊆ S n) :
    ∃ F : ℕ → Obs, ∃ h : Obs, Tendsto F atTop (𝓝 h) ∧
      ∀ (n : ℕ) (A : Cfg), Lift beta (S n) A (F n) =
        T2 beta (S n) A t (Lift beta (S n) A f) := by
  choose B ha he using p4Q2PZ37BCC_generator beta
  let F := fun n : ℕ => Flow (B (S n)) t f
  have hc : CauchySeq F := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have h0 := (p4Q2PZ37BBM_mass 18 t).summable.tendsto_atTop_zero
    have h1 := h0.comp (show Tendsto (fun r : ℕ => r+1) atTop atTop from
      tendsto_atTop_mono (fun r => Nat.le_add_right r 1) tendsto_id)
    let C := 2*‖f‖*(J.card : ℝ)*Real.exp (18*(t : ℝ))/18
    have h2 : Tendsto (fun r : ℕ => 2*‖f‖*((J.card : ℝ) * 18^r *
        ((t : ℝ)^(r+1) / ((r+1).factorial : ℝ)))) atTop (𝓝 0) := by
      have h3 := h1.const_mul C
      rw [mul_zero] at h3
      apply h3.congr'
      filter_upwards with r
      dsimp [C]
      rw [Real.exp_neg,mul_pow (18 : ℝ),pow_succ (18 : ℝ)]
      have hne := (Real.exp_pos (18*(t : ℝ))).ne'
      field_simp
    obtain ⟨r,hr⟩ := (h2.eventually (gt_mem_nhds hε)).exists
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hs (Ball J r))
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (p4Q2PZ37BCC_compare beta J (S i) (S j) r
      (hN i hi) (hN j hj) f hl _ _ (ha (S i)) (ha (S j)) t) hr
  obtain ⟨h,hh⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨F,h,hh,fun n A => he (S n) A t f⟩

theorem p4Q2PZ37BCC_transfer (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs)
    (hd : DenseRange (fun f : D => I2[μ] f.val))
    (S : ℕ → Finset IE) (A : ℕ → Cfg)
    (hμ : ∀ g : Obs, Tendsto (fun n => ∫ X, g X ∂Single beta (S n) (A n))
      atTop (𝓝 (∫ X, g X ∂μ)))
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (ht : ∀ (t : NNReal) (f g : D), Tendsto
      (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
      (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (t : NNReal) (f : D) (F : ℕ → Obs) (h : Obs) (hh : Tendsto F atTop (𝓝 h))
    (he : ∀ n, Lift beta (S n) (A n) (F n) =
      T2 beta (S n) (A n) t (Lift beta (S n) (A n) f.val)) :
    ∀ s : NNReal, T (s+t) (I2[μ] f.val) = T s (I2[μ] h) := by
  let e : D →ₗ[ℝ] Hil[μ] := (I2[μ] : Obs →L[ℝ] Hil[μ]).toLinearMap.comp D.val.toLinearMap
  let ν := fun n => Single beta (S n) (A n)
  let I := fun n => (I2[ν n] : Obs →L[ℝ] Hil[ν n])
  have hn := p4Q2PZ37BCA_norm μ ν hμ
  have hzero : Tendsto (fun n => ‖I n (F n - h)‖) atTop (𝓝 0) := by
    have hb' : Tendsto (fun n => ‖(F n - h) * (F n - h)‖) atTop (𝓝 0) := by
      have hx := hh.sub (tendsto_const_nhds (x := h))
      simpa using (hx.mul hx).norm
    have hsq : Tendsto (fun n => ‖I n (F n - h)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) ?_ hb'
      intro n
      rw [show ‖I n (F n - h)‖ ^ 2 = _ from p4Q2PZ37BCA_square (ν n) (F n - h)]
      exact (le_abs_self _).trans (p4Q2PZ37BBX_bound (ν n) _)
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq.sqrt
  intro s
  apply p4Q2PZ37BCB_separate e hd
  intro g
  have bound (x : Hil[μ]) :
      |⟪e g,T (s+t) (e f)⟫_ℝ - ⟪e g,T s x⟫_ℝ| ≤ ‖e g‖ * ‖I2[μ] h - x‖ := by
    refine hd.induction_on (p := fun y =>
      |⟪e g,T (s+t) (e f)⟫_ℝ - ⟪e g,T s y⟫_ℝ| ≤ ‖e g‖ * ‖I2[μ] h - y‖)
      x (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro k
    have hr := (hn g.val).mul (hzero.add (hn (h - k.val)))
    rw [zero_add,map_sub] at hr
    apply le_of_tendsto_of_tendsto ((ht (s+t) f g).sub (ht s k g)).abs hr
    filter_upwards with n
    let V := T2 beta (S n) (A n)
    change |⟪I n g.val,V ((s : ℝ) + (t : ℝ)) (I n f.val)⟫_ℝ -
      ⟪I n g.val,V s (I n k.val)⟫_ℝ| ≤
        ‖I n g.val‖ * (‖I n (F n - h)‖ + ‖I n (h - k.val)‖)
    have ha : V ((s : ℝ)+(t : ℝ)) = V s * V t :=
      p4Q2PZ37BAA_semigroup_add beta (S n) (A n) s t
    have hb : V t (I n f.val) = I n (F n) := (he n).symm
    rw [ha,ContinuousLinearMap.mul_apply,hb,← inner_sub_right,← map_sub,← map_sub]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((p4Q2PZ37BAA_semigroup_contract beta (S n) (A n) s s.property _).trans ?_)
      (norm_nonneg _))
    have heq : I n (F n - k.val) = I n (F n - h) + I n (h - k.val) := by
      rw [← map_add,sub_add_sub_cancel]
    rw [heq]
    exact norm_add_le _ _
  have hx := bound (I2[μ] h)
  rw [sub_self,norm_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hx
  exact (real_inner_comm _ _).trans (hx.trans (real_inner_comm _ _))

theorem p4Q2PZ37BCC_semigroup (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs)
      (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧
      DenseRange (fun f : D => I2[μ] f.val) ∧
      (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧
      (∀ s t, T (s+t) = T s * T t) ∧
      ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ) := by
  obtain ⟨μ,hp,D,hi,hd,de,ht⟩ := p4Q2PZ37BCB_operator beta hb
  letI : IsProbabilityMeasure μ := hp
  have ex (t : NNReal) := (ht t).exists
  choose T hn hl using ex
  obtain ⟨ν,_,hv,hv',hlim⟩ := p4Q2PZ37BBZ_limit beta hb
  obtain ⟨ρ,_,_,_,_,hu⟩ := p4Q2PZ37BBZ_unique beta hb
  have hu' (η : Measure Cfg) [IsProbabilityMeasure η]
      (h : ∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ η = η) : η = ρ := by
    apply hu η inferInstance
    intro S f
    exact p4Q2PZ37BBZ_dlr beta S η (h S) f f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  letI : IsProbabilityMeasure ν := hv
  have hν : ν = μ := (hu' ν hv').trans (hu' μ hi).symm
  rw [hν] at hlim
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  let e : D →ₗ[ℝ] Hil[μ] := (I2[μ] : Obs →L[ℝ] Hil[μ]).toLinearMap.comp D.val.toLinearMap
  have hz : T 0 = 1 := by
    apply p4Q2PZ37BCB_unique e de
    intro f g
    apply tendsto_nhds_unique (hl 0 f g S A hs)
    change Tendsto _ _ (𝓝 ⟪I2[μ] g.val,I2[μ] f.val⟫_ℝ)
    rw [p4Q2PZ37AZS_inner_continuous]
    apply (hlim (g.val * f.val) S A hs).congr'
    filter_upwards with n
    let m := Single beta (S n) (A n)
    change _ = ⟪I2[m] g.val,T2 beta (S n) (A n) 0 (I2[m] f.val)⟫_ℝ
    rw [p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply,
      p4Q2PZ37AZS_inner_continuous]
    rfl
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,?_,hl⟩
  intro s t
  have hall (f : D) : T (s+t) (e f) = (T s * T t) (e f) := by
    obtain ⟨J,hJ⟩ := (hd f.val).mp f.property
    obtain ⟨F,h,hh,he⟩ := p4Q2PZ37BCC_approx beta J f.val hJ t S hs
    have hcomp := p4Q2PZ37BCC_transfer beta μ D de S A (fun g => hlim g S A hs)
      T (fun r a b => hl r a b S A hs) t f F h hh (fun n => he n (A n))
    have hmid := hcomp 0
    rw [zero_add,hz,ContinuousLinearMap.one_apply] at hmid
    exact (hcomp s).trans (congrArg (T s) hmid.symm)
  exact ContinuousLinearMap.ext (congrFun
    ((show DenseRange e from de).equalizer (T (s+t)).continuous
      (T s * T t).continuous (funext hall)))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCC_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCC_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCC_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCC_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCC_approx
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCC_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCC_semigroup
