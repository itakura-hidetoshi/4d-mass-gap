import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonEntropyYoshidaSeparatedMixturesV5_PZ37BBI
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
local instance bbjProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Step" => (fun (b : ℝ) (K : Cfg → ℝ) (e : IE) => R b (Singleton.singleton e : Finset IE) K)
local notation "NextJ" => (fun (J : Finset IE) (e : IE) =>
  ite (e ∈ J) (Finset.erase J e ∪ p4Q2PZ37AZC_neighbors e) J)
local notation "Mix" => (fun (b : ℝ) (W : Finset (List IE)) (a : List IE → ℝ)
  (H : Cfg → ℝ) (U : Cfg) => Finset.sum W (fun w => a w * List.foldl (Step b) H w U))

local notation "Hil" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "RS" => p4Q2PZ37BAA_refreshSum
local notation "T2" => p4Q2PZ37BAA_semigroup
local notation "Embed" => p4Q2PZ37BAY_inclusion
local notation "Lift" => (fun (b : ℝ) (S : Finset IE) (A : Cfg) =>
  ContinuousMap.toLp (2 : ℝ≥0∞) (Single b S A) ℝ)
local notation "CStep" => (fun (b : ℝ) (f : C(Cfg,ℝ)) (e : IE) =>
  p4Q2PZ37AZS_refreshMap b (Singleton.singleton e : Finset IE) f)
local notation "Coef" => (fun (t : NNReal) (n : ℕ) => ((Nat.factorial n : ℝ)⁻¹) * (t : ℝ)^n)
local notation "Wt" => (fun (S : Finset IE) (t : NNReal) (w : List IE) =>
  Real.exp (-((t : ℝ)*(Finset.card S : ℝ))) * Coef t (List.length w))

/-- Group by the first updated edge. Each tail occurs once in its own fibre. -/
theorem p4Q2PZ37BBJ_layer (beta : ℝ) (S : Finset IE) (A : Cfg) (n : ℕ)
    (W : Finset (List IE)) (hn : ∀ w ∈ W, w.length = n)
    (hw : ∀ w ∈ W, ∀ e ∈ w, e ∈ S)
    (f : C(Cfg,ℝ)) (hf : 0 ≤ Lift beta S A f) :
    (∑ w ∈ W, Lift beta S A (w.foldl (CStep beta) f)) ≤
      ((RS beta S A)^n) (Lift beta S A f) := by
  let I : C(Cfg,ℝ) →L[ℝ] Hil (Single beta S A) := Lift beta S A
  let B := RS beta S A
  induction n generalizing W f with
  | zero =>
    by_cases h : W = ∅
    · simpa [h] using hf
    · have he : W = {[]} := by
        obtain ⟨w,hw'⟩ := Finset.nonempty_iff_ne_empty.mpr h
        have hz : ∀ v ∈ W, v = [] := fun v hv => List.length_eq_zero_iff.mp (hn v hv)
        have hnil : [] ∈ W := (hz w hw') ▸ hw'
        ext v
        exact ⟨fun hv => Finset.mem_singleton.mpr (hz v hv),
          fun hv => (Finset.mem_singleton.mp hv).symm ▸ hnil⟩
      simp [he]
  | succ n ih =>
    let F := fun w : List IE => I (w.foldl (CStep beta) f)
    let V := fun e : S => W.filter (fun w => w.head? = some (e : IE))
    have part : (∑ e : S, ∑ w ∈ V e, F w) = ∑ w ∈ W, F w := by
      simp only [V,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w h
      cases w with
      | nil => exact absurd (hn [] h) (by simp)
      | cons e v =>
        let a : S := ⟨e,hw _ h e (List.mem_cons_self ..)⟩
        rw [Finset.sum_eq_single a]
        · simp [a]
        · intro b _ hne
          exact if_neg (fun he => hne (Subtype.ext (Option.some.inj he).symm))
        · intro ha
          exact absurd (Finset.mem_univ a) ha
    change (∑ w ∈ W, F w) ≤ (B^(n+1)) (I f)
    rw [← part,pow_succ,ContinuousLinearMap.mul_apply]
    have heq : B (I f) = ∑ e : S, I (CStep beta f (e : IE)) := by
      simp only [B,p4Q2PZ37BAA_refreshSum,ContinuousLinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro e _
      exact p4Q2PZ37AZS_refresh_toLp beta {(e : IE)} S
        (Finset.singleton_subset_iff.mpr e.property) A f
    rw [heq,map_sum]
    apply Finset.sum_le_sum
    intro e _
    have hc (w : List IE) (h : w ∈ V e) : w = (e : IE) :: w.tail := by
      have hh := (Finset.mem_filter.mp h).2
      cases w with
      | nil => simp at hh
      | cons x xs =>
        have hx : x = (e : IE) := Option.some.inj hh
        subst x
        rfl
    have hlen : ∀ w ∈ (V e).image List.tail, w.length = n := by
      intro w h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      have hl := hn v (Finset.mem_filter.mp hv).1
      rw [List.length_tail,hl,Nat.add_sub_cancel]
    have hsub : ∀ w ∈ (V e).image List.tail, ∀ x ∈ w, x ∈ S := by
      intro w h x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      apply hw v (Finset.mem_filter.mp hv).1 x
      rw [hc v hv]
      exact List.mem_cons_of_mem _ hx
    have hp : 0 ≤ I (CStep beta f (e : IE)) := by
      apply (Lp.coeFn_nonneg _).1
      have hpos := p4Q2PZ37BAA_refresh_nonnegative beta {(e : IE)} S
        (Finset.singleton_subset_iff.mpr e.property) A (I f) ((Lp.coeFn_nonneg _).2 hf)
      dsimp only [I] at hpos
      rw [p4Q2PZ37AZS_refresh_toLp] at hpos
      exact hpos
    have hle := ih ((V e).image List.tail) hlen hsub (CStep beta f (e : IE)) hp
    rw [Finset.sum_image (by
      intro u hu v hv huv
      exact (hc u hu).trans ((congrArg (List.cons (e : IE)) huv).trans (hc v hv).symm))] at hle
    refine le_trans (le_of_eq ?_) hle
    apply Finset.sum_congr rfl
    intro w hw'
    exact congrArg F (hc w hw')

/-- Any finite selection of distinct words is a positive subseries. -/
theorem p4Q2PZ37BBJ_subseries (beta : ℝ) (S : Finset IE) (A : Cfg) (t : NNReal)
    (W : Finset (List IE)) (hw : ∀ w ∈ W, ∀ e ∈ w, e ∈ S)
    (f : C(Cfg,ℝ)) (hf : 0 ≤ Lift beta S A f) :
    (∑ w ∈ W, Wt S t w • Lift beta S A (w.foldl (CStep beta) f)) ≤
      T2 beta S A (t : ℝ) (Lift beta S A f) := by
  let mu := Single beta S A
  let B := RS beta S A
  let x : Hil mu := Lift beta S A f
  let Y : List IE → Hil mu := fun w => Lift beta S A (w.foldl (CStep beta) f)
  let D := (t : ℝ) • B
  let z := ∑ w ∈ W, Coef t w.length • Y w
  have scale (c : ℝ) (hc : 0 ≤ c) (v u : Hil mu) (h : v ≤ u) : c • v ≤ c • u := by
    apply sub_nonneg.mp
    rw [← smul_sub]
    exact (Lp.coeFn_nonneg _).1 (p4Q2PZ37BAA_nonnegative_smul mu _ c hc
      ((Lp.coeFn_nonneg _).2 (sub_nonneg.mpr h)))
  have h := (ContinuousLinearMap.apply ℝ (Hil mu) x).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D)
  have hs : HasSum (fun n : ℕ => Coef t n • ((B^n) x)) (NormedSpace.exp D x) := by
    simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply,
      D,smul_pow,smul_smul] using h
  have hz : z ≤ NormedSpace.exp D x := by
    have hc := p4Q2PZ37BAA_nonnegative_closed mu
    apply sub_nonneg.mp
    apply (Lp.coeFn_nonneg _).1
    have hlim : Tendsto (fun N : Finset ℕ => ∑ n ∈ N, Coef t n • ((B^n) x))
        atTop (𝓝 (NormedSpace.exp D x)) := hs
    apply hc.mem_of_tendsto (hlim.sub_const z)
    filter_upwards [eventually_ge_atTop (W.image List.length)] with N hN
    apply (Lp.coeFn_nonneg _).2
    apply sub_nonneg.mpr
    have eq : (∑ n ∈ N, Coef t n •
        (∑ w ∈ W.filter (fun w => w.length = n), Y w)) = z := by
      simp only [Finset.smul_sum,Finset.sum_filter]
      rw [Finset.sum_comm]
      unfold z
      apply Finset.sum_congr rfl
      intro w hw'
      rw [Finset.sum_eq_single w.length]
      · simp
      · intro n _ hne
        rw [if_neg (Ne.symm hne),smul_zero]
      · intro hnot
        exact absurd (hN (Finset.mem_image.mpr ⟨w,hw',rfl⟩)) hnot
    rw [← eq]
    apply Finset.sum_le_sum
    intro n _
    apply scale _ (by positivity)
    exact p4Q2PZ37BBJ_layer beta S A n _ (fun _ hw' => (Finset.mem_filter.mp hw').2)
      (fun w hw' => hw w (Finset.mem_filter.mp hw').1) f hf
  rw [p4Q2PZ37BAA_semigroup_shift,ContinuousLinearMap.smul_apply]
  have hb := scale _ (Real.exp_pos (-((t : ℝ)*(S.card : ℝ)))).le _ _ hz
  simpa only [z,Finset.smul_sum,smul_smul] using hb

/-- Transfer the order comparison to the actual L¹ representative. -/
theorem p4Q2PZ37BBJ_domination (beta : ℝ) (S : Finset IE) (A : Cfg) (t : NNReal)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (H : Cfg → ℝ) (hc : Continuous H) (hi : H =ᵐ[Single beta S A] (fun U => u U))
    (W : Finset (List IE)) (hw : ∀ w ∈ W, ∀ e ∈ w, e ∈ S) :
    ∀ᵐ U ∂Single beta S A, 0 ≤ Mix beta W (Wt S t) H U ∧
      Mix beta W (Wt S t) H U ≤ T1 beta S A t u U := by
  let mu := Single beta S A
  let f : C(Cfg,ℝ) := ⟨H,hc⟩
  let I : C(Cfg,ℝ) →L[ℝ] Hil mu := Lift beta S A
  have hI (g : C(Cfg,ℝ)) : (fun U => I g U) =ᵐ[mu] (fun U => g U) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) g
  have hf : 0 ≤ I f := by
    apply (Lp.coeFn_nonneg _).1
    filter_upwards [hI f,hi,(Lp.coeFn_nonneg _).2 hu] with U h1 h2 h3
    exact le_trans h3 (le_of_eq (h1.trans h2).symm)
  have he : u = Embed mu (I f) := by
    apply Lp.ext
    exact ((p4Q2PZ37BAY_toL1_ae mu (I f)).trans ((hI f).trans hi)).symm
  have ht : (fun U => T1 beta S A t u U) =ᵐ[mu]
      (fun U => T2 beta S A (t : ℝ) (I f) U) := by
    rw [he,p4Q2PZ37BAY_semigroupL1_agrees]
    exact p4Q2PZ37BAY_toL1_ae mu _
  have word (w : List IE) (g : C(Cfg,ℝ)) (hg : 0 ≤ I g) (hsub : ∀ e ∈ w, e ∈ S) :
      0 ≤ I (w.foldl (CStep beta) g) ∧
      (fun U => w.foldl (CStep beta) g U) = w.foldl (Step beta) (fun U => g U) := by
    induction w generalizing g with
    | nil => exact ⟨hg,rfl⟩
    | cons e v ih =>
      have he' : e ∈ S := hsub _ (List.mem_cons_self ..)
      have hp := p4Q2PZ37BAA_refresh_nonnegative beta {e} S
        (Finset.singleton_subset_iff.mpr he') A (I g) ((Lp.coeFn_nonneg _).2 hg)
      dsimp only [I] at hp
      rw [p4Q2PZ37AZS_refresh_toLp] at hp
      exact ih (CStep beta g e) ((Lp.coeFn_nonneg _).1 hp)
        (fun _ h => hsub _ (List.mem_cons_of_mem _ h))
  let Y := fun w : List IE => Wt S t w • I (w.foldl (CStep beta) f)
  have repr (V : Finset (List IE)) (hv : V ⊆ W) :
      0 ≤ (∑ w ∈ V, Y w) ∧
      (fun U => (∑ w ∈ V, Y w) U) =ᵐ[mu] Mix beta V (Wt S t) H := by
    induction V using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨le_rfl,Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := mu)⟩
    | @insert w V hnot ih =>
      obtain ⟨hpos,hrep⟩ := ih (fun _ hx => hv (Finset.mem_insert.mpr (Or.inr hx)))
      obtain ⟨hp,hfun⟩ := word w f hf (hw w (hv (Finset.mem_insert_self w V)))
      simp only [Finset.sum_insert hnot]
      constructor
      · exact add_nonneg ((Lp.coeFn_nonneg _).1 (p4Q2PZ37BAA_nonnegative_smul mu _
          (Wt S t w) (by positivity) ((Lp.coeFn_nonneg _).2 hp))) hpos
      · filter_upwards [Lp.coeFn_add (Y w) (∑ v ∈ V, Y v),
          Lp.coeFn_smul (Wt S t w) (I (w.foldl (CStep beta) f)), hI (w.foldl (CStep beta) f),
          hrep] with U ha hb hc' hd
        exact ha.trans (congrArg₂ (· + ·) (hb.trans (congrArg (fun x : ℝ => Wt S t w * x)
          (hc'.trans (congrFun hfun U)))) hd)
  obtain ⟨hpos,hrep⟩ := repr W (fun _ hx => hx)
  have hsub := p4Q2PZ37BBJ_subseries beta S A t W hw f hf
  let y := T2 beta S A (t : ℝ) (I f)
  let z := ∑ w ∈ W, Y w
  have hn : 0 ≤ y - z := sub_nonneg.mpr hsub
  filter_upwards [hrep,ht,(Lp.coeFn_nonneg _).2 hpos,(Lp.coeFn_nonneg _).2 hn,
    Lp.coeFn_sub y z] with U h1 h2 h3 h4 h5
  change z U = Mix beta W (Wt S t) H U at h1
  change T1 beta S A t u U = y U at h2
  change 0 ≤ (y-z) U at h4
  change (y-z) U = y U - z U at h5
  change 0 ≤ z U at h3
  rw [h5] at h4
  have hyz : z U ≤ y U := sub_nonneg.mp h4
  exact ⟨h3.trans_eq h1, (le_of_eq h1.symm).trans (hyz.trans_eq h2.symm)⟩

theorem p4Q2PZ37BBJ_entropy_yoshida (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (hm : (∫ U, u U ∂Single beta S A) = 1)
    (hp : Integrable (fun U => Psi (u U)) (Single beta S A)) (t : NNReal)
    (F : Finset IE) (d : ℕ) (hD : Ball F d ⊆ S) (hq : Q beta < 1)
    (O : Cfg → ℝ) (hOc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ U, |O U| ≤ M) (hlocO : Local F O)
    (J : Finset IE) (H : Cfg → ℝ) (hc : Continuous H) (hl : Local J H)
    (hi : H =ᵐ[Single beta S A] (fun U => u U))
    (W : Finset (List IE))
    (hw : ∀ w ∈ W, ∀ e ∈ w, e ∈ S)
    (hd : ∀ w ∈ W, Disjoint (Ball F d) (w.foldl NextJ J)) :
    |(∫ U, T1 beta S A t u U * O U ∂Single beta S A) -
      (∫ U, O U ∂Single beta S A)| ≤
    min (M * (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
        Real.exp (-(7/40 : ℝ)*(t : ℝ))))
      (2*M * (1 - (∑ w ∈ W, Wt S t w)) +
       ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
         Real.exp (-(7/40 : ℝ)*(t : ℝ)))) := by
  have h := p4Q2PZ37BBI_entropy_yoshida beta S hS hb A u hu hm hp t F d hD hq
    O hOc M hM hO hlocO J H hc hl hi W (Wt S t) hw hd
  have hz : (∫ U, max (Mix beta W (Wt S t) H U - T1 beta S A t u U) 0
      ∂Single beta S A) = 0 := by
    have he : (fun U => max (Mix beta W (Wt S t) H U - T1 beta S A t u U) 0)
        =ᵐ[Single beta S A] (fun _ => (0 : ℝ)) := by
      filter_upwards [p4Q2PZ37BBJ_domination beta S A t u hu H hc hi W hw] with U hU
      exact max_eq_right (sub_nonpos.mpr hU.2)
    rw [integral_congr_ae he,integral_zero]
  rw [hz,mul_zero,add_zero] at h
  exact h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBJ_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBJ_subseries
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBJ_domination
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBJ_entropy_yoshida
