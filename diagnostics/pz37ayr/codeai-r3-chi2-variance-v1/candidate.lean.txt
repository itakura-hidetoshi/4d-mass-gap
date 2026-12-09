import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonDensityRatioV5_PZ37AYQ
import Mathlib.Tactic

/-! Comparison of KL and Pearson chi-square information on a bounded positive
density interval, exact conditional variance balance under measurable maps,
and the transport of an explicitly hypothesized chi-square contraction to KL.
The Wilson specialization derives its density interval from AYQ. No uniform
contraction of a physical coarse-graining or continuum gap is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

theorem p4Q2PZ37AYR_convex_min (s : Set ℝ) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ s f) (h1 : (1 : ℝ) ∈ s)
    (hd : HasDerivAt f 0 1) (x : ℝ) (hx : x ∈ s) : f 1 ≤ f x := by
  rcases lt_trichotomy x 1 with hlt | heq | hgt
  · have h := hf.slope_le_of_hasDerivAt hx h1 hlt hd
    rw [slope_def_field] at h
    have h' := (div_le_iff₀ (sub_pos.mpr hlt)).1 h
    rw [zero_mul] at h'
    exact sub_nonpos.mp h'
  · subst x
    exact le_rfl
  · have h := hf.le_slope_of_hasDerivAt h1 hx hgt hd
    rw [slope_def_field] at h
    have h' := (le_div_iff₀ (sub_pos.mpr hgt)).1 h
    rw [zero_mul] at h'
    exact sub_nonneg.mp h'

theorem p4Q2PZ37AYR_scalar_comparison (m M x : ℝ) (hm : 0 < m)
    (hm1 : m ≤ 1) (hM1 : 1 ≤ M) (hx : x ∈ Icc m M) :
    (M⁻¹ / 2) * (x-1)^2 ≤ klFun x ∧
      klFun x ≤ (m⁻¹ / 2) * (x-1)^2 := by
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let f : ℝ → ℝ := fun t => klFun t - (M⁻¹ / 2)*(t-1)^2
  let g : ℝ → ℝ := fun t => (m⁻¹ / 2)*(t-1)^2 - klFun t
  have hc : Continuous (fun t : ℝ => (t-1)^2) :=
    (continuous_id.sub continuous_const).pow 2
  have cf : ConvexOn ℝ (Icc m M) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg
      (f' := fun t => Real.log t - M⁻¹ * (t-1))
      (f'' := fun t => t⁻¹ - M⁻¹) (convex_Icc m M) ?_ ?_ ?_ ?_
    · exact (continuous_klFun.sub (continuous_const.mul hc)).continuousOn
    · intro t ht
      have ht' : t ∈ Ioo m M := by rwa [interior_Icc] at ht
      have ht0 := lt_trans hm ht'.1
      have hd := (hasDerivAt_klFun ht0.ne').sub
        ((((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2).const_mul (M⁻¹ / 2))
      convert hd.hasDerivWithinAt using 1; ring
      rfl
    · intro t ht
      have ht' : t ∈ Ioo m M := by rwa [interior_Icc] at ht
      have ht0 := lt_trans hm ht'.1
      have hd := (Real.hasDerivAt_log ht0.ne').sub
        (((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul M⁻¹)
      convert hd.hasDerivWithinAt using 1; ring
    · intro t ht
      have ht' : t ∈ Ioo m M := by rwa [interior_Icc] at ht
      exact sub_nonneg.mpr ((inv_le_inv₀ hM (lt_trans hm ht'.1)).2 ht'.2.le)
  have cg : ConvexOn ℝ (Icc m M) g := by
    refine convexOn_of_hasDerivWithinAt2_nonneg
      (f' := fun t => m⁻¹ * (t-1) - Real.log t)
      (f'' := fun t => m⁻¹ - t⁻¹) (convex_Icc m M) ?_ ?_ ?_ ?_
    · exact ((continuous_const.mul hc).sub continuous_klFun).continuousOn
    · intro t ht
      have ht' : t ∈ Ioo m M := by rwa [interior_Icc] at ht
      have ht0 := lt_trans hm ht'.1
      have hd := ((((hasDerivAt_id t).sub_const (1 : ℝ)).pow 2).const_mul
        (m⁻¹ / 2)).sub (hasDerivAt_klFun ht0.ne')
      convert hd.hasDerivWithinAt using 1; ring
      rfl
    · intro t ht
      have ht' : t ∈ Ioo m M := by rwa [interior_Icc] at ht
      have ht0 := lt_trans hm ht'.1
      have hd := (((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul m⁻¹).sub
        (Real.hasDerivAt_log ht0.ne')
      convert hd.hasDerivWithinAt using 1; ring
    · intro t ht
      have ht' : t ∈ Ioo m M := by rwa [interior_Icc] at ht
      exact sub_nonneg.mpr ((inv_le_inv₀ (lt_trans hm ht'.1) hm).2 ht'.1.le)
  have hdf : HasDerivAt f 0 1 := by
    have hd := (hasDerivAt_klFun (one_ne_zero : (1 : ℝ) ≠ 0)).sub
      ((((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).pow 2).const_mul (M⁻¹ / 2))
    convert hd using 1; simp
  have hdg : HasDerivAt g 0 1 := by
    have hd := ((((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).pow 2).const_mul
      (m⁻¹ / 2)).sub (hasDerivAt_klFun (one_ne_zero : (1 : ℝ) ≠ 0))
    convert hd using 1; simp
  have h1 : (1 : ℝ) ∈ Icc m M := ⟨hm1,hM1⟩
  have hfl := p4Q2PZ37AYR_convex_min _ f cf h1 hdf x hx
  have hgl := p4Q2PZ37AYR_convex_min _ g cg h1 hdg x hx
  have hf1 : f 1 = 0 := by
    change klFun 1 - (M⁻¹ / 2)*(1-1)^2 = 0
    rw [klFun_one]
    ring
  have hg1 : g 1 = 0 := by
    change (m⁻¹ / 2)*(1-1)^2 - klFun 1 = 0
    rw [klFun_one]
    ring
  rw [hf1] at hfl
  rw [hg1] at hgl
  exact ⟨sub_nonneg.mp hfl,sub_nonneg.mp hgl⟩

section General
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

def p4Q2PZ37AYR_chi2 (mu nu : Measure X) : ℝ :=
  ∫ x, ((mu.rnDeriv nu x).toReal-1)^2 ∂nu
local notation "Chi" => p4Q2PZ37AYR_chi2

theorem p4Q2PZ37AYR_centered_square_integrable (nu : Measure X) [IsFiniteMeasure nu]
    (r : X → ℝ) (hr : Integrable r nu) (hsq : Integrable (fun x => (r x)^2) nu) :
    Integrable (fun x => (r x-1)^2) nu := by
  have hb : Integrable (fun x => 2*((r x)^2+1)) nu :=
    (hsq.add (integrable_const (1 : ℝ))).const_mul 2
  refine integrable_of_le_of_le (g₁ := (0 : X → ℝ))
    (g₂ := fun x => 2*((r x)^2+1))
    ((hr.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2) ?_ ?_
    (integrable_zero _ _ _) hb
  · exact ae_of_all _ (fun x => sq_nonneg (r x-1))
  · exact ae_of_all _ (fun x => by nlinarith [sq_nonneg (r x+1)])

theorem p4Q2PZ37AYR_centered_square_integral (nu : Measure X) [IsFiniteMeasure nu]
    (r : X → ℝ) (hr : Integrable r nu) (hsq : Integrable (fun x => (r x)^2) nu) :
    (∫ x, (r x-1)^2 ∂nu) =
      (∫ x, (r x)^2 ∂nu) - 2*(∫ x, r x ∂nu) + (∫ _ : X, (1 : ℝ) ∂nu) := by
  calc
    _ = ∫ x, ((r x)^2 - 2*r x)+1 ∂nu := by
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    _ = (∫ x, (r x)^2 - 2*r x ∂nu) + (∫ _ : X, (1 : ℝ) ∂nu) := by
      have hs : Integrable (fun x => (r x)^2 - 2*r x) nu :=
        hsq.sub (hr.const_mul 2)
      exact integral_add hs (integrable_const _)
    _ = _ := by
      have hs : (∫ x, (r x)^2 - 2*r x ∂nu) =
          (∫ x, (r x)^2 ∂nu) - (∫ x, 2*r x ∂nu) :=
        integral_sub hsq (hr.const_mul 2)
      rw [hs,integral_const_mul]

theorem p4Q2PZ37AYR_kl_chi2_comparison (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] (hf : klDiv mu nu ≠ ⊤)
    (m M : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) (hM1 : 1 ≤ M)
    (hbound : ∀ᵐ x ∂nu, (mu.rnDeriv nu x).toReal ∈ Icc m M) :
    (M⁻¹ / 2)*Chi mu nu ≤ (klDiv mu nu).toReal ∧
      (klDiv mu nu).toReal ≤ (m⁻¹ / 2)*Chi mu nu := by
  let r : X → ℝ := fun x => (mu.rnDeriv nu x).toReal
  have h := klDiv_ne_top_iff.mp hf
  have hr : Integrable r nu := Measure.integrable_toReal_rnDeriv
  have hsq := p4Q2PZ37AYP_density_square_integrable mu nu M
    (hbound.mono fun _ hx => hx.2)
  have hi := p4Q2PZ37AYR_centered_square_integrable nu r hr hsq
  have hk : Integrable (klFun ∘ r) nu :=
    (integrable_klFun_rnDeriv_iff h.1).2 h.2
  have hl : (fun x => (M⁻¹ / 2)*(r x-1)^2) ≤ᵐ[nu] klFun ∘ r := by
    filter_upwards [hbound] with x hx
    exact (p4Q2PZ37AYR_scalar_comparison m M (r x) hm hm1 hM1 hx).1
  have hu : klFun ∘ r ≤ᵐ[nu] (fun x => (m⁻¹ / 2)*(r x-1)^2) := by
    filter_upwards [hbound] with x hx
    exact (p4Q2PZ37AYR_scalar_comparison m M (r x) hm hm1 hM1 hx).2
  have hlo := integral_mono_ae (hi.const_mul (M⁻¹ / 2)) hk hl
  have hup := integral_mono_ae hk (hi.const_mul (m⁻¹ / 2)) hu
  rw [integral_const_mul] at hlo hup
  rw [toReal_klDiv_eq_integral_klFun h.1]
  exact ⟨hlo,hup⟩

theorem p4Q2PZ37AYR_chi2_variance_balance (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] (g : X → Y) (hg : Measurable g)
    (hmu : mu ≪ nu) (M : ℝ)
    (hbound : ∀ᵐ x ∂nu, (mu.rnDeriv nu x).toReal ≤ M) :
    Chi mu nu - Chi (mu.map g) (nu.map g) =
      ∫ x, p4Q2PZ37AYP_variance (mX := mX) nu
        (fun z => (mu.rnDeriv nu z).toReal) (mY.comap g) x ∂nu := by
  letI : IsFiniteMeasure (mu.map g) := Measure.isFiniteMeasure_map mu g
  letI : IsFiniteMeasure (nu.map g) := Measure.isFiniteMeasure_map nu g
  let r : X → ℝ := fun x => (mu.rnDeriv nu x).toReal
  let q : Y → ℝ := fun y => ((mu.map g).rnDeriv (nu.map g) y).toReal
  have hr : Integrable r nu := Measure.integrable_toReal_rnDeriv
  have hsq := p4Q2PZ37AYP_density_square_integrable (mX := mX) mu nu M hbound
  have hrange : ∀ᵐ x ∂nu, r x ∈ Icc 0 M := by
    filter_upwards [hbound] with x hx
    exact ⟨ENNReal.toReal_nonneg,hx⟩
  have hv := (p4Q2PZ37AYP_variance_integrable_nonneg (mX := mX) nu r (mY.comap g)
    hg.comap_le M hr hsq hrange).1
  have hc : Integrable (nu[r | (mY.comap g)]) nu := integrable_condExp
  have hsecond : Integrable (nu[(fun x => (r x)^2) | (mY.comap g)]) nu := integrable_condExp
  have hsqc : Integrable (fun x => (nu[r | (mY.comap g)] x)^2) nu := by
    have heq : (fun x => (nu[r | (mY.comap g)] x)^2) =ᵐ[nu]
        (nu[(fun x => (r x)^2) | (mY.comap g)] - p4Q2PZ37AYP_variance (mX := mX) nu r (mY.comap g)) := by
      filter_upwards [] with x
      change (nu[r | (mY.comap g)] x)^2 =
        (nu[(fun z => (r z)^2) | (mY.comap g)]) x - p4Q2PZ37AYP_variance (mX := mX) nu r (mY.comap g) x
      unfold p4Q2PZ37AYP_variance
      ring
    exact (integrable_congr heq).2 (hsecond.sub hv)
  have ht : q ∘ g =ᵐ[nu] nu[r | (mY.comap g)] := toReal_rnDeriv_map hmu hg
  have hqm : Measurable q := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hqc : Measurable (fun y => (q y-1)^2) := by fun_prop
  have hmap : Chi (mu.map g) (nu.map g) = ∫ x, (nu[r | (mY.comap g)] x-1)^2 ∂nu := by
    unfold p4Q2PZ37AYR_chi2
    change (∫ y, (q y-1)^2 ∂(nu.map g)) = _
    rw [integral_map hg.aemeasurable hqc.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    change q (g x) = nu[r | (mY.comap g)] x at hx
    rw [hx]
  have hvar : (∫ x, p4Q2PZ37AYP_variance (mX := mX) nu r (mY.comap g) x ∂nu) =
      (∫ x, (r x)^2 ∂nu) - (∫ x, (nu[r | (mY.comap g)] x)^2 ∂nu) := by
    unfold p4Q2PZ37AYP_variance
    rw [integral_sub hsecond hsqc,integral_condExp hg.comap_le]
  rw [hmap,hvar]
  change (∫ x, (r x-1)^2 ∂nu) - (∫ x, (nu[r | (mY.comap g)] x-1)^2 ∂nu) = _
  rw [p4Q2PZ37AYR_centered_square_integral nu r hr hsq,
    p4Q2PZ37AYR_centered_square_integral nu (nu[r | (mY.comap g)]) hc hsqc,
    integral_condExp hg.comap_le]
  ring

theorem p4Q2PZ37AYR_kl_contraction (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] (g : X → Y) (hg : Measurable g)
    (hf : klDiv mu nu ≠ ⊤) (m M : ℝ) (hm : 0 < m)
    (hm1 : m ≤ 1) (hM1 : 1 ≤ M)
    (hbound : ∀ᵐ x ∂nu, (mu.rnDeriv nu x).toReal ∈ Icc m M)
    (c : ℝ) (hc : 0 ≤ c)
    (hchi : Chi (mu.map g) (nu.map g) ≤ (1-c)*Chi mu nu) :
    (klDiv (mu.map g) (nu.map g)).toReal ≤
      (1-c*(m/M))*(klDiv mu nu).toReal := by
  let v := ∫ x, p4Q2PZ37AYP_variance (mX := mX) nu
    (fun z => (mu.rnDeriv nu z).toReal) (mY.comap g) x ∂nu
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hupper : ∀ᵐ x ∂nu, (mu.rnDeriv nu x).toReal ≤ M :=
    hbound.mono fun _ hx => hx.2
  have hK := (p4Q2PZ37AYR_kl_chi2_comparison mu nu hf m M hm hm1 hM1 hbound).2
  have hV := p4Q2PZ37AYR_chi2_variance_balance mu nu g hg
    (klDiv_ne_top_iff.mp hf).1 M hupper
  have hL := p4Q2PZ37AYP_kl_loss_lower mu nu g hg hf M hM hupper
  change Chi mu nu - Chi (mu.map g) (nu.map g) = v at hV
  change (M⁻¹ / 2)*v ≤
    (klDiv mu nu).toReal - (klDiv (mu.map g) (nu.map g)).toReal at hL
  have hC : c*Chi mu nu ≤ v := by linarith only [hchi,hV]
  have hcomp : 2*m*(klDiv mu nu).toReal ≤ Chi mu nu := by
    have h := mul_le_mul_of_nonneg_left hK (show 0 ≤ 2*m by positivity)
    have heq : (2*m)*(m⁻¹ / 2*Chi mu nu) = Chi mu nu := by
      field_simp [hm.ne']
    rwa [heq] at h
  have hs : 0 ≤ M⁻¹ / 2 := by positivity
  have hd : c*(m/M)*(klDiv mu nu).toReal ≤ (M⁻¹ / 2)*v := by
    calc
      _ = (M⁻¹ / 2)*(c*(2*m*(klDiv mu nu).toReal)) := by ring
      _ ≤ (M⁻¹ / 2)*(c*Chi mu nu) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomp hc) hs
      _ ≤ _ := mul_le_mul_of_nonneg_left hC hs
  calc
    _ ≤ (klDiv mu nu).toReal - c*(m/M)*(klDiv mu nu).toReal := by
      linarith only [hL,hd]
    _ = _ := by ring

end General

section Physical
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Haar" => normalizedCompactHaar G
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AYI_haar_probability
variable {n : ℕ} [NeZero n]
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
local notation "Cfg" => (Edge n → G)
local notation "Eps" => p4Q2PZ37AXV_epsilon
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "Joint" => p4Q2PZ37AYJ_joint
local notation "Marg" => p4Q2PZ37AYJ_marginal
local notation "MI" => p4Q2PZ37AYJ_mutual_information
local notation "CI" => p4Q2PZ37AYM_coarse_information
local notation "Chi" => p4Q2PZ37AYR_chi2

theorem p4Q2PZ37AYR_wilson_comparison (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (U : Cfg)
    (d : ℕ) (hsep : Sep D E d) :
    ((Real.exp (Eps alpha eta D d))⁻¹ / 2)*Chi (Joint beta D E)
      ((Marg beta D).prod (Marg beta E)) ≤ (MI beta D E).toReal ∧
    (MI beta D E).toReal ≤ ((Real.exp (-(Eps alpha eta D d)))⁻¹ / 2)*
      Chi (Joint beta D E) ((Marg beta D).prod (Marg beta E)) := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  have heps := p4Q2PZ37AXV_epsilon_nonneg alpha eta ha.le D d
  have hm1 : Real.exp (-(Eps alpha eta D d)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr heps)
  have hM1 : 1 ≤ Real.exp (Eps alpha eta D d) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr heps
  have hbound : ∀ᵐ x ∂((Marg beta D).prod (Marg beta E)),
      ((Joint beta D E).rnDeriv ((Marg beta D).prod (Marg beta E)) x).toReal ∈
        Icc (Real.exp (-(Eps alpha eta D d))) (Real.exp (Eps alpha eta D d)) := by
    filter_upwards [p4Q2PZ37AYQ_wilson_density_lower beta eta alpha ha he hb D E hDE U d hsep,
      p4Q2PZ37AYQ_wilson_density_upper beta eta alpha ha he hb D E hDE U d hsep] with x hl hu
    exact ⟨hl,hu⟩
  exact p4Q2PZ37AYR_kl_chi2_comparison (Joint beta D E)
    ((Marg beta D).prod (Marg beta E))
    (p4Q2PZ37AYJ_mutual_information_finite beta D E hDE U) _ _
    (Real.exp_pos _) hm1 hM1 hbound

theorem p4Q2PZ37AYR_wilson_contraction (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (U : Cfg)
    (d : ℕ) (hsep : Sep D E d)
    (f : (D → G) → A) (g : (E → G) → B) (hf : Measurable f) (hg : Measurable g)
    (c : ℝ) (hc : 0 ≤ c)
    (hchi : Chi ((Joint beta D E).map (Prod.map f g))
      (((Marg beta D).map f).prod ((Marg beta E).map g)) ≤
        (1-c)*Chi (Joint beta D E) ((Marg beta D).prod (Marg beta E))) :
    (CI beta D E f g).toReal ≤
      (1-c*(Real.exp (-(Eps alpha eta D d))/Real.exp (Eps alpha eta D d)))*
        (MI beta D E).toReal := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  have heps := p4Q2PZ37AXV_epsilon_nonneg alpha eta ha.le D d
  have hm1 : Real.exp (-(Eps alpha eta D d)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr heps)
  have hM1 : 1 ≤ Real.exp (Eps alpha eta D d) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr heps
  have hbound : ∀ᵐ x ∂((Marg beta D).prod (Marg beta E)),
      ((Joint beta D E).rnDeriv ((Marg beta D).prod (Marg beta E)) x).toReal ∈
        Icc (Real.exp (-(Eps alpha eta D d))) (Real.exp (Eps alpha eta D d)) := by
    filter_upwards [p4Q2PZ37AYQ_wilson_density_lower beta eta alpha ha he hb D E hDE U d hsep,
      p4Q2PZ37AYQ_wilson_density_upper beta eta alpha ha he hb D E hDE U d hsep] with x hl hu
    exact ⟨hl,hu⟩
  have hchi' : Chi ((Joint beta D E).map (Prod.map f g))
      (((Marg beta D).prod (Marg beta E)).map (Prod.map f g)) ≤
        (1-c)*Chi (Joint beta D E) ((Marg beta D).prod (Marg beta E)) := by
    rw [← Measure.map_prod_map (Marg beta D) (Marg beta E) hf hg]
    exact hchi
  have h := p4Q2PZ37AYR_kl_contraction (Joint beta D E) ((Marg beta D).prod (Marg beta E))
    (Prod.map f g) (hf.prodMap hg) (p4Q2PZ37AYJ_mutual_information_finite beta D E hDE U)
    _ _ (Real.exp_pos _) hm1 hM1 hbound c hc hchi'
  unfold p4Q2PZ37AYM_coarse_information p4Q2PZ37AYJ_mutual_information
  rw [← Measure.map_prod_map (Marg beta D) (Marg beta E) hf hg] at h
  exact h

end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_convex_min
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_scalar_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_chi2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_centered_square_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_centered_square_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_kl_chi2_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_chi2_variance_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_kl_contraction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_wilson_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYR_wilson_contraction
