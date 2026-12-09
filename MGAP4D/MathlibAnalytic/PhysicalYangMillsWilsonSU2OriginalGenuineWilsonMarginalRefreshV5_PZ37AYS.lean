import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineKLChiSquareVarianceBalanceV5_PZ37AYR
import Mathlib.Tactic

/-! Independent one-sided marginal refresh of a genuine Wilson regional law.
The refresh is a probability mixture of keeping the pair and independently
redrawing its first coordinate from the original left marginal. It preserves
both marginals, not the original interacting joint law in general.
Exact chi-square decay and quantitative KL decay are proved for this specified
randomized operation. This is not the stationary interacting Gibbs heat bath,
nor a proof of contraction for a deterministic geometric coarse-graining. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section General
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def p4Q2PZ37AYS_mix (t : ℝ) (mu nu : Measure X) : Measure X :=
  ENNReal.ofReal t • mu + ENNReal.ofReal (1-t) • nu
local notation "Mix" => p4Q2PZ37AYS_mix
local notation "Chi" => p4Q2PZ37AYR_chi2

theorem p4Q2PZ37AYS_mix_finite (t : ℝ) (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] : IsFiniteMeasure (Mix t mu nu) := by
  letI : IsFiniteMeasure (ENNReal.ofReal t • mu) :=
    Measure.smul_finite mu ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (ENNReal.ofReal (1-t) • nu) :=
    Measure.smul_finite nu ENNReal.ofReal_ne_top
  unfold p4Q2PZ37AYS_mix
  infer_instance

theorem p4Q2PZ37AYS_mix_self (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (nu : Measure X) : Mix t nu nu = nu := by
  unfold p4Q2PZ37AYS_mix
  rw [← add_smul, ← ENNReal.ofReal_add ht (sub_nonneg.mpr ht1)]
  rw [show t+(1-t)=1 by ring, ENNReal.ofReal_one, one_smul]

theorem p4Q2PZ37AYS_mix_probability (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (mu nu : Measure X) [IsProbabilityMeasure mu] [IsProbabilityMeasure nu] :
    IsProbabilityMeasure (Mix t mu nu) := by
  constructor
  unfold p4Q2PZ37AYS_mix
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ]
  simp only [smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add ht (sub_nonneg.mpr ht1),show t+(1-t)=1 by ring,ENNReal.ofReal_one]

theorem p4Q2PZ37AYS_mix_map (t : ℝ) (mu nu : Measure X)
    (f : X → Y) (hf : Measurable f) :
    (Mix t mu nu).map f = Mix t (mu.map f) (nu.map f) := by
  simp only [p4Q2PZ37AYS_mix,Measure.map_add _ _ hf,Measure.map_smul]

theorem p4Q2PZ37AYS_mix_ac (t : ℝ) (mu nu : Measure X) (h : mu ≪ nu) :
    Mix t mu nu ≪ nu := by
  unfold p4Q2PZ37AYS_mix
  exact Measure.AbsolutelyContinuous.add_left
    (h.smul_left _) (Measure.AbsolutelyContinuous.rfl.smul_left _)

theorem p4Q2PZ37AYS_mix_density (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (mu nu : Measure X) [IsFiniteMeasure mu] [IsFiniteMeasure nu] :
    ∀ᵐ x ∂nu, ((Mix t mu nu).rnDeriv nu x).toReal =
      t*(mu.rnDeriv nu x).toReal+(1-t) := by
  let a := ENNReal.ofReal t
  let b := ENNReal.ofReal (1-t)
  letI : IsFiniteMeasure (a • mu) := Measure.smul_finite mu ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (b • nu) := Measure.smul_finite nu ENNReal.ofReal_ne_top
  have ha := Measure.rnDeriv_smul_left_of_ne_top mu nu
    (r := a) ENNReal.ofReal_ne_top
  have hb := Measure.rnDeriv_smul_left_of_ne_top nu nu
    (r := b) ENNReal.ofReal_ne_top
  have hadd := Measure.rnDeriv_add (a • mu) (b • nu) nu
  filter_upwards [ha,hb,hadd,Measure.rnDeriv_self nu,Measure.rnDeriv_lt_top mu nu] with x hax hbx hsum hone hfin
  change ((a • mu + b • nu).rnDeriv nu x).toReal = _
  change (a • mu).rnDeriv nu x = a * mu.rnDeriv nu x at hax
  change (b • nu).rnDeriv nu x = b * nu.rnDeriv nu x at hbx
  change (a • mu + b • nu).rnDeriv nu x =
    (a • mu).rnDeriv nu x + (b • nu).rnDeriv nu x at hsum
  rw [hsum,hax,hbx,hone,mul_one]
  have ha0 : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hb0 : b ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ha0 hfin.ne) hb0,ENNReal.toReal_mul]
  rw [show a.toReal=t from ENNReal.toReal_ofReal ht,
    show b.toReal=1-t from ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

theorem p4Q2PZ37AYS_chi2_scale (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (mu nu : Measure X) [IsFiniteMeasure mu] [IsFiniteMeasure nu] :
    Chi (Mix t mu nu) nu = t^2 * Chi mu nu := by
  unfold p4Q2PZ37AYR_chi2
  calc
    _ = ∫ x, t^2 * ((mu.rnDeriv nu x).toReal-1)^2 ∂nu := by
      apply integral_congr_ae
      filter_upwards [p4Q2PZ37AYS_mix_density t ht ht1 mu nu] with x hx
      rw [hx]
      ring
    _ = _ := integral_const_mul _ _

theorem p4Q2PZ37AYS_scalar_refresh_loss (M t x : ℝ) (hM1 : 1 ≤ M)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hx : x ∈ Icc 0 M) :
    klFun (t*x+(1-t)) ≤
      t*klFun x - (M⁻¹/2)*(t*(1-t))*(x-1)^2 := by
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have h1 : (1 : ℝ) ∈ Icc 0 M := ⟨zero_le_one,hM1⟩
  have cv := p4Q2PZ37AYP_corrected_convex M hM
  have hcv : ∀ ⦃u : ℝ⦄, u ∈ Icc (0 : ℝ) M →
      ∀ ⦃v : ℝ⦄, v ∈ Icc (0 : ℝ) M →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a+b=1 →
        (fun z : ℝ => klFun z - (M⁻¹/2)*z^2) (a • u + b • v) ≤
          a • (fun z : ℝ => klFun z - (M⁻¹/2)*z^2) u +
          b • (fun z : ℝ => klFun z - (M⁻¹/2)*z^2) v := cv.2
  have h := hcv hx h1 (a := t) (b := 1-t) ht (sub_nonneg.mpr ht1) (by ring)
  simp only [smul_eq_mul,mul_one,klFun_one] at h
  have heq : (M⁻¹/2)*(t*x+(1-t))^2 -
      t*((M⁻¹/2)*x^2) - (1-t)*((M⁻¹/2)*1^2) =
      -(M⁻¹/2)*(t*(1-t))*(x-1)^2 := by ring
  linarith only [h,heq]

theorem p4Q2PZ37AYS_kl_refresh_loss (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (mu nu : Measure X) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hf : klDiv mu nu ≠ ⊤) (M : ℝ) (hM1 : 1 ≤ M)
    (hbound : ∀ᵐ x ∂nu, (mu.rnDeriv nu x).toReal ≤ M) :
    klDiv (Mix t mu nu) nu ≠ ⊤ ∧
      (klDiv (Mix t mu nu) nu).toReal ≤
        t*(klDiv mu nu).toReal - (M⁻¹/2)*(t*(1-t))*Chi mu nu := by
  let w := Mix t mu nu
  letI : IsFiniteMeasure w := p4Q2PZ37AYS_mix_finite t mu nu
  let r : X → ℝ := fun x => (mu.rnDeriv nu x).toReal
  let q : X → ℝ := fun x => (w.rnDeriv nu x).toReal
  let c : ℝ := (M⁻¹/2)*(t*(1-t))
  have h := klDiv_ne_top_iff.mp hf
  have hac : w ≪ nu := p4Q2PZ37AYS_mix_ac t mu nu h.1
  have hr : Integrable r nu := Measure.integrable_toReal_rnDeriv
  have hsq := p4Q2PZ37AYP_density_square_integrable mu nu M hbound
  have hchi := p4Q2PZ37AYR_centered_square_integrable nu r hr hsq
  have hk : Integrable (klFun ∘ r) nu :=
    (integrable_klFun_rnDeriv_iff h.1).2 h.2
  have hc : 0 ≤ c := by
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    exact mul_nonneg (div_nonneg (inv_nonneg.mpr hM.le) (by norm_num))
      (mul_nonneg ht (sub_nonneg.mpr ht1))
  have hp : (klFun ∘ q) ≤ᵐ[nu] (fun x => t*klFun (r x)-c*(r x-1)^2) := by
    filter_upwards [p4Q2PZ37AYS_mix_density t ht ht1 mu nu,hbound] with x hq hb
    change q x = t*r x+(1-t) at hq
    change r x ≤ M at hb
    change klFun (q x) ≤ _
    rw [hq]
    exact p4Q2PZ37AYS_scalar_refresh_loss M t (r x) hM1 ht ht1
      ⟨ENNReal.toReal_nonneg,hb⟩
  have hp' : (klFun ∘ q) ≤ᵐ[nu] (fun x => t*klFun (r x)) := by
    filter_upwards [hp] with x hx
    exact le_trans hx (sub_le_self _ (mul_nonneg hc (sq_nonneg _)))
  have hqm : Measurable q := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hi : Integrable (klFun ∘ q) nu := by
    refine integrable_of_le_of_le (g₁ := (0 : X → ℝ))
      (g₂ := fun x => t*klFun (r x))
      (continuous_klFun.measurable.comp hqm).aestronglyMeasurable ?_ hp'
      (integrable_zero _ _ _) (hk.const_mul t)
    exact ae_of_all _ (fun _ => klFun_nonneg ENNReal.toReal_nonneg)
  have hfinite : klDiv w nu ≠ ⊤ :=
    klDiv_ne_top hac ((integrable_klFun_rnDeriv_iff hac).1 hi)
  have hupper : Integrable (fun x => t*klFun (r x)-c*(r x-1)^2) nu :=
    (hk.const_mul t).sub (hchi.const_mul c)
  have hl := integral_mono_ae hi hupper hp
  have heq : (∫ x, t*klFun (r x)-c*(r x-1)^2 ∂nu) =
      (∫ x, t*klFun (r x) ∂nu) - (∫ x, c*(r x-1)^2 ∂nu) :=
    integral_sub (hk.const_mul t) (hchi.const_mul c)
  rw [heq,integral_const_mul,integral_const_mul] at hl
  refine ⟨hfinite,?_⟩
  rw [toReal_klDiv_eq_integral_klFun hac,toReal_klDiv_eq_integral_klFun h.1]
  exact hl

def p4Q2PZ37AYS_refresh (t : ℝ) (left : Measure X) (joint : Measure (X × Y)) :
    Measure (X × Y) :=
  Mix t joint ((left.prod joint).map (Prod.map id Prod.snd))

local notation "Refresh" => p4Q2PZ37AYS_refresh

theorem p4Q2PZ37AYS_refresh_eq (t : ℝ) (left : Measure X)
    (joint : Measure (X × Y)) [IsFiniteMeasure left] [IsFiniteMeasure joint] :
    Refresh t left joint = Mix t joint (left.prod (joint.map Prod.snd)) := by
  unfold p4Q2PZ37AYS_refresh
  rw [← Measure.map_prod_map left joint measurable_id measurable_snd,Measure.map_id]

theorem p4Q2PZ37AYS_refresh_marginals (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (left : Measure X) (right : Measure Y) (joint : Measure (X × Y))
    [IsProbabilityMeasure left] [IsProbabilityMeasure right] [IsProbabilityMeasure joint]
    (hl : joint.map Prod.fst = left) (hr : joint.map Prod.snd = right) :
    (Refresh t left joint).map Prod.fst = left ∧
      (Refresh t left joint).map Prod.snd = right := by
  rw [p4Q2PZ37AYS_refresh_eq,hr]
  have hf : (left.prod right).map Prod.fst = left := Measure.fst_prod
  have hs : (left.prod right).map Prod.snd = right := Measure.snd_prod
  constructor
  · rw [p4Q2PZ37AYS_mix_map _ _ _ _ measurable_fst,hl,hf,
      p4Q2PZ37AYS_mix_self t ht ht1]
  · rw [p4Q2PZ37AYS_mix_map _ _ _ _ measurable_snd,hr,hs,
      p4Q2PZ37AYS_mix_self t ht ht1]

theorem p4Q2PZ37AYS_refresh_reference (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (left : Measure X) (right : Measure Y)
    [IsProbabilityMeasure left] [IsProbabilityMeasure right] :
    Refresh t left (left.prod right) = left.prod right := by
  rw [p4Q2PZ37AYS_refresh_eq]
  have h : (left.prod right).map Prod.snd = right := Measure.snd_prod
  rw [h,p4Q2PZ37AYS_mix_self t ht ht1]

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
local notation "Cfg" => (Edge n → G)
local notation "Eps" => p4Q2PZ37AXV_epsilon
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "Joint" => p4Q2PZ37AYJ_joint
local notation "Marg" => p4Q2PZ37AYJ_marginal
local notation "MI" => p4Q2PZ37AYJ_mutual_information
local notation "Chi" => p4Q2PZ37AYR_chi2
local notation "Refresh" => p4Q2PZ37AYS_refresh

theorem p4Q2PZ37AYS_wilson_refresh (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (U : Cfg)
    (d : ℕ) (hsep : Sep D E d) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let nu := (Marg beta D).prod (Marg beta E)
    let w := Refresh t (Marg beta D) (Joint beta D E)
    IsProbabilityMeasure w ∧ w.map Prod.fst = Marg beta D ∧
      w.map Prod.snd = Marg beta E ∧ Refresh t (Marg beta D) nu = nu ∧
      Chi w nu = t^2 * Chi (Joint beta D E) nu ∧
      klDiv w nu ≠ ⊤ ∧
      (klDiv w nu).toReal ≤
        (t-t*(1-t)*(Real.exp (-(Eps alpha eta D d))/Real.exp (Eps alpha eta D d)))*
          (MI beta D E).toReal := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  let mu := Joint beta D E
  let nu := (Marg beta D).prod (Marg beta E)
  let w := Refresh t (Marg beta D) mu
  let M := Real.exp (Eps alpha eta D d)
  let m := Real.exp (-(Eps alpha eta D d))
  have hw : w = p4Q2PZ37AYS_mix t mu nu := by
    unfold w mu nu
    rw [p4Q2PZ37AYS_refresh_eq,p4Q2PZ37AYJ_joint_snd]
  have hmarg := p4Q2PZ37AYS_refresh_marginals t ht ht1 (Marg beta D) (Marg beta E) mu
    (p4Q2PZ37AYJ_joint_fst beta D E) (p4Q2PZ37AYJ_joint_snd beta D E)
  have href := p4Q2PZ37AYS_refresh_reference t ht ht1 (Marg beta D) (Marg beta E)
  have hprob : IsProbabilityMeasure w := by
    rw [hw]
    exact p4Q2PZ37AYS_mix_probability t ht ht1 mu nu
  have hchi : Chi w nu = t^2*Chi mu nu := by
    rw [hw]
    exact p4Q2PZ37AYS_chi2_scale t ht ht1 mu nu
  have hM : 0 < M := Real.exp_pos _
  have hm : 0 < m := Real.exp_pos _
  have hM1 : 1 ≤ M := by
    unfold M
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (p4Q2PZ37AXV_epsilon_nonneg alpha eta ha.le D d)
  have hbound : ∀ᵐ x ∂nu, (mu.rnDeriv nu x).toReal ≤ M :=
    p4Q2PZ37AYQ_wilson_density_upper beta eta alpha ha he hb D E hDE U d hsep
  have hf : klDiv mu nu ≠ ⊤ :=
    p4Q2PZ37AYJ_mutual_information_finite beta D E hDE U
  have hl := p4Q2PZ37AYS_kl_refresh_loss t ht ht1 mu nu hf M hM1 hbound
  have hc : (klDiv mu nu).toReal ≤ (m⁻¹/2)*Chi mu nu :=
    (p4Q2PZ37AYR_wilson_comparison beta eta alpha ha he hb D E hDE U d hsep).2
  have hcomp : 2*m*(klDiv mu nu).toReal ≤ Chi mu nu := by
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ 2*m by positivity)
    have hEq : (2*m)*(m⁻¹/2*Chi mu nu) = Chi mu nu := by
      field_simp [hm.ne']
    rwa [hEq] at h
  have hs : 0 ≤ (M⁻¹/2)*(t*(1-t)) :=
    mul_nonneg (div_nonneg (inv_nonneg.mpr hM.le) (by norm_num))
      (mul_nonneg ht (sub_nonneg.mpr ht1))
  have hd := mul_le_mul_of_nonneg_left hcomp hs
  have hEq : (M⁻¹/2)*(t*(1-t))*(2*m*(klDiv mu nu).toReal) =
      t*(1-t)*(m/M)*(klDiv mu nu).toReal := by ring
  rw [hEq] at hd
  change IsProbabilityMeasure w ∧ w.map Prod.fst = Marg beta D ∧
    w.map Prod.snd = Marg beta E ∧ Refresh t (Marg beta D) nu = nu ∧
    Chi w nu = t^2*Chi mu nu ∧ klDiv w nu ≠ ⊤ ∧
    (klDiv w nu).toReal ≤ (t-t*(1-t)*(m/M))*(klDiv mu nu).toReal
  refine ⟨hprob,hmarg.1,hmarg.2,href,hchi,?_ ,?_⟩
  · rw [hw]
    exact hl.1
  · rw [hw]
    calc
      _ ≤ t*(klDiv mu nu).toReal - (M⁻¹/2)*(t*(1-t))*Chi mu nu := hl.2
      _ ≤ t*(klDiv mu nu).toReal - t*(1-t)*(m/M)*(klDiv mu nu).toReal :=
        sub_le_sub_left hd _
      _ = _ := by ring

end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_mix_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_mix_self
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_mix_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_mix_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_mix_ac
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_mix_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_chi2_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_scalar_refresh_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_kl_refresh_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_refresh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_refresh_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_refresh_marginals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_refresh_reference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYS_wilson_refresh
