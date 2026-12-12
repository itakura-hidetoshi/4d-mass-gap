import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFullMarkovHeatBathSemigroupV5_PZ37BAA
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! Genuine entropy convergence of the finite-volume Wilson heat-bath Markov semigroup.
The entropy uses the existing AZY functional on the actual L2 representatives.
No approximate tensorization, MLSI, physical Hamiltonian or continuum gap is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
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
local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "One" => p4Q2PZ37AZT_oneL2
local notation "Centered" => p4Q2PZ37AZU_centered
local notation "T" => p4Q2PZ37BAA_semigroup
local notation "NN" => p4Q2PZ37BAA_nonnegative
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "Ent" => p4Q2PZ37AZY_entropy
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance babProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance babCenteredComplete (beta : ℝ) (S : Finset IE) (A : Cfg) :
    CompleteSpace (Centered beta S A) := p4Q2PZ37AZV_centered_complete beta S A

def p4Q2PZ37BAB_mean (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) : ℝ :=
  ⟪One beta S A,u⟫_ℝ
local notation "Mean" => p4Q2PZ37BAB_mean

theorem p4Q2PZ37BAB_one_ae (beta : ℝ) (S : Finset IE) (A : Cfg) :
    ∀ᵐ U ∂Single beta S A, One beta S A U = 1 := by
  unfold p4Q2PZ37AZT_oneL2
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := Single beta S A)
    (𝕜 := ℝ) (1 : C(Cfg,ℝ))] with U hU
  exact hU.trans rfl

theorem p4Q2PZ37BAB_mean_integral (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) : Mean beta S A u = ∫ U, u U ∂Single beta S A := by
  unfold p4Q2PZ37BAB_mean
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p4Q2PZ37BAB_one_ae beta S A] with U hU
  rw [hU]
  change u U * 1 = u U
  exact mul_one _

theorem p4Q2PZ37BAB_mean_mass (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (u : H (Single beta S A)) :
    Mean beta S A (T beta S A t u) = Mean beta S A u :=
  p4Q2PZ37BAA_semigroup_mass beta S A t u

def p4Q2PZ37BAB_center (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) : H (Single beta S A) :=
  u - Mean beta S A u • One beta S A
local notation "Center" => p4Q2PZ37BAB_center

theorem p4Q2PZ37BAB_center_ae (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    ∀ᵐ U ∂Single beta S A, Center beta S A u U = u U - Mean beta S A u := by
  unfold p4Q2PZ37BAB_center
  filter_upwards [Lp.coeFn_sub u (Mean beta S A u • One beta S A),
    Lp.coeFn_smul (Mean beta S A u) (One beta S A),
    p4Q2PZ37BAB_one_ae beta S A] with U h1 h2 h3
  change (u - Mean beta S A u • One beta S A) U =
    u U - (Mean beta S A u • One beta S A) U at h1
  change (Mean beta S A u • One beta S A) U = Mean beta S A u * One beta S A U at h2
  rw [h1,h2,h3,mul_one]

theorem p4Q2PZ37BAB_center_mem (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) : Center beta S A u ∈ Centered beta S A := by
  apply (p4Q2PZ37AZU_mem_centered beta S A _).mpr
  unfold p4Q2PZ37BAB_center
  rw [inner_sub_right,inner_smul_right,p4Q2PZ37AZU_one_unit_pairing]
  unfold p4Q2PZ37BAB_mean
  rw [mul_one,sub_self]

theorem p4Q2PZ37BAB_center_commute (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (u : H (Single beta S A)) :
    Center beta S A (T beta S A t u) = T beta S A t (Center beta S A u) := by
  unfold p4Q2PZ37BAB_center
  rw [p4Q2PZ37BAB_mean_mass,map_sub,map_smul,p4Q2PZ37BAA_semigroup_one]

theorem p4Q2PZ37BAB_center_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (t : ℝ) (ht : 0 ≤ t) (u : H (Single beta S A)) :
    ‖Center beta S A (T beta S A t u)‖ ≤
      Real.exp (-(1-72*|beta|)*t)*‖Center beta S A u‖ := by
  let v : Centered beta S A := ⟨Center beta S A u,p4Q2PZ37BAB_center_mem beta S A u⟩
  have hd := p4Q2PZ37AZW_semigroup_decay beta S hS hb A v t ht
  change ‖(p4Q2PZ37AZW_semigroup beta S A t v : H (Single beta S A))‖ ≤
    Real.exp (-(1-72*|beta|)*t)*‖(v : H (Single beta S A))‖ at hd
  rw [p4Q2PZ37BAA_semigroup_centered] at hd
  rw [p4Q2PZ37BAB_center_commute]
  exact hd

theorem p4Q2PZ37BAB_center_square (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    ‖Center beta S A u‖^2 = ∫ U, (u U-Mean beta S A u)^2 ∂Single beta S A := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p4Q2PZ37BAB_center_ae beta S A u] with U hU
  rw [hU]
  change (u U-Mean beta S A u)*(u U-Mean beta S A u) = (u U-Mean beta S A u)^2
  ring

theorem p4Q2PZ37BAB_bounds_preserved (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t a b : ℝ) (ht : 0 ≤ t) (u : H (Single beta S A))
    (hlo : ∀ᵐ U ∂Single beta S A, a ≤ u U)
    (hhi : ∀ᵐ U ∂Single beta S A, u U ≤ b) :
    (∀ᵐ U ∂Single beta S A, a ≤ T beta S A t u U) ∧
    (∀ᵐ U ∂Single beta S A, T beta S A t u U ≤ b) := by
  have hl : NN (Single beta S A) (u-a • One beta S A) := by
    filter_upwards [Lp.coeFn_sub u (a • One beta S A),Lp.coeFn_smul a (One beta S A),
      p4Q2PZ37BAB_one_ae beta S A,hlo] with U h1 h2 h3 h4
    change (u-a • One beta S A) U = u U-(a • One beta S A) U at h1
    change (a • One beta S A) U = a*One beta S A U at h2
    rw [h1,h2,h3,mul_one]
    exact sub_nonneg.mpr h4
  have hh : NN (Single beta S A) (b • One beta S A-u) := by
    filter_upwards [Lp.coeFn_sub (b • One beta S A) u,Lp.coeFn_smul b (One beta S A),
      p4Q2PZ37BAB_one_ae beta S A,hhi] with U h1 h2 h3 h4
    change (b • One beta S A-u) U = (b • One beta S A) U-u U at h1
    change (b • One beta S A) U = b*One beta S A U at h2
    rw [h1,h2,h3,mul_one]
    exact sub_nonneg.mpr h4
  have hl' := p4Q2PZ37BAA_semigroup_lower beta S A t a ht u hl
  have hh' := p4Q2PZ37BAA_semigroup_upper beta S A t b ht u hh
  constructor
  · filter_upwards [Lp.coeFn_sub (T beta S A t u) (a • One beta S A),
      Lp.coeFn_smul a (One beta S A),p4Q2PZ37BAB_one_ae beta S A,hl'] with U h1 h2 h3 h4
    change 0 ≤ (T beta S A t u-a • One beta S A) U at h4
    change (T beta S A t u-a • One beta S A) U =
      T beta S A t u U-(a • One beta S A) U at h1
    change (a • One beta S A) U = a*One beta S A U at h2
    rw [h1,h2,h3,mul_one] at h4
    exact sub_nonneg.mp h4
  · filter_upwards [Lp.coeFn_sub (b • One beta S A) (T beta S A t u),
      Lp.coeFn_smul b (One beta S A),p4Q2PZ37BAB_one_ae beta S A,hh'] with U h1 h2 h3 h4
    change 0 ≤ (b • One beta S A-T beta S A t u) U at h4
    change (b • One beta S A-T beta S A t u) U =
      (b • One beta S A) U-T beta S A t u U at h1
    change (b • One beta S A) U = b*One beta S A U at h2
    rw [h1,h2,h3,mul_one] at h4
    exact sub_nonneg.mp h4

theorem p4Q2PZ37BAB_mean_lower (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) (a : ℝ)
    (hlo : ∀ᵐ U ∂Single beta S A, a ≤ u U) : a ≤ Mean beta S A u := by
  rw [p4Q2PZ37BAB_mean_integral]
  have hi : Integrable (fun U => u U) (Single beta S A) := (Lp.memLp u).integrable (by norm_num)
  calc
    a = ∫ _ : Cfg, a ∂Single beta S A := by simp
    _ ≤ _ := integral_mono_ae (integrable_const a) hi hlo

theorem p4Q2PZ37BAB_corrected_convex (a b : ℝ) (ha : 0 < a) :
    ConvexOn ℝ (Icc a b) (fun x : ℝ => (a⁻¹/2)*x^2-Phi x) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x => a⁻¹*x-(Real.log x+1))
    (f'' := fun x => a⁻¹-x⁻¹) (convex_Icc a b) ?_ ?_ ?_ ?_
  · exact ((continuous_const.mul (continuous_id.pow 2)).sub Real.continuous_mul_log).continuousOn
  · intro x hx
    have hx' : x ∈ Ioo a b := by rwa [interior_Icc] at hx
    have hp : 0 < x := ha.trans hx'.1
    have hd := ((hasDerivAt_pow 2 x).const_mul (a⁻¹/2)).sub (Real.hasDerivAt_mul_log hp.ne')
    convert hd.hasDerivWithinAt using 1; ring
  · intro x hx
    have hx' : x ∈ Ioo a b := by rwa [interior_Icc] at hx
    have hp : 0 < x := ha.trans hx'.1
    have hd := ((hasDerivAt_id x).const_mul a⁻¹).sub ((Real.hasDerivAt_log hp.ne').add_const 1)
    convert hd.hasDerivWithinAt using 1; ring
  · intro x hx
    have hx' : x ∈ Ioo a b := by rwa [interior_Icc] at hx
    exact sub_nonneg.mpr ((inv_le_inv₀ (ha.trans hx'.1) ha).2 hx'.1.le)

def p4Q2PZ37BAB_remainder (x m : ℝ) : ℝ :=
  Phi x-Phi m-(1+Real.log m)*(x-m)
local notation "Rem" => p4Q2PZ37BAB_remainder

theorem p4Q2PZ37BAB_remainder_bounds (a x m : ℝ) (ha : 0 < a)
    (hx : a ≤ x) (hm : a ≤ m) :
    0 ≤ Rem x m ∧ Rem x m ≤ (a⁻¹/2)*(x-m)^2 := by
  have hxp : 0 < x := ha.trans_le hx
  have hmp : 0 < m := ha.trans_le hm
  constructor
  · have h := p4Q2PZ37AZY_phi_tangent x m hxp hmp
    unfold p4Q2PZ37BAB_remainder
    linarith
  · let g : ℝ → ℝ := fun y => (a⁻¹/2)*y^2-Phi y
    let b := max x m
    have hc : ConvexOn ℝ (Icc a b) g := p4Q2PZ37BAB_corrected_convex a b ha
    have hx' : x ∈ Icc a b := ⟨hx,le_max_left _ _⟩
    have hm' : m ∈ Icc a b := ⟨hm,le_max_right _ _⟩
    have hd : HasDerivAt g (a⁻¹*m-(Real.log m+1)) m := by
      have h := ((hasDerivAt_pow 2 m).const_mul (a⁻¹/2)).sub (Real.hasDerivAt_mul_log hmp.ne')
      convert h using 1; ring
    have htan : g m+(a⁻¹*m-(Real.log m+1))*(x-m) ≤ g x := by
      rcases lt_trichotomy x m with hlt | heq | hgt
      · have h := hc.slope_le_of_hasDerivAt hx' hm' hlt hd
        rw [slope_def_field] at h
        have h' := (div_le_iff₀ (sub_pos.mpr hlt)).mp h
        linarith
      · subst x
        simp
      · have h := hc.le_slope_of_hasDerivAt hm' hx' hgt hd
        rw [slope_def_field] at h
        have h' := (le_div_iff₀ (sub_pos.mpr hgt)).mp h
        linarith
    dsimp [g] at htan
    unfold p4Q2PZ37BAB_remainder
    nlinarith only [htan]

theorem p4Q2PZ37BAB_entropy_bounds (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ᵐ U ∂Single beta S A, a ≤ u U) :
    Integrable (fun U => Phi (u U)) (Single beta S A) ∧
      0 ≤ Ent (Single beta S A) (fun U => u U) ∧
      Ent (Single beta S A) (fun U => u U) ≤
        (a⁻¹/2)*‖Center beta S A u‖^2 := by
  let mu := Single beta S A
  let m := Mean beta S A u
  have hm : a ≤ m := p4Q2PZ37BAB_mean_lower beta S A u a hlo
  have hi : Integrable (fun U => u U) mu := (Lp.memLp u).integrable (by norm_num)
  have hmi : (∫ U, u U ∂mu) = m := (p4Q2PZ37BAB_mean_integral beta S A u).symm
  have hsub : Integrable (fun U => u U-m) mu := hi.sub (integrable_const m)
  have hsq : Integrable (fun U => (u U-m)^2) mu := by
    have h := (Lp.memLp (Center beta S A u)).integrable_sq
    apply h.congr
    filter_upwards [p4Q2PZ37BAB_center_ae beta S A u] with U hU
    rw [hU]
  have hupper : Integrable (fun U => (a⁻¹/2)*(u U-m)^2) mu := hsq.const_mul _
  have hcont : Continuous (fun x : ℝ => Rem x m) :=
    (Real.continuous_mul_log.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hrem : Integrable (fun U => Rem (u U) m) mu := by
    refine hupper.mono' (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [hlo] with U hU
    have h := p4Q2PZ37BAB_remainder_bounds a (u U) m ha hU hm
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have hlin : Integrable (fun U => (1+Real.log m)*(u U-m)) mu := hsub.const_mul _
  have heq : (fun U => Rem (u U) m + Phi m + (1+Real.log m)*(u U-m)) =
      (fun U => Phi (u U)) := by
    funext U
    unfold p4Q2PZ37BAB_remainder
    ring
  have hphi : Integrable (fun U => Phi (u U)) mu := by
    rw [← heq]
    exact (hrem.add (integrable_const _)).add hlin
  have hzero : (∫ U, u U-m ∂mu) = 0 := by
    rw [integral_sub hi (integrable_const m),hmi]
    simp
  have hsplit : (∫ U, Rem (u U) m + Phi m + (1+Real.log m)*(u U-m) ∂mu) =
      (∫ U, Rem (u U) m + Phi m ∂mu) + (∫ U, (1+Real.log m)*(u U-m) ∂mu) :=
    integral_add (hrem.add (integrable_const (Phi m))) hlin
  have hsplit' : (∫ U, Rem (u U) m + Phi m ∂mu) =
      (∫ U, Rem (u U) m ∂mu) + (∫ _ : Cfg, Phi m ∂mu) :=
    integral_add hrem (integrable_const (Phi m))
  have hEnt : Ent mu (fun U => u U) = ∫ U, Rem (u U) m ∂mu := by
    unfold p4Q2PZ37AZY_entropy
    rw [hmi,← heq,hsplit,hsplit',integral_const_mul,hzero]
    simp
  refine ⟨hphi,?_,?_⟩
  · rw [hEnt]
    apply integral_nonneg_of_ae
    filter_upwards [hlo] with U hU
    exact (p4Q2PZ37BAB_remainder_bounds a (u U) m ha hU hm).1
  · rw [hEnt,p4Q2PZ37BAB_center_square]
    have h := integral_mono_ae hrem hupper (by
      filter_upwards [hlo] with U hU
      exact (p4Q2PZ37BAB_remainder_bounds a (u U) m ha hU hm).2)
    rw [integral_const_mul] at h
    exact h

theorem p4Q2PZ37BAB_entropy_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (t a b : ℝ) (ht : 0 ≤ t) (ha : 0 < a) (u : H (Single beta S A))
    (hlo : ∀ᵐ U ∂Single beta S A, a ≤ u U)
    (hhi : ∀ᵐ U ∂Single beta S A, u U ≤ b) :
    0 ≤ Ent (Single beta S A) (fun U => T beta S A t u U) ∧
    Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      Real.exp (-2*(1-72*|beta|)*t)*‖Center beta S A u‖^2/(2*a) := by
  have hbounds := p4Q2PZ37BAB_bounds_preserved beta S A t a b ht u hlo hhi
  have he := p4Q2PZ37BAB_entropy_bounds beta S A (T beta S A t u) a ha hbounds.1
  refine ⟨he.2.1,he.2.2.trans ?_⟩
  have hd := p4Q2PZ37BAB_center_decay beta S hS hb A t ht u
  have hs : ‖Center beta S A (T beta S A t u)‖^2 ≤
      (Real.exp (-(1-72*|beta|)*t)*‖Center beta S A u‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hd 2
  calc
    _ ≤ (a⁻¹/2)*(Real.exp (-(1-72*|beta|)*t)*‖Center beta S A u‖)^2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      have hex : (Real.exp (-(1-72*|beta|)*t))^2 = Real.exp (-2*(1-72*|beta|)*t) := by
        rw [pow_two,← Real.exp_add]
        congr 1
        ring
      rw [mul_pow,hex]
      field_simp [ha.ne']

theorem p4Q2PZ37BAB_entropy_tendsto (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hlo : ∀ᵐ U ∂Single beta S A, a ≤ u U)
    (hhi : ∀ᵐ U ∂Single beta S A, u U ≤ b) :
    Tendsto (fun t : ℝ => Ent (Single beta S A) (fun U => T beta S A t u U))
      atTop (𝓝 0) := by
  have hc : 0 < 2*(1-72*|beta|) := by linarith
  have hscale : Tendsto (fun t : ℝ => (2*(1-72*|beta|))*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have hExp : Tendsto (fun t : ℝ => Real.exp (-2*(1-72*|beta|)*t)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
    simpa only [Function.comp_def,neg_mul] using h
  have hlim : Tendsto (fun t : ℝ => Real.exp (-2*(1-72*|beta|)*t)*
      ‖Center beta S A u‖^2/(2*a)) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_div] using (hExp.mul_const (‖Center beta S A u‖^2)).div_const (2*a)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (p4Q2PZ37BAB_entropy_decay beta S hS hb A t a b ht ha u hlo hhi).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (p4Q2PZ37BAB_entropy_decay beta S hS hb A t a b ht ha u hlo hhi).2

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_one_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_mean_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_mean_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_center_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_center_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_center_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_center_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_center_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_bounds_preserved
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_mean_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_corrected_convex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_remainder_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_entropy_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_entropy_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAB_entropy_tendsto
