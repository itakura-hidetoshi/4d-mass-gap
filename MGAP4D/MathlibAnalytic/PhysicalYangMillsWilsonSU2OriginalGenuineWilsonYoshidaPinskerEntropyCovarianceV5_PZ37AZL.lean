import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonYoshidaVarianceEntropyCovarianceV5_PZ37AZK
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Density-upper-bound-free entropy covariance. The sharp Pinsker constant
is approached via the scalar rational lower bound for klFun and weighted
Young's inequality. The abstract density estimate allows integrable,
possibly unbounded nonnegative densities with finite entropy.
Wilson specializations retain the certified continuous-cylinder DLR domain.
No volume-uniform SG, LS, or physical Hamiltonian gap is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

theorem p4Q2PZ37AZL_scalar_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => klFun t - (3/2)*(t-4+9/(t+2)))
      (Real.log x - (3/2)*(1-9/(x+2)^2)) x := by
  have hne : x+2 ≠ 0 := ne_of_gt (by linarith)
  have hden : HasDerivAt (fun t : ℝ => t+2) 1 x :=
    (hasDerivAt_id x).add_const 2
  have hfrac : HasDerivAt (fun t : ℝ => 9/(t+2)) (-9/(x+2)^2) x := by
    convert (hasDerivAt_const x (9 : ℝ)).fun_div hden hne using 1; ring
  have hd := (hasDerivAt_klFun hx.ne').sub
    ((((hasDerivAt_id x).sub_const 4).add hfrac).const_mul (3/2 : ℝ))
  convert hd using 1; ring

theorem p4Q2PZ37AZL_scalar_deriv2 (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => Real.log t - (3/2)*(1-9/(t+2)^2))
      (x⁻¹ - 27/(x+2)^3) x := by
  have hne : x+2 ≠ 0 := ne_of_gt (by linarith)
  have hden : HasDerivAt (fun t : ℝ => t+2) 1 x :=
    (hasDerivAt_id x).add_const 2
  have hden2 : HasDerivAt (fun t : ℝ => (t+2)^2) (2*(x+2)) x := by
    convert hden.pow 2 using 1; simp
  have hfrac : HasDerivAt (fun t : ℝ => 9/(t+2)^2) (-18/(x+2)^3) x := by
    convert (hasDerivAt_const x (9 : ℝ)).fun_div hden2 (pow_ne_zero 2 hne) using 1;
      field_simp [hne]; ring
  have hd := (Real.hasDerivAt_log hx.ne').sub
    (((hasDerivAt_const x (1 : ℝ)).sub hfrac).const_mul (3/2 : ℝ))
  convert hd using 1; ring

theorem p4Q2PZ37AZL_scalar_convex :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => klFun t - (3/2)*(t-4+9/(t+2))) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun t => Real.log t - (3/2)*(1-9/(t+2)^2))
    (f'' := fun t => t⁻¹ - 27/(t+2)^3) (convex_Ici _) ?_ ?_ ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => 9/(t+2)) (Ici 0) :=
      continuousOn_const.div (continuous_id.add continuous_const).continuousOn
        (fun t ht => ne_of_gt (by have h : 0 ≤ t := ht; linarith))
    exact continuous_klFun.continuousOn.sub
      (continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.add hc))
  · intro x hx
    have h : 0 < x := by simpa only [interior_Ici,mem_Ioi] using hx
    exact (p4Q2PZ37AZL_scalar_deriv x h).hasDerivWithinAt
  · intro x hx
    have h : 0 < x := by simpa only [interior_Ici,mem_Ioi] using hx
    exact (p4Q2PZ37AZL_scalar_deriv2 x h).hasDerivWithinAt
  · intro x hx
    have h : 0 < x := by simpa only [interior_Ici,mem_Ioi] using hx
    have hp : 0 < x+2 := by linarith
    have hc : 27*x ≤ (x+2)^3 := by
      nlinarith [mul_nonneg (sq_nonneg (x-1)) (show 0 ≤ x+8 by linarith)]
    have hle : 27/(x+2)^3 ≤ 1/x :=
      (div_le_div_iff₀ (pow_pos hp 3) h).2 (by simpa only [one_mul] using hc)
    exact sub_nonneg.mpr (by simpa only [one_div] using hle)

theorem p4Q2PZ37AZL_scalar_weighted (x : ℝ) (hx : 0 ≤ x) :
    3*(x-1)^2 ≤ 2*(x+2)*klFun x := by
  let g : ℝ → ℝ := fun t => klFun t - (3/2)*(t-4+9/(t+2))
  have hd : HasDerivAt g 0 1 := by
    convert p4Q2PZ37AZL_scalar_deriv 1 zero_lt_one using 1; norm_num
  have hmin : g 1 ≤ g x :=
    p4Q2PZ37AYR_convex_min (Ici 0) g p4Q2PZ37AZL_scalar_convex (by norm_num) hd x hx
  have hzero : g 1 = 0 := by norm_num [g,klFun_one]
  rw [hzero] at hmin
  change 0 ≤ klFun x - (3/2)*(x-4+9/(x+2)) at hmin
  have hp : 0 < x+2 := by linarith
  have hr : (3/2)*(x-4+9/(x+2)) = ((3/2)*(x-1)^2)/(x+2) := by
    field_simp [hp.ne']; ring
  have hle := sub_nonneg.mp hmin
  rw [hr] at hle
  have hmul := (div_le_iff₀ hp).1 hle
  nlinarith only [hmul]

theorem p4Q2PZ37AZL_weighted_young (x t : ℝ) (hx : 0 ≤ x) :
    t*|x-1| ≤ (t^2/2)*((x+2)/3)+klFun x := by
  have hs : |x-1|^2 ≤ 2*((x+2)/3)*klFun x := by
    rw [sq_abs]
    nlinarith only [p4Q2PZ37AZL_scalar_weighted x hx]
  have hp : 0 < 2*((x+2)/3) := by linarith
  by_contra! hbad
  have hscaled := mul_lt_mul_of_pos_left hbad hp
  nlinarith only [hs,hscaled,sq_nonneg (|x-1|-t*((x+2)/3))]

section Abstract
variable {X : Type*} [MeasurableSpace X]

theorem p4Q2PZ37AZL_density_pinsker (mu : Measure X) [IsProbabilityMeasure mu]
    (r : X → ℝ) (hr : Integrable r mu)
    (he : Integrable (fun x => klFun (r x)) mu)
    (hpos : ∀ᵐ x ∂mu, 0 ≤ r x) (hn : (∫ x, r x ∂mu) = 1) :
    (∫ x, |r x-1| ∂mu) ≤ Real.sqrt (2*(∫ x, klFun (r x) ∂mu)) := by
  let t := ∫ x, |r x-1| ∂mu
  have ha : Integrable (fun x => |r x-1|) mu := (hr.sub (integrable_const 1)).abs
  have hw : Integrable (fun x => (r x+2)/3) mu :=
    (hr.add (integrable_const 2)).div_const 3
  have hnw : (∫ x, (r x+2)/3 ∂mu) = 1 := by
    rw [integral_div,integral_add hr (integrable_const (2 : ℝ)),hn]
    norm_num
  have hi : Integrable (fun x => t*|r x-1|) mu := ha.const_mul t
  have hj : Integrable (fun x => (t^2/2)*((r x+2)/3)+klFun (r x)) mu :=
    (hw.const_mul (t^2/2)).add he
  have hh := integral_mono_ae hi hj (hpos.mono (fun x hx =>
    p4Q2PZ37AZL_weighted_young (r x) t hx))
  have h1 : (∫ x, t*|r x-1| ∂mu) = t*t := by
    rw [integral_const_mul]
  have h2 : (∫ x, (t^2/2)*((r x+2)/3)+klFun (r x) ∂mu) =
      t^2/2 + ∫ x, klFun (r x) ∂mu := by
    rw [integral_add (hw.const_mul (t^2/2)) he,integral_const_mul,hnw,mul_one]
  rw [h1,h2] at hh
  have hs : t^2 ≤ 2*(∫ x, klFun (r x) ∂mu) := by nlinarith only [hh]
  exact Real.le_sqrt_of_sq_le hs

theorem p4Q2PZ37AZL_rnDeriv_pinsker (mu nu : Measure X)
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu] (hf : klDiv mu nu ≠ ⊤) :
    (∫ x, |(mu.rnDeriv nu x).toReal-1| ∂nu) ≤ Real.sqrt (2*(klDiv mu nu).toReal) := by
  obtain ⟨hac,hllr⟩ := klDiv_ne_top_iff.mp hf
  have he := (integrable_klFun_rnDeriv_iff hac).2 hllr
  rw [toReal_klDiv_eq_integral_klFun hac]
  apply p4Q2PZ37AZL_density_pinsker nu _
    Measure.integrable_toReal_rnDeriv he
    (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
  rw [Measure.integral_toReal_rnDeriv hac]
  simp

theorem p4Q2PZ37AZL_density_test (mu : Measure X) [IsProbabilityMeasure mu]
    (r k : X → ℝ) (hr : Integrable r mu)
    (he : Integrable (fun x => klFun (r x)) mu)
    (hpos : ∀ᵐ x ∂mu, 0 ≤ r x) (hn : (∫ x, r x ∂mu) = 1)
    (hp : Integrable (fun x => (r x-1)*k x) mu)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ᵐ x ∂mu, |k x| ≤ C) :
    |∫ x, (r x-1)*k x ∂mu| ≤ C*Real.sqrt (2*(∫ x, klFun (r x) ∂mu)) := by
  have ha : Integrable (fun x => |r x-1|) mu := (hr.sub (integrable_const 1)).abs
  calc
    _ ≤ ∫ x, |(r x-1)*k x| ∂mu := abs_integral_le_integral_abs
    _ ≤ ∫ x, C*|r x-1| ∂mu := by
      apply integral_mono_ae hp.abs (ha.const_mul C)
      filter_upwards [hb] with x hx
      rw [abs_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    _ = C*(∫ x, |r x-1| ∂mu) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (p4Q2PZ37AZL_density_pinsker mu r hr he hpos hn) hC
end Abstract

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Single" => p4Q2PZ37AYY_single
local notation "DLR" => p4Q2PZ37AYG_cylinderDLR
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Reach" => p4Q2PZ37AYV_reach
local notation "E" => p4Q2PZ37AZE_envelope
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AZL_dlr_entropy_covariance (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (D F J : Finset IE) (hFD : F ⊆ D) (hDJ : Disjoint D J)
    (hq : Q beta < 1) (O r : Cfg → ℝ) (hOc : Continuous O) (hrc : Continuous r)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocr : Local J r) (d : IE → ℕ)
    (hreach : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e)
    (hpos : ∀ U, 0 ≤ r U) (hn : (∫ U, r U ∂(mu : Measure Cfg)) = 1) :
    |(∫ U, r U * O U ∂(mu : Measure Cfg)) - (∫ U, O U ∂(mu : Measure Cfg))| ≤
      ((2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)) *
        Real.sqrt (2*(∫ U, klFun (r U) ∂(mu : Measure Cfg))) := by
  let m := ∫ V, O V ∂(mu : Measure Cfg)
  let k : Cfg → ℝ := fun U => R beta D O U - m
  have hk : Continuous k :=
    (p4Q2PZ37AZF_refresh_cont beta D O hOc).sub continuous_const
  have hi : Integrable (R beta D O) (mu : Measure Cfg) :=
    (p4Q2PZ37AZF_refresh_cont beta D O hOc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz : (∫ U, k U ∂(mu : Measure Cfg)) = 0 := by
    change (∫ U, R beta D O U - m ∂(mu : Measure Cfg)) = 0
    rw [integral_sub hi (integrable_const m),
      p4Q2PZ37AZH_dlr_invariance beta mu hdlr D F O hOc hlocO]
    simp [m]
  have hr : Integrable r (mu : Measure Cfg) :=
    hrc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Integrable (fun U => klFun (r U)) (mu : Measure Cfg) :=
    (continuous_klFun.comp hrc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : Integrable (fun U => (r U-1)*k U) (mu : Measure Cfg) :=
    ((hrc.sub continuous_const).mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hid := p4Q2PZ37AZH_covariance_identity beta mu hdlr D F J hDJ O r hOc hrc hlocO hlocr
  rw [hn,one_mul] at hid
  rw [hid]
  change |∫ U, r U*k U ∂(mu : Measure Cfg)| ≤ _
  rw [p4Q2PZ37AZK_center_factor (mu : Measure Cfg) r k hrc hk hz,hn]
  exact p4Q2PZ37AZL_density_test (mu : Measure Cfg) r k hr he
    (Eventually.of_forall hpos) hn hp _
    (p4Q2PZ37AZK_boundary_bound_nonneg beta M F d hq hM)
    (Eventually.of_forall (fun U => p4Q2PZ37AZH_centered_refresh_bound beta mu hdlr D F hFD U
      hq O hOc M hM hO hlocO d hreach))

theorem p4Q2PZ37AZL_finite_entropy_covariance (beta : ℝ) (D S F J : Finset IE)
    (hDS : D ⊆ S) (hFD : F ⊆ D) (hDJ : Disjoint D J) (A : Cfg)
    (hq : Q beta < 1) (O r : Cfg → ℝ) (hOc : Continuous O) (hrc : Continuous r)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocr : Local J r) (d : IE → ℕ)
    (hreach : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e)
    (hpos : ∀ U, 0 ≤ r U) (hn : (∫ U, r U ∂Single beta S A) = 1) :
    |(∫ U, r U * O U ∂Single beta S A) - (∫ U, O U ∂Single beta S A)| ≤
      ((2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)) *
        Real.sqrt (2*(∫ U, klFun (r U) ∂Single beta S A)) := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  let m := ∫ V, O V ∂mu
  let k : Cfg → ℝ := fun U => R beta D O U - m
  have hk : Continuous k :=
    (p4Q2PZ37AZF_refresh_cont beta D O hOc).sub continuous_const
  have hi : Integrable (R beta D O) mu :=
    p4Q2PZ37AZF_refresh_integrable beta D S A O hOc
  have hz : (∫ U, k U ∂mu) = 0 := by
    change (∫ U, R beta D O U - m ∂mu) = 0
    rw [integral_sub hi (integrable_const m),
      p4Q2PZ37AZF_refresh_invariance beta D S hDS A O hOc]
    simp [m,mu]
  have hr : Integrable r mu :=
    hrc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Integrable (fun U => klFun (r U)) mu :=
    (continuous_klFun.comp hrc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : Integrable (fun U => (r U-1)*k U) mu :=
    ((hrc.sub continuous_const).mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hn' : (∫ U, r U ∂mu) = 1 := hn
  have hid := p4Q2PZ37AZF_covariance_identity beta D S J hDS hDJ A O r hOc hrc hlocr
  rw [hn,one_mul] at hid
  rw [hid]
  change |∫ U, r U*k U ∂mu| ≤ _
  rw [p4Q2PZ37AZK_center_factor mu r k hrc hk hz,hn']
  exact p4Q2PZ37AZL_density_test mu r k hr he (Eventually.of_forall hpos) hn' hp _
    (p4Q2PZ37AZK_boundary_bound_nonneg beta M F d hq hM)
    (Eventually.of_forall (fun U => p4Q2PZ37AZF_centered_refresh_bound beta D S F hDS hFD A U
      hq O hOc M hM hO hlocO d hreach))

theorem p4Q2PZ37AZL_dlr_ball_entropy (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (F J : Finset IE) (d : ℕ)
    (hJ : Disjoint (Ball F d) J) (hq : Q beta < 1)
    (O r : Cfg → ℝ) (hOc : Continuous O) (hrc : Continuous r)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocr : Local J r)
    (hpos : ∀ U, 0 ≤ r U) (hn : (∫ U, r U ∂(mu : Measure Cfg)) = 1) :
    |(∫ U, r U * O U ∂(mu : Measure Cfg)) - (∫ U, O U ∂(mu : Measure Cfg))| ≤
      ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        Real.sqrt (2*(∫ U, klFun (r U) ∂(mu : Measure Cfg))) := by
  have hF : F ⊆ Ball F d := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  calc
    _ ≤ ((2*M) * ∑ e ∈ F, (Q beta)^d * Q beta / (1-Q beta)) *
        Real.sqrt (2*(∫ U, klFun (r U) ∂(mu : Measure Cfg))) :=
      p4Q2PZ37AZL_dlr_entropy_covariance beta mu hdlr (Ball F d) F J hF hJ hq O r
        hOc hrc M hM hO hlocO hlocr (fun _ => d) (p4Q2PZ37AZG_ball_boundary_nonreach F d) hpos hn
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

theorem p4Q2PZ37AZL_finite_ball_entropy (beta : ℝ) (S F J : Finset IE) (A : Cfg)
    (d : ℕ) (hS : Ball F d ⊆ S) (hJ : Disjoint (Ball F d) J) (hq : Q beta < 1)
    (O r : Cfg → ℝ) (hOc : Continuous O) (hrc : Continuous r)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocr : Local J r)
    (hpos : ∀ U, 0 ≤ r U) (hn : (∫ U, r U ∂Single beta S A) = 1) :
    |(∫ U, r U * O U ∂Single beta S A) - (∫ U, O U ∂Single beta S A)| ≤
      ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        Real.sqrt (2*(∫ U, klFun (r U) ∂Single beta S A)) := by
  have hF : F ⊆ Ball F d := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  calc
    _ ≤ ((2*M) * ∑ e ∈ F, (Q beta)^d * Q beta / (1-Q beta)) *
        Real.sqrt (2*(∫ U, klFun (r U) ∂Single beta S A)) :=
      p4Q2PZ37AZL_finite_entropy_covariance beta (Ball F d) S F J hS hF hJ A hq O r
        hOc hrc M hM hO hlocO hlocr (fun _ => d) (p4Q2PZ37AZG_ball_boundary_nonreach F d) hpos hn
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

theorem p4Q2PZ37AZL_coordinate_entropy (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (F J : Finset IE) (d : ℕ)
    (hsep : ∀ e ∈ F, ∀ f ∈ J, ∃ i : Fin 4, (d : ℤ) < |f.1 i - e.1 i|)
    (hq : Q beta < 1) (O r : Cfg → ℝ) (hOc : Continuous O) (hrc : Continuous r)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocr : Local J r)
    (hpos : ∀ U, 0 ≤ r U) (hn : (∫ U, r U ∂(mu : Measure Cfg)) = 1) :
    |(∫ U, r U * O U ∂(mu : Measure Cfg)) - (∫ U, O U ∂(mu : Measure Cfg))| ≤
      ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        Real.sqrt (2*(∫ U, klFun (r U) ∂(mu : Measure Cfg))) :=
  p4Q2PZ37AZL_dlr_ball_entropy beta mu hdlr F J d
    (p4Q2PZ37AZG_ball_disjoint_coordinate F J d hsep) hq O r hOc hrc M hM hO
    hlocO hlocr hpos hn

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_scalar_deriv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_scalar_deriv2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_scalar_convex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_scalar_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_weighted_young
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_density_pinsker
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_rnDeriv_pinsker
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_density_test
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_dlr_entropy_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_finite_entropy_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_dlr_ball_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_finite_ball_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZL_coordinate_entropy
