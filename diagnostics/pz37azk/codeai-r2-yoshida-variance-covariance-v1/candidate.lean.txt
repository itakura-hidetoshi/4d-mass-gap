import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonHeatBathDirichletBalanceV5_PZ37AZJ
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Yoshida-type variance-sensitive covariance decay for genuine Wilson specifications.
The second observable is controlled by the certified spatial refresh oscillation.
The first is controlled by its actual variance, not its sup norm. The entropy
corollary uses an explicitly bounded positive normalized density and AYR.
Neither an unbounded-spin transfer nor a uniform functional inequality is assumed. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Single" => p4Q2PZ37AYY_single
local notation "DLR" => p4Q2PZ37AYG_cylinderDLR
local notation "Law" => p4Q2PZ37AYA_law
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Reach" => p4Q2PZ37AYV_reach
local notation "E" => p4Q2PZ37AZE_envelope
local notation "Var" => p4Q2PZ37AZJ_variance
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AZK_centered_square (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (f : Cfg → ℝ) (hf : Continuous f) :
    Var mu f = ∫ U, (f U - (∫ V, f V ∂mu))^2 ∂mu := by
  let m := ∫ V, f V ∂mu
  have hfi : Integrable f mu :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : Integrable (fun V => (f V)^2) mu :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlin : Integrable (fun V => (2*m)*f V) mu := hfi.const_mul _
  have hc : Integrable (fun _ : Cfg => m^2) mu := integrable_const _
  have hm : (∫ V, f V ∂mu) = m := rfl
  change (∫ V, (f V)^2 ∂mu) - m^2 = ∫ V, (f V-m)^2 ∂mu
  calc
    _ = ((∫ V, (f V)^2 ∂mu) - (2*m)*m) + m^2 := by ring
    _ = (∫ V, (f V)^2 - (2*m)*f V + m^2 ∂mu) := by
      have hadd : (∫ V, (f V)^2 - (2*m)*f V + m^2 ∂mu) =
          (∫ V, (f V)^2 - (2*m)*f V ∂mu) + (∫ _ : Cfg, m^2 ∂mu) :=
        integral_add (hsq.sub hlin) hc
      have hsub : (∫ V, (f V)^2 - (2*m)*f V ∂mu) =
          (∫ V, (f V)^2 ∂mu) - (∫ V, (2*m)*f V ∂mu) :=
        integral_sub hsq hlin
      have hconst : (∫ _ : Cfg, m^2 ∂mu) = m^2 := by simp
      rw [hadd,hsub,integral_const_mul,hm,hconst]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with V
      ring

theorem p4Q2PZ37AZK_variance_nonneg (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (f : Cfg → ℝ) (hf : Continuous f) : 0 ≤ Var mu f := by
  rw [p4Q2PZ37AZK_centered_square mu f hf]
  exact integral_nonneg (fun U => sq_nonneg _)

theorem p4Q2PZ37AZK_centered_abs_mean (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ U, |f U - (∫ V, f V ∂mu)| ∂mu) ≤ Real.sqrt (Var mu f) := by
  let m := ∫ V, f V ∂mu
  let a : Cfg → ℝ := fun U => |f U - m|
  have ha : Continuous a := (hf.sub continuous_const).abs
  have hv := p4Q2PZ37AZK_variance_nonneg mu a ha
  have hs : (∫ U, (a U)^2 ∂mu) = ∫ U, (f U-m)^2 ∂mu := by
    apply integral_congr_ae
    filter_upwards [] with U
    simp [a, sq_abs]
  change 0 ≤ (∫ U, (a U)^2 ∂mu) - (∫ U, a U ∂mu)^2 at hv
  rw [hs, ← p4Q2PZ37AZK_centered_square mu f hf] at hv
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hv)

theorem p4Q2PZ37AZK_center_factor (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (f k : Cfg → ℝ) (hf : Continuous f) (hk : Continuous k)
    (hzero : (∫ U, k U ∂mu) = 0) :
    (∫ U, f U * k U ∂mu) = ∫ U, (f U - (∫ V, f V ∂mu)) * k U ∂mu := by
  let m := ∫ V, f V ∂mu
  have hi : Integrable (fun U => f U * k U) mu :=
    (hf.mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => m * k U) mu :=
    (continuous_const.mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = (∫ U, f U * k U ∂mu) - (∫ U, m * k U ∂mu) := by
      rw [integral_const_mul,hzero,mul_zero,sub_zero]
    _ = ∫ U, f U * k U - m * k U ∂mu := (integral_sub hi hj).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with U
      change f U * k U - m * k U = (f U-m)*k U
      ring

theorem p4Q2PZ37AZK_centered_product_bound (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (f k : Cfg → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ U, |k U| ≤ C) :
    |∫ U, (f U - (∫ V, f V ∂mu)) * k U ∂mu| ≤ C * Real.sqrt (Var mu f) := by
  let m := ∫ V, f V ∂mu
  have hi : Integrable (fun U => C * |f U - m|) mu :=
    (continuous_const.mul (hf.sub continuous_const).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ U, C * |f U-m| ∂mu := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [] with U
      rw [Real.norm_eq_abs,abs_mul]
      calc
        _ ≤ |f U-m| * C := mul_le_mul_of_nonneg_left (hb U) (abs_nonneg _)
        _ = _ := mul_comm _ _
    _ = C * (∫ U, |f U-m| ∂mu) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (p4Q2PZ37AZK_centered_abs_mean mu f hf) hC

theorem p4Q2PZ37AZK_boundary_bound_nonneg (beta M : ℝ) (F : Finset IE)
    (d : IE → ℕ) (hq : Q beta < 1) (hM : 0 ≤ M) :
    0 ≤ (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta) := by
  have hq0 := p4Q2PZ37AYV_rate_nonneg beta
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun e _ =>
    div_nonneg (mul_nonneg (pow_nonneg hq0 _) hq0) (sub_nonneg.mpr hq.le)))

theorem p4Q2PZ37AZK_dlr_variance_covariance (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (D F J : Finset IE) (hFD : F ⊆ D) (hDJ : Disjoint D J)
    (hq : Q beta < 1) (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocH : Local J H) (d : IE → ℕ)
    (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e) :
    |(∫ U, H U * O U ∂(mu : Measure Cfg)) -
      (∫ U, H U ∂(mu : Measure Cfg)) * (∫ U, O U ∂(mu : Measure Cfg))| ≤
      ((2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)) *
        Real.sqrt (Var (mu : Measure Cfg) H) := by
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
  rw [p4Q2PZ37AZH_covariance_identity beta mu hdlr D F J hDJ O H hOc hHc hlocO hlocH]
  change |∫ U, H U * k U ∂(mu : Measure Cfg)| ≤ _
  rw [p4Q2PZ37AZK_center_factor (mu : Measure Cfg) H k hHc hk hz]
  exact p4Q2PZ37AZK_centered_product_bound (mu : Measure Cfg) H k hHc _
    (p4Q2PZ37AZK_boundary_bound_nonneg beta M F d hq hM)
    (fun U => p4Q2PZ37AZH_centered_refresh_bound beta mu hdlr D F hFD U hq O hOc
      M hM hO hlocO d hr)

theorem p4Q2PZ37AZK_finite_variance_covariance (beta : ℝ) (D S F J : Finset IE)
    (hDS : D ⊆ S) (hFD : F ⊆ D) (hDJ : Disjoint D J) (A : Cfg)
    (hq : Q beta < 1) (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocH : Local J H) (d : IE → ℕ)
    (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e) :
    |(∫ U, H U * O U ∂Single beta S A) -
      (∫ U, H U ∂Single beta S A) * (∫ U, O U ∂Single beta S A)| ≤
      ((2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)) *
        Real.sqrt (Var (Single beta S A) H) := by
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
    simp [m, mu]
  rw [p4Q2PZ37AZF_covariance_identity beta D S J hDS hDJ A O H hOc hHc hlocH]
  change |∫ U, H U * k U ∂mu| ≤ _
  rw [p4Q2PZ37AZK_center_factor mu H k hHc hk hz]
  exact p4Q2PZ37AZK_centered_product_bound mu H k hHc _
    (p4Q2PZ37AZK_boundary_bound_nonneg beta M F d hq hM)
    (fun U => p4Q2PZ37AZF_centered_refresh_bound beta D S F hDS hFD A U hq O hOc
      M hM hO hlocO d hr)

theorem p4Q2PZ37AZK_dlr_ball_covariance (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (F J : Finset IE) (d : ℕ)
    (hJ : Disjoint (Ball F d) J) (hq : Q beta < 1)
    (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocH : Local J H) :
    |(∫ U, H U * O U ∂(mu : Measure Cfg)) -
      (∫ U, H U ∂(mu : Measure Cfg)) * (∫ U, O U ∂(mu : Measure Cfg))| ≤
      ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        Real.sqrt (Var (mu : Measure Cfg) H) := by
  have hF : F ⊆ Ball F d := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  calc
    _ ≤ ((2*M) * ∑ e ∈ F, (Q beta)^d * Q beta / (1-Q beta)) *
          Real.sqrt (Var (mu : Measure Cfg) H) :=
      p4Q2PZ37AZK_dlr_variance_covariance beta mu hdlr (Ball F d) F J hF hJ hq O H
        hOc hHc M hM hO hlocO hlocH (fun _ => d) (p4Q2PZ37AZG_ball_boundary_nonreach F d)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

theorem p4Q2PZ37AZK_finite_ball_covariance (beta : ℝ) (S F J : Finset IE) (A : Cfg)
    (d : ℕ) (hS : Ball F d ⊆ S) (hJ : Disjoint (Ball F d) J) (hq : Q beta < 1)
    (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocH : Local J H) :
    |(∫ U, H U * O U ∂Single beta S A) -
      (∫ U, H U ∂Single beta S A) * (∫ U, O U ∂Single beta S A)| ≤
      ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        Real.sqrt (Var (Single beta S A) H) := by
  have hF : F ⊆ Ball F d := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  calc
    _ ≤ ((2*M) * ∑ e ∈ F, (Q beta)^d * Q beta / (1-Q beta)) *
          Real.sqrt (Var (Single beta S A) H) :=
      p4Q2PZ37AZK_finite_variance_covariance beta (Ball F d) S F J hS hF hJ A hq O H
        hOc hHc M hM hO hlocO hlocH (fun _ => d) (p4Q2PZ37AZG_ball_boundary_nonreach F d)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

theorem p4Q2PZ37AZK_dlr_coordinate_covariance (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (F J : Finset IE) (d : ℕ)
    (hsep : ∀ e ∈ F, ∀ f ∈ J, ∃ i : Fin 4, (d : ℤ) < |f.1 i - e.1 i|)
    (hq : Q beta < 1) (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M)
    (hlocO : Local F O) (hlocH : Local J H) :
    |(∫ U, H U * O U ∂(mu : Measure Cfg)) -
      (∫ U, H U ∂(mu : Measure Cfg)) * (∫ U, O U ∂(mu : Measure Cfg))| ≤
      ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        Real.sqrt (Var (mu : Measure Cfg) H) :=
  p4Q2PZ37AZK_dlr_ball_covariance beta mu hdlr F J d
    (p4Q2PZ37AZG_ball_disjoint_coordinate F J d hsep) hq O H hOc hHc M hM hO hlocO hlocH

theorem p4Q2PZ37AZK_normalized_density_entropy (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (r : Cfg → ℝ) (hc : Continuous r) (hn : (∫ U, r U ∂mu) = 1)
    (m M : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) (hM1 : 1 ≤ M)
    (hb : ∀ U, r U ∈ Icc m M) :
    Var mu r ≤ (2*M) * (∫ U, klFun (r U) ∂mu) := by
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hs : Integrable (fun U => (M⁻¹ / 2)*(r U-1)^2) mu :=
    (continuous_const.mul ((hc.sub continuous_const).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : Integrable (fun U => klFun (r U)) mu :=
    (continuous_klFun.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle := integral_mono hs he (fun U =>
    (p4Q2PZ37AYR_scalar_comparison m M (r U) hm hm1 hM1 (hb U)).1)
  rw [integral_const_mul] at hle
  have hv : Var mu r = ∫ U, (r U-1)^2 ∂mu := by
    rw [p4Q2PZ37AZK_centered_square mu r hc,hn]
  have hscale : (2*M)*(M⁻¹ / 2) = 1 := by
    field_simp [hM.ne']
  calc
    _ = (2*M)*((M⁻¹ / 2)*(∫ U, (r U-1)^2 ∂mu)) := by
      rw [← mul_assoc,hscale,one_mul, hv]
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

theorem p4Q2PZ37AZK_dlr_entropy_covariance (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (F J : Finset IE) (d : ℕ)
    (hJ : Disjoint (Ball F d) J) (hq : Q beta < 1)
    (O r : Cfg → ℝ) (hOc : Continuous O) (hrc : Continuous r)
    (B : ℝ) (hB : 0 ≤ B) (hO : ∀ U, |O U| ≤ B)
    (hlocO : Local F O) (hlocr : Local J r)
    (hn : (∫ U, r U ∂(mu : Measure Cfg)) = 1)
    (m M : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) (hM1 : 1 ≤ M)
    (hb : ∀ U, r U ∈ Icc m M) :
    |(∫ U, r U * O U ∂(mu : Measure Cfg)) - (∫ U, O U ∂(mu : Measure Cfg))| ≤
      ((2*B*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        Real.sqrt ((2*M) * (∫ U, klFun (r U) ∂(mu : Measure Cfg))) := by
  have hq0 := p4Q2PZ37AYV_rate_nonneg beta
  have hc : 0 ≤ (2*B*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta)) :=
    mul_nonneg (by positivity)
      (div_nonneg (mul_nonneg (pow_nonneg hq0 _) hq0) (sub_nonneg.mpr hq.le))
  have hv := p4Q2PZ37AZK_dlr_ball_covariance beta mu hdlr F J d hJ hq O r
    hOc hrc B hB hO hlocO hlocr
  rw [hn,one_mul] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (p4Q2PZ37AZK_normalized_density_entropy (mu : Measure Cfg) r hrc
      hn m M hm hm1 hM1 hb)) hc)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_centered_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_variance_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_centered_abs_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_center_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_centered_product_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_boundary_bound_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_dlr_variance_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_finite_variance_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_dlr_ball_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_finite_ball_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_dlr_coordinate_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_normalized_density_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZK_dlr_entropy_covariance
