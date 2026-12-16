import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonJointTimeBufferExponentialDecayV5_PZ37BBO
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
local instance bbpProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball

theorem p4Q2PZ37BBP_density (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (J : Finset IE) (f : Cfg → ℝ) (hc : Continuous f) (hl : Local J f)
    (a : ℝ) (ha : 0 < a) (hf : ∀ U, |f U| ≤ a) :
    let m := ∫ U, f U ∂mu
    let H := fun U => 1 + (f U - m) / (2*a)
    Continuous (fun U => f U - m) ∧ Local J (fun U => f U - m) ∧
    (∀ U, |f U - m| ≤ 2*a) ∧ Continuous H ∧ Local J H ∧
    (∀ U, 0 ≤ H U ∧ H U ≤ 2) ∧
    ∃ u : L mu, H =ᵐ[mu] (fun U => u U) ∧ 0 ≤ u ∧ (∫ U, u U ∂mu) = 1 := by
  intro m H
  have hi : Integrable f mu :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : |m| ≤ a := by
    have h := integral_mono hi.abs (integrable_const a) hf
    exact (abs_integral_le_integral_abs).trans (by simpa using h)
  have hb (U : Cfg) : |f U - m| ≤ 2*a := by
    exact (abs_sub _ _).trans (by linarith only [hf U,hm])
  have hH : Continuous H := continuous_const.add ((hc.sub continuous_const).div_const _)
  have hp (U : Cfg) : 0 ≤ H U ∧ H U ≤ 2 := by
    have hpos : 0 < 2*a := by positivity
    have h1 := (le_div_iff₀ hpos).2 (show (-1 : ℝ)*(2*a) ≤ f U - m by
      linarith only [(abs_le.mp (hb U)).1])
    have h2 := (div_le_iff₀ hpos).2 (show f U - m ≤ 1*(2*a) by
      linarith only [(abs_le.mp (hb U)).2])
    dsimp [H]
    constructor <;> linarith only [h1,h2]
  have hI : Integrable H mu :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let u := hI.toL1 H
  have he : (fun U => u U) =ᵐ[mu] H := hI.coeFn_toL1
  refine ⟨hc.sub continuous_const, ?_, hb, hH, ?_, hp, u, he.symm, ?_, ?_⟩
  · intro U V h
    exact congrArg (fun y => y - m) (hl U V h)
  · intro U V h
    dsimp [H]
    rw [hl U V h]
  · apply (Lp.coeFn_nonneg u).1
    filter_upwards [he] with U h
    change 0 ≤ u U
    rw [h]
    exact (hp U).1
  · rw [integral_congr_ae he]
    have hsub : Integrable (fun U => f U - m) mu := hi.sub (integrable_const m)
    unfold H
    rw [integral_add (integrable_const _) (hsub.div_const _), integral_div,
      integral_sub hi (integrable_const m)]
    simp [m]

theorem p4Q2PZ37BBP_entropy (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (H : Cfg → ℝ) (hc : Continuous H) (hb : ∀ U, 0 ≤ H U ∧ H U ≤ 2)
    (u : L mu) (he : H =ᵐ[mu] (fun U => u U)) (hm : (∫ U, u U ∂mu) = 1) :
    Integrable (fun U => Psi (u U)) mu ∧ Ent mu (fun U => u U) ≤ Real.log 2 := by
  have hP : Continuous (fun U => Psi (H U)) := p4Q2PZ37BBC_psi_continuous.comp hc
  have hp : Integrable (fun U => Psi (u U)) mu := by
    apply (hP.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr
    filter_upwards [he] with U h
    exact congrArg Psi h
  have hi : Integrable (fun U => u U) mu := L1.integrable_coeFn _
  refine ⟨hp, ?_⟩
  have hle : (fun U => Psi (u U)) ≤ᵐ[mu] (fun U => u U * Real.log 2 - u U + 1) := by
    filter_upwards [he] with U h
    change Psi (u U) ≤ u U * Real.log 2 - u U + 1
    rw [← h]
    rcases (hb U).1.eq_or_lt with hz | hz
    · simp [← hz]
    · have hh := mul_le_mul_of_nonneg_left (Real.log_le_log hz (hb U).2) hz.le
      dsimp
      linarith only [hh]
  have hsub : Integrable (fun U => u U * Real.log 2 - u U) mu :=
    (hi.mul_const _).sub hi
  have hsum : Integrable (fun U => u U * Real.log 2 - u U + 1) mu :=
    hsub.add (integrable_const _)
  have h := integral_mono_ae hp hsum hle

  rw [p4Q2PZ37BBC_entropy_corrected mu _ hi hp, hm]
  rw [integral_add hsub (integrable_const _),
    integral_sub (hi.mul_const _) hi, integral_mul_const, hm] at h
  simpa using h

theorem p4Q2PZ37BBP_one (beta : ℝ) (S : Finset IE) (A : Cfg) (t : NNReal) :
    ∃ w : L (Single beta S A), (∀ᵐ U ∂Single beta S A, w U = 1) ∧
      T1 beta S A t w = w := by
  let mu := Single beta S A
  let v := p4Q2PZ37AZT_oneL2 beta S A
  refine ⟨p4Q2PZ37BAY_inclusion mu v, ?_, ?_⟩
  · filter_upwards [p4Q2PZ37BAY_toL1_ae mu v,p4Q2PZ37BAB_one_ae beta S A] with U h k
    exact h.trans k
  · rw [p4Q2PZ37BAY_semigroupL1_agrees]
    exact congrArg (p4Q2PZ37BAY_inclusion mu) (p4Q2PZ37BAA_semigroup_one beta S A t)

theorem p4Q2PZ37BBP_identity (beta : ℝ) (S : Finset IE) (A : Cfg) (t : NNReal)
    (v u : L (Single beta S A)) (a : ℝ) (ha : 0 < a)
    (he : ∀ᵐ U ∂Single beta S A, u U = 1 +
      (v U - (∫ X, v X ∂Single beta S A)) / (2*a))
    (g : Cfg → ℝ) (hg : Continuous g) (M : ℝ) (hb : ∀ U, |g U| ≤ M) :
    let mu := Single beta S A
    let T := T1 beta S A t
    (∫ U, T v U * g U ∂mu) - (∫ U, T v U ∂mu) * (∫ U, g U ∂mu) =
      2*a*((∫ U, T u U * g U ∂mu) - (∫ U, g U ∂mu)) := by
  intro mu T
  obtain ⟨w,hw,ht⟩ := p4Q2PZ37BBP_one beta S A t
  let m := ∫ U, v U ∂mu
  have hv : v = (2*a) • u + (m - 2*a) • w := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add ((2*a) • u) ((m - 2*a) • w),
      Lp.coeFn_smul (2*a) u,Lp.coeFn_smul (m - 2*a) w,hw,he] with U h h1 h2 h3 h4
    change u U = 1 + (v U - m) / (2*a) at h4
    change ((2*a) • u + (m - 2*a) • w) U =
      ((2*a) • u) U + ((m - 2*a) • w) U at h
    change ((2*a) • u) U = 2*a*(u U) at h1
    change ((m - 2*a) • w) U = (m - 2*a)*w U at h2
    rw [h,h1,h2,h3,h4]
    field_simp
    ring

  have hT : T v = (2*a) • T u + (m - 2*a) • w := by
    calc
      T v = T ((2*a) • u + (m - 2*a) • w) := congrArg T hv
      _ = _ := by rw [map_add,map_smul,map_smul,show T w = w from ht]
  have hi : Integrable (fun U => T u U) mu := L1.integrable_coeFn _
  have hj : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun U => T u U * g U) mu := by
    apply (hi.abs.mul_const M).mono' (hi.aestronglyMeasurable.mul hj.aestronglyMeasurable)
    filter_upwards [] with U
    change ‖T u U * g U‖ ≤ |T u U| * M
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hb U) (abs_nonneg _)
  have heq : (fun U => T v U * g U) =ᵐ[mu]
      (fun U => 2*a*(T u U * g U) + (m - 2*a)*g U) := by
    filter_upwards [Lp.coeFn_add ((2*a) • T u) ((m - 2*a) • w),
      Lp.coeFn_smul (2*a) (T u),Lp.coeFn_smul (m - 2*a) w,hw] with U h h1 h2 h3
    change ((2*a) • T u + (m - 2*a) • w) U =
      ((2*a) • T u) U + ((m - 2*a) • w) U at h
    change ((2*a) • T u) U = 2*a*(T u U) at h1
    change ((m - 2*a) • w) U = (m - 2*a)*w U at h2
    rw [hT,h,h1,h2,h3]
    ring
  have hm : (∫ U, T v U ∂mu) = m := p4Q2PZ37BAZ_semigroupL1_mass beta S A t v
  rw [hm,integral_congr_ae heq,integral_add (hk.const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul]
  ring

theorem p4Q2PZ37BBP_covariance (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg) (t : NNReal)
    (F : Finset IE) (d : ℕ) (hD : Ball F d ⊆ S)
    (g : Cfg → ℝ) (hg : Continuous g) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ U, |g U| ≤ M) (hlg : Local F g)
    (J : Finset IE) (f : Cfg → ℝ) (hc : Continuous f) (hl : Local J f)
    (a : ℝ) (ha : 0 ≤ a) (hf : ∀ U, |f U| ≤ a)
    (v : L (Single beta S A)) (hv : f =ᵐ[Single beta S A] (fun U => v U))
    (r : ℕ) (hd : Disjoint (Ball F d) (Ball J r)) :
    let mu := Single beta S A
    let T := T1 beta S A t
    |(∫ U, T v U * g U ∂mu) - (∫ U, T v U ∂mu) * (∫ U, g U ∂mu)| ≤
      2*a*M*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *
        Real.exp (-(7/80 : ℝ)*(t : ℝ) -
          (7/11520 : ℝ)*min ((r : ℝ)+1) ((d : ℝ)+1)) := by
  intro mu T
  rcases ha.eq_or_lt with hz | hpos
  · have hzero : v = 0 := by
      apply Lp.ext
      filter_upwards [hv,Lp.coeFn_zero (E := ℝ) (p := (1 : ℝ≥0∞)) (μ := mu)] with U h h0
      rw [h0,← h]
      exact abs_nonpos_iff.mp ((hf U).trans hz.ge)
    have ht : ∀ᵐ U ∂mu, T v U = 0 := by
      rw [hzero,map_zero]
      exact Lp.coeFn_zero ℝ (1 : ℝ≥0∞) mu
    have hg0 : (fun U => T v U * g U) =ᵐ[mu] (fun _ => (0 : ℝ)) := by
      filter_upwards [ht] with U h
      rw [h,zero_mul]
    rw [integral_congr_ae hg0,integral_congr_ae ht,← hz]
    simp
  let H := fun U => 1 + (f U - (∫ X, f X ∂mu))/(2*a)
  obtain ⟨_,_,_,hH,hL,hB,u,he,hu,hm⟩ := p4Q2PZ37BBP_density mu J f hc hl a hpos hf
  obtain ⟨hp,hEnt⟩ := p4Q2PZ37BBP_entropy mu H hH hB u he hm
  have heq : ∀ᵐ U ∂mu, u U = 1 + (v U - (∫ X, v X ∂mu))/(2*a) := by
    filter_upwards [he,hv] with U h k
    change H U = u U at h
    rw [← h]
    unfold H
    rw [k,integral_congr_ae hv]
  have hcov := p4Q2PZ37BBP_identity beta S A t v u a hpos heq g hg M hgb
  have h := p4Q2PZ37BBO_joint beta S hS hb A u hu hm hp t F d hD g hg M hM hgb hlg
    J H hH hL he r hd
  dsimp only at hcov
  rw [hcov,abs_mul,abs_of_pos (show 0 < 2*a by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*a by positivity)) ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEnt (by norm_num : (0:ℝ) ≤ 2))
  have h1 := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*a*M*(1+4*(F.card : ℝ)) by positivity)
  linarith only [h1]

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBP_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBP_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBP_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBP_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBP_covariance
