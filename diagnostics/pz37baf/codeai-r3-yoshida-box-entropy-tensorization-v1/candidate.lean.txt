import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonIntegratedHeatBathEntropyDissipationV5_PZ37BAE
import Mathlib.Tactic

/-! A genuine Wilson bounded-density entropy tensorization bridge.
The local Jensen gap controls the actual heat-bath L2 residual from below,
and the volume-uniform Poincare inequality gives a box-dependent entropy
comparison. This does not establish density-independent approximate
tensorization or a modified logarithmic Sobolev inequality on all densities. -/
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
local notation "RL2" => p4Q2PZ37AZS_refreshL2
local notation "Box" => p4Q2PZ37BAC_box
local notation "Log" => p4Q2PZ37BAC_logL2
local notation "Pot" => p4Q2PZ37BAC_potential
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "Rem" => p4Q2PZ37BAB_remainder
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Drop" => p4Q2PZ37BAD_drop
local notation "Center" => p4Q2PZ37BAB_center
local notation "Mean" => p4Q2PZ37BAB_mean
local notation "Dir2" => p4Q2PZ37AZQ_dirichletL2
local notation "Var2" => p4Q2PZ37AZQ_varianceL2
local notation "Diss" => p4Q2PZ37BAC_dissipation
local notation "LocalSum" => p4Q2PZ37BAE_localSum
local notation "T" => p4Q2PZ37BAA_semigroup
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bafProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAF_corrected_convex (a b : ℝ) (ha : 0 < a) :
    ConvexOn ℝ (Icc a b) (fun x : ℝ => Phi x-(b⁻¹/2)*x^2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x => (Real.log x+1)-b⁻¹*x)
    (f'' := fun x => x⁻¹-b⁻¹) (convex_Icc a b) ?_ ?_ ?_ ?_
  · exact (Real.continuous_mul_log.sub (continuous_const.mul (continuous_id.pow 2))).continuousOn
  · intro x hx
    have hx' : x ∈ Ioo a b := by rwa [interior_Icc] at hx
    have hp : 0 < x := ha.trans hx'.1
    have hd := (Real.hasDerivAt_mul_log hp.ne').sub ((hasDerivAt_pow 2 x).const_mul (b⁻¹/2))
    convert hd.hasDerivWithinAt using 1; ring
  · intro x hx
    have hx' : x ∈ Ioo a b := by rwa [interior_Icc] at hx
    have hp : 0 < x := ha.trans hx'.1
    have hd := ((Real.hasDerivAt_log hp.ne').add_const 1).sub ((hasDerivAt_id x).const_mul b⁻¹)
    convert hd.hasDerivWithinAt using 1; ring
  · intro x hx
    have hx' : x ∈ Ioo a b := by rwa [interior_Icc] at hx
    exact sub_nonneg.mpr ((inv_le_inv₀ ((ha.trans hx'.1).trans hx'.2) (ha.trans hx'.1)).2 hx'.2.le)

theorem p4Q2PZ37BAF_remainder_lower (a b x m : ℝ) (ha : 0 < a)
    (hx : x ∈ Icc a b) (hm : m ∈ Icc a b) :
    (b⁻¹/2)*(x-m)^2 ≤ Rem x m := by
  let g : ℝ → ℝ := fun y => Phi y-(b⁻¹/2)*y^2
  have hc : ConvexOn ℝ (Icc a b) g := p4Q2PZ37BAF_corrected_convex a b ha
  have hmp : 0 < m := ha.trans_le hm.1
  have hd : HasDerivAt g ((Real.log m+1)-b⁻¹*m) m := by
    have h := (Real.hasDerivAt_mul_log hmp.ne').sub ((hasDerivAt_pow 2 m).const_mul (b⁻¹/2))
    convert h using 1; ring
  have ht : g m+((Real.log m+1)-b⁻¹*m)*(x-m) ≤ g x := by
    rcases lt_trichotomy x m with hlt | heq | hgt
    · have h := hc.slope_le_of_hasDerivAt hx hm hlt hd
      rw [slope_def_field] at h
      have h' := (div_le_iff₀ (sub_pos.mpr hlt)).mp h
      linarith
    · subst x
      simp
    · have h := hc.le_slope_of_hasDerivAt hm hx hgt hd
      rw [slope_def_field] at h
      have h' := (le_div_iff₀ (sub_pos.mpr hgt)).mp h
      linarith
  dsimp [g] at ht
  unfold p4Q2PZ37BAB_remainder
  nlinarith only [ht]

theorem p4Q2PZ37BAF_block_remainder (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (a b : ℝ) (ha : 0 < a)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    Drop beta D S hDS A u =
      ∫ U, Rem (u U) (RL2 beta D S hDS A u U) ∂Single beta S A := by
  let mu := Single beta S A
  let v := RL2 beta D S hDS A u
  have hv := p4Q2PZ37BAD_refresh_box beta D S hDS A a b u hu
  let h := p4Q2PZ37BAC_log_memLp mu a b ha v hv
  let q := One beta S A+Log mu v h
  have hf : RL2 beta D S hDS A (Log mu v h) = Log mu v h :=
    p4Q2PZ37BAD_refresh_log_fixed beta D S hDS A u h
  have ho : ⟪Log mu v h,u-v⟫_ℝ = 0 := by
    calc
      _ = ⟪RL2 beta D S hDS A (Log mu v h),u-v⟫_ℝ := by rw [hf]
      _ = 0 := p4Q2PZ37AZT_refresh_orthogonal_residual beta D S hDS A (Log mu v h) u
  have hm : ⟪One beta S A,u-v⟫_ℝ = 0 := by
    rw [inner_sub_right,p4Q2PZ37AZT_refresh_mean_pairing,sub_self]
  have hq : ⟪q,u-v⟫_ℝ = 0 := by
    dsimp [q]
    rw [inner_add_left,hm,ho,zero_add]
  have hiu := (p4Q2PZ37BAB_entropy_bounds beta S A u a ha hu.1).1
  have hiv := (p4Q2PZ37BAB_entropy_bounds beta S A v a ha hv.1).1
  have he : (fun U => ⟪q U,(u-v) U⟫_ℝ) =ᵐ[mu]
      (fun U => (1+Real.log (v U))*(u U-v U)) := by
    filter_upwards [p4Q2PZ37BAC_score_ae beta S A v h,
      p4Q2PZ37BAC_sub_ae mu v u] with U h1 h2
    change q U = 1+Real.log (v U) at h1
    rw [h1,h2]
    change (u U-v U)*(1+Real.log (v U)) = (1+Real.log (v U))*(u U-v U)
    exact mul_comm _ _
  have hlin : Integrable (fun U => (1+Real.log (v U))*(u U-v U)) mu :=
    (L2.integrable_inner q (u-v)).congr he
  have hp : (∫ U, (1+Real.log (v U))*(u U-v U) ∂mu) = 0 :=
    ((L2.inner_def q (u-v)).trans (integral_congr_ae he)).symm.trans hq
  rw [p4Q2PZ37BAD_drop_potential]
  change Pot mu u-Pot mu v = ∫ U, Rem (u U) (v U) ∂mu
  unfold p4Q2PZ37BAB_remainder p4Q2PZ37BAC_potential
  have hs : (∫ U, (Phi (u U)-Phi (v U))-(1+Real.log (v U))*(u U-v U) ∂mu) =
      (∫ U, Phi (u U)-Phi (v U) ∂mu) -
        (∫ U, (1+Real.log (v U))*(u U-v U) ∂mu) :=
    integral_sub (hiu.sub hiv) hlin
  have hphi : (∫ U, Phi (u U)-Phi (v U) ∂mu) =
      (∫ U, Phi (u U) ∂mu)-(∫ U, Phi (v U) ∂mu) :=
    integral_sub hiu hiv
  rw [hs,hphi,hp,sub_zero]

theorem p4Q2PZ37BAF_block_two_sided (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (a b : ℝ) (ha : 0 < a)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    (b⁻¹/2)*‖u-RL2 beta D S hDS A u‖^2 ≤ Drop beta D S hDS A u ∧
      Drop beta D S hDS A u ≤ (a⁻¹/2)*‖u-RL2 beta D S hDS A u‖^2 := by
  let mu := Single beta S A
  let v := RL2 beta D S hDS A u
  have hv := p4Q2PZ37BAD_refresh_box beta D S hDS A a b u hu
  have hiu := (p4Q2PZ37BAB_entropy_bounds beta S A u a ha hu.1).1
  have hiv := (p4Q2PZ37BAB_entropy_bounds beta S A v a ha hv.1).1
  let h := p4Q2PZ37BAC_log_memLp mu a b ha v hv
  let q := One beta S A+Log mu v h
  have he : (fun U => ⟪q U,(u-v) U⟫_ℝ) =ᵐ[mu]
      (fun U => (1+Real.log (v U))*(u U-v U)) := by
    filter_upwards [p4Q2PZ37BAC_score_ae beta S A v h,p4Q2PZ37BAC_sub_ae mu v u] with U h1 h2
    change q U = 1+Real.log (v U) at h1
    rw [h1,h2]
    change (u U-v U)*(1+Real.log (v U)) = (1+Real.log (v U))*(u U-v U)
    exact mul_comm _ _
  have hlin := (L2.integrable_inner q (u-v)).congr he
  have hr : Integrable (fun U => Rem (u U) (v U)) mu := (hiu.sub hiv).sub hlin
  have hs : Integrable (fun U => (u U-v U)^2) mu := by
    apply (Lp.memLp (u-v)).integrable_sq.congr
    filter_upwards [p4Q2PZ37BAC_sub_ae mu v u] with U hU
    rw [hU]
  rw [p4Q2PZ37BAF_block_remainder beta D S hDS A a b ha u hu,
    p4Q2PZ37BAC_sub_square mu v u]
  constructor
  · have hh := integral_mono_ae (hs.const_mul (b⁻¹/2)) hr (by
      filter_upwards [hu.1,hu.2,hv.1,hv.2] with U h1 h2 h3 h4
      exact p4Q2PZ37BAF_remainder_lower a b (u U) (v U) ha ⟨h1,h2⟩ ⟨h3,h4⟩)
    rw [integral_const_mul] at hh
    exact hh
  · have hh := integral_mono_ae hr (hs.const_mul (a⁻¹/2)) (by
      filter_upwards [hu.1,hv.1] with U h1 h2
      exact (p4Q2PZ37BAB_remainder_bounds a (u U) (v U) ha h1 h2).2)
    rw [integral_const_mul] at hh
    exact hh

theorem p4Q2PZ37BAF_two_step_chain (beta : ℝ) (D E S : Finset IE)
    (hDS : D ⊆ S) (hES : E ⊆ S) (A : Cfg) (a b : ℝ) (ha : 0 < a)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    0 ≤ Drop beta D S hDS A u ∧
    0 ≤ Drop beta E S hES A (RL2 beta D S hDS A u) ∧
    Drop beta D S hDS A u+Drop beta E S hES A (RL2 beta D S hDS A u) =
      Ent (Single beta S A) (fun U => u U) -
        Ent (Single beta S A) (fun U => RL2 beta E S hES A (RL2 beta D S hDS A u) U) := by
  refine ⟨(p4Q2PZ37BAD_block_comparison beta D S hDS A a b ha u hu).1,?_⟩
  refine ⟨(p4Q2PZ37BAD_block_comparison beta E S hES A a b ha _
    (p4Q2PZ37BAD_refresh_box beta D S hDS A a b u hu)).1,?_⟩
  unfold p4Q2PZ37BAD_drop
  ring

theorem p4Q2PZ37BAF_center_dirichlet (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    Dir2 beta S A (Center beta S A u) = Dir2 beta S A u := by
  rw [p4Q2PZ37AZU_dirichlet_residual_sum,p4Q2PZ37AZU_dirichlet_residual_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold p4Q2PZ37BAB_center
  rw [map_sub,map_smul,p4Q2PZ37AZT_refresh_one]
  congr 1
  abel

theorem p4Q2PZ37BAF_localSum_lower (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    (b⁻¹/2)*Dir2 beta S A u ≤ LocalSum beta S A u := by
  rw [p4Q2PZ37AZU_dirichlet_residual_sum,Finset.mul_sum]
  unfold p4Q2PZ37BAE_localSum
  exact Finset.sum_le_sum (fun e _ =>
    (p4Q2PZ37BAF_block_two_sided beta {(e : IE)} S
      (Finset.singleton_subset_iff.mpr e.property) A a b ha u hu).1)

theorem p4Q2PZ37BAF_box_tensorization (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    (a*(1-72*|beta|))*Ent (Single beta S A) (fun U => u U) ≤
      b*LocalSum beta S A u := by
  have hbp : 0 < b := ha.trans_le hab
  have hg : 0 < 1-72*|beta| := p4Q2PZ37AZV_gap_positive beta hb
  have he := (p4Q2PZ37BAB_entropy_bounds beta S A u a ha hu.1).2.2
  have hp := p4Q2PZ37AZR_volume_uniform_poincare beta S hS hb A (Center beta S A u)
  rw [p4Q2PZ37AZU_centered_variance beta S A _ (p4Q2PZ37BAB_center_mem beta S A u),
    p4Q2PZ37BAF_center_dirichlet] at hp
  have hl := p4Q2PZ37BAF_localSum_lower beta S A a b ha u hu
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg ha.le hg.le)
  have h2 := mul_le_mul_of_nonneg_left hp (show 0 ≤ (1:ℝ)/2 by norm_num)
  have h3 := mul_le_mul_of_nonneg_left hl hbp.le
  have hai : a*a⁻¹=1 := mul_inv_cancel₀ ha.ne'
  have hbi : b*b⁻¹=1 := mul_inv_cancel₀ hbp.ne'
  calc
    _ ≤ (1-72*|beta|)*‖Center beta S A u‖^2/2 := by
      calc
        _ ≤ (a*(1-72*|beta|))*((a⁻¹/2)*‖Center beta S A u‖^2) := h1
        _ = _ := by calc
          _ = (a*a⁻¹)*((1-72*|beta|)*‖Center beta S A u‖^2/2) := by ring
          _ = _ := by rw [hai,one_mul]
    _ ≤ Dir2 beta S A u/2 := by linarith only [h2]
    _ ≤ _ := by
      calc
        _ = b*((b⁻¹/2)*Dir2 beta S A u) := by
          calc
            _ = (b*b⁻¹)*(Dir2 beta S A u/2) := by rw [hbi,one_mul]
            _ = _ := by ring
        _ ≤ _ := h3

theorem p4Q2PZ37BAF_box_dissipation (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    (a*(1-72*|beta|))*Ent (Single beta S A) (fun U => u U) ≤ b*Diss beta S A u :=
  (p4Q2PZ37BAF_box_tensorization beta S hS hb A a b ha hab u hu).trans
    (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BAD_dissipation_ge_localEntropy beta S A a b ha u hu).2
      (ha.trans_le hab).le)

theorem p4Q2PZ37BAF_box_time_dissipation (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b)
    (t : ℝ) (ht : 0 ≤ t) :
    (a*(1-72*|beta|))*Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      b*Diss beta S A (T beta S A t u) :=
  p4Q2PZ37BAF_box_dissipation beta S hS hb A a b ha hab _
    (p4Q2PZ37BAE_orbit_box beta S A a b u hu ht)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_corrected_convex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_remainder_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_block_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_block_two_sided
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_two_step_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_center_dirichlet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_localSum_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_box_tensorization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_box_dissipation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAF_box_time_dissipation
