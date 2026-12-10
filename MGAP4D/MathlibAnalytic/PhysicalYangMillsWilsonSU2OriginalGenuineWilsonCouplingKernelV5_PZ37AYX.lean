import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonGibbsComparisonBridgeV5_PZ37AYW
import Mathlib.Probability.Kernel.Defs
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Parameter-dependent genuine AYW Wilson coupling. The reference Haar
measure is fixed, the common and residual densities vary continuously, and
the residual product has mass controlled by the vanishing residual mass.
The zero branch is treated explicitly. The target is a measurable Markov
kernel and continuous expectations, not an invariant Gibbs joint law. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "P" => (Cfg × Cfg)
local notation "X[" D "]" => (D → G)
local notation "H" => p4Q2PZ37AYF_haar
local notation "Rho" => p4Q2PZ37AYT_density
local notation "O" => p4Q2PZ37AYW_overlap
local notation "M" => p4Q2PZ37AYW_mass
local notation "R" => p4Q2PZ37AYW_residual
local notation "CM" => p4Q2PZ37AYW_commonMeasure
local notation "RM" => p4Q2PZ37AYW_residualMeasure
local notation "Off" => p4Q2PZ37AYW_offDiagonal
local notation "Coupling" => p4Q2PZ37AYW_coupling
local notation "WD" => p4Q2PZ37AYJ_weighted
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AYX_overlap_joint (beta : ℝ) (D : Finset IE) :
    Continuous (fun z : P × X[D] => O beta D z.1.1 z.1.2 z.2) := by
  have hρ : Continuous (fun w : Cfg × X[D] => Rho beta D w.1 w.2) :=
    p4Q2PZ37AYT_density_cont beta D
  have hA : Continuous (fun z : P × X[D] => (z.1.1,z.2)) :=
    (continuous_fst.fst : Continuous (fun z : P × X[D] => z.1.1)).prodMk continuous_snd
  have ha : Continuous (fun z : P × X[D] => Rho beta D z.1.1 z.2) := by
    simpa only [Function.comp_def] using hρ.comp hA
  have hB : Continuous (fun z : P × X[D] => (z.1.2,z.2)) :=
    (continuous_fst.snd : Continuous (fun z : P × X[D] => z.1.2)).prodMk continuous_snd
  have hb : Continuous (fun z : P × X[D] => Rho beta D z.1.2 z.2) := by
    simpa only [Function.comp_def] using hρ.comp hB
  unfold p4Q2PZ37AYW_overlap
  exact ha.min hb

theorem p4Q2PZ37AYX_residual_joint (beta : ℝ) (D : Finset IE) :
    Continuous (fun z : P × X[D] => R beta D z.1.1 z.1.2 z.2) := by
  have hρ : Continuous (fun w : Cfg × X[D] => Rho beta D w.1 w.2) :=
    p4Q2PZ37AYT_density_cont beta D
  have hA : Continuous (fun z : P × X[D] => (z.1.1,z.2)) :=
    (continuous_fst.fst : Continuous (fun z : P × X[D] => z.1.1)).prodMk continuous_snd
  have ha : Continuous (fun z : P × X[D] => Rho beta D z.1.1 z.2) := by
    simpa only [Function.comp_def] using hρ.comp hA
  unfold p4Q2PZ37AYW_residual
  exact ha.sub (p4Q2PZ37AYX_overlap_joint beta D)

theorem p4Q2PZ37AYX_mass_cont (beta : ℝ) (D : Finset IE) :
    Continuous (fun p : P => M beta D p.1 p.2) := by
  letI := p4Q2PZ37AYF_haar_probability D
  have h := continuous_parametric_integral_of_continuous (μ := H D)
    (f := fun (p : P) (x : X[D]) => O beta D p.1 p.2 x)
    (p4Q2PZ37AYX_overlap_joint beta D) (isCompact_univ : IsCompact (Set.univ : Set (X[D])))
  simpa only [setIntegral_univ,p4Q2PZ37AYW_mass] using h

def p4Q2PZ37AYX_tail (beta : ℝ) (D : Finset IE) (p : P) : ℝ :=
  1 - M beta D p.1 p.2
local notation "Tail" => p4Q2PZ37AYX_tail

theorem p4Q2PZ37AYX_tail_cont (beta : ℝ) (D : Finset IE) :
    Continuous (Tail beta D) :=
  continuous_const.sub (p4Q2PZ37AYX_mass_cont beta D)

theorem p4Q2PZ37AYX_tail_nonneg (beta : ℝ) (D : Finset IE) (p : P) :
    0 ≤ Tail beta D p :=
  sub_nonneg.mpr (p4Q2PZ37AYW_mass_bounds beta D p.1 p.2).2

def p4Q2PZ37AYX_productDensity (beta : ℝ) (D : Finset IE) (p : P)
    (z : X[D] × X[D]) : ℝ :=
  R beta D p.1 p.2 z.1 * R beta D p.2 p.1 z.2
local notation "J" => p4Q2PZ37AYX_productDensity

theorem p4Q2PZ37AYX_product_joint (beta : ℝ) (D : Finset IE) :
    Continuous (fun z : P × (X[D] × X[D]) => J beta D z.1 z.2) := by
  have hl : Continuous (fun z : P × (X[D] × X[D]) => (z.1,z.2.1)) :=
    continuous_fst.prodMk continuous_snd.fst
  have hr : Continuous (fun z : P × (X[D] × X[D]) => ((z.1.2,z.1.1),z.2.2)) :=
    (continuous_fst.snd.prodMk continuous_fst.fst).prodMk continuous_snd.snd
  have hR : Continuous (fun w : P × X[D] => R beta D w.1.1 w.1.2 w.2) :=
    p4Q2PZ37AYX_residual_joint beta D
  have hleft : Continuous (fun z : P × (X[D] × X[D]) => R beta D z.1.1 z.1.2 z.2.1) := by
    simpa only [Function.comp_def] using hR.comp hl
  have hright : Continuous (fun z : P × (X[D] × X[D]) => R beta D z.1.2 z.1.1 z.2.2) := by
    simpa only [Function.comp_def] using hR.comp hr
  unfold p4Q2PZ37AYX_productDensity
  exact hleft.mul hright

theorem p4Q2PZ37AYX_product_nonneg (beta : ℝ) (D : Finset IE) (p : P)
    (z : X[D] × X[D]) : 0 ≤ J beta D p z :=
  mul_nonneg (p4Q2PZ37AYW_residual_nonneg beta D p.1 p.2 z.1)
    (p4Q2PZ37AYW_residual_nonneg beta D p.2 p.1 z.2)

theorem p4Q2PZ37AYX_product_measure (beta : ℝ) (D : Finset IE) (p : P) :
    (RM beta D p.1 p.2).prod (RM beta D p.2 p.1) =
      WD ((H D).prod (H D)) (J beta D p) := by
  letI := p4Q2PZ37AYF_haar_probability D
  unfold p4Q2PZ37AYW_residualMeasure p4Q2PZ37AYX_productDensity
  exact p4Q2PZ37AYJ_weighted_prod _ _ _ _
    (p4Q2PZ37AYW_residual_cont beta D p.1 p.2).measurable
    (p4Q2PZ37AYW_residual_cont beta D p.2 p.1).measurable
    (p4Q2PZ37AYW_residual_nonneg beta D p.1 p.2)

theorem p4Q2PZ37AYX_off_mass (beta : ℝ) (D : Finset IE) (p : P) :
    Off beta D p.1 p.2 Set.univ = ENNReal.ofReal (Tail beta D p) := by
  have h := congrArg (fun m : Measure (X[D]) => m Set.univ)
    (p4Q2PZ37AYW_off_marginals beta D p.1 p.2).1
  change (Measure.map Prod.fst (Off beta D p.1 p.2)) Set.univ =
    RM beta D p.1 p.2 Set.univ at h
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,
    p4Q2PZ37AYW_residual_mass] at h
  exact h

def p4Q2PZ37AYX_numerator (beta : ℝ) (D : Finset IE)
    (F : P × (X[D] × X[D]) → ℝ) (p : P) : ℝ :=
  ∫ z, J beta D p z * F (p,z) ∂(H D).prod (H D)
local notation "N" => p4Q2PZ37AYX_numerator

theorem p4Q2PZ37AYX_numerator_cont (beta : ℝ) (D : Finset IE)
    (F : P × (X[D] × X[D]) → ℝ) (hf : Continuous F) :
    Continuous (N beta D F) := by
  letI := p4Q2PZ37AYF_haar_probability D
  have h := continuous_parametric_integral_of_continuous (μ := (H D).prod (H D))
    (f := fun (p : P) (z : X[D] × X[D]) => J beta D p z * F (p,z))
    ((p4Q2PZ37AYX_product_joint beta D).mul hf)
    (isCompact_univ : IsCompact (Set.univ : Set (X[D] × X[D])))
  simpa only [setIntegral_univ,p4Q2PZ37AYX_numerator] using h

theorem p4Q2PZ37AYX_off_integral (beta : ℝ) (D : Finset IE)
    (F : P × (X[D] × X[D]) → ℝ) (p : P) :
    (∫ z, F (p,z) ∂Off beta D p.1 p.2) = N beta D F p / Tail beta D p := by
  let t := Tail beta D p
  have ht : 0 ≤ t := p4Q2PZ37AYX_tail_nonneg beta D p
  change (∫ z, F (p,z) ∂(if ENNReal.ofReal t = 0 then 0 else
    (ENNReal.ofReal t)⁻¹ • (RM beta D p.1 p.2).prod (RM beta D p.2 p.1))) = N beta D F p / t
  by_cases hz : t = 0
  · simp [hz]
  · have he : ENNReal.ofReal t ≠ 0 := by
      intro h
      exact hz (le_antisymm (ENNReal.ofReal_eq_zero.mp h) ht)
    rw [if_neg he,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal ht,
      p4Q2PZ37AYX_product_measure beta D p]
    have hl : Continuous (fun z : X[D] × X[D] => R beta D p.1 p.2 z.1) :=
      (p4Q2PZ37AYW_residual_cont beta D p.1 p.2).comp continuous_fst
    have hr : Continuous (fun z : X[D] × X[D] => R beta D p.2 p.1 z.2) :=
      (p4Q2PZ37AYW_residual_cont beta D p.2 p.1).comp continuous_snd
    have hj : Continuous (J beta D p) := by
      unfold p4Q2PZ37AYX_productDensity
      exact hl.mul hr
    rw [p4Q2PZ37AYJ_weighted_integral _ _ _ hj.measurable
      (p4Q2PZ37AYX_product_nonneg beta D p)]
    change t⁻¹ * N beta D F p = N beta D F p / t
    ring

theorem p4Q2PZ37AYX_off_integral_bound (beta : ℝ) (D : Finset IE)
    (F : P × (X[D] × X[D]) → ℝ) (K : ℝ)
    (hb : ∀ z, ‖F z‖ ≤ K) (p : P) :
    ‖∫ z, F (p,z) ∂Off beta D p.1 p.2‖ ≤ K * Tail beta D p := by
  letI : IsFiniteMeasure (Off beta D p.1 p.2) :=
    ⟨by rw [p4Q2PZ37AYX_off_mass beta D p]; exact ENNReal.ofReal_lt_top⟩
  have h := norm_integral_le_of_norm_le_const (μ := Off beta D p.1 p.2)
    (f := fun z => F (p,z)) (C := K) (ae_of_all _ (fun z => hb (p,z)))
  rw [measureReal_def,p4Q2PZ37AYX_off_mass beta D p,
    ENNReal.toReal_ofReal (p4Q2PZ37AYX_tail_nonneg beta D p)] at h
  exact h

theorem p4Q2PZ37AYX_off_expectation_cont (beta : ℝ) (D : Finset IE)
    (F : P × (X[D] × X[D]) → ℝ) (hf : Continuous F)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ z, ‖F z‖ ≤ K) :
    Continuous (fun p : P => ∫ z, F (p,z) ∂Off beta D p.1 p.2) := by
  simp_rw [p4Q2PZ37AYX_off_integral beta D F]
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hz : Tail beta D p = 0
  · apply Metric.continuousAt_iff'.mpr
    intro eps heps
    have hc : ContinuousAt (Tail beta D) p := (p4Q2PZ37AYX_tail_cont beta D).continuousAt
    have hd : 0 < eps / (K+1) := div_pos heps (by linarith)
    filter_upwards [Metric.continuousAt_iff'.mp hc _ hd] with q hq
    rw [Real.dist_eq,hz,sub_zero,abs_of_nonneg (p4Q2PZ37AYX_tail_nonneg beta D q)] at hq
    rw [Real.dist_eq,hz,div_zero,sub_zero,← Real.norm_eq_abs,
      ← p4Q2PZ37AYX_off_integral beta D F q]
    have hlt := (lt_div_iff₀ (show 0 < K+1 by linarith)).mp hq
    have hn := p4Q2PZ37AYX_tail_nonneg beta D q
    exact (p4Q2PZ37AYX_off_integral_bound beta D F K hb q).trans_lt (by nlinarith only [hlt,hn])
  · exact (p4Q2PZ37AYX_numerator_cont beta D F hf).continuousAt.div
      (p4Q2PZ37AYX_tail_cont beta D).continuousAt hz

theorem p4Q2PZ37AYX_diag_integral (beta : ℝ) (D : Finset IE)
    (F : P × (X[D] × X[D]) → ℝ) (hf : Continuous F) (p : P) :
    (∫ z, F (p,z) ∂Measure.map (fun x : X[D] => (x,x)) (CM beta D p.1 p.2)) =
      ∫ x, O beta D p.1 p.2 x * F (p,(x,x)) ∂H D := by
  have hd : Measurable (fun x : X[D] => (x,x)) := measurable_id.prodMk measurable_id
  have hc : Continuous (fun z : X[D] × X[D] => F (p,z)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  rw [integral_map_of_stronglyMeasurable hd hc.stronglyMeasurable]
  unfold p4Q2PZ37AYW_commonMeasure
  exact p4Q2PZ37AYJ_weighted_integral _ _ _
    (p4Q2PZ37AYW_overlap_cont beta D p.1 p.2).measurable
    (p4Q2PZ37AYW_overlap_nonneg beta D p.1 p.2)

theorem p4Q2PZ37AYX_diag_expectation_cont (beta : ℝ) (D : Finset IE)
    (F : P × (X[D] × X[D]) → ℝ) (hf : Continuous F) :
    Continuous (fun p : P => ∫ z, F (p,z) ∂Measure.map
      (fun x : X[D] => (x,x)) (CM beta D p.1 p.2)) := by
  simp_rw [p4Q2PZ37AYX_diag_integral beta D F hf]
  letI := p4Q2PZ37AYF_haar_probability D
  have hd : Continuous (fun z : P × X[D] => (z.1,(z.2,z.2))) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)
  have h := continuous_parametric_integral_of_continuous (μ := H D)
    (f := fun (p : P) (x : X[D]) => O beta D p.1 p.2 x * F (p,(x,x)))
    ((p4Q2PZ37AYX_overlap_joint beta D).mul (hf.comp hd))
    (isCompact_univ : IsCompact (Set.univ : Set (X[D])))
  simpa only [setIntegral_univ] using h

theorem p4Q2PZ37AYX_expectation_split (beta : ℝ) (D : Finset IE)
    (F : P × (X[D] × X[D]) → ℝ) (hf : Continuous F) (p : P) :
    (∫ z, F (p,z) ∂Coupling beta D p.1 p.2) =
      (∫ z, F (p,z) ∂Measure.map (fun x : X[D] => (x,x)) (CM beta D p.1 p.2)) +
      (∫ z, F (p,z) ∂Off beta D p.1 p.2) := by
  letI := p4Q2PZ37AYF_haar_probability D
  letI : IsFiniteMeasure (CM beta D p.1 p.2) :=
    p4Q2PZ37AYJ_weighted_finite _ _
      ((p4Q2PZ37AYW_overlap_cont beta D p.1 p.2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (p4Q2PZ37AYW_overlap_nonneg beta D p.1 p.2)
  letI : IsFiniteMeasure (Off beta D p.1 p.2) :=
    ⟨by rw [p4Q2PZ37AYX_off_mass beta D p]; exact ENNReal.ofReal_lt_top⟩
  have hc : Continuous (fun z : X[D] × X[D] => F (p,z)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  unfold p4Q2PZ37AYW_coupling
  exact integral_add_measure
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem p4Q2PZ37AYX_expectation_cont (beta : ℝ) (D : Finset IE)
    (F : P × (X[D] × X[D]) → ℝ) (hf : Continuous F)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ z, ‖F z‖ ≤ K) :
    Continuous (fun p : P => ∫ z, F (p,z) ∂Coupling beta D p.1 p.2) := by
  simp_rw [p4Q2PZ37AYX_expectation_split beta D F hf]
  exact (p4Q2PZ37AYX_diag_expectation_cont beta D F hf).add
    (p4Q2PZ37AYX_off_expectation_cont beta D F hf K hK hb)

theorem p4Q2PZ37AYX_weighted_family {U V : Type*} [MeasurableSpace U]
    [MeasurableSpace V] (mu : Measure V) [SFinite mu] (j : U × V → ℝ)
    (hj : Measurable j) : Measurable (fun u : U => WD mu (fun v => j (u,v))) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [p4Q2PZ37AYJ_weighted,withDensity_apply _ hs]
  exact (hj.ennreal_ofReal).lintegral_prod_right'

theorem p4Q2PZ37AYX_common_measurable (beta : ℝ) (D : Finset IE) :
    Measurable (fun p : P => CM beta D p.1 p.2) := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hm : Measurable (fun z : P × X[D] => O beta D z.1.1 z.1.2 z.2) :=
    (p4Q2PZ37AYX_overlap_joint beta D).measurable
  unfold p4Q2PZ37AYW_commonMeasure
  exact p4Q2PZ37AYX_weighted_family (U := P) (V := X[D]) (H D)
    (fun z : P × X[D] => O beta D z.1.1 z.1.2 z.2) hm

theorem p4Q2PZ37AYX_product_measurable (beta : ℝ) (D : Finset IE) :
    Measurable (fun p : P => (RM beta D p.1 p.2).prod (RM beta D p.2 p.1)) := by
  letI := p4Q2PZ37AYF_haar_probability D
  simp_rw [p4Q2PZ37AYX_product_measure beta D]
  have hR : Measurable (fun w : P × X[D] => R beta D w.1.1 w.1.2 w.2) :=
    (p4Q2PZ37AYX_residual_joint beta D).measurable
  have hl : Measurable (fun z : P × (X[D] × X[D]) => (z.1,z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hr : Measurable (fun z : P × (X[D] × X[D]) => ((z.1.2,z.1.1),z.2.2)) :=
    ((measurable_snd.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd)
  have hleft : Measurable (fun z : P × (X[D] × X[D]) => R beta D z.1.1 z.1.2 z.2.1) := by
    simpa only [Function.comp_def] using hR.comp hl
  have hright : Measurable (fun z : P × (X[D] × X[D]) => R beta D z.1.2 z.1.1 z.2.2) := by
    simpa only [Function.comp_def] using hR.comp hr
  have hm : Measurable (fun z : P × (X[D] × X[D]) => J beta D z.1 z.2) := by
    unfold p4Q2PZ37AYX_productDensity
    exact hleft.mul hright
  exact p4Q2PZ37AYX_weighted_family (U := P) (V := X[D] × X[D]) ((H D).prod (H D))
    (fun z : P × (X[D] × X[D]) => J beta D z.1 z.2) hm

theorem p4Q2PZ37AYX_off_measurable (beta : ℝ) (D : Finset IE) :
    Measurable (fun p : P => Off beta D p.1 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have ht : Measurable (fun p : P => ENNReal.ofReal (Tail beta D p)) :=
    (p4Q2PZ37AYX_tail_cont beta D).measurable.ennreal_ofReal
  have hm : Measurable (fun p : P => ((RM beta D p.1 p.2).prod (RM beta D p.2 p.1)) s) :=
    (Measure.measurable_coe hs).comp (p4Q2PZ37AYX_product_measurable beta D)
  have he : (fun p : P => Off beta D p.1 p.2 s) =
    (fun p : P => if ENNReal.ofReal (Tail beta D p) = 0 then 0 else
      (ENNReal.ofReal (Tail beta D p))⁻¹ * ((RM beta D p.1 p.2).prod (RM beta D p.2 p.1)) s) := by
    funext p
    change (if ENNReal.ofReal (Tail beta D p) = 0 then (0 : Measure (X[D] × X[D])) else
      (ENNReal.ofReal (Tail beta D p))⁻¹ •
        (RM beta D p.1 p.2).prod (RM beta D p.2 p.1)) s =
      (if ENNReal.ofReal (Tail beta D p) = 0 then 0 else
        (ENNReal.ofReal (Tail beta D p))⁻¹ *
          ((RM beta D p.1 p.2).prod (RM beta D p.2 p.1)) s)
    by_cases hz : ENNReal.ofReal (Tail beta D p) = 0
    · simp only [if_pos hz,Measure.coe_zero,Pi.zero_apply]
    · simp only [if_neg hz,Measure.smul_apply,smul_eq_mul]
  rw [he]
  exact Measurable.ite (ht (measurableSet_singleton 0)) measurable_const (ht.inv.mul hm)

theorem p4Q2PZ37AYX_coupling_measurable (beta : ℝ) (D : Finset IE) :
    Measurable (fun p : P => Coupling beta D p.1 p.2) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hd : Measurable (fun x : X[D] => (x,x)) := measurable_id.prodMk measurable_id
  simp_rw [p4Q2PZ37AYW_coupling,Measure.add_apply,Measure.map_apply hd hs]
  exact ((Measure.measurable_coe (hd hs)).comp (p4Q2PZ37AYX_common_measurable beta D)).add
    ((Measure.measurable_coe hs).comp (p4Q2PZ37AYX_off_measurable beta D))

def p4Q2PZ37AYX_kernel (beta : ℝ) (D : Finset IE) : Kernel P (X[D] × X[D]) where
  toFun p := Coupling beta D p.1 p.2
  measurable' := p4Q2PZ37AYX_coupling_measurable beta D

theorem p4Q2PZ37AYX_markov (beta : ℝ) (D : Finset IE) :
    IsMarkovKernel (p4Q2PZ37AYX_kernel beta D) :=
  ⟨fun p => p4Q2PZ37AYW_coupling_probability beta D p.1 p.2⟩

theorem p4Q2PZ37AYX_patch_expectation_cont (beta : ℝ) (D : Finset IE)
    (F : P → ℝ) (hf : Continuous F) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ z, ‖F z‖ ≤ K) :
    Continuous (fun p : P => ∫ z, F (p4Q2PZ37AYF_patch D p.1 z.1,
      p4Q2PZ37AYF_patch D p.2 z.2) ∂Coupling beta D p.1 p.2) := by
  have ha : Continuous (fun z : P × (X[D] × X[D]) => p4Q2PZ37AYF_patch D z.1.1 z.2.1) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_fst.fst.prodMk continuous_snd.fst)
  have hb' : Continuous (fun z : P × (X[D] × X[D]) => p4Q2PZ37AYF_patch D z.1.2 z.2.2) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_fst.snd.prodMk continuous_snd.snd)
  exact p4Q2PZ37AYX_expectation_cont beta D _
    (hf.comp (ha.prodMk hb')) K hK (fun z => hb _)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_overlap_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_residual_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_mass_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_tail_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_tail_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_productDensity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_product_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_product_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_product_measure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_off_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_numerator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_numerator_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_off_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_off_integral_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_off_expectation_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_diag_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_diag_expectation_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_expectation_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_expectation_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_weighted_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_common_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_product_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_off_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_coupling_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_markov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYX_patch_expectation_cont
