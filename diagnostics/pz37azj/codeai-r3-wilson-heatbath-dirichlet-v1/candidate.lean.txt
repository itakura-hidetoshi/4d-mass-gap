import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonCylinderDLRUniquenessV5_PZ37AZI
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineBoundedDensityConditionalVarianceDissipationV5_PZ37AYP
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineKLChiSquareVarianceBalanceV5_PZ37AYR
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Genuine finite Wilson heat-bath projection and variance/Dirichlet balance.
This is the operator identification step toward Yoshida-type uniform mixing
and functional inequalities. The finite Gibbs law is the already certified
fixed-exterior law. No volume-uniform coercivity or physical gap is assumed. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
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
local notation "K" => p4Q2PZ37AYF_conditional
local notation "Single" => p4Q2PZ37AYY_single
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Law" => p4Q2PZ37AYT_law
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AZJ_refresh_patch (beta : ℝ) (D : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) (U : Cfg) (x : D → G) :
    R beta D f (Patch D U x) = R beta D f U := by
  rw [p4Q2PZ37AZH_refresh_conditional beta D f hf]
  exact p4Q2PZ37AYY_conditional_patch beta D U f x

theorem p4Q2PZ37AZJ_refresh_pair (beta : ℝ) (D : Finset IE)
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g) (U : Cfg) :
    R beta D (fun V => R beta D g V * f V) U =
      R beta D g U * R beta D f U := by
  have hp : Continuous (Patch D U) :=
    (p4Q2PZ37AYF_patch_cont D).comp
      (continuous_const.prodMk continuous_id)
  have hprod : Continuous (fun V => R beta D g V * f V) :=
    (p4Q2PZ37AZF_refresh_cont beta D g hg).mul hf
  -- The two outer integrals are mapped along the same fixed-exterior patch.
  change (∫ V, R beta D g V * f V ∂Measure.map (Patch D U) (Law beta D U)) =
    R beta D g U * (∫ V, f V ∂Measure.map (Patch D U) (Law beta D U))
  rw [integral_map_of_stronglyMeasurable hp.measurable hprod.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hp.measurable hf.stronglyMeasurable]
  calc
    _ = ∫ x, R beta D g U * f (Patch D U x) ∂Law beta D U := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [p4Q2PZ37AZJ_refresh_patch beta D g hg U x]
    _ = _ := integral_const_mul _ _

theorem p4Q2PZ37AZJ_refresh_idempotent (beta : ℝ) (D : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) :
    R beta D (R beta D f) = R beta D f := by
  funext U
  letI := p4Q2PZ37AYY_single_probability beta D U
  have h1 : R beta D (fun _ : Cfg => (1 : ℝ)) U = 1 := by
    simp [p4Q2PZ37AZF_refresh]
  simpa only [mul_one,h1] using
    (p4Q2PZ37AZJ_refresh_pair beta D (fun _ : Cfg => (1 : ℝ)) f continuous_const hf U)

theorem p4Q2PZ37AZJ_integrated_pair (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ U, R beta D g U * f U ∂Single beta S A) =
      ∫ U, R beta D g U * R beta D f U ∂Single beta S A := by
  have hc : Continuous (fun U => R beta D g U * f U) :=
    (p4Q2PZ37AZF_refresh_cont beta D g hg).mul hf
  calc
    _ = ∫ U, R beta D (fun V => R beta D g V * f V) U ∂Single beta S A :=
      (p4Q2PZ37AZF_refresh_invariance beta D S hDS A _ hc).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact p4Q2PZ37AZJ_refresh_pair beta D f g hf hg U

theorem p4Q2PZ37AZJ_refresh_symmetric (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ U, R beta D g U * f U ∂Single beta S A) =
      ∫ U, R beta D f U * g U ∂Single beta S A := by
  rw [p4Q2PZ37AZJ_integrated_pair beta D S hDS A f g hf hg,
    p4Q2PZ37AZJ_integrated_pair beta D S hDS A g f hg hf]
  exact integral_congr_ae (Eventually.of_forall (fun U => mul_comm _ _))

def p4Q2PZ37AZJ_variance (mu : Measure Cfg) (f : Cfg → ℝ) : ℝ :=
  (∫ U, (f U)^2 ∂mu) - (∫ U, f U ∂mu)^2
local notation "Var" => p4Q2PZ37AZJ_variance

def p4Q2PZ37AZJ_blockVariance (beta : ℝ) (D : Finset IE) (f : Cfg → ℝ) (U : Cfg) : ℝ :=
  R beta D (fun V => (f V)^2) U - (R beta D f U)^2
local notation "BV" => p4Q2PZ37AZJ_blockVariance

theorem p4Q2PZ37AZJ_blockVariance_cont (beta : ℝ) (D : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) : Continuous (BV beta D f) :=
  (p4Q2PZ37AZF_refresh_cont beta D _ (hf.pow 2)).sub
    ((p4Q2PZ37AZF_refresh_cont beta D f hf).pow 2)

theorem p4Q2PZ37AZJ_blockVariance_centered (beta : ℝ) (D : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) (U : Cfg) :
    BV beta D f U =
      ∫ V, (f V - R beta D f U)^2 ∂Single beta D U := by
  letI := p4Q2PZ37AYY_single_probability beta D U
  let m := R beta D f U
  let mu := Single beta D U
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
      have hconst : (∫ _ : Cfg, m^2 ∂mu) = m^2 := by simp [mu]
      rw [hadd,hsub,integral_const_mul,hm,hconst]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with V
      ring

theorem p4Q2PZ37AZJ_blockVariance_nonneg (beta : ℝ) (D : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) (U : Cfg) : 0 ≤ BV beta D f U := by
  rw [p4Q2PZ37AZJ_blockVariance_centered beta D f hf U]
  exact integral_nonneg (fun V => sq_nonneg (f V - R beta D f U))

theorem p4Q2PZ37AZJ_block_energy (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ U, BV beta D f U ∂Single beta S A) =
      ∫ U, f U * (f U - R beta D f U) ∂Single beta S A := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  let mu := Single beta S A
  have hr := p4Q2PZ37AZF_refresh_cont beta D f hf
  have hsq : Integrable (fun U => (f U)^2) mu :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrsq : Integrable (fun U => (R beta D f U)^2) mu :=
    (hr.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcross : Integrable (fun U => R beta D f U * f U) mu :=
    (hr.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpair : (∫ U, R beta D f U * f U ∂mu) =
      ∫ U, (R beta D f U)^2 ∂mu := by
    simpa only [pow_two] using p4Q2PZ37AZJ_integrated_pair beta D S hDS A f f hf hf
  unfold p4Q2PZ37AZJ_blockVariance
  rw [integral_sub (p4Q2PZ37AZF_refresh_integrable beta D S A _ (hf.pow 2)) hrsq,
    p4Q2PZ37AZF_refresh_invariance beta D S hDS A _ (hf.pow 2),← hpair,
    ← integral_sub hsq hcross]
  apply integral_congr_ae
  filter_upwards [] with U
  ring

theorem p4Q2PZ37AZJ_total_variance (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    Var (Single beta S A) f =
      (∫ U, BV beta D f U ∂Single beta S A) +
        Var (Single beta S A) (R beta D f) := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  have hr := p4Q2PZ37AZF_refresh_cont beta D f hf
  have hrsq : Integrable (fun U => (R beta D f U)^2) (Single beta S A) :=
    (hr.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AZJ_variance p4Q2PZ37AZJ_blockVariance
  rw [integral_sub (p4Q2PZ37AZF_refresh_integrable beta D S A _ (hf.pow 2)) hrsq,
    p4Q2PZ37AZF_refresh_invariance beta D S hDS A _ (hf.pow 2),
    p4Q2PZ37AZF_refresh_invariance beta D S hDS A f hf]
  ring

def p4Q2PZ37AZJ_generator (beta : ℝ) (S : Finset IE) (f : Cfg → ℝ) (U : Cfg) : ℝ :=
  ∑ e ∈ S, (R beta {e} f U - f U)
local notation "Gen" => p4Q2PZ37AZJ_generator

def p4Q2PZ37AZJ_dirichlet (beta : ℝ) (S : Finset IE) (A : Cfg) (f : Cfg → ℝ) : ℝ :=
  ∑ e ∈ S, ∫ U, BV beta {e} f U ∂Single beta S A
local notation "Dir" => p4Q2PZ37AZJ_dirichlet

theorem p4Q2PZ37AZJ_dirichlet_nonneg (beta : ℝ) (S : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) : 0 ≤ Dir beta S A f := by
  unfold p4Q2PZ37AZJ_dirichlet
  exact Finset.sum_nonneg (fun e _ => integral_nonneg
    (p4Q2PZ37AZJ_blockVariance_nonneg beta {e} f hf))

theorem p4Q2PZ37AZJ_dirichlet_generator (beta : ℝ) (S : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    Dir beta S A f = ∫ U, -(f U * Gen beta S f U) ∂Single beta S A := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  have hi (e : IE) : Integrable (fun U => f U * (f U - R beta {e} f U))
      (Single beta S A) :=
    (hf.mul (hf.sub (p4Q2PZ37AZF_refresh_cont beta {e} f hf))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AZJ_dirichlet
  calc
    _ = ∑ e ∈ S, ∫ U, f U * (f U - R beta {e} f U) ∂Single beta S A := by
      apply Finset.sum_congr rfl
      intro e he
      exact p4Q2PZ37AZJ_block_energy beta {e} S (Finset.singleton_subset_iff.mpr he) A f hf
    _ = ∫ U, ∑ e ∈ S, f U * (f U - R beta {e} f U) ∂Single beta S A := by
      exact (integral_finset_sum S (fun e _ => hi e)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with U
      unfold p4Q2PZ37AZJ_generator
      rw [Finset.mul_sum,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_refresh_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_refresh_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_refresh_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_integrated_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_refresh_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_blockVariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_blockVariance_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_blockVariance_centered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_blockVariance_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_block_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_total_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_dirichlet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_dirichlet_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZJ_dirichlet_generator
