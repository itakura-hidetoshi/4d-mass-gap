import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonL2OrthogonalRefreshV5_PZ37AZT
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic

/-! Genuine finite-volume Wilson heat-bath generator on actual Gibbs L2.
The finite sum of AZT orthogonal refresh projections minus identity is
constructed without a mixing or spectral assumption. Identify its quadratic
form with AZQ, extend the variance identity by density, construct the
closed mean-zero submodule, and apply AZR for volume-uniform coercivity.
No spectral theorem or continuum Yang-Mills mass gap is asserted here. -/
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
local notation "RL2" => p4Q2PZ37AZS_refreshL2
local notation "One" => p4Q2PZ37AZT_oneL2
local notation "Dir2" => p4Q2PZ37AZQ_dirichletL2
local notation "Var2" => p4Q2PZ37AZQ_varianceL2
local notation "Rate" => p4Q2PZ37AYV_rate
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance azuProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def p4Q2PZ37AZU_generator (beta : ℝ) (S : Finset IE) (A : Cfg) :
    H (Single beta S A) →L[ℝ] H (Single beta S A) :=
  ∑ e : S, (RL2 beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A -
    ContinuousLinearMap.id ℝ (H (Single beta S A)))
local notation "Gen" => p4Q2PZ37AZU_generator

theorem p4Q2PZ37AZU_generator_apply (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    Gen beta S A u =
      ∑ e : S, (RL2 beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A u-u) := by
  simp only [p4Q2PZ37AZU_generator,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply]

theorem p4Q2PZ37AZU_generator_inner_symmetric (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u v : H (Single beta S A)) :
    ⟪Gen beta S A u,v⟫_ℝ = ⟪u,Gen beta S A v⟫_ℝ := by
  simp only [p4Q2PZ37AZU_generator_apply,sum_inner,inner_sum,inner_sub_left,inner_sub_right]
  apply Finset.sum_congr rfl
  intro e _
  rw [p4Q2PZ37AZT_refresh_inner_symmetric]

theorem p4Q2PZ37AZU_generator_adjoint (beta : ℝ) (S : Finset IE) (A : Cfg) :
    (Gen beta S A).adjoint = Gen beta S A := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact p4Q2PZ37AZU_generator_inner_symmetric beta S A u v

theorem p4Q2PZ37AZU_generator_one (beta : ℝ) (S : Finset IE) (A : Cfg) :
    Gen beta S A (One beta S A) = 0 := by
  rw [p4Q2PZ37AZU_generator_apply]
  simp only [p4Q2PZ37AZT_refresh_one,sub_self,Finset.sum_const_zero]

theorem p4Q2PZ37AZU_generator_mean_zero (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    ⟪One beta S A,Gen beta S A u⟫_ℝ = 0 := by
  rw [← p4Q2PZ37AZU_generator_inner_symmetric beta S A (One beta S A) u,
    p4Q2PZ37AZU_generator_one,inner_zero_left]

theorem p4Q2PZ37AZU_generator_energy (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    ⟪u,-Gen beta S A u⟫_ℝ = Dir2 beta S A u := by
  calc
    _ = ∑ e : S, ⟪u,u-RL2 beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A u⟫_ℝ := by
      rw [p4Q2PZ37AZU_generator_apply,← Finset.sum_neg_distrib]
      simp only [neg_sub,inner_sum]
    _ = _ := by
      unfold p4Q2PZ37AZQ_dirichletL2
      apply Finset.sum_congr rfl
      intro e _
      exact p4Q2PZ37AZS_refresh_energy beta {(e : IE)} S
        (Finset.singleton_subset_iff.mpr e.property) A u

theorem p4Q2PZ37AZU_dirichlet_residual_sum (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    Dir2 beta S A u =
      ∑ e : S, ‖u-RL2 beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A u‖^2 := by
  unfold p4Q2PZ37AZQ_dirichletL2
  apply Finset.sum_congr rfl
  intro e _
  exact p4Q2PZ37AZT_refresh_energy_residual beta {(e : IE)} S
    (Finset.singleton_subset_iff.mpr e.property) A u

theorem p4Q2PZ37AZU_generator_nonpositive (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    ⟪u,Gen beta S A u⟫_ℝ ≤ 0 := by
  have he := p4Q2PZ37AZU_generator_energy beta S A u
  rw [inner_neg_right,p4Q2PZ37AZU_dirichlet_residual_sum] at he
  have hn : 0 ≤ ∑ e : S, ‖u-RL2 beta {(e : IE)} S
      (Finset.singleton_subset_iff.mpr e.property) A u‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

theorem p4Q2PZ37AZU_one_unit_pairing (beta : ℝ) (S : Finset IE) (A : Cfg) :
    ⟪One beta S A,One beta S A⟫_ℝ = 1 := by
  unfold p4Q2PZ37AZT_oneL2
  rw [p4Q2PZ37AZS_inner_continuous]
  simp

theorem p4Q2PZ37AZU_variance_continuous_norm (beta : ℝ) (S : Finset IE) (A : Cfg)
    (f : C(Cfg,ℝ)) :
    Var2 beta S A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) =
      ‖ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f‖^2 -
        ⟪One beta S A,ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f⟫_ℝ^2 := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  let v := ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f
  change Var2 beta S A v = ‖v‖^2 - ⟪One beta S A,v⟫_ℝ^2
  have hn : ‖v‖^2 = ∫ U, (f U)^2 ∂mu := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f,
      ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f⟫_ℝ = _
    rw [p4Q2PZ37AZS_inner_continuous]
    apply integral_congr_ae
    filter_upwards [] with U
    ring
  have hm : ⟪One beta S A,v⟫_ℝ = ∫ U, f U ∂mu := by
    change ⟪ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ (1 : C(Cfg,ℝ)),
      ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f⟫_ℝ = _
    rw [p4Q2PZ37AZS_inner_continuous]
    simp
  rw [hn,hm]
  change Var2 beta S A (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f) = _
  rw [p4Q2PZ37AZQ_variance_agreement]
  rfl

theorem p4Q2PZ37AZU_variance_norm (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    Var2 beta S A u = ‖u‖^2 - ⟪One beta S A,u⟫_ℝ^2 := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  have hd : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ :
      C(Cfg,ℝ) →L[ℝ] H mu) :=
    ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) (E := ℝ) (μ := mu) (𝕜 := ℝ) (by norm_num)
  have hc : IsClosed {v : H mu | Var2 beta S A v = ‖v‖^2 - ⟪One beta S A,v⟫_ℝ^2} :=
    isClosed_eq (p4Q2PZ37AZQ_variance_cont beta S A)
      ((continuous_id.norm.pow 2).sub ((continuous_const.inner continuous_id).pow 2))
  have hs : Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ :
      C(Cfg,ℝ) →L[ℝ] H mu) ⊆
      {v : H mu | Var2 beta S A v = ‖v‖^2 - ⟪One beta S A,v⟫_ℝ^2} := by
    rintro v ⟨f,rfl⟩
    exact p4Q2PZ37AZU_variance_continuous_norm beta S A f
  have ht := closure_minimal hs hc
  rw [hd.closure_eq] at ht
  exact ht (Set.mem_univ u)

def p4Q2PZ37AZU_centered (beta : ℝ) (S : Finset IE) (A : Cfg) :
    Submodule ℝ (H (Single beta S A)) :=
  (innerSL ℝ (One beta S A)).ker
local notation "Centered" => p4Q2PZ37AZU_centered

theorem p4Q2PZ37AZU_mem_centered (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    u ∈ Centered beta S A ↔ ⟪One beta S A,u⟫_ℝ = 0 := by
  rfl

theorem p4Q2PZ37AZU_centered_closed (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsClosed (Centered beta S A : Set (H (Single beta S A))) := by
  change IsClosed {u : H (Single beta S A) | ⟪One beta S A,u⟫_ℝ = 0}
  exact isClosed_eq (continuous_const.inner continuous_id) continuous_const

theorem p4Q2PZ37AZU_generator_mem_centered (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) :
    Gen beta S A u ∈ Centered beta S A :=
  (p4Q2PZ37AZU_mem_centered beta S A _).mpr
    (p4Q2PZ37AZU_generator_mean_zero beta S A u)

theorem p4Q2PZ37AZU_centered_variance (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) (hu : u ∈ Centered beta S A) :
    Var2 beta S A u = ‖u‖^2 := by
  have hm := (p4Q2PZ37AZU_mem_centered beta S A u).mp hu
  rw [p4Q2PZ37AZU_variance_norm,hm]
  simp

theorem p4Q2PZ37AZU_centered_coercivity (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hq : Rate beta < 1) (A : Cfg)
    (u : H (Single beta S A)) (hu : u ∈ Centered beta S A) :
    (1-Rate beta)*‖u‖^2 ≤ ⟪u,-Gen beta S A u⟫_ℝ := by
  rw [p4Q2PZ37AZU_generator_energy,← p4Q2PZ37AZU_centered_variance beta S A u hu]
  exact p4Q2PZ37AZR_full_l2_poincare_mul beta S hS hq A u

theorem p4Q2PZ37AZU_volume_uniform_coercivity (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (u : H (Single beta S A)) (hu : u ∈ Centered beta S A) :
    (1-72*|beta|)*‖u‖^2 ≤ ⟪u,-Gen beta S A u⟫_ℝ := by
  rw [p4Q2PZ37AZU_generator_energy,← p4Q2PZ37AZU_centered_variance beta S A u hu]
  exact p4Q2PZ37AZR_volume_uniform_poincare beta S hS hb A u

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_generator_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_generator_inner_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_generator_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_generator_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_generator_mean_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_generator_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_dirichlet_residual_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_generator_nonpositive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_one_unit_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_variance_continuous_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_variance_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_centered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_mem_centered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_centered_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_generator_mem_centered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_centered_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_centered_coercivity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZU_volume_uniform_coercivity
