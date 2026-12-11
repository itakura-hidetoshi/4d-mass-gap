import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFixedExteriorCylinderCoreV5_PZ37AZP
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Genuine stationary refresh pair measures and bounded L2 differences.
The two marginals are the same finite-volume Gibbs measure, by the certified
measure-level Wilson update invariance. Pullback differences therefore act on
actual L2 equivalence classes. The continuous quadratic form agrees exactly
with the existing Wilson Dirichlet form on continuous maps. No gap is assumed,
and passage of the Poincare inequality to all L2 is left to the next stage. -/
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
local notation "P" => (Cfg × Cfg)
local notation "Single" => p4Q2PZ37AYY_single
local notation "K" => p4Q2PZ37AYY_singleKernel
local notation "R" => p4Q2PZ37AZF_refresh
local notation "BV" => p4Q2PZ37AZJ_blockVariance
local notation "Var" => p4Q2PZ37AZJ_variance
local notation "Dir" => p4Q2PZ37AZJ_dirichlet
local notation "LTwo" => Lp ℝ (2 : ℝ≥0∞)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance azqProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance azqMarkov (beta : ℝ) (D : Finset IE) :
    IsMarkovKernel (K beta D) := p4Q2PZ37AYY_single_markov beta D
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def p4Q2PZ37AZQ_refreshPair (beta : ℝ) (D S : Finset IE) (A : Cfg) : Measure P :=
  Single beta S A ⊗ₘ K beta D
local notation "Pair" => p4Q2PZ37AZQ_refreshPair
local instance azqPairProbability (beta : ℝ) (D S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Pair beta D S A) := by
  unfold p4Q2PZ37AZQ_refreshPair
  infer_instance

theorem p4Q2PZ37AZQ_pair_fst (beta : ℝ) (D S : Finset IE) (A : Cfg) :
    MeasurePreserving Prod.fst (Pair beta D S A) (Single beta S A) := by
  refine ⟨measurable_fst,?_⟩
  change (Single beta S A ⊗ₘ K beta D).fst = Single beta S A
  exact Measure.fst_compProd _ _

theorem p4Q2PZ37AZQ_pair_snd (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) :
    MeasurePreserving Prod.snd (Pair beta D S A) (Single beta S A) := by
  refine ⟨measurable_snd,?_⟩
  change (Single beta S A ⊗ₘ K beta D).snd = Single beta S A
  rw [Measure.snd_compProd]
  change (Single beta S A).bind (Single beta D) = Single beta S A
  exact p4Q2PZ37AYZ_finite_measure_invariance beta D S hDS A

def p4Q2PZ37AZQ_difference (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu) :
    Lp ℝ (2 : ℝ≥0∞) mu →L[ℝ] Lp ℝ (2 : ℝ≥0∞) rho :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst h1).toContinuousLinearMap -
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd h2).toContinuousLinearMap
local notation "Diff" => p4Q2PZ37AZQ_difference

theorem p4Q2PZ37AZQ_difference_bound (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu)
    (u : Lp ℝ (2 : ℝ≥0∞) mu) :
    ‖Diff mu rho h1 h2 u‖ ≤ 2*‖u‖ := by
  change ‖Lp.compMeasurePreserving Prod.fst h1 u -
    Lp.compMeasurePreserving Prod.snd h2 u‖ ≤ 2*‖u‖
  calc
    _ ≤ ‖Lp.compMeasurePreserving Prod.fst h1 u‖ +
        ‖Lp.compMeasurePreserving Prod.snd h2 u‖ := norm_sub_le _ _
    _ = _ := by rw [Lp.norm_compMeasurePreserving,Lp.norm_compMeasurePreserving]; ring

theorem p4Q2PZ37AZQ_difference_ae (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu)
    (u : Lp ℝ (2 : ℝ≥0∞) mu) :
    (Diff mu rho h1 h2 u : P → ℝ) =ᵐ[rho] fun z => u z.1-u z.2 := by
  change ⇑(Lp.compMeasurePreserving Prod.fst h1 u -
    Lp.compMeasurePreserving Prod.snd h2 u) =ᵐ[rho] _
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving Prod.fst h1 u)
    (Lp.compMeasurePreserving Prod.snd h2 u),Lp.coeFn_compMeasurePreserving u h1,
    Lp.coeFn_compMeasurePreserving u h2] with z hz ha hb
  simpa only [Pi.sub_apply,Function.comp_apply,ha,hb] using hz

def p4Q2PZ37AZQ_pairEnergy (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu)
    (u : Lp ℝ (2 : ℝ≥0∞) mu) : ℝ :=
  ‖Diff mu rho h1 h2 u‖^2/2
local notation "Energy" => p4Q2PZ37AZQ_pairEnergy

theorem p4Q2PZ37AZQ_energy_cont (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu) :
    Continuous (Energy mu rho h1 h2) :=
  ((Diff mu rho h1 h2).continuous.norm.pow 2).div_const 2

theorem p4Q2PZ37AZQ_energy_bound (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu)
    (u : Lp ℝ (2 : ℝ≥0∞) mu) :
    Energy mu rho h1 h2 u ≤ 2*‖u‖^2 := by
  have hb := p4Q2PZ37AZQ_difference_bound mu rho h1 h2 u
  have hn := norm_nonneg (Diff mu rho h1 h2 u)
  have hu := norm_nonneg u
  unfold p4Q2PZ37AZQ_pairEnergy
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu) hn)]

theorem p4Q2PZ37AZQ_norm_square (rho : Measure P) (u : Lp ℝ (2 : ℝ≥0∞) rho) :
    ‖u‖^2 = ∫ z, (u z)^2 ∂rho := by
  calc
    _ = ⟪u,u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
    _ = ∫ z, ⟪u z,u z⟫_ℝ ∂rho := L2.inner_def u u
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem p4Q2PZ37AZQ_energy_continuous_map (mu : Measure Cfg) [IsFiniteMeasure mu]
    (rho : Measure P) (h1 : MeasurePreserving Prod.fst rho mu)
    (h2 : MeasurePreserving Prod.snd rho mu) (f : C(Cfg,ℝ)) :
    Energy mu rho h1 h2 (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f) =
      (∫ z, (f z.1-f z.2)^2 ∂rho)/2 := by
  let u := ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f
  have hu : (u : Cfg → ℝ) =ᵐ[mu] (f : Cfg → ℝ) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) f
  have ha := h1.quasiMeasurePreserving.ae_eq hu
  have hb := h2.quasiMeasurePreserving.ae_eq hu
  change ‖Diff mu rho h1 h2 u‖^2/2 = _
  rw [p4Q2PZ37AZQ_norm_square]
  apply congrArg (fun t : ℝ => t/2)
  apply integral_congr_ae
  filter_upwards [p4Q2PZ37AZQ_difference_ae mu rho h1 h2 u,ha,hb] with z hz hza hzb
  simp only [Function.comp_apply] at hza hzb
  rw [hz,hza,hzb]

theorem p4Q2PZ37AZQ_energy_cross (mu : Measure Cfg) [IsFiniteMeasure mu]
    (rho : Measure P) [IsFiniteMeasure rho] (h1 : MeasurePreserving Prod.fst rho mu)
    (h2 : MeasurePreserving Prod.snd rho mu) (f : C(Cfg,ℝ)) :
    Energy mu rho h1 h2 (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f) =
      (∫ U, (f U)^2 ∂mu) - (∫ z, f z.1*f z.2 ∂rho) := by
  have hf := f.continuous
  have hsq1 : (∫ z : P, (f z.1)^2 ∂rho) = ∫ U, (f U)^2 ∂mu := by
    calc
      _ = ∫ U, (f U)^2 ∂Measure.map Prod.fst rho :=
        (integral_map_of_stronglyMeasurable measurable_fst (hf.pow 2).stronglyMeasurable).symm
      _ = _ := by rw [h1.map_eq]
  have hsq2 : (∫ z : P, (f z.2)^2 ∂rho) = ∫ U, (f U)^2 ∂mu := by
    calc
      _ = ∫ U, (f U)^2 ∂Measure.map Prod.snd rho :=
        (integral_map_of_stronglyMeasurable measurable_snd (hf.pow 2).stronglyMeasurable).symm
      _ = _ := by rw [h2.map_eq]
  have hA : Integrable (fun z : P => (f z.1)^2) rho :=
    ((hf.comp continuous_fst).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : Integrable (fun z : P => (2:ℝ)*(f z.1*f z.2)) rho :=
    (continuous_const.mul ((hf.comp continuous_fst).mul (hf.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hC : Integrable (fun z : P => (f z.2)^2) rho :=
    ((hf.comp continuous_snd).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hadd : (∫ z : P, (f z.1)^2-2*(f z.1*f z.2)+(f z.2)^2 ∂rho) =
      (∫ z : P, (f z.1)^2-2*(f z.1*f z.2) ∂rho) + (∫ z : P, (f z.2)^2 ∂rho) :=
    integral_add (hA.sub hB) hC
  have hsub : (∫ z : P, (f z.1)^2-2*(f z.1*f z.2) ∂rho) =
      (∫ z : P, (f z.1)^2 ∂rho) - (∫ z : P, 2*(f z.1*f z.2) ∂rho) :=
    integral_sub hA hB
  rw [p4Q2PZ37AZQ_energy_continuous_map]
  calc
    _ = (∫ z : P, (f z.1)^2-2*(f z.1*f z.2)+(f z.2)^2 ∂rho)/2 := by
      apply congrArg (fun t : ℝ => t/2)
      apply integral_congr_ae
      filter_upwards [] with z
      ring
    _ = _ := by rw [hadd,hsub,hsq1,hsq2,integral_const_mul]; ring

def p4Q2PZ37AZQ_refreshEnergy (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) : ℝ :=
  Energy (Single beta S A) (Pair beta D S A)
    (p4Q2PZ37AZQ_pair_fst beta D S A) (p4Q2PZ37AZQ_pair_snd beta D S hDS A) u
local notation "RE" => p4Q2PZ37AZQ_refreshEnergy

theorem p4Q2PZ37AZQ_refresh_cont (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) :
    Continuous (RE beta D S hDS A) :=
  p4Q2PZ37AZQ_energy_cont _ _ _ _

theorem p4Q2PZ37AZQ_refresh_agreement (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f : C(Cfg,ℝ)) :
    RE beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) =
      ∫ U, BV beta D f U ∂Single beta S A := by
  let mu := Single beta S A
  have hf := f.continuous
  have hc : Integrable (fun z : P => f z.1*f z.2) (Pair beta D S A) :=
    ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcross : (∫ z : P, f z.1*f z.2 ∂Pair beta D S A) =
      ∫ U, f U*R beta D f U ∂mu := by
    change (∫ z : P, f z.1*f z.2 ∂(mu ⊗ₘ K beta D)) = _
    rw [Measure.integral_compProd hc]
    apply integral_congr_ae
    filter_upwards [] with U
    rw [integral_const_mul]
    rfl
  unfold p4Q2PZ37AZQ_refreshEnergy
  rw [p4Q2PZ37AZQ_energy_cross,hcross,p4Q2PZ37AZJ_block_energy beta D S hDS A f hf]
  have hsq : Integrable (fun U => (f U)^2) mu :=
    (hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : Integrable (fun U => f U*R beta D f U) mu :=
    (hf.mul (p4Q2PZ37AZF_refresh_cont beta D f hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ U, (f U)^2-f U*R beta D f U ∂mu := (integral_sub hsq hr).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with U
      ring

def p4Q2PZ37AZQ_dirichletL2 (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) : ℝ :=
  ∑ e : S, RE beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A u
local notation "Dir2" => p4Q2PZ37AZQ_dirichletL2

theorem p4Q2PZ37AZQ_dirichlet_cont (beta : ℝ) (S : Finset IE) (A : Cfg) :
    Continuous (Dir2 beta S A) := by
  unfold p4Q2PZ37AZQ_dirichletL2
  exact continuous_finset_sum _ (fun e _ =>
    p4Q2PZ37AZQ_refresh_cont beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A)

theorem p4Q2PZ37AZQ_dirichlet_agreement (beta : ℝ) (S : Finset IE) (A : Cfg)
    (f : C(Cfg,ℝ)) :
    Dir2 beta S A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) =
      Dir beta S A f := by
  unfold p4Q2PZ37AZQ_dirichletL2 p4Q2PZ37AZJ_dirichlet
  calc
    _ = ∑ e : S, ∫ U, BV beta {(e : IE)} f U ∂Single beta S A := by
      apply Finset.sum_congr rfl
      intro e _
      exact p4Q2PZ37AZQ_refresh_agreement beta {(e : IE)} S
        (Finset.singleton_subset_iff.mpr e.property) A f
    _ = _ := Finset.sum_coe_sort S (fun e : IE => ∫ U, BV beta {e} f U ∂Single beta S A)

def p4Q2PZ37AZQ_varianceL2 (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) : ℝ :=
  Energy (Single beta S A) ((Single beta S A).prod (Single beta S A))
    measurePreserving_fst measurePreserving_snd u
local notation "Var2" => p4Q2PZ37AZQ_varianceL2

theorem p4Q2PZ37AZQ_variance_cont (beta : ℝ) (S : Finset IE) (A : Cfg) :
    Continuous (Var2 beta S A) :=
  p4Q2PZ37AZQ_energy_cont _ _ _ _

theorem p4Q2PZ37AZQ_variance_agreement (beta : ℝ) (S : Finset IE) (A : Cfg)
    (f : C(Cfg,ℝ)) :
    Var2 beta S A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) =
      Var (Single beta S A) f := by
  unfold p4Q2PZ37AZQ_varianceL2 p4Q2PZ37AZJ_variance
  rw [p4Q2PZ37AZQ_energy_cross,integral_prod_mul]
  ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_refreshPair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_pair_fst
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_pair_snd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_difference_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_difference_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_pairEnergy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_energy_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_energy_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_norm_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_energy_continuous_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_energy_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_refreshEnergy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_refresh_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_refresh_agreement
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_dirichletL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_dirichlet_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_dirichlet_agreement
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_varianceL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_variance_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZQ_variance_agreement
