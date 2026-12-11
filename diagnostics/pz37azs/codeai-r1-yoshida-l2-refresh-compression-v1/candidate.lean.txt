import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFullL2PoincareV5_PZ37AZR
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic

/-! Actual stationary pair pullbacks and L2 Wilson refresh compression.
The operator is built from the two certified measure-preserving marginals,
not from an assumed spectral gap. Its action on continuous maps is identified
with the existing genuine Wilson heat-bath integral by dense testing.
The quadratic identity uses the actual AZQ pair energy on all L2.
The self-adjoint projection and spectral analysis are subsequent stages. -/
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
local notation "Pair" => p4Q2PZ37AZQ_refreshPair
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Energy" => p4Q2PZ37AZQ_pairEnergy
local notation "RE" => p4Q2PZ37AZQ_refreshEnergy
local notation "Dir2" => p4Q2PZ37AZQ_dirichletL2
local notation "Var2" => p4Q2PZ37AZQ_varianceL2
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance azsProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance azsMarkov (beta : ℝ) (D : Finset IE) :
    IsMarkovKernel (K beta D) := p4Q2PZ37AYY_single_markov beta D
local instance azsPairProbability (beta : ℝ) (D S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Pair beta D S A) := by
  unfold p4Q2PZ37AZQ_refreshPair
  infer_instance
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def p4Q2PZ37AZS_pullFst (mu : Measure Cfg) (rho : Measure P)
    (h : MeasurePreserving Prod.fst rho mu) :
    Lp ℝ (2 : ℝ≥0∞) mu →L[ℝ] Lp ℝ (2 : ℝ≥0∞) rho :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst h).toContinuousLinearMap
local notation "Fst" => p4Q2PZ37AZS_pullFst

def p4Q2PZ37AZS_pullSnd (mu : Measure Cfg) (rho : Measure P)
    (h : MeasurePreserving Prod.snd rho mu) :
    Lp ℝ (2 : ℝ≥0∞) mu →L[ℝ] Lp ℝ (2 : ℝ≥0∞) rho :=
  (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd h).toContinuousLinearMap
local notation "Snd" => p4Q2PZ37AZS_pullSnd

theorem p4Q2PZ37AZS_fst_norm (mu : Measure Cfg) (rho : Measure P)
    (h : MeasurePreserving Prod.fst rho mu) (u : Lp ℝ (2 : ℝ≥0∞) mu) :
    ‖Fst mu rho h u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u h

theorem p4Q2PZ37AZS_snd_norm (mu : Measure Cfg) (rho : Measure P)
    (h : MeasurePreserving Prod.snd rho mu) (u : Lp ℝ (2 : ℝ≥0∞) mu) :
    ‖Snd mu rho h u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving u h

def p4Q2PZ37AZS_pairCompression (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu) :
    Lp ℝ (2 : ℝ≥0∞) mu →L[ℝ] Lp ℝ (2 : ℝ≥0∞) mu :=
  (Fst mu rho h1).adjoint.comp (Snd mu rho h2)
local notation "Comp" => p4Q2PZ37AZS_pairCompression

theorem p4Q2PZ37AZS_compression_inner (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu)
    (u v : Lp ℝ (2 : ℝ≥0∞) mu) :
    ⟪u,Comp mu rho h1 h2 v⟫_ℝ = ⟪Fst mu rho h1 u,Snd mu rho h2 v⟫_ℝ := by
  change ⟪u,(Fst mu rho h1).adjoint (Snd mu rho h2 v)⟫_ℝ = _
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

theorem p4Q2PZ37AZS_compression_contract (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu)
    (u : Lp ℝ (2 : ℝ≥0∞) mu) :
    ‖Comp mu rho h1 h2 u‖ ≤ ‖u‖ := by
  have hF : ‖Fst mu rho h1‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [p4Q2PZ37AZS_fst_norm,one_mul]
  change ‖(Fst mu rho h1).adjoint (Snd mu rho h2 u)‖ ≤ _
  calc
    _ ≤ ‖(Fst mu rho h1).adjoint‖ * ‖Snd mu rho h2 u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖Fst mu rho h1‖ * ‖u‖ := by
      rw [LinearIsometryEquiv.norm_map,p4Q2PZ37AZS_snd_norm]
    _ ≤ ‖u‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hF (norm_nonneg u)

theorem p4Q2PZ37AZS_compression_energy (mu : Measure Cfg) (rho : Measure P)
    (h1 : MeasurePreserving Prod.fst rho mu) (h2 : MeasurePreserving Prod.snd rho mu)
    (u : Lp ℝ (2 : ℝ≥0∞) mu) :
    ⟪u,u-Comp mu rho h1 h2 u⟫_ℝ = Energy mu rho h1 h2 u := by
  change ⟪u,u-Comp mu rho h1 h2 u⟫_ℝ = ‖Fst mu rho h1 u - Snd mu rho h2 u‖^2/2
  rw [inner_sub_right,real_inner_self_eq_norm_sq,p4Q2PZ37AZS_compression_inner,
    norm_sub_sq_real,p4Q2PZ37AZS_fst_norm,p4Q2PZ37AZS_snd_norm]
  ring

def p4Q2PZ37AZS_refreshL2 (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) :
    Lp ℝ (2 : ℝ≥0∞) (Single beta S A) →L[ℝ] Lp ℝ (2 : ℝ≥0∞) (Single beta S A) :=
  Comp (Single beta S A) (Pair beta D S A)
    (p4Q2PZ37AZQ_pair_fst beta D S A) (p4Q2PZ37AZQ_pair_snd beta D S hDS A)
local notation "RL2" => p4Q2PZ37AZS_refreshL2

theorem p4Q2PZ37AZS_refresh_contract (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    ‖RL2 beta D S hDS A u‖ ≤ ‖u‖ :=
  p4Q2PZ37AZS_compression_contract _ _ _ _ u

theorem p4Q2PZ37AZS_refresh_energy (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    ⟪u,u-RL2 beta D S hDS A u⟫_ℝ = RE beta D S hDS A u :=
  p4Q2PZ37AZS_compression_energy _ _ _ _ u

theorem p4Q2PZ37AZS_inner_continuous (mu : Measure Cfg) [IsFiniteMeasure mu]
    (f g : C(Cfg,ℝ)) :
    ⟪ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f,
      ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ g⟫_ℝ =
      ∫ U, f U * g U ∂mu := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) f,
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) g] with U hf hg
  rw [hf,hg]
  change g U * f U = f U * g U
  exact mul_comm _ _

theorem p4Q2PZ37AZS_pair_continuous_cross (mu : Measure Cfg) [IsFiniteMeasure mu]
    (rho : Measure P) (h1 : MeasurePreserving Prod.fst rho mu)
    (h2 : MeasurePreserving Prod.snd rho mu) (f g : C(Cfg,ℝ)) :
    ⟪ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f,
      Comp mu rho h1 h2 (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ g)⟫_ℝ =
        ∫ z, f z.1 * g z.2 ∂rho := by
  rw [p4Q2PZ37AZS_compression_inner]
  let u := ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f
  let v := ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ g
  change ⟪Lp.compMeasurePreserving Prod.fst h1 u,
    Lp.compMeasurePreserving Prod.snd h2 v⟫_ℝ = _
  have hu : (u : Cfg → ℝ) =ᵐ[mu] (f : Cfg → ℝ) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) f
  have hv : (v : Cfg → ℝ) =ᵐ[mu] (g : Cfg → ℝ) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) g
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving u h1,Lp.coeFn_compMeasurePreserving v h2,
    h1.quasiMeasurePreserving.ae_eq hu,h2.quasiMeasurePreserving.ae_eq hv] with z hu1 hv1 hu2 hv2
  simp only [Function.comp_apply] at hu1 hv1 hu2 hv2
  rw [hu1,hv1,hu2,hv2]
  change g z.2 * f z.1 = f z.1 * g z.2
  exact mul_comm _ _

def p4Q2PZ37AZS_refreshMap (beta : ℝ) (D : Finset IE) (f : C(Cfg,ℝ)) : C(Cfg,ℝ) :=
  ⟨R beta D f,p4Q2PZ37AZF_refresh_cont beta D f f.continuous⟩
local notation "RMap" => p4Q2PZ37AZS_refreshMap

theorem p4Q2PZ37AZS_refresh_continuous_cross (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f g : C(Cfg,ℝ)) :
    ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f,
      RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ g)⟫_ℝ =
      ∫ U, f U * R beta D g U ∂Single beta S A := by
  unfold p4Q2PZ37AZS_refreshL2
  rw [p4Q2PZ37AZS_pair_continuous_cross]
  have hc : Integrable (fun z : P => f z.1 * g z.2) (Pair beta D S A) :=
    ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ z : P, f z.1 * g z.2 ∂(Single beta S A ⊗ₘ K beta D)) = _
  rw [Measure.integral_compProd hc]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [integral_const_mul]
  rfl

theorem p4Q2PZ37AZS_refresh_toLp (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (g : C(Cfg,ℝ)) :
    RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ g) =
      ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ (RMap beta D g) := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  let v := RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ g)
  let w := ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ (RMap beta D g)
  change v = w
  apply ext_inner_left ℝ
  intro x
  have hd : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ :
      C(Cfg,ℝ) →L[ℝ] Lp ℝ (2 : ℝ≥0∞) mu) :=
    ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) (E := ℝ) (μ := mu) (𝕜 := ℝ) (by norm_num)
  have hc : IsClosed {u : Lp ℝ (2 : ℝ≥0∞) mu | ⟪u,v⟫_ℝ = ⟪u,w⟫_ℝ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hs : Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ :
      C(Cfg,ℝ) →L[ℝ] Lp ℝ (2 : ℝ≥0∞) mu) ⊆
      {u : Lp ℝ (2 : ℝ≥0∞) mu | ⟪u,v⟫_ℝ = ⟪u,w⟫_ℝ} := by
    rintro u ⟨f,rfl⟩
    change ⟪ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f,v⟫_ℝ = ⟪ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f,w⟫_ℝ
    dsimp only [v,w,mu]
    rw [p4Q2PZ37AZS_refresh_continuous_cross,p4Q2PZ37AZS_inner_continuous]
    rfl
  have ht := closure_minimal hs hc
  rw [hd.closure_eq] at ht
  exact ht (Set.mem_univ x)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_pullFst
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_pullSnd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_fst_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_snd_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_pairCompression
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_compression_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_compression_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_compression_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_refreshL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_refresh_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_refresh_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_inner_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_pair_continuous_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_refreshMap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_refresh_continuous_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZS_refresh_toLp
