import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonStationaryPairL2RefreshCompressionV5_PZ37AZS
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic

/-! Genuine Wilson L2 refresh is an orthogonal projection.
AZS constructs the actual stationary pair compression and identifies its
continuous-map action. AZJ certifies symmetry and idempotence of the genuine
refresh integral. These identities extend by density, not by a new
projection assumption. Constant preservation and the exact residual energy
identity prepare the finite-volume heat-bath generator.
No spectral or continuum mass gap is asserted here. -/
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
local notation "R" => p4Q2PZ37AZF_refresh
local notation "RL2" => p4Q2PZ37AZS_refreshL2
local notation "RMap" => p4Q2PZ37AZS_refreshMap
local notation "RE" => p4Q2PZ37AZQ_refreshEnergy
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance aztProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37AZT_dense_operator_eq (beta : ℝ) (S : Finset IE) (A : Cfg)
    (T V : Lp ℝ (2 : ℝ≥0∞) (Single beta S A) →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (Single beta S A))
    (h : ∀ f : C(Cfg,ℝ),
      T (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) =
      V (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f)) : T = V := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  have hd : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ :
      C(Cfg,ℝ) →L[ℝ] Lp ℝ (2 : ℝ≥0∞) mu) :=
    ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) (E := ℝ) (μ := mu) (𝕜 := ℝ) (by norm_num)
  have hc : IsClosed {u : Lp ℝ (2 : ℝ≥0∞) mu | T u = V u} :=
    isClosed_eq T.continuous V.continuous
  have hs : Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ :
      C(Cfg,ℝ) →L[ℝ] Lp ℝ (2 : ℝ≥0∞) mu) ⊆
      {u : Lp ℝ (2 : ℝ≥0∞) mu | T u = V u} := by
    rintro u ⟨f,rfl⟩
    exact h f
  have ht := closure_minimal hs hc
  rw [hd.closure_eq] at ht
  apply ContinuousLinearMap.ext
  intro u
  exact ht (Set.mem_univ u)

theorem p4Q2PZ37AZT_dense_inner_eq (beta : ℝ) (S : Finset IE) (A : Cfg)
    (v w : Lp ℝ (2 : ℝ≥0∞) (Single beta S A))
    (h : ∀ f : C(Cfg,ℝ),
      ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f,v⟫_ℝ =
      ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f,w⟫_ℝ) : v = w := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  have hd : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ :
      C(Cfg,ℝ) →L[ℝ] Lp ℝ (2 : ℝ≥0∞) mu) :=
    ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) (E := ℝ) (μ := mu) (𝕜 := ℝ) (by norm_num)
  have hc : IsClosed {u : Lp ℝ (2 : ℝ≥0∞) mu | ⟪u,v⟫_ℝ = ⟪u,w⟫_ℝ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hs : Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ :
      C(Cfg,ℝ) →L[ℝ] Lp ℝ (2 : ℝ≥0∞) mu) ⊆
      {u : Lp ℝ (2 : ℝ≥0∞) mu | ⟪u,v⟫_ℝ = ⟪u,w⟫_ℝ} := by
    rintro u ⟨f,rfl⟩
    exact h f
  have ht := closure_minimal hs hc
  rw [hd.closure_eq] at ht
  apply ext_inner_left ℝ
  intro u
  exact ht (Set.mem_univ u)

theorem p4Q2PZ37AZT_refreshMap_idempotent (beta : ℝ) (D : Finset IE)
    (f : C(Cfg,ℝ)) : RMap beta D (RMap beta D f) = RMap beta D f := by
  apply ContinuousMap.ext
  intro U
  exact congrFun (p4Q2PZ37AZJ_refresh_idempotent beta D f f.continuous) U

theorem p4Q2PZ37AZT_refresh_dense_symmetric (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f g : C(Cfg,ℝ)) :
    ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f,
      RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ g)⟫_ℝ =
    ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ g,
      RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f)⟫_ℝ := by
  rw [p4Q2PZ37AZS_refresh_continuous_cross,p4Q2PZ37AZS_refresh_continuous_cross]
  calc
    (∫ U, f U * R beta D g U ∂Single beta S A) =
      ∫ U, R beta D g U * f U ∂Single beta S A :=
        integral_congr_ae (Eventually.of_forall (fun U => mul_comm _ _))
    _ = ∫ U, R beta D f U * g U ∂Single beta S A :=
      p4Q2PZ37AZJ_refresh_symmetric beta D S hDS A f g f.continuous g.continuous
    _ = ∫ U, g U * R beta D f U ∂Single beta S A :=
      integral_congr_ae (Eventually.of_forall (fun U => mul_comm _ _))

theorem p4Q2PZ37AZT_refresh_adjoint (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) : (RL2 beta D S hDS A).adjoint = RL2 beta D S hDS A := by
  apply p4Q2PZ37AZT_dense_operator_eq beta S A
  intro g
  apply p4Q2PZ37AZT_dense_inner_eq beta S A
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    ⟪RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f),
      ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ g⟫_ℝ =
    ⟪ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ g,
      RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f)⟫_ℝ :=
      real_inner_comm _ _
    _ = _ := p4Q2PZ37AZT_refresh_dense_symmetric beta D S hDS A g f

theorem p4Q2PZ37AZT_refresh_idempotent (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) :
    (RL2 beta D S hDS A).comp (RL2 beta D S hDS A) = RL2 beta D S hDS A := by
  apply p4Q2PZ37AZT_dense_operator_eq beta S A
  intro f
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  change RL2 beta D S hDS A (RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f)) =
    RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f)
  calc
    _ = RL2 beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ (RMap beta D f)) :=
      congrArg (RL2 beta D S hDS A) (p4Q2PZ37AZS_refresh_toLp beta D S hDS A f)
    _ = ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ (RMap beta D (RMap beta D f)) :=
      p4Q2PZ37AZS_refresh_toLp beta D S hDS A (RMap beta D f)
    _ = ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ (RMap beta D f) :=
      congrArg (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ) (p4Q2PZ37AZT_refreshMap_idempotent beta D f)
    _ = _ := (p4Q2PZ37AZS_refresh_toLp beta D S hDS A f).symm

theorem p4Q2PZ37AZT_refresh_idempotent_apply (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    RL2 beta D S hDS A (RL2 beta D S hDS A u) = RL2 beta D S hDS A u :=
  congrArg (fun T : Lp ℝ (2 : ℝ≥0∞) (Single beta S A) →L[ℝ]
    Lp ℝ (2 : ℝ≥0∞) (Single beta S A) => T u)
    (p4Q2PZ37AZT_refresh_idempotent beta D S hDS A)

theorem p4Q2PZ37AZT_refresh_inner_symmetric (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u v : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    ⟪RL2 beta D S hDS A u,v⟫_ℝ = ⟪u,RL2 beta D S hDS A v⟫_ℝ := by
  calc
    _ = ⟪u,(RL2 beta D S hDS A).adjoint v⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = _ := by rw [p4Q2PZ37AZT_refresh_adjoint]

theorem p4Q2PZ37AZT_refresh_projected_inner (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u v : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    ⟪RL2 beta D S hDS A u,RL2 beta D S hDS A v⟫_ℝ =
      ⟪u,RL2 beta D S hDS A v⟫_ℝ := by
  rw [p4Q2PZ37AZT_refresh_inner_symmetric beta D S hDS A u (RL2 beta D S hDS A v),
    p4Q2PZ37AZT_refresh_idempotent_apply]

theorem p4Q2PZ37AZT_refresh_orthogonal_residual (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u v : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    ⟪RL2 beta D S hDS A u,v-RL2 beta D S hDS A v⟫_ℝ = 0 := by
  rw [inner_sub_right,p4Q2PZ37AZT_refresh_projected_inner,
    p4Q2PZ37AZT_refresh_inner_symmetric,sub_self]

theorem p4Q2PZ37AZT_refresh_energy_residual (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    RE beta D S hDS A u = ‖u-RL2 beta D S hDS A u‖^2 := by
  calc
    _ = ⟪u,u-RL2 beta D S hDS A u⟫_ℝ :=
      (p4Q2PZ37AZS_refresh_energy beta D S hDS A u).symm
    _ = ⟪u-RL2 beta D S hDS A u,u-RL2 beta D S hDS A u⟫_ℝ := by
      rw [inner_sub_left,p4Q2PZ37AZT_refresh_orthogonal_residual,sub_zero]
    _ = _ := real_inner_self_eq_norm_sq _

def p4Q2PZ37AZT_oneL2 (beta : ℝ) (S : Finset IE) (A : Cfg) :
    Lp ℝ (2 : ℝ≥0∞) (Single beta S A) :=
  ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ (1 : C(Cfg,ℝ))
local notation "One" => p4Q2PZ37AZT_oneL2

theorem p4Q2PZ37AZT_refresh_one (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) :
    RL2 beta D S hDS A (One beta S A) = One beta S A := by
  have h : RMap beta D (1 : C(Cfg,ℝ)) = (1 : C(Cfg,ℝ)) := by
    apply ContinuousMap.ext
    intro U
    change R beta D (fun _ : Cfg => (1:ℝ)) U = 1
    letI := p4Q2PZ37AYY_single_probability beta D U
    simp [p4Q2PZ37AZF_refresh]
  unfold p4Q2PZ37AZT_oneL2
  rw [p4Q2PZ37AZS_refresh_toLp,h]

theorem p4Q2PZ37AZT_refresh_mean_pairing (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    ⟪One beta S A,RL2 beta D S hDS A u⟫_ℝ = ⟪One beta S A,u⟫_ℝ := by
  rw [← p4Q2PZ37AZT_refresh_inner_symmetric beta D S hDS A (One beta S A) u,
    p4Q2PZ37AZT_refresh_one]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_dense_operator_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_dense_inner_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refreshMap_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_dense_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_idempotent_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_inner_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_projected_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_orthogonal_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_energy_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_oneL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZT_refresh_mean_pairing
