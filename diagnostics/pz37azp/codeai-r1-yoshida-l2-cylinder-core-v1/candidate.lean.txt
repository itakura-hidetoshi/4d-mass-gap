import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonDyadicMomentPoincareV5_PZ37AZO
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic

/-! Fixed-exterior cylinder core for the genuine finite-volume Wilson law.
This first L2-extension stage removes finite-support restrictions on continuous
observables and identifies a dense cylinder core in the actual Gibbs L2 space.
It does not assume or claim a closed L2 Dirichlet form or a continuum gap. -/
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
local notation "Single" => p4Q2PZ37AYY_single
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "R" => p4Q2PZ37AZF_refresh
local notation "BV" => p4Q2PZ37AZJ_blockVariance
local notation "Var" => p4Q2PZ37AZJ_variance
local notation "Dir" => p4Q2PZ37AZJ_dirichlet
local notation "Local" => p4Q2PZ37AZE_local
local notation "Q" => p4Q2PZ37AYV_rate
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance azpProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def p4Q2PZ37AZP_fixExterior (S : Finset IE) (A U : Cfg) : Cfg :=
  Patch S A (fun e : S => U e)
local notation "Fix" => p4Q2PZ37AZP_fixExterior

theorem p4Q2PZ37AZP_fix_cont (S : Finset IE) (A : Cfg) :
    Continuous (Fix S A) := by
  have hr : Continuous (fun U : Cfg => fun e : S => U e) := by
    apply continuous_pi
    intro e
    exact continuous_apply (e : IE)
  exact (p4Q2PZ37AYF_patch_cont S).comp (continuous_const.prodMk hr)

theorem p4Q2PZ37AZP_fix_eq (S : Finset IE) (A U : Cfg)
    (hU : ∀ e ∉ S, U e = A e) : Fix S A U = U := by
  funext e
  by_cases he : e ∈ S
  · simp only [p4Q2PZ37AZP_fixExterior,p4Q2PZ37AYF_patch,dif_pos he]
  · simpa only [p4Q2PZ37AZP_fixExterior,p4Q2PZ37AYF_patch,dif_neg he] using (hU e he).symm

theorem p4Q2PZ37AZP_patch_exterior (S : Finset IE) (A : Cfg) (x : S → G) :
    ∀ e ∉ S, Patch S A x e = A e := by
  intro e he
  simp only [p4Q2PZ37AYF_patch,dif_neg he]

theorem p4Q2PZ37AZP_fix_local (S : Finset IE) (A : Cfg) (f : Cfg → ℝ) :
    Local S (fun U => f (Fix S A U)) := by
  intro U V h
  apply congrArg f
  funext e
  by_cases he : e ∈ S
  · simpa only [p4Q2PZ37AZP_fixExterior,p4Q2PZ37AYF_patch,dif_pos he] using h e he
  · simp only [p4Q2PZ37AZP_fixExterior,p4Q2PZ37AYF_patch,dif_neg he]

theorem p4Q2PZ37AZP_fiber_ae_congr (beta : ℝ) (S : Finset IE) (A : Cfg)
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U : Cfg, (∀ e ∉ S, U e = A e) → f U = g U) :
    f =ᵐ[Single beta S A] g := by
  have hp : Continuous (Patch S A) :=
    (p4Q2PZ37AYF_patch_cont S).comp (continuous_const.prodMk continuous_id)
  unfold p4Q2PZ37AYY_single
  change ∀ᵐ U ∂Measure.map (Patch S A) (p4Q2PZ37AYT_law beta S A), f U = g U
  apply (ae_map_iff hp.measurable.aemeasurable (isClosed_eq hf hg).measurableSet).2
  exact Eventually.of_forall (fun x => h _ (p4Q2PZ37AZP_patch_exterior S A x))

theorem p4Q2PZ37AZP_fiber_integral_congr (beta : ℝ) (S : Finset IE) (A : Cfg)
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U : Cfg, (∀ e ∉ S, U e = A e) → f U = g U) :
    (∫ U, f U ∂Single beta S A) = ∫ U, g U ∂Single beta S A :=
  integral_congr_ae (p4Q2PZ37AZP_fiber_ae_congr beta S A f g hf hg h)

theorem p4Q2PZ37AZP_refresh_fiber_congr (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A U : Cfg) (hU : ∀ e ∉ S, U e = A e)
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ V : Cfg, (∀ e ∉ S, V e = A e) → f V = g V) :
    R beta D f U = R beta D g U := by
  unfold p4Q2PZ37AZF_refresh
  apply p4Q2PZ37AZP_fiber_integral_congr beta D U f g hf hg
  intro V hV
  apply h
  intro e he
  exact (hV e (fun hd => he (hDS hd))).trans (hU e he)

theorem p4Q2PZ37AZP_variance_fiber_congr (beta : ℝ) (S : Finset IE) (A : Cfg)
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U : Cfg, (∀ e ∉ S, U e = A e) → f U = g U) :
    Var (Single beta S A) f = Var (Single beta S A) g := by
  have h1 := p4Q2PZ37AZP_fiber_integral_congr beta S A f g hf hg h
  have h2 := p4Q2PZ37AZP_fiber_integral_congr beta S A
    (fun U => (f U)^2) (fun U => (g U)^2) (hf.pow 2) (hg.pow 2)
    (fun U hU => congrArg (fun t : ℝ => t^2) (h U hU))
  unfold p4Q2PZ37AZJ_variance
  rw [h1,h2]

theorem p4Q2PZ37AZP_dirichlet_fiber_congr (beta : ℝ) (S : Finset IE) (A : Cfg)
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ U : Cfg, (∀ e ∉ S, U e = A e) → f U = g U) :
    Dir beta S A f = Dir beta S A g := by
  unfold p4Q2PZ37AZJ_dirichlet
  apply Finset.sum_congr rfl
  intro e he
  apply p4Q2PZ37AZP_fiber_integral_congr beta S A _ _
    (p4Q2PZ37AZJ_blockVariance_cont beta {e} f hf)
    (p4Q2PZ37AZJ_blockVariance_cont beta {e} g hg)
  intro U hU
  have hDS : {e} ⊆ S := Finset.singleton_subset_iff.mpr he
  have h1 := p4Q2PZ37AZP_refresh_fiber_congr beta {e} S hDS A U hU f g hf hg h
  have h2 := p4Q2PZ37AZP_refresh_fiber_congr beta {e} S hDS A U hU
    (fun V => (f V)^2) (fun V => (g V)^2) (hf.pow 2) (hg.pow 2)
    (fun V hV => congrArg (fun t : ℝ => t^2) (h V hV))
  unfold p4Q2PZ37AZJ_blockVariance
  rw [h1,h2]

def p4Q2PZ37AZP_cylinder (S : Finset IE) (A : Cfg) (f : C(Cfg,ℝ)) : C(Cfg,ℝ) :=
  ⟨fun U => f (Fix S A U), f.continuous.comp (p4Q2PZ37AZP_fix_cont S A)⟩
local notation "Cyl" => p4Q2PZ37AZP_cylinder

theorem p4Q2PZ37AZP_cylinder_agreement (S : Finset IE) (A : Cfg) (f : C(Cfg,ℝ))
    (U : Cfg) (hU : ∀ e ∉ S, U e = A e) : Cyl S A f U = f U := by
  change f (Fix S A U) = f U
  rw [p4Q2PZ37AZP_fix_eq S A U hU]

theorem p4Q2PZ37AZP_cylinder_local (S : Finset IE) (A : Cfg) (f : C(Cfg,ℝ)) :
    Local S (Cyl S A f) :=
  p4Q2PZ37AZP_fix_local S A f

theorem p4Q2PZ37AZP_cylinder_ae (beta : ℝ) (S : Finset IE) (A : Cfg) (f : C(Cfg,ℝ)) :
    (Cyl S A f : Cfg → ℝ) =ᵐ[Single beta S A] (f : Cfg → ℝ) :=
  p4Q2PZ37AZP_fiber_ae_congr beta S A _ _ (Cyl S A f).continuous f.continuous
    (p4Q2PZ37AZP_cylinder_agreement S A f)

theorem p4Q2PZ37AZP_cylinder_toLp (beta : ℝ) (S : Finset IE) (A : Cfg) (f : C(Cfg,ℝ)) :
    ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ (Cyl S A f) =
      ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := Single beta S A)
    (𝕜 := ℝ) (Cyl S A f)).trans
    ((p4Q2PZ37AZP_cylinder_ae beta S A f).trans
      (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := Single beta S A)
        (𝕜 := ℝ) f).symm)

theorem p4Q2PZ37AZP_cylinder_core_dense (beta : ℝ) (S : Finset IE) (A : Cfg) :
    Dense {u : Lp ℝ 2 (Single beta S A) | ∃ f : C(Cfg,ℝ),
      Local S f ∧ ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f = u} := by
  have hd : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞)
      (Single beta S A) ℝ : C(Cfg,ℝ) →L[ℝ] Lp ℝ 2 (Single beta S A)) :=
    ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) (E := ℝ)
      (μ := Single beta S A) (𝕜 := ℝ) (by norm_num)
  apply hd.mono
  rintro u ⟨f,rfl⟩
  exact ⟨Cyl S A f,p4Q2PZ37AZP_cylinder_local S A f,
    p4Q2PZ37AZP_cylinder_toLp beta S A f⟩

theorem p4Q2PZ37AZP_continuous_poincare (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A : Cfg) (f : C(Cfg,ℝ)) :
    Var (Single beta S A) f ≤ Dir beta S A f / (1-Q beta) := by
  let g := Cyl S A f
  have hb (U : Cfg) : |g U| ≤ ‖g‖ := by
    simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm U
  have hp := p4Q2PZ37AZO_uniform_poincare beta S S hS hq A g g.continuous ‖g‖
    (norm_nonneg g) hb (p4Q2PZ37AZP_cylinder_local S A f)
  have hv := p4Q2PZ37AZP_variance_fiber_congr beta S A g f g.continuous f.continuous
    (p4Q2PZ37AZP_cylinder_agreement S A f)
  have he := p4Q2PZ37AZP_dirichlet_fiber_congr beta S A g f g.continuous f.continuous
    (p4Q2PZ37AZP_cylinder_agreement S A f)
  rw [hv,he] at hp
  exact hp

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_fixExterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_fix_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_fix_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_patch_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_fix_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_fiber_ae_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_fiber_integral_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_refresh_fiber_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_variance_fiber_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_dirichlet_fiber_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_cylinder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_cylinder_agreement
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_cylinder_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_cylinder_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_cylinder_toLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_cylinder_core_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZP_continuous_poincare
