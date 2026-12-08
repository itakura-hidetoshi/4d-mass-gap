import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonGibbsProbabilityMeasureV5_PZ37AYA
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic

/-! Thermodynamic weak limits of the actual AYA periodic SU(2) laws.
The lattice spacing and beta are fixed. A single convergent subsequence
works for every continuous observable. No DLR identity, uniqueness,
reflection positivity or continuum scaling limit is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter Set
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "InfCfg" => (IE → G)
local notation "Law" => p4Q2PZ37AYA_law
local notation "Nu" => p4Q2PZ37AYA_push
local notation "Local" => p4Q2PZ37AXY_local
local notation "IL1" => p4Q2PZ37AXZ_integerL1
local notation "Threshold" => p4Q2PZ37AWX_threshold
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AYB_tight_range (beta : ℝ) :
    IsTightMeasureSet {((mu : ProbabilityMeasure InfCfg) : Measure InfCfg) |
      mu ∈ Set.range (Law beta)} := by
  have heq : {((mu : ProbabilityMeasure InfCfg) : Measure InfCfg) |
      mu ∈ Set.range (Law beta)} =
      Set.range (fun k : ℕ => (Law beta k : Measure InfCfg)) := by
    ext m
    constructor
    · rintro ⟨mu, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨Law beta k, ⟨k, rfl⟩, rfl⟩
  rw [heq]
  exact p4Q2PZ37AYA_law_tight beta

theorem p4Q2PZ37AYB_compact_closure (beta : ℝ) :
    IsCompact (closure (Set.range (Law beta))) :=
  isCompact_closure_of_isTightMeasureSet (p4Q2PZ37AYB_tight_range beta)

theorem p4Q2PZ37AYB_weak_subsequence_exists (beta : ℝ) :
    ∃ mu : ProbabilityMeasure InfCfg, ∃ phi : ℕ → ℕ,
      StrictMono phi ∧ Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu) := by
  obtain ⟨mu, _hmem, phi, hmono, hlim⟩ :=
    (p4Q2PZ37AYB_compact_closure beta).isSeqCompact
      (fun k => subset_closure (Set.mem_range_self k))
  exact ⟨mu, phi, hmono, hlim⟩

theorem p4Q2PZ37AYB_moment_tendsto (beta : ℝ)
    (mu : ProbabilityMeasure InfCfg) (phi : ℕ → ℕ)
    (hlim : Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu))
    (f : InfCfg → ℝ) (hf : Continuous f) :
    Tendsto (fun j => ∫ U, f U ∂(Nu (phi j+1) beta)) atTop
      (𝓝 (∫ U, f U ∂(mu : Measure InfCfg))) := by
  let F := BoundedContinuousFunction.mkOfCompact (⟨f, hf⟩ : ContinuousMap InfCfg ℝ)
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) F

theorem p4Q2PZ37AYB_limit_covariance (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (mu : ProbabilityMeasure InfCfg) (phi : ℕ → ℕ) (hmono : StrictMono phi)
    (hlim : Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu))
    (D E : Finset IE) (hDE : Disjoint D E) (d : ℕ)
    (hsep : ∀ e ∈ D, ∀ f ∈ E, 2*d+2 ≤ IL1 e f)
    (f g : InfCfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Local D f) (hge : Local E g)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfB : ∀ U, |f U| ≤ M) (hgB : ∀ U, |g U| ≤ N) :
    |(∫ U, f U*g U ∂(mu : Measure InfCfg))-
      (∫ U, f U ∂(mu : Measure InfCfg))*(∫ U, g U ∂(mu : Measure InfCfg))| ≤
        M*N*(24*(D.card : ℝ)*(alpha/21))*Real.exp (24*(D.card : ℝ)*(alpha/21))*
          Real.exp (-eta*(d : ℝ)) := by
  have hF := p4Q2PZ37AYB_moment_tendsto beta mu phi hlim f hf
  have hG := p4Q2PZ37AYB_moment_tendsto beta mu phi hlim g hg
  have hFG := p4Q2PZ37AYB_moment_tendsto beta mu phi hlim
    (fun U => f U*g U) (hf.mul hg)
  apply p4Q2PZ37AXX_covariance_limit _ _ _ _ _ _ _ hF hG hFG
  exact hmono.tendsto_atTop.eventually
    (p4Q2PZ37AYA_law_covariance beta eta alpha ha he hb D E hDE d hsep
      f g hf hg hfd hge M N hM hN hfB hgB)

theorem p4Q2PZ37AYB_clustered_limit_exists (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha) :
    ∃ mu : ProbabilityMeasure InfCfg, ∃ phi : ℕ → ℕ,
      StrictMono phi ∧ Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu) ∧
      ∀ (D E : Finset IE), Disjoint D E → ∀ d : ℕ,
        (∀ e ∈ D, ∀ f ∈ E, 2*d+2 ≤ IL1 e f) →
        ∀ (f g : InfCfg → ℝ), Continuous f → Continuous g →
        Local D f → Local E g → ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
        (∀ U, |f U| ≤ M) → (∀ U, |g U| ≤ N) →
        |(∫ U, f U*g U ∂(mu : Measure InfCfg))-
          (∫ U, f U ∂(mu : Measure InfCfg))*(∫ U, g U ∂(mu : Measure InfCfg))| ≤
          M*N*(24*(D.card : ℝ)*(alpha/21))*Real.exp (24*(D.card : ℝ)*(alpha/21))*
            Real.exp (-eta*(d : ℝ)) := by
  obtain ⟨mu, phi, hmono, hlim⟩ := p4Q2PZ37AYB_weak_subsequence_exists beta
  refine ⟨mu, phi, hmono, hlim, ?_⟩
  intro D E hDE d hsep f g hf hg hfd hge M N hM hN hfB hgB
  exact p4Q2PZ37AYB_limit_covariance beta eta alpha ha he hb mu phi hmono hlim
    D E hDE d hsep f g hf hg hfd hge M N hM hN hfB hgB

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYB_tight_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYB_compact_closure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYB_weak_subsequence_exists
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYB_moment_tendsto
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYB_limit_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYB_clustered_limit_exists
