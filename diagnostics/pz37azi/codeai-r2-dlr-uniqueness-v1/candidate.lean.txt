import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonCylinderDLRThermodynamicClusteringV5_PZ37AZH
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Strong-coupling uniqueness of genuine continuous cylinder DLR laws.
Finite marginal equality is established by bounded continuous test functions,
then projective-limit uniqueness identifies the full probability measures.
No identification with continuum Hamiltonian mass gap is made. -/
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
local notation "DLR" => p4Q2PZ37AYG_cylinderDLR
local notation "Law" => p4Q2PZ37AYA_law
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Reach" => p4Q2PZ37AYV_reach
local notation "E" => p4Q2PZ37AZE_envelope
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AZI_dlr_expectation_comparison (beta : ℝ)
    (mu nu : ProbabilityMeasure Cfg) (hm : DLR beta mu) (hn : DLR beta nu)
    (D F : Finset IE) (hFD : F ⊆ D) (hq : Q beta < 1)
    (O : Cfg → ℝ) (hc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ U, |O U| ≤ M) (hl : Local F O)
    (d : IE → ℕ) (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e) :
    |(∫ U, O U ∂(mu : Measure Cfg)) - (∫ U, O U ∂(nu : Measure Cfg))| ≤
      (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta) := by
  let L := (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)
  have hi : Integrable (R beta D O) (mu : Measure Cfg) :=
    (p4Q2PZ37AZF_refresh_cont beta D O hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun _ : Cfg => ∫ V, O V ∂(nu : Measure Cfg))
      (mu : Measure Cfg) := integrable_const _
  have he : (∫ U, R beta D O U - (∫ V, O V ∂(nu : Measure Cfg)) ∂(mu : Measure Cfg)) =
      (∫ U, O U ∂(mu : Measure Cfg)) - (∫ V, O V ∂(nu : Measure Cfg)) := by
    rw [integral_sub hi hj,p4Q2PZ37AZH_dlr_invariance beta mu hm D F O hc hl]
    simp
  rw [← he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ : Cfg, L ∂(mu : Measure Cfg) := by
      apply norm_integral_le_of_norm_le (integrable_const L)
      filter_upwards [] with U
      rw [Real.norm_eq_abs]
      exact p4Q2PZ37AZH_centered_refresh_bound beta nu hn D F hFD U hq O hc M hM hb hl d hr
    _ = L := by simp

theorem p4Q2PZ37AZI_ball_expectation_comparison (beta : ℝ)
    (mu nu : ProbabilityMeasure Cfg) (hm : DLR beta mu) (hn : DLR beta nu)
    (F : Finset IE) (d : ℕ) (hq : Q beta < 1)
    (O : Cfg → ℝ) (hc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ U, |O U| ≤ M) (hl : Local F O) :
    |(∫ U, O U ∂(mu : Measure Cfg)) - (∫ U, O U ∂(nu : Measure Cfg))| ≤
      (2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta)) := by
  have hF : F ⊆ Ball F d := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  calc
    _ ≤ (2*M) * ∑ e ∈ F, (Q beta)^d * Q beta / (1-Q beta) :=
      p4Q2PZ37AZI_dlr_expectation_comparison beta mu nu hm hn (Ball F d) F hF hq
        O hc M hM hb hl (fun _ => d) (p4Q2PZ37AZG_ball_boundary_nonreach F d)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

theorem p4Q2PZ37AZI_boundary_bound_tendsto_zero (beta M : ℝ) (F : Finset IE)
    (hq : Q beta < 1) :
    Tendsto (fun d : ℕ => (2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta)))
      atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (p4Q2PZ37AYV_rate_nonneg beta) hq
  have h₁ : Tendsto (fun d : ℕ => (Q beta)^d * Q beta / (1-Q beta)) atTop (𝓝 0) := by
    simpa using (hp.mul tendsto_const_nhds).div_const (1-Q beta)
  simpa using (tendsto_const_nhds (x := 2*M*(F.card : ℝ))).mul h₁

theorem p4Q2PZ37AZI_cylinder_expectation_eq (beta : ℝ)
    (mu nu : ProbabilityMeasure Cfg) (hm : DLR beta mu) (hn : DLR beta nu)
    (hq : Q beta < 1) (F : Finset IE)
    (O : Cfg → ℝ) (hc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ U, |O U| ≤ M) (hl : Local F O) :
    (∫ U, O U ∂(mu : Measure Cfg)) = (∫ U, O U ∂(nu : Measure Cfg)) := by
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (p4Q2PZ37AZI_boundary_bound_tendsto_zero beta M F hq)
    (fun d => p4Q2PZ37AZI_ball_expectation_comparison beta mu nu hm hn F d hq O hc M hM hb hl)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

theorem p4Q2PZ37AZI_finite_marginal_eq (beta : ℝ)
    (mu nu : ProbabilityMeasure Cfg) (hm : DLR beta mu) (hn : DLR beta nu)
    (hq : Q beta < 1) (F : Finset IE) :
    (mu : Measure Cfg).map (F.restrict (π := fun _ : IE => G)) =
      (nu : Measure Cfg).map (F.restrict (π := fun _ : IE => G)) := by
  have he : mu.toFiniteMeasure.map (F.restrict (π := fun _ : IE => G)) =
      nu.toFiniteMeasure.map (F.restrict (π := fun _ : IE => G)) := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    rw [FiniteMeasure.toMeasure_map,FiniteMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure]
    have hr : Continuous (F.restrict (π := fun _ : IE => G)) :=
      continuous_pi (fun e => continuous_apply (e : IE))
    rw [integral_map_of_stronglyMeasurable F.measurable_restrict f.continuous.stronglyMeasurable,
      integral_map_of_stronglyMeasurable F.measurable_restrict f.continuous.stronglyMeasurable]
    have hl : Local F (fun U : Cfg => f (F.restrict U)) := by
      intro U V h
      have heq : F.restrict U = F.restrict V := by
        exact funext (fun e : F => h e.1 e.2)
      exact congrArg (fun x : F → G => f x) heq
    exact p4Q2PZ37AZI_cylinder_expectation_eq beta mu nu hm hn hq F
      (fun U => f (F.restrict U)) (f.continuous.comp hr) ‖f‖ (norm_nonneg _)
      (fun U => by rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm (F.restrict U)) hl
  exact congrArg FiniteMeasure.toMeasure he

theorem p4Q2PZ37AZI_dlr_unique (beta : ℝ)
    (mu nu : ProbabilityMeasure Cfg) (hm : DLR beta mu) (hn : DLR beta nu)
    (hq : Q beta < 1) : mu = nu := by
  let P : ∀ F : Finset IE, Measure (F → G) :=
    fun F => (mu : Measure Cfg).map F.restrict
  letI : ∀ F : Finset IE, IsFiniteMeasure (P F) :=
    fun F => (mu : Measure Cfg).isFiniteMeasure_map F.restrict
  have hμ : IsProjectiveLimit (mu : Measure Cfg) P := fun _ => rfl
  have hν : IsProjectiveLimit (nu : Measure Cfg) P :=
    fun F => (p4Q2PZ37AZI_finite_marginal_eq beta mu nu hm hn hq F).symm
  exact Subtype.ext (hμ.unique hν)

theorem p4Q2PZ37AZI_limit_unique (beta : ℝ) (hq : Q beta < 1)
    (mu nu : ProbabilityMeasure Cfg) (phi psi : ℕ → ℕ)
    (hp : StrictMono phi) (hs : StrictMono psi)
    (hm : Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu))
    (hn : Tendsto (fun j => Law beta (psi j)) atTop (𝓝 nu)) : mu = nu :=
  p4Q2PZ37AZI_dlr_unique beta mu nu
    (p4Q2PZ37AYG_limit_cylinderDLR beta mu phi hp hm)
    (p4Q2PZ37AYG_limit_cylinderDLR beta nu psi hs hn) hq

theorem p4Q2PZ37AZI_full_weak_convergence (beta : ℝ) (hq : Q beta < 1)
    (mu : ProbabilityMeasure Cfg) (hm : DLR beta mu) :
    Tendsto (Law beta) atTop (𝓝 mu) := by
  apply tendsto_nhds.2
  intro s hs hmem
  by_contra hn
  have hf : ∃ᶠ n : ℕ in atTop, Law beta n ∉ s := by
    exact frequently_imp_distrib_right.mpr hn
  have hfreq : ∃ᶠ n : ℕ in atTop, Law beta n ∈ closure (Set.range (Law beta)) ∩ sᶜ :=
    hf.mono (fun n h => ⟨subset_closure (Set.mem_range_self n),h⟩)
  obtain ⟨nu,hnu,phi,hmono,hlim⟩ :=
    ((p4Q2PZ37AYB_compact_closure beta).inter_right hs.isClosed_compl).tendsto_subseq' hfreq
  have hd := p4Q2PZ37AYG_limit_cylinderDLR beta nu phi hmono hlim
  have heq := p4Q2PZ37AZI_dlr_unique beta nu mu hd hm hq
  exact hnu.2 (heq ▸ hmem)

theorem p4Q2PZ37AZI_unique_clustered_thermodynamic_limit (beta : ℝ) (hq : Q beta < 1) :
    ∃ mu : ProbabilityMeasure Cfg, DLR beta mu ∧
      (∀ nu : ProbabilityMeasure Cfg, DLR beta nu → nu = mu) ∧
      Tendsto (Law beta) atTop (𝓝 mu) ∧ p4Q2PZ37AZH_coordinate_clustering beta mu := by
  obtain ⟨mu,phi,hmono,hlim,hd,hc⟩ := p4Q2PZ37AZH_clustered_limit_exists beta hq
  exact ⟨mu,hd,fun nu hn => p4Q2PZ37AZI_dlr_unique beta nu mu hn hd hq,
    p4Q2PZ37AZI_full_weak_convergence beta hq mu hd,hc⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZI_dlr_expectation_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZI_ball_expectation_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZI_boundary_bound_tendsto_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZI_cylinder_expectation_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZI_finite_marginal_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZI_dlr_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZI_limit_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZI_full_weak_convergence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZI_unique_clustered_thermodynamic_limit
