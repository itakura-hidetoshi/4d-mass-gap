import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonGeometricSupportSeparationClusteringV5_PZ37AZG
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineThermodynamicCylinderDLRV5_PZ37AYG
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Transport the certified genuine Wilson refresh comparison and physical
integer lattice neighborhood estimates to continuous cylinder DLR measures.
In particular, every genuine periodic thermodynamic weak subsequential
limit inherits the same bound. No fixed-exterior finite law is identified
with a periodic law, and no continuum mass gap is asserted. -/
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

theorem p4Q2PZ37AZH_refresh_conditional (beta : ℝ) (D : Finset IE) (O : Cfg → ℝ)
    (hO : Continuous O) : R beta D O = K beta D O :=
  funext (fun U => p4Q2PZ37AYY_single_expectation beta D U O hO)

theorem p4Q2PZ37AZH_dlr_product (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (D F J : Finset IE) (hDJ : Disjoint D J)
    (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (hO : Local F O) (hH : Local J H) :
    (∫ U, H U * R beta D O U ∂(mu : Measure Cfg)) =
      ∫ U, H U * O U ∂(mu : Measure Cfg) := by
  rw [p4Q2PZ37AZH_refresh_conditional beta D O hOc]
  exact hdlr D F J hDJ O H hOc hHc hO hH

theorem p4Q2PZ37AZH_dlr_invariance (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (D F : Finset IE) (O : Cfg → ℝ)
    (hOc : Continuous O) (hO : Local F O) :
    (∫ U, R beta D O U ∂(mu : Measure Cfg)) =
      ∫ U, O U ∂(mu : Measure Cfg) := by
  have hloc : Local (∅ : Finset IE) (fun _ : Cfg => (1 : ℝ)) := fun _ _ _ => rfl
  have hdis : Disjoint D (∅ : Finset IE) := by simp
  have h := p4Q2PZ37AZH_dlr_product beta mu hdlr D F ∅ hdis O
    (fun _ : Cfg => (1 : ℝ)) hOc continuous_const hO hloc
  simpa only [one_mul] using h

theorem p4Q2PZ37AZH_centered_refresh_bound (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (D F : Finset IE) (hFD : F ⊆ D) (U : Cfg)
    (hq : Q beta < 1) (O : Cfg → ℝ) (hcont : Continuous O)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ V, |O V| ≤ M) (hloc : Local F O)
    (d : IE → ℕ) (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e) :
    |R beta D O U - (∫ V, O V ∂(mu : Measure Cfg))| ≤
      (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta) := by
  let L := (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)
  have hi : Integrable (R beta D O) (mu : Measure Cfg) :=
    (p4Q2PZ37AZF_refresh_cont beta D O hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun _ : Cfg => R beta D O U) (mu : Measure Cfg) :=
    integrable_const _
  have he : (∫ V, R beta D O U - R beta D O V ∂(mu : Measure Cfg)) =
      R beta D O U - (∫ V, O V ∂(mu : Measure Cfg)) := by
    rw [integral_sub hc hi,p4Q2PZ37AZH_dlr_invariance beta mu hdlr D F O hcont hloc]
    simp
  change |R beta D O U - (∫ V, O V ∂(mu : Measure Cfg))| ≤ L
  rw [← he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ : Cfg, L ∂(mu : Measure Cfg) := by
      apply norm_integral_le_of_norm_le (integrable_const L)
      filter_upwards [] with V
      rw [Real.norm_eq_abs]
      exact p4Q2PZ37AZF_refresh_oscillation beta D F hq hFD O hcont M hM hO hloc d hr U V
    _ = L := by simp

theorem p4Q2PZ37AZH_covariance_identity (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (D F J : Finset IE) (hDJ : Disjoint D J)
    (O H : Cfg → ℝ) (hO : Continuous O) (hH : Continuous H)
    (hlocO : Local F O) (hlocH : Local J H) :
    (∫ U, H U * O U ∂(mu : Measure Cfg)) -
      (∫ U, H U ∂(mu : Measure Cfg)) * (∫ U, O U ∂(mu : Measure Cfg)) =
      ∫ U, H U * (R beta D O U - (∫ V, O V ∂(mu : Measure Cfg))) ∂(mu : Measure Cfg) := by
  let m := ∫ V, O V ∂(mu : Measure Cfg)
  have hp := p4Q2PZ37AZH_dlr_product beta mu hdlr D F J hDJ O H hO hH hlocO hlocH
  have hi : Integrable (fun U => H U * R beta D O U) (mu : Measure Cfg) :=
    (hH.mul (p4Q2PZ37AZF_refresh_cont beta D O hO)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => H U * m) (mu : Measure Cfg) :=
    (hH.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ U, H U * O U ∂(mu : Measure Cfg)) - (∫ U, H U ∂(mu : Measure Cfg)) * m =
    ∫ U, H U * (R beta D O U - m) ∂(mu : Measure Cfg)
  calc
    _ = (∫ U, H U * R beta D O U ∂(mu : Measure Cfg)) -
        ∫ U, H U * m ∂(mu : Measure Cfg) := by
      rw [hp,integral_mul_const]
    _ = _ := by
      rw [← integral_sub hi hj]
      apply integral_congr_ae
      filter_upwards [] with U
      ring

theorem p4Q2PZ37AZH_dlr_covariance (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (D F J : Finset IE) (hFD : F ⊆ D) (hDJ : Disjoint D J)
    (hq : Q beta < 1) (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (MO MH : ℝ) (hMO : 0 ≤ MO) (hMH : 0 ≤ MH)
    (hO : ∀ U, |O U| ≤ MO) (hH : ∀ U, |H U| ≤ MH)
    (hlocO : Local F O) (hlocH : Local J H) (d : IE → ℕ)
    (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e) :
    |(∫ U, H U * O U ∂(mu : Measure Cfg)) -
      (∫ U, H U ∂(mu : Measure Cfg)) * (∫ U, O U ∂(mu : Measure Cfg))| ≤
      MH * ((2*MO) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)) := by
  rw [p4Q2PZ37AZH_covariance_identity beta mu hdlr D F J hDJ O H hOc hHc hlocO hlocH,
    ← Real.norm_eq_abs]
  let L := (2*MO) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)
  change ‖∫ U, H U * (R beta D O U - (∫ V, O V ∂(mu : Measure Cfg))) ∂(mu : Measure Cfg)‖ ≤ MH * L
  calc
    _ ≤ ∫ _ : Cfg, MH * L ∂(mu : Measure Cfg) := by
      apply norm_integral_le_of_norm_le (integrable_const (MH*L))
      filter_upwards [] with U
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hH U)
        (p4Q2PZ37AZH_centered_refresh_bound beta mu hdlr D F hFD U hq O hOc MO hMO hO hlocO d hr)
        (abs_nonneg _) hMH
    _ = _ := by simp

theorem p4Q2PZ37AZH_ball_covariance (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (F J : Finset IE) (d : ℕ)
    (hJ : Disjoint (Ball F d) J) (hq : Q beta < 1)
    (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (MO MH : ℝ) (hMO : 0 ≤ MO) (hMH : 0 ≤ MH)
    (hO : ∀ U, |O U| ≤ MO) (hH : ∀ U, |H U| ≤ MH)
    (hlocO : Local F O) (hlocH : Local J H) :
    |(∫ U, H U * O U ∂(mu : Measure Cfg)) -
      (∫ U, H U ∂(mu : Measure Cfg)) * (∫ U, O U ∂(mu : Measure Cfg))| ≤
      (2*MO*MH*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta)) := by
  have hF : F ⊆ Ball F d := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  calc
    _ ≤ MH * ((2*MO) * ∑ e ∈ F, (Q beta)^d * Q beta / (1-Q beta)) :=
      p4Q2PZ37AZH_dlr_covariance beta mu hdlr (Ball F d) F J hF hJ hq O H hOc hHc
        MO MH hMO hMH hO hH hlocO hlocH (fun _ => d) (p4Q2PZ37AZG_ball_boundary_nonreach F d)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

theorem p4Q2PZ37AZH_coordinate_covariance (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (F J : Finset IE) (d : ℕ)
    (hsep : ∀ e ∈ F, ∀ f ∈ J, ∃ i : Fin 4, (d : ℤ) < |f.1 i - e.1 i|)
    (hq : Q beta < 1) (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (MO MH : ℝ) (hMO : 0 ≤ MO) (hMH : 0 ≤ MH)
    (hO : ∀ U, |O U| ≤ MO) (hH : ∀ U, |H U| ≤ MH)
    (hlocO : Local F O) (hlocH : Local J H) :
    |(∫ U, H U * O U ∂(mu : Measure Cfg)) -
      (∫ U, H U ∂(mu : Measure Cfg)) * (∫ U, O U ∂(mu : Measure Cfg))| ≤
      (2*MO*MH*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta)) :=
  p4Q2PZ37AZH_ball_covariance beta mu hdlr F J d
    (p4Q2PZ37AZG_ball_disjoint_coordinate F J d hsep) hq O H hOc hHc
    MO MH hMO hMH hO hH hlocO hlocH

def p4Q2PZ37AZH_coordinate_clustering (beta : ℝ) (mu : ProbabilityMeasure Cfg) : Prop :=
  ∀ (F J : Finset IE) (d : ℕ),
    (∀ e ∈ F, ∀ f ∈ J, ∃ i : Fin 4, (d : ℤ) < |f.1 i - e.1 i|) →
    ∀ (O H : Cfg → ℝ), Continuous O → Continuous H →
    ∀ (MO MH : ℝ), 0 ≤ MO → 0 ≤ MH →
    (∀ U, |O U| ≤ MO) → (∀ U, |H U| ≤ MH) →
    Local F O → Local J H →
    |(∫ U, H U * O U ∂(mu : Measure Cfg)) -
      (∫ U, H U ∂(mu : Measure Cfg)) * (∫ U, O U ∂(mu : Measure Cfg))| ≤
      (2*MO*MH*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))
local notation "Cluster" => p4Q2PZ37AZH_coordinate_clustering

theorem p4Q2PZ37AZH_dlr_clustering (beta : ℝ) (mu : ProbabilityMeasure Cfg)
    (hdlr : DLR beta mu) (hq : Q beta < 1) : Cluster beta mu := by
  intro F J d hsep O H hOc hHc MO MH hMO hMH hO hH hlocO hlocH
  exact p4Q2PZ37AZH_coordinate_covariance beta mu hdlr F J d hsep hq O H hOc hHc
    MO MH hMO hMH hO hH hlocO hlocH

theorem p4Q2PZ37AZH_limit_clustering (beta : ℝ) (hq : Q beta < 1)
    (mu : ProbabilityMeasure Cfg) (phi : ℕ → ℕ) (hmono : StrictMono phi)
    (hlim : Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu)) :
    DLR beta mu ∧ Cluster beta mu := by
  have h := p4Q2PZ37AYG_limit_cylinderDLR beta mu phi hmono hlim
  exact ⟨h,p4Q2PZ37AZH_dlr_clustering beta mu h hq⟩

theorem p4Q2PZ37AZH_clustered_limit_exists (beta : ℝ) (hq : Q beta < 1) :
    ∃ mu : ProbabilityMeasure Cfg, ∃ phi : ℕ → ℕ,
      StrictMono phi ∧ Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu) ∧
      DLR beta mu ∧ Cluster beta mu := by
  obtain ⟨mu,phi,hmono,hlim,hdlr⟩ := p4Q2PZ37AYG_cylinderDLR_exists beta
  exact ⟨mu,phi,hmono,hlim,hdlr,p4Q2PZ37AZH_dlr_clustering beta mu hdlr hq⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_refresh_conditional
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_dlr_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_dlr_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_centered_refresh_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_covariance_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_dlr_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_ball_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_coordinate_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_coordinate_clustering
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_dlr_clustering
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_limit_clustering
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZH_clustered_limit_exists
