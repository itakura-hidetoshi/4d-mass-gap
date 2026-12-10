import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFiniteSupportObservableComparisonV5_PZ37AZE
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Genuine finite-volume Wilson covariance from the certified finite refresh
invariance and boundary-independent observable comparison. -/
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
local notation "Local" => p4Q2PZ37AZE_local
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Law" => p4Q2PZ37AYT_law
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Reach" => p4Q2PZ37AYV_reach
local notation "E" => p4Q2PZ37AZE_envelope
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AZF_refresh (beta : ℝ) (D : Finset IE) (O : Cfg → ℝ) (U : Cfg) : ℝ :=
  ∫ V, O V ∂Single beta D U
local notation "R" => p4Q2PZ37AZF_refresh

theorem p4Q2PZ37AZF_refresh_cont (beta : ℝ) (D : Finset IE) (O : Cfg → ℝ)
    (hO : Continuous O) : Continuous (R beta D O) := by
  have he : R beta D O = p4Q2PZ37AYF_conditional beta D O :=
    funext (fun U => p4Q2PZ37AYY_single_expectation beta D U O hO)
  rw [he]
  exact p4Q2PZ37AYF_conditional_cont beta D O hO

theorem p4Q2PZ37AZF_refresh_integrable (beta : ℝ) (D S : Finset IE) (A : Cfg)
    (O : Cfg → ℝ) (hO : Continuous O) :
    Integrable (R beta D O) (Single beta S A) := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  exact (p4Q2PZ37AZF_refresh_cont beta D O hO).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37AZF_exterior_local_patch (D J : Finset IE) (hDJ : Disjoint D J)
    (H : Cfg → ℝ) (hH : Local J H) (A : Cfg) (x : D → G) :
    H (Patch D A x) = H A := by
  apply hH
  intro e he
  have hn : e ∉ D := fun hd => Finset.disjoint_left.mp hDJ hd he
  simp only [p4Q2PZ37AYF_patch,dif_neg hn]

theorem p4Q2PZ37AZF_refresh_product (beta : ℝ) (D J : Finset IE) (hDJ : Disjoint D J)
    (O H : Cfg → ℝ) (hO : Continuous O) (hH : Continuous H)
    (hloc : Local J H) (A : Cfg) :
    R beta D (fun V => H V * O V) A = H A * R beta D O A := by
  have hp : Continuous (Patch D A) := by
    have hm : Continuous (fun x : D → G => (A,x)) := continuous_const.prodMk continuous_id
    exact (p4Q2PZ37AYF_patch_cont D).comp hm
  unfold p4Q2PZ37AZF_refresh p4Q2PZ37AYY_single
  have hprod : Continuous (fun V : Cfg => H V * O V) := hH.mul hO
  have hmap : (∫ V, (fun U : Cfg => H U * O U) V ∂Measure.map (Patch D A) (Law beta D A)) =
      ∫ x, (fun U : Cfg => H U * O U) (Patch D A x) ∂Law beta D A :=
    integral_map_of_stronglyMeasurable hp.measurable hprod.stronglyMeasurable
  rw [hmap, integral_map_of_stronglyMeasurable hp.measurable hO.stronglyMeasurable]
  calc
    _ = ∫ x, H A * O (Patch D A x) ∂Law beta D A := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [p4Q2PZ37AZF_exterior_local_patch D J hDJ H hloc A x]
    _ = _ := integral_const_mul _ _

theorem p4Q2PZ37AZF_refresh_invariance (beta : ℝ) (D S : Finset IE) (hDS : D ⊆ S)
    (A : Cfg) (O : Cfg → ℝ) (hO : Continuous O) :
    (∫ U, R beta D O U ∂Single beta S A) = ∫ U, O U ∂Single beta S A := by
  exact p4Q2PZ37AYY_finite_observable_invariance beta D S hDS A O hO

theorem p4Q2PZ37AZF_refresh_oscillation (beta : ℝ) (D F : Finset IE)
    (hq : Q beta < 1) (hFD : F ⊆ D) (O : Cfg → ℝ) (hcont : Continuous O)
    (M : ℝ) (hM : 0 ≤ M) (hO : ∀ U, |O U| ≤ M) (hloc : Local F O)
    (d : IE → ℕ) (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e) (U V : Cfg) :
    |R beta D O U - R beta D O V| ≤
      (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta) := by
  exact p4Q2PZ37AZE_uniform_observable_comparison beta D F hq hFD O hcont M hM hO hloc d hr U V

theorem p4Q2PZ37AZF_centered_refresh_bound (beta : ℝ) (D S F : Finset IE)
    (hDS : D ⊆ S) (hFD : F ⊆ D) (A U : Cfg) (hq : Q beta < 1)
    (O : Cfg → ℝ) (hcont : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ V, |O V| ≤ M) (hloc : Local F O) (d : IE → ℕ)
    (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e) :
    |R beta D O U - (∫ V, O V ∂Single beta S A)| ≤
      (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta) := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  let L := (2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)
  have hi : Integrable (R beta D O) mu :=
    p4Q2PZ37AZF_refresh_integrable beta D S A O hcont
  have hc : Integrable (fun _ : Cfg => R beta D O U) mu := integrable_const _
  have he : (∫ V, R beta D O U - R beta D O V ∂mu) =
      R beta D O U - (∫ V, O V ∂mu) := by
    rw [integral_sub hc hi, p4Q2PZ37AZF_refresh_invariance beta D S hDS A O hcont]
    simp
    rfl
  change |R beta D O U - (∫ V, O V ∂mu)| ≤ L
  rw [← he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ : Cfg, L ∂mu := by
      apply norm_integral_le_of_norm_le (integrable_const L)
      filter_upwards [] with V
      rw [Real.norm_eq_abs]
      exact p4Q2PZ37AZF_refresh_oscillation beta D F hq hFD O hcont M hM hO hloc d hr U V
    _ = L := by simp

theorem p4Q2PZ37AZF_covariance_identity (beta : ℝ) (D S J : Finset IE)
    (hDS : D ⊆ S) (hDJ : Disjoint D J) (A : Cfg) (O H : Cfg → ℝ)
    (hO : Continuous O) (hH : Continuous H) (hloc : Local J H) :
    (∫ U, H U * O U ∂Single beta S A) -
      (∫ U, H U ∂Single beta S A) * (∫ U, O U ∂Single beta S A) =
      ∫ U, H U * (R beta D O U - (∫ V, O V ∂Single beta S A)) ∂Single beta S A := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  let m := ∫ V, O V ∂mu
  have hp := p4Q2PZ37AZF_refresh_invariance beta D S hDS A (fun V => H V * O V) (hH.mul hO)
  have he : R beta D (fun V => H V * O V) = (fun U => H U * R beta D O U) :=
    funext (fun U => p4Q2PZ37AZF_refresh_product beta D J hDJ O H hO hH hloc U)
  rw [he] at hp
  have hi : Integrable (fun U => H U * R beta D O U) mu :=
    (hH.mul (p4Q2PZ37AZF_refresh_cont beta D O hO)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => H U * m) mu :=
    (hH.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ U, H U * O U ∂mu) - (∫ U, H U ∂mu) * m =
    ∫ U, H U * (R beta D O U - m) ∂mu
  calc
    _ = (∫ U, H U * R beta D O U ∂mu) - ∫ U, H U * m ∂mu := by
      rw [hp,integral_mul_const]
    _ = _ := by
      rw [← integral_sub hi hj]
      apply integral_congr_ae
      filter_upwards [] with U
      ring

theorem p4Q2PZ37AZF_genuine_covariance_decay (beta : ℝ) (D S F J : Finset IE)
    (hDS : D ⊆ S) (hFD : F ⊆ D) (hDJ : Disjoint D J) (A : Cfg)
    (hq : Q beta < 1) (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (MO MH : ℝ) (hMO : 0 ≤ MO) (hMH : 0 ≤ MH)
    (hO : ∀ U, |O U| ≤ MO) (hH : ∀ U, |H U| ≤ MH)
    (hlocO : Local F O) (hlocH : Local J H) (d : IE → ℕ)
    (hr : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e) :
    |(∫ U, H U * O U ∂Single beta S A) -
      (∫ U, H U ∂Single beta S A) * (∫ U, O U ∂Single beta S A)| ≤
      MH * ((2*MO) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)) := by
  rw [p4Q2PZ37AZF_covariance_identity beta D S J hDS hDJ A O H hOc hHc hlocH,
    ← Real.norm_eq_abs]
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  let L := (2*MO) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)
  change ‖∫ U, H U * (R beta D O U - (∫ V, O V ∂mu)) ∂mu‖ ≤ MH * L
  calc
    _ ≤ ∫ _ : Cfg, MH * L ∂mu := by
      apply norm_integral_le_of_norm_le (integrable_const (MH*L))
      filter_upwards [] with U
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hH U)
        (p4Q2PZ37AZF_centered_refresh_bound beta D S F hDS hFD A U hq O hOc MO hMO hO hlocO d hr)
        (abs_nonneg _) hMH
    _ = _ := by simp

theorem p4Q2PZ37AZF_uniform_distance_covariance (beta : ℝ) (D S F J : Finset IE)
    (hDS : D ⊆ S) (hFD : F ⊆ D) (hDJ : Disjoint D J) (A : Cfg)
    (hq : Q beta < 1) (O H : Cfg → ℝ) (hOc : Continuous O) (hHc : Continuous H)
    (MO MH : ℝ) (hMO : 0 ≤ MO) (hMH : 0 ≤ MH)
    (hO : ∀ U, |O U| ≤ MO) (hH : ∀ U, |H U| ≤ MH)
    (hlocO : Local F O) (hlocH : Local J H) (d : ℕ)
    (hr : ∀ e ∈ F, ∀ k < d, ¬ Reach D (E D) k e) :
    |(∫ U, H U * O U ∂Single beta S A) -
      (∫ U, H U ∂Single beta S A) * (∫ U, O U ∂Single beta S A)| ≤
      (2*MO*MH*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta)) := by
  calc
    _ ≤ MH * ((2*MO) * ∑ e ∈ F, (Q beta)^d * Q beta / (1-Q beta)) :=
      p4Q2PZ37AZF_genuine_covariance_decay beta D S F J hDS hFD hDJ A hq O H hOc hHc
        MO MH hMO hMH hO hH hlocO hlocH (fun _ => d) hr
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_refresh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_refresh_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_refresh_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_exterior_local_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_refresh_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_refresh_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_refresh_oscillation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_centered_refresh_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_covariance_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_genuine_covariance_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZF_uniform_distance_covariance
