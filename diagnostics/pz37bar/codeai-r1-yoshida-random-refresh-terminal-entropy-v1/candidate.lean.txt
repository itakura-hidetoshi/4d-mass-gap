import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonRandomRefreshPathEntropyMixingV5_PZ37BAQ
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Genuine Wilson random-refresh path terminal entropy convergence.
The AZJ variance identity and AZR coercivity control the actual BAQ path
observable; the BAB entropy bound transfers to continuous densities.
No physical mass gap, continuum limit, or measurable-density extension. -/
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
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Single" => p4Q2PZ37AYY_single
local notation "V" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) =>
  p4Q2PZ37AZJ_variance (Single beta S A))
local notation "H" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) =>
  p4Q2PZ37AZY_entropy (Single beta S A))
local notation "Dir" => p4Q2PZ37AZJ_dirichlet
local notation "Step" => (fun (beta : ℝ) (S : Finset IE) (F : (Cfg → ℝ) → ℝ)
    (g : Cfg → ℝ) => (Finset.card S:ℝ)⁻¹ * (∑ e ∈ S, F (R beta (Singleton.singleton e) g)))
local notation "Path" => (fun (beta : ℝ) (S : Finset IE) (n : ℕ) =>
  Nat.iterate (Step beta S) n)
local notation "r" => (fun (beta : ℝ) (S : Finset IE) =>
  1-(1-72*|beta|)/(Finset.card S:ℝ))
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance barProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAR_rate_bounds (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) : 0 ≤ r beta S ∧ r beta S < 1 := by
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hc : (1:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr hS : 0 < S.card)
  have hp : 0 < 1-72*|beta| := by linarith only [hb]
  have hl : 1-72*|beta| ≤ (S.card:ℝ) := by linarith only [hc,abs_nonneg beta]
  change 0 ≤ 1-(1-72*|beta|)/(S.card:ℝ) ∧ 1-(1-72*|beta|)/(S.card:ℝ) < 1
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by simpa only [one_mul] using hl)),
    sub_lt_self _ (div_pos hp hn)⟩

theorem p4Q2PZ37BAR_step_variance_balance (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (g : Cfg → ℝ) (hg : Continuous g) :
    V beta S A g - Step beta S (V beta S A) g = (S.card:ℝ)⁻¹ * Dir beta S A g := by
  let w := (S.card:ℝ)⁻¹
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hs : (∑ e ∈ S, (V beta S A g-V beta S A (R beta {e} g))) = Dir beta S A g := by
    unfold p4Q2PZ37AZJ_dirichlet
    apply Finset.sum_congr rfl
    intro e he
    have h := p4Q2PZ37AZJ_total_variance beta {e} S
      (Finset.singleton_subset_iff.mpr he) A g hg
    change p4Q2PZ37AZJ_variance (Single beta S A) g -
      p4Q2PZ37AZJ_variance (Single beta S A) (R beta {e} g) = _
    linarith only [h]
  rw [Finset.sum_sub_distrib] at hs
  have hc : (∑ _e ∈ S,V beta S A g) = (S.card:ℝ)*V beta S A g := by
    simp [nsmul_eq_mul]
  rw [hc] at hs
  have hw : w*((S.card:ℝ)*V beta S A g) = V beta S A g := by
    dsimp only [w]
    rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  change V beta S A g-w*(∑ e ∈ S,V beta S A (R beta {e} g)) = w*Dir beta S A g
  calc
    _ = w*((S.card:ℝ)*V beta S A g-(∑ e ∈ S,V beta S A (R beta {e} g))) := by
      rw [mul_sub,hw]
    _ = _ := by rw [hs]

theorem p4Q2PZ37BAR_step_variance_decay (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (g : Cfg → ℝ) (hg : Continuous g) :
    Step beta S (V beta S A) g ≤ r beta S * V beta S A g := by
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  let f : C(Cfg,ℝ) := ⟨g,hg⟩
  have hp := p4Q2PZ37AZR_volume_uniform_poincare beta S hS hb A
    (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f)
  rw [p4Q2PZ37AZQ_variance_agreement,p4Q2PZ37AZQ_dirichlet_agreement] at hp
  change (1-72*|beta|)*V beta S A g ≤ Dir beta S A g at hp
  have hs := p4Q2PZ37BAR_step_variance_balance beta S A hS g hg
  have hscaled := mul_le_mul_of_nonneg_left hp (inv_pos.mpr hn).le
  calc
    _ ≤ V beta S A g-(S.card:ℝ)⁻¹*((1-72*|beta|)*V beta S A g) := by
      linarith only [hs,hscaled]
    _ = _ := by
      change _ = (1-(1-72*|beta|)/(S.card:ℝ))*V beta S A g
      rw [div_eq_mul_inv]
      ring

theorem p4Q2PZ37BAR_path_variance_decay (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (n : ℕ)
    (g : Cfg → ℝ) (hg : Continuous g) :
    Path beta S n (V beta S A) g ≤ (r beta S)^n*V beta S A g := by
  let w := (S.card:ℝ)⁻¹
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hr := (p4Q2PZ37BAR_rate_bounds beta S hS hb).1
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have hs : Path beta S (n+1) (V beta S A) g =
        w*(∑ e ∈ S, Path beta S n (V beta S A) (R beta {e} g)) :=
      congrFun (Function.iterate_succ_apply' (Step beta S) n (V beta S A)) g
    rw [hs]
    calc
      _ ≤ w*(∑ e ∈ S,(r beta S)^n*V beta S A (R beta {e} g)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hn).le
        apply Finset.sum_le_sum
        intro e _
        exact ih (R beta {e} g) (p4Q2PZ37AZF_refresh_cont beta {e} g hg)
      _ = (r beta S)^n*Step beta S (V beta S A) g := by
        rw [← Finset.mul_sum]
        change w*((r beta S)^n*(∑ e ∈ S,V beta S A (R beta {e} g))) =
          (r beta S)^n*(w*(∑ e ∈ S,V beta S A (R beta {e} g)))
        ring
      _ ≤ (r beta S)^n*(r beta S*V beta S A g) :=
        mul_le_mul_of_nonneg_left (p4Q2PZ37BAR_step_variance_decay beta S A hS hb g hg)
          (pow_nonneg hr n)
      _ = _ := by rw [pow_succ,mul_assoc]

theorem p4Q2PZ37BAR_entropy_variance (beta : ℝ) (S : Finset IE) (A : Cfg)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) : 0 ≤ H beta S A g ∧ H beta S A g ≤ (a⁻¹/2)*V beta S A g := by
  let mu := Single beta S A
  let f : C(Cfg,ℝ) := ⟨g,hg⟩
  let u := ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f
  have hu : (u : Cfg → ℝ) =ᵐ[mu] g :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) f
  have hi : (∫ U, u U ∂mu) = ∫ U, g U ∂mu := integral_congr_ae hu
  have hphi : (∫ U, p4Q2PZ37AZY_phi (u U) ∂mu) =
      ∫ U, p4Q2PZ37AZY_phi (g U) ∂mu := by
    apply integral_congr_ae
    filter_upwards [hu] with U hU
    rw [hU]
  have hlow : ∀ᵐ U ∂mu, a ≤ u U := by
    filter_upwards [hu] with U hU
    rw [hU]
    exact hlo U
  have he : p4Q2PZ37AZY_entropy mu (fun U => u U) = H beta S A g := by
    change (∫ U, p4Q2PZ37AZY_phi (u U) ∂mu) - p4Q2PZ37AZY_phi (∫ U,u U ∂mu) =
      (∫ U, p4Q2PZ37AZY_phi (g U) ∂mu) - p4Q2PZ37AZY_phi (∫ U,g U ∂mu)
    rw [hi,hphi]
  have hc : ‖p4Q2PZ37BAB_center beta S A u‖^2 = V beta S A g := by
    rw [p4Q2PZ37BAB_center_square,p4Q2PZ37BAB_mean_integral]
    change (∫ U, (u U-(∫ W,u W ∂mu))^2 ∂mu) = V beta S A g
    rw [hi]
    calc
      _ = ∫ U, (g U-(∫ W,g W ∂mu))^2 ∂mu := by
        apply integral_congr_ae
        filter_upwards [hu] with U hU
        rw [hU]
      _ = _ := (p4Q2PZ37AZJ_blockVariance_centered beta S g hg A).symm
  have hb := p4Q2PZ37BAB_entropy_bounds beta S A u a ha hlow
  rw [he,hc] at hb
  exact hb.2

theorem p4Q2PZ37BAR_path_entropy_compare (beta : ℝ) (S : Finset IE) (A : Cfg)
    (n : ℕ) (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) :
    0 ≤ Path beta S n (H beta S A) g ∧
      Path beta S n (H beta S A) g ≤ (a⁻¹/2)*Path beta S n (V beta S A) g := by
  let w := (S.card:ℝ)⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
  induction n generalizing g with
  | zero =>
    simpa only [Function.iterate_zero_apply] using p4Q2PZ37BAR_entropy_variance beta S A g hg a ha hlo
  | succ n ih =>
    have hE : Path beta S (n+1) (H beta S A) g =
        w*(∑ e ∈ S,Path beta S n (H beta S A) (R beta {e} g)) :=
      congrFun (Function.iterate_succ_apply' (Step beta S) n (H beta S A)) g
    have hV : Path beta S (n+1) (V beta S A) g =
        w*(∑ e ∈ S,Path beta S n (V beta S A) (R beta {e} g)) :=
      congrFun (Function.iterate_succ_apply' (Step beta S) n (V beta S A)) g
    rw [hE,hV]
    constructor
    · exact mul_nonneg hw (Finset.sum_nonneg (fun e _ =>
        (ih (R beta {e} g) (p4Q2PZ37AZF_refresh_cont beta {e} g hg)
          (p4Q2PZ37AZY_refresh_lower beta {e} g hg a hlo)).1))
    · calc
        _ ≤ w*(∑ e ∈ S,(a⁻¹/2)*Path beta S n (V beta S A) (R beta {e} g)) := by
          apply mul_le_mul_of_nonneg_left _ hw
          apply Finset.sum_le_sum
          intro e _
          exact (ih (R beta {e} g) (p4Q2PZ37AZF_refresh_cont beta {e} g hg)
            (p4Q2PZ37AZY_refresh_lower beta {e} g hg a hlo)).2
        _ = _ := by rw [← Finset.mul_sum]; ring

theorem p4Q2PZ37BAR_path_entropy_decay (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (n : ℕ) (g : Cfg → ℝ)
    (hg : Continuous g) (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    0 ≤ Path beta S n (H beta S A) g ∧
      Path beta S n (H beta S A) g ≤ (a⁻¹/2)*((r beta S)^n*V beta S A g) := by
  have he := p4Q2PZ37BAR_path_entropy_compare beta S A n g hg a ha hlo
  have hv := p4Q2PZ37BAR_path_variance_decay beta S A hS hb n g hg
  exact ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_left hv (by positivity))⟩

theorem p4Q2PZ37BAR_path_entropy_tendsto (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (g : Cfg → ℝ)
    (hg : Continuous g) (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    Tendsto (fun n : ℕ => Path beta S n (H beta S A) g) atTop (𝓝 0) := by
  have hr := p4Q2PZ37BAR_rate_bounds beta S hS hb
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2
  have hlim : Tendsto (fun n : ℕ => (a⁻¹/2)*((r beta S)^n*V beta S A g)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      (tendsto_const_nhds (x := (a⁻¹/2:ℝ))).mul (hp.mul_const (V beta S A g))
  apply squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall (fun n => (p4Q2PZ37BAR_path_entropy_decay beta S A hS hb n g hg a ha hlo).1)
  · exact Eventually.of_forall (fun n => (p4Q2PZ37BAR_path_entropy_decay beta S A hS hb n g hg a ha hlo).2)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAR_rate_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAR_step_variance_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAR_step_variance_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAR_path_variance_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAR_entropy_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAR_path_entropy_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAR_path_entropy_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAR_path_entropy_tendsto
