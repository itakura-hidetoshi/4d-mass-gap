import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonUniformSupportDistanceCovarianceV5_PZ37BBQ
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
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
local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bbsProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate


theorem p4Q2PZ37BBS_compare (beta : ℝ) (hb : |beta| ≤ 1/6912) (F : Finset IE)
    (O : Cfg → ℝ) (hc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (ho : ∀ U, |O U| ≤ M) (hl : Local F O)
    (S T : Finset IE) (A B : Cfg) (d : ℕ)
    (hs : Ball F d ⊆ S) (ht : Ball F d ⊆ T) :
    |(∫ U, O U ∂Single beta S A) - (∫ U, O U ∂Single beta T B)| ≤
      2*M*(F.card : ℝ)*((Q beta)^d * Q beta / (1-Q beta)) := by
  let D := Ball F d
  let mu := Single beta S A
  let m := ∫ U, O U ∂Single beta T B
  let C := 2*M*(F.card : ℝ)*((Q beta)^d * Q beta / (1-Q beta))
  have hq : Q beta < 1 := by unfold p4Q2PZ37AYV_rate; linarith only [hb]
  have hF : F ⊆ D := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  have hi : Integrable (R beta D O) mu := p4Q2PZ37AZF_refresh_integrable beta D S A O hc
  have he : (∫ U, R beta D O U - m ∂mu) = (∫ U, O U ∂mu) - m := by
    rw [integral_sub hi (integrable_const m),
      p4Q2PZ37AZF_refresh_invariance beta D S hs A O hc]
    simp only [integral_const,probReal_univ,one_smul]
    rfl
  change |(∫ U, O U ∂mu) - m| ≤ C
  rw [← he,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ _ : Cfg, C ∂mu := by
      apply norm_integral_le_of_norm_le (integrable_const C)
      filter_upwards [] with U
      rw [Real.norm_eq_abs]
      refine le_trans (p4Q2PZ37AZF_centered_refresh_bound beta D T F ht hF B U hq
        O hc M hM ho hl (fun _ => d) (p4Q2PZ37AZG_ball_boundary_nonreach F d)) ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      unfold C
      exact le_of_eq (by ring)
    _ = C := by simp

theorem p4Q2PZ37BBS_vanish (beta : ℝ) (hb : |beta| ≤ 1/6912) (F : Finset IE) (M : ℝ) :
    Tendsto (fun d : ℕ => 2*M*(F.card : ℝ)*((Q beta)^d * Q beta / (1-Q beta)))
      atTop (𝓝 0) := by
  have hq : Q beta < 1 := by unfold p4Q2PZ37AYV_rate; linarith only [hb]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (p4Q2PZ37AYV_rate_nonneg beta) hq
  simpa using (((ht.mul_const (Q beta)).div_const (1-Q beta)).const_mul (2*M*(F.card : ℝ)))

theorem p4Q2PZ37BBS_cauchy (beta : ℝ) (hb : |beta| ≤ 1/6912) (F : Finset IE)
    (O : Cfg → ℝ) (hc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (ho : ∀ U, |O U| ≤ M) (hl : Local F O)
    (S : ℕ → Finset IE) (A : ℕ → Cfg)
    (hs : ∀ d : ℕ, ∀ᶠ n in atTop, Ball F d ⊆ S n) :
    CauchySeq (fun n => ∫ U, O U ∂Single beta (S n) (A n)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := ((p4Q2PZ37BBS_vanish beta hb F M).eventually (gt_mem_nhds hε)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs d)
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (p4Q2PZ37BBS_compare beta hb F O hc M hM ho hl
    (S i) (S j) (A i) (A j) d (hN i hi) (hN j hj)) hd

theorem p4Q2PZ37BBS_uniform (beta : ℝ) (hb : |beta| ≤ 1/6912) (F : Finset IE)
    (O : Cfg → ℝ) (hc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (ho : ∀ U, |O U| ≤ M) (hl : Local F O) :
    ∃ x : ℝ, ∀ (S : Finset IE) (A : Cfg) (d : ℕ), Ball F d ⊆ S →
      |(∫ U, O U ∂Single beta S A) - x| ≤
        2*M*(F.card : ℝ)*((Q beta)^d * Q beta / (1-Q beta)) := by
  have hs : ∀ d : ℕ, ∀ᶠ n in atTop, Ball F d ⊆ Ball F n :=
    fun d => (eventually_ge_atTop d).mono fun n hn => p4Q2PZ37AZG_ball_mono F d n hn
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
    (p4Q2PZ37BBS_cauchy beta hb F O hc M hM ho hl (Ball F) (fun _ => 1) hs)
  refine ⟨x,?_⟩
  intro S A d hd
  have ht : Tendsto (fun _ : ℕ => ∫ U, O U ∂Single beta S A) atTop
      (𝓝 (∫ U, O U ∂Single beta S A)) := tendsto_const_nhds
  apply le_of_tendsto (ht.sub hx).abs
  filter_upwards [hs d] with n hn
  exact p4Q2PZ37BBS_compare beta hb F O hc M hM ho hl S (Ball F n) A 1 d hd hn

theorem p4Q2PZ37BBS_limit (beta : ℝ) (hb : |beta| ≤ 1/6912) (F : Finset IE)
    (O : Cfg → ℝ) (hc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (ho : ∀ U, |O U| ≤ M) (hl : Local F O) :
    ∃ x : ℝ, ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ d : ℕ, ∀ᶠ n in atTop, Ball F d ⊆ S n) →
      Tendsto (fun n => ∫ U, O U ∂Single beta (S n) (A n)) atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := p4Q2PZ37BBS_uniform beta hb F O hc M hM ho hl
  refine ⟨x,?_⟩
  intro S A hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd⟩ := ((p4Q2PZ37BBS_vanish beta hb F M).eventually (gt_mem_nhds hε)).exists
  filter_upwards [hs d] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hx (S n) (A n) d hn) hd

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBS_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBS_vanish
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBS_cauchy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBS_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBS_limit
