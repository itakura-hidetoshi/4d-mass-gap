import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonHeatBathYoshidaBlockMixingV5_PZ37BBE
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
local instance bbfProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Reach" => p4Q2PZ37AYV_reach
local notation "E" => p4Q2PZ37AZE_envelope

theorem p4Q2PZ37BBF_pair_error (mu : Measure Cfg)
    (v H k : Cfg → ℝ) (hv : Integrable v mu) (hh : Integrable H mu)
    (hk : Continuous k) (M : ℝ) (hb : ∀ U, |k U| ≤ M) :
    |(∫ U, v U * k U ∂mu) - (∫ U, H U * k U ∂mu)| ≤
      M * (∫ U, |v U - H U| ∂mu) := by
  have hp : ∀ f : Cfg → ℝ, Integrable f mu → Integrable (fun U => f U * k U) mu := by
    intro f hf
    apply (hf.abs.const_mul M).mono'
    · exact hf.aestronglyMeasurable.mul hk.aestronglyMeasurable
    · filter_upwards [] with U
      change ‖f U * k U‖ ≤ M * |f U|
      rw [Real.norm_eq_abs, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb U) (abs_nonneg _)
  have ha : Integrable (fun U => |v U - H U|) mu := (hv.sub hh).abs
  rw [← integral_sub (hp v hv) (hp H hh)]
  calc
    _ ≤ ∫ U, |v U * k U - H U * k U| ∂mu := abs_integral_le_integral_abs
    _ ≤ ∫ U, M * |v U - H U| ∂mu := by
      apply integral_mono_ae ((hp v hv).sub (hp H hh)).abs (ha.const_mul M)
      filter_upwards [] with U
      change |v U * k U - H U * k U| ≤ M * |v U - H U|
      rw [← sub_mul, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hb U) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

theorem p4Q2PZ37BBF_exterior_residual (beta : ℝ) (D S J : Finset IE)
    (hDS : D ⊆ S) (hDJ : Disjoint D J) (A : Cfg)
    (v : Cfg → ℝ) (hv : Integrable v (Single beta S A))
    (O H : Cfg → ℝ) (hOc : Continuous O) (hH : Continuous H)
    (hloc : Local J H) (M : ℝ) (hO : ∀ U, |O U| ≤ M) :
    |(∫ U, v U * O U ∂Single beta S A) -
      (∫ U, v U * R beta D O U ∂Single beta S A)| ≤
      2*M * (∫ U, |v U - H U| ∂Single beta S A) := by
  let mu := Single beta S A
  have hh : Integrable H mu :=
    hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : ∀ U, |R beta D O U| ≤ M := by
    intro U
    have hi : Integrable O (Single beta D U) :=
      hOc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ V, |O V| ∂Single beta D U := abs_integral_le_integral_abs
      _ ≤ ∫ _V, M ∂Single beta D U :=
        integral_mono_ae hi.abs (integrable_const M) (Eventually.of_forall hO)
      _ = M := by simp
  have he := p4Q2PZ37AZF_refresh_invariance beta D S hDS A
    (fun V => H V * O V) (hH.mul hOc)
  have eq : R beta D (fun V => H V * O V) = (fun U => H U * R beta D O U) :=
    funext (fun U => p4Q2PZ37AZF_refresh_product beta D J hDJ O H hOc hH hloc U)
  rw [eq] at he
  have h1 := p4Q2PZ37BBF_pair_error mu v H O hv hh hOc M hO
  have h2 := p4Q2PZ37BBF_pair_error mu v H (R beta D O) hv hh
    (p4Q2PZ37AZF_refresh_cont beta D O hOc) M hr
  unfold mu at h1 h2
  rw [he, abs_sub_comm] at h2
  exact (abs_sub_le _ (∫ U, H U * O U ∂Single beta S A) _).trans
    ((add_le_add h1 h2).trans (le_of_eq (by ring)))

theorem p4Q2PZ37BBF_unrefreshed_ball (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (hm : (∫ U, u U ∂Single beta S A) = 1)
    (hp : Integrable (fun U => Psi (u U)) (Single beta S A)) (t : NNReal)
    (F : Finset IE) (d : ℕ) (hD : Ball F d ⊆ S) (hq : Q beta < 1)
    (O : Cfg → ℝ) (hOc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ U, |O U| ≤ M) (hlocO : Local F O)
    (J : Finset IE) (hJ : Disjoint (Ball F d) J)
    (H : Cfg → ℝ) (hH : Continuous H) (hloc : Local J H) :
    |(∫ U, T1 beta S A t u U * O U ∂Single beta S A) -
      (∫ U, O U ∂Single beta S A)| ≤
    min (M * (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
        Real.exp (-(7/40 : ℝ)*(t : ℝ))))
      (2*M * (∫ U, |T1 beta S A t u U - H U| ∂Single beta S A) +
       ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
         Real.exp (-(7/40 : ℝ)*(t : ℝ)))) := by
  have hv : Integrable (fun U => T1 beta S A t u U) (Single beta S A) :=
    L1.integrable_coeFn _
  apply le_min
  · have ht := p4Q2PZ37BBF_pair_error (Single beta S A) (fun U => T1 beta S A t u U)
      (fun _ => 1) O hv (integrable_const 1) hOc M hO
    simp only [one_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BBD_L1_decay beta S hS hb A u hu hm hp t) hM)
  · have hr := p4Q2PZ37BBF_exterior_residual beta (Ball F d) S J hD hJ A
      (fun U => T1 beta S A t u U) hv O H hOc hH hloc M hO
    have hb' := p4Q2PZ37BBE_ball_mixing beta S hS hb A u hu hm hp t F d hD hq
      O hOc M hM hO hlocO
    exact (abs_sub_le _ (∫ U, T1 beta S A t u U * R beta (Ball F d) O U
      ∂Single beta S A) _).trans (add_le_add hr hb')

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBF_pair_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBF_exterior_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBF_unrefreshed_ball
