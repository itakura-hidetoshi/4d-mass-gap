import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonL1PinskerMixingV5_PZ37BBD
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
local instance bbeProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Reach" => p4Q2PZ37AYV_reach
local notation "E" => p4Q2PZ37AZE_envelope

theorem p4Q2PZ37BBE_centered_test (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (v k : Cfg → ℝ) (hi : Integrable v mu) (hm : (∫ U, v U ∂mu) = 1)
    (hk : Integrable k mu) (m C : ℝ) (he : (∫ U, k U ∂mu) = m)
    (hb : ∀ U, |k U - m| ≤ C) :
    Integrable (fun U => v U * k U) mu ∧
    |(∫ U, v U * k U ∂mu) - m| ≤ C * (∫ U, |v U - 1| ∂mu) := by
  let w : Cfg → ℝ := fun U => (v U - 1) * (k U - m)
  have ha : Integrable (fun U => |v U - 1|) mu := (hi.sub (integrable_const 1)).abs
  have hwle : ∀ U, |w U| ≤ C * |v U - 1| := by
    intro U
    dsimp [w]
    rw [abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hb U) (abs_nonneg _)
  have hw : Integrable w mu := by
    apply (ha.const_mul C).mono'
    · exact (hi.sub (integrable_const 1)).aestronglyMeasurable.mul
        (hk.sub (integrable_const m)).aestronglyMeasurable
    · filter_upwards [] with U
      rw [Real.norm_eq_abs]
      exact hwle U
  have hid : (fun U => v U * k U) = (fun U => w U + v U * m + (k U - m)) := by
    funext U
    dsimp [w]
    ring
  rw [hid]
  refine ⟨(hw.add (hi.mul_const m)).add (hk.sub (integrable_const m)), ?_⟩
  have hz : (∫ U, k U - m ∂mu) = 0 := by
    rw [integral_sub hk (integrable_const m), he]
    simp
  have hleft : Integrable (fun U => w U + v U * m) mu := hw.add (hi.mul_const m)
  have hright : Integrable (fun U => k U - m) mu := hk.sub (integrable_const m)
  rw [integral_add hleft hright,
    integral_add hw (hi.mul_const m), integral_mul_const, hm, hz, one_mul,
    add_zero, add_sub_cancel_right]
  calc
    _ ≤ ∫ U, |w U| ∂mu := abs_integral_le_integral_abs
    _ ≤ ∫ U, C * |v U - 1| ∂mu :=
      integral_mono_ae hw.abs (ha.const_mul C) (Eventually.of_forall hwle)
    _ = _ := integral_const_mul _ _

theorem p4Q2PZ37BBE_block_mixing (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (hm : (∫ U, u U ∂Single beta S A) = 1)
    (hp : Integrable (fun U => Psi (u U)) (Single beta S A)) (t : NNReal)
    (D F : Finset IE) (hDS : D ⊆ S) (hFD : F ⊆ D) (hq : Q beta < 1)
    (O : Cfg → ℝ) (hOc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ U, |O U| ≤ M) (hlocO : Local F O) (d : IE → ℕ)
    (hreach : ∀ e ∈ F, ∀ k < d e, ¬ Reach D (E D) k e) :
    |(∫ U, T1 beta S A t u U * R beta D O U ∂Single beta S A) -
      (∫ U, O U ∂Single beta S A)| ≤
      ((2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta)) *
      (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
        Real.exp (-(7/40 : ℝ)*(t : ℝ))) := by
  have hm' := (p4Q2PZ37BAZ_semigroupL1_mass beta S A t u).trans hm
  have ht := p4Q2PZ37BBE_centered_test (Single beta S A)
    (fun U => T1 beta S A t u U) (R beta D O)
    (L1.integrable_coeFn _) hm' (p4Q2PZ37AZF_refresh_integrable beta D S A O hOc)
    _ ((2*M) * ∑ e ∈ F, (Q beta)^(d e) * Q beta / (1-Q beta))
    (p4Q2PZ37AZF_refresh_invariance beta D S hDS A O hOc)
    (fun U => p4Q2PZ37AZF_centered_refresh_bound beta D S F hDS hFD A U
      hq O hOc M hM hO hlocO d hreach)
  exact ht.2.trans (mul_le_mul_of_nonneg_left
    (p4Q2PZ37BBD_L1_decay beta S hS hb A u hu hm hp t)
    (p4Q2PZ37AZK_boundary_bound_nonneg beta M F d hq hM))

theorem p4Q2PZ37BBE_ball_mixing (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (hm : (∫ U, u U ∂Single beta S A) = 1)
    (hp : Integrable (fun U => Psi (u U)) (Single beta S A)) (t : NNReal)
    (F : Finset IE) (d : ℕ) (hD : Ball F d ⊆ S) (hq : Q beta < 1)
    (O : Cfg → ℝ) (hOc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ U, |O U| ≤ M) (hlocO : Local F O) :
    |(∫ U, T1 beta S A t u U * R beta (Ball F d) O U ∂Single beta S A) -
      (∫ U, O U ∂Single beta S A)| ≤
      ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
      (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
        Real.exp (-(7/40 : ℝ)*(t : ℝ))) := by
  have hF : F ⊆ Ball F d := p4Q2PZ37AZG_ball_mono F 0 d (Nat.zero_le d)
  apply le_trans (p4Q2PZ37BBE_block_mixing beta S hS hb A u hu hm hp t
    (Ball F d) F hD hF hq O hOc M hM hO hlocO (fun _ => d)
    (p4Q2PZ37AZG_ball_boundary_nonreach F d))
  rw [Finset.sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBE_centered_test
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBE_block_mixing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBE_ball_mixing
