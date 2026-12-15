import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonL1FiniteEntropyMixingV5_PZ37BBC
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonYoshidaPinskerEntropyCovarianceV5_PZ37AZL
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
local instance bbdProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BBD_normalized_pinsker (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (v : L mu) (hv : 0 ≤ v) (hm : (∫ U, v U ∂mu) = 1)
    (hp : Integrable (fun U => Psi (v U)) mu) :
    (∫ U, |v U - 1| ∂mu) ≤ Real.sqrt (2 * Ent mu (fun U => v U)) := by
  have hi : Integrable (fun U => v U) mu := L1.integrable_coeFn v
  have he := p4Q2PZ37BBC_entropy_corrected mu (fun U => v U) hi hp
  have hz : Psi 1 = 0 := by norm_num
  rw [hm, hz, sub_zero] at he
  rw [he]
  have hk : (fun U => klFun (v U)) = (fun U => Psi (v U)) := by
    funext U
    unfold klFun
    ring
  have hki : Integrable (fun U => klFun (v U)) mu := by
    rw [hk]
    exact hp
  have hpin := p4Q2PZ37AZL_density_pinsker mu (fun U => v U) hi hki
    ((Lp.coeFn_nonneg v).2 hv) hm
  rw [hk] at hpin
  exact hpin

theorem p4Q2PZ37BBD_half_rate (t h : ℝ) :
    Real.sqrt (2 * (Real.exp (-(7/20 : ℝ)*t) * h)) =
      Real.sqrt (2*h) * Real.exp (-(7/40 : ℝ)*t) := by
  have e : Real.exp (-(7/20 : ℝ)*t) = Real.exp (-(7/40 : ℝ)*t)^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [e, mul_left_comm, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.exp_pos _).le, mul_comm]

theorem p4Q2PZ37BBD_L1_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (hm : (∫ U, u U ∂Single beta S A) = 1)
    (hp : Integrable (fun U => Psi (u U)) (Single beta S A)) (t : NNReal) :
    (∫ U, |T1 beta S A t u U - 1| ∂Single beta S A) ≤
      Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
        Real.exp (-(7/40 : ℝ)*(t : ℝ)) := by
  obtain ⟨hi, hd⟩ := p4Q2PZ37BBC_initial_decay beta S hS hb A u hu hp t
  have hn := p4Q2PZ37BAZ_semigroupL1_nonnegative beta S A t u hu
  have hmass := (p4Q2PZ37BAZ_semigroupL1_mass beta S A t u).trans hm
  rw [← p4Q2PZ37BBD_half_rate]
  exact (p4Q2PZ37BBD_normalized_pinsker _ _ hn hmass hi).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (by norm_num)))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBD_normalized_pinsker
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBD_half_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBD_L1_decay
