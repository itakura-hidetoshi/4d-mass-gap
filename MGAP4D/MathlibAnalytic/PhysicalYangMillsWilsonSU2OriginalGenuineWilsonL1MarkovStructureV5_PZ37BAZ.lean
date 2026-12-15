import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonL1DenseExtensionV5_PZ37BAY
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Topology.DenseEmbedding
import Mathlib.Tactic

/-! Conditional BAZ research draft. The first import is a proposed future BAY
module name, not a present canonical module. Bind the actual published BAY
source and confirm all prerequisite statements before evaluation.
The extension is positive by mass preservation and contraction, not an
additional positivity hypothesis. No entropy or continuum assertion. -/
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
local notation "Single" => p4Q2PZ37AYY_single
local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "T" => p4Q2PZ37BAA_semigroup
local notation "E" => p4Q2PZ37BAY_inclusion
local notation "T1" => p4Q2PZ37BAY_semigroupL1
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bazProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAZ_inclusion_norm (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (u : H mu) : ‖E mu u‖ ≤ ‖u‖ := by
  rw [p4Q2PZ37BAY_inclusion_apply]
  change (eLpNorm (p4Q2PZ37BAX_toL1 mu u) 1 mu).toReal ≤ (eLpNorm u 2 mu).toReal
  rw [eLpNorm_congr_ae (p4Q2PZ37BAY_toL1_ae mu u)]
  exact ENNReal.toReal_mono (Lp.memLp u).2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (Lp.aestronglyMeasurable u))

theorem p4Q2PZ37BAZ_inclusion_integral (mu : Measure Cfg) [IsFiniteMeasure mu]
    (u : H mu) :
    (∫ U, E mu u U ∂mu) = ∫ U, u U ∂mu := by
  rw [p4Q2PZ37BAY_inclusion_apply]
  exact integral_congr_ae (p4Q2PZ37BAY_toL1_ae mu u)

theorem p4Q2PZ37BAZ_semigroupL1_mass (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : NNReal) (u : L (Single beta S A)) :
    (∫ U, T1 beta S A t u U ∂Single beta S A) =
      ∫ U, u U ∂Single beta S A := by
  let mu := Single beta S A
  let I : L mu → ℝ := fun v => ∫ U, v U ∂mu
  have hI : Continuous I := continuous_integral
  change I (T1 beta S A t u) = I u
  refine (p4Q2PZ37BAY_inclusion_dense mu).induction_on u
    (isClosed_eq (hI.comp (T1 beta S A t).continuous) hI) ?_
  intro v
  rw [p4Q2PZ37BAY_semigroupL1_agrees]
  change (∫ U, E mu (T beta S A (t : ℝ) v) U ∂mu) =
    ∫ U, E mu v U ∂mu
  rw [p4Q2PZ37BAZ_inclusion_integral, p4Q2PZ37BAZ_inclusion_integral,
    ← p4Q2PZ37BAB_mean_integral beta S A (T beta S A (t : ℝ) v),
    ← p4Q2PZ37BAB_mean_integral beta S A v]
  exact p4Q2PZ37BAB_mean_mass beta S A (t : ℝ) v

theorem p4Q2PZ37BAZ_semigroupL1_nonnegative (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : NNReal) (u : L (Single beta S A)) (hu : 0 ≤ u) :
    0 ≤ T1 beta S A t u := by
  let mu := Single beta S A
  let v := T1 beta S A t u
  have hnn : 0 ≤ᵐ[mu] u := (Lp.coeFn_nonneg u).2 hu
  have huNorm : ‖u‖ = ∫ U, u U ∂mu := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [hnn] with U hU
    exact Real.norm_of_nonneg hU
  have hm : (∫ U, v U ∂mu) = ∫ U, u U ∂mu :=
    p4Q2PZ37BAZ_semigroupL1_mass beta S A t u
  have hi : Integrable (fun U => v U) mu := L1.integrable_coeFn v
  have hle : (fun U => v U) ≤ᵐ[mu] (fun U => ‖v U‖) :=
    Eventually.of_forall fun U => by
      change v U ≤ ‖v U‖
      rw [Real.norm_eq_abs]
      exact le_abs_self _
  have hforward := integral_mono_ae hi hi.norm hle
  have hback : (∫ U, ‖v U‖ ∂mu) ≤ ∫ U, v U ∂mu := by
    rw [← L1.norm_eq_integral_norm v, hm, ← huNorm]
    exact p4Q2PZ37BAY_semigroupL1_contract beta S A t u
  have he := (integral_eq_iff_of_ae_le hi hi.norm hle).mp
    (le_antisymm hforward hback)
  apply (Lp.coeFn_nonneg v).1
  filter_upwards [he] with U hU
  calc
    0 ≤ ‖v U‖ := norm_nonneg _
    _ = v U := hU.symm

theorem p4Q2PZ37BAZ_semigroupL1_order (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : NNReal) (u v : L (Single beta S A)) (h : u ≤ v) :
    T1 beta S A t u ≤ T1 beta S A t v := by
  have hn := p4Q2PZ37BAZ_semigroupL1_nonnegative beta S A t (v-u)
    (sub_nonneg.mpr h)
  rw [map_sub] at hn
  exact sub_nonneg.mp hn

theorem p4Q2PZ37BAZ_semigroupL1_zero (beta : ℝ) (S : Finset IE) (A : Cfg) :
    T1 beta S A 0 = 1 := by
  apply p4Q2PZ37BAY_semigroupL1_unique
  intro u
  simp only [ContinuousLinearMap.one_apply, NNReal.coe_zero,
    p4Q2PZ37BAA_semigroup_zero]

theorem p4Q2PZ37BAZ_semigroupL1_add (beta : ℝ) (S : Finset IE) (A : Cfg)
    (s t : NNReal) :
    T1 beta S A (s+t) = (T1 beta S A s).comp (T1 beta S A t) := by
  apply p4Q2PZ37BAY_semigroupL1_unique
  intro u
  simp only [ContinuousLinearMap.comp_apply, p4Q2PZ37BAY_semigroupL1_agrees,
    NNReal.coe_add, p4Q2PZ37BAA_semigroup_add, ContinuousLinearMap.mul_apply]

theorem p4Q2PZ37BAZ_semigroupL1_opNorm (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : NNReal) : ‖T1 beta S A t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using p4Q2PZ37BAY_semigroupL1_contract beta S A t u

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAZ_inclusion_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAZ_inclusion_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAZ_semigroupL1_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAZ_semigroupL1_nonnegative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAZ_semigroupL1_order
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAZ_semigroupL1_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAZ_semigroupL1_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAZ_semigroupL1_opNorm
