import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonL1MarkovStructureV5_PZ37BAZ
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic

/-! Conditional BBA research candidate, not a certified module.
The first import is a proposed future BAZ formal module name. Rebind to
actual published BAZ and check the parent signatures before evaluation.
Strong continuity is pointwise in L1 on NNReal, not operator-norm
continuity or a volume-uniform time modulus. No entropy or continuum claim. -/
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
local instance bbaProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BBA_inclusion_dist (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (u v : H mu) : dist (E mu u) (E mu v) ≤ dist u v := by
  simpa only [dist_eq_norm, map_sub] using
    p4Q2PZ37BAZ_inclusion_norm mu (u-v)

theorem p4Q2PZ37BBA_semigroupL1_dist_contract (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : NNReal) (u v : L (Single beta S A)) :
    dist (T1 beta S A t u) (T1 beta S A t v) ≤ dist u v := by
  simpa only [dist_eq_norm, map_sub] using
    p4Q2PZ37BAY_semigroupL1_contract beta S A t (u-v)

theorem p4Q2PZ37BBA_semigroupL1_continuousAt (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : L (Single beta S A)) (s : NNReal) :
    ContinuousAt (fun t : NNReal => T1 beta S A t u) s := by
  let mu := Single beta S A
  rw [Metric.continuousAt_iff]
  intro eps heps
  have hthird : 0 < eps/3 := by linarith
  obtain ⟨w, hw⟩ := (Metric.denseRange_iff.mp
    (p4Q2PZ37BAY_inclusion_dense mu)) u (eps/3) hthird
  have hL2 : ContinuousAt (fun t : NNReal => T beta S A (t : ℝ) w) s := by
    exact (p4Q2PZ37BAA_semigroup_derivative beta S A w (s : ℝ)).continuousAt.comp
      continuous_subtype_val.continuousAt
  obtain ⟨delta, hdelta, hclose⟩ := Metric.continuousAt_iff.mp hL2 (eps/3) hthird
  refine ⟨delta, hdelta, ?_⟩
  intro t ht
  have hA := p4Q2PZ37BBA_semigroupL1_dist_contract beta S A t u (E mu w)
  have hB : dist (T1 beta S A t (E mu w)) (T1 beta S A s (E mu w)) ≤
      dist (T beta S A (t : ℝ) w) (T beta S A (s : ℝ) w) := by
    rw [p4Q2PZ37BAY_semigroupL1_agrees, p4Q2PZ37BAY_semigroupL1_agrees]
    exact p4Q2PZ37BBA_inclusion_dist mu _ _
  have hC := p4Q2PZ37BBA_semigroupL1_dist_contract beta S A s (E mu w) u
  have hw' : dist (E mu w) u < eps/3 := by
    rw [dist_comm]
    exact hw
  change dist (T1 beta S A t u) (T1 beta S A s u) < eps
  calc
    dist (T1 beta S A t u) (T1 beta S A s u) ≤
        dist (T1 beta S A t u) (T1 beta S A t (E mu w)) +
        dist (T1 beta S A t (E mu w)) (T1 beta S A s (E mu w)) +
        dist (T1 beta S A s (E mu w)) (T1 beta S A s u) :=
      dist_triangle4 _ _ _ _
    _ < eps := by linarith [hclose ht]

theorem p4Q2PZ37BBA_semigroupL1_continuous (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : L (Single beta S A)) :
    Continuous (fun t : NNReal => T1 beta S A t u) := by
  exact continuous_iff_continuousAt.mpr
    (p4Q2PZ37BBA_semigroupL1_continuousAt beta S A u)

theorem p4Q2PZ37BBA_semigroupL1_tendsto_zero (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : L (Single beta S A)) :
    Tendsto (fun t : NNReal => T1 beta S A t u) (𝓝 0) (𝓝 u) := by
  have h := p4Q2PZ37BBA_semigroupL1_continuousAt beta S A u (0 : NNReal)
  change Tendsto (fun t : NNReal => T1 beta S A t u)
    (𝓝 (0 : NNReal)) (𝓝 (T1 beta S A 0 u)) at h
  simpa only [p4Q2PZ37BAZ_semigroupL1_zero, ContinuousLinearMap.one_apply] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBA_inclusion_dist
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBA_semigroupL1_dist_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBA_semigroupL1_continuousAt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBA_semigroupL1_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBA_semigroupL1_tendsto_zero
