import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonRandomRefreshTerminalEntropyConvergenceV5_PZ37BAR
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-! Genuine Wilson volume-uniform approximate entropy tensorization.
BAO energy-entropy absorption, BAQ finite random-refresh entropy budget,
and BAR terminal entropy convergence are combined on the very same path.
No measurable-density extension, continuum limit or physical mass gap. -/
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
local notation "Single" => p4Q2PZ37AYY_single
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "BE" => p4Q2PZ37AZY_blockEntropy
local notation "Diss" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) (e : IE) (g : Cfg → ℝ) =>
  ∫ U, BE beta (Singleton.singleton e) g U ∂Single beta S A)
local notation "Total" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) (g : Cfg → ℝ) =>
  ∑ e ∈ S, Diss beta S A e g)
local notation "H" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) =>
  Ent (Single beta S A))
local notation "Step" => (fun (beta : ℝ) (S : Finset IE) (F : (Cfg → ℝ) → ℝ)
    (g : Cfg → ℝ) => (Finset.card S:ℝ)⁻¹ * (∑ e ∈ S, F (R beta (Singleton.singleton e) g)))
local notation "Path" => (fun (beta : ℝ) (S : Finset IE) (n : ℕ) =>
  Nat.iterate (Step beta S) n)
local notation "q" => (fun (S : Finset IE) => 1-7/(20*(Finset.card S:ℝ)))
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37BAS_rate_bounds (S : Finset IE) (hS : S.Nonempty) :
    0 ≤ q S ∧ q S < 1 := by
  have hc : (1 : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hS : 0 < S.card)
  have hden : 0 < 20 * (S.card : ℝ) := by
    linarith only [hc]
  constructor
  · exact sub_nonneg.mpr
      ((div_le_iff₀ hden).mpr (by linarith only [hc]))
  · exact sub_lt_self _ (div_pos (by norm_num) hden)

theorem p4Q2PZ37BAS_volume_uniform_entropy_tensorization
    (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) :
    H beta S A g ≤ (20 / 7 : ℝ) * Total beta S A g := by
  have hb' : |beta| < 1 / 72 :=
    lt_of_le_of_lt hb (by norm_num)
  have hq := p4Q2PZ37BAS_rate_bounds S hS
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hq.1 hq.2
  have he := p4Q2PZ37BAR_path_entropy_tendsto
    beta S A hS hb' g hg a ha hlo
  have hL : Tendsto
      (fun n : ℕ => H beta S A g - Path beta S n (H beta S A) g)
      atTop (𝓝 (H beta S A g)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := H beta S A g)).sub he
  have hR : Tendsto
      (fun n : ℕ => (20 / 7 : ℝ) * (1 - (q S)^n) * Total beta S A g)
      atTop (𝓝 ((20 / 7 : ℝ) * Total beta S A g)) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (20 / 7 : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hp)).mul_const
          (Total beta S A g)
  exact le_of_tendsto_of_tendsto' hL hR
    (fun n => p4Q2PZ37BAQ_path_finite_budget beta S A hS hb n g hg a ha hlo)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAS_rate_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAS_volume_uniform_entropy_tensorization
