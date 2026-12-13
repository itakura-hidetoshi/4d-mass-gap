import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonVolumeUniformApproximateEntropyTensorizationV5_PZ37BAS
import Mathlib.Tactic

/-! Genuine Wilson volume-uniform modified logarithmic Sobolev inequality.
BAS approximate tensorization and AZY genuine logarithmic dissipation
are composed on the same finite Wilson Gibbs measure. No density-space
extension, continuum limit or physical Yang–Mills mass gap is asserted. -/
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
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "H" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) =>
  Ent (Single beta S A))
local notation "DE" => p4Q2PZ37AZY_dissipation
local notation "Gen" => p4Q2PZ37AZJ_generator
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37BAT_volume_uniform_mlsi
    (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) :
    H beta S A g ≤ (20 / 7 : ℝ) * DE beta S A g := by
  have ht := p4Q2PZ37BAS_volume_uniform_entropy_tensorization
    beta S A hS hb g hg a ha hlo
  have hd := p4Q2PZ37AZY_dissipation_ge_localEntropy
    beta S A g hg a ha hlo
  exact ht.trans (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 20 / 7))

theorem p4Q2PZ37BAT_entropy_dissipation_rate
    (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) :
    (7 / 20 : ℝ) * H beta S A g ≤ DE beta S A g := by
  have h := p4Q2PZ37BAT_volume_uniform_mlsi beta S A hS hb g hg a ha hlo
  linarith only [h]

theorem p4Q2PZ37BAT_generator_entropy_dissipation
    (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) :
    (7 / 20 : ℝ) * H beta S A g ≤
      ∫ U, -(Gen beta S g U * Real.log (g U)) ∂Single beta S A := by
  rw [← p4Q2PZ37AZY_dissipation_generator beta S A g hg a ha hlo]
  exact p4Q2PZ37BAT_entropy_dissipation_rate beta S A hS hb g hg a ha hlo

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAT_volume_uniform_mlsi
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAT_entropy_dissipation_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAT_generator_entropy_dissipation
