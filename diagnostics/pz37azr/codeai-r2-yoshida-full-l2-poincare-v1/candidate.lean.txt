import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonStationaryPairL2QuadraticFormsV5_PZ37AZQ
import Mathlib.Tactic

/-! Genuine finite-volume Wilson Poincare inequality on all of Gibbs L2.
The AZP cylinder core is dense. AZQ supplies actual continuous quadratic
forms agreeing with the earlier continuous-observable forms. The closed
inequality set therefore contains the entire Hilbert space.
No generator or continuum mass gap is assumed or claimed. -/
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
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Local" => p4Q2PZ37AZE_local
local notation "Dir2" => p4Q2PZ37AZQ_dirichletL2
local notation "Var2" => p4Q2PZ37AZQ_varianceL2
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance azrProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37AZR_poincare_closed (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsClosed {u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A) |
      Var2 beta S A u ≤ Dir2 beta S A u / (1-Q beta)} := by
  exact isClosed_le (p4Q2PZ37AZQ_variance_cont beta S A)
    ((p4Q2PZ37AZQ_dirichlet_cont beta S A).div_const (1-Q beta))

theorem p4Q2PZ37AZR_continuous_map_poincare (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A : Cfg) (f : C(Cfg,ℝ)) :
    Var2 beta S A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) ≤
      Dir2 beta S A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) /
        (1-Q beta) := by
  rw [p4Q2PZ37AZQ_variance_agreement,p4Q2PZ37AZQ_dirichlet_agreement]
  exact p4Q2PZ37AZP_continuous_poincare beta S hS hq A f

theorem p4Q2PZ37AZR_cylinder_core_subset (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A : Cfg) :
    {u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A) | ∃ f : C(Cfg,ℝ),
      Local S f ∧ ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f = u} ⊆
    {u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A) |
      Var2 beta S A u ≤ Dir2 beta S A u / (1-Q beta)} := by
  rintro u ⟨f,_,rfl⟩
  exact p4Q2PZ37AZR_continuous_map_poincare beta S hS hq A f

theorem p4Q2PZ37AZR_full_l2_poincare (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A : Cfg)
    (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    Var2 beta S A u ≤ Dir2 beta S A u / (1-Q beta) := by
  have hd := p4Q2PZ37AZP_cylinder_core_dense beta S A
  have hc := closure_minimal
    (p4Q2PZ37AZR_cylinder_core_subset beta S hS hq A)
    (p4Q2PZ37AZR_poincare_closed beta S A)
  rw [hd.closure_eq] at hc
  exact hc (Set.mem_univ u)

theorem p4Q2PZ37AZR_full_l2_poincare_mul (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A : Cfg)
    (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    (1-Q beta) * Var2 beta S A u ≤ Dir2 beta S A u := by
  calc
    (1-Q beta) * Var2 beta S A u = Var2 beta S A u * (1-Q beta) := mul_comm _ _
    _ ≤ Dir2 beta S A u := (le_div_iff₀ (sub_pos.mpr hq)).mp
      (p4Q2PZ37AZR_full_l2_poincare beta S hS hq A u)

theorem p4Q2PZ37AZR_volume_uniform_poincare (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (u : Lp ℝ (2 : ℝ≥0∞) (Single beta S A)) :
    (1-72*|beta|) * Var2 beta S A u ≤ Dir2 beta S A u := by
  simpa only [p4Q2PZ37AYV_rate] using
    p4Q2PZ37AZR_full_l2_poincare_mul beta S hS
      (p4Q2PZ37AYV_rate_lt_one beta hb) A u

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZR_poincare_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZR_continuous_map_poincare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZR_cylinder_core_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZR_full_l2_poincare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZR_full_l2_poincare_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZR_volume_uniform_poincare
