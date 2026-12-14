import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonNonnegativeL2EntropyMixingV5_PZ37BAW
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.Tactic

/-! First step toward finite-entropy densities: the actual positive mass-preserving
Wilson heat-bath operator is contractive in the L1 norm of L2 inputs.
No extension to all L1, entropy limit, or continuum claim is made here. -/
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
local notation "T" => p4Q2PZ37BAA_semigroup
local notation "Mean" => p4Q2PZ37BAB_mean
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance baxProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def p4Q2PZ37BAX_absL2 (mu : Measure Cfg) (u : H mu) : H mu :=
  (Lp.memLp u).norm.toLp (fun U => ‖u U‖)
local notation "Abs" => p4Q2PZ37BAX_absL2

theorem p4Q2PZ37BAX_absL2_ae (mu : Measure Cfg) (u : H mu) :
    ∀ᵐ U ∂mu, Abs mu u U = |u U| := by
  have h := (Lp.memLp u).norm.coeFn_toLp
  filter_upwards [h] with U hU
  change Abs mu u U = ‖u U‖ at hU
  rw [hU, Real.norm_eq_abs]

theorem p4Q2PZ37BAX_semigroup_abs_domination (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (ht : 0 ≤ t) (u : H (Single beta S A)) :
    ∀ᵐ U ∂Single beta S A, |T beta S A t u U| ≤
      T beta S A t (Abs (Single beta S A) u) U := by
  let mu := Single beta S A
  let w := Abs mu u
  have hpos : ∀ᵐ U ∂mu, u U ≤ w U := by
    filter_upwards [p4Q2PZ37BAX_absL2_ae mu u] with U hU
    change w U = |u U| at hU
    rw [hU]
    exact le_abs_self _
  have hneg : ∀ᵐ U ∂mu, (-u) U ≤ w U := by
    filter_upwards [p4Q2PZ37BAX_absL2_ae mu u, Lp.coeFn_neg u] with U hU hn
    change w U = |u U| at hU
    change (-u) U = -u U at hn
    rw [hn,hU]
    exact neg_le_abs _
  have hp := p4Q2PZ37BAW_semigroup_order beta S A t ht u w hpos
  have hm := p4Q2PZ37BAW_semigroup_order beta S A t ht (-u) w hneg
  rw [map_neg] at hm
  filter_upwards [hp,hm,Lp.coeFn_neg (T beta S A t u)] with U hP hM hN
  change (-T beta S A t u) U = -(T beta S A t u U) at hN
  rw [hN] at hM
  exact abs_le.mpr ⟨by linarith only [hM], hP⟩

theorem p4Q2PZ37BAX_semigroup_integral_norm_contract (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (ht : 0 ≤ t) (u : H (Single beta S A)) :
    (∫ U, ‖T beta S A t u U‖ ∂Single beta S A) ≤
      ∫ U, ‖u U‖ ∂Single beta S A := by
  let mu := Single beta S A
  let w := Abs mu u
  have hi : Integrable (fun U => T beta S A t u U) mu :=
    (Lp.memLp (T beta S A t u)).integrable (by norm_num)
  have hw : Integrable (fun U => T beta S A t w U) mu :=
    (Lp.memLp (T beta S A t w)).integrable (by norm_num)
  calc
    (∫ U, ‖T beta S A t u U‖ ∂mu) ≤ ∫ U, T beta S A t w U ∂mu := by
      apply integral_mono_ae hi.norm hw
      filter_upwards [p4Q2PZ37BAX_semigroup_abs_domination beta S A t ht u] with U hU
      rw [Real.norm_eq_abs]
      exact hU
    _ = ∫ U, w U ∂mu := by
      rw [← p4Q2PZ37BAB_mean_integral beta S A (T beta S A t w),
        ← p4Q2PZ37BAB_mean_integral beta S A w]
      exact p4Q2PZ37BAB_mean_mass beta S A t w
    _ = ∫ U, ‖u U‖ ∂mu := by
      apply integral_congr_ae
      filter_upwards [p4Q2PZ37BAX_absL2_ae mu u] with U hU
      rw [Real.norm_eq_abs]
      exact hU

def p4Q2PZ37BAX_toL1 (mu : Measure Cfg) [IsFiniteMeasure mu] (u : H mu) :
    Lp ℝ (1 : ℝ≥0∞) mu :=
  ((Lp.memLp u).integrable (by norm_num)).toL1 (fun U => u U)

theorem p4Q2PZ37BAX_toL1_norm (mu : Measure Cfg) [IsFiniteMeasure mu] (u : H mu) :
    ‖p4Q2PZ37BAX_toL1 mu u‖ = ∫ U, ‖u U‖ ∂mu := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  have hi : Integrable (fun U => u U) mu := (Lp.memLp u).integrable (by norm_num)
  filter_upwards [hi.coeFn_toL1] with U hU
  change p4Q2PZ37BAX_toL1 mu u U = u U at hU
  rw [hU]

theorem p4Q2PZ37BAX_semigroup_L1_contract (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (ht : 0 ≤ t) (u : H (Single beta S A)) :
    ‖p4Q2PZ37BAX_toL1 (Single beta S A) (T beta S A t u)‖ ≤
      ‖p4Q2PZ37BAX_toL1 (Single beta S A) u‖ := by
  rw [p4Q2PZ37BAX_toL1_norm, p4Q2PZ37BAX_toL1_norm]
  exact p4Q2PZ37BAX_semigroup_integral_norm_contract beta S A t ht u

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAX_absL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAX_absL2_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAX_semigroup_abs_domination
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAX_semigroup_integral_norm_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAX_toL1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAX_toL1_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAX_semigroup_L1_contract
