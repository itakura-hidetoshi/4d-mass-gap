import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonCenteredRealSpectralLowerBoundV5_PZ37AZV
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! The actual centered Wilson heat-bath evolution is the exponential of the
negative of the certified positive restricted generator. The energy method
gives volume-uniform decay, without a spectral nonemptiness assumption.
Time is the heat-bath Markov time, not physical Hamiltonian time. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [completeE : CompleteSpace E]

def p4Q2PZ37AZW_flow (T : E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  NormedSpace.exp (t • (-T))
local notation "Flow" => p4Q2PZ37AZW_flow

omit completeE in
theorem p4Q2PZ37AZW_flow_zero [CompleteSpace E] (T : E →L[ℝ] E) :
    Flow T 0 = 1 := by
  simp [p4Q2PZ37AZW_flow, NormedSpace.exp_zero]

theorem p4Q2PZ37AZW_flow_add (T : E →L[ℝ] E) (s t : ℝ) :
    Flow T (s+t) = Flow T s * Flow T t := by
  unfold p4Q2PZ37AZW_flow
  rw [add_smul]
  refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl (-T)).smul_left s).smul_right t) ?_ ?_
  · rw [NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)]
    exact edist_lt_top _ _
  · rw [NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)]
    exact edist_lt_top _ _

theorem p4Q2PZ37AZW_flow_derivative (T : E →L[ℝ] E) (u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Flow T s u) (-(T (Flow T t u))) t := by
  have h := (hasDerivAt_exp_smul_const' (-T) t).clm_apply (hasDerivAt_const t u)
  simpa only [p4Q2PZ37AZW_flow, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.neg_apply, ContinuousLinearMap.map_zero, add_zero] using h

theorem p4Q2PZ37AZW_energy_derivative (T : E →L[ℝ] E) (u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖Flow T s u‖^2)
      (-(2 * ⟪T (Flow T t u),Flow T t u⟫_ℝ)) t := by
  have h := (p4Q2PZ37AZW_flow_derivative T u t).norm_sq
  rw [inner_neg_right, real_inner_comm (T (Flow T t u)) (Flow T t u), mul_neg] at h
  exact h

theorem p4Q2PZ37AZW_weighted_derivative (T : E →L[ℝ] E) (c : ℝ) (u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (2*c*s) * ‖Flow T s u‖^2)
      (Real.exp (2*c*t) *
        (2*c*‖Flow T t u‖^2 - 2*⟪T (Flow T t u),Flow T t u⟫_ℝ)) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (2*c*s))
      (Real.exp (2*c*t)*(2*c)) t := by
    exact (Real.hasDerivAt_exp (2*c*t)).comp t (hasDerivAt_const_mul (2*c))
  convert he.mul (p4Q2PZ37AZW_energy_derivative T u t) using 1
  ring

theorem p4Q2PZ37AZW_weighted_antitone (T : E →L[ℝ] E) (c : ℝ)
    (hc : ∀ v : E, c*‖v‖^2 ≤ ⟪T v,v⟫_ℝ) (u : E) :
    Antitone (fun t : ℝ => Real.exp (2*c*t)*‖Flow T t u‖^2) := by
  apply antitone_of_hasDerivAt_nonpos (p4Q2PZ37AZW_weighted_derivative T c u)
  intro t
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
    have h := hc (Flow T t u)
    linarith)

theorem p4Q2PZ37AZW_flow_decay (T : E →L[ℝ] E) (c : ℝ)
    (hc : ∀ v : E, c*‖v‖^2 ≤ ⟪T v,v⟫_ℝ) (u : E) (t : ℝ) (ht : 0 ≤ t) :
    ‖Flow T t u‖ ≤ Real.exp (-c*t)*‖u‖ := by
  have hw := p4Q2PZ37AZW_weighted_antitone T c hc u ht
  have hw' : Real.exp (2*c*t)*‖Flow T t u‖^2 ≤ ‖u‖^2 := by
    simpa [p4Q2PZ37AZW_flow_zero] using hw
  have hm := mul_le_mul_of_nonneg_left hw' (Real.exp_pos (-(2*c*t))).le
  rw [← mul_assoc, ← Real.exp_add,
    show -(2*c*t)+2*c*t=0 by ring, Real.exp_zero, one_mul] at hm
  have hs : ‖Flow T t u‖^2 ≤ (Real.exp (-c*t)*‖u‖)^2 := by
    calc
      _ ≤ Real.exp (-(2*c*t))*‖u‖^2 := hm
      _ = _ := by
        rw [mul_pow, pow_two (Real.exp (-c*t)), ← Real.exp_add]
        congr 1
        ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp hs

end Hilbert

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "Centered" => p4Q2PZ37AZU_centered
local notation "Pos" => p4Q2PZ37AZV_positiveGenerator
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance azwProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance azwCenteredComplete (beta : ℝ) (S : Finset IE) (A : Cfg) :
    CompleteSpace (Centered beta S A) :=
  p4Q2PZ37AZV_centered_complete beta S A

def p4Q2PZ37AZW_semigroup (beta : ℝ) (S : Finset IE) (A : Cfg) (t : ℝ) :
    Centered beta S A →L[ℝ] Centered beta S A :=
  p4Q2PZ37AZW_flow (Pos beta S A) t
local notation "P" => p4Q2PZ37AZW_semigroup

theorem p4Q2PZ37AZW_semigroup_zero (beta : ℝ) (S : Finset IE) (A : Cfg) :
    P beta S A 0 = 1 :=
  p4Q2PZ37AZW_flow_zero (Pos beta S A)

theorem p4Q2PZ37AZW_semigroup_add (beta : ℝ) (S : Finset IE) (A : Cfg) (s t : ℝ) :
    P beta S A (s+t) = P beta S A s * P beta S A t :=
  p4Q2PZ37AZW_flow_add (Pos beta S A) s t

theorem p4Q2PZ37AZW_semigroup_derivative (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : Centered beta S A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P beta S A s u) (-(Pos beta S A (P beta S A t u))) t :=
  p4Q2PZ37AZW_flow_derivative (Pos beta S A) u t

theorem p4Q2PZ37AZW_semigroup_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (u : Centered beta S A) (t : ℝ) (ht : 0 ≤ t) :
    ‖P beta S A t u‖ ≤ Real.exp (-(1-72*|beta|)*t)*‖u‖ :=
  p4Q2PZ37AZW_flow_decay (Pos beta S A) (1-72*|beta|)
    (p4Q2PZ37AZV_positiveGenerator_coercivity beta S hS hb A) u t ht

theorem p4Q2PZ37AZW_semigroup_opNorm (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg) (t : ℝ) (ht : 0 ≤ t) :
    ‖P beta S A t‖ ≤ Real.exp (-(1-72*|beta|)*t) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    (fun u => p4Q2PZ37AZW_semigroup_decay beta S hS hb A u t ht)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_flow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_flow_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_flow_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_flow_derivative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_energy_derivative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_weighted_derivative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_weighted_antitone
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_flow_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_semigroup
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_semigroup_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_semigroup_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_semigroup_derivative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_semigroup_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZW_semigroup_opNorm
