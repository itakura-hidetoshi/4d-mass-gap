import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonBoundedDensityEntropyTensorizationV5_PZ37BAF
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Genuine finite-volume Wilson heat-bath entropy decay relative to initial entropy.
The positive density box is preserved by the actual Gibbs L2 semigroup.
BAC's derivative and BAF's dissipation bound give an integrating-factor comparison.
No density-independent approximate tensorization, general MLSI or continuum gap is claimed. -/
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
local notation "Box" => p4Q2PZ37BAC_box
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Diss" => p4Q2PZ37BAC_dissipation
local notation "T" => p4Q2PZ37BAA_semigroup
local notation "Rate" => (fun (beta a b : ℝ) => (a/b)*(1-72*|beta|))
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bagProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAG_rate_positive (beta a b : ℝ) (hb : |beta| < 1/72)
    (ha : 0 < a) (hab : a ≤ b) : 0 < Rate beta a b :=
  mul_pos (div_pos ha (ha.trans_le hab)) (p4Q2PZ37AZV_gap_positive beta hb)

theorem p4Q2PZ37BAG_time_dissipation (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b)
    (t : ℝ) (ht : 0 ≤ t) :
    Rate beta a b * Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      Diss beta S A (T beta S A t u) := by
  have hp := p4Q2PZ37BAF_box_time_dissipation beta S hS hb A a b ha hab u hu t ht
  have hbp : 0 < b := ha.trans_le hab
  calc
    _ = ((a*(1-72*|beta|))*Ent (Single beta S A) (fun U => T beta S A t u U))/b := by ring
    _ ≤ _ := (div_le_iff₀ hbp).2 (by simpa only [mul_comm b] using hp)

theorem p4Q2PZ37BAG_weighted_deriv (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b)
    (k t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ => Real.exp (k*s)*Ent (Single beta S A) (fun U => T beta S A s u U))
      (Real.exp (k*t)*(k*Ent (Single beta S A) (fun U => T beta S A t u U) -
        Diss beta S A (T beta S A t u))) (Ici 0) t := by
  have hf : HasDerivAt (fun s : ℝ => Real.exp (k*s)) (Real.exp (k*t)*k) t := by
    simpa only [mul_one] using ((hasDerivAt_id t).const_mul k).exp
  have he := p4Q2PZ37BAC_entropy_deriv_within beta S A a b ha u hu t ht
  convert hf.hasDerivWithinAt.mul he using 1; ring

theorem p4Q2PZ37BAG_weighted_antitone (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    AntitoneOn (fun s : ℝ => Real.exp (Rate beta a b*s)*
      Ent (Single beta S A) (fun U => T beta S A s u U)) (Ici 0) := by
  let k : ℝ := Rate beta a b
  let E : ℝ → ℝ := fun s => Ent (Single beta S A) (fun U => T beta S A s u U)
  let F : ℝ → ℝ := fun s => Real.exp (k*s)*E s
  let D : ℝ → ℝ := fun s => Real.exp (k*s)*(k*E s-Diss beta S A (T beta S A s u))
  change AntitoneOn F (Ici 0)
  have hd (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt F (D s) (Ici 0) s :=
    p4Q2PZ37BAG_weighted_deriv beta S A a b ha u hu k s hs
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ)) (f' := D) ?_ ?_ ?_
  · intro s hs
    exact (hd s hs).continuousWithinAt
  · intro s hs
    exact (hd s (interior_subset hs)).mono interior_subset
  · intro s hs
    have h := p4Q2PZ37BAG_time_dissipation beta S hS hb A a b ha hab u hu s (interior_subset hs)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (k*s)).le (sub_nonpos.mpr h)

theorem p4Q2PZ37BAG_interval_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b)
    (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      Real.exp (-(Rate beta a b)*(t-r))*
        Ent (Single beta S A) (fun U => T beta S A r u U) := by
  let k : ℝ := Rate beta a b
  let E : ℝ → ℝ := fun s => Ent (Single beta S A) (fun U => T beta S A s u U)
  change E t ≤ Real.exp (-k*(t-r))*E r
  have h : Real.exp (k*t)*E t ≤ Real.exp (k*r)*E r :=
    p4Q2PZ37BAG_weighted_antitone beta S hS hb A a b ha hab u hu hr (hr.trans hrt) hrt
  have hfac : Real.exp (k*r)/Real.exp (k*t) = Real.exp (-k*(t-r)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc
    E t ≤ (Real.exp (k*r)*E r)/Real.exp (k*t) :=
      (le_div_iff₀ (Real.exp_pos (k*t))).2 (by simpa only [mul_comm (E t)] using h)
    _ = (Real.exp (k*r)/Real.exp (k*t))*E r := by ring
    _ = _ := by rw [hfac]

theorem p4Q2PZ37BAG_initial_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b)
    (t : ℝ) (ht : 0 ≤ t) :
    Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      Real.exp (-(Rate beta a b)*t)*Ent (Single beta S A) (fun U => u U) := by
  have h := p4Q2PZ37BAG_interval_decay beta S hS hb A a b ha hab u hu 0 t le_rfl ht
  simpa only [sub_zero,p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAG_rate_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAG_time_dissipation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAG_weighted_deriv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAG_weighted_antitone
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAG_interval_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAG_initial_decay
