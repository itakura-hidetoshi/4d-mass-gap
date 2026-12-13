import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonVolumeUniformL2MLSIV5_PZ37BAU
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInitialEntropyExponentialConvergenceV5_PZ37BAG
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Genuine finite-volume Wilson entropy mixing at the volume-uniform rate 7/20.
BAU's L2 dissipation and BAG's integrating factor derivative are composed on the actual semigroup.
The strictly positive bounded density box remains; no continuum or physical mass-gap claim. -/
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
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bavProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAV_weighted_antitone (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    AntitoneOn (fun s : ℝ => Real.exp ((7 / 20 : ℝ)*s)*
      Ent (Single beta S A) (fun U => T beta S A s u U)) (Ici 0) := by
  let k : ℝ := (7 / 20 : ℝ)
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
    have h := p4Q2PZ37BAU_box_time_dissipation beta S A hS hb a b ha hab u hu s (interior_subset hs)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (k*s)).le (sub_nonpos.mpr h)

theorem p4Q2PZ37BAV_interval_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b)
    (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      Real.exp (-((7 / 20 : ℝ))*(t-r))*
        Ent (Single beta S A) (fun U => T beta S A r u U) := by
  let k : ℝ := (7 / 20 : ℝ)
  let E : ℝ → ℝ := fun s => Ent (Single beta S A) (fun U => T beta S A s u U)
  change E t ≤ Real.exp (-k*(t-r))*E r
  have h : Real.exp (k*t)*E t ≤ Real.exp (k*r)*E r :=
    p4Q2PZ37BAV_weighted_antitone beta S hS hb A a b ha hab u hu hr (hr.trans hrt) hrt
  have hfac : Real.exp (k*r)/Real.exp (k*t) = Real.exp (-k*(t-r)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  calc
    E t ≤ (Real.exp (k*r)*E r)/Real.exp (k*t) :=
      (le_div_iff₀ (Real.exp_pos (k*t))).2 (by simpa only [mul_comm (E t)] using h)
    _ = (Real.exp (k*r)/Real.exp (k*t))*E r := by ring
    _ = _ := by rw [hfac]

theorem p4Q2PZ37BAV_initial_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b)
    (t : ℝ) (ht : 0 ≤ t) :
    Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      Real.exp (-((7 / 20 : ℝ))*t)*Ent (Single beta S A) (fun U => u U) := by
  have h := p4Q2PZ37BAV_interval_decay beta S hS hb A a b ha hab u hu 0 t le_rfl ht
  simpa only [sub_zero,p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAV_weighted_antitone
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAV_interval_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAV_initial_decay
