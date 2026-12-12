import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonConditionalRefreshEntropyTransportV5_PZ37BAI
import Mathlib.Tactic

/-! Conditional mean entropy contrast for actual Wilson fibre laws, with an exact three-point identity and a retained mean-contrast budget. No general two-refresh propagation is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Haar" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Law" => p4Q2PZ37AYT_law
local notation "Rho" => p4Q2PZ37AYT_density
local notation "Ratio" => p4Q2PZ37AZX_ratio
local notation "Alpha" => p4Q2PZ37AZZ_alpha
local notation "Ext" => p4Q2PZ37AZZ_exterior
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "BE" => p4Q2PZ37AZY_blockEntropy
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Contrast" => (fun (x m : ℝ) => Phi x - Phi m - (1+Real.log m)*(x-m))
local notation "FEnt" => (fun (D : Finset IE) (mu : Measure (D → G)) (g : (D → G) → ℝ) =>
  (∫ x, Phi (g x) ∂mu) - Phi (∫ x, g x ∂mu))
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bajLawProbability (beta : ℝ) (D : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Law beta D A) := p4Q2PZ37AYT_law_probability beta D A
local instance bajHaarProbability (D : Finset IE) :
    IsProbabilityMeasure (Haar D) := p4Q2PZ37AYF_haar_probability D

theorem p4Q2PZ37BAJ_contrast_quadratic_upper (x m : ℝ) (hx : 0 < x) (hm : 0 < m) :
    Contrast x m ≤ (x-m)^2/m := by
  have h := mul_le_mul_of_nonneg_left
    (p4Q2PZ37AZY_log_tangent x m hx hm) hx.le
  apply (le_div_iff₀ hm).2
  unfold p4Q2PZ37AZY_phi
  nlinarith only [h]

theorem p4Q2PZ37BAJ_contrast_three_point (x y z : ℝ) :
    Contrast x z = Contrast x y + Contrast y z +
      (Real.log y-Real.log z)*(x-y) := by
  unfold p4Q2PZ37AZY_phi
  ring

theorem p4Q2PZ37BAJ_fiber_entropy_nonneg (D : Finset IE) (mu : Measure (D → G))
    [IsProbabilityMeasure mu] (g : (D → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x, a ≤ g x) : 0 ≤ FEnt D mu g := by
  let m := ∫ x, g x ∂mu
  have hm : 0 < m := p4Q2PZ37BAH_mean_positive D mu g hg a ha hlo
  have h : 0 ≤ ∫ x, Contrast (g x) m ∂mu :=
    integral_nonneg (fun x => p4Q2PZ37BAH_contrast_nonneg _ m (ha.trans_le (hlo x)) hm)
  rw [show m = ∫ x, g x ∂mu from rfl, p4Q2PZ37BAH_entropy_at_mean D mu g hg] at h
  exact h

theorem p4Q2PZ37BAJ_law_mean_contrast (beta : ℝ) (S : Finset IE) (A U V : Cfg)
    (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : (({e} : Finset IE) → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x, a ≤ g x) :
    Contrast (∫ x, g x ∂Law beta {e} U) (∫ x, g x ∂Law beta {e} V) ≤
      2*(Alpha beta S A e f-1)^2*FEnt {e} (Law beta {e} V) g := by
  let u := ∫ x, g x ∂Law beta {e} U
  let m := ∫ x, g x ∂Law beta {e} V
  let E := FEnt {e} (Law beta {e} V) g
  let c := Alpha beta S A e f-1
  have hu : 0 < u := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} U) g hg a ha hlo
  have hm : 0 < m := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} V) g hg a ha hlo
  have hE : 0 ≤ E := p4Q2PZ37BAJ_fiber_entropy_nonneg {e} (Law beta {e} V) g hg a ha hlo
  have h : |u-m| ≤ c*Real.sqrt (2*m*E) :=
    p4Q2PZ37BAI_law_mean_difference beta S A U V e f hU hV hUV g hg a ha hlo
  have hs := pow_le_pow_left₀ (abs_nonneg (u-m)) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm.le) hE)] at hs
  change Contrast u m ≤ 2*c^2*E
  calc
    _ ≤ (u-m)^2/m := p4Q2PZ37BAJ_contrast_quadratic_upper u m hu hm
    _ ≤ _ := (div_le_iff₀ hm).2 (by nlinarith only [hs])

theorem p4Q2PZ37BAJ_law_entropy_exact (beta : ℝ) (e : IE) (U V : Cfg)
    (g : (({e} : Finset IE) → G) → ℝ) (hg : Continuous g) :
    FEnt {e} (Law beta {e} U) g +
        Contrast (∫ x, g x ∂Law beta {e} U) (∫ x, g x ∂Law beta {e} V) =
      ∫ x, Ratio beta e U V x * Contrast (g x) (∫ y, g y ∂Law beta {e} V) ∂Law beta {e} V := by
  let m := ∫ x, g x ∂Law beta {e} V
  change FEnt {e} (Law beta {e} U) g + Contrast (∫ x, g x ∂Law beta {e} U) m =
    ∫ x, Ratio beta e U V x * Contrast (g x) m ∂Law beta {e} V
  rw [p4Q2PZ37BAI_law_transport beta e U V (fun x => Contrast (g x) m)]
  exact (p4Q2PZ37BAH_contrast_integral {e} (Law beta {e} U) g hg m).symm

theorem p4Q2PZ37BAJ_law_entropy_budget (beta : ℝ) (S : Finset IE) (A U V : Cfg)
    (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : (({e} : Finset IE) → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x, a ≤ g x) :
    FEnt {e} (Law beta {e} U) g +
        Contrast (∫ x, g x ∂Law beta {e} U) (∫ x, g x ∂Law beta {e} V) ≤
      Alpha beta S A e f * FEnt {e} (Law beta {e} V) g := by
  let m := ∫ x, g x ∂Law beta {e} V
  have hm : 0 < m := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} V) g hg a ha hlo
  have hc := p4Q2PZ37BAH_contrast_cont {e} g hg m
  have hp : ∀ x, 0 ≤ Contrast (g x) m := fun x =>
    p4Q2PZ37BAH_contrast_nonneg _ m (ha.trans_le (hlo x)) hm
  calc
    _ = ∫ x, Contrast (g x) m ∂Law beta {e} U :=
      (p4Q2PZ37BAH_contrast_integral {e} (Law beta {e} U) g hg m).symm
    _ ≤ Alpha beta S A e f * (∫ x, Contrast (g x) m ∂Law beta {e} V) :=
      p4Q2PZ37BAH_law_compare_nonneg beta S A U V e f hU hV hUV _ hc hp
    _ = _ := by rw [show m = ∫ x, g x ∂Law beta {e} V from rfl,
        p4Q2PZ37BAH_entropy_at_mean {e} (Law beta {e} V) g hg]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAJ_contrast_quadratic_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAJ_contrast_three_point
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAJ_fiber_entropy_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAJ_law_mean_contrast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAJ_law_entropy_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAJ_law_entropy_budget
