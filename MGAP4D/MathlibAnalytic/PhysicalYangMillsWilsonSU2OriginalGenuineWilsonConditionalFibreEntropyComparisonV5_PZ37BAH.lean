import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInitialEntropyExponentialConvergenceV5_PZ37BAG
import Mathlib.Tactic

/-! Genuine Wilson conditional entropy comparison on the common Haar fibre.
Compare the actual conditional laws at two exterior configurations, rather than
using the ambient probability measures on different configuration slices.
The entropy constant is the actual AZZ density-ratio supremum, independent
of the positive observable's lower and upper bounds. This is a comparison
lemma, not the general two-refresh propagation inequality or tensorization. -/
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
local notation "Haar" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Law" => p4Q2PZ37AYT_law
local notation "Rho" => p4Q2PZ37AYT_density
local notation "Ratio" => p4Q2PZ37AZX_ratio
local notation "Alpha" => p4Q2PZ37AZZ_alpha
local notation "Ext" => p4Q2PZ37AZZ_exterior
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "BE" => p4Q2PZ37AZY_blockEntropy
local notation "Contrast" => (fun (x m : ℝ) => Phi x - Phi m - (1+Real.log m)*(x-m))
local notation "FEnt" => (fun (D : Finset IE) (mu : Measure (D → G)) (g : (D → G) → ℝ) =>
  (∫ x, Phi (g x) ∂mu) - Phi (∫ x, g x ∂mu))
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bahLawProbability (beta : ℝ) (D : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Law beta D A) := p4Q2PZ37AYT_law_probability beta D A
local instance bahHaarProbability (D : Finset IE) :
    IsProbabilityMeasure (Haar D) := p4Q2PZ37AYF_haar_probability D

theorem p4Q2PZ37BAH_contrast_nonneg (x m : ℝ) (hx : 0 < x) (hm : 0 < m) :
    0 ≤ Contrast x m := by
  have h := p4Q2PZ37AZY_phi_tangent x m hx hm
  linarith only [h]

theorem p4Q2PZ37BAH_contrast_cont (D : Finset IE) (g : (D → G) → ℝ)
    (hg : Continuous g) (m : ℝ) : Continuous (fun x => Contrast (g x) m) :=
  ((Real.continuous_mul_log.comp hg).sub continuous_const).sub
    ((hg.sub continuous_const).const_mul _)

theorem p4Q2PZ37BAH_mean_positive (D : Finset IE) (mu : Measure (D → G))
    [IsProbabilityMeasure mu] (g : (D → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x, a ≤ g x) :
    0 < ∫ x, g x ∂mu := by
  have hi : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : a ≤ ∫ x, g x ∂mu := by
    calc
      a = ∫ _ : D → G, a ∂mu := by simp
      _ ≤ _ := integral_mono (integrable_const a) hi hlo
  exact ha.trans_le h

theorem p4Q2PZ37BAH_contrast_integral (D : Finset IE) (mu : Measure (D → G))
    [IsProbabilityMeasure mu] (g : (D → G) → ℝ) (hg : Continuous g) (m : ℝ) :
    (∫ x, Contrast (g x) m ∂mu) =
      FEnt D mu g + Contrast (∫ x, g x ∂mu) m := by
  have hi : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hphi : Integrable (fun x => Phi (g x)) mu :=
    (Real.continuous_mul_log.comp hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun x => g x-m) mu := hi.sub (integrable_const m)
  have hl : Integrable (fun x => (1+Real.log m)*(g x-m)) mu := hs.const_mul _
  have h1 : (∫ x, (Phi (g x)-Phi m)-(1+Real.log m)*(g x-m) ∂mu) =
      (∫ x, Phi (g x)-Phi m ∂mu)-(∫ x, (1+Real.log m)*(g x-m) ∂mu) :=
    integral_sub (hphi.sub (integrable_const (Phi m))) hl
  have h2 : (∫ x, Phi (g x)-Phi m ∂mu) =
      (∫ x, Phi (g x) ∂mu)-(∫ _ : D → G, Phi m ∂mu) :=
    integral_sub hphi (integrable_const (Phi m))
  have h3 : (∫ x, g x-m ∂mu) =
      (∫ x, g x ∂mu)-(∫ _ : D → G, m ∂mu) :=
    integral_sub hi (integrable_const m)
  have hc : (∫ _ : D → G, m ∂mu)=m := by simp
  have hp : (∫ _ : D → G, Phi m ∂mu)=Phi m := by simp
  rw [h1,h2,integral_const_mul,h3,hc,hp]
  ring

theorem p4Q2PZ37BAH_entropy_le_contrast (D : Finset IE) (mu : Measure (D → G))
    [IsProbabilityMeasure mu] (g : (D → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x, a ≤ g x)
    (m : ℝ) (hm : 0 < m) :
    FEnt D mu g ≤ ∫ x, Contrast (g x) m ∂mu := by
  rw [p4Q2PZ37BAH_contrast_integral D mu g hg m]
  exact le_add_of_nonneg_right (p4Q2PZ37BAH_contrast_nonneg _ m
    (p4Q2PZ37BAH_mean_positive D mu g hg a ha hlo) hm)

theorem p4Q2PZ37BAH_entropy_at_mean (D : Finset IE) (mu : Measure (D → G))
    [IsProbabilityMeasure mu] (g : (D → G) → ℝ) (hg : Continuous g) :
    (∫ x, Contrast (g x) (∫ y, g y ∂mu) ∂mu) = FEnt D mu g := by
  rw [p4Q2PZ37BAH_contrast_integral D mu g hg]
  ring

theorem p4Q2PZ37BAH_law_integral (beta : ℝ) (D : Finset IE) (A : Cfg)
    (g : (D → G) → ℝ) :
    (∫ x, g x ∂Law beta D A) = ∫ x, Rho beta D A x*g x ∂Haar D := by
  have hc : Continuous (Rho beta D A) := by
    unfold p4Q2PZ37AYT_density
    have hpair : Continuous (fun x : D → G => (A,x)) := continuous_const.prodMk continuous_id
    have hpatch : Continuous (Patch D A) := (p4Q2PZ37AYF_patch_cont D).comp hpair
    have hw : Continuous (fun x : D → G => p4Q2PZ37AYF_weight beta D (Patch D A x)) :=
      (p4Q2PZ37AYF_weight_cont beta D).comp hpatch
    exact hw.div_const (p4Q2PZ37AYF_average D (p4Q2PZ37AYF_weight beta D) A)
  have hp : ∀ x, 0 ≤ Rho beta D A x := fun x =>
    (p4Q2PZ37AYT_delta_bounds beta D).1.le.trans (p4Q2PZ37AYT_density_lower beta D A x)
  unfold p4Q2PZ37AYT_law
  exact p4Q2PZ37AYJ_weighted_integral _ _ _ hc.measurable hp

theorem p4Q2PZ37BAH_density_compare (beta : ℝ) (S : Finset IE) (A U V : Cfg)
    (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j) (x : ({e} : Finset IE) → G) :
    Rho beta {e} U x ≤ Alpha beta S A e f * Rho beta {e} V x := by
  have h := p4Q2PZ37AZZ_alpha_majorant beta S A e f (Ratio beta e U V x)
    ⟨U,V,x,hU,hV,hUV,rfl⟩
  unfold p4Q2PZ37AZX_ratio at h
  exact (div_le_iff₀ (p4Q2PZ37AZZ_density_pos beta e V x)).1 h

theorem p4Q2PZ37BAH_law_compare_nonneg (beta : ℝ) (S : Finset IE) (A U V : Cfg)
    (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : (({e} : Finset IE) → G) → ℝ) (hg : Continuous g) (hp : ∀ x, 0 ≤ g x) :
    (∫ x, g x ∂Law beta {e} U) ≤
      Alpha beta S A e f * (∫ x, g x ∂Law beta {e} V) := by
  have hcont (B : Cfg) : Continuous (Rho beta {e} B) := by
    unfold p4Q2PZ37AYT_density
    have hpair : Continuous (fun x : ({e} : Finset IE) → G => (B,x)) :=
      continuous_const.prodMk continuous_id
    have hpatch : Continuous (Patch {e} B) := (p4Q2PZ37AYF_patch_cont {e}).comp hpair
    have hw : Continuous (fun x : ({e} : Finset IE) → G =>
        p4Q2PZ37AYF_weight beta {e} (Patch {e} B x)) :=
      (p4Q2PZ37AYF_weight_cont beta {e}).comp hpatch
    exact hw.div_const (p4Q2PZ37AYF_average {e} (p4Q2PZ37AYF_weight beta {e}) B)
  have hcU := hcont U
  have hcV := hcont V
  have hiU : Integrable (fun x => Rho beta {e} U x*g x) (Haar {e}) :=
    (hcU.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiV : Integrable (fun x => Rho beta {e} V x*g x) (Haar {e}) :=
    (hcV.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [p4Q2PZ37BAH_law_integral beta {e} U g,p4Q2PZ37BAH_law_integral beta {e} V g]
  calc
    _ ≤ ∫ x, Alpha beta S A e f*(Rho beta {e} V x*g x) ∂Haar {e} := by
      apply integral_mono hiU (hiV.const_mul _)
      intro x
      have h := mul_le_mul_of_nonneg_right
        (p4Q2PZ37BAH_density_compare beta S A U V e f hU hV hUV x) (hp x)
      simpa only [mul_assoc] using h
    _ = _ := integral_const_mul _ _

theorem p4Q2PZ37BAH_fiber_entropy_compare (beta : ℝ) (S : Finset IE) (A U V : Cfg)
    (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : (({e} : Finset IE) → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x, a ≤ g x) :
    FEnt {e} (Law beta {e} U) g ≤ Alpha beta S A e f * FEnt {e} (Law beta {e} V) g := by
  let m := ∫ x, g x ∂Law beta {e} V
  have hm : 0 < m := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} V) g hg a ha hlo
  have hc := p4Q2PZ37BAH_contrast_cont {e} g hg m
  have hp : ∀ x, 0 ≤ Contrast (g x) m := fun x =>
    p4Q2PZ37BAH_contrast_nonneg _ m (ha.trans_le (hlo x)) hm
  calc
    _ ≤ ∫ x, Contrast (g x) m ∂Law beta {e} U :=
      p4Q2PZ37BAH_entropy_le_contrast {e} (Law beta {e} U) g hg a ha hlo m hm
    _ ≤ Alpha beta S A e f * (∫ x, Contrast (g x) m ∂Law beta {e} V) :=
      p4Q2PZ37BAH_law_compare_nonneg beta S A U V e f hU hV hUV _ hc hp
    _ = _ := by rw [show m = ∫ x, g x ∂Law beta {e} V from rfl,
        p4Q2PZ37BAH_entropy_at_mean {e} (Law beta {e} V) g hg]

theorem p4Q2PZ37BAH_block_entropy_fiber (beta : ℝ) (D : Finset IE) (A : Cfg)
    (g : Cfg → ℝ) (hg : Continuous g) (hp : ∀ x, 0 < g x) :
    BE beta D g A = FEnt D (Law beta D A) (fun x => g (Patch D A x)) := by
  have hc : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  rw [p4Q2PZ37AZY_blockEntropy_is_entropy]
  unfold p4Q2PZ37AZY_entropy p4Q2PZ37AYY_single
  rw [integral_map_of_stronglyMeasurable hc.measurable
      (p4Q2PZ37AZY_phi_cont g hg hp).stronglyMeasurable,
    integral_map_of_stronglyMeasurable hc.measurable hg.stronglyMeasurable]

theorem p4Q2PZ37BAH_block_entropy_compare_aligned (beta : ℝ) (S : Finset IE) (A U V : Cfg)
    (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ x, a ≤ g x)
    (hsame : ∀ x : ({e} : Finset IE) → G, g (Patch {e} U x) = g (Patch {e} V x)) :
    BE beta {e} g U ≤ Alpha beta S A e f * BE beta {e} g V := by
  have hp : ∀ x, 0 < g x := fun x => ha.trans_le (hlo x)
  have hc : Continuous (Patch {e} U) :=
    (p4Q2PZ37AYF_patch_cont {e}).comp (continuous_const.prodMk continuous_id)
  rw [p4Q2PZ37BAH_block_entropy_fiber beta {e} U g hg hp,
    p4Q2PZ37BAH_block_entropy_fiber beta {e} V g hg hp]
  rw [← funext hsame]
  exact p4Q2PZ37BAH_fiber_entropy_compare beta S A U V e f hU hV hUV
    (fun x => g (Patch {e} U x)) (hg.comp hc) a ha (fun x => hlo _)

theorem p4Q2PZ37BAH_block_entropy_compare_aligned_reverse (beta : ℝ) (S : Finset IE)
    (A U V : Cfg) (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ x, a ≤ g x)
    (hsame : ∀ x : ({e} : Finset IE) → G, g (Patch {e} U x) = g (Patch {e} V x)) :
    BE beta {e} g V ≤ Alpha beta S A e f * BE beta {e} g U :=
  p4Q2PZ37BAH_block_entropy_compare_aligned beta S A V U e f hV hU
    (fun j hj => (hUV j hj).symm) g hg a ha hlo (fun x => (hsame x).symm)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_contrast_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_contrast_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_mean_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_contrast_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_entropy_le_contrast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_entropy_at_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_law_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_density_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_law_compare_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_fiber_entropy_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_block_entropy_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_block_entropy_compare_aligned
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAH_block_entropy_compare_aligned_reverse
