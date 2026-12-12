import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonConditionalMeanEntropyContrastV5_PZ37BAJ
import Mathlib.Tactic

/-! Entropy-contrast control for the actual Wilson refresh with changed fibre
observables. The pointwise observable contrast remains explicit. This does not
assert general two-refresh propagation or approximate tensorization. -/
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
local instance bakLawProbability (beta : ℝ) (D : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Law beta D A) := p4Q2PZ37AYT_law_probability beta D A

theorem p4Q2PZ37BAK_contrast_young (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x-y)*t ≤ Contrast x y + y*(Real.exp t-1-t) := by
  have h := p4Q2PZ37BAH_contrast_nonneg x (y*Real.exp t) hx
    (mul_pos hy (Real.exp_pos t))
  dsimp only at h ⊢
  unfold p4Q2PZ37AZY_phi at h ⊢
  rw [Real.log_mul hy.ne' (Real.exp_pos t).ne',Real.log_exp] at h
  nlinarith only [h]

theorem p4Q2PZ37BAK_contrast_scaled_young (x y t lam : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hlam : 0 < lam) :
    (x-y)*t ≤ lam*Contrast x y + lam*y*(Real.exp (t/lam)-1-t/lam) := by
  have h := mul_le_mul_of_nonneg_left
    (p4Q2PZ37BAK_contrast_young x y (t/lam) hx hy) hlam.le
  have heq : lam*((x-y)*(t/lam)) = (x-y)*t := by
    calc
      _ = (x-y)*((t/lam)*lam) := by ring
      _ = _ := by rw [div_mul_cancel₀ t hlam.ne']
  rw [heq] at h
  calc
    _ ≤ lam*(Contrast x y+y*(Real.exp (t/lam)-1-t/lam)) := h
    _ = _ := by ring

theorem p4Q2PZ37BAK_contrast_triangle_quadratic (x y z : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Contrast x z ≤ 2*Contrast x y+(y-z)^2/z := by
  have h := p4Q2PZ37BAK_contrast_young x y (Real.log y-Real.log z) hx hy
  rw [Real.exp_sub,Real.exp_log hy,Real.exp_log hz] at h
  have heq : Contrast y z+y*(y/z-1-(Real.log y-Real.log z)) = (y-z)^2/z := by
    apply (eq_div_iff hz.ne').2
    have hc := congrArg (fun q : ℝ => y*q) (div_mul_cancel₀ y hz.ne')
    unfold p4Q2PZ37AZY_phi
    nlinarith only [hc]
  calc
    _ = Contrast x y+Contrast y z+(Real.log y-Real.log z)*(x-y) :=
      p4Q2PZ37BAJ_contrast_three_point x y z
    _ ≤ Contrast x y+Contrast y z+
        (Contrast x y+y*(y/z-1-(Real.log y-Real.log z))) :=
      add_le_add le_rfl (by
        simpa only [mul_comm (x-y) (Real.log y-Real.log z)] using h)
    _ = 2*Contrast x y+(Contrast y z+y*(y/z-1-(Real.log y-Real.log z))) := by ring
    _ = _ := by rw [heq]

theorem p4Q2PZ37BAK_contrast_support (x y q : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) :
    Real.log q*x+(1-q)*y ≤ Contrast x y := by
  have h := p4Q2PZ37BAH_contrast_nonneg x (q*y) hx (mul_pos hq hy)
  dsimp only at h ⊢
  unfold p4Q2PZ37AZY_phi at h ⊢
  rw [Real.log_mul hq.ne' hy.ne'] at h
  nlinarith only [h]

theorem p4Q2PZ37BAK_contrast_pair_cont (D : Finset IE) (g h : (D → G) → ℝ)
    (hg : Continuous g) (hh : Continuous h) (hp : ∀ x, 0 < h x) :
    Continuous (fun x => Contrast (g x) (h x)) :=
  ((Real.continuous_mul_log.comp hg).sub (Real.continuous_mul_log.comp hh)).sub
    ((continuous_const.add (hh.log (fun x => (hp x).ne'))).mul (hg.sub hh))

theorem p4Q2PZ37BAK_contrast_joint_mean (D : Finset IE) (mu : Measure (D → G))
    [IsProbabilityMeasure mu] (g h : (D → G) → ℝ)
    (hg : Continuous g) (hh : Continuous h) (a : ℝ) (ha : 0 < a)
    (hlo_g : ∀ x, a ≤ g x) (hlo_h : ∀ x, a ≤ h x) :
    Contrast (∫ x, g x ∂mu) (∫ x, h x ∂mu) ≤
      ∫ x, Contrast (g x) (h x) ∂mu := by
  let u := ∫ x, g x ∂mu
  let v := ∫ x, h x ∂mu
  have hu : 0 < u := p4Q2PZ37BAH_mean_positive D mu g hg a ha hlo_g
  have hv : 0 < v := p4Q2PZ37BAH_mean_positive D mu h hh a ha hlo_h
  have hgi : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hhi : Integrable h mu :=
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hci : Integrable (fun x => Contrast (g x) (h x)) mu :=
    (p4Q2PZ37BAK_contrast_pair_cont D g h hg hh
      (fun x => ha.trans_le (hlo_h x))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlin := (hgi.const_mul (Real.log (u/v))).add (hhi.const_mul (1-u/v))
  have heq : Contrast u v=Real.log (u/v)*u+(1-u/v)*v := by
    rw [Real.log_div hu.ne' hv.ne']
    unfold p4Q2PZ37AZY_phi
    have hc : (u/v)*v=u := div_mul_cancel₀ u hv.ne'
    nlinarith only [hc]
  change Contrast u v ≤ ∫ x, Contrast (g x) (h x) ∂mu
  calc
    _ = Real.log (u/v)*u+(1-u/v)*v := heq
    _ = ∫ x, Real.log (u/v)*g x+(1-u/v)*h x ∂mu := by
      rw [integral_add (hgi.const_mul _) (hhi.const_mul _),
        integral_const_mul,integral_const_mul]
    _ ≤ _ := integral_mono hlin hci (fun x =>
      p4Q2PZ37BAK_contrast_support (g x) (h x) (u/v)
        (ha.trans_le (hlo_g x)) (ha.trans_le (hlo_h x)) (div_pos hu hv))

theorem p4Q2PZ37BAK_law_mean_square (beta : ℝ) (S : Finset IE) (A U V : Cfg)
    (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : (({e} : Finset IE) → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x, a ≤ g x) :
    ((∫ x, g x ∂Law beta {e} U)-(∫ x, g x ∂Law beta {e} V))^2 /
        (∫ x, g x ∂Law beta {e} V) ≤
      2*(Alpha beta S A e f-1)^2*FEnt {e} (Law beta {e} V) g := by
  let u := ∫ x, g x ∂Law beta {e} U
  let m := ∫ x, g x ∂Law beta {e} V
  let E := FEnt {e} (Law beta {e} V) g
  let c := Alpha beta S A e f-1
  have hm : 0 < m := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} V) g hg a ha hlo
  have hE : 0 ≤ E := p4Q2PZ37BAJ_fiber_entropy_nonneg {e} (Law beta {e} V) g hg a ha hlo
  have h : |u-m| ≤ c*Real.sqrt (2*m*E) :=
    p4Q2PZ37BAI_law_mean_difference beta S A U V e f hU hV hUV g hg a ha hlo
  have hs := pow_le_pow_left₀ (abs_nonneg (u-m)) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm.le) hE)] at hs
  change (u-m)^2/m ≤ 2*c^2*E
  exact (div_le_iff₀ hm).2 (by nlinarith only [hs])

theorem p4Q2PZ37BAK_law_two_observable_contrast (beta : ℝ) (S : Finset IE)
    (A U V : Cfg) (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g h : (({e} : Finset IE) → G) → ℝ) (hg : Continuous g) (hh : Continuous h)
    (a : ℝ) (ha : 0 < a) (hlo_g : ∀ x, a ≤ g x) (hlo_h : ∀ x, a ≤ h x) :
    Contrast (∫ x, g x ∂Law beta {e} U) (∫ x, h x ∂Law beta {e} V) ≤
      2*(∫ x, Contrast (g x) (h x) ∂Law beta {e} U)+
        2*(Alpha beta S A e f-1)^2*FEnt {e} (Law beta {e} V) h := by
  let x := ∫ q, g q ∂Law beta {e} U
  let y := ∫ q, h q ∂Law beta {e} U
  let z := ∫ q, h q ∂Law beta {e} V
  have hx : 0 < x := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} U) g hg a ha hlo_g
  have hy : 0 < y := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} U) h hh a ha hlo_h
  have hz : 0 < z := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} V) h hh a ha hlo_h
  have hj := p4Q2PZ37BAK_contrast_joint_mean {e} (Law beta {e} U)
    g h hg hh a ha hlo_g hlo_h
  have hs := p4Q2PZ37BAK_law_mean_square beta S A U V e f hU hV hUV h hh a ha hlo_h
  change Contrast x z ≤ _
  calc
    _ ≤ 2*Contrast x y+(y-z)^2/z :=
      p4Q2PZ37BAK_contrast_triangle_quadratic x y z hx hy hz
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hj (by norm_num)) hs

theorem p4Q2PZ37BAK_refresh_contrast_bound (beta : ℝ) (S : Finset IE)
    (A U V : Cfg) (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ x, a ≤ g x) :
    Contrast (R beta {e} g U) (R beta {e} g V) ≤
      2*(∫ x, Contrast (g (Patch {e} U x)) (g (Patch {e} V x)) ∂Law beta {e} U)+
        2*(Alpha beta S A e f-1)^2*BE beta {e} g V := by
  have hc (W : Cfg) : Continuous (Patch {e} W) :=
    (p4Q2PZ37AYF_patch_cont {e}).comp
      (show Continuous (fun x : ({e} : Finset IE) → G => (W,x)) from
        continuous_const.prodMk continuous_id)
  rw [p4Q2PZ37BAI_refresh_fiber beta {e} U g hg,
    p4Q2PZ37BAI_refresh_fiber beta {e} V g hg,
    p4Q2PZ37BAH_block_entropy_fiber beta {e} V g hg
      (fun x => ha.trans_le (hlo x))]
  exact p4Q2PZ37BAK_law_two_observable_contrast beta S A U V e f hU hV hUV
    (fun x => g (Patch {e} U x)) (fun x => g (Patch {e} V x))
    (hg.comp (hc U)) (hg.comp (hc V)) a ha (fun x => hlo _) (fun x => hlo _)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAK_contrast_young
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAK_contrast_scaled_young
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAK_contrast_triangle_quadratic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAK_contrast_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAK_contrast_pair_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAK_contrast_joint_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAK_law_mean_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAK_law_two_observable_contrast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAK_refresh_contrast_bound
