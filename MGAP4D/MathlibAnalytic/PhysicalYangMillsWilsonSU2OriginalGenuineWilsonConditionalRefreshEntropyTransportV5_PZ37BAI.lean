import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonConditionalFibreEntropyComparisonV5_PZ37BAH
import Mathlib.Tactic

/-! A genuine Wilson conditional refresh bridge: normalized fibre Pinsker,
actual density-ratio transport, and the separation of observable and law changes.
No general two-refresh entropy propagation or approximate tensorization is asserted. -/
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
local instance baiLawProbability (beta : ℝ) (D : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Law beta D A) := p4Q2PZ37AYT_law_probability beta D A
local instance baiHaarProbability (D : Finset IE) :
    IsProbabilityMeasure (Haar D) := p4Q2PZ37AYF_haar_probability D

theorem p4Q2PZ37BAI_scaled_kl (x m : ℝ) (hx : 0 < x) (hm : 0 < m) :
    m * klFun (x/m) = Contrast x m := by
  unfold klFun p4Q2PZ37AZY_phi
  rw [Real.log_div hx.ne' hm.ne']
  field_simp [hm.ne']
  ring

theorem p4Q2PZ37BAI_fiber_pinsker (D : Finset IE) (mu : Measure (D → G))
    [IsProbabilityMeasure mu] (g : (D → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x, a ≤ g x) :
    (∫ x, |g x - ∫ y, g y ∂mu| ∂mu) ≤
      Real.sqrt (2 * (∫ y, g y ∂mu) * FEnt D mu g) := by
  let m : ℝ := ∫ x, g x ∂mu
  let r : (D → G) → ℝ := fun x => g x/m
  have hm : 0 < m := p4Q2PZ37BAH_mean_positive D mu g hg a ha hlo
  have hr : Continuous r := hg.div_const m
  have hi : Integrable r mu :=
    hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun x => klFun (r x)) mu :=
    (continuous_klFun.comp hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : ∀ x, 0 ≤ r x := fun x => div_nonneg (ha.trans_le (hlo x)).le hm.le
  have hn : (∫ x, r x ∂mu) = 1 := by
    change (∫ x, g x/m ∂mu) = 1
    rw [integral_div]
    exact div_self hm.ne'
  have he : m*(∫ x, klFun (r x) ∂mu) = FEnt D mu g := by
    calc
      _ = ∫ x, m*klFun (r x) ∂mu := (integral_const_mul _ _).symm
      _ = ∫ x, Contrast (g x) m ∂mu := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => p4Q2PZ37BAI_scaled_kl (g x) m
          (ha.trans_le (hlo x)) hm)
      _ = _ := p4Q2PZ37BAH_entropy_at_mean D mu g hg
  have hnorm : (∫ x, |g x-m| ∂mu) = m*(∫ x, |r x-1| ∂mu) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    have hid : g x-m = m*(r x-1) := by
      dsimp [r]
      field_simp [hm.ne']
    rw [hid, abs_mul, abs_of_pos hm]
  have hpin := p4Q2PZ37AZL_density_pinsker mu r hi hk (Eventually.of_forall hp) hn
  change (∫ x, |g x-m| ∂mu) ≤ Real.sqrt (2*m*FEnt D mu g)
  rw [hnorm]
  calc
    _ ≤ m*Real.sqrt (2*(∫ x, klFun (r x) ∂mu)) := mul_le_mul_of_nonneg_left hpin hm.le
    _ = Real.sqrt (m^2)*Real.sqrt (2*(∫ x, klFun (r x) ∂mu)) := by
      rw [Real.sqrt_sq hm.le]
    _ = _ := by
      rw [← Real.sqrt_mul (sq_nonneg m)]
      congr 1
      rw [← he]
      ring

theorem p4Q2PZ37BAI_density_cont (beta : ℝ) (D : Finset IE) (A : Cfg) :
    Continuous (Rho beta D A) := by
  unfold p4Q2PZ37AYT_density
  have hpair : Continuous (fun x : D → G => (A,x)) := continuous_const.prodMk continuous_id
  have hpatch : Continuous (Patch D A) := (p4Q2PZ37AYF_patch_cont D).comp hpair
  have hw : Continuous (fun x : D → G => p4Q2PZ37AYF_weight beta D (Patch D A x)) :=
    (p4Q2PZ37AYF_weight_cont beta D).comp hpatch
  exact hw.div_const (p4Q2PZ37AYF_average D (p4Q2PZ37AYF_weight beta D) A)

theorem p4Q2PZ37BAI_ratio_cont (beta : ℝ) (e : IE) (U V : Cfg) :
    Continuous (Ratio beta e U V) := by
  unfold p4Q2PZ37AZX_ratio
  exact (p4Q2PZ37BAI_density_cont beta {e} U).div
    (p4Q2PZ37BAI_density_cont beta {e} V)
    (fun x => (p4Q2PZ37AZZ_density_pos beta e V x).ne')

theorem p4Q2PZ37BAI_ratio_center_bound (beta : ℝ) (S : Finset IE) (A U V : Cfg)
    (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j) (x : ({e} : Finset IE) → G) :
    |Ratio beta e U V x - 1| ≤ Alpha beta S A e f - 1 := by
  let c := Alpha beta S A e f
  let r := Ratio beta e U V x
  have hc : 1 ≤ c := (p4Q2PZ37AZZ_alpha_bounds beta S A e f).1
  have hr : r ≤ c := p4Q2PZ37AZZ_alpha_majorant beta S A e f r
    ⟨U,V,x,hU,hV,hUV,rfl⟩
  have hv := p4Q2PZ37AZZ_density_pos beta e V x
  have hb := p4Q2PZ37BAH_density_compare beta S A V U e f hV hU
    (fun j hj => (hUV j hj).symm) x
  have hprod : 1 ≤ c*r := by
    change 1 ≤ c*(Rho beta {e} U x/Rho beta {e} V x)
    rw [← mul_div_assoc]
    exact (one_le_div hv).2 hb
  change |r-1| ≤ c-1
  apply abs_le.mpr
  refine ⟨?_, by linarith only [hr]⟩
  by_cases h : 1 ≤ r
  · linarith only [hc,h]
  · have hn : 0 ≤ (c-1)*(1-r) := mul_nonneg (sub_nonneg.mpr hc)
      (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))
    nlinarith only [hn,hprod]

theorem p4Q2PZ37BAI_law_transport (beta : ℝ) (e : IE) (U V : Cfg)
    (g : (({e} : Finset IE) → G) → ℝ) :
    (∫ x, Ratio beta e U V x * g x ∂Law beta {e} V) =
      ∫ x, g x ∂Law beta {e} U := by
  rw [p4Q2PZ37BAH_law_integral beta {e} V,
    p4Q2PZ37BAH_law_integral beta {e} U]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold p4Q2PZ37AZX_ratio
  field_simp [(p4Q2PZ37AZZ_density_pos beta e V x).ne']

theorem p4Q2PZ37BAI_law_mean_difference (beta : ℝ) (S : Finset IE) (A U V : Cfg)
    (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : (({e} : Finset IE) → G) → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ x, a ≤ g x) :
    |(∫ x, g x ∂Law beta {e} U)-(∫ x, g x ∂Law beta {e} V)| ≤
      (Alpha beta S A e f-1) *
        Real.sqrt (2*(∫ x, g x ∂Law beta {e} V)*FEnt {e} (Law beta {e} V) g) := by
  let m := ∫ x, g x ∂Law beta {e} V
  let c := Alpha beta S A e f - 1
  let k : (({e} : Finset IE) → G) → ℝ := fun x => g x-m
  let q : (({e} : Finset IE) → G) → ℝ := Ratio beta e U V
  have hc : 0 ≤ c := sub_nonneg.mpr (p4Q2PZ37AZZ_alpha_bounds beta S A e f).1
  have hk : Continuous k := hg.sub continuous_const
  have hq : Continuous q := p4Q2PZ37BAI_ratio_cont beta e U V
  have hi : Integrable k (Law beta {e} V) :=
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => q x*k x) (Law beta {e} V) :=
    (hq.mul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : (∫ x, (q x-1)*k x ∂Law beta {e} V) =
      (∫ x, q x*k x ∂Law beta {e} V)-(∫ x, k x ∂Law beta {e} V) := by
    calc
      _ = ∫ x, q x*k x-k x ∂Law beta {e} V := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by ring)
      _ = _ := integral_sub hj hi
  have he (W : Cfg) : (∫ x, k x ∂Law beta {e} W) =
      (∫ x, g x ∂Law beta {e} W)-m := by
    have hgW : Integrable g (Law beta {e} W) :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ x, g x-m ∂Law beta {e} W) = _
    rw [integral_sub hgW (integrable_const m)]
    simp
  have hcenter : (∫ x, (q x-1)*k x ∂Law beta {e} V) =
      (∫ x, g x ∂Law beta {e} U)-(∫ x, g x ∂Law beta {e} V) := by
    rw [hsub,show q = Ratio beta e U V from rfl,
      p4Q2PZ37BAI_law_transport beta e U V k,he U,he V]
    ring
  have hab : Integrable (fun x => |(q x-1)*k x|) (Law beta {e} V) :=
    (((hq.sub continuous_const).mul hk).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).abs
  rw [← hcenter]
  change |∫ x, (q x-1)*k x ∂Law beta {e} V| ≤
    c*Real.sqrt (2*m*FEnt {e} (Law beta {e} V) g)
  calc
    _ ≤ ∫ x, |(q x-1)*k x| ∂Law beta {e} V := abs_integral_le_integral_abs
    _ ≤ ∫ x, c*|k x| ∂Law beta {e} V := by
      apply integral_mono hab (hi.abs.const_mul c)
      intro x
      exact (abs_mul (q x - 1) (k x)).trans_le
        (mul_le_mul_of_nonneg_right
          (p4Q2PZ37BAI_ratio_center_bound beta S A U V e f hU hV hUV x)
          (abs_nonneg _))
    _ = c*(∫ x, |k x| ∂Law beta {e} V) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (p4Q2PZ37BAI_fiber_pinsker {e} (Law beta {e} V) g hg a ha hlo) hc

theorem p4Q2PZ37BAI_refresh_fiber (beta : ℝ) (D : Finset IE) (U : Cfg)
    (g : Cfg → ℝ) (hg : Continuous g) :
    R beta D g U = ∫ x, g (Patch D U x) ∂Law beta D U := by
  have hpair : Continuous (fun x : D → G => (U,x)) := continuous_const.prodMk continuous_id
  have hc : Continuous (Patch D U) := (p4Q2PZ37AYF_patch_cont D).comp hpair
  unfold p4Q2PZ37AZF_refresh p4Q2PZ37AYY_single
  exact integral_map_of_stronglyMeasurable hc.measurable hg.stronglyMeasurable

theorem p4Q2PZ37BAI_refresh_decompose (beta : ℝ) (e : IE) (U V : Cfg)
    (g : Cfg → ℝ) (hg : Continuous g) :
    R beta {e} g U-R beta {e} g V =
      (∫ x, g (Patch {e} U x)-g (Patch {e} V x) ∂Law beta {e} U) +
      ((∫ x, g (Patch {e} V x) ∂Law beta {e} U)-
        (∫ x, g (Patch {e} V x) ∂Law beta {e} V)) := by
  have hc (W : Cfg) : Continuous (Patch {e} W) :=
    (p4Q2PZ37AYF_patch_cont {e}).comp
      (show Continuous (fun x : ({e} : Finset IE) → G => (W,x)) from
        continuous_const.prodMk continuous_id)
  have hi (W : Cfg) : Integrable (fun x => g (Patch {e} W x)) (Law beta {e} U) :=
    (hg.comp (hc W)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [p4Q2PZ37BAI_refresh_fiber beta {e} U g hg,
    p4Q2PZ37BAI_refresh_fiber beta {e} V g hg,integral_sub (hi U) (hi V)]
  ring

theorem p4Q2PZ37BAI_refresh_difference_bound (beta : ℝ) (S : Finset IE)
    (A U V : Cfg) (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ x, a ≤ g x) :
    |R beta {e} g U-R beta {e} g V| ≤
      (∫ x, |g (Patch {e} U x)-g (Patch {e} V x)| ∂Law beta {e} U) +
      (Alpha beta S A e f-1)*Real.sqrt (2*R beta {e} g V*BE beta {e} g V) := by
  have hc : Continuous (Patch {e} V) :=
    (p4Q2PZ37AYF_patch_cont {e}).comp
      (show Continuous (fun x : ({e} : Finset IE) → G => (V,x)) from
        continuous_const.prodMk continuous_id)
  have h := p4Q2PZ37BAI_law_mean_difference beta S A U V e f hU hV hUV
    (fun x => g (Patch {e} V x)) (hg.comp hc) a ha (fun x => hlo _)
  rw [← p4Q2PZ37BAI_refresh_fiber beta {e} V g hg,
    ← p4Q2PZ37BAH_block_entropy_fiber beta {e} V g hg
      (fun x => ha.trans_le (hlo x))] at h
  rw [p4Q2PZ37BAI_refresh_decompose beta e U V g hg,
    ← p4Q2PZ37BAI_refresh_fiber beta {e} V g hg]
  exact (abs_add_le _ _).trans
    (add_le_add abs_integral_le_integral_abs h)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_scaled_kl
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_fiber_pinsker
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_density_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_ratio_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_ratio_center_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_law_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_law_mean_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_refresh_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_refresh_decompose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAI_refresh_difference_bound
