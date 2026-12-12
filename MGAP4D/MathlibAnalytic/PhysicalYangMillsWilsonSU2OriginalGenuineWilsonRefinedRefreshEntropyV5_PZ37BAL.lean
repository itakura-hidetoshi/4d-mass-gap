import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonRefreshEntropyCrossTermV5_PZ37BAK
import Mathlib.Tactic

/-! Refine the entropy triangle estimate via integer-power recurrence.
The leading observable-change coefficient tends to one as the integer parameter grows.
The actual Wilson law comparison is retained. No two-refresh propagation is asserted. -/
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
local instance balLawProbability (beta : ℝ) (D : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Law beta D A) := p4Q2PZ37AYT_law_probability beta D A

theorem p4Q2PZ37BAL_polynomial_bound (k : ℕ) (r alpha : ℝ)
    (hr : 0 ≤ r) (hra : r ≤ alpha) (ha : 1 ≤ alpha) :
    r^(k+2)-((k:ℝ)+2)*r+((k:ℝ)+1) ≤
      (((k:ℝ)+1)*((k:ℝ)+2)/2)*alpha^k*(r-1)^2 := by
  have ha0 : 0 ≤ alpha := by linarith
  induction k with
  | zero =>
    norm_num; nlinarith
  | succ k ih =>
    let c : ℝ := ((k:ℝ)+1)*((k:ℝ)+2)/2
    let p : ℝ := (r-1)^2
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hp : 0 ≤ p := by dsimp [p]; positivity
    have h1 : r*(r^(k+2)-((k:ℝ)+2)*r+((k:ℝ)+1)) ≤
        r*(c*alpha^k*p) := mul_le_mul_of_nonneg_left ih hr
    have h2 : r*(c*alpha^k*p) ≤ alpha*(c*alpha^k*p) :=
      mul_le_mul_of_nonneg_right hra (mul_nonneg (mul_nonneg hc (pow_nonneg ha0 _)) hp)
    have h3 : ((k:ℝ)+2)*p ≤ alpha^(k+1)*(((k:ℝ)+2)*p) := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (one_le_pow₀ ha : 1 ≤ alpha^(k+1))
          (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+2) hp))
    rw [Nat.cast_succ]
    calc
      _ = r*(r^(k+2)-((k:ℝ)+2)*r+((k:ℝ)+1))+((k:ℝ)+2)*p := by
        rw [show k+1+2 = k+2+1 by omega, pow_succ r (k+2)]
        dsimp [p]
        ring
      _ ≤ alpha*(c*alpha^k*p)+alpha^(k+1)*(((k:ℝ)+2)*p) :=
        add_le_add (h1.trans h2) h3
      _ = _ := by
        rw [pow_succ alpha k]
        dsimp [c,p]
        ring

theorem p4Q2PZ37BAL_contrast_triangle_refined (k : ℕ) (x y z alpha : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ha : 1 ≤ alpha)
    (hya : y ≤ alpha*z) :
    Contrast x z ≤ (1+1/((k:ℝ)+1))*Contrast x y+
      (((k:ℝ)+2)/2)*alpha^k*(y-z)^2/z := by
  let N : ℝ := (k:ℝ)+1
  let r : ℝ := y/z
  let t : ℝ := Real.log y-Real.log z
  have hn : 0 < N := by dsimp [N]; positivity
  have hr : 0 < r := div_pos hy hz
  have hra : r ≤ alpha := (div_le_iff₀ hz).2 hya
  have hzr : z*r=y := by
    dsimp [r]
    field_simp [hz.ne']
  have htd : t/(1/N)=N*t := by
    field_simp [hn.ne']
  have hex : Real.exp (t/(1/N))=r^(k+1) := by
    rw [htd]
    have ht : t=Real.log r := by
      dsimp [t,r]
      exact (Real.log_div hy.ne' hz.ne').symm
    rw [ht]
    have hN : N=((k+1:ℕ):ℝ) := by simp [N]
    rw [hN, Real.exp_nat_mul, Real.exp_log hr]
  have hY := p4Q2PZ37BAK_contrast_scaled_young x y t (1/N) hx hy
    (div_pos (by norm_num) hn)
  rw [hex,htd] at hY
  have hP : r^(k+2)-(N+1)*r+N ≤ N*(N+1)/2*alpha^k*(r-1)^2 := by
    dsimp [N]
    convert p4Q2PZ37BAL_polynomial_bound k r alpha hr.le hra ha using 1 <;> ring
  have hrest : Contrast y z+(1/N)*y*(r^(k+1)-1-N*t)=
      (z/N)*(r^(k+2)-(N+1)*r+N) := by
    dsimp only [t]
    unfold p4Q2PZ37AZY_phi
    rw [pow_succ r (k+1), ← hzr]
    field_simp [hn.ne']; ring
  have hlast : (z/N)*(N*(N+1)/2*alpha^k*(r-1)^2)=
      ((N+1)/2)*alpha^k*(y-z)^2/z := by
    rw [← hzr]
    field_simp [hn.ne',hz.ne']
  have hsum : Contrast x z ≤ (1+1/N)*Contrast x y+
      (Contrast y z+(1/N)*y*(r^(k+1)-1-N*t)) := by
    rw [p4Q2PZ37BAJ_contrast_three_point x y z]
    dsimp only [t] at hY ⊢
    nlinarith only [hY]
  calc
    _ ≤ (1+1/N)*Contrast x y+(Contrast y z+(1/N)*y*(r^(k+1)-1-N*t)) := hsum
    _ = (1+1/N)*Contrast x y+(z/N)*(r^(k+2)-(N+1)*r+N) := by rw [hrest]
    _ ≤ (1+1/N)*Contrast x y+(z/N)*(N*(N+1)/2*alpha^k*(r-1)^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hP (div_nonneg hz.le hn.le))
    _ = _ := by rw [hlast]; dsimp [N]; ring

theorem p4Q2PZ37BAL_law_two_observable_refined (k : ℕ) (beta : ℝ) (S : Finset IE)
    (A U V : Cfg) (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g h : (({e} : Finset IE) → G) → ℝ) (hg : Continuous g) (hh : Continuous h)
    (a : ℝ) (ha : 0 < a) (hlo_g : ∀ x, a ≤ g x) (hlo_h : ∀ x, a ≤ h x) :
    Contrast (∫ x, g x ∂Law beta {e} U) (∫ x, h x ∂Law beta {e} V) ≤
      (1+1/((k:ℝ)+1))*(∫ x, Contrast (g x) (h x) ∂Law beta {e} U)+
        ((k:ℝ)+2)*(Alpha beta S A e f)^k*(Alpha beta S A e f-1)^2*
          FEnt {e} (Law beta {e} V) h := by
  let x := ∫ q, g q ∂Law beta {e} U
  let y := ∫ q, h q ∂Law beta {e} U
  let z := ∫ q, h q ∂Law beta {e} V
  let alpha := Alpha beta S A e f
  have hx : 0 < x := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} U) g hg a ha hlo_g
  have hy : 0 < y := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} U) h hh a ha hlo_h
  have hz : 0 < z := p4Q2PZ37BAH_mean_positive {e} (Law beta {e} V) h hh a ha hlo_h
  have hA : 1 ≤ alpha := (p4Q2PZ37AZZ_alpha_bounds beta S A e f).1
  have hA0 : 0 ≤ alpha := by linarith
  have hyz : y ≤ alpha*z := p4Q2PZ37BAH_law_compare_nonneg beta S A U V e f
    hU hV hUV h hh (fun q => ha.le.trans (hlo_h q))
  have hj := p4Q2PZ37BAK_contrast_joint_mean {e} (Law beta {e} U)
    g h hg hh a ha hlo_g hlo_h
  have hs := p4Q2PZ37BAK_law_mean_square beta S A U V e f hU hV hUV h hh a ha hlo_h
  let C : ℝ := ((k:ℝ)+2)/2*alpha^k
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change Contrast x z ≤ _
  calc
    _ ≤ (1+1/((k:ℝ)+1))*Contrast x y+C*((y-z)^2/z) := by
      convert p4Q2PZ37BAL_contrast_triangle_refined k x y z alpha hx hy hz hA hyz using 1
      dsimp [C]; ring
    _ ≤ (1+1/((k:ℝ)+1))*(∫ q, Contrast (g q) (h q) ∂Law beta {e} U)+
        C*(2*(alpha-1)^2*FEnt {e} (Law beta {e} V) h) :=
      add_le_add (mul_le_mul_of_nonneg_left hj (by positivity)) (mul_le_mul_of_nonneg_left hs hC)
    _ = _ := by dsimp [C,alpha]; ring

theorem p4Q2PZ37BAL_refresh_contrast_refined (k : ℕ) (beta : ℝ) (S : Finset IE)
    (A U V : Cfg) (e f : IE) (hU : Ext S A U) (hV : Ext S A V)
    (hUV : ∀ j : IE, j ≠ f → U j = V j)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ x, a ≤ g x) :
    Contrast (R beta {e} g U) (R beta {e} g V) ≤
      (1+1/((k:ℝ)+1))*(∫ x, Contrast (g (Patch {e} U x)) (g (Patch {e} V x)) ∂Law beta {e} U)+
        ((k:ℝ)+2)*(Alpha beta S A e f)^k*(Alpha beta S A e f-1)^2*BE beta {e} g V := by
  have hc (W : Cfg) : Continuous (Patch {e} W) :=
    (p4Q2PZ37AYF_patch_cont {e}).comp
      (show Continuous (fun x : ({e} : Finset IE) → G => (W,x)) from
        continuous_const.prodMk continuous_id)
  rw [p4Q2PZ37BAI_refresh_fiber beta {e} U g hg,
    p4Q2PZ37BAI_refresh_fiber beta {e} V g hg,
    p4Q2PZ37BAH_block_entropy_fiber beta {e} V g hg
      (fun x => ha.trans_le (hlo x))]
  exact p4Q2PZ37BAL_law_two_observable_refined k beta S A U V e f hU hV hUV
    (fun x => g (Patch {e} U x)) (fun x => g (Patch {e} V x))
    (hg.comp (hc U)) (hg.comp (hc V)) a ha (fun x => hlo _) (fun x => hlo _)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAL_polynomial_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAL_contrast_triangle_refined
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAL_law_two_observable_refined
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAL_refresh_contrast_refined
