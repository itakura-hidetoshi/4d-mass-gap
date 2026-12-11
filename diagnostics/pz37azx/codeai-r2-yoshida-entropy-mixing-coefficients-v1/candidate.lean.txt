import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonCenteredHeatBathSemigroupUniformTemporalDecayV5_PZ37AZW
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonBoundaryInfluenceV5_PZ37AYU
import Mathlib.Tactic

/-! Genuine integer Wilson conditional density ratios and symmetric
entropy-mixing coefficient envelopes. The separate row bounds 3/5 and 1/3
are volume- and boundary-uniform at |beta| ≤ 1/288. This is a coefficient
bridge to the Caputo–Menz–Tetali entropy method, not an assertion of
approximate tensorization, positivity of the full semigroup, or a
physical continuum mass gap. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "IP" => IntegerHypercubicPlaquette
local notation "Cfg" => (IE → G)
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Bd" => p4Q2PZ37AXY_boundary
local notation "Shared" => p4Q2PZ37AYU_shared
local notation "Count" => p4Q2PZ37AYU_count
local notation "Rho" => p4Q2PZ37AYT_density
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AZX_incident_single_iff (e : IE) (p : IP) :
    p ∈ Inc {e} ↔ e ∈ Bd p := by
  constructor
  · intro hp
    obtain ⟨g,hg,j,hj⟩ := (p4Q2PZ37AYE_incident_mem {e} p).mp hp
    rw [Finset.mem_singleton.mp hg] at hj
    rw [← hj]
    exact p4Q2PZ37AXY_boundary_mem p j
  · intro he
    unfold p4Q2PZ37AXY_boundary at he
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    exact (p4Q2PZ37AYE_incident_mem {e} p).mpr ⟨e,Finset.mem_singleton_self e,j,hj⟩

theorem p4Q2PZ37AZX_shared_symm (e f : IE) : Shared e f = Shared f e := by
  ext p
  simp only [p4Q2PZ37AYU_shared,Finset.mem_filter,p4Q2PZ37AZX_incident_single_iff]
  exact and_comm

theorem p4Q2PZ37AZX_count_symm (e f : IE) : Count e f = Count f e := by
  unfold p4Q2PZ37AYU_count
  rw [p4Q2PZ37AZX_shared_symm e f]

theorem p4Q2PZ37AZX_count_cap (e f : IE) : Count e f ≤ 6 := by
  unfold p4Q2PZ37AYU_count p4Q2PZ37AYU_shared
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (p4Q2PZ37AYU_single_incident_bound e)

def p4Q2PZ37AZX_epsilon (beta : ℝ) (e f : IE) : ℝ :=
  4 * |beta| * (Count e f : ℝ)
local notation "Eps" => p4Q2PZ37AZX_epsilon

theorem p4Q2PZ37AZX_epsilon_nonneg (beta : ℝ) (e f : IE) : 0 ≤ Eps beta e f := by
  unfold p4Q2PZ37AZX_epsilon
  positivity

theorem p4Q2PZ37AZX_epsilon_symm (beta : ℝ) (e f : IE) :
    Eps beta e f = Eps beta f e := by
  unfold p4Q2PZ37AZX_epsilon
  rw [p4Q2PZ37AZX_count_symm e f]

theorem p4Q2PZ37AZX_epsilon_cap (beta : ℝ) (e f : IE) (hb : |beta| ≤ 1/288) :
    Eps beta e f ≤ 1/12 := by
  have hn : (Count e f : ℝ) ≤ 6 := by exact_mod_cast p4Q2PZ37AZX_count_cap e f
  have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ 4*|beta| by positivity)
  unfold p4Q2PZ37AZX_epsilon
  linarith only [h,hb]

theorem p4Q2PZ37AZX_epsilon_row (beta : ℝ) (S : Finset IE) (e : IE) :
    (∑ f ∈ S.erase e, Eps beta e f) ≤ 72*|beta| := by
  have h : (∑ f ∈ S.erase e, (Count e f : ℝ)) ≤ 18 := by
    exact_mod_cast p4Q2PZ37AYU_row_count e S
  calc
    (∑ f ∈ S.erase e, Eps beta e f) =
        (4 * |beta|) * ∑ f ∈ S.erase e, (Count e f : ℝ) := by
      unfold p4Q2PZ37AZX_epsilon
      rw [Finset.mul_sum]
    _ ≤ (4 * |beta|) * 18 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

def p4Q2PZ37AZX_ratio (beta : ℝ) (e : IE) (A B : Cfg)
    (x : ({e} : Finset IE) → G) : ℝ :=
  Rho beta {e} A x / Rho beta {e} B x
local notation "Ratio" => p4Q2PZ37AZX_ratio

theorem p4Q2PZ37AZX_ratio_bounds (beta : ℝ) (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) (x : ({e} : Finset IE) → G) :
    Real.exp (-Eps beta e f) ≤ Ratio beta e A B x ∧
      Ratio beta e A B x ≤ Real.exp (Eps beta e f) := by
  have hp : 0 < Rho beta {e} B x :=
    (p4Q2PZ37AYT_delta_bounds beta {e}).1.trans_le
      (p4Q2PZ37AYT_density_lower beta {e} B x)
  have h1 := p4Q2PZ37AYU_density_compare beta e f A B hAB x
  have h2 := p4Q2PZ37AYU_density_compare beta e f B A
    (fun g hg => (hAB g hg).symm) x
  change Real.exp (-Eps beta e f) * Rho beta {e} B x ≤ Rho beta {e} A x at h1
  change Real.exp (-Eps beta e f) * Rho beta {e} A x ≤ Rho beta {e} B x at h2
  unfold p4Q2PZ37AZX_ratio
  refine ⟨(le_div_iff₀ hp).2 h1,(div_le_iff₀ hp).2 ?_⟩
  have hh := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (Eps beta e f)).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hh
  exact hh

theorem p4Q2PZ37AZX_ratio_oscillation (beta : ℝ) (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) (x y : ({e} : Finset IE) → G) :
    |Ratio beta e A B x - Ratio beta e A B y| ≤
      Real.exp (Eps beta e f) - Real.exp (-Eps beta e f) := by
  have hx := p4Q2PZ37AZX_ratio_bounds beta e f A B hAB x
  have hy := p4Q2PZ37AZX_ratio_bounds beta e f A B hAB y
  exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩

theorem p4Q2PZ37AZX_exp_sub_one_le (x : ℝ) :
    Real.exp x - 1 ≤ x*Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  have hh : Real.exp x - x*Real.exp x ≤ 1 := by
    calc
      _ = Real.exp x * (-x+1) := by ring
      _ ≤ 1 := h
  linarith only [hh]

theorem p4Q2PZ37AZX_exp_rational_bound (x : ℝ) (hx : x < 1) :
    Real.exp x ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx)).2
  have h := p4Q2PZ37AZX_exp_sub_one_le x
  linarith only [show Real.exp x*(1-x)=Real.exp x-x*Real.exp x by ring,h]

def p4Q2PZ37AZX_gammaEntry (beta : ℝ) (e f : IE) : ℝ :=
  Real.exp (2*Eps beta e f)-1
local notation "Gamma" => p4Q2PZ37AZX_gammaEntry

def p4Q2PZ37AZX_kappaEntry (beta : ℝ) (e f : IE) : ℝ :=
  (Real.exp (Eps beta e f)-Real.exp (-Eps beta e f))*
    Real.exp (2*Eps beta e f)/2
local notation "Kappa" => p4Q2PZ37AZX_kappaEntry

theorem p4Q2PZ37AZX_entry_majorants (beta : ℝ) (e f : IE)
    (a b d d' : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ha' : a ≤ Real.exp (Eps beta e f)) (hb' : b ≤ Real.exp (Eps beta f e))
    (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hdu : d ≤ Real.exp (Eps beta e f)-Real.exp (-Eps beta e f))
    (hdu' : d' ≤ Real.exp (Eps beta f e)-Real.exp (-Eps beta f e)) :
    |a*b-1| ≤ Gamma beta e f ∧ (d+d')*(a*b)/4 ≤ Kappa beta e f := by
  rw [← p4Q2PZ37AZX_epsilon_symm beta e f] at hb' hdu'
  have hap : 0 ≤ a := by linarith
  have hbp : 0 ≤ b := by linarith
  have hp : 1 ≤ a*b := by
    calc
      1 = 1*1 := by norm_num
      _ ≤ a*b := mul_le_mul ha hb (by norm_num) hap
  have hprod := mul_le_mul ha' hb' hbp (Real.exp_pos _).le
  rw [← Real.exp_add,show Eps beta e f+Eps beta e f=2*Eps beta e f by ring] at hprod
  refine ⟨?_,?_⟩
  · unfold p4Q2PZ37AZX_gammaEntry
    rw [abs_of_nonneg (sub_nonneg.mpr hp)]
    linarith only [hprod]
  · unfold p4Q2PZ37AZX_kappaEntry
    have hs : d+d' ≤ 2*(Real.exp (Eps beta e f)-Real.exp (-Eps beta e f)) := by
      linarith only [hdu,hdu']
    have hm := mul_le_mul hs hprod (mul_nonneg hap hbp)
      (le_trans (add_nonneg hd hd') hs)
    linarith only [hm]

theorem p4Q2PZ37AZX_gamma_linear (beta : ℝ) (e f : IE) (hb : |beta| ≤ 1/288) :
    Gamma beta e f ≤ (12/5)*Eps beta e f := by
  have h0 := p4Q2PZ37AZX_epsilon_nonneg beta e f
  have h1 := p4Q2PZ37AZX_epsilon_cap beta e f hb
  have he : Real.exp (2*Eps beta e f) ≤ 6/5 := by
    calc
      _ ≤ 1/(1-2*Eps beta e f) := p4Q2PZ37AZX_exp_rational_bound _ (by linarith)
      _ ≤ _ := (div_le_iff₀ (by linarith : 0 < 1-2*Eps beta e f)).2 (by linarith)
  unfold p4Q2PZ37AZX_gammaEntry
  calc
    _ ≤ (2*Eps beta e f)*Real.exp (2*Eps beta e f) := p4Q2PZ37AZX_exp_sub_one_le _
    _ ≤ (2*Eps beta e f)*(6/5) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem p4Q2PZ37AZX_kappa_linear (beta : ℝ) (e f : IE) (hb : |beta| ≤ 1/288) :
    Kappa beta e f ≤ (4/3)*Eps beta e f := by
  let x := Eps beta e f
  have hx0 : 0 ≤ x := p4Q2PZ37AZX_epsilon_nonneg beta e f
  have hx1 : x ≤ 1/12 := p4Q2PZ37AZX_epsilon_cap beta e f hb
  have he : Real.exp (3*x) ≤ 4/3 := by
    calc
      _ ≤ 1/(1-3*x) := p4Q2PZ37AZX_exp_rational_bound _ (by linarith)
      _ ≤ _ := (div_le_iff₀ (by linarith : 0 < 1-3*x)).2 (by linarith)
  change (Real.exp x-Real.exp (-x))*Real.exp (2*x)/2 ≤ (4/3)*x
  calc
    _ = Real.exp x*(Real.exp (2*x)-1)/2 := by
      rw [sub_mul,mul_sub,mul_one,← Real.exp_add (-x) (2*x),show -x+2*x=x by ring]
    _ ≤ Real.exp x*((2*x)*Real.exp (2*x))/2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (p4Q2PZ37AZX_exp_sub_one_le (2*x)) (Real.exp_pos x).le)
        (by norm_num)
    _ = x*Real.exp (3*x) := by
      rw [show 3*x=x+2*x by ring,Real.exp_add]
      ring
    _ ≤ x*(4/3) := mul_le_mul_of_nonneg_left he hx0
    _ = _ := by ring

theorem p4Q2PZ37AZX_gamma_row (beta : ℝ) (S : Finset IE) (e : IE) (hb : |beta| ≤ 1/288) :
    (∑ f ∈ S.erase e, Gamma beta e f) ≤ 3/5 := by
  have h := p4Q2PZ37AZX_epsilon_row beta S e
  calc
    _ ≤ ∑ f ∈ S.erase e, (12/5)*Eps beta e f :=
      Finset.sum_le_sum (fun f _ => p4Q2PZ37AZX_gamma_linear beta e f hb)
    _ = (12/5)*∑ f ∈ S.erase e, Eps beta e f := by rw [Finset.mul_sum]
    _ ≤ 3/5 := by linarith only [h,hb]

theorem p4Q2PZ37AZX_kappa_row (beta : ℝ) (S : Finset IE) (e : IE) (hb : |beta| ≤ 1/288) :
    (∑ f ∈ S.erase e, Kappa beta e f) ≤ 1/3 := by
  have h := p4Q2PZ37AZX_epsilon_row beta S e
  calc
    _ ≤ ∑ f ∈ S.erase e, (4/3)*Eps beta e f :=
      Finset.sum_le_sum (fun f _ => p4Q2PZ37AZX_kappa_linear beta e f hb)
    _ = (4/3)*∑ f ∈ S.erase e, Eps beta e f := by rw [Finset.mul_sum]
    _ ≤ 1/3 := by linarith only [h,hb]

theorem p4Q2PZ37AZX_separate_row_margin (beta : ℝ) (S : Finset IE) (e g : IE)
    (hb : |beta| ≤ 1/288) :
    (∑ f ∈ S.erase e, Gamma beta e f) +
      (∑ f ∈ S.erase g, Kappa beta g f) ≤ 14/15 := by
  linarith only [p4Q2PZ37AZX_gamma_row beta S e hb,
    p4Q2PZ37AZX_kappa_row beta S g hb]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_incident_single_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_shared_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_count_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_count_cap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_epsilon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_epsilon_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_epsilon_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_epsilon_cap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_epsilon_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_ratio_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_ratio_oscillation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_exp_sub_one_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_exp_rational_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_gammaEntry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_kappaEntry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_entry_majorants
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_gamma_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_kappa_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_gamma_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_kappa_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZX_separate_row_margin
