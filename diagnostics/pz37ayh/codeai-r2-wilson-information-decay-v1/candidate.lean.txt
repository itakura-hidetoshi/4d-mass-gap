import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineThermodynamicCylinderDLRV5_PZ37AYG
import Mathlib.Tactic

/-! Information decay for the actual positive finite-volume Wilson insertion
kernel. The density KL integral is taken on the auxiliary pair of full
Haar configurations. Its identification with relative entropy of the
projected region marginals, extension to the thermodynamic limit, and
continuum estimates are separate targets. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section Definitions
variable {X : Type*} [MeasurableSpace X]

def p4Q2PZ37AYH_joint (mu : Measure X) (k : X × X → ℝ) (p : X × X) : ℝ :=
  k p / p4Q2PZ37AXW_mass mu k

def p4Q2PZ37AYH_product (mu : Measure X) (k : X × X → ℝ) (p : X × X) : ℝ :=
  (p4Q2PZ37AXW_left mu k p.1 * p4Q2PZ37AXW_right mu k p.2) /
    (p4Q2PZ37AXW_mass mu k * p4Q2PZ37AXW_mass mu k)

def p4Q2PZ37AYH_information (mu : Measure X) (k : X × X → ℝ) : ℝ :=
  ∫ p, p4Q2PZ37AYH_joint mu k p *
    Real.log (p4Q2PZ37AYH_joint mu k p / p4Q2PZ37AYH_product mu k p)
    ∂(Measure.prod mu mu)
end Definitions

theorem p4Q2PZ37AYH_log_lower (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p/q) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hm := mul_le_mul_of_nonneg_left h hp.le
  have heq : p * (q/p - 1) = q-p := by field_simp [hp.ne']
  rw [Real.log_div hq.ne' hp.ne',heq] at hm
  rw [Real.log_div hp.ne' hq.ne']
  linarith

theorem p4Q2PZ37AYH_log_upper (p q e : ℝ) (hp : 0 < p) (hq : 0 < q)
    (he : 0 ≤ e) (h1 : p ≤ Real.exp e * q) (h2 : q ≤ Real.exp e * p) :
    p * Real.log (p/q) ≤ p-q + (e*(Real.exp e-1))*q := by
  have hu : Real.log (p/q) ≤ e := by
    have h := Real.log_le_log (div_pos hp hq) ((div_le_iff₀ hq).2 h1)
    simpa only [Real.log_exp] using h
  have hv : Real.log (q/p) ≤ e := by
    have h := Real.log_le_log (div_pos hq hp) ((div_le_iff₀ hp).2 h2)
    simpa only [Real.log_exp] using h
  have hlo : -e ≤ Real.log (p/q) := by
    rw [Real.log_div hq.ne' hp.ne'] at hv
    rw [Real.log_div hp.ne' hq.ne']
    linarith
  have hl : |Real.log (p/q)| ≤ e := abs_le.mpr ⟨hlo,hu⟩
  have hc : 1 ≤ Real.exp e := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr he
  have hd := p4Q2PZ37AXW_cross_abs p q (Real.exp e) hc h1 h2
  have hqlog := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hp hq)) hq.le
  have hqeq : q*(p/q-1) = p-q := by field_simp [hq.ne']
  rw [hqeq] at hqlog
  have hb : (p-q)*Real.log (p/q) ≤ ((Real.exp e-1)*q)*e := by
    calc
      _ ≤ |(p-q)*Real.log (p/q)| := le_abs_self _
      _ = |p-q| * |Real.log (p/q)| := abs_mul _ _
      _ ≤ ((Real.exp e-1)*q)*e :=
        mul_le_mul hd hl (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hc) hq.le)
  calc
    p*Real.log (p/q) = q*Real.log (p/q)+(p-q)*Real.log (p/q) := by ring
    _ ≤ (p-q)+((Real.exp e-1)*q)*e := add_le_add hqlog hb
    _ = _ := by ring

section Density
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (nu : Measure Y) [IsFiniteMeasure nu]

theorem p4Q2PZ37AYH_density_information_bound (p q : Y → ℝ)
    (hp : Continuous p) (hq : Continuous q) (hpp : ∀ x, 0 < p x)
    (hqp : ∀ x, 0 < q x) (hp1 : (∫ x, p x ∂nu) = 1)
    (hq1 : (∫ x, q x ∂nu) = 1) (e : ℝ) (he : 0 ≤ e)
    (h1 : ∀ x, p x ≤ Real.exp e * q x) (h2 : ∀ x, q x ≤ Real.exp e * p x) :
    0 ≤ (∫ x, p x * Real.log (p x/q x) ∂nu) ∧
      (∫ x, p x * Real.log (p x/q x) ∂nu) ≤ e*(Real.exp e-1) := by
  have hc : Continuous (fun x => p x * Real.log (p x/q x)) :=
    hp.mul ((hp.div hq (fun x => (hqp x).ne')).log
      (fun x => (div_pos (hpp x) (hqp x)).ne'))
  have hi (f : Y → ℝ) (hf : Continuous f) : Integrable f nu :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : (∫ x, p x-q x ∂nu) = 0 := by
    rw [integral_sub (hi p hp) (hi q hq),hp1,hq1,sub_self]
  have hlow := integral_mono (hi _ (hp.sub hq)) (hi _ hc)
    (fun x => p4Q2PZ37AYH_log_lower (p x) (q x) (hpp x) (hqp x))
  rw [hsub] at hlow
  let c := e*(Real.exp e-1)
  have hhigh := integral_mono (hi _ hc) (hi _ ((hp.sub hq).add (continuous_const.mul hq)))
    (fun x => p4Q2PZ37AYH_log_upper (p x) (q x) e (hpp x) (hqp x) he (h1 x) (h2 x))
  change (∫ x, p x * Real.log (p x/q x) ∂nu) ≤ (∫ x, p x-q x+c*q x ∂nu) at hhigh
  have hleft : Integrable (fun x : Y => p x-q x) nu := hi _ (hp.sub hq)
  have hright : Integrable (fun x : Y => c*q x) nu :=
    hi (fun x : Y => c*q x) (continuous_const.mul hq)
  rw [integral_add hleft hright,hsub,integral_const_mul,hq1,mul_one,zero_add] at hhigh
  exact ⟨hlow,hhigh⟩
end Density

section Kernel
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (mu : Measure X) [IsProbabilityMeasure mu]
local notation "L" => p4Q2PZ37AXW_left mu
local notation "R" => p4Q2PZ37AXW_right mu
local notation "Z" => p4Q2PZ37AXW_mass mu
local notation "J" => p4Q2PZ37AYH_joint mu
local notation "Q" => p4Q2PZ37AYH_product mu
local notation "P" => (Measure.prod mu mu)

omit [SecondCountableTopology X] in
theorem p4Q2PZ37AYH_positive_integral (f : X → ℝ) (hf : Continuous f)
    (hp : ∀ x, 0 < f x) : 0 < (∫ x, f x ∂mu) := by
  have he : (fun x => Real.exp (Real.log (f x))) = f :=
    funext (fun x => Real.exp_log (hp x))
  have hi : Integrable (fun x => Real.exp (Real.log (f x))) mu := by
    rw [he]
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_exp_pos hi
  rwa [he] at h

theorem p4Q2PZ37AYH_kernel_information_bound (k : X × X → ℝ) (hk : Continuous k)
    (hkp : ∀ p, 0 < k p) (hz : 0 < Z k) (e : ℝ) (he : 0 ≤ e)
    (hcross : ∀ x x' y y', k (x,y)*k (x',y') ≤ Real.exp e*(k (x,y')*k (x',y))) :
    0 ≤ p4Q2PZ37AYH_information mu k ∧
      p4Q2PZ37AYH_information mu k ≤ e*(Real.exp e-1) := by
  have hl := p4Q2PZ37AXW_left_cont mu k hk
  have hr := p4Q2PZ37AXW_right_cont mu k hk
  have hlp (x : X) : 0 < L k x :=
    p4Q2PZ37AYH_positive_integral mu (fun y => k (x,y))
      (hk.comp (continuous_const.prodMk continuous_id)) (fun y => hkp (x,y))
  have hrp (y : X) : 0 < R k y :=
    p4Q2PZ37AYH_positive_integral mu (fun x => k (x,y))
      (hk.comp (continuous_id.prodMk continuous_const)) (fun x => hkp (x,y))
  have hj : Continuous (J k) := hk.div_const _
  have hq : Continuous (Q k) :=
    ((hl.comp continuous_fst).mul (hr.comp continuous_snd)).div_const _
  have hjp (p : X × X) : 0 < J k p := div_pos (hkp p) hz
  have hqp (p : X × X) : 0 < Q k p :=
    div_pos (mul_pos (hlp p.1) (hrp p.2)) (mul_pos hz hz)
  have hj1 : (∫ p, J k p ∂P) = 1 := by
    unfold p4Q2PZ37AYH_joint
    rw [integral_div]
    change Z k / Z k = 1
    exact div_self hz.ne'
  have hq1 : (∫ p, Q k p ∂P) = 1 := by
    unfold p4Q2PZ37AYH_product
    rw [integral_div, integral_prod_mul (μ := mu) (ν := mu) (L k) (R k),
      p4Q2PZ37AXW_mass_left mu k hk,p4Q2PZ37AXW_mass_right mu k hk]
    exact div_self (mul_pos hz hz).ne'
  have hrel (p : X × X) : J k p = (k p*Z k)/(Z k*Z k) := by
    unfold p4Q2PZ37AYH_joint
    field_simp [hz.ne']
  have h1 (p : X × X) : J k p ≤ Real.exp e*Q k p := by
    have h := (p4Q2PZ37AXW_cross_integrated mu k hk (Real.exp e) hcross p.1 p.2).1
    rw [hrel,p4Q2PZ37AYH_product,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (mul_pos hz hz).le
  have h2 (p : X × X) : Q k p ≤ Real.exp e*J k p := by
    have h := (p4Q2PZ37AXW_cross_integrated mu k hk (Real.exp e) hcross p.1 p.2).2
    rw [hrel,p4Q2PZ37AYH_product,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (mul_pos hz hz).le
  exact p4Q2PZ37AYH_density_information_bound P _ _ hj hq hjp hqp hj1 hq1 e he h1 h2
end Kernel

section Physical
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Haar" => normalizedCompactHaar G
local notation "Edge" => PeriodicHypercubicEdge
local notation "K" => p4Q2PZ37AXV_kernel
local notation "Eps" => p4Q2PZ37AXV_epsilon
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "QFaces" => p4Q2PZ37AXU_anchorFaces
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G
variable {n : ℕ} [NeZero n]
local notation "Cfg" => (Edge n → G)
local notation "H" => (Measure.pi (fun _ : Edge n => Haar))

def p4Q2PZ37AYH_wilson_information (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg) : ℝ :=
  p4Q2PZ37AYH_information H (fun p : Cfg × Cfg => K beta D E A p.1 p.2)

theorem p4Q2PZ37AYH_wilson_information_bound (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (A : Cfg)
    (d : ℕ) (hsep : Sep D E d) :
    0 ≤ p4Q2PZ37AYH_wilson_information beta D E A ∧
      p4Q2PZ37AYH_wilson_information beta D E A ≤
        Eps alpha eta D d * (Real.exp (Eps alpha eta D d)-1) := by
  let k := fun p : Cfg × Cfg => K beta D E A p.1 p.2
  have hk : Continuous k := p4Q2PZ37AXW_genuine_kernel_cont beta D E hDE A
  have hz : 0 < p4Q2PZ37AXW_mass H k := by
    rw [p4Q2PZ37AXW_mass_iterated H k hk]
    change 0 < ∫ X, ∫ Y, K beta D E A X Y ∂H ∂H
    rw [← p4Q2PZ37AXV_joint_normalizer beta D E hDE A]
    exact p4Q2PZ37AXV_normalizer_pos (n := n) beta
  exact p4Q2PZ37AYH_kernel_information_bound H k hk
    (fun p => p4Q2PZ37AXV_kernel_pos beta D E A p.1 p.2) hz _
    (p4Q2PZ37AXV_epsilon_nonneg alpha eta ha.le D d)
    (fun x x' y y' => p4Q2PZ37AXV_cross_upper beta eta alpha ha he hb D E hDE A x x' y y' d hsep)

theorem p4Q2PZ37AYH_wilson_information_exponential (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (A : Cfg)
    (d : ℕ) (hsep : Sep D E d) :
    p4Q2PZ37AYH_wilson_information beta D E A ≤
      (4*((QFaces D).card : ℝ)*(alpha/21))^2 *
        Real.exp (4*((QFaces D).card : ℝ)*(alpha/21))*Real.exp (-2*eta*(d : ℝ)) := by
  let C : ℝ := 4*((QFaces D).card : ℝ)*(alpha/21)
  let t : ℝ := Real.exp (-eta*(d : ℝ))
  have hC : 0 ≤ C := by positivity
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have ht1 : t ≤ 1 := by
    change Real.exp (-eta*(d : ℝ)) ≤ 1
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg he.le (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))])
  have hE : Eps alpha eta D d = C*t := by
    unfold p4Q2PZ37AXV_epsilon C t
    ring
  have hCt : C*t ≤ C := by nlinarith only [mul_nonneg hC (sub_nonneg.mpr ht1)]
  have h := (p4Q2PZ37AYH_wilson_information_bound beta eta alpha ha he hb D E hDE A d hsep).2
  rw [hE] at h
  calc
    _ ≤ (C*t)*(Real.exp (C*t)-1) := h
    _ ≤ (C*t)*((C*t)*Real.exp (C*t)) :=
      mul_le_mul_of_nonneg_left (p4Q2PZ37AXW_exp_sub_one_le _) (mul_nonneg hC ht)
    _ ≤ (C*t)*((C*t)*Real.exp C) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCt) (mul_nonneg hC ht)) (mul_nonneg hC ht)
    _ = _ := by
      have ht2 : t*t = Real.exp (-2*eta*(d : ℝ)) := by
        unfold t
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = C^2*Real.exp C*(t*t) := by ring
        _ = _ := by rw [ht2]
end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_information
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_log_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_log_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_density_information_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_positive_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_kernel_information_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_wilson_information
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_wilson_information_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYH_wilson_information_exponential
