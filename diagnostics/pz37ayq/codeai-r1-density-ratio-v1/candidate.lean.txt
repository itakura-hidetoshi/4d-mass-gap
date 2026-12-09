import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineBoundedDensityConditionalVarianceDissipationV5_PZ37AYP
import Mathlib.Tactic

/-! Genuine Wilson regional density ratio from inherited strong-coupling cross ratios.
The product reference is the actual product of the two Wilson marginals.
No independent density-bound hypothesis is introduced. No uniform positive
conditional-variance rate or continuum mass-gap claim is made. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Haar" => normalizedCompactHaar G
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AYI_haar_probability
variable {n : ℕ} [NeZero n]
local notation "Cfg" => (Edge n → G)
local notation "H" => (Measure.pi (fun _ : Edge n => Haar))
local notation "RH" => p4Q2PZ37AYI_haar
local notation "K" => p4Q2PZ37AXV_kernel
local notation "Eps" => p4Q2PZ37AXV_epsilon
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "Restr" => p4Q2PZ37AYI_restrict
local notation "Lift" => p4Q2PZ37AYI_lift
local notation "RK" => p4Q2PZ37AYI_kernel
local notation "RZ" => p4Q2PZ37AYI_mass
local notation "RL" => p4Q2PZ37AYI_left
local notation "RR" => p4Q2PZ37AYI_right
local notation "WD" => p4Q2PZ37AYJ_weighted
local notation "Joint" => p4Q2PZ37AYJ_joint
local notation "Marg" => p4Q2PZ37AYJ_marginal
local notation "J" => p4Q2PZ37AYJ_joint_density
local notation "Q" => p4Q2PZ37AYJ_product_density
local notation "MI" => p4Q2PZ37AYJ_mutual_information
local notation "CI" => p4Q2PZ37AYM_coarse_information

theorem p4Q2PZ37AYQ_product_density_pos (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (U : Cfg) (p : (D → G) × (E → G)) :
    0 < Q beta D E U p :=
  mul_pos (p4Q2PZ37AYJ_left_density_pos beta D E hDE U p.1)
    (p4Q2PZ37AYJ_right_density_pos beta D E hDE U p.2)

theorem p4Q2PZ37AYQ_density_comparison (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (U : Cfg)
    (d : ℕ) (hsep : Sep D E d) (p : (D → G) × (E → G)) :
    J beta D E U p ≤ Real.exp (Eps alpha eta D d) * Q beta D E U p ∧
      Q beta D E U p ≤ Real.exp (Eps alpha eta D d) * J beta D E U p := by
  let k := fun a : Cfg × Cfg => K beta D E U a.1 a.2
  have hk : Continuous k := p4Q2PZ37AXW_genuine_kernel_cont beta D E hDE U
  have hD : Restr D (Lift D p.1) = p.1 := by
    funext x
    change (if h : (x : Edge n) ∈ D then p.1 ⟨(x : Edge n),h⟩ else 1) = p.1 x
    rw [dif_pos x.property]
  have hE : Restr E (Lift E p.2) = p.2 := by
    funext y
    change (if h : (y : Edge n) ∈ E then p.2 ⟨(y : Edge n),h⟩ else 1) = p.2 y
    rw [dif_pos y.property]
  have h := p4Q2PZ37AXW_cross_integrated H k hk (Real.exp (Eps alpha eta D d))
    (fun x x' y y' => p4Q2PZ37AXV_cross_upper beta eta alpha ha he hb D E hDE U x x' y y' d hsep)
    (Lift D p.1) (Lift E p.2)
  rw [p4Q2PZ37AYI_mass_transport beta D E hDE U,
    p4Q2PZ37AYI_left_transport beta D E hDE U (Lift D p.1),
    p4Q2PZ37AYI_right_transport beta D E hDE U (Lift E p.2),hD,hE] at h
  change RK beta D E U p * RZ beta D E U ≤
      Real.exp (Eps alpha eta D d) * (RL beta D E U p.1 * RR beta D E U p.2) ∧
    RL beta D E U p.1 * RR beta D E U p.2 ≤
      Real.exp (Eps alpha eta D d) * (RK beta D E U p * RZ beta D E U) at h
  have hz := p4Q2PZ37AYJ_mass_pos beta D E hDE U
  have hj : J beta D E U p =
      (RK beta D E U p * RZ beta D E U) / (RZ beta D E U * RZ beta D E U) := by
    unfold p4Q2PZ37AYJ_joint_density
    field_simp [hz.ne']
  have hq : Q beta D E U p =
      (RL beta D E U p.1 * RR beta D E U p.2) / (RZ beta D E U * RZ beta D E U) := by
    unfold p4Q2PZ37AYJ_product_density p4Q2PZ37AYJ_left_density p4Q2PZ37AYJ_right_density
    rw [div_mul_div_comm]
  constructor
  · rw [hj,hq,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.1 (mul_pos hz hz).le
  · rw [hj,hq,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.2 (mul_pos hz hz).le

theorem p4Q2PZ37AYQ_rnDeriv_eq (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (U : Cfg) :
    ∀ᵐ p ∂((Marg beta D).prod (Marg beta E)),
      ((Joint beta D E).rnDeriv ((Marg beta D).prod (Marg beta E)) p).toReal =
        J beta D E U p / Q beta D E U p := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  let base := (RH D).prod (RH E)
  let mu := Joint beta D E
  let nu := (Marg beta D).prod (Marg beta E)
  let j := J beta D E U
  let q := Q beta D E U
  have hj : Continuous j := p4Q2PZ37AYJ_joint_density_cont beta D E hDE U
  have hq : Continuous q :=
    ((p4Q2PZ37AYJ_left_density_cont beta D E hDE U).comp continuous_fst).mul
      ((p4Q2PZ37AYJ_right_density_cont beta D E hDE U).comp continuous_snd)
  have hjp : ∀ p, 0 < j p := p4Q2PZ37AYJ_joint_density_pos beta D E hDE U
  have hqp : ∀ p, 0 < q p := p4Q2PZ37AYQ_product_density_pos beta D E hDE U
  have hm : mu = WD base j := p4Q2PZ37AYJ_joint_measure_eq beta D E hDE U
  have hn : nu = WD base q := p4Q2PZ37AYJ_product_measure_eq beta D E hDE U
  have mj : Measurable (fun x => ENNReal.ofReal (j x)) := hj.measurable.ennreal_ofReal
  have mq : Measurable (fun x => ENNReal.ofReal (q x)) := hq.measurable.ennreal_ofReal
  have hnb : nu ≪ base := by
    rw [hn]
    exact withDensity_absolutelyContinuous _ _
  have h1 : mu.rnDeriv base =ᵐ[base] fun x => ENNReal.ofReal (j x) := by
    rw [hm]
    exact Measure.rnDeriv_withDensity base mj
  have h2 : mu.rnDeriv nu =ᵐ[base]
      fun x => (ENNReal.ofReal (q x))⁻¹ * mu.rnDeriv base x := by
    rw [hn]
    exact Measure.rnDeriv_withDensity_right mu base mq.aemeasurable
      (ae_of_all base (fun x => (ENNReal.ofReal_pos.mpr (hqp x)).ne'))
      (ae_of_all base (fun _ => ENNReal.ofReal_ne_top))
  change ∀ᵐ p ∂nu, (mu.rnDeriv nu p).toReal = j p / q p
  filter_upwards [hnb.ae_le h1,hnb.ae_le h2] with x hx hy
  rw [hy,hx,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hqp x).le,ENNReal.toReal_ofReal (hjp x).le]
  rw [div_eq_mul_inv,mul_comm]

theorem p4Q2PZ37AYQ_wilson_density_upper (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (U : Cfg)
    (d : ℕ) (hsep : Sep D E d) :
    ∀ᵐ p ∂((Marg beta D).prod (Marg beta E)),
      ((Joint beta D E).rnDeriv ((Marg beta D).prod (Marg beta E)) p).toReal ≤
        Real.exp (Eps alpha eta D d) := by
  filter_upwards [p4Q2PZ37AYQ_rnDeriv_eq beta D E hDE U] with p hp
  rw [hp]
  exact (div_le_iff₀ (p4Q2PZ37AYQ_product_density_pos beta D E hDE U p)).2
    (p4Q2PZ37AYQ_density_comparison beta eta alpha ha he hb D E hDE U d hsep p).1

theorem p4Q2PZ37AYQ_wilson_density_lower (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (U : Cfg)
    (d : ℕ) (hsep : Sep D E d) :
    ∀ᵐ p ∂((Marg beta D).prod (Marg beta E)),
      Real.exp (-(Eps alpha eta D d)) ≤
        ((Joint beta D E).rnDeriv ((Marg beta D).prod (Marg beta E)) p).toReal := by
  filter_upwards [p4Q2PZ37AYQ_rnDeriv_eq beta D E hDE U] with p hp
  rw [hp,Real.exp_neg]
  apply (le_div_iff₀ (p4Q2PZ37AYQ_product_density_pos beta D E hDE U p)).2
  calc
    _ ≤ (Real.exp (Eps alpha eta D d))⁻¹ *
        (Real.exp (Eps alpha eta D d) * J beta D E U p) :=
      mul_le_mul_of_nonneg_left
        (p4Q2PZ37AYQ_density_comparison beta eta alpha ha he hb D E hDE U d hsep p).2
        (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ (Real.exp_ne_zero _),one_mul]

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem p4Q2PZ37AYQ_wilson_loss_lower (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (U : Cfg)
    (d : ℕ) (hsep : Sep D E d)
    (f : (D → G) → A) (g : (E → G) → B) (hf : Measurable f) (hg : Measurable g) :
    (Real.exp (-(Eps alpha eta D d)) / 2) *
      (∫ x, p4Q2PZ37AYP_variance ((Marg beta D).prod (Marg beta E))
        (fun z => ((Joint beta D E).rnDeriv ((Marg beta D).prod (Marg beta E)) z).toReal)
        ((inferInstance : MeasurableSpace (A × B)).comap (Prod.map f g)) x
        ∂((Marg beta D).prod (Marg beta E))) ≤
      (MI beta D E).toReal - (CI beta D E f g).toReal := by
  rw [Real.exp_neg]
  exact p4Q2PZ37AYP_wilson_loss_lower beta D E hDE U f g hf hg
    (Real.exp (Eps alpha eta D d)) (Real.exp_pos _)
    (p4Q2PZ37AYQ_wilson_density_upper beta eta alpha ha he hb D E hDE U d hsep)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYQ_product_density_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYQ_density_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYQ_rnDeriv_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYQ_wilson_density_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYQ_wilson_density_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYQ_wilson_loss_lower
