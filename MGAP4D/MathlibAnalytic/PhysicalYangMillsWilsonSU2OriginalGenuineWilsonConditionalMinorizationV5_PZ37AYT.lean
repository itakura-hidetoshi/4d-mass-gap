import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonMarginalRefreshV5_PZ37AYS
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineThermodynamicCylinderDLRV5_PZ37AYG
import Mathlib.Tactic

/-! Genuine integer-lattice finite-block Wilson conditional law with the exact
AYF patch, local action and normalized product Haar reference. The physical
action bounds give a positive common density floor independent of ambient
volume, for the specified finite block and beta. The residual law and
local observable contraction keep the original conditional interaction.
No full-lattice mixing, global heat-bath spectral gap or continuum limit
is asserted. -/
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
local notation "Act" => p4Q2PZ37AYE_action
local notation "Hol" => p4Q2PZ37AYE_holonomy
local notation "En" => specialUnitaryWilsonPlaquetteEnergy 2
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "H" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "W" => p4Q2PZ37AYF_weight
local notation "K" => p4Q2PZ37AYF_conditional
local notation "WD" => p4Q2PZ37AYJ_weighted
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AYT_action_bounds (P : Finset IP) (A : Cfg) :
    0 ≤ Act P A ∧ Act P A ≤ 2 * (P.card : ℝ) := by
  have hb (p : IP) : 0 ≤ En (Hol A p) ∧ En (Hol A p) ≤ 2 := by
    have h := abs_le.mp (p4Q2PZ37AWJ_char_abs (Hol A p))
    have he : En (Hol A p) = 1 - chi (Hol A p) := by
      unfold p4Q2PZ35C_originalOneLinkCharacter
      ring
    rw [he]
    constructor <;> linarith [h.1,h.2]
  unfold p4Q2PZ37AYE_action
  refine ⟨Finset.sum_nonneg (fun p _ => (hb p).1),?_⟩
  calc
    (∑ p ∈ P, En (Hol A p)) ≤ ∑ _p ∈ P, (2 : ℝ) :=
      Finset.sum_le_sum (fun p _ => (hb p).2)
    _ = 2 * (P.card : ℝ) := by simp [mul_comm]

theorem p4Q2PZ37AYT_action_difference (P : Finset IP) (A B : Cfg) :
    |Act P A - Act P B| ≤ 2 * (P.card : ℝ) := by
  have ha := p4Q2PZ37AYT_action_bounds P A
  have hb := p4Q2PZ37AYT_action_bounds P B
  exact abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

def p4Q2PZ37AYT_delta (beta : ℝ) (D : Finset IE) : ℝ :=
  Real.exp (-(2 * |beta| * ((Inc D).card : ℝ)))
local notation "Delta" => p4Q2PZ37AYT_delta

theorem p4Q2PZ37AYT_delta_bounds (beta : ℝ) (D : Finset IE) :
    0 < Delta beta D ∧ Delta beta D ≤ 1 := by
  unfold p4Q2PZ37AYT_delta
  refine ⟨Real.exp_pos _,?_⟩
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr (by positivity))

theorem p4Q2PZ37AYT_weight_comparison (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    Delta beta D * W beta D B ≤ W beta D A := by
  have h := p4Q2PZ37AYT_action_difference (Inc D) A B
  have hh : |beta * (Act (Inc D) A - Act (Inc D) B)| ≤
      2 * |beta| * ((Inc D).card : ℝ) := by
    rw [abs_mul]
    calc
      _ ≤ |beta| * (2 * ((Inc D).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg beta)
      _ = _ := by ring
  have hu := (abs_le.mp hh).2
  unfold p4Q2PZ37AYT_delta p4Q2PZ37AYF_weight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith only [hu]

def p4Q2PZ37AYT_density (beta : ℝ) (D : Finset IE) (A : Cfg) (x : D → G) : ℝ :=
  W beta D (Patch D A x) / Av D (W beta D) A
local notation "Rho" => p4Q2PZ37AYT_density

theorem p4Q2PZ37AYT_density_cont (beta : ℝ) (D : Finset IE) :
    Continuous (fun p : Cfg × (D → G) => Rho beta D p.1 p.2) := by
  unfold p4Q2PZ37AYT_density
  exact ((p4Q2PZ37AYF_weight_cont beta D).comp (p4Q2PZ37AYF_patch_cont D)).div
    ((p4Q2PZ37AYF_average_cont D _ (p4Q2PZ37AYF_weight_cont beta D)).comp continuous_fst)
    (fun p => (p4Q2PZ37AYF_normalizer_pos beta D p.1).ne')

theorem p4Q2PZ37AYT_density_integral (beta : ℝ) (D : Finset IE) (A : Cfg) :
    (∫ x, Rho beta D A x ∂H D) = 1 := by
  unfold p4Q2PZ37AYT_density
  rw [integral_div]
  change Av D (W beta D) A / Av D (W beta D) A = 1
  exact div_self (p4Q2PZ37AYF_normalizer_pos beta D A).ne'

theorem p4Q2PZ37AYT_density_lower (beta : ℝ) (D : Finset IE) (A : Cfg) (x : D → G) :
    Delta beta D ≤ Rho beta D A x := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hc : Continuous (fun y : D → G => W beta D (Patch D A y)) :=
    (p4Q2PZ37AYF_weight_cont beta D).comp
      ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
  have hi : Integrable (fun y : D → G => W beta D (Patch D A y)) (H D) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hi.const_mul (Delta beta D))
    (integrable_const (W beta D (Patch D A x))) (fun y =>
      p4Q2PZ37AYT_weight_comparison beta D (Patch D A x) (Patch D A y))
  rw [integral_const_mul] at h
  have hb : (∫ _y : D → G, W beta D (Patch D A x) ∂H D) =
      W beta D (Patch D A x) := by simp
  rw [hb] at h
  exact (le_div_iff₀ (p4Q2PZ37AYF_normalizer_pos beta D A)).2 h

def p4Q2PZ37AYT_law (beta : ℝ) (D : Finset IE) (A : Cfg) : Measure (D → G) :=
  WD (H D) (Rho beta D A)
local notation "Law" => p4Q2PZ37AYT_law

theorem p4Q2PZ37AYT_law_probability (beta : ℝ) (D : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Law beta D A) := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hc : Continuous (Rho beta D A) := by
    unfold p4Q2PZ37AYT_density
    have hw : Continuous (fun y : D → G => W beta D (Patch D A y)) :=
      (p4Q2PZ37AYF_weight_cont beta D).comp
        ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
    exact hw.div_const (Av D (W beta D) A)
  have hi : Integrable (Rho beta D A) (H D) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : ∀ x, 0 ≤ Rho beta D A x := fun x =>
    (p4Q2PZ37AYT_delta_bounds beta D).1.le.trans (p4Q2PZ37AYT_density_lower beta D A x)
  constructor
  unfold p4Q2PZ37AYT_law p4Q2PZ37AYJ_weighted
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    p4Q2PZ37AYT_density_integral]
  norm_num

theorem p4Q2PZ37AYT_minorization (beta : ℝ) (D : Finset IE) (A : Cfg) :
    ENNReal.ofReal (Delta beta D) • H D ≤ Law beta D A := by
  unfold p4Q2PZ37AYT_law p4Q2PZ37AYJ_weighted
  rw [← withDensity_const]
  apply withDensity_mono
  exact ae_of_all _ (fun x => ENNReal.ofReal_le_ofReal (p4Q2PZ37AYT_density_lower beta D A x))

theorem p4Q2PZ37AYT_law_observable (beta : ℝ) (D : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) :
    (∫ x, f (Patch D A x) ∂Law beta D A) = K beta D f A := by
  have hc : Continuous (Rho beta D A) := by
    unfold p4Q2PZ37AYT_density
    have hw : Continuous (fun y : D → G => W beta D (Patch D A y)) :=
      (p4Q2PZ37AYF_weight_cont beta D).comp
        ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
    exact hw.div_const (Av D (W beta D) A)
  have hp : ∀ x, 0 ≤ Rho beta D A x := fun x =>
    (p4Q2PZ37AYT_delta_bounds beta D).1.le.trans (p4Q2PZ37AYT_density_lower beta D A x)
  unfold p4Q2PZ37AYT_law
  rw [p4Q2PZ37AYJ_weighted_integral _ _ _ hc.measurable hp]
  unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYF_average p4Q2PZ37AYT_density
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold p4Q2PZ37AYF_average
  ring

def p4Q2PZ37AYT_remainder (beta : ℝ) (D : Finset IE) (A : Cfg) (x : D → G) : ℝ :=
  Rho beta D A x - Delta beta D
local notation "Rem" => p4Q2PZ37AYT_remainder

theorem p4Q2PZ37AYT_remainder_integral (beta : ℝ) (D : Finset IE) (A : Cfg) :
    (∫ x, Rem beta D A x ∂H D) = 1 - Delta beta D := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hc : Continuous (Rho beta D A) := by
    unfold p4Q2PZ37AYT_density
    have hw : Continuous (fun y : D → G => W beta D (Patch D A y)) :=
      (p4Q2PZ37AYF_weight_cont beta D).comp
        ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
    exact hw.div_const (Av D (W beta D) A)
  have hi : Integrable (Rho beta D A) (H D) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AYT_remainder
  rw [integral_sub hi (integrable_const _), p4Q2PZ37AYT_density_integral]
  simp

theorem p4Q2PZ37AYT_remainder_split (beta : ℝ) (D : Finset IE) (A : Cfg) :
    Law beta D A = ENNReal.ofReal (Delta beta D) • H D +
      WD (H D) (Rem beta D A) := by
  unfold p4Q2PZ37AYT_law p4Q2PZ37AYJ_weighted
  rw [← withDensity_const, ← withDensity_add_left measurable_const]
  congr 1
  funext x
  change ENNReal.ofReal (Rho beta D A x) =
    ENNReal.ofReal (Delta beta D) + ENNReal.ofReal (Rem beta D A x)
  have hd := (p4Q2PZ37AYT_delta_bounds beta D).1.le
  have hr : 0 ≤ Rem beta D A x :=
    sub_nonneg.mpr (p4Q2PZ37AYT_density_lower beta D A x)
  rw [← ENNReal.ofReal_add hd hr]
  congr 1
  unfold p4Q2PZ37AYT_remainder
  ring

def p4Q2PZ37AYT_residual (beta : ℝ) (D : Finset IE) (A : Cfg) : Measure (D → G) :=
  WD (H D) (fun x => Rem beta D A x / (1 - Delta beta D))
local notation "Residual" => p4Q2PZ37AYT_residual

theorem p4Q2PZ37AYT_residual_probability (beta : ℝ) (D : Finset IE) (A : Cfg)
    (hd : Delta beta D < 1) : IsProbabilityMeasure (Residual beta D A) := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hc : Continuous (Rho beta D A) := by
    unfold p4Q2PZ37AYT_density
    have hw : Continuous (fun y : D → G => W beta D (Patch D A y)) :=
      (p4Q2PZ37AYF_weight_cont beta D).comp
        ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
    exact hw.div_const (Av D (W beta D) A)
  have hr : Continuous (Rem beta D A) := hc.sub continuous_const
  have hj : Continuous (fun x => Rem beta D A x / (1 - Delta beta D)) :=
    hr.div_const _
  have hi : Integrable (fun x => Rem beta D A x / (1 - Delta beta D)) (H D) :=
    hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : ∀ x, 0 ≤ Rem beta D A x / (1 - Delta beta D) := fun x =>
    div_nonneg (sub_nonneg.mpr (p4Q2PZ37AYT_density_lower beta D A x)) (sub_pos.mpr hd).le
  constructor
  unfold p4Q2PZ37AYT_residual p4Q2PZ37AYJ_weighted
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp), integral_div,
    p4Q2PZ37AYT_remainder_integral, div_self (sub_pos.mpr hd).ne']
  norm_num

theorem p4Q2PZ37AYT_residual_split (beta : ℝ) (D : Finset IE) (A : Cfg)
    (hd : Delta beta D < 1) :
    Law beta D A = ENNReal.ofReal (Delta beta D) • H D +
      ENNReal.ofReal (1 - Delta beta D) • Residual beta D A := by
  rw [p4Q2PZ37AYT_remainder_split beta D A]
  congr 1
  unfold p4Q2PZ37AYT_residual p4Q2PZ37AYJ_weighted
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  change ENNReal.ofReal (Rem beta D A x) =
    ENNReal.ofReal (1 - Delta beta D) * ENNReal.ofReal (Rem beta D A x / (1 - Delta beta D))
  rw [← ENNReal.ofReal_mul (sub_pos.mpr hd).le]
  congr 1
  field_simp [(sub_pos.mpr hd).ne']

theorem p4Q2PZ37AYT_remainder_expectation (beta : ℝ) (D : Finset IE) (A : Cfg)
    (f : (D → G) → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂Law beta D A) =
      Delta beta D * (∫ x, f x ∂H D) + ∫ x, Rem beta D A x * f x ∂H D := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hc : Continuous (Rho beta D A) := by
    unfold p4Q2PZ37AYT_density
    have hw : Continuous (fun y : D → G => W beta D (Patch D A y)) :=
      (p4Q2PZ37AYF_weight_cont beta D).comp
        ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
    exact hw.div_const (Av D (W beta D) A)
  have hp : ∀ x, 0 ≤ Rho beta D A x := fun x =>
    (p4Q2PZ37AYT_delta_bounds beta D).1.le.trans (p4Q2PZ37AYT_density_lower beta D A x)
  have hr : Continuous (Rem beta D A) := hc.sub continuous_const
  have hi : Integrable f (H D) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => Rem beta D A x * f x) (H D) :=
    (hr.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AYT_law
  rw [p4Q2PZ37AYJ_weighted_integral _ _ _ hc.measurable hp, ← integral_const_mul,
    ← integral_add (hi.const_mul _) hj]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold p4Q2PZ37AYT_remainder
  ring

theorem p4Q2PZ37AYT_remainder_bounds (beta : ℝ) (D : Finset IE) (A : Cfg)
    (f : (D → G) → ℝ) (hf : Continuous f) (a b : ℝ)
    (hlo : ∀ x, a ≤ f x) (hhi : ∀ x, f x ≤ b) :
    a * (1 - Delta beta D) ≤ (∫ x, Rem beta D A x * f x ∂H D) ∧
      (∫ x, Rem beta D A x * f x ∂H D) ≤ b * (1 - Delta beta D) := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hc : Continuous (Rho beta D A) := by
    unfold p4Q2PZ37AYT_density
    have hw : Continuous (fun y : D → G => W beta D (Patch D A y)) :=
      (p4Q2PZ37AYF_weight_cont beta D).comp
        ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
    exact hw.div_const (Av D (W beta D) A)
  have hr : Continuous (Rem beta D A) := hc.sub continuous_const
  have hi : Integrable (Rem beta D A) (H D) :=
    hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun x => Rem beta D A x * f x) (H D) :=
    (hr.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp : ∀ x, 0 ≤ Rem beta D A x := fun x =>
    sub_nonneg.mpr (p4Q2PZ37AYT_density_lower beta D A x)
  have h1 := integral_mono (hi.const_mul a) hj (fun x => by
    calc
      a * Rem beta D A x = Rem beta D A x * a := mul_comm _ _
      _ ≤ Rem beta D A x * f x := mul_le_mul_of_nonneg_left (hlo x) (hp x))
  have h2 := integral_mono hj (hi.const_mul b) (fun x => by
    calc
      Rem beta D A x * f x ≤ Rem beta D A x * b := mul_le_mul_of_nonneg_left (hhi x) (hp x)
      _ = b * Rem beta D A x := mul_comm _ _)
  rw [integral_const_mul, p4Q2PZ37AYT_remainder_integral] at h1 h2
  exact ⟨h1,h2⟩

theorem p4Q2PZ37AYT_local_oscillation (beta : ℝ) (D : Finset IE) (A B : Cfg)
    (f : (D → G) → ℝ) (hf : Continuous f) (a b : ℝ)
    (hlo : ∀ x, a ≤ f x) (hhi : ∀ x, f x ≤ b) :
    |(∫ x, f x ∂Law beta D A) - (∫ x, f x ∂Law beta D B)| ≤
      (1 - Delta beta D) * (b - a) := by
  rw [p4Q2PZ37AYT_remainder_expectation beta D A f hf,
    p4Q2PZ37AYT_remainder_expectation beta D B f hf]
  have ha := p4Q2PZ37AYT_remainder_bounds beta D A f hf a b hlo hhi
  have hb := p4Q2PZ37AYT_remainder_bounds beta D B f hf a b hlo hhi
  exact abs_le.mpr ⟨by nlinarith only [ha.1,hb.2],by nlinarith only [ha.2,hb.1]⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_action_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_action_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_delta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_delta_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_weight_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_density_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_density_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_density_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_law
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_law_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_minorization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_law_observable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_remainder_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_remainder_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_residual_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_residual_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_remainder_expectation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_remainder_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYT_local_oscillation
