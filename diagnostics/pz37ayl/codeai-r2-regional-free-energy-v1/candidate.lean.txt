import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFreeEnergyVariationalPrincipleV5_PZ37AYK
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic

/-! Exact regional relative-entropy decomposition for genuine Wilson
pushforwards. The reference law is the product of regional Haar laws.
The additive-energy free-energy identity does not replace the Wilson
interaction by an additive action. Only the final decay uses the inherited
strong-coupling hypothesis. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section General
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
local notation "WD" => p4Q2PZ37AYJ_weighted

theorem p4Q2PZ37AYL_weighted_one (m : Measure X) :
    WD m (fun _ => (1 : ℝ)) = m := by
  unfold p4Q2PZ37AYJ_weighted
  simp

theorem p4Q2PZ37AYL_density_kl_real [TopologicalSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X]
    (base m q : Measure X) [IsFiniteMeasure base]
    [IsProbabilityMeasure m] [IsProbabilityMeasure q]
    (j k : X → ℝ) (hj : Continuous j) (hk : Continuous k)
    (hjp : ∀ x, 0 < j x) (hkp : ∀ x, 0 < k x)
    (hm : m = WD base j) (hq : q = WD base k) :
    klDiv m q ≠ ⊤ ∧
      (klDiv m q).toReal = ∫ x, j x * Real.log (j x / k x) ∂base := by
  have mj : Measurable (fun x => ENNReal.ofReal (j x)) := hj.measurable.ennreal_ofReal
  have mk : Measurable (fun x => ENNReal.ofReal (k x)) := hk.measurable.ennreal_ofReal
  have hmb : m ≪ base := by
    rw [hm]
    exact withDensity_absolutelyContinuous _ _
  have hbq : base ≪ q := by
    rw [hq]
    exact withDensity_absolutelyContinuous' mk.aemeasurable
      (ae_of_all base (fun x => (ENNReal.ofReal_pos.mpr (hkp x)).ne'))
  have hmq : m ≪ q := hmb.trans hbq
  have h1 : m.rnDeriv base =ᵐ[base] fun x => ENNReal.ofReal (j x) := by
    rw [hm]
    exact Measure.rnDeriv_withDensity base mj
  have h2 : m.rnDeriv q =ᵐ[base]
      fun x => (ENNReal.ofReal (k x))⁻¹ * m.rnDeriv base x := by
    rw [hq]
    exact Measure.rnDeriv_withDensity_right m base mk.aemeasurable
      (ae_of_all base (fun x => (ENNReal.ofReal_pos.mpr (hkp x)).ne'))
      (ae_of_all base (fun _ => ENNReal.ofReal_ne_top))
  have hlog : llr m q =ᵐ[m] fun x => Real.log (j x / k x) := by
    filter_upwards [hmb.ae_le h1,hmb.ae_le h2] with x hx hy
    rw [llr, hy, hx, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (hkp x).le, ENNReal.toReal_ofReal (hjp x).le]
    congr 1
    rw [div_eq_mul_inv,mul_comm]
  have hc : Continuous (fun x => Real.log (j x / k x)) :=
    (hj.div hk (fun x => (hkp x).ne')).log (fun x => (div_pos (hjp x) (hkp x)).ne')
  have hi : Integrable (llr m q) m := by
    rw [integrable_congr hlog]
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : (∫ x, llr m q x ∂m) = ∫ x, j x * Real.log (j x / k x) ∂base := by
    calc
      _ = ∫ x, Real.log (j x / k x) ∂m := integral_congr_ae hlog
      _ = _ := by
        rw [hm]
        exact p4Q2PZ37AYJ_weighted_integral _ _ _ hj.measurable (fun x => (hjp x).le)
  refine ⟨klDiv_ne_top hmq hi, ?_⟩
  rw [toReal_klDiv_of_measure_eq hmq (by simp), hv]

theorem p4Q2PZ37AYL_density_entropy [TopologicalSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X]
    (base m : Measure X) [IsProbabilityMeasure base] [IsProbabilityMeasure m]
    (j : X → ℝ) (hj : Continuous j) (hp : ∀ x, 0 < j x)
    (hm : m = WD base j) :
    klDiv m base ≠ ⊤ ∧ (klDiv m base).toReal =
      ∫ x, j x * Real.log (j x) ∂base := by
  have h := p4Q2PZ37AYL_density_kl_real base m base j (fun _ => (1 : ℝ))
    hj continuous_const hp (fun _ => zero_lt_one) hm
    (p4Q2PZ37AYL_weighted_one base).symm
  simpa only [div_one] using h

section Topological
variable [TopologicalSpace X] [TopologicalSpace Y]
  [BorelSpace X] [BorelSpace Y] [CompactSpace X] [CompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

theorem p4Q2PZ37AYL_left_log_integral
    (m : Measure X) (n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (j : X × Y → ℝ) (l : X → ℝ) (hj : Continuous j)
    (hl : Continuous l) (hp : ∀ x, 0 < l x)
    (hm : ∀ x, (∫ y, j (x,y) ∂n) = l x) :
    (∫ p, j p * Real.log (l p.1) ∂(m.prod n)) =
      ∫ x, l x * Real.log (l x) ∂m := by
  have hc : Continuous (fun p : X × Y => Real.log (l p.1)) :=
    (hl.log (fun x => (hp x).ne')).comp continuous_fst
  have hi : Integrable (fun p : X × Y => j p * Real.log (l p.1)) (m.prod n) :=
    (hj.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod (fun p : X × Y => j p * Real.log (l p.1)) hi]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integral_mul_const, hm x]

theorem p4Q2PZ37AYL_right_log_integral
    (m : Measure X) (n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (j : X × Y → ℝ) (r : Y → ℝ) (hj : Continuous j)
    (hr : Continuous r) (hp : ∀ y, 0 < r y)
    (hm : ∀ y, (∫ x, j (x,y) ∂m) = r y) :
    (∫ p, j p * Real.log (r p.2) ∂(m.prod n)) =
      ∫ y, r y * Real.log (r y) ∂n := by
  have hc : Continuous (fun p : X × Y => Real.log (r p.2)) :=
    (hr.log (fun y => (hp y).ne')).comp continuous_snd
  have hi : Integrable (fun p : X × Y => j p * Real.log (r p.2)) (m.prod n) :=
    (hj.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm (fun p : X × Y => j p * Real.log (r p.2)) hi]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [integral_mul_const, hm y]

theorem p4Q2PZ37AYL_density_chain
    (m : Measure X) (n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (j : X × Y → ℝ) (l : X → ℝ) (r : Y → ℝ)
    (hj : Continuous j) (hl : Continuous l) (hr : Continuous r)
    (hjp : ∀ p, 0 < j p) (hlp : ∀ x, 0 < l x) (hrp : ∀ y, 0 < r y)
    (hm : ∀ x, (∫ y, j (x,y) ∂n) = l x)
    (hn : ∀ y, (∫ x, j (x,y) ∂m) = r y) :
    (∫ p, j p * Real.log (j p) ∂(m.prod n)) =
      (∫ x, l x * Real.log (l x) ∂m) + (∫ y, r y * Real.log (r y) ∂n) +
        ∫ p, j p * Real.log (j p / (l p.1 * r p.2)) ∂(m.prod n) := by
  let fI : X × Y → ℝ := fun p => j p * Real.log (j p / (l p.1 * r p.2))
  let fL : X × Y → ℝ := fun p => j p * Real.log (l p.1)
  let fR : X × Y → ℝ := fun p => j p * Real.log (r p.2)
  have hq : Continuous (fun p : X × Y => l p.1 * r p.2) :=
    (hl.comp continuous_fst).mul (hr.comp continuous_snd)
  have hqp (p : X × Y) : 0 < l p.1 * r p.2 := mul_pos (hlp p.1) (hrp p.2)
  have hcI : Continuous fI := hj.mul
    ((hj.div hq (fun p => (hqp p).ne')).log
      (fun p => (div_pos (hjp p) (hqp p)).ne'))
  have hcL : Continuous fL :=
    hj.mul ((hl.log (fun x => (hlp x).ne')).comp continuous_fst)
  have hcR : Continuous fR :=
    hj.mul ((hr.log (fun y => (hrp y).ne')).comp continuous_snd)
  have hi : Integrable fI (m.prod n) :=
    hcI.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hli : Integrable fL (m.prod n) :=
    hcL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hri : Integrable fR (m.prod n) :=
    hcR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : (∫ p, fL p ∂(m.prod n)) = ∫ x, l x * Real.log (l x) ∂m :=
    p4Q2PZ37AYL_left_log_integral m n j l hj hl hlp hm
  have hR : (∫ p, fR p ∂(m.prod n)) = ∫ y, r y * Real.log (r y) ∂n :=
    p4Q2PZ37AYL_right_log_integral m n j r hj hr hrp hn
  calc
    _ = ∫ p, (fI p + fL p) + fR p ∂(m.prod n) := by
      apply integral_congr_ae
      filter_upwards [] with p
      dsimp [fI,fL,fR]
      rw [Real.log_div (hjp p).ne' (hqp p).ne',
        Real.log_mul (hlp p.1).ne' (hrp p.2).ne']
      ring
    _ = _ := by
      have hIL : (∫ p, fI p + fL p ∂(m.prod n)) =
          (∫ p, fI p ∂(m.prod n)) + ∫ p, fL p ∂(m.prod n) :=
        integral_add hi hli
      have hILR : (∫ p, (fI p + fL p) + fR p ∂(m.prod n)) =
          (∫ p, fI p + fL p ∂(m.prod n)) + ∫ p, fR p ∂(m.prod n) :=
        integral_add (hi.add hli) hri
      rw [hILR,hIL,hL,hR]
      change (∫ p, fI p ∂(m.prod n)) + _ + _ = _ + _ + (∫ p, fI p ∂(m.prod n))
      ring
end Topological
end General

section Physical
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
local notation "RH" => p4Q2PZ37AYI_haar
local notation "Joint" => p4Q2PZ37AYJ_joint
local notation "Marg" => p4Q2PZ37AYJ_marginal
local notation "J" => p4Q2PZ37AYJ_joint_density
local notation "L" => p4Q2PZ37AYJ_left_density
local notation "R" => p4Q2PZ37AYJ_right_density
local notation "Q" => p4Q2PZ37AYJ_product_density
local notation "MI" => p4Q2PZ37AYJ_mutual_information

theorem p4Q2PZ37AYL_regional_chain (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    klDiv (Joint beta D E) ((RH D).prod (RH E)) ≠ ⊤ ∧
    klDiv (Marg beta D) (RH D) ≠ ⊤ ∧
    klDiv (Marg beta E) (RH E) ≠ ⊤ ∧ MI beta D E ≠ ⊤ ∧
    (klDiv (Joint beta D E) ((RH D).prod (RH E))).toReal =
      (klDiv (Marg beta D) (RH D)).toReal +
      (klDiv (Marg beta E) (RH E)).toReal + (MI beta D E).toReal := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  let j := J beta D E A
  let l := L beta D E A
  let r := R beta D E A
  let q := Q beta D E A
  have hj : Continuous j := p4Q2PZ37AYJ_joint_density_cont beta D E hDE A
  have hl : Continuous l := p4Q2PZ37AYJ_left_density_cont beta D E hDE A
  have hr : Continuous r := p4Q2PZ37AYJ_right_density_cont beta D E hDE A
  have hq : Continuous q := (hl.comp continuous_fst).mul (hr.comp continuous_snd)
  have hjp : ∀ p, 0 < j p := p4Q2PZ37AYJ_joint_density_pos beta D E hDE A
  have hlp : ∀ x, 0 < l x := p4Q2PZ37AYJ_left_density_pos beta D E hDE A
  have hrp : ∀ y, 0 < r y := p4Q2PZ37AYJ_right_density_pos beta D E hDE A
  have hqp (p : (D → G) × (E → G)) : 0 < q p := mul_pos (hlp p.1) (hrp p.2)
  have hJ := p4Q2PZ37AYL_density_entropy ((RH D).prod (RH E)) (Joint beta D E)
    j hj hjp (p4Q2PZ37AYJ_joint_measure_eq beta D E hDE A)
  have hL := p4Q2PZ37AYL_density_entropy (RH D) (Marg beta D)
    l hl hlp (p4Q2PZ37AYJ_left_measure_eq beta D E hDE A)
  have hR := p4Q2PZ37AYL_density_entropy (RH E) (Marg beta E)
    r hr hrp (p4Q2PZ37AYJ_right_measure_eq beta D E hDE A)
  have hI := p4Q2PZ37AYL_density_kl_real ((RH D).prod (RH E)) (Joint beta D E)
    ((Marg beta D).prod (Marg beta E)) j q hj hq hjp hqp
    (p4Q2PZ37AYJ_joint_measure_eq beta D E hDE A)
    (p4Q2PZ37AYJ_product_measure_eq beta D E hDE A)
  refine ⟨hJ.1,hL.1,hR.1,hI.1,?_⟩
  unfold p4Q2PZ37AYJ_mutual_information
  rw [hJ.2,hL.2,hR.2,hI.2]
  exact p4Q2PZ37AYL_density_chain (RH D) (RH E) j l r hj hl hr hjp hlp hrp
    (p4Q2PZ37AYJ_left_density_integral beta D E A)
    (p4Q2PZ37AYJ_right_density_integral beta D E A)

theorem p4Q2PZ37AYL_entropy_excess (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    (klDiv (Joint beta D E) ((RH D).prod (RH E))).toReal -
      ((klDiv (Marg beta D) (RH D)).toReal +
        (klDiv (Marg beta E) (RH E)).toReal) = (MI beta D E).toReal := by
  rw [(p4Q2PZ37AYL_regional_chain beta D E hDE A).2.2.2.2]
  ring

theorem p4Q2PZ37AYL_entropy_additive_iff (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    (klDiv (Joint beta D E) ((RH D).prod (RH E))).toReal =
      (klDiv (Marg beta D) (RH D)).toReal + (klDiv (Marg beta E) (RH E)).toReal ↔
    Joint beta D E = (Marg beta D).prod (Marg beta E) := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  have h := p4Q2PZ37AYL_entropy_excess beta D E hDE A
  have hf := p4Q2PZ37AYJ_mutual_information_finite beta D E hDE A
  constructor
  · intro he
    have hz : (MI beta D E).toReal = 0 := by linarith
    have hz' : MI beta D E = 0 := by
      calc
        _ = ENNReal.ofReal (MI beta D E).toReal := (ENNReal.ofReal_toReal hf).symm
        _ = 0 := by rw [hz]; simp
    exact klDiv_eq_zero_iff.mp hz'
  · intro he
    have hz : MI beta D E = 0 := klDiv_eq_zero_iff.mpr he
    rw [hz,ENNReal.toReal_zero] at h
    linarith

theorem p4Q2PZ37AYL_additive_energy_integral (beta : ℝ) (D E : Finset (Edge n))
    (eD : (D → G) → ℝ) (eE : (E → G) → ℝ)
    (hD : Continuous eD) (hE : Continuous eE) :
    (∫ p, eD p.1 + eE p.2 ∂(Joint beta D E)) =
      (∫ x, eD x ∂(Marg beta D)) + ∫ y, eE y ∂(Marg beta E) := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  have h1 : Integrable (fun p : (D → G) × (E → G) => eD p.1) (Joint beta D E) :=
    (hD.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun p : (D → G) × (E → G) => eE p.2) (Joint beta D E) :=
    (hE.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add h1 h2, ← p4Q2PZ37AYJ_joint_fst beta D E,
    ← p4Q2PZ37AYJ_joint_snd beta D E,
    integral_map measurable_fst.aemeasurable hD.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hE.aestronglyMeasurable]

theorem p4Q2PZ37AYL_additive_free_energy (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg)
    (eD : (D → G) → ℝ) (eE : (E → G) → ℝ)
    (hD : Continuous eD) (hE : Continuous eE) :
    (∫ p, eD p.1 + eE p.2 ∂(Joint beta D E)) +
      (klDiv (Joint beta D E) ((RH D).prod (RH E))).toReal =
    ((∫ x, eD x ∂(Marg beta D)) + (klDiv (Marg beta D) (RH D)).toReal) +
    ((∫ y, eE y ∂(Marg beta E)) + (klDiv (Marg beta E) (RH E)).toReal) +
      (MI beta D E).toReal := by
  rw [p4Q2PZ37AYL_additive_energy_integral beta D E eD eE hD hE,
    (p4Q2PZ37AYL_regional_chain beta D E hDE A).2.2.2.2]
  ring

theorem p4Q2PZ37AYL_entropy_exponential (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (A : Cfg)
    (d : ℕ) (hsep : p4Q2PZ37AXT_separated D E d) :
    0 ≤ (klDiv (Joint beta D E) ((RH D).prod (RH E))).toReal -
      ((klDiv (Marg beta D) (RH D)).toReal + (klDiv (Marg beta E) (RH E)).toReal) ∧
    (klDiv (Joint beta D E) ((RH D).prod (RH E))).toReal -
      ((klDiv (Marg beta D) (RH D)).toReal + (klDiv (Marg beta E) (RH E)).toReal) ≤
      (4*((p4Q2PZ37AXU_anchorFaces D).card : ℝ)*(alpha/21))^2 *
        Real.exp (4*((p4Q2PZ37AXU_anchorFaces D).card : ℝ)*(alpha/21)) *
        Real.exp (-2*eta*(d : ℝ)) := by
  rw [p4Q2PZ37AYL_entropy_excess beta D E hDE A]
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  have h := p4Q2PZ37AYJ_mutual_information_exponential beta eta alpha ha he hb D E hDE A d hsep
  have hf := p4Q2PZ37AYJ_mutual_information_finite beta D E hDE A
  have hr := (ENNReal.toReal_le_toReal hf ENNReal.ofReal_ne_top).2 h
  rw [ENNReal.toReal_ofReal (by positivity)] at hr
  exact hr
end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_weighted_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_density_kl_real
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_density_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_left_log_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_right_log_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_density_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_regional_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_entropy_excess
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_entropy_additive_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_additive_energy_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_additive_free_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYL_entropy_exponential
