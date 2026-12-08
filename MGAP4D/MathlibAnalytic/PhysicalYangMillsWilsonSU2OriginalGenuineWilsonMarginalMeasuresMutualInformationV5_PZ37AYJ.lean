import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRegionalInformationTransportV5_PZ37AYI
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic

/-! Genuine finite-region Wilson joint and marginal measures, and measure-theoretic
mutual information. The reference laws are actual projected Gibbs measures.
Positive continuous densities identify the measures, their product, and the
Radon--Nikodym logarithm. The inherited strong-coupling condition is used only
for the final information bound. No continuum or spectral-gap claim. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section General
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def p4Q2PZ37AYJ_weighted (m : Measure X) (j : X → ℝ) : Measure X :=
  m.withDensity (fun x => ENNReal.ofReal (j x))
local notation "WD" => p4Q2PZ37AYJ_weighted

theorem p4Q2PZ37AYJ_weighted_finite (m : Measure X) (j : X → ℝ)
    (hj : Integrable j m) (hp : ∀ x, 0 ≤ j x) : IsFiniteMeasure (WD m j) := by
  unfold p4Q2PZ37AYJ_weighted
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all m hp)]
  exact ENNReal.ofReal_ne_top

theorem p4Q2PZ37AYJ_weighted_integral (m : Measure X) (j f : X → ℝ)
    (hj : Measurable j) (hp : ∀ x, 0 ≤ j x) :
    (∫ x, f x ∂(WD m j)) = ∫ x, j x * f x ∂m := by
  unfold p4Q2PZ37AYJ_weighted
  rw [integral_withDensity_eq_integral_toReal_smul hj.ennreal_ofReal
    (ae_of_all m (fun x => ENNReal.ofReal_lt_top)) f]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal (hp x), smul_eq_mul]

theorem p4Q2PZ37AYJ_weighted_prod (m : Measure X) (n : Measure Y)
    [SFinite m] [SFinite n] (l : X → ℝ) (r : Y → ℝ)
    (hl : Measurable l) (hr : Measurable r) (hlp : ∀ x, 0 ≤ l x) :
    (WD m l).prod (WD n r) = WD (m.prod n) (fun p => l p.1 * r p.2) := by
  unfold p4Q2PZ37AYJ_weighted
  rw [prod_withDensity hl.ennreal_ofReal hr.ennreal_ofReal]
  congr 1
  funext p
  rw [ENNReal.ofReal_mul (hlp p.1)]

section Topological
variable [TopologicalSpace X] [TopologicalSpace Y]
  [BorelSpace X] [BorelSpace Y] [CompactSpace X] [CompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

theorem p4Q2PZ37AYJ_fst_density [HasOuterApproxClosed X]
    (m : Measure X) (n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (j : X × Y → ℝ) (l : X → ℝ)
    (hj : Continuous j) (hl : Continuous l)
    (hjp : ∀ p, 0 ≤ j p) (hlp : ∀ x, 0 ≤ l x)
    (h : ∀ x, (∫ y, j (x,y) ∂n) = l x) :
    Measure.map Prod.fst (WD (m.prod n) j) = WD m l := by
  letI : IsFiniteMeasure (WD (m.prod n) j) :=
    p4Q2PZ37AYJ_weighted_finite _ _ (hj.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hjp
  letI : IsFiniteMeasure (WD m l) :=
    p4Q2PZ37AYJ_weighted_finite _ _ (hl.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hlp
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : X × Y → ℝ := fun p => f p.1
  have hF : Continuous F := f.continuous.comp continuous_fst
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  change (∫ p, F p ∂(WD (m.prod n) j)) = _
  rw [p4Q2PZ37AYJ_weighted_integral _ _ _ hj.measurable hjp,
      p4Q2PZ37AYJ_weighted_integral _ _ _ hl.measurable hlp]
  have hmul : Integrable (fun p : X × Y => j p * F p) (m.prod n) :=
    (hj.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod (fun p : X × Y => j p * F p) hmul]
  apply integral_congr_ae
  filter_upwards [] with x
  change (∫ y, j (x,y) * f x ∂n) = l x * f x
  rw [integral_mul_const, h x]

theorem p4Q2PZ37AYJ_snd_density [HasOuterApproxClosed Y]
    (m : Measure X) (n : Measure Y) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (j : X × Y → ℝ) (r : Y → ℝ)
    (hj : Continuous j) (hr : Continuous r)
    (hjp : ∀ p, 0 ≤ j p) (hrp : ∀ y, 0 ≤ r y)
    (h : ∀ y, (∫ x, j (x,y) ∂m) = r y) :
    Measure.map Prod.snd (WD (m.prod n) j) = WD n r := by
  letI : IsFiniteMeasure (WD (m.prod n) j) :=
    p4Q2PZ37AYJ_weighted_finite _ _ (hj.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hjp
  letI : IsFiniteMeasure (WD n r) :=
    p4Q2PZ37AYJ_weighted_finite _ _ (hr.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hrp
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : X × Y → ℝ := fun p => f p.2
  have hF : Continuous F := f.continuous.comp continuous_snd
  rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
  change (∫ p, F p ∂(WD (m.prod n) j)) = _
  rw [p4Q2PZ37AYJ_weighted_integral _ _ _ hj.measurable hjp,
      p4Q2PZ37AYJ_weighted_integral _ _ _ hr.measurable hrp]
  have hmul : Integrable (fun p : X × Y => j p * F p) (m.prod n) :=
    (hj.mul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm (fun p : X × Y => j p * F p) hmul]
  apply integral_congr_ae
  filter_upwards [] with y
  change (∫ x, j (x,y) * f y ∂m) = r y * f y
  rw [integral_mul_const, h y]

end Topological

theorem p4Q2PZ37AYJ_density_kl [TopologicalSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X]
    (base m q : Measure X) [IsFiniteMeasure base]
    [IsProbabilityMeasure m] [IsProbabilityMeasure q]
    (j k : X → ℝ) (hj : Continuous j) (hk : Continuous k)
    (hjp : ∀ x, 0 < j x) (hkp : ∀ x, 0 < k x)
    (hm : m = WD base j) (hq : q = WD base k) :
    klDiv m q = ENNReal.ofReal (∫ x, j x * Real.log (j x / k x) ∂base) := by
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
  rw [klDiv_of_ac_of_integrable hmq hi,hv]
  simp [measureReal_def]
end General

section Physical
local notation "WD" => p4Q2PZ37AYJ_weighted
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
local notation "Restr" => p4Q2PZ37AYI_restrict
local notation "Proj" => p4Q2PZ37AYI_projection
local notation "Mu" => p4Q2PZ37AYA_gibbs
local notation "RK" => p4Q2PZ37AYI_kernel
local notation "RZ" => p4Q2PZ37AYI_mass
local notation "RL" => p4Q2PZ37AYI_left
local notation "RR" => p4Q2PZ37AYI_right

def p4Q2PZ37AYJ_joint (beta : ℝ) (D E : Finset (Edge n)) :
    Measure ((D → G) × (E → G)) := Measure.map (Proj D E) (Mu n beta)

def p4Q2PZ37AYJ_marginal (beta : ℝ) (D : Finset (Edge n)) :
    Measure (D → G) := Measure.map (Restr D) (Mu n beta)
local notation "Joint" => p4Q2PZ37AYJ_joint
local notation "Marg" => p4Q2PZ37AYJ_marginal

theorem p4Q2PZ37AYJ_joint_probability (beta : ℝ) (D E : Finset (Edge n)) :
    IsProbabilityMeasure (Joint beta D E) := by
  letI := p4Q2PZ37AYA_gibbs_probability n beta
  unfold p4Q2PZ37AYJ_joint
  exact Measure.isProbabilityMeasure_map (p4Q2PZ37AYI_projection_cont D E).measurable.aemeasurable

theorem p4Q2PZ37AYJ_marginal_probability (beta : ℝ) (D : Finset (Edge n)) :
    IsProbabilityMeasure (Marg beta D) := by
  letI := p4Q2PZ37AYA_gibbs_probability n beta
  unfold p4Q2PZ37AYJ_marginal
  exact Measure.isProbabilityMeasure_map (p4Q2PZ37AYI_restrict_cont D).measurable.aemeasurable

theorem p4Q2PZ37AYJ_joint_fst (beta : ℝ) (D E : Finset (Edge n)) :
    Measure.map Prod.fst (Joint beta D E) = Marg beta D := by
  unfold p4Q2PZ37AYJ_joint p4Q2PZ37AYJ_marginal
  exact Measure.map_map measurable_fst (p4Q2PZ37AYI_projection_cont D E).measurable

theorem p4Q2PZ37AYJ_joint_snd (beta : ℝ) (D E : Finset (Edge n)) :
    Measure.map Prod.snd (Joint beta D E) = Marg beta E := by
  unfold p4Q2PZ37AYJ_joint p4Q2PZ37AYJ_marginal
  exact Measure.map_map measurable_snd (p4Q2PZ37AYI_projection_cont D E).measurable

def p4Q2PZ37AYJ_joint_density (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg)
    (p : (D → G) × (E → G)) : ℝ := RK beta D E A p / RZ beta D E A
def p4Q2PZ37AYJ_left_density (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg)
    (x : D → G) : ℝ := RL beta D E A x / RZ beta D E A
def p4Q2PZ37AYJ_right_density (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg)
    (y : E → G) : ℝ := RR beta D E A y / RZ beta D E A
local notation "J" => p4Q2PZ37AYJ_joint_density
local notation "L" => p4Q2PZ37AYJ_left_density
local notation "R" => p4Q2PZ37AYJ_right_density

theorem p4Q2PZ37AYJ_mass_pos (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) : 0 < RZ beta D E A := by
  rw [p4Q2PZ37AYI_normalizer beta D E hDE A]
  exact p4Q2PZ37AXV_normalizer_pos (n := n) beta

theorem p4Q2PZ37AYJ_joint_density_cont (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) : Continuous (J beta D E A) :=
  (p4Q2PZ37AYI_kernel_cont beta D E hDE A).div_const _

theorem p4Q2PZ37AYJ_joint_density_pos (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) (p : (D → G) × (E → G)) :
    0 < J beta D E A p :=
  div_pos (p4Q2PZ37AYI_kernel_pos beta D E A p) (p4Q2PZ37AYJ_mass_pos beta D E hDE A)

theorem p4Q2PZ37AYJ_left_density_cont (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) : Continuous (L beta D E A) := by
  have h : Continuous (RL beta D E A) :=
    p4Q2PZ37AXW_continuous_parameter_integral (RH E) _ (p4Q2PZ37AYI_kernel_cont beta D E hDE A)
  exact h.div_const _

theorem p4Q2PZ37AYJ_right_density_cont (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) : Continuous (R beta D E A) := by
  have hk : Continuous (RK beta D E A) := p4Q2PZ37AYI_kernel_cont beta D E hDE A
  have h : Continuous (RR beta D E A) :=
    p4Q2PZ37AXW_continuous_parameter_integral (RH D) _
      (hk.comp (continuous_snd.prodMk continuous_fst))
  exact h.div_const _

theorem p4Q2PZ37AYJ_left_density_integral (beta : ℝ) (D E : Finset (Edge n))
    (A : Cfg) (x : D → G) : (∫ y, J beta D E A (x,y) ∂(RH E)) = L beta D E A x := by
  unfold p4Q2PZ37AYJ_joint_density p4Q2PZ37AYJ_left_density p4Q2PZ37AYI_left
  exact integral_div _ _

theorem p4Q2PZ37AYJ_right_density_integral (beta : ℝ) (D E : Finset (Edge n))
    (A : Cfg) (y : E → G) : (∫ x, J beta D E A (x,y) ∂(RH D)) = R beta D E A y := by
  unfold p4Q2PZ37AYJ_joint_density p4Q2PZ37AYJ_right_density p4Q2PZ37AYI_right
  exact integral_div _ _

theorem p4Q2PZ37AYJ_left_density_pos (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) (x : D → G) : 0 < L beta D E A x := by
  rw [← p4Q2PZ37AYJ_left_density_integral]
  exact p4Q2PZ37AYH_positive_integral (RH E) _ ((p4Q2PZ37AYJ_joint_density_cont beta D E hDE A).comp
    (continuous_const.prodMk continuous_id)) (fun y => p4Q2PZ37AYJ_joint_density_pos beta D E hDE A (x,y))

theorem p4Q2PZ37AYJ_right_density_pos (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) (y : E → G) : 0 < R beta D E A y := by
  rw [← p4Q2PZ37AYJ_right_density_integral]
  exact p4Q2PZ37AYH_positive_integral (RH D) _ ((p4Q2PZ37AYJ_joint_density_cont beta D E hDE A).comp
    (continuous_id.prodMk continuous_const)) (fun x => p4Q2PZ37AYJ_joint_density_pos beta D E hDE A (x,y))

theorem p4Q2PZ37AYJ_joint_measure_eq (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    Joint beta D E = WD ((RH D).prod (RH E)) (J beta D E A) := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  let j := J beta D E A
  let m := (RH D).prod (RH E)
  have hj : Continuous j := p4Q2PZ37AYJ_joint_density_cont beta D E hDE A
  have hp (p : (D → G) × (E → G)) : 0 ≤ j p :=
    (p4Q2PZ37AYJ_joint_density_pos beta D E hDE A p).le
  letI : IsFiniteMeasure (WD m j) := p4Q2PZ37AYJ_weighted_finite m j
    (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hp
  change Joint beta D E = WD m j
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hproj := (p4Q2PZ37AYI_projection_cont D E).measurable
  change (∫ p, f p ∂(Measure.map (Proj D E) (Mu n beta))) = _
  rw [integral_map hproj.aemeasurable f.continuous.aestronglyMeasurable,
      p4Q2PZ37AYJ_weighted_integral m j _ hj.measurable hp,
      p4Q2PZ37AYI_joint_moment beta D E hDE A f f.continuous]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards [] with p
  change f p * RK beta D E A p / RZ beta D E A = (RK beta D E A p / RZ beta D E A) * f p
  ring

theorem p4Q2PZ37AYJ_left_measure_eq (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    Marg beta D = WD (RH D) (L beta D E A) := by
  rw [← p4Q2PZ37AYJ_joint_fst beta D E,p4Q2PZ37AYJ_joint_measure_eq beta D E hDE A]
  exact p4Q2PZ37AYJ_fst_density (RH D) (RH E) _ _
    (p4Q2PZ37AYJ_joint_density_cont beta D E hDE A)
    (p4Q2PZ37AYJ_left_density_cont beta D E hDE A)
    (fun p => (p4Q2PZ37AYJ_joint_density_pos beta D E hDE A p).le)
    (fun x => (p4Q2PZ37AYJ_left_density_pos beta D E hDE A x).le)
    (p4Q2PZ37AYJ_left_density_integral beta D E A)

theorem p4Q2PZ37AYJ_right_measure_eq (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    Marg beta E = WD (RH E) (R beta D E A) := by
  rw [← p4Q2PZ37AYJ_joint_snd beta D E,p4Q2PZ37AYJ_joint_measure_eq beta D E hDE A]
  exact p4Q2PZ37AYJ_snd_density (RH D) (RH E) _ _
    (p4Q2PZ37AYJ_joint_density_cont beta D E hDE A)
    (p4Q2PZ37AYJ_right_density_cont beta D E hDE A)
    (fun p => (p4Q2PZ37AYJ_joint_density_pos beta D E hDE A p).le)
    (fun y => (p4Q2PZ37AYJ_right_density_pos beta D E hDE A y).le)
    (p4Q2PZ37AYJ_right_density_integral beta D E A)

def p4Q2PZ37AYJ_product_density (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg)
    (p : (D → G) × (E → G)) : ℝ := L beta D E A p.1 * R beta D E A p.2
local notation "Q" => p4Q2PZ37AYJ_product_density

theorem p4Q2PZ37AYJ_product_measure_eq (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    (Marg beta D).prod (Marg beta E) = WD ((RH D).prod (RH E)) (Q beta D E A) := by
  rw [p4Q2PZ37AYJ_left_measure_eq beta D E hDE A,p4Q2PZ37AYJ_right_measure_eq beta D E hDE A]
  exact p4Q2PZ37AYJ_weighted_prod (RH D) (RH E) _ _
    (p4Q2PZ37AYJ_left_density_cont beta D E hDE A).measurable
    (p4Q2PZ37AYJ_right_density_cont beta D E hDE A).measurable
    (fun x => (p4Q2PZ37AYJ_left_density_pos beta D E hDE A x).le)

def p4Q2PZ37AYJ_mutual_information (beta : ℝ) (D E : Finset (Edge n)) : ℝ≥0∞ :=
  klDiv (Joint beta D E) ((Marg beta D).prod (Marg beta E))

theorem p4Q2PZ37AYJ_mutual_information_eq (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    p4Q2PZ37AYJ_mutual_information beta D E =
      ENNReal.ofReal (p4Q2PZ37AYI_information beta D E A) := by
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
  have hqp (p : (D → G) × (E → G)) : 0 < q p :=
    mul_pos (p4Q2PZ37AYJ_left_density_pos beta D E hDE A p.1)
      (p4Q2PZ37AYJ_right_density_pos beta D E hDE A p.2)
  unfold p4Q2PZ37AYJ_mutual_information
  rw [p4Q2PZ37AYJ_density_kl ((RH D).prod (RH E)) (Joint beta D E)
    ((Marg beta D).prod (Marg beta E)) j q hj hq hjp hqp
    (p4Q2PZ37AYJ_joint_measure_eq beta D E hDE A)
    (p4Q2PZ37AYJ_product_measure_eq beta D E hDE A)]
  congr 1
  unfold p4Q2PZ37AYI_information
  apply integral_congr_ae
  filter_upwards [] with p
  change (RK beta D E A p / RZ beta D E A) *
    Real.log ((RK beta D E A p / RZ beta D E A) /
      ((RL beta D E A p.1 / RZ beta D E A) * (RR beta D E A p.2 / RZ beta D E A))) = _
  rw [div_mul_div_comm]

theorem p4Q2PZ37AYJ_mutual_information_finite (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) : p4Q2PZ37AYJ_mutual_information beta D E ≠ ∞ := by
  rw [p4Q2PZ37AYJ_mutual_information_eq beta D E hDE A]
  exact ENNReal.ofReal_ne_top

theorem p4Q2PZ37AYJ_mutual_information_exponential (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (A : Cfg)
    (d : ℕ) (hsep : p4Q2PZ37AXT_separated D E d) :
    p4Q2PZ37AYJ_mutual_information beta D E ≤
      ENNReal.ofReal ((4*((p4Q2PZ37AXU_anchorFaces D).card : ℝ)*(alpha/21))^2 *
        Real.exp (4*((p4Q2PZ37AXU_anchorFaces D).card : ℝ)*(alpha/21))*Real.exp (-2*eta*(d : ℝ))) := by
  rw [p4Q2PZ37AYJ_mutual_information_eq beta D E hDE A]
  exact ENNReal.ofReal_le_ofReal (p4Q2PZ37AYI_information_exponential beta eta alpha ha he hb D E hDE A d hsep).2
end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_weighted_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_weighted_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_weighted_prod
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_fst_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_snd_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_density_kl
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_marginal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_joint_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_marginal_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_joint_fst
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_joint_snd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_joint_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_left_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_right_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_mass_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_joint_density_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_joint_density_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_left_density_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_right_density_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_left_density_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_right_density_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_left_density_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_right_density_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_joint_measure_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_left_measure_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_right_measure_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_product_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_product_measure_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_mutual_information
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_mutual_information_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_mutual_information_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYJ_mutual_information_exponential
