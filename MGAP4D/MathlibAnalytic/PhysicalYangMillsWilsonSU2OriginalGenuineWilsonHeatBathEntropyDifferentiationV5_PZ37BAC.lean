import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonHeatBathEntropyConvergenceV5_PZ37BAB
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-! Genuine Gibbs L2 entropy differentiation along the Wilson heat-bath semigroup.
The quadratic Taylor bound on a positive order interval gives a relative
Frechet derivative without assuming a pointwise differentiable representative.
At zero the time derivative is within nonnegative times. At positive times
it is an ordinary derivative. No entropy-production lower bound,
approximate tensorization, MLSI or physical continuum gap is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "One" => p4Q2PZ37AZT_oneL2
local notation "Mean" => p4Q2PZ37BAB_mean
local notation "Gen" => p4Q2PZ37AZU_generator
local notation "T" => p4Q2PZ37BAA_semigroup
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "Rem" => p4Q2PZ37BAB_remainder
local notation "Ent" => p4Q2PZ37AZY_entropy
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bacProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def p4Q2PZ37BAC_box (mu : Measure Cfg) (a b : ℝ) : Set (H mu) :=
  {u | (∀ᵐ U ∂mu, a ≤ u U) ∧ (∀ᵐ U ∂mu, u U ≤ b)}
local notation "Box" => p4Q2PZ37BAC_box

def p4Q2PZ37BAC_potential (mu : Measure Cfg) (u : H mu) : ℝ :=
  ∫ U, Phi (u U) ∂mu
local notation "Pot" => p4Q2PZ37BAC_potential

theorem p4Q2PZ37BAC_log_memLp (mu : Measure Cfg) [IsFiniteMeasure mu]
    (a b : ℝ) (ha : 0 < a) (u : H mu) (hu : u ∈ Box mu a b) :
    MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) mu := by
  have hm : AEStronglyMeasurable (fun U => Real.log (u U)) mu :=
    (Real.measurable_log.comp_aemeasurable (Lp.aestronglyMeasurable u).aemeasurable).aestronglyMeasurable
  apply memLp_of_bounded (a := Real.log a) (b := Real.log b) _ hm
  filter_upwards [hu.1,hu.2] with U h1 h2
  exact ⟨Real.log_le_log ha h1,Real.log_le_log (ha.trans_le h1) h2⟩

def p4Q2PZ37BAC_logL2 (mu : Measure Cfg) (u : H mu)
    (h : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) mu) : H mu :=
  h.toLp (fun U => Real.log (u U))
local notation "Log" => p4Q2PZ37BAC_logL2

theorem p4Q2PZ37BAC_log_ae (mu : Measure Cfg) (u : H mu)
    (h : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) mu) :
    ∀ᵐ U ∂mu, Log mu u h U = Real.log (u U) :=
  h.coeFn_toLp

theorem p4Q2PZ37BAC_sub_ae (mu : Measure Cfg) (u v : H mu) :
    ∀ᵐ U ∂mu, (v-u) U = v U-u U := by
  filter_upwards [Lp.coeFn_sub v u] with U hU
  exact hU

theorem p4Q2PZ37BAC_sub_square (mu : Measure Cfg) (u v : H mu) :
    ‖v-u‖^2 = ∫ U, (v U-u U)^2 ∂mu := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [p4Q2PZ37BAC_sub_ae mu u v] with U hU
  rw [hU]
  change (v U-u U)*(v U-u U) = (v U-u U)^2
  ring

theorem p4Q2PZ37BAC_log_pairing (mu : Measure Cfg) (u v : H mu)
    (h : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) mu) :
    Integrable (fun U => v U*Real.log (u U)) mu ∧
      ⟪Log mu u h,v⟫_ℝ = ∫ U, v U*Real.log (u U) ∂mu := by
  have he : (fun U => ⟪Log mu u h U,v U⟫_ℝ) =ᵐ[mu]
      (fun U => v U*Real.log (u U)) := by
    filter_upwards [p4Q2PZ37BAC_log_ae mu u h] with U hU
    rw [hU]
    rfl
  exact ⟨(L2.integrable_inner (Log mu u h) v).congr he,
    (L2.inner_def _ _).trans (integral_congr_ae he)⟩

theorem p4Q2PZ37BAC_score_ae (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A))
    (h : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    ∀ᵐ U ∂Single beta S A, (One beta S A+Log (Single beta S A) u h) U =
      1+Real.log (u U) := by
  filter_upwards [Lp.coeFn_add (One beta S A) (Log (Single beta S A) u h),
    p4Q2PZ37BAB_one_ae beta S A,p4Q2PZ37BAC_log_ae (Single beta S A) u h] with U h1 h2 h3
  change (One beta S A+Log (Single beta S A) u h) U =
    One beta S A U+Log (Single beta S A) u h U at h1
  rw [h1,h2,h3]

theorem p4Q2PZ37BAC_potential_remainder (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u v : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) (hv : v ∈ Box (Single beta S A) a b)
    (h : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    0 ≤ Pot (Single beta S A) v-Pot (Single beta S A) u-
      ⟪One beta S A+Log (Single beta S A) u h,v-u⟫_ℝ ∧
    Pot (Single beta S A) v-Pot (Single beta S A) u-
      ⟪One beta S A+Log (Single beta S A) u h,v-u⟫_ℝ ≤ (a⁻¹/2)*‖v-u‖^2 := by
  let mu := Single beta S A
  let q := One beta S A+Log mu u h
  have hiu := (p4Q2PZ37BAB_entropy_bounds beta S A u a ha hu.1).1
  have hiv := (p4Q2PZ37BAB_entropy_bounds beta S A v a ha hv.1).1
  have he : (fun U => ⟪q U,(v-u) U⟫_ℝ) =ᵐ[mu]
      (fun U => (1+Real.log (u U))*(v U-u U)) := by
    filter_upwards [p4Q2PZ37BAC_score_ae beta S A u h,
      p4Q2PZ37BAC_sub_ae mu u v] with U h1 h2
    change q U = 1+Real.log (u U) at h1
    rw [h1,h2]
    change (v U-u U)*(1+Real.log (u U)) = (1+Real.log (u U))*(v U-u U)
    exact mul_comm _ _
  have hlin : Integrable (fun U => (1+Real.log (u U))*(v U-u U)) mu :=
    (L2.integrable_inner q (v-u)).congr he
  have hpair : ⟪q,v-u⟫_ℝ = ∫ U, (1+Real.log (u U))*(v U-u U) ∂mu :=
    (L2.inner_def _ _).trans (integral_congr_ae he)
  have hr : Integrable (fun U => Rem (v U) (u U)) mu :=
    (hiv.sub hiu).sub hlin
  have hsq : Integrable (fun U => (v U-u U)^2) mu := by
    apply (Lp.memLp (v-u)).integrable_sq.congr
    filter_upwards [p4Q2PZ37BAC_sub_ae mu u v] with U hU
    rw [hU]
  have hupper := hsq.const_mul (a⁻¹/2)
  have hrem : (∫ U, Rem (v U) (u U) ∂mu) =
      Pot mu v-Pot mu u-⟪q,v-u⟫_ℝ := by
    change (∫ U, (Phi (v U)-Phi (u U))-(1+Real.log (u U))*(v U-u U) ∂mu) =
      (∫ U, Phi (v U) ∂mu)-(∫ U, Phi (u U) ∂mu)-⟪q,v-u⟫_ℝ
    have hs : (∫ U, (Phi (v U)-Phi (u U))-(1+Real.log (u U))*(v U-u U) ∂mu) =
        (∫ U, Phi (v U)-Phi (u U) ∂mu) -
          (∫ U, (1+Real.log (u U))*(v U-u U) ∂mu) :=
      integral_sub (hiv.sub hiu) hlin
    rw [hs,integral_sub hiv hiu,hpair]
  change 0 ≤ Pot mu v-Pot mu u-⟪q,v-u⟫_ℝ ∧
    Pot mu v-Pot mu u-⟪q,v-u⟫_ℝ ≤ (a⁻¹/2)*‖v-u‖^2
  rw [← hrem,p4Q2PZ37BAC_sub_square mu u v]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hu.1,hv.1] with U h1 h2
    exact (p4Q2PZ37BAB_remainder_bounds a (v U) (u U) ha h2 h1).1
  · have hh := integral_mono_ae hr hupper (by
      filter_upwards [hu.1,hv.1] with U h1 h2
      exact (p4Q2PZ37BAB_remainder_bounds a (v U) (u U) ha h2 h1).2)
    rw [integral_const_mul] at hh
    exact hh

theorem p4Q2PZ37BAC_potential_fderiv (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b)
    (h : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    HasFDerivWithinAt (Pot (Single beta S A))
      (innerSL ℝ (One beta S A+Log (Single beta S A) u h)) (Box (Single beta S A) a b) u := by
  let mu := Single beta S A
  let q := One beta S A+Log mu u h
  let R : H mu → ℝ := fun v => Pot mu v-Pot mu u-⟪q,v-u⟫_ℝ
  rw [hasFDerivWithinAt_iff_isLittleO]
  change R =o[𝓝[Box mu a b] u] (fun v => v-u)
  have hb : R =O[𝓝[Box mu a b] u] (fun v => ‖v-u‖^2) := by
    refine IsBigO.of_bound (a⁻¹/2) ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hh := p4Q2PZ37BAC_potential_remainder beta S A a b ha u v hu hv h
    change 0 ≤ R v ∧ R v ≤ (a⁻¹/2)*‖v-u‖^2 at hh
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hh.2
  exact hb.trans_isLittleO ((isLittleO_pow_sub_sub u (m := 2) (by decide)).mono nhdsWithin_le_nhds)

def p4Q2PZ37BAC_dissipation (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) : ℝ :=
  -(∫ U, Gen beta S A u U * Real.log (u U) ∂Single beta S A)
local notation "Diss" => p4Q2PZ37BAC_dissipation

theorem p4Q2PZ37BAC_dissipation_pairing (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A))
    (h : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    Integrable (fun U => Gen beta S A u U * Real.log (u U)) (Single beta S A) ∧
      ⟪One beta S A+Log (Single beta S A) u h,Gen beta S A u⟫_ℝ =
        -Diss beta S A u := by
  have hp := p4Q2PZ37BAC_log_pairing (Single beta S A) u (Gen beta S A u) h
  refine ⟨hp.1,?_⟩
  rw [inner_add_left,p4Q2PZ37AZU_generator_mean_zero,zero_add,hp.2]
  simp only [p4Q2PZ37BAC_dissipation,neg_neg]

theorem p4Q2PZ37BAC_entropy_mass_form (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) (t : ℝ) :
    Ent (Single beta S A) (fun U => T beta S A t u U) =
      Pot (Single beta S A) (T beta S A t u)-Phi (Mean beta S A u) := by
  unfold p4Q2PZ37AZY_entropy p4Q2PZ37BAC_potential
  rw [← p4Q2PZ37BAB_mean_integral,p4Q2PZ37BAB_mean_mass]

theorem p4Q2PZ37BAC_entropy_deriv_within (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => Ent (Single beta S A) (fun U => T beta S A s u U))
      (-Diss beta S A (T beta S A t u)) (Ici 0) t := by
  let mu := Single beta S A
  let v := T beta S A t u
  have hmap : MapsTo (fun s : ℝ => T beta S A s u) (Ici 0) (Box mu a b) := by
    intro s hs
    exact p4Q2PZ37BAB_bounds_preserved beta S A s a b hs u hu.1 hu.2
  have hv : v ∈ Box mu a b := hmap ht
  let h := p4Q2PZ37BAC_log_memLp mu a b ha v hv
  have hF := p4Q2PZ37BAC_potential_fderiv beta S A a b ha v hv h
  have hd := p4Q2PZ37BAA_semigroup_derivative beta S A u t
  have hc := hF.comp_hasDerivWithinAt t hd.hasDerivWithinAt hmap
  change HasDerivWithinAt (fun s : ℝ => Pot mu (T beta S A s u))
    ⟪One beta S A+Log mu v h,Gen beta S A v⟫_ℝ (Ici 0) t at hc
  rw [(p4Q2PZ37BAC_dissipation_pairing beta S A v h).2] at hc
  have hh := hc.sub_const (Phi (Mean beta S A u))
  have he : (fun s : ℝ => Ent mu (fun U => T beta S A s u U)) =
      (fun s : ℝ => Pot mu (T beta S A s u)-Phi (Mean beta S A u)) :=
    funext (fun s => p4Q2PZ37BAC_entropy_mass_form beta S A u s)
  rw [he]
  exact hh

theorem p4Q2PZ37BAC_entropy_deriv (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Ent (Single beta S A) (fun U => T beta S A s u U))
      (-Diss beta S A (T beta S A t u)) t :=
  (p4Q2PZ37BAC_entropy_deriv_within beta S A a b ha u hu t ht.le).hasDerivAt
    (Ici_mem_nhds ht)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_potential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_log_memLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_logL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_log_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_sub_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_sub_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_log_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_score_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_potential_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_potential_fderiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_dissipation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_dissipation_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_entropy_mass_form
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_entropy_deriv_within
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAC_entropy_deriv
