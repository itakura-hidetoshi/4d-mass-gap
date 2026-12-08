import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineMultiscaleInformationTransportV5_PZ37AYN
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Exact finite-KL information dissipation under deterministic coarse graining.
The conditional Jensen gap is an actual integrable nonnegative function, not
an independent loss parameter. Its integral gives the difference of the two
real KL divergences. A local fractional lower bound implies a quantitative
contraction, but that lower bound is an additional hypothesis. No claim that
general Wilson blocking contracts strictly, or that a continuum gap follows. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section General
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

def p4Q2PZ37AYO_jensen_gap (mu nu : Measure X) (g : X → Y) : X → ℝ :=
  fun x => (nu[klFun ∘ (fun z => (mu.rnDeriv nu z).toReal) | mY.comap g]) x -
    klFun ((mu.map g).rnDeriv (nu.map g) (g x)).toReal

theorem p4Q2PZ37AYO_gap_balance (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (g : X → Y) (hg : Measurable g) (hf : klDiv mu nu ≠ ⊤) :
    Integrable (p4Q2PZ37AYO_jensen_gap mu nu g) nu ∧
      (0 ≤ᵐ[nu] p4Q2PZ37AYO_jensen_gap mu nu g) ∧
      (∫ x, p4Q2PZ37AYO_jensen_gap mu nu g x ∂nu) =
        (klDiv mu nu).toReal - (klDiv (mu.map g) (nu.map g)).toReal := by
  letI : IsFiniteMeasure (mu.map g) := Measure.isFiniteMeasure_map mu g
  letI : IsFiniteMeasure (nu.map g) := Measure.isFiniteMeasure_map nu g
  have h := klDiv_ne_top_iff.mp hf
  let r : X → ℝ := fun x => (mu.rnDeriv nu x).toReal
  let q : Y → ℝ := fun y => klFun ((mu.map g).rnDeriv (nu.map g) y).toReal
  have hr : Integrable r nu := Measure.integrable_toReal_rnDeriv
  have hkr : Integrable (klFun ∘ r) nu :=
    (integrable_klFun_rnDeriv_iff h.1).2 h.2
  have hqM : Measurable q :=
    continuous_klFun.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hnonneg : ∀ᵐ x ∂nu, r x ∈ Ici (0 : ℝ) :=
    ae_of_all _ (fun _ => ENNReal.toReal_nonneg)
  have hJ := ConvexOn.map_condExp_le (μ := nu) (f := r)
    hg.comap_le convexOn_klFun
    continuous_klFun.continuousOn.lowerSemicontinuousOn
    hnonneg isClosed_Ici hr hkr
  have htransport := toReal_rnDeriv_map h.1 hg
  have hbound : q ∘ g ≤ᵐ[nu] nu[klFun ∘ r | mY.comap g] := by
    filter_upwards [hJ,htransport] with x hx ht
    change klFun ((nu[r | mY.comap g]) x) ≤
      (nu[klFun ∘ r | mY.comap g]) x at hx
    change ((mu.map g).rnDeriv (nu.map g) (g x)).toReal =
      (nu[r | mY.comap g]) x at ht
    change klFun ((mu.map g).rnDeriv (nu.map g) (g x)).toReal ≤
      (nu[klFun ∘ r | mY.comap g]) x
    rw [ht]
    exact hx
  have hqint : Integrable (q ∘ g) nu := by
    refine integrable_of_le_of_le (g₁ := (0 : X → ℝ))
      (g₂ := nu[klFun ∘ r | mY.comap g])
      (hqM.comp hg).aestronglyMeasurable ?_ hbound
      (integrable_zero _ _ _) integrable_condExp
    exact ae_of_all _ (fun _ => klFun_nonneg ENNReal.toReal_nonneg)
  have hi : Integrable (nu[klFun ∘ r | mY.comap g]) nu := integrable_condExp
  have ha : mu.map g ≪ nu.map g := h.1.map hg
  refine ⟨hi.sub' hqint, ?_, ?_⟩
  · filter_upwards [hbound] with x hx
    exact sub_nonneg.mpr hx
  · change (∫ x, (nu[klFun ∘ r | mY.comap g]) x - (q ∘ g) x ∂nu) = _
    calc
      _ = (∫ x, (nu[klFun ∘ r | mY.comap g]) x ∂nu) -
          (∫ x, (q ∘ g) x ∂nu) := integral_sub hi hqint
      _ = (∫ x, (klFun ∘ r) x ∂nu) -
          (∫ y, q y ∂(nu.map g)) := by
        rw [integral_condExp hg.comap_le, integral_map hg.aemeasurable hqM.aestronglyMeasurable]
        rfl
      _ = _ := by
        rw [toReal_klDiv_eq_integral_klFun h.1, toReal_klDiv_eq_integral_klFun ha]
        rfl

theorem p4Q2PZ37AYO_gap_zero_iff (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (g : X → Y) (hg : Measurable g) (hf : klDiv mu nu ≠ ⊤) :
    (klDiv mu nu).toReal = (klDiv (mu.map g) (nu.map g)).toReal ↔
      p4Q2PZ37AYO_jensen_gap mu nu g =ᵐ[nu] 0 := by
  have h := p4Q2PZ37AYO_gap_balance mu nu g hg hf
  have he := integral_eq_zero_iff_of_nonneg_ae h.2.1 h.1
  rw [h.2.2, sub_eq_zero] at he
  exact he

theorem p4Q2PZ37AYO_gap_strict_iff (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (g : X → Y) (hg : Measurable g) (hf : klDiv mu nu ≠ ⊤) :
    (klDiv (mu.map g) (nu.map g)).toReal < (klDiv mu nu).toReal ↔
      0 < nu (Function.support (p4Q2PZ37AYO_jensen_gap mu nu g)) := by
  have h := p4Q2PZ37AYO_gap_balance mu nu g hg hf
  have he := integral_pos_iff_support_of_nonneg_ae h.2.1 h.1
  rw [h.2.2, sub_pos] at he
  exact he

theorem p4Q2PZ37AYO_local_fraction_rate (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (g : X → Y) (hg : Measurable g) (hf : klDiv mu nu ≠ ⊤) (delta : ℝ)
    (hdelta : ∀ᵐ x ∂nu, delta *
        (nu[klFun ∘ (fun z => (mu.rnDeriv nu z).toReal) | mY.comap g]) x ≤
          p4Q2PZ37AYO_jensen_gap mu nu g x) :
    (klDiv (mu.map g) (nu.map g)).toReal ≤ (1-delta) * (klDiv mu nu).toReal := by
  have h := p4Q2PZ37AYO_gap_balance mu nu g hg hf
  have hc : Integrable
      (nu[klFun ∘ (fun z => (mu.rnDeriv nu z).toReal) | mY.comap g]) nu :=
    integrable_condExp
  have hi : (∫ x, (nu[klFun ∘ (fun z => (mu.rnDeriv nu z).toReal) | mY.comap g]) x ∂nu) =
      (klDiv mu nu).toReal := by
    rw [integral_condExp hg.comap_le, toReal_klDiv_eq_integral_klFun (klDiv_ne_top_iff.mp hf).1]
    rfl
  have hle := integral_mono_ae (hc.const_mul delta) h.1 hdelta
  rw [integral_const_mul, hi, h.2.2] at hle
  linarith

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
variable {A B C D' : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D']
local notation "Cfg" => (Edge n → G)
local notation "Joint" => p4Q2PZ37AYJ_joint
local notation "Marg" => p4Q2PZ37AYJ_marginal
local notation "MI" => p4Q2PZ37AYJ_mutual_information
local notation "CI" => p4Q2PZ37AYM_coarse_information
local notation "Gap" => p4Q2PZ37AYO_jensen_gap

theorem p4Q2PZ37AYO_wilson_gap_balance (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (U : Cfg)
    (f : (D → G) → A) (g : (E → G) → B) (hf : Measurable f) (hg : Measurable g) :
    Integrable (Gap (Joint beta D E) ((Marg beta D).prod (Marg beta E)) (Prod.map f g))
      ((Marg beta D).prod (Marg beta E)) ∧
    (0 ≤ᵐ[(Marg beta D).prod (Marg beta E)]
      Gap (Joint beta D E) ((Marg beta D).prod (Marg beta E)) (Prod.map f g)) ∧
    (∫ x, Gap (Joint beta D E) ((Marg beta D).prod (Marg beta E)) (Prod.map f g) x
      ∂((Marg beta D).prod (Marg beta E))) =
        (MI beta D E).toReal - (CI beta D E f g).toReal := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  have h := p4Q2PZ37AYO_gap_balance (Joint beta D E) ((Marg beta D).prod (Marg beta E))
    (Prod.map f g) (hf.prodMap hg) (p4Q2PZ37AYJ_mutual_information_finite beta D E hDE U)
  unfold p4Q2PZ37AYJ_mutual_information p4Q2PZ37AYM_coarse_information
  rw [Measure.map_prod_map (Marg beta D) (Marg beta E) hf hg]
  exact h

theorem p4Q2PZ37AYO_wilson_step_balance (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (U : Cfg)
    (f : (D → G) → A) (g : (E → G) → B) (u : A → C) (v : B → D')
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v) :
    (∫ x, Gap ((Joint beta D E).map (Prod.map f g))
      (((Marg beta D).map f).prod ((Marg beta E).map g)) (Prod.map u v) x
      ∂(((Marg beta D).map f).prod ((Marg beta E).map g))) =
      (CI beta D E f g).toReal - (CI beta D E (u ∘ f) (v ∘ g)).toReal := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  letI := Measure.isFiniteMeasure_map (Joint beta D E) (Prod.map f g)
  letI := Measure.isFiniteMeasure_map (Marg beta D) f
  letI := Measure.isFiniteMeasure_map (Marg beta E) g
  have h := (p4Q2PZ37AYO_gap_balance ((Joint beta D E).map (Prod.map f g))
    (((Marg beta D).map f).prod ((Marg beta E).map g)) (Prod.map u v)
    (hu.prodMap hv) (p4Q2PZ37AYM_coarse_finite beta D E hDE U f g hf hg)).2.2
  rw [Measure.map_map (hu.prodMap hv) (hf.prodMap hg),
    ← Measure.map_prod_map ((Marg beta D).map f) ((Marg beta E).map g) hu hv,
    Measure.map_map hu hf, Measure.map_map hv hg] at h
  exact h

end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYO_jensen_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYO_gap_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYO_gap_zero_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYO_gap_strict_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYO_local_fraction_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYO_wilson_gap_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYO_wilson_step_balance
