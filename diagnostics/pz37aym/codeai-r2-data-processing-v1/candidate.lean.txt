import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRegionalFreeEnergyInformationProjectionV5_PZ37AYL
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic

/-! Deterministic data processing for the standard KL divergence at the pinned
mathlib revision, using conditional Jensen and conditional Radon--Nikodym
transport. The finite-KL case proves integrability of the pushed divergence;
the infinite-KL case is handled in ENNReal. The genuine Wilson application uses
actual joint and product marginal laws, not independently chosen references.
No new coupling condition or continuum or spectral-gap claim. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section General
variable {X Y Z W : Type*}
  [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace W]

theorem p4Q2PZ37AYM_finite_map (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (g : X → Y) (hg : Measurable g) (hf : klDiv mu nu ≠ ⊤) :
    klDiv (mu.map g) (nu.map g) ≠ ⊤ ∧
      klDiv (mu.map g) (nu.map g) ≤ klDiv mu nu := by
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
  have hmap : Integrable q (nu.map g) :=
    (integrable_map_measure hqM.aestronglyMeasurable hg.aemeasurable).2 hqint
  have ha : mu.map g ≪ nu.map g := h.1.map hg
  have hmllr : Integrable (llr (mu.map g) (nu.map g)) (mu.map g) :=
    (integrable_klFun_rnDeriv_iff ha).1 hmap
  have hfin := klDiv_ne_top ha hmllr
  have hle : (∫ y, q y ∂(nu.map g)) ≤ ∫ x, (klFun ∘ r) x ∂nu := by
    calc
      _ = ∫ x, (q ∘ g) x ∂nu :=
        integral_map hg.aemeasurable hqM.aestronglyMeasurable
      _ ≤ ∫ x, (nu[klFun ∘ r | mY.comap g]) x ∂nu :=
        integral_mono_ae hqint integrable_condExp hbound
      _ = _ := integral_condExp hg.comap_le
  refine ⟨hfin, (ENNReal.toReal_le_toReal hfin hf).1 ?_⟩
  rw [toReal_klDiv_eq_integral_klFun ha, toReal_klDiv_eq_integral_klFun h.1]
  exact hle

theorem p4Q2PZ37AYM_data_processing (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (g : X → Y) (hg : Measurable g) :
    klDiv (mu.map g) (nu.map g) ≤ klDiv mu nu := by
  by_cases h : klDiv mu nu = ⊤
  · rw [h]
    exact le_top
  · exact (p4Q2PZ37AYM_finite_map mu nu g hg h).2

theorem p4Q2PZ37AYM_product_processing (joint : Measure (X × Y))
    (left : Measure X) (right : Measure Y)
    [IsFiniteMeasure joint] [IsFiniteMeasure left] [IsFiniteMeasure right]
    (f : X → Z) (g : Y → W) (hf : Measurable f) (hg : Measurable g) :
    klDiv (joint.map (Prod.map f g)) ((left.map f).prod (right.map g)) ≤
      klDiv joint (left.prod right) := by
  rw [Measure.map_prod_map left right hf hg]
  exact p4Q2PZ37AYM_data_processing joint (left.prod right) (Prod.map f g) (hf.prodMap hg)

theorem p4Q2PZ37AYM_processing_comp (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (f : X → Y) (g : Y → Z) (hf : Measurable f) (hg : Measurable g) :
    klDiv (mu.map (g ∘ f)) (nu.map (g ∘ f)) ≤ klDiv (mu.map f) (nu.map f) := by
  letI : IsFiniteMeasure (mu.map f) := Measure.isFiniteMeasure_map mu f
  letI : IsFiniteMeasure (nu.map f) := Measure.isFiniteMeasure_map nu f
  rw [← Measure.map_map hg hf, ← Measure.map_map hg hf]
  exact p4Q2PZ37AYM_data_processing (mu.map f) (nu.map f) g hg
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

def p4Q2PZ37AYM_coarse_information (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → A) (g : (E → G) → B) : ℝ≥0∞ :=
  klDiv ((Joint beta D E).map (Prod.map f g))
    (((Marg beta D).map f).prod ((Marg beta E).map g))
local notation "CI" => p4Q2PZ37AYM_coarse_information

theorem p4Q2PZ37AYM_coarse_left_marginal (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → A) (g : (E → G) → B) (hf : Measurable f) (hg : Measurable g) :
    Measure.map Prod.fst ((Joint beta D E).map (Prod.map f g)) =
      (Marg beta D).map f := by
  rw [Measure.map_map measurable_fst (hf.prodMap hg), ← p4Q2PZ37AYJ_joint_fst beta D E,
    Measure.map_map hf measurable_fst]
  rfl

theorem p4Q2PZ37AYM_coarse_right_marginal (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → A) (g : (E → G) → B) (hf : Measurable f) (hg : Measurable g) :
    Measure.map Prod.snd ((Joint beta D E).map (Prod.map f g)) =
      (Marg beta E).map g := by
  rw [Measure.map_map measurable_snd (hf.prodMap hg), ← p4Q2PZ37AYJ_joint_snd beta D E,
    Measure.map_map hg measurable_snd]
  rfl

theorem p4Q2PZ37AYM_coarse_le (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → A) (g : (E → G) → B) (hf : Measurable f) (hg : Measurable g) :
    CI beta D E f g ≤ MI beta D E := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  exact p4Q2PZ37AYM_product_processing (Joint beta D E)
    (Marg beta D) (Marg beta E) f g hf hg

theorem p4Q2PZ37AYM_coarse_finite (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (U : Cfg)
    (f : (D → G) → A) (g : (E → G) → B) (hf : Measurable f) (hg : Measurable g) :
    CI beta D E f g ≠ ⊤ :=
  ((p4Q2PZ37AYM_coarse_le beta D E f g hf hg).trans_lt
    (lt_top_iff_ne_top.mpr (p4Q2PZ37AYJ_mutual_information_finite beta D E hDE U))).ne

theorem p4Q2PZ37AYM_coarse_exponential (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (U : Cfg)
    (d : ℕ) (hsep : p4Q2PZ37AXT_separated D E d)
    (f : (D → G) → A) (g : (E → G) → B) (hf : Measurable f) (hg : Measurable g) :
    CI beta D E f g ≤
      ENNReal.ofReal ((4*((p4Q2PZ37AXU_anchorFaces D).card : ℝ)*(alpha/21))^2 *
        Real.exp (4*((p4Q2PZ37AXU_anchorFaces D).card : ℝ)*(alpha/21)) *
        Real.exp (-2*eta*(d : ℝ))) :=
  (p4Q2PZ37AYM_coarse_le beta D E f g hf hg).trans
    (p4Q2PZ37AYJ_mutual_information_exponential beta eta alpha ha he hb D E hDE U d hsep)

theorem p4Q2PZ37AYM_coarse_comp_le (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → A) (g : (E → G) → B) (u : A → C) (v : B → D')
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) (hv : Measurable v) :
    CI beta D E (u ∘ f) (v ∘ g) ≤ CI beta D E f g := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  letI := Measure.isFiniteMeasure_map (Joint beta D E) (Prod.map f g)
  letI := Measure.isFiniteMeasure_map (Marg beta D) f
  letI := Measure.isFiniteMeasure_map (Marg beta E) g
  have h := p4Q2PZ37AYM_product_processing ((Joint beta D E).map (Prod.map f g))
    ((Marg beta D).map f) ((Marg beta E).map g) u v hu hv
  rw [Measure.map_map (hu.prodMap hv) (hf.prodMap hg),
    Measure.map_map hu hf, Measure.map_map hv hg] at h
  exact h

end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_finite_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_data_processing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_product_processing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_processing_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_coarse_information
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_coarse_left_marginal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_coarse_right_marginal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_coarse_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_coarse_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_coarse_exponential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYM_coarse_comp_le
