import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineConditionalJensenInformationDissipationV5_PZ37AYO
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! A bounded Radon--Nikodym density gives an explicit conditional Jensen
dissipation lower bound. The quadratic correction is proved convex on the
closed interval, including zero by continuity. Conditional variance here is
the difference of conditional second moment and squared conditional mean.
The density bound is explicit; no volume-uniform Wilson bound or positive
uniform contraction coefficient is assumed to follow from this result. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

theorem p4Q2PZ37AYP_corrected_convex (M : ℝ) (hM : 0 < M) :
    ConvexOn ℝ (Icc 0 M) (fun x : ℝ => klFun x - (M⁻¹ / 2) * x^2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x => Real.log x - M⁻¹ * x)
    (f'' := fun x => x⁻¹ - M⁻¹) (convex_Icc 0 M) ?_ ?_ ?_ ?_
  · exact (continuous_klFun.sub (continuous_const.mul (continuous_id.pow 2))).continuousOn
  · intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) M := by rwa [interior_Icc] at hx
    have hd := (hasDerivAt_klFun (ne_of_gt hx'.1)).sub
      ((hasDerivAt_pow 2 x).const_mul (M⁻¹ / 2))
    convert hd.hasDerivWithinAt using 1; ring
  · intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) M := by rwa [interior_Icc] at hx
    have hd := (Real.hasDerivAt_log (ne_of_gt hx'.1)).sub
      ((hasDerivAt_id x).const_mul M⁻¹)
    convert hd.hasDerivWithinAt using 1; ring
  · intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) M := by rwa [interior_Icc] at hx
    exact sub_nonneg.mpr ((inv_le_inv₀ hM hx'.1).2 hx'.2.le)

section General
variable {X Y : Type*} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]

def p4Q2PZ37AYP_variance (nu : Measure X) (r : X → ℝ)
    (m : MeasurableSpace X) : X → ℝ :=
  fun x => (nu[(fun z => (r z)^2) | m]) x - (nu[r | m] x)^2

theorem p4Q2PZ37AYP_variance_integrable_nonneg (nu : Measure X)
    [IsFiniteMeasure nu] (r : X → ℝ) (m : MeasurableSpace X) (hm : m ≤ mX)
    (M : ℝ) (hr : Integrable r nu) (hsq : Integrable (fun x => (r x)^2) nu)
    (hbound : ∀ᵐ x ∂nu, r x ∈ Icc 0 M) :
    Integrable (p4Q2PZ37AYP_variance (mX := mX) nu r m) nu ∧
      (0 ≤ᵐ[nu] p4Q2PZ37AYP_variance (mX := mX) nu r m) := by
  have hcv : ConvexOn ℝ (Icc 0 M) (fun t : ℝ => t^2) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg
      (f' := fun x => 2*x) (f'' := fun _ => 2) (convex_Icc 0 M) ?_ ?_ ?_ ?_
    · exact (continuous_id.pow 2).continuousOn
    · intro x hx
      convert (hasDerivAt_pow 2 x).hasDerivWithinAt using 1; ring
    · intro x hx
      convert ((hasDerivAt_id x).const_mul (2 : ℝ)).hasDerivWithinAt using 1; ring
    · intro x hx
      norm_num
  have hj := hcv.map_condExp_le (μ := nu) hm
    (continuous_id.pow 2).continuousOn.lowerSemicontinuousOn
    hbound isClosed_Icc hr hsq
  have he : Integrable (nu[r | m]) nu := integrable_condExp
  have hsecond : Integrable (nu[(fun z => (r z)^2) | m]) nu := integrable_condExp
  have hmean : Integrable (fun x => (nu[r | m] x)^2) nu := by
    refine integrable_of_le_of_le (g₁ := (0 : X → ℝ))
      (g₂ := nu[(fun z => (r z)^2) | m])
      (he.aestronglyMeasurable.pow 2) ?_ hj (integrable_zero _ _ _) hsecond
    exact ae_of_all _ (fun x => sq_nonneg (nu[r | m] x))
  refine ⟨hsecond.sub' hmean, ?_⟩
  filter_upwards [hj] with x hx
  exact sub_nonneg.mpr hx

theorem p4Q2PZ37AYP_conditional_gap (nu : Measure X) [IsFiniteMeasure nu]
    (r : X → ℝ) (m : MeasurableSpace X) (hm : m ≤ mX)
    (M : ℝ) (hM : 0 < M) (hr : Integrable r nu)
    (hkl : Integrable (klFun ∘ r) nu) (hsq : Integrable (fun x => (r x)^2) nu)
    (hbound : ∀ᵐ x ∂nu, r x ∈ Icc 0 M) :
    ∀ᵐ x ∂nu, (M⁻¹ / 2) * p4Q2PZ37AYP_variance (mX := mX) nu r m x ≤
      (nu[klFun ∘ r | m]) x - klFun (nu[r | m] x) := by
  let c : ℝ := M⁻¹ / 2
  let s : X → ℝ := fun x => (r x)^2
  have hci : Integrable (c • s) nu := hsq.smul c
  have hint : Integrable ((fun t : ℝ => klFun t - c*t^2) ∘ r) nu :=
    hkl.sub hci
  have hcont : Continuous (fun t : ℝ => klFun t - c*t^2) :=
    continuous_klFun.sub (continuous_const.mul (continuous_id.pow 2))
  have hj := (p4Q2PZ37AYP_corrected_convex M hM).map_condExp_le (μ := nu) hm
    hcont.continuousOn.lowerSemicontinuousOn hbound isClosed_Icc hr hint
  have hs := condExp_sub hkl hci m
  have hc := condExp_smul (m₀ := mX) (μ := nu) c s m
  filter_upwards [hj,hs,hc] with x hx hxsub hxmul
  change klFun (nu[r | m] x) - c*(nu[r | m] x)^2 ≤
    (nu[(klFun ∘ r) - c • s | m]) x at hx
  change (nu[(klFun ∘ r) - c • s | m]) x =
    (nu[klFun ∘ r | m]) x - (nu[c • s | m]) x at hxsub
  change (nu[c • s | m]) x = c * (nu[s | m]) x at hxmul
  rw [hxsub,hxmul] at hx
  change c * ((nu[s | m]) x - (nu[r | m] x)^2) ≤
    (nu[klFun ∘ r | m]) x - klFun (nu[r | m] x)
  linarith

theorem p4Q2PZ37AYP_density_square_integrable (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] (M : ℝ)
    (hbound : ∀ᵐ x ∂nu, (mu.rnDeriv nu x).toReal ≤ M) :
    Integrable (fun x => ((mu.rnDeriv nu x).toReal)^2) nu := by
  let r : X → ℝ := fun x => (mu.rnDeriv nu x).toReal
  have hr : Integrable r nu := Measure.integrable_toReal_rnDeriv
  have hle : (fun x => (r x)^2) ≤ᵐ[nu] (fun x => M * r x) := by
    filter_upwards [hbound] with x hx
    change r x ≤ M at hx
    have hn : 0 ≤ r x := ENNReal.toReal_nonneg
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hx)]
  refine integrable_of_le_of_le (g₁ := (0 : X → ℝ)) (g₂ := fun x => M*r x)
    (hr.aestronglyMeasurable.pow 2) ?_ hle (integrable_zero _ _ _) (hr.const_mul M)
  exact ae_of_all _ (fun x => sq_nonneg (r x))

theorem p4Q2PZ37AYP_kl_loss_lower (mu nu : Measure X)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu] (g : X → Y)
    (hg : Measurable g) (hf : klDiv mu nu ≠ ⊤)
    (M : ℝ) (hM : 0 < M)
    (hbound : ∀ᵐ x ∂nu, (mu.rnDeriv nu x).toReal ≤ M) :
    (M⁻¹ / 2) * (∫ x, p4Q2PZ37AYP_variance (mX := mX) nu
      (fun z => (mu.rnDeriv nu z).toReal) (mY.comap g) x ∂nu) ≤
    (klDiv mu nu).toReal - (klDiv (mu.map g) (nu.map g)).toReal := by
  let r : X → ℝ := fun x => (mu.rnDeriv nu x).toReal
  have h := klDiv_ne_top_iff.mp hf
  have hr : Integrable r nu := Measure.integrable_toReal_rnDeriv
  have hkl : Integrable (klFun ∘ r) nu :=
    (integrable_klFun_rnDeriv_iff h.1).2 h.2
  have hsq : Integrable (fun x => (r x)^2) nu :=
    p4Q2PZ37AYP_density_square_integrable mu nu M hbound
  have hrange : ∀ᵐ x ∂nu, r x ∈ Icc 0 M := by
    filter_upwards [hbound] with x hx
    exact ⟨ENNReal.toReal_nonneg,hx⟩
  have hv := (p4Q2PZ37AYP_variance_integrable_nonneg nu r (mY.comap g)
    hg.comap_le M hr hsq hrange).1
  have hj := p4Q2PZ37AYP_conditional_gap nu r (mY.comap g)
    hg.comap_le M hM hr hkl hsq hrange
  have ht := toReal_rnDeriv_map h.1 hg
  have hle : (fun x => (M⁻¹ / 2) * p4Q2PZ37AYP_variance (mX := mX) nu r (mY.comap g) x)
      ≤ᵐ[nu] p4Q2PZ37AYO_jensen_gap mu nu g := by
    filter_upwards [hj,ht] with x hx htx
    change ((mu.map g).rnDeriv (nu.map g) (g x)).toReal =
      (nu[r | mY.comap g]) x at htx
    unfold p4Q2PZ37AYO_jensen_gap
    change (M⁻¹ / 2) * p4Q2PZ37AYP_variance (mX := mX) nu r (mY.comap g) x ≤
      (nu[klFun ∘ r | mY.comap g]) x -
        klFun ((mu.map g).rnDeriv (nu.map g) (g x)).toReal
    rw [htx]
    exact hx
  have hb := p4Q2PZ37AYO_gap_balance mu nu g hg hf
  have hi := integral_mono_ae (hv.const_mul (M⁻¹ / 2)) hb.1 hle
  rw [integral_const_mul, hb.2.2] at hi
  exact hi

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
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
local notation "Cfg" => (Edge n → G)
local notation "Joint" => p4Q2PZ37AYJ_joint
local notation "Marg" => p4Q2PZ37AYJ_marginal
local notation "MI" => p4Q2PZ37AYJ_mutual_information
local notation "CI" => p4Q2PZ37AYM_coarse_information

theorem p4Q2PZ37AYP_wilson_loss_lower (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (U : Cfg)
    (f : (D → G) → A) (g : (E → G) → B) (hf : Measurable f) (hg : Measurable g)
    (M : ℝ) (hM : 0 < M)
    (hbound : ∀ᵐ x ∂((Marg beta D).prod (Marg beta E)),
      ((Joint beta D E).rnDeriv ((Marg beta D).prod (Marg beta E)) x).toReal ≤ M) :
    (M⁻¹ / 2) * (∫ x, p4Q2PZ37AYP_variance ((Marg beta D).prod (Marg beta E))
      (fun z => ((Joint beta D E).rnDeriv ((Marg beta D).prod (Marg beta E)) z).toReal)
      ((inferInstance : MeasurableSpace (A × B)).comap (Prod.map f g)) x
      ∂((Marg beta D).prod (Marg beta E))) ≤
    (MI beta D E).toReal - (CI beta D E f g).toReal := by
  letI := p4Q2PZ37AYJ_joint_probability beta D E
  letI := p4Q2PZ37AYJ_marginal_probability beta D
  letI := p4Q2PZ37AYJ_marginal_probability beta E
  have h := p4Q2PZ37AYP_kl_loss_lower (Joint beta D E) ((Marg beta D).prod (Marg beta E))
    (Prod.map f g) (hf.prodMap hg)
    (p4Q2PZ37AYJ_mutual_information_finite beta D E hDE U) M hM hbound
  unfold p4Q2PZ37AYJ_mutual_information p4Q2PZ37AYM_coarse_information
  rw [Measure.map_prod_map (Marg beta D) (Marg beta E) hf hg]
  exact h

end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_corrected_convex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_variance_integrable_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_conditional_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_density_square_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_kl_loss_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYP_wilson_loss_lower
