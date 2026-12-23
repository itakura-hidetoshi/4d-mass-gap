import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSupportHamiltonianEqualityV5_PZ37BFP
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Module
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Quotient.Basic
import MGAP4D.MathlibAnalytic.NormalizedCompactHaarInversion
import MGAP4D.MathlibAnalytic.SpecialUnitaryWilsonPlaquetteEnergyInversion
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2ThreeModeKrylovAdjacentPairHaarQuaternionOrbitComplexV5_PZ35D3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000

set_option quotPrecheck false
local notation "InvC(" H "," Q "," z ")" =>
  (∃ R : H →L[ℂ] H, ∀ f x : H, R f = x ↔ (x,f + (z : ℂ) • x) ∈ Q)
set_option quotPrecheck true

/-- Orthogonal partial sums, including the converse square summability test. -/
theorem p4Q2PZ37BFQ_parseval {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : ℕ → H) (orth : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = 0) :
    (Summable (fun n => ‖u n‖ ^ 2) → Summable u) ∧
    ∀ y, HasSum u y → HasSum (fun n => ‖u n‖ ^ 2) (‖y‖ ^ 2) := by
  have eq (s : Finset ℕ) : ‖∑ i ∈ s, u i‖ ^ 2 = ∑ i ∈ s, ‖u i‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have zero : ⟪u i,∑ j ∈ s, u j⟫_ℂ = 0 := by
        rw [inner_sum]
        exact Finset.sum_eq_zero fun j hj => orth i j (fun e => hi (e.symm ▸ hj))
      rw [Finset.sum_insert hi, Finset.sum_insert hi, norm_add_sq (𝕜 := ℂ), zero, ih]
      simp
  constructor
  · rw [summable_iff_vanishing_norm, summable_iff_vanishing_norm]
    intro hs ε he
    obtain ⟨s,h⟩ := hs (ε^2) (by positivity)
    refine ⟨s, fun d hd => ?_⟩
    have ht := h d hd
    change ‖∑ i ∈ d, ‖u i‖ ^ 2‖ < ε^2 at ht
    rw [← eq,Real.norm_of_nonneg (sq_nonneg _)] at ht
    change ‖∑ i ∈ d, u i‖ < ε
    nlinarith only [ht,he,norm_nonneg (∑ i ∈ d, u i)]
  · intro y hy
    change Tendsto (fun s : Finset ℕ => ∑ i ∈ s, u i) atTop (𝓝 y) at hy
    exact (hy.norm.pow 2).congr' (Eventually.of_forall eq)

/-- Countable energy bands, with no interchange of conditionally convergent sums. -/
theorem p4Q2PZ37BFQ_integral (ρ : Measure ℝ) (B : ℕ → Set ℝ)
    (meas : ∀ n, MeasurableSet (B n)) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (cover : (⋃ n, B n) = univ) (a : ℝ)
    (hi : ∀ n, IntegrableOn (fun s : ℝ => dist s a ^ 2) (B n) ρ) :
    (Integrable (fun s : ℝ => dist s a ^ 2) ρ →
      HasSum (fun n => ∫ s in B n, dist s a ^ 2 ∂ρ) (∫ s, dist s a ^ 2 ∂ρ)) ∧
    (Summable (fun n => ∫ s in B n, dist s a ^ 2 ∂ρ) →
      Integrable (fun s : ℝ => dist s a ^ 2) ρ) := by
  constructor
  · intro h
    have hs := hasSum_integral_iUnion (s := B) meas disj h.integrableOn
    simpa only [cover, Measure.restrict_univ] using hs
  · intro h
    have hu : IntegrableOn (fun s : ℝ => dist s a ^ 2) (⋃ n, B n) ρ := by
      apply integrableOn_iUnion_of_summable_integral_norm hi
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      exact h
    simpa only [cover,integrableOn_univ] using hu

/-- Only bounded-band scalar calculus is used. The coordinate need not be
bounded on the full real line. -/
theorem p4Q2PZ37BFQ_calculus {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (μ : H → Measure ℝ)
    (B : ℕ → Set ℝ) (F : ℕ → ContinuousMap ℝ ℝ →ₗ[ℝ] (H →L[ℂ] H))
    (sa : ∀ n f, (F n f).adjoint = F n f)
    (prod : ∀ n f g, F n (f*g) = F n f * F n g)
    (cross : ∀ i j, i ≠ j → ∀ f g, F i f * F j g = 0)
    (scalar : ∀ n x (f : ContinuousMap ℝ ℝ), IntegrableOn (fun s => f s) (B n) (μ x) ∧
      (∫ s in B n, f s ∂μ x) = (⟪x,F n f x⟫_ℂ).re)
    (x : H) (a : ℝ) :
    let u := fun n => F n (ContinuousMap.id ℝ) x - (a:ℂ) • F n 1 x
    (∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = 0) ∧
    ∀ n, IntegrableOn (fun s : ℝ => dist s a ^ 2) (B n) (μ x) ∧
      (∫ s in B n, dist s a ^ 2 ∂μ x) = ‖u n‖ ^ 2 := by
  let f : ContinuousMap ℝ ℝ := ContinuousMap.id ℝ - a • (1 : ContinuousMap ℝ ℝ)
  have value (s : ℝ) : (f*f) s = dist s a ^ 2 := by
    change (s - a * 1) * (s - a * 1) = _
    rw [Real.dist_eq, sq_abs, mul_one, pow_two]
  have act (n : ℕ) : F n f x = F n (ContinuousMap.id ℝ) x - (a:ℂ) • F n 1 x := by
    have lin : F n f = F n (ContinuousMap.id ℝ) - a • F n 1 := by
      unfold f
      rw [map_sub,map_smul]
    exact congrArg (fun T : H →L[ℂ] H => T x) lin
  have pair (i j : ℕ) : ⟪F i f x,F j f x⟫_ℂ = ⟪x,(F i f * F j f) x⟫_ℂ := by
    have h := ContinuousLinearMap.adjoint_inner_left (F i f) (F j f x) x
    rw [sa] at h
    exact h
  dsimp only
  constructor
  · intro i j ne
    rw [← act,← act,pair,cross i j ne,ContinuousLinearMap.zero_apply,inner_zero_right]
  · intro n
    have h := scalar n x (f*f)
    have ev : (fun s => (f*f) s) = (fun s : ℝ => dist s a ^ 2) := funext value
    rw [ev] at h
    refine ⟨h.1,?_⟩
    rw [h.2,prod,← pair,← act]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- Closedness supplies the reverse domain inclusion. Self-adjointness
identifies the projected value on every graph pair. -/
theorem p4Q2PZ37BFQ_domain {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (hc : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q)
    (μ : H → Measure ℝ)
    (B : ℕ → Set ℝ) (F : ℕ → ContinuousMap ℝ ℝ →ₗ[ℝ] (H →L[ℂ] H))
    (sa : ∀ n f, (F n f).adjoint = F n f)
    (prod : ∀ n f g, F n (f*g) = F n f * F n g)
    (cross : ∀ i j, i ≠ j → ∀ f g, F i f * F j g = 0)
    (scalar : ∀ n x (f : ContinuousMap ℝ ℝ), IntegrableOn (fun s => f s) (B n) (μ x) ∧
      (∫ s in B n, f s ∂μ x) = (⟪x,F n f x⟫_ℂ).re)
    (meas : ∀ n, MeasurableSet (B n)) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (cover : (⋃ n, B n) = univ)
    (res : ∀ x, HasSum (fun n => F n 1 x) x)
    (band : ∀ n x, (F n 1 x,F n (ContinuousMap.id ℝ) x) ∈ Q)
    (x : H) (a : ℝ) :
    ((∃ y, (x,y) ∈ Q) ↔ Integrable (fun s : ℝ => dist s a ^ 2) (μ x)) ∧
    ∀ y, (x,y) ∈ Q → (∫ s, dist s a ^ 2 ∂μ x) = ‖y - (a:ℂ) • x‖ ^ 2 := by
  let u := fun n => F n (ContinuousMap.id ℝ) x - (a:ℂ) • F n 1 x
  obtain ⟨orth,localLaw⟩ := p4Q2PZ37BFQ_calculus μ B F sa prod cross scalar x a
  obtain ⟨conv,sq⟩ := p4Q2PZ37BFQ_parseval u orth
  have sums := p4Q2PZ37BFQ_integral (μ x) B meas disj cover a (fun n => (localLaw n).1)
  have eq : (fun n => ∫ s in B n, dist s a ^ 2 ∂μ x) = (fun n => ‖u n‖ ^ 2) :=
    funext fun n => (localLaw n).2
  rw [eq] at sums
  have direct (y : H) (h : (x,y) ∈ Q) : HasSum (fun n => ‖u n‖ ^ 2) (‖y - (a:ℂ) • x‖ ^ 2) := by
    have adj : (x,y) ∈ Q.adjoint := by rw [ha]; exact h
    have comm (n : ℕ) : F n (ContinuousMap.id ℝ) x = F n 1 y := by
      apply ext_inner_left ℂ
      intro v
      have e := sub_eq_zero.mp ((Submodule.mem_adjoint_iff Q _).mp adj _ _ (band n v))
      have l := ContinuousLinearMap.adjoint_inner_left (F n (ContinuousMap.id ℝ)) x v
      have r := ContinuousLinearMap.adjoint_inner_left (F n 1) y v
      rw [sa] at l r
      exact l.symm.trans (e.trans r)
    apply sq
    have eu : u = fun n => F n 1 y - (a:ℂ) • F n 1 x := by
      funext n
      exact congrArg (fun w : H => w - (a:ℂ) • F n 1 x) (comm n)
    rw [eu]
    exact (res y).sub ((res x).const_smul (a:ℂ))
  constructor
  · constructor
    · rintro ⟨y,h⟩
      exact sums.2 (direct y h).summable
    · intro hi
      have hu := (conv (sums.1 hi).summable).hasSum
      let y := (∑' n, u n) + (a:ℂ) • x
      have hy : HasSum (fun n => F n (ContinuousMap.id ℝ) x) y := by
        have h := hu.add ((res x).const_smul (a:ℂ))
        change HasSum (fun n => u n + (a:ℂ) • F n 1 x) y at h
        simpa only [u,sub_add_cancel] using h
      have hx := res x
      change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, F n 1 x) atTop (𝓝 x) at hx
      change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, F n (ContinuousMap.id ℝ) x) atTop (𝓝 y) at hy
      refine ⟨y,hc.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall ?_)⟩
      intro s
      change (∑ n ∈ s, F n 1 x, ∑ n ∈ s, F n (ContinuousMap.id ℝ) x) ∈ Q
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Q.zero_mem
      | @insert n s hn ih =>
        rw [Finset.sum_insert hn, Finset.sum_insert hn]
        exact Q.add_mem (band n x) ih
  · intro y h
    have sy := direct y h
    exact (sums.1 (sums.2 sy.summable)).unique sy

/-- Discharge both unbounded moment inputs of BFP on the same spectral family. -/
theorem p4Q2PZ37BFQ_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (hd : DenseRange X)
    (S : H →L[ℂ] H) (τ : ℕ → ℝ) (N C : D → ℕ → ℝ) (t m : ℝ)
    (ht : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (N f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,S (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * N f n ^ 2)
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (one : ∀ x, P univ x = x) (zero : ∀ x, P ∅ x = 0)
    (pos : ∀ x, P (Iio 0) x = 0)
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (lap : ∀ x, (⟪x,S x⟫_ℂ).re = ∫ y, Real.exp (-y * t) ∂μ x)
    (Q : Submodule ℂ (H × H)) (hcQ : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q)
    (B : ℕ → Set ℝ) (F : ℕ → ContinuousMap ℝ ℝ →ₗ[ℝ] (H →L[ℂ] H))
    (sa : ∀ n f, (F n f).adjoint = F n f)
    (prod : ∀ n f g, F n (f*g) = F n f * F n g)
    (cross : ∀ i j, i ≠ j → ∀ f g, F i f * F j g = 0)
    (scalar : ∀ n x (f : ContinuousMap ℝ ℝ), IntegrableOn (fun s => f s) (B n) (μ x) ∧
      (∫ s in B n, f s ∂μ x) = (⟪x,F n f x⟫_ℂ).re)
    (meas : ∀ n, MeasurableSet (B n)) (disj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (cover : (⋃ n, B n) = univ)
    (res : ∀ x, HasSum (fun n => F n 1 x) x)
    (band : ∀ n x, (F n 1 x,F n (ContinuousMap.id ℝ) x) ∈ Q) :
    {z : ℂ | ¬ InvC(H,Q,z)} ⊆ Complex.ofReal '' Ici m := by
  have d := p4Q2PZ37BFQ_domain Q hcQ ha μ B F sa prod cross scalar meas disj cover res band
  exact p4Q2PZ37BFP_gap X hd S τ N C t m ht tk hn hc h P μ mass one zero pos mul lap Q hcQ ha
    (fun a x => (d x a).1.mpr)
    (fun a x y hxy => ⟨(d x a).1.mp ⟨y,hxy⟩,(d x a).2 y hxy⟩)

/-- Pass a pointwise covariance envelope into the BFP weighted row estimate. -/
theorem p4Q2PZ37BFQ_decay {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) (K d : ι → ι → ℝ) (C c : ℝ) (R : ι → ℝ)
    (mix : ∀ i ∈ s, ∀ j ∈ s.erase i, |K i j| ≤ C * Real.exp (-c * d i j))
    (budget : ∀ i ∈ s, ∑ j ∈ s.erase i, |w j| * (C * Real.exp (-c * d i j)) ≤ R i) :
    |(∑ i ∈ s, ∑ j ∈ s, w i * (w j * K i j)) -
      ∑ i ∈ s, w i * (w i * K i i)| ≤ ∑ i ∈ s, |w i| * R i := by
  apply p4Q2PZ37BFP_rows s w K R
  intro i hi
  exact (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (mix i hi j hj)
    (abs_nonneg (w j))).trans (budget i hi)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFQ_parseval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFQ_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFQ_calculus
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFQ_domain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFQ_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFQ_decay
