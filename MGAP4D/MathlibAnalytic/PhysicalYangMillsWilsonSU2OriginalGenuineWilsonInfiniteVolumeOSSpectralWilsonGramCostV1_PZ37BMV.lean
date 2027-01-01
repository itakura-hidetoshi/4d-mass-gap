import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonWeightedTrialV1_PZ37BMU
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ComplexOrder Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 600000

set_option maxRecDepth 6000

theorem p4Q2PZ37BMV_action {X ι : Type} [Fintype ι] (τ : X → X)
    (F : ι → X → ℝ) (β : ι → ℝ) (fixed : ∀ i x, F i (τ x) = F i x) (x : X) :
    Real.exp (∑ i, β i * F i (τ x)) = Real.exp (∑ i, β i * F i x) := by
  simp only [fixed]

theorem p4Q2PZ37BMV_transfer {X : Type} [MeasurableSpace X] (μ : Measure X)
    (τ : X ≃ᵐ X) (pres : MeasurePreserving τ μ μ)
    (K : X → X → ℝ) (fixed : ∀ x y, K (τ x) (τ y) = K x y) (f : X → ℝ) (x : X) :
    (∫ y, K (τ x) y * f y ∂μ) = ∫ y, K x y * f (τ y) ∂μ := by
  have h := pres.integral_comp τ.measurableEmbedding (fun y => K (τ x) y * f y)
  simp only [fixed] at h
  exact h.symm

theorem p4Q2PZ37BMV_charge {X : Type} [MeasurableSpace X] (μ : Measure X)
    (τ : X ≃ᵐ X) (pres : MeasurePreserving τ μ μ)
    (K : X → X → ℝ) (fixed : ∀ x y, K (τ x) (τ y) = K x y)
    (f : X → ℝ) (s : ℝ) (sector : ∀ y, f (τ y) = s*f y) (x : X) :
    (∫ y, K (τ x) y * f y ∂μ) = s * ∫ y, K x y * f y ∂μ := by
  rw [p4Q2PZ37BMV_transfer μ τ pres K fixed f x,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (fun y => by change K x y * f (τ y) = s * (K x y * f y); rw [sector]; ring))

theorem p4Q2PZ37BMV_det (p q x y u v : ℝ) (hp : 0 < p) (hq : 0 < q)
    (sep : x*v ≠ y*u) :
    (p*x^2-q*y^2)*(p*u^2-q*v^2) < (p*x*u-q*y*v)^2 := by
  have h := mul_pos (mul_pos hp hq) (sq_pos_of_ne_zero (sub_ne_zero.mpr sep))
  linarith

theorem p4Q2PZ37BMV_mix (p q x y u v : ℝ) (hp : 0 < p) (hq : 0 < q)
    (sep : x*v ≠ y*u) (bad : 0 < p*x^2-q*y^2) :
    ∃ t : ℝ, p*(t*x+u)^2 < q*(t*y+v)^2 := by
  obtain ⟨t,h⟩ := p4Q2PZ37BMU_filter _ _ _ bad (p4Q2PZ37BMV_det p q x y u v hp hq sep)
  exact ⟨t,by linarith⟩

theorem p4Q2PZ37BMV_closed {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Submodule ℝ E) (tests : ι → E →L[ℝ] ℝ)
    (weak : ∀ x, x ∈ K ↔ ∀ i, tests i x = 0) : IsClosed (K : Set E) := by
  have h : (K : Set E) = ⋂ i, {x | tests i x = 0} := by
    ext x
    simp only [SetLike.mem_coe,Set.mem_iInter,Set.mem_setOf_eq]
    exact weak x
  rw [h]
  exact isClosed_iInter (fun i => isClosed_eq (tests i).continuous continuous_const)

theorem p4Q2PZ37BMV_project {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E)
    (closed : IsClosed (K : Set E)) :
    ∃ P : E → E, Measurable P ∧ ∀ x, P x ∈ K ∧ ∀ y ∈ K,
      ‖x-y‖^2 = ‖x-P x‖^2+‖P x-y‖^2 := by
  letI : CompleteSpace K := closed.completeSpace_coe
  refine ⟨K.starProjection,K.starProjection.continuous.measurable,fun x =>
    ⟨K.starProjection_apply_mem x,fun y hy => ?_⟩⟩
  have h := norm_add_sq_real (x-K.starProjection x) (K.starProjection x-y)
  rw [K.starProjection_inner_eq_zero x _ (K.sub_mem (K.starProjection_apply_mem x) hy),
    show x-K.starProjection x+(K.starProjection x-y) = x-y by abel] at h
  linarith

theorem p4Q2PZ37BMV_floor (h M B W : ℝ) (hm : 0 < M)
    (pair : h^2 ≤ M*B) (fee : B ≤ W) : h^2/M ≤ W := by
  rw [div_le_iff₀ hm]
  linarith [mul_le_mul_of_nonneg_left fee hm.le]

theorem p4Q2PZ37BMV_clock (a k D W h M B : ℝ) (n : ℕ) (hk : 0 ≤ k)
    (hd : 0 < D) (mean : 1-9*a/16 ≤ D) (time : 5*k*(n:ℝ)*a ≤ 1)
    (hm : 0 < M) (pair : h^2 ≤ M*B) (fee : B ≤ W) (room : W ≤ 1/30)
    (cap : (D^n)^2 * (1+(1/30-W)) ≤ 1/30-W) :
    40*k*(1-9*a/16)*Real.log (1+1/(1/30-h^2/M)) ≤ 9 := by
  exact p4Q2PZ37BMU_time a k D W _ n hk hd mean time
    (p4Q2PZ37BMV_floor h M B W hm pair fee) room cap

theorem p4Q2PZ37BMV_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s d : E) (δ b t : ℝ) :
    δ^2*‖s+t • d‖^2 + 2704*(t^2*b) =
    δ^2*‖s‖^2 + 2*(δ^2*⟪s,d⟫_ℝ)*t + (δ^2*‖d‖^2+2704*b)*t^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem p4Q2PZ37BMV_gain (A B C t : ℝ) (h : 0 < A) :
    C + 2*B*t + A*t^2 = C-B^2/A + A*(t+B/A)^2 := by
  field_simp
  ring

theorem p4Q2PZ37BMV_selector {X : Type} [MeasurableSpace X]
    (A B : X → ℝ) (ma : Measurable A) (mb : Measurable B) :
    Measurable (fun x => -(B x/A x)) := by
  exact (mb.div ma).neg

theorem p4Q2PZ37BMV_trial (δ A B C : ℕ → ℝ) (ρ V : ℕ → ℝ → ℝ)
    (n : ℕ) (a X : ℝ) (ha : a ≤ 1) (time : (n:ℝ)*a = 4)
    (scale : X*(1-a/2)^(2*n) = 1) (total : (∑ i ∈ Finset.range n, δ i) = X-1)
    (pos : ∀ i < n, 0 < δ i) (curv : ∀ i < n, 0 < A i)
    (res : ∀ i < n, ∀ t, 0 ≤ ρ i t) (fee : ∀ i < n, ∀ t, 0 ≤ V i t)
    (gram : ∀ i < n, ∀ t, (δ i)^2*ρ i t+2704*V i t = C i+2*B i*t+A i*t^2)
    (test : (∑ i ∈ Finset.range n, (C i-(B i)^2/A i)) ≤ 38) :
    ∃ t α : ℕ → ℝ, (∀ i, t i = -(B i/A i)) ∧ α 0 = 1 ∧ α n = 0 ∧
      (∑ i ∈ Finset.range n, ((δ i)⁻¹+ρ i (t i))*(α i-α (i+1))^2) +
      (∑ i ∈ Finset.range n, V i (t i)*(α (i+1))^2) ≤ 1/30 := by
  let t := fun i => -(B i/A i)
  have h : (∑ i ∈ Finset.range n, ((δ i)^2*ρ i (t i)+2704*V i (t i))) ≤ 38 := by
    apply le_trans _ test
    apply Finset.sum_le_sum
    intro i hi
    have j := Finset.mem_range.mp hi
    rw [gram i j,p4Q2PZ37BMV_gain _ _ _ _ (curv i j)]
    simp [t]
  obtain ⟨α,h0,hn,hb⟩ := p4Q2PZ37BMU_trial δ (fun i => ρ i (t i))
    (fun i => (δ i)⁻¹+ρ i (t i)) (fun i => V i (t i)) n a X ha time scale total
    (fun i hi => by simp [inv_mul_cancel₀ (pos i hi).ne'])
    (fun i hi => (pos i hi).le) (fun i hi => res i hi _) (fun i hi => fee i hi _) h
  exact ⟨t,α,fun _ => rfl,h0,hn,hb⟩

theorem p4Q2PZ37BMV_rate (u x y e : ℕ → ℝ) (D C ε : ℝ) (n : ℕ) (hn : 0 < n)
    (point : ∀ i < n, |u i| ≤ 2*x i*y i + |e i|)
    (dx : (∑ i ∈ Finset.range n, (x i)^2) ≤ D^2)
    (dy : (∑ i ∈ Finset.range n, (y i)^2) ≤ C^2)
    (err : ∀ i < n, |e i| ≤ ε/(n:ℝ)) (he : 0 ≤ ε) :
    (∑ i ∈ Finset.range n, |u i|) ≤ D^2+C^2+ε := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have s : 0 < Real.sqrt n := by positivity
  have h : (∑ i ∈ Finset.range n, (e i)^2) ≤ (ε/Real.sqrt n)^2 := by
    have b := Finset.sum_le_sum (s := Finset.range n)
      (fun i hi => pow_le_pow_left₀ (abs_nonneg _) (err i (Finset.mem_range.mp hi)) 2)
    simp only [sq_abs,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at b
    apply le_trans b
    rw [div_pow,div_pow,Real.sq_sqrt p.le]
    exact le_of_eq (by field_simp)
  have b := p4Q2PZ37BMU_derivative u x y e D C _ n point dx dy h (by positivity)
  rwa [mul_div_cancel₀ _ s.ne'] at b

theorem p4Q2PZ37BMV_gap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → ℕ → E) (m L γ Q : ℝ) (A e : ℕ → ℝ) (hm : 0 < m) (hg : 0 < γ)
    (orth : ∀ n, ∀ i < 4, ∀ j < i, ⟪x n j,x n i⟫_ℝ = 0)
    (iso : ∀ n, ∀ i < 4, ‖x n i‖ = ‖x n 0‖)
    (seed : ∀ n, m ≤ ‖x n 0‖^2)
    (lim : Tendsto (fun n => ‖∑ i ∈ Finset.range 4, x n i‖^2) atTop (𝓝 L))
    (bound : ∀ n, γ*‖∑ i ∈ Finset.range 4, x n i‖^2 ≤ A n + e n)
    (energy : Tendsto A atTop (𝓝 Q)) (err : Tendsto e atTop (𝓝 0)) :
    γ ≤ Q/L := by
  obtain ⟨p,h,_⟩ := p4Q2PZ37BMU_axes x m L γ Q A e hm hg orth iso seed lim bound energy err
  exact (le_div_iff₀ p).mpr h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_charge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_det
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_clock
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_selector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMV_gap
