import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramCostV1_PZ37BMV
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

theorem p4Q2PZ37BMW_kernel {X : Type} [MeasurableSpace X] (μ : Measure X)
    (τ : X ≃ᵐ X) (pres : MeasurePreserving τ μ μ)
    (K : X → X → ℝ) (h f : X → ℝ) (s : ℝ)
    (fixed : ∀ x y, K (τ x) (τ y) = K x y) (ground : ∀ x, h (τ x) = h x)
    (sector : ∀ y, f (τ y) = s*f y) (x : X) :
    (∫ y, (K (τ x) y*h y/h (τ x))*f y ∂μ) =
      s * ∫ y, (K x y*h y/h x)*f y ∂μ := by
  exact p4Q2PZ37BMV_charge μ τ pres (fun a b => K a b*h b/h a)
    (fun a b => by dsimp only; rw [fixed,ground,ground]) f s sector x

theorem p4Q2PZ37BMW_modes (p q x y r s : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hx : x ≠ 0) (hy : y ≠ 0) (sep : r ≠ s) (bad : 0 < p*x^2-q*y^2) :
    ∃ t : ℝ, p*(t*x+r*x)^2 < q*(t*y+s*y)^2 := by
  apply p4Q2PZ37BMV_mix p q x y (r*x) (s*y) hp hq _ bad
  intro h
  exact (mul_ne_zero (mul_ne_zero hx hy) (sub_ne_zero.mpr sep)) (by linarith)

theorem p4Q2PZ37BMW_difference {X : Type} [MeasurableSpace X] (μ : Measure X)
    (τ : ℕ → X ≃ᵐ X) (pres : ∀ n, MeasurePreserving (τ n) μ μ)
    (F g : X → ℝ) (a : ℕ → ℝ) (hf : Integrable F μ)
    (shift : ∀ n, Integrable (fun x => F (τ n x)) μ)
    (lim : Tendsto (fun n => ∫ x, a n*(F (τ n x)-F x) ∂μ)
      atTop (𝓝 (∫ x, g x ∂μ))) : (∫ x, g x ∂μ) = 0 := by
  have h (n : ℕ) : (∫ x, a n*(F (τ n x)-F x) ∂μ) = 0 := by
    rw [integral_const_mul,integral_sub (shift n) hf,
      (pres n).integral_comp (τ n).measurableEmbedding F,sub_self,mul_zero]
  simp only [h] at lim
  exact tendsto_nhds_unique lim tendsto_const_nhds

theorem p4Q2PZ37BMW_ward {X : Type} [MeasurableSpace X] (μ : Measure X)
    (y z w f g h : X → ℝ)
    (p : Integrable (fun x => y x*f x) μ)
    (q : Integrable (fun x => z x*g x) μ) (r : Integrable (fun x => w x*h x) μ)
    (left : (∫ x, z x*g x-y x*f x ∂μ) = 0)
    (right : (∫ x, w x*h x-y x*f x ∂μ) = 0) :
    (∫ x, (z x*g x+w x*h x)/2 ∂μ) = ∫ x, y x*f x ∂μ := by
  rw [integral_sub q p] at left
  rw [integral_sub r p] at right
  rw [integral_div,integral_add q r]
  linarith

theorem p4Q2PZ37BMW_tangent (y z w : ℝ) :
    y*((z^2+w^2)/2) + z*(-y*z/2) + w*(-y*w/2) = 0 := by
  ring

theorem p4Q2PZ37BMW_speed (u y z w : ℝ) (sphere : u^2+y^2+z^2+w^2 = 1) :
    ((z^2+w^2)/2)^2+(-y*z/2)^2+(-y*w/2)^2 ≤ (z^2+w^2)/4 ∧
    (z^2+w^2)/4 ≤ 1/4 := by
  constructor
  · linarith [congrArg (fun t : ℝ => t*(z^2+w^2)) sphere,
      mul_nonneg (sq_nonneg u) (add_nonneg (sq_nonneg z) (sq_nonneg w))]
  · linarith [sq_nonneg u,sq_nonneg y]

theorem p4Q2PZ37BMW_acceleration (u y z w : ℝ) (sphere : u^2+y^2+z^2+w^2 = 1) :
    |z*(-y*z/2)+w*(-y*w/2)| ≤ 1/2 := by
  have h : |y| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg u,sq_nonneg z,sq_nonneg w]
  rw [show z*(-y*z/2)+w*(-y*w/2) = -y*((z^2+w^2)/2) by ring,
    abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ (z^2+w^2)/2 by positivity)]
  exact (mul_le_of_le_one_left (by positivity) h).trans
    (by linarith [sq_nonneg u,sq_nonneg y])

theorem p4Q2PZ37BMW_meanFee {X : Type} [MeasurableSpace X] (μ : Measure X)
    (b y z w : X → ℝ) (hb : Integrable b μ)
    (hz : Integrable (fun x => (z x)^2) μ) (hw : Integrable (fun x => (w x)^2) μ)
    (vel : ∀ x, b x ≤ ((z x)^2+(w x)^2)/4)
    (iz : (∫ x, (z x)^2 ∂μ) = ∫ x, (y x)^2 ∂μ)
    (iw : (∫ x, (w x)^2 ∂μ) = ∫ x, (y x)^2 ∂μ) :
    (∫ x, b x ∂μ) ≤ (∫ x, (y x)^2 ∂μ)/2 := by
  have h := integral_mono hb ((hz.add hw).div_const 4) vel
  change (∫ x, b x ∂μ) ≤ ∫ x, ((z x)^2+(w x)^2)/4 ∂μ at h
  rw [integral_div,integral_add hz hw,iz,iw] at h
  linarith

theorem p4Q2PZ37BMW_weight (m b τ δ : ℝ) (hm : 0 < m) (hb : 0 ≤ b)
    (ht : 0 < τ) (fee : b ≤ m/2) (pos : 0 < δ) :
    δ^2*m - (δ^2*m)^2/(δ^2*m+2704*(b/τ)) ≤ 1352*m/τ := by
  let C := δ^2*m
  let W := 2704*(b/τ)
  have hc : 0 < C := by unfold C; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  change C-C^2/(C+W) ≤ _
  apply le_trans (b := W)
  · rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < C+W)]
    nlinarith [sq_nonneg W]
  · unfold W
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) ht.le

theorem p4Q2PZ37BMW_trial (δ m b τ : ℕ → ℝ) (n : ℕ) (a X : ℝ)
    (ha : a ≤ 1) (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (total : (∑ i ∈ Finset.range n, δ i) = X-1)
    (pos : ∀ i < n, 0 < δ i) (hm : ∀ i < n, 0 < m i)
    (ht : ∀ i < n, 0 < τ i) (hb : ∀ i < n, 0 ≤ b i)
    (fee : ∀ i < n, b i ≤ m i/2)
    (test : (∑ i ∈ Finset.range n, m i/τ i) ≤ 19/676) :
    ∃ t α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧
      (∑ i ∈ Finset.range n, ((δ i)⁻¹+(1+t i)^2*m i)*(α i-α (i+1))^2) +
      (∑ i ∈ Finset.range n, (t i)^2*(b i/τ i)*(α (i+1))^2) ≤ 1/30 := by
  let C := fun i => (δ i)^2*m i
  let A := fun i => C i + 2704*(b i/τ i)
  let ρ := fun i (t : ℝ) => (1+t)^2*m i
  let V := fun i (t : ℝ) => t^2*(b i/τ i)
  have curv (i : ℕ) (hi : i < n) : 0 < A i := by
    exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos (pos i hi) 2) (hm i hi))
      (mul_nonneg (by norm_num) (div_nonneg (hb i hi) (ht i hi).le))
  have gram (i : ℕ) (_ : i < n) (t : ℝ) :
      (δ i)^2*ρ i t+2704*V i t = C i+2*C i*t+A i*t^2 := by
    unfold ρ V A C
    ring
  have cost : (∑ i ∈ Finset.range n, (C i-(C i)^2/A i)) ≤ 38 := by
    have h := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
      p4Q2PZ37BMW_weight (m i) (b i) (τ i) (δ i) (hm i (Finset.mem_range.mp hi))
        (hb i (Finset.mem_range.mp hi)) (ht i (Finset.mem_range.mp hi))
        (fee i (Finset.mem_range.mp hi)) (pos i (Finset.mem_range.mp hi)))
    simp only [mul_div_assoc,← Finset.mul_sum] at h
    unfold A C
    linarith
  obtain ⟨t,α,_,h0,hn,h⟩ := p4Q2PZ37BMV_trial δ A C C ρ V n a X ha time scale total
    pos curv (fun i hi t => mul_nonneg (sq_nonneg _) (hm i hi).le)
    (fun i hi t => mul_nonneg (sq_nonneg _) (div_nonneg (hb i hi) (ht i hi).le)) gram cost
  exact ⟨t,α,h0,hn,h⟩

theorem p4Q2PZ37BMW_measurable {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : X → Submodule ℝ E) (F : X → E) (P : ℕ → X → E) (v : X → E)
    (closed : ∀ x, IsClosed (K x : Set E)) (mem : ∀ i x, P i x ∈ K x)
    (meas : ∀ i, Measurable (P i)) (lim : ∀ x, Tendsto (fun i => P i x) atTop (𝓝 (v x)))
    (e : ℕ → ℝ) (zero : Tendsto e atTop (𝓝 0))
    (test : ∀ x, ∀ y ∈ K x, ∀ᶠ i in atTop, ‖F x-P i x‖ ≤ ‖F x-y‖+e i) :
    Measurable v ∧ ∀ x, v x ∈ K x ∧ ∀ y ∈ K x, ‖F x-v x‖ ≤ ‖F x-y‖ := by
  refine ⟨measurable_of_tendsto_metrizable meas (tendsto_pi_nhds.mpr lim),fun x =>
    ⟨(closed x).mem_of_tendsto (lim x) (Eventually.of_forall (fun i => mem i x)),?_⟩⟩
  intro y hy
  have t : Tendsto (fun i => ‖F x-y‖+e i) atTop (𝓝 (‖F x-y‖+0)) :=
    tendsto_const_nhds.add zero
  rw [add_zero] at t
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (lim x)).norm) t (test x y hy)

theorem p4Q2PZ37BMW_variation (u y z w t : ℝ) (sphere : u^2+y^2+z^2+w^2 = 1)
    (small : |t| ≤ 1) :
    |t^2*(z*(-y*z/2)+w*(-y*w/2))| ≤ 1/2 := by
  rw [abs_mul,abs_pow] 
  exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [abs_nonneg t])).trans
    (p4Q2PZ37BMW_acceleration u y z w sphere)

theorem p4Q2PZ37BMW_amplitude (m b τ δ : ℝ) (hm : 0 < m) (hb : 0 ≤ b)
    (ht : 0 < τ) (p : 0 < δ) :
    |-(δ^2*m/(δ^2*m+2704*(b/τ)))| ≤ 1 := by
  rw [abs_neg,abs_of_nonneg (by positivity),div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem p4Q2PZ37BMW_robust (p q x y r s ε : ℝ)
    (tail : ε < q*((s-r)*y)^2) :
    ∃ t : ℝ, p*(t*x+r*x)^2+ε < q*(t*y+s*y)^2 := by
  refine ⟨-r,?_⟩
  rw [show -r*x+r*x = 0 by ring,show -r*y+s*y = (s-r)*y by ring]
  simpa using tail

theorem p4Q2PZ37BMW_extend {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E → ℝ) (γ : ℝ) (D V : Set E)
    (dense : ∀ x ∈ V, ∃ u : ℕ → E, (∀ i, u i ∈ D) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto (fun i => Q (u i)) atTop (𝓝 (Q x)))
    (core : ∀ x ∈ D, γ*‖x‖^2 ≤ Q x) : ∀ x ∈ V, γ*‖x‖^2 ≤ Q x := by
  intro x hx
  obtain ⟨u,hu,lim,energy⟩ := dense x hx
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (lim.norm.pow 2))
    energy (Eventually.of_forall (fun i => core _ (hu i)))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_modes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_ward
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_tangent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_speed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_acceleration
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_meanFee
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_variation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_amplitude
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_robust
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMW_extend
