import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreControlV1_PZ37BMQ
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

theorem p4Q2PZ37BMR_row (c : ℕ → ℝ) (i m : ℕ) :
    (∑ j ∈ Finset.range m, (c (i+j)-c (i+j+1))) = c i-c (i+m) := by
  have h := p4Q2PZ37BMQ_sum (fun j => -c (i+j)) m
  simp only [Nat.add_zero, ← Nat.add_assoc, neg_sub_neg] at h
  exact h

theorem p4Q2PZ37BMR_exact {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : E) (u : ℕ → E) (c : ℕ → ℝ) (m : ℕ)
    (score : ∀ i, ⟪s,u i⟫_ℝ = -c i)
    (gram : ∀ i j, ⟪u i,u j⟫_ℝ = c (i+j)-c (i+j+1)) :
    ‖s + ∑ i ∈ Finset.range m, u i‖^2 =
      ‖s‖^2 - (∑ i ∈ Finset.range m, c i) - ∑ i ∈ Finset.range m, c (i+m) := by
  rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq (∑ i ∈ Finset.range m, u i)]
  rw [sum_inner]
  simp only [inner_sum, score, gram, p4Q2PZ37BMR_row, Finset.sum_neg_distrib]
  rw [Finset.sum_sub_distrib]
  ring

theorem p4Q2PZ37BMR_finite {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : E) (u : ℕ → E) (c : ℕ → ℝ) (m : ℕ)
    (pos : ∀ i, 0 ≤ c i) (score : ∀ i, ⟪s,u i⟫_ℝ = -c i)
    (gram : ∀ i j, ⟪u i,u j⟫_ℝ = c (i+j)-c (i+j+1)) :
    (∑ i ∈ Finset.range m, c i) ≤ ‖s‖^2 := by
  have h := sq_nonneg ‖s + ∑ i ∈ Finset.range m, u i‖
  rw [p4Q2PZ37BMR_exact s u c m score gram] at h
  linarith [Finset.sum_nonneg (s := Finset.range m) (fun i _ => pos (i+m))]

theorem p4Q2PZ37BMR_series {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : E) (u : ℕ → E) (c : ℕ → ℝ)
    (pos : ∀ i, 0 ≤ c i) (score : ∀ i, ⟪s,u i⟫_ℝ = -c i)
    (gram : ∀ i j, ⟪u i,u j⟫_ℝ = c (i+j)-c (i+j+1)) :
    Summable c ∧ (∑' i, c i) ≤ ‖s‖^2 := by
  have b := fun m => p4Q2PZ37BMR_finite s u c m pos score gram
  have hc : Summable c := summable_of_sum_range_le pos b
  exact ⟨hc,le_of_tendsto hc.hasSum.tendsto_sum_nat (Eventually.of_forall b)⟩

theorem p4Q2PZ37BMR_stop (c : ℕ → ℕ → ℝ) (n N m : ℕ) (I : ℝ)
    (mono : ∀ i, Antitone (fun j => c j i)) (hn : n ≤ N)
    (floorI : (∑ i ∈ Finset.range m, c n i) ≤ I)
    (bad : 1/30 < ∑ i ∈ Finset.range m, c N i) : 1/30 < I := by
  exact bad.trans_le ((Finset.sum_le_sum (fun i _ => mono i hn)).trans floorI)

theorem p4Q2PZ37BMR_solve {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E) (b : E)
    (coer : ∀ x, ‖x‖^2 ≤ ⟪H x,x⟫_ℝ) :
    ∃! w, H w = -b := by
  have inj : Function.Injective H := by
    intro x y h
    have a := coer (x-y)
    rw [map_sub,h,sub_self,inner_zero_left] at a
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)] : ‖x-y‖ = 0))
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective.mp inj) (-b)
  exact ⟨w,hw,fun _ hv => inj (hv.trans hw.symm)⟩

theorem p4Q2PZ37BMR_feedback {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (H : E →ₗ[ℝ] E) (b : E) (q : ℝ)
    (symm : ∀ x y, ⟪H x,y⟫_ℝ = ⟪H y,x⟫_ℝ)
    (coer : ∀ x, ‖x‖^2 ≤ ⟪H x,x⟫_ℝ) :
    ∃ w, H w = -b ∧ ∀ v,
      q + ⟪b,w⟫_ℝ + ‖v-w‖^2 ≤ q + 2*⟪b,v⟫_ℝ + ⟪H v,v⟫_ℝ := by
  obtain ⟨w,hw,_⟩ := p4Q2PZ37BMR_solve H b coer
  refine ⟨w,hw,fun v => ?_⟩
  have a := coer (v-w)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,symm v w,hw,
    inner_neg_left,inner_neg_left] at a
  linarith

theorem p4Q2PZ37BMR_update {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H B K : E →ₗ[ℝ] E) (x y : E)
    (symm : ∀ u v, ⟪H u,v⟫_ℝ = ⟪H v,u⟫_ℝ)
    (law : ∀ z, H (K z) = -B z) : ⟪B x,K y⟫_ℝ = ⟪B y,K x⟫_ℝ := by
  have h := symm (K x) (K y)
  rw [law,law,inner_neg_left,inner_neg_left] at h
  linarith

theorem p4Q2PZ37BMR_band (a D E b : ℝ) (ha : 0 < a)
    (energy : (D-(1-a/2))^2 ≤ a^2/256)
    (var : E-D^2 ≤ a^2/256)
    (obs : a^2*b = a*(1+1/4)*(1-D)-(1-2*D+E)-(1/4)*a^2) :
    1/10 < b := by
  apply p4Q2PZ37BMQ_tune a 1 D E b ha rfl _ _ (by simpa only [mul_one] using obs)
  · rw [abs_le]
    constructor <;> nlinarith
  · linarith

theorem p4Q2PZ37BMR_weight {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f g ρ : X → ℝ) (τ : X → X) (odd : ∀ x, f (τ x) = -f x)
    (even : ∀ x, g (τ x) = g x) (act : ∀ x, ρ (τ x) = ρ x)
    (inv : ∀ F : X → ℝ, (∫ x, F (τ x) ∂μ) = ∫ x, F x ∂μ) :
    (∫ x, f x*(g x*ρ x) ∂μ) = 0 := by
  exact p4Q2PZ37BMQ_pair μ f (fun x => g x*ρ x) τ odd
    (fun x => congrArg₂ (· * ·) (even x) (act x)) (inv (fun x => f x*(g x*ρ x)))

theorem p4Q2PZ37BMR_error (u k M v d D C ε : ℝ)
    (id : u = -2*d*M*v+k) (err : |k| ≤ ε) (dm : |d| * |M| ≤ D)
    (vel : |v| ≤ C) : |u| ≤ 2*D*C+ε := by
  have h := p4Q2PZ37BMQ_stein u v M d k ε id err
  have hd : 0 ≤ D := le_trans (by positivity) dm
  linarith [mul_le_mul_of_nonneg_right dm (abs_nonneg v),mul_le_mul_of_nonneg_left vel hd]

theorem p4Q2PZ37BMR_path (U S W : ℕ → ℝ) (n : ℕ) (I A v T D C ε k a : ℝ)
    (clock : 5*k*(n:ℝ)*a ≤ 1)
    (move : ∀ i < n, S i+W i+U (i+1) ≤ U i)
    (pos : 0 ≤ U n) (small : U 0 ≤ 1/30)
    (info : I ≤ ∑ i ∈ Finset.range n, S i) (fee : ∀ i, 0 ≤ W i)
    (acc : A ≤ 2*D*C+ε) (speed : v ≤ C) (cost : T ≤ 16*A+9*(5/4*v)) :
    5*k*(n:ℝ)*a ≤ 1 ∧ I + (∑ i ∈ Finset.range n, W i) ≤ 1/30 ∧
    I ≤ 1/30 ∧ T ≤ 32*D*C+16*ε+45/4*C := by
  have h := p4Q2PZ37BMQ_transport U S W n move pos small
  have w := Finset.sum_nonneg (s := Finset.range n) (fun i _ => fee i)
  have j := p4Q2PZ37BMQ_joint I _ A v T (1/30) D C ε info (by linarith) le_rfl acc speed cost
  exact ⟨clock,by linarith,j.1,j.2.2⟩

theorem p4Q2PZ37BMR_limit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → ℕ → E) (m L : ℝ) (hm : 0 < m)
    (orth : ∀ n, ∀ i < 4, ∀ j < i, ⟪x n j,x n i⟫_ℝ = 0)
    (diag : ∀ n, ∀ i < 4, m ≤ ‖x n i‖^2)
    (lim : Tendsto (fun n => ‖∑ i ∈ Finset.range 4, x n i‖^2) atTop (𝓝 L)) :
    0 < L := by
  have h : 4*m ≤ L := ge_of_tendsto lim (Eventually.of_forall
    (fun n => p4Q2PZ37BMQ_sectors (x n) m (orth n) (diag n)))
  linarith

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_stop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_solve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_feedback
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_update
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMR_limit
