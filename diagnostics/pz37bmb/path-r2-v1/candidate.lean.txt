import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportTensorV1_PZ37BMA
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

theorem p4Q2PZ37BMB_variation {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (h : E) (center : P h = 0) :
    IsGreatest (Set.range (fun y : E => 2*⟪h,y-P y⟫_ℝ-‖y-P y‖^2)) (‖h‖^2) := by
  constructor
  · refine ⟨h,?_⟩
    change 2*⟪h,h-P h⟫_ℝ-‖h-P h‖^2 = ‖h‖^2
    rw [center,sub_zero,real_inner_self_eq_norm_sq]
    ring
  · rintro _ ⟨y,rfl⟩
    have t := sq_nonneg ‖h-(y-P y)‖
    rw [norm_sub_sq_real] at t
    linarith

theorem p4Q2PZ37BMB_ratio {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (h : E) (center : P h = 0) (nz : h ≠ 0) :
    IsGreatest {r : ℝ | ∃ y : E, y-P y ≠ 0 ∧ r = ⟪h,y-P y⟫_ℝ^2/‖y-P y‖^2} (‖h‖^2) := by
  constructor
  · refine ⟨h,by rw [center,sub_zero]; exact nz,?_⟩
    rw [center,sub_zero,real_inner_self_eq_norm_sq]
    have pos := norm_pos_iff.mpr nz
    rw [eq_div_iff (by positivity : ‖h‖^2 ≠ 0)]
    ring
  · rintro _ ⟨y,hy,rfl⟩
    have pos := norm_pos_iff.mpr hy
    rw [div_le_iff₀ (by positivity : 0 < ‖y-P y‖^2),← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm h (y-P y)) 2

theorem p4Q2PZ37BMB_integral {X : Type} [MeasurableSpace X] (μ : Measure X)
    (h y : X → ℝ) (hh : Integrable (fun x => h x ^ 2) μ)
    (hy : Integrable (fun x => y x ^ 2) μ)
    (hp : Integrable (fun x => h x * y x) μ) :
    2*(∫ x, h x*y x ∂μ)-(∫ x, y x^2 ∂μ) ≤ ∫ x, h x^2 ∂μ := by
  rw [← integral_const_mul,← integral_sub (hp.const_mul (2:ℝ)) hy]
  apply integral_mono ((hp.const_mul (2:ℝ)).sub hy) hh
  intro x
  change 2*(h x*y x)-y x^2 ≤ h x^2
  nlinarith [sq_nonneg (h x-y x)]

theorem p4Q2PZ37BMB_projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s h y : E) (test : ⟪s,h⟫_ℝ = ‖h‖^2) (cross : ⟪s,y⟫_ℝ = ⟪h,y⟫_ℝ) :
    ‖s‖^2-(2*⟪s,y⟫_ℝ-‖y‖^2) = ‖s-h‖^2+‖h-y‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,test,cross]
  ring

theorem p4Q2PZ37BMB_relay {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hb : IsCoercive B)
    (D U : E →ₗ[ℝ] E) (rep : ∀ x y, B x y = ⟪D x,y⟫_ℝ) (g : E)
    (equiv : ∀ x, D (U x) = U (D x)) (fix : U g = g) :
    ∃ x, U x = x ∧ ∀ a b : ℝ, a • g-D (b • x) = (a-b) • g := by
  obtain ⟨x,h,k⟩ := p4Q2PZ37BMA_fiber B hb D U rep g equiv fix
  refine ⟨x,k,?_⟩
  intro a b
  rw [map_smul,h,sub_smul]

theorem p4Q2PZ37BMB_resistance (d v : ℕ → ℝ) (n : ℕ) (c : ℝ)
    (pos : ∀ i < n, 0 < v i) (total : ∑ i ∈ Finset.range n, d i = 1)
    (scale : c*(∑ i ∈ Finset.range n, 1/v i) = 1) :
    (∑ i ∈ Finset.range n, v i*(d i-c/v i)^2) =
      (∑ i ∈ Finset.range n, v i*d i^2)-c := by
  have h : ∀ i ∈ Finset.range n, v i*(d i-c/v i)^2 =
      v i*d i^2-2*c*d i+c^2*(1/v i) := by
    intro i hi
    have hv := pos i (Finset.mem_range.mp hi)
    field_simp; ring
  rw [Finset.sum_congr rfl h,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,total]
  linarith only [congrArg (fun z : ℝ => c*z) scale]

theorem p4Q2PZ37BMB_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (d : ℕ → ℝ) (start : x 0 = 0)
    (step : ∀ i, x (i+1) = x i+d i • z i) (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (n : ℕ) :
    ‖x n‖^2 = ∑ i ∈ Finset.range n, ‖z i‖^2*d i^2 := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [step,norm_add_sq_real,real_inner_smul_right,orth,ih,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs,Finset.sum_range_succ]
    ring

theorem p4Q2PZ37BMB_trial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (a M : ℝ) (n : ℕ) (ha : 0 < a) (hm : 0 < M)
    (start : x 0 = 0) (step : ∀ i, x (i+1) = x i+z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (first : a*‖z 0‖^2 ≤ M)
    (prop : ∀ i, ‖z (i+1)‖^2 ≤ ‖z i‖^2) (width : 30*M ≤ n*a)
    (h : E) (test : ⟪(1/(n:ℝ)) • x n,h⟫_ℝ = ‖h‖^2) :
    30*‖h‖^2 ≤ 1 := by
  have pos : 0 < (n:ℝ) := by
    by_contra hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) ha.le]
  have b : ∀ i, ‖z i‖^2 ≤ ‖z 0‖^2 := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (prop i).trans ih
  have t := p4Q2PZ37BLZ_walk x z _ start step orth b n
  have u : 30*‖z 0‖^2 ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_right _ ha
    linarith
  have v : 30*‖(1/(n:ℝ)) • x n‖^2 ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow]
    field_simp
    linarith [mul_le_mul_of_nonneg_left u pos.le]
  have w := sq_nonneg ‖(1/(n:ℝ)) • x n-h‖
  rw [norm_sub_sq_real,test] at w
  linarith

theorem p4Q2PZ37BMB_seed (a R S T B J M : ℝ) (ha : 0 < a)
    (score : 2*J = R+S+2*T-1) (spatial : S ≤ 16*B) (temp : T ≤ B)
    (localCost : a*(R-1)+18*(a*B) ≤ 2*M) :
    a*J ≤ M := by
  linarith only [localCost,congrArg (fun t : ℝ => a*t) score,
    mul_le_mul_of_nonneg_left spatial ha.le,mul_le_mul_of_nonneg_left temp ha.le]

theorem p4Q2PZ37BMB_gradient (a R S B β : ℝ) (ha : 0 < a) (_hb : 0 ≤ β)
    (pair : 2 ≤ a*(1+R+S+4*B)) (face : S ≤ 16*B) (grad : 2*B ≤ β*R) :
    2-a ≤ a*(1+10*β)*R := by
  linarith only [pair,mul_le_mul_of_nonneg_left face ha.le,
    mul_le_mul_of_nonneg_left grad ha.le]

theorem p4Q2PZ37BMB_decay (B S W q : ℝ) (hb : 0 ≤ B) (hq : q < 1)
    (space : W*B-24*B/(1-q) ≤ S) (long : 48 ≤ W*(1-q)) :
    W*B/2 ≤ S := by
  have e : 24*B/(1-q) ≤ W*B/2 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-q)]
    linarith [mul_le_mul_of_nonneg_right long hb]
  linarith

theorem p4Q2PZ37BMB_window (a M k : ℝ) (ha : 0 < a) (hm : 0 < M)
    (hk : 0 < k) (time : 5*k*(30*M+a) ≤ 1) :
    ∃ n : ℕ, 30*M ≤ n*a ∧ 5*k*(n*a) ≤ 1 := by
  let n := ⌈30*M/a⌉₊
  have l : 30*M/a ≤ (n:ℝ) := Nat.le_ceil _
  have r : (n:ℝ) < 30*M/a+1 := Nat.ceil_lt_add_one (by positivity)
  have u : (n:ℝ)*a < 30*M+a := by
    have s : (n:ℝ)-1 < 30*M/a := by linarith
    rw [lt_div_iff₀ ha] at s
    linarith
  exact ⟨n,(div_le_iff₀ ha).mp l,by linarith [mul_lt_mul_of_pos_left u hk]⟩

theorem p4Q2PZ37BMB_boundary {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f l h : E) (unit : ‖f‖ = 1) (a : ⟪f,l⟫_ℝ = 0)
    (b : ⟪f,h⟫_ℝ = 0) (c : ⟪l,h⟫_ℝ = 0)
    (left : 30*‖l‖^2 ≤ 1) (right : 30*‖h‖^2 ≤ 1) :
    ‖f+(l+h)‖^2 ≤ 16/15 := by
  rw [norm_add_sq_real,inner_add_right,a,b,norm_add_sq_real,c,unit]
  linarith

theorem p4Q2PZ37BMB_acceleration {X : Type} [MeasurableSpace X] (μ : Measure X)
    (h L A : X → ℝ) (idn : ∀ x, A x = h x^2-L x)
    (ha : Integrable (fun x => |A x|) μ) (hh : Integrable (fun x => h x^2) μ)
    (hl : Integrable (fun x => |L x|) μ) (C : ℝ)
    (small : 30*(∫ x, h x^2 ∂μ) ≤ 1) (cap : (∫ x, |L x| ∂μ) ≤ C) :
    (∫ x, |A x| ∂μ) ≤ C+1/30 := by
  have t : (∫ x, |A x| ∂μ) ≤ ∫ x, h x^2+|L x| ∂μ := by
    apply integral_mono ha (hh.add hl)
    intro x
    change |A x| ≤ h x^2+|L x|
    rw [idn]
    exact abs_le.mpr ⟨by linarith [le_abs_self (L x),sq_nonneg (h x)],
      by linarith [neg_le_abs (L x)]⟩
  rw [integral_add hh hl] at t
  linarith

theorem p4Q2PZ37BMB_optimal {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] (D L : F →ₗ[ℝ] E) (s : E) (x : F)
    (normal : ∀ y, ⟪s-D x,D y⟫_ℝ = ⟪L x,L y⟫_ℝ) (y : F) :
    ‖s-D (x+y)‖^2+‖L (x+y)‖^2 =
      ‖s-D x‖^2+‖L x‖^2+(‖D y‖^2+‖L y‖^2) := by
  rw [map_add,map_add,sub_add_eq_sub_sub,norm_sub_sq_real,norm_add_sq_real,normal]
  ring

theorem p4Q2PZ37BMB_trialBound (m J A C R : ℝ) (hm : 0 < m) (price : m*C ≤ J)
    (trial : A ≤ (1-m/(m+1))^2*J+(m/(m+1))^2*C+R) :
    (m+1)*(A-R) ≤ J := by
  have hp : 0 < m+1 := by linarith
  field_simp at trial
  apply le_of_mul_le_mul_right _ hp
  linarith only [trial,mul_le_mul_of_nonneg_left price hm.le]

theorem p4Q2PZ37BMB_limit (G H : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) (x y m M : ℝ)
    (hg : ∀ j, Tendsto (G j) atTop (𝓝 (g j))) (hh : ∀ j, Tendsto (H j) atTop (𝓝 (h j)))
    (hx : Tendsto g atTop (𝓝 x)) (hy : Tendsto h atTop (𝓝 y))
    (hm : 0 < m) (hp : 0 < M) (coerc : ∀ j n, m*G j n ≤ H j n)
    (lower : ∀ j n, ∃ p K : ℝ, 1/4 ≤ p ∧ 0 < K ∧ K ≤ 28*M ∧ p^2/(2*K) ≤ G j n) :
    m*(1/(896*M)) ≤ y ∧ 0 < y := by
  apply p4Q2PZ37BMA_limit G H g h x y m M hg hh hx hy hm hp coerc
  intro j n
  obtain ⟨p,K,hp₁,hk,hk₁,le⟩ := lower j n
  have r : 1/(896*M) ≤ p^2/(2*K) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 896*M) (by positivity : 0 < 2*K)]
    linarith only [hk₁,mul_le_mul_of_nonneg_right (show 1/16 ≤ p^2 by nlinarith) hp.le]
  have t := (div_le_iff₀ (by positivity : 0 < 896*M)).mp (r.trans le)
  linarith

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_variation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_relay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_resistance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_seed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_gradient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_acceleration
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_optimal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_trialBound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMB_limit
