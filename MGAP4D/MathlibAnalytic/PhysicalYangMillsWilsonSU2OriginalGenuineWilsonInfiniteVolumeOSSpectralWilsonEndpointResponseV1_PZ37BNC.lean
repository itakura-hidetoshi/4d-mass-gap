import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFourColorTransportV1_PZ37BNB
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

theorem p4Q2PZ37BNC_fubini {G : Type} [MeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
    (A B : G → ℝ) (f : G → G → ℝ)
    (i : Integrable (Function.uncurry (fun x y => Real.exp (A x + B y)*f x y)) (μ.prod μ)) :
    (∫ x, Real.exp (A x)*(∫ y, Real.exp (B y)*f x y ∂μ) ∂μ) =
    (∫ y, Real.exp (B y)*(∫ x, Real.exp (A x)*f x y ∂μ) ∂μ) := by
  have h := integral_integral_swap i
  simp only [Real.exp_add,mul_assoc,integral_const_mul] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem p4Q2PZ37BNC_cross (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (v : ℝ → ℝ) (m : ℝ)
    (l : Integrable (fun p : ℝ × ℝ => v p.1) (μ.prod ν))
    (r : Integrable (fun p : ℝ × ℝ => v p.2) (μ.prod ν))
    (mass : μ.real Set.univ + ν.real Set.univ = 1)
    (mean : m = (∫ x, v x ∂μ) + ∫ x, v x ∂ν) :
    (∫ p, v p.2 - v p.1 ∂μ.prod ν) =
      m*μ.real Set.univ - (∫ x, v x ∂μ) := by
  have a := integral_prod_mul (μ := μ) (ν := ν) (fun _ => (1:ℝ)) v
  have b := integral_prod_mul (μ := μ) (ν := ν) v (fun _ => (1:ℝ))
  simp only [one_mul,mul_one,integral_const,smul_eq_mul] at a b
  rw [integral_sub r l,a,b,mean]
  linarith [congrArg (fun t : ℝ => t*(∫ x, v x ∂μ)) mass]

theorem p4Q2PZ37BNC_flux (ν : Measure (ℝ × ℝ)) (v : ℝ → ℝ) (k G w U : ℝ)
    (hk : 0 ≤ k) (p : 0 < G) (u : |U| ≤ 1)
    (lip : ∀ᵐ z ∂ν, |v (k*z.2)-v (k*z.1)| ≤ k*(z.2-z.1))
    (i : Integrable (fun z => z.2-z.1) ν)
    (j : Integrable (fun z => k*(v (k*z.2)-v (k*z.1))) ν)
    (bound : (∫ z, z.2-z.1 ∂ν) ≤ G)
    (identity : (∫ z, k*(v (k*z.2)-v (k*z.1)) ∂ν) = (∫ z, z.2-z.1 ∂ν)-G*w) :
    |((∫ z, z.2-z.1 ∂ν)/G-w)*U| ≤ k^2 := by
  have b := p4Q2PZ37BNB_pairs ν v k hk lip i j
  rw [identity] at b
  have e := p4Q2PZ37BNB_remainder k _ G _ U p bound b u
  rwa [sub_div,mul_div_cancel_left₀ _ p.ne'] at e

theorem p4Q2PZ37BNC_schur (S : Finset ℕ) (K : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) (r : ℝ)
    (hr : 0 < r) (hk : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    (row : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ r)
    (col : ∀ j ∈ S, ∑ i ∈ S, K i j ≤ r)
    (hy : ∀ i ∈ S, 0 ≤ y i) (step : ∀ i ∈ S, y i ≤ ∑ j ∈ S, K i j*x j) :
    (∑ i ∈ S, (y i)^2) ≤ r^2*∑ j ∈ S, (x j)^2 := by
  have a (i : ℕ) (hi : i ∈ S) :
      (y i)^2 ≤ r*∑ j ∈ S, K i j*(x j)^2 := by
    have t : (∑ j ∈ S, 2*r*y i*(K i j*x j)) ≤
        ∑ j ∈ S, ((y i)^2*K i j+r^2*(K i j*(x j)^2)) := by
      apply Finset.sum_le_sum
      intro j hj
      linarith only [mul_nonneg (hk i hi j hj) (sq_nonneg (y i-r*x j))]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at t
    apply le_of_mul_le_mul_left _ hr
    linarith only [t,mul_le_mul_of_nonneg_left (row i hi) (sq_nonneg (y i)),
      mul_le_mul_of_nonneg_left (step i hi) (mul_nonneg (by positivity : 0 ≤ 2*r) (hy i hi))]
  refine (Finset.sum_le_sum a).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (col j hj) (sq_nonneg _)

theorem p4Q2PZ37BNC_decay (V D : ℕ → ℝ) (r c : ℝ) (small : r < 1)
    (hc : 0 ≤ c) (d : ∀ n, 0 ≤ D n)
    (shrink : ∀ n, D (n+1) ≤ r*D n)
    (cov : ∀ n, V n - V (n+1) ≤ c*D n)
    (lim : Tendsto V atTop (𝓝 0)) :
    (1-r)*V 0 ≤ c*D 0 := by
  have a (n : ℕ) : (1-r)*(V 0 - V n) ≤ c*(D 0-D n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      linarith only [ih,mul_le_mul_of_nonneg_left (cov n) (sub_nonneg.mpr small.le),
        mul_le_mul_of_nonneg_left (shrink n) hc]
  have t : Tendsto (fun n => (1-r)*(V 0-V n)) atTop (𝓝 ((1-r)*(V 0-0))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub lim))
  rw [sub_zero] at t
  apply le_of_tendsto t
  exact Eventually.of_forall fun n => (a n).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (d n)) hc)

theorem p4Q2PZ37BNC_ratio (b U V A : ℝ) (hb : 0 ≤ b) (top : b ≤ 1/6912)
    (hu : 0 ≤ U) (ha : 0 ≤ A)
    (upper : 4*(1-36*b)*U ≤ (102*b)^2*A)
    (lower : (1-228*b)*A ≤ 4*V) : 4096*U ≤ V := by
  have k : (102*b)^2 ≤ (102/6912:ℝ)^2 := by nlinarith
  linarith only [hu,ha,upper,lower,mul_le_mul_of_nonneg_right top hu,
    mul_le_mul_of_nonneg_right top ha,mul_le_mul_of_nonneg_right k ha]

theorem p4Q2PZ37BNC_lazy {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (a : ℝ) (ha : 0 ≤ a) (ratio : 4096*‖y‖^2 ≤ ‖x‖^2) (unit : ‖x‖ = 1) :
    ‖((1-a/2) • x+(a/2) • y)-(1-a/2) • x‖ ≤ a/128 := by
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h : ‖y‖ ≤ 1/64 := by nlinarith [norm_nonneg y]
  linarith [mul_le_mul_of_nonneg_left h ha]

theorem p4Q2PZ37BNC_window (n : ℕ) (a X : ℝ) (ha : 0 ≤ a) (small : a ≤ 1/32)
    (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1) :
    1/8 ≤ (1-a/2)^n ∧ (1-a/2)^n ≤ 1/7 := by
  have l := p4Q2PZ37BMT_growth a X n (by linarith) time scale
  have u := p4Q2PZ37BNB_top a X n ha small time scale
  rw [Nat.mul_comm,pow_mul] at scale
  have p : 0 ≤ (1-a/2)^n := pow_nonneg (by linarith) _
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg ((1-a/2)^n))]
  · nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg ((1-a/2)^n))]

theorem p4Q2PZ37BNC_product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → E →ₗ[ℝ] E) (x : E) (y : ℕ → E) (n : ℕ) (r ε : ℝ)
    (hr : 0 ≤ r) (init : y 0 = x)
    (step : ∀ i < n, y (i+1) = T i (y i))
    (contract : ∀ i < n, ∀ z, ‖T i z‖ ≤ ‖z‖)
    (band : ∀ i < n, ‖T i x-r • x‖ ≤ (1-r)*ε) :
    ‖y n-r^n • x‖ ≤ (1-r^n)*ε := by
  have a (m : ℕ) (hm : m ≤ n) : ‖y m-r^m • x‖ ≤ (1-r^m)*ε := by
    induction m with
    | zero => simp [init]
    | succ m ih =>
      have h : m < n := hm
      have idn : y (m+1)-r^(m+1) • x =
          T m (y m-r^m • x)+r^m • (T m x-r • x) := by
        rw [step m h,map_sub,map_smul,smul_sub,smul_smul,pow_succ]
        abel
      rw [idn]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr m),pow_succ]
      linarith only [(contract m h (y m-r^m • x)).trans (ih h.le),
        mul_le_mul_of_nonneg_left (band m h) (pow_nonneg hr m)]
  exact a n le_rfl

theorem p4Q2PZ37BNC_stationary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ → E →ₗ[ℝ] E) (x : E) (g : ℕ → E) (n : ℕ)
    (step : ∀ i < n, g (i+1) = T i (g i) + (1/8:ℝ) • (x-T i x)) :
    ∀ i < n, x-(8:ℝ) • g (i+1) = T i (x-(8:ℝ) • g i) := by
  intro i hi
  rw [step i hi,map_sub,map_smul]
  module

theorem p4Q2PZ37BNC_endpoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℕ → E →ₗ[ℝ] E) (x : E) (g : ℕ → E) (n : ℕ) (a X : ℝ)
    (unit : ‖x‖ = 1) (init : g 0 = 0)
    (step : ∀ i < n, g (i+1) = T i (g i) + (1/8:ℝ) • (x-T i x))
    (contract : ∀ i < n, ∀ z, ‖T i z‖ ≤ ‖z‖)
    (band : ∀ i < n, ‖T i x-(1-a/2) • x‖ ≤ a/16)
    (ha : 0 ≤ a) (small : a ≤ 1/32)
    (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1) :
    3/32 ≤ ⟪x,g n⟫_ℝ ∧ ‖g n‖^2 ≤ 1/32 ∧
      1/64 ≤ ⟪x,x-(8:ℝ) • g n⟫_ℝ := by
  obtain ⟨lo,hi⟩ := p4Q2PZ37BNC_window n a X ha small time scale
  have h := p4Q2PZ37BNC_product T x (fun i => x-(8:ℝ) • g i) n (1-a/2) (1/8)
    (by linarith) (by simp [init]) (p4Q2PZ37BNC_stationary T x g n step) contract
    (by intro i h; linarith [band i h])
  let r := (1-a/2)^n
  change ‖x-(8:ℝ) • g n-r • x‖ ≤ (1-r)*(1/8) at h
  have b := abs_real_inner_le_norm x (x-(8:ℝ) • g n-r • x)
  rw [unit,one_mul,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,unit] at b
  have e : (8:ℝ) • g n = (1-r) • x-(x-(8:ℝ) • g n-r • x) := by module
  have z := norm_sub_le ((1-r) • x) (x-(8:ℝ) • g n-r • x)
  rw [← e,norm_smul,norm_smul,unit,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 8),abs_of_nonneg (show 0 ≤ 1-r by unfold r; linarith)] at z
  change 1/8 ≤ r at lo
  change r ≤ 1/7 at hi
  obtain ⟨b1,b2⟩ := abs_le.mp (b.trans h)
  refine ⟨by linarith,?_,?_⟩
  · have u : ‖g n‖ ≤ 9/64 := by linarith
    nlinarith [norm_nonneg (g n)]
  · rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_smul_right,unit]
    linarith

theorem p4Q2PZ37BNC_response {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x s : E) (unit : ‖x‖ = 1) (resp : 3/32 ≤ ⟪x,s⟫_ℝ) :
    9/1024 ≤ ‖s‖^2 := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm x s)
  rw [unit,one_mul] at h
  nlinarith

theorem p4Q2PZ37BNC_path (m : ℕ → ℝ) (a : ℝ) (n : ℕ) (ha : 0 ≤ a)
    (time : (n:ℝ)*a = 4) (bound : ∀ i < n, m i ≤ 1) :
    (∑ i ∈ Finset.range n, a/2*(1/8)^2*m i) ≤ 1/32 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, a/2*(1/8:ℝ)^2 := by
      exact Finset.sum_le_sum fun i h =>
        mul_le_of_le_one_right (by positivity) (bound i (Finset.mem_range.mp h))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; linarith

theorem p4Q2PZ37BNC_obstruction {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x s : E) (unit : ‖x‖ = 1) (info : ‖s‖^2 ≤ 1/30) :
    |⟪x,s⟫_ℝ| < 1/5 := by
  have h := abs_real_inner_le_norm x s
  rw [unit,one_mul] at h
  nlinarith [norm_nonneg s]

theorem p4Q2PZ37BNC_axes (G D W : Fin 4 → ℕ → ℝ) (g d : Fin 4 → ℝ) (c : ℝ)
    (hg : ∀ i, Tendsto (G i) atTop (𝓝 (g i)))
    (hd : ∀ i, Tendsto (D i) atTop (𝓝 (d i)))
    (hw : ∀ i, Tendsto (W i) atTop (𝓝 0))
    (gram : ∀ i n, 1/64 ≤ G i n)
    (gap : ∀ i n, c*G i n ≤ D i n + W i n) :
    ∀ i, 0 < g i ∧ c ≤ d i / g i := by
  exact p4Q2PZ37BNB_axes G D W g d c (1/64) hg hd hw gram gap (by norm_num)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_fubini
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_schur
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_lazy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_stationary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNC_axes
