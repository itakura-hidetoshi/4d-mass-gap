import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHorizontalGaugeWardV1_PZ37BLW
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

theorem p4Q2PZ37BLWH_phase (θ u N q : ℝ) :
    (Real.sin θ*u+N*Real.cos θ*q)^2+(Real.cos θ*u-N*Real.sin θ*q)^2 =
    u^2+N^2*q^2 := by
  calc
    _ = (Real.sin θ^2+Real.cos θ^2)*(u^2+N^2*q^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,one_mul]

theorem p4Q2PZ37BLWH_select {X : Type} [MeasurableSpace X] (μ : Measure X)
    (θ u q : X → ℝ) (N : ℝ)
    (D E : X → ℝ) (hD : ∀ x, D x = Real.sin (θ x)*u x+N*Real.cos (θ x)*q x)
    (hE : ∀ x, E x = Real.cos (θ x)*u x-N*Real.sin (θ x)*q x)
    (id₁ : Integrable (fun x => D x^2) μ) (id₂ : Integrable (fun x => E x^2) μ)
    (iq : Integrable (fun x => q x^2) μ) (mass : 8 ≤ ∫ x, q x^2 ∂μ) :
    4*N^2 ≤ (∫ x, D x^2 ∂μ) ∨ 4*N^2 ≤ (∫ x, E x^2 ∂μ) := by
  have b : N^2*(∫ x, q x^2 ∂μ) ≤ (∫ x, D x^2 ∂μ)+(∫ x, E x^2 ∂μ) := by
    rw [← integral_const_mul, ← integral_add id₁ id₂]
    apply integral_mono (iq.const_mul (N^2)) (id₁.add id₂)
    intro x
    change N^2*q x^2 ≤ D x^2+E x^2
    rw [hD,hE,p4Q2PZ37BLWH_phase]
    exact le_add_of_nonneg_left (sq_nonneg _)
  by_contra! h
  linarith only [b,h.1,h.2,mul_le_mul_of_nonneg_left mass (sq_nonneg N)]

theorem p4Q2PZ37BLWH_frequency (H β a C : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, 1 ≤ (N:ℝ) ∧ C ≤ (N:ℝ) ∧ 60*H ≤ (N:ℝ)^2 ∧
      960*β ≤ (N:ℝ)^2*a ∧ 1200*a*β ≤ (N:ℝ)^2 := by
  obtain ⟨N,h⟩ := exists_nat_gt (max (max 1 C) (max (60*H) (max (960*β/a) (1200*a*β))))
  rcases max_lt_iff.mp h with ⟨i,j⟩
  rcases max_lt_iff.mp i with ⟨i₁,i₂⟩
  rcases max_lt_iff.mp j with ⟨j₁,j₂⟩
  rcases max_lt_iff.mp j₂ with ⟨k₁,k₂⟩
  have e : (N:ℝ) ≤ (N:ℝ)^2 := by nlinarith
  exact ⟨N,i₁.le,i₂.le,j₁.le.trans e,(div_le_iff₀ ha).mp (k₁.le.trans e),k₂.le.trans e⟩

theorem p4Q2PZ37BLWH_scale (N H β a n R S B : ℝ)
    (hn : 0 ≤ n) (hp : 0 < N)
    (h₁ : 60*H ≤ N^2) (h₂ : 960*β ≤ N^2*a) (h₃ : 1200*a*β ≤ N^2)
    (parts : (R-1)*N^2 ≤ H) (speed : B*N^2 ≤ β) (space : S ≤ 16*n*B)
    (ha : 0 < a) :
    R ≤ 61/60 ∧ S ≤ 1/60*(n*a) ∧ B*a ≤ 1/1200 := by
  have pos : 0 < N^2 := by positivity
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ pos
    linarith only [parts,h₁]
  · have e : 960*B ≤ a := by
      apply le_of_mul_le_mul_right _ pos
      linarith only [speed,h₂]
    linarith only [space,mul_le_mul_of_nonneg_left e hn]
  apply le_of_mul_le_mul_right _ pos
  linarith only [h₃,mul_le_mul_of_nonneg_left speed ha.le]

theorem p4Q2PZ37BLWH_budget :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a ≤ ε →
      ∃ n : ℕ, 0 < (n:ℝ) ∧ (n:ℝ)*a ≤ 1/5 ∧ 5*1*((n:ℝ)*a) ≤ 1 ∧
        ∀ R S B : ℝ, R ≤ 61/60 → S ≤ 1/60*((n:ℝ)*a) → B*a ≤ 1/1200 →
          15*(n:ℝ)*(R+S-1)+30*B ≤ n := by
  exact p4Q2PZ37BLW_gap (1/5) (61/60) (1/60) (1/1200) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem p4Q2PZ37BLWH_jump {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d f g : E) (a : ℝ) (jump : ‖f-g‖^2 ≤ 2*a)
    (ibp : ⟪d,f⟫_ℝ = 1) (fixed : ⟪d,g⟫_ℝ = 0) :
    1 ≤ 2*a*‖d‖^2 := by
  have h := real_inner_le_norm d (f-g)
  rw [inner_sub_right,ibp,fixed,sub_zero] at h
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
  rw [mul_pow] at b
  linarith only [b,mul_le_mul_of_nonneg_left jump (sq_nonneg ‖d‖)]

theorem p4Q2PZ37BLWH_single (a R S₀ B J : ℝ) (ha : 0 ≤ a)
    (jump : 1 ≤ 2*a*J) (parts : J ≤ R+S₀+2*B) (face : S₀ ≤ 16*B) :
    1-2*a*R ≤ 36*(a*B) := by
  linarith only [jump,mul_le_mul_of_nonneg_left (parts.trans
    (show R+S₀+2*B ≤ R+16*B+2*B by linarith)) ha]

theorem p4Q2PZ37BLWH_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f g : E) (a : ℝ) (jump : ‖f-g‖^2 ≤ 2*a)
    (one : ⟪d,f⟫_ℝ = 1) (two : ⟪e,g⟫_ℝ = 1)
    (fg : ⟪d,g⟫_ℝ = 0) (gf : ⟪e,f⟫_ℝ = 0)
    (R S₀ B : ℝ) (cross : -B ≤ ⟪d,e⟫_ℝ)
    (left : 2*‖d‖^2 ≤ 1+R+S₀+2*B) (right : 2*‖e‖^2 ≤ 1+R+S₀+2*B) :
    2 ≤ a*(1+R+S₀+4*B) := by
  have h := real_inner_le_norm (d-e) (f-g)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,one,two,fg,gf] at h
  have w : 2 ≤ ‖d-e‖*‖f-g‖ := by linarith
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) w 2
  rw [mul_pow] at b
  have c : ‖d-e‖^2 ≤ 1+R+S₀+4*B := by
    rw [norm_sub_sq_real]
    linarith
  have ha : 0 ≤ a := by nlinarith [sq_nonneg ‖f-g‖]
  linarith only [b,mul_le_mul_of_nonneg_left jump (sq_nonneg ‖d-e‖),
    mul_le_mul_of_nonneg_left c ha]

theorem p4Q2PZ37BLWH_exclude (a R B : ℝ) (ha : 0 ≤ a) (small : a ≤ 1/4)
    (hr : R ≤ 61/60) (hb : a*B ≤ 1/1200) :
    ¬ (1-2*a*R ≤ 36*(a*B)) := by
  intro h
  linarith only [h,hb,small,mul_le_mul_of_nonneg_left hr ha]

theorem p4Q2PZ37BLWH_cost (a A v K : ℝ) (ha : a ≤ 1) (acc : A ≤ 26)
    (speed : v ≤ 6*a) (upper : K ≤ 16*A+9*(5/4*v)) :
    K ≤ 484 ∧ (a < 1/48 → v < 1/8) := by
  constructor
  · linarith
  intro h
  linarith

theorem p4Q2PZ37BLWH_bound (a r s b R S₀ B : ℝ)
    (ha : 0 ≤ a) (hr : R ≤ r) (hs : S₀ ≤ s*a) (hb : a*B ≤ b)
    (pair : 2 ≤ a*(1+R+S₀+4*B)) :
    2 ≤ a*(1+r+s*a)+4*b := by
  linarith only [pair,hb,mul_le_mul_of_nonneg_left hr ha,mul_le_mul_of_nonneg_left hs ha]

theorem p4Q2PZ37BLWH_limit (a : ℕ → ℝ) (r s b : ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (necessary : ∀ i, 2 ≤ a i*(1+r+s*a i)+4*b) :
    1/2 ≤ b := by
  have h : Tendsto (fun i => a i*(1+r+s*a i)+4*b) atTop
      (𝓝 ((0:ℝ)*(1+r+s*0)+4*b)) :=
    (ha.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul ha))).add tendsto_const_nhds
  have c := ge_of_tendsto h (Eventually.of_forall necessary)
  linarith

theorem p4Q2PZ37BLWH_time (r s b k t : ℝ) (hk : 0 < k) (hs : 0 ≤ s)
    (hr : 1 ≤ r) (hb : 1/2 ≤ b) (ht : 0 < t)
    (time : 5*k*t ≤ 1) (slack : (r+s*t)*t+2*b < 16/15*t) :
    15 < t ∧ k < 1/75 := by
  have w : 15 < t := by
    linarith only [slack,hb,mul_le_mul_of_nonneg_right hr ht.le,mul_nonneg hs (sq_nonneg t)]
  exact ⟨w,by linarith only [time,mul_lt_mul_of_pos_left w hk]⟩

theorem p4Q2PZ37BLWH_diagonal (R S₀ B T J : ℝ)
    (frozen : J = R+S₀/2+T+(1-R)/2) (ht : T ≤ B) :
    2*J ≤ 1+R+S₀+2*B := by
  linarith

theorem p4Q2PZ37BLWH_transport (N L d q u : ℝ)
    (hn : 0 < N) (hl : 2*N ≤ L) (hu : |u| ≤ N) (hq : |q| ≤ 4)
    (mix : |d| ≤ |u|+N*|q|) :
    |d/L| ≤ 5/2 ∧ 2/L ≤ 1/N := by
  have p : 0 < L := by linarith
  rw [abs_div,abs_of_pos p,div_le_iff₀ p,div_le_div_iff₀ p hn]
  constructor
  · linarith only [mix,hu,hl,mul_le_mul_of_nonneg_left hq hn.le]
  linarith

theorem p4Q2PZ37BLWH_loss {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : E) (unit : ‖f‖ = 1) (smooth : ‖g‖ ≤ 1/10) :
    9/10 ≤ 1-⟪f,g⟫_ℝ := by
  have t := real_inner_le_norm f g
  rw [unit] at t
  linarith

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_phase
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_select
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_frequency
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_jump
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_single
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_exclude
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_diagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLWH_loss
