import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDualReachV1_PZ37BMM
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

theorem p4Q2PZ37BMN_normalize {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (a f : X → ℝ) (b g : Y → ℝ) :
    (∫ x, (∫ y, a x*b y*(f x*g y) ∂ν) ∂μ) /
      (∫ x, (∫ y, a x*b y ∂ν) ∂μ) =
      ((∫ x, a x*f x ∂μ)/(∫ x, a x ∂μ))*((∫ y, b y*g y ∂ν)/(∫ y, b y ∂ν)) := by
  have h := p4Q2PZ37BMM_pair μ ν a (fun _ => 1) b (fun _ => 1)
  simp only [mul_one] at h
  rw [p4Q2PZ37BMM_pair μ ν a f b g,h,div_mul_div_comm]

theorem p4Q2PZ37BMN_center {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (a f : X → ℝ) (b g : Y → ℝ)
    (zero : (∫ x, a x*f x ∂μ) = 0) :
    (∫ x, (∫ y, a x*b y*(f x*g y) ∂ν) ∂μ) = 0 := by
  rw [p4Q2PZ37BMM_pair μ ν a f b g,zero,zero_mul]

theorem p4Q2PZ37BMN_parallel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s u v : E) (β U V A : ℝ) (hb : 1 ≤ β)
    (hu : ⟪s,u⟫_ℝ = 0) (hv : ⟪s,v⟫_ℝ = 0) (cross : ⟪u,v⟫_ℝ = 0)
    (left : 2*U ≤ (4+6*β)*‖u‖^2) (right : 2*V ≤ (4+6*β)*‖v‖^2)
    (energy : β^2*‖s+(u+v)‖^2 ≤ A) :
    2*β^2*(U+V) ≤ (4+6*β)*A := by
  have h := p4Q2PZ37BML_variance s u v hu hv cross
  have k : 0 ≤ 4+6*β := by linarith
  have j : 2*(U+V) ≤ (4+6*β)*‖s+(u+v)‖^2 := by
    linarith only [left,right,mul_le_mul_of_nonneg_left h k]
  linarith only [mul_le_mul_of_nonneg_left j (sq_nonneg β),
    mul_le_mul_of_nonneg_left energy k]

theorem p4Q2PZ37BMN_drift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (f M : E) (a : ℝ)
    (sym : ∀ x y, ⟪x,T y⟫_ℝ = ⟪T x,y⟫_ℝ)
    (res : M-T M = a • (f-M)) (ha : 0 ≤ a) (unit : ‖f‖ = 1)
    (low : ‖M‖^2 ≤ ⟪f,M⟫_ℝ) (start : 1/2 ≤ ⟪f,M⟫_ℝ)
    (x : ℕ → E) (init : x 0 = f) (step : ∀ i, x (i+1) = T (x i))
    (short : ∀ i, ‖x i‖ ≤ 1) (n : ℕ) :
    1/2-(n:ℝ)*a ≤ ⟪x n,M⟫_ℝ := by
  have h : ‖f-M‖ ≤ 1 := by
    have u := norm_sub_sq_real f M
    rw [unit] at u
    nlinarith
  have diff : ∀ i, ⟪x i,M⟫_ℝ-⟪x (i+1),M⟫_ℝ ≤ a := by
    intro i
    rw [step,← sym,← inner_sub_right,res,real_inner_smul_right]
    have j : ⟪x i,f-M⟫_ℝ ≤ 1 := by
      exact (real_inner_le_norm _ _).trans ((mul_le_mul (short i) h
        (norm_nonneg _) zero_le_one).trans (by norm_num))
    simpa using mul_le_mul_of_nonneg_left j ha
  have e := p4Q2PZ37BML_reach (fun i => ⟪x i,M⟫_ℝ) (fun _ => a) n (fun i _ => diff i)
  change ⟪x 0,M⟫_ℝ-(∑ _i ∈ Finset.range n, a) ≤ ⟪x n,M⟫_ℝ at e
  rw [init,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
  linarith

theorem p4Q2PZ37BMN_average (c : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (drift : ∀ i : ℕ, 1/2-((i:ℝ)+1)*a ≤ c i) :
    (n:ℝ)*(1/2-((n:ℝ)+1)*a/2) ≤ ∑ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih,drift n]

theorem p4Q2PZ37BMN_variance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F M : E) (c : ℝ) (unit : ‖F‖ = 1) (short : ‖M‖ ≤ 1)
    (ip : ⟪M,F⟫_ℝ = c) :
    ‖M-c • F‖^2 ≤ 1-c^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,ip,norm_smul,Real.norm_eq_abs,unit,
    mul_one,sq_abs]
  nlinarith [norm_nonneg M]

theorem p4Q2PZ37BMN_test {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e Y : E) (z G : H) (c b : ℝ)
    (response : c = ⟪z,G⟫_ℝ-⟪e,Y⟫_ℝ)
    (variance : ‖Y‖^2 ≤ 1-c^2) (price : 30*(‖e‖^2+‖z‖^2) ≤ 1) :
    62*b*c-31*b^2-1 ≤ ‖G‖^2 := by
  have u := sq_nonneg ‖(30*b) • e+Y‖
  have v := sq_nonneg ‖(30*b) • z-G‖
  rw [norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at u
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at v
  linarith only [u,v,variance,sq_nonneg (c-b),congrArg (fun r : ℝ => 60*b*r) response,
    mul_le_mul_of_nonneg_left price (sq_nonneg b)]

theorem p4Q2PZ37BMN_fee (n t L c W : ℝ) (hn : 0 < n)
    (corr : 2/5 ≤ c) (test : 62*(2/5)*c-31*(2/5)^2-1 ≤ W)
    (grad : n*W ≤ t*L^2) :
    99/25*n ≤ t*L^2 := by
  have h : 99/25 ≤ W := by linarith
  linarith only [mul_le_mul_of_nonneg_left h hn.le,grad]

theorem p4Q2PZ37BMN_speed {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e Y : E) (z G : H) (c L : ℝ) (corr : 2/5 ≤ c)
    (response : c = ⟪z,G⟫_ℝ-⟪e,Y⟫_ℝ)
    (variance : ‖Y‖^2 ≤ 1-c^2) (price : 30*‖e‖^2 ≤ 1)
    (grad : ‖G‖ ≤ L) : 1/25 ≤ ‖z‖^2*L^2 := by
  have u := sq_nonneg ‖(5:ℝ) • e+Y‖
  rw [norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at u
  have h : 1/5 ≤ ‖z‖*L := by
    linarith only [u,variance,price,corr,response,sq_nonneg c,real_inner_le_norm z G,
      mul_le_mul_of_nonneg_left grad (norm_nonneg z)]
  rw [← mul_pow]
  nlinarith

theorem p4Q2PZ37BMN_transport {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s w : E) (c h k p a b H H' : ℝ) (score : ‖s‖^2 = c+h)
    (cross : ⟪s,w⟫_ℝ = -c) (ward : ‖w‖^2 = c-p-k) («prefix» : H' = H-p) :
    ‖a • s+b • w‖^2+b^2*(k-H') =
      a^2*(h-H)+c*(a-b)^2+(a^2-b^2)*H := by
  rw [«prefix»]
  linarith only [p4Q2PZ37BMK_cancel s w c h k p score cross ward a b]

theorem p4Q2PZ37BMN_abel (J V C W : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, J i+V (i+1) = V i+C i+W i) :
    (∑ i ∈ Finset.range n, J i)+V n = V 0+
      (∑ i ∈ Finset.range n, C i)+(∑ i ∈ Finset.range n, W i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith only [ih (fun i hi => step i (by omega)),step n (by omega)]

theorem p4Q2PZ37BMN_taper (a : ℕ → ℝ) (d : ℝ) (n : ℕ)
    (step : ∀ i < n, a (i+1) = a i-d) :
    6*(∑ i ∈ Finset.range n, (a (i+1))^2) =
      6*(n:ℝ)*(a 0)^2-6*(n:ℝ)*((n:ℝ)+1)*a 0*d+
      (n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1)*d^2 ∧ a n = a 0-(n:ℝ)*d := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (fun i hi => step i (by omega))
    rw [Finset.sum_range_succ,step n (by omega),k,Nat.cast_succ]
    constructor
    · linarith only [h]
    · ring

theorem p4Q2PZ37BMN_tariff (a : ℕ → ℝ) (d : ℝ) (n : ℕ)
    (step : ∀ i < n, a (i+1) = a i-d) (init : a 0 = 1)
    (last : a n = 0) (cap : d ≤ 1) :
    3*(∑ i ∈ Finset.range n, (a (i+1))^2) ≤ (n:ℝ) := by
  obtain ⟨h,k⟩ := p4Q2PZ37BMN_taper a d n step
  rw [init] at h k
  rw [last] at k
  have e : (n:ℝ)*d = 1 := by linarith
  have u : (n:ℝ)*((n:ℝ)+1)*(2*(n:ℝ)+1)*d^2 =
      ((n:ℝ)+1)*(2+d) := by
    linear_combination (((n:ℝ)+1)*(2*(n:ℝ)*d+d+2)) * e
  rw [u] at h
  have v : 6*(n:ℝ)*((n:ℝ)+1)*1*d = 6*((n:ℝ)+1) := by
    linear_combination 6*((n:ℝ)+1) * e
  rw [v] at h
  linarith

theorem p4Q2PZ37BMN_envelope (C a : ℕ → ℝ) (d B R : ℝ) (n : ℕ)
    (hr : 0 ≤ R) (step : ∀ i < n, a (i+1) = a i-d) (init : a 0 = 1)
    (last : a n = 0) (cap : d ≤ 1)
    (price : ∀ i < n, C i ≤ B*d^2+R*(a (i+1))^2) :
    (∑ i ∈ Finset.range n, C i) ≤ B*d+R*n/3 := by
  have e := (p4Q2PZ37BMN_taper a d n step).2
  rw [init,last] at e
  have f : (n:ℝ)*d = 1 := by linarith
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => price i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum] at h
  have v : (n:ℝ)*(B*d^2) = B*d := by linear_combination B*d * f
  linarith only [h,v,mul_le_mul_of_nonneg_left
    (p4Q2PZ37BMN_tariff a d n step init last cap) hr]

theorem p4Q2PZ37BMN_joint (P Q I A D h p K B R d n ε Z Δ : ℝ)
    (decomp : P = A+D) (action : D ≤ B*d+R*n/3)
    (tail : Q ≤ P-4/1575*Z+ε) (proj : I ≤ Q)
    (upper : A+B*d+R*n/3+ε ≤ 1/30+4/1575*Z)
    (lower : p+2*(h-A)+2*Δ ≤ K)
    (floor : P-Q ≤ Δ) (pos : 0 ≤ D) :
    30*I ≤ 1 ∧ 30*Q ≤ 1 ∧ p-2*(Q-h) ≤ K := by
  constructor
  · linarith
  constructor <;> linarith

theorem p4Q2PZ37BMN_matrix {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪x,D y⟫_ℝ = ⟪D x,y⟫_ℝ)
    (b u w y : E) (m : ℝ) (hm : 0 < m)
    (coerc : ∀ z, m*‖z‖^2 ≤ ⟪z,D z⟫_ℝ) (eqn : D u = b) :
    ⟪w,D w⟫_ℝ-2*⟪b,w⟫_ℝ ≤
      ⟪y,D y⟫_ℝ-2*⟪b,y⟫_ℝ+‖D w-b‖^2/m := by
  have e := p4Q2PZ37BMM_trial D sym b u w m hm coerc eqn
  have h := p4Q2PZ37BML_matrix D sym b u y eqn
  linarith only [e,h,coerc (y-u),mul_nonneg hm.le (sq_nonneg ‖y-u‖)]

theorem p4Q2PZ37BMN_orbit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (y : E) (g r : ℝ)
    (diag : ∀ i < 4, g ≤ ‖x i‖^2)
    (close : ∀ i < 4, ‖x i-y‖^2 ≤ r) :
    16*g-24*r ≤ ‖∑ i ∈ Finset.range 4, x i‖^2 := by
  have h := p4Q2PZ37BMM_axes x g (4*r) diag (by
    intro i hi j hj
    have a := close i hi
    have b := close j (by omega)
    have v := sq_nonneg ‖(x j-y)+(x i-y)‖
    rw [show x j-x i = (x j-y)-(x i-y) by abel,norm_sub_sq_real]
    rw [norm_add_sq_real] at v
    linarith)
  linarith

theorem p4Q2PZ37BMN_filter {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T B : E →ₗ[ℝ] E) (g : E) (a : ℝ) (ha : 0 < a)
    (link : ∀ x, a • B x = x-T x)
    (first : ‖g-T g‖ ≤ a*‖g‖)
    (second : ‖(g-T g)-(T g-T (T g))‖ ≤ a*‖g-T g‖)
    (sym : ∀ x y, ⟪x,B y⟫_ℝ = ⟪B x,y⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ) (mass : 0 < ‖g‖)
    (H L R C : ℝ) (hc : 0 ≤ C) (bound : H*R^2+L*R ≤ C*‖g‖) :
    0 < ‖g+B g‖ ∧ ‖g+B g‖^2 ≤ 2*⟪g,g+B g⟫_ℝ ∧
    ⟪g+B g,B (g+B g)⟫_ℝ ≤ ‖g+B g‖^2 ∧ H*R^2+L*R ≤ C*‖g+B g‖ := by
  have h : ‖B g‖ ≤ ‖g‖ := by
    rw [← link g,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at first
    exact le_of_mul_le_mul_left first ha
  have j : ‖B (B g)‖ ≤ ‖B g‖ := by
    rw [← map_sub T g (T g),← link g,map_smul,← smul_sub,← link (B g),
      norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at second
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left second ha) ha
  exact p4Q2PZ37BMM_same B g sym pos mass h j H L R C hc bound

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_normalize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_parallel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_drift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_test
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_fee
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_speed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_abel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_taper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_tariff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_envelope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_matrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMN_filter
