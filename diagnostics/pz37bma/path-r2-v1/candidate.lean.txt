import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBridgeScoreV1_PZ37BLZ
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

theorem p4Q2PZ37BMA_fixed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (same : ‖y‖ = ‖x‖) (sat : ⟪x,y⟫_ℝ = ‖x‖^2) : x = y := by
  have z : ‖x-y‖^2 = 0 := by rw [norm_sub_sq_real,same,sat]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem p4Q2PZ37BMA_color (a b c d e f g h i : ℝ)
    (x : b = -b ∧ c = -c ∧ d = -d ∧ g = -g)
    (y : f = -f ∧ h = -h) (rot : a = e ∧ e = i) :
    b = 0 ∧ c = 0 ∧ d = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ a = i := by
  rcases x with ⟨x₁,x₂,x₃,x₄⟩
  rcases y with ⟨y₁,y₂⟩
  rcases rot with ⟨r,s⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem p4Q2PZ37BMA_corner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) :
    4*(‖x‖^2+‖y‖^2+‖z‖^2)-2*(⟪x,y⟫_ℝ+⟪y,z⟫_ℝ+⟪z,x⟫_ℝ) =
    2*(‖x‖^2+‖y‖^2+‖z‖^2)+‖x-y‖^2+‖y-z‖^2+‖z-x‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real]
  ring

theorem p4Q2PZ37BMA_trace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (I H G : E) (inv : ∀ x, ⟪I,T x⟫_ℝ = ⟪I,x⟫_ℝ) :
    ⟪I,H⟫_ℝ ≤ ‖I‖*‖H-G+T G‖ := by
  have p := real_inner_le_norm I (H-G+T G)
  rwa [inner_add_right,inner_sub_right,inv G,sub_add_cancel] at p

theorem p4Q2PZ37BMA_series {E : Type} [AddCommGroup E] [Module ℝ E]
    (T : E →ₗ[ℝ] E) (H : E) (x G : ℕ → E)
    (start : x 0 = H) (zero : G 0 = 0)
    (step : ∀ i, x (i+1) = T (x i)) (add : ∀ i, G (i+1) = G i+x i) (m : ℕ) :
    H-G m+T (G m) = x m := by
  induction m with
  | zero => rw [zero,start,map_zero,sub_zero,add_zero]
  | succ m ih =>
    rw [add,map_add,step]
    conv => lhs; arg 1; rw [sub_add_eq_sub_sub]
    have h : H-G m-x m+T (G m) = 0 := by rw [← ih]; abel
    rw [← add_assoc,h,zero_add]

theorem p4Q2PZ37BMA_parts (w g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, w j*(g j-g (j+1))) =
      w 0*g 0-w n*g n+∑ j ∈ Finset.range n, (w (j+1)-w j)*g (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

theorem p4Q2PZ37BMA_half (w g : ℕ → ℝ) (n : ℕ) (C : ℝ)
    (first : w 0 = 1) (last : w n = 0) (dec : ∀ j < n, w (j+1) ≤ w j)
    (bound : ∀ j ≤ n, |g j| ≤ C) :
    |(∑ j ∈ Finset.range n, w j*(g j-g (j+1)))-g 0| ≤ C := by
  rw [p4Q2PZ37BMA_parts,first,last,one_mul,zero_mul,sub_zero,add_sub_cancel_left]
  have t : (∑ j ∈ Finset.range n, (w j-w (j+1))*C) = C := by
    have tel : ∀ m : ℕ, (∑ j ∈ Finset.range m, (w j-w (j+1))) = w 0-w m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ,ih]; ring
    rw [← Finset.sum_mul,tel,first,last]
    ring
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans _ t.le
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (dec i h))]
  exact mul_le_mul_of_nonneg_left (bound _ h) (sub_nonneg.mpr (dec i h))

theorem p4Q2PZ37BMA_weight (n : ℕ) :
    6*(∑ j ∈ Finset.range n, ((n:ℝ)-j)^2) = (n:ℝ)*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_succ,Nat.cast_zero,sub_zero,
      add_sub_add_right_eq_sub]
    linarith

theorem p4Q2PZ37BMA_signed (w g e : ℕ → ℝ) (n : ℕ) (C D W P S : ℝ)
    (first : w 0 = 1) (last : w n = 0) (dec : ∀ j < n, w (j+1) ≤ w j)
    (pos : ∀ j < n, 0 ≤ w j) (bound : ∀ j ≤ n, |g j| ≤ C)
    (err : ∀ j < n, |e j| ≤ D) (_hD : 0 ≤ D)
    (total : W = 2*(∑ j ∈ Finset.range n, w j)-1)
    (split : S = W*P+2*(∑ j ∈ Finset.range n, w j*(g j-g (j+1)))-
      (g 0-g 1)+2*(∑ j ∈ Finset.range n, w j*e j)-e 0) :
    |S-W*P| ≤ 4*C+(W+2)*D := by
  have hn : 0 < n := by
    by_contra h
    have h0 : n = 0 := Nat.eq_zero_of_not_pos h
    rw [h0,first] at last
    norm_num at last
  have u := abs_le.mp (p4Q2PZ37BMA_half w g n C first last dec bound)
  have v : |∑ j ∈ Finset.range n, w j*e j| ≤ (∑ j ∈ Finset.range n, w j)*D := by
    rw [Finset.sum_mul]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [abs_mul,abs_of_nonneg (pos i h)]
    exact mul_le_mul_of_nonneg_left (err i h) (pos i h)
  rw [split,total]
  have z := abs_le.mp v
  have a := abs_le.mp (bound 0 (Nat.zero_le _))
  have b := abs_le.mp (bound 1 hn)
  have c := abs_le.mp (err 0 hn)
  apply abs_le.mpr
  constructor <;> linarith

theorem p4Q2PZ37BMA_cancel (a B R S₀ S W P s n r : ℝ)
    (ha : 0 < a) (hw : 0 ≤ W) (pair : 2 ≤ a*(1+R+S₀+4*B))
    (hr : R ≤ r) (small : a*(1+r) ≤ 1) (face : S₀ ≤ 16*B)
    (fixed : B ≤ P) (space : S ≤ s*(n*a)) :
    W-20*a*(s*(n*a)) ≤ 20*a*(W*P-S) := by
  have b : 1 ≤ 20*a*P := by
    linarith only [pair,small,mul_le_mul_of_nonneg_left hr ha.le,
      mul_le_mul_of_nonneg_left face ha.le,mul_le_mul_of_nonneg_left fixed ha.le]
  linarith only [mul_le_mul_of_nonneg_left b hw,mul_le_mul_of_nonneg_left space ha.le]

theorem p4Q2PZ37BMA_rates (a t k n R S B r s b W P C D : ℝ)
    (ha : 0 < a) (ht : a < t) (hk : 0 < k) (lo : t-a ≤ n*a) (hi : n*a ≤ t)
    (time : 5*k*t ≤ 1) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hr : R ≤ r) (signed : |S-W*P| ≤ 4*C+(W+2)*D)
    (cap : W*P+4*C+(W+2)*D ≤ s*(n*a)) (temp : B*a ≤ b)
    (slack : (r+s*t)*(t-a)+2*b ≤ 16/15*(t-a)) :
    5*k*(n*a) ≤ 1 ∧ 15*n*(R+S-1)+30*B ≤ n := by
  exact p4Q2PZ37BLW_sharp a t k n R S B r s b ha ht hk lo hi time hs hb hr
    (by linarith [(abs_le.mp signed).2]) temp slack

theorem p4Q2PZ37BMA_predict {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h y z : E) (r : ℝ) (lower : r^2 ≤ ‖z‖^2) (small : 30*‖h‖^2 ≤ 1) (unit : ‖y‖ = 1)
    (proj : ⟪y,z⟫_ℝ = ‖z‖^2) (test : ⟪h,y-z⟫_ℝ = -r) :
    31*r^2 ≤ 1 := by
  have c := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm h (y-z)) 2
  rw [sq_abs,test,neg_sq,mul_pow] at c
  have t := mul_le_mul_of_nonneg_right small (sq_nonneg ‖y-z‖)
  rw [norm_sub_sq_real,unit,proj] at c t
  linarith

theorem p4Q2PZ37BMA_fiber {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hb : IsCoercive B)
    (D U : E →ₗ[ℝ] E) (rep : ∀ x y, B x y = ⟪D x,y⟫_ℝ) (g : E)
    (equiv : ∀ x, D (U x) = U (D x)) (fix : U g = g) :
    ∃ x, D x = g ∧ U x = x := by
  obtain ⟨x,h,u⟩ := p4Q2PZ37BLZ_lift B hb D rep g
  exact ⟨x,h,u (U x) (by change D (U x) = g; rw [equiv,h,fix])⟩

theorem p4Q2PZ37BMA_skew {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W ψ : E) (Δ R V t d : ℝ) (hr : 0 < R) (hv : 0 ≤ V)
    (factor : R^2*Δ = (R+‖W‖^2)*(R+V))
    (err : |t-⟪W,ψ⟫_ℝ| ≤ d) (pos : d ≤ |t|)
    (gap : 31*R*‖ψ‖^2 < 225*(|t|-d)^2) :
    (16/15:ℝ)^2 < Δ := by
  apply p4Q2PZ37BLZ_test W ψ Δ R V hr hv factor
  have a : |t|-d ≤ |⟪W,ψ⟫_ℝ| := by
    have b := abs_add_le (t-⟪W,ψ⟫_ℝ) ⟪W,ψ⟫_ℝ
    rw [sub_add_cancel] at b
    linarith
  have h := pow_le_pow_left₀ (sub_nonneg.mpr pos) a 2
  rw [sq_abs] at h
  linarith

theorem p4Q2PZ37BMA_cost (A C K v p P M : ℝ) (hp : 1/4 ≤ p) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (parts : v^2 ≤ C*(A+5/4*v)) (cost : K ≤ 16*A+9*(5/4*v))
    (tail : (p-1/8)^2 ≤ P*v^2) (hP : 0 ≤ P)
    (budget : 2*C+A ≤ M) (hm : 0 < M) (hd : 0 < K) :
    1 ≤ 64*P*M^2 ∧ 1/(896*M) ≤ p^2/(2*K) ∧ K ≤ 28*M := by
  have a := p4Q2PZ37BLY_cost A C K v p P M hp hc ha parts cost tail hP budget hm hd
  exact ⟨a.1,a.2,(p4Q2PZ37BLV_probability p v A C K M P hp hc ha parts tail hP budget cost).2⟩

theorem p4Q2PZ37BMA_limit (G H : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) (x y m M : ℝ)
    (hg : ∀ j, Tendsto (G j) atTop (𝓝 (g j))) (hh : ∀ j, Tendsto (H j) atTop (𝓝 (h j)))
    (hx : Tendsto g atTop (𝓝 x)) (hy : Tendsto h atTop (𝓝 y))
    (hm : 0 < m) (hp : 0 < M)
    (coerc : ∀ j n, m*G j n ≤ H j n) (lower : ∀ j n, 1 ≤ 896*M*G j n) :
    m*(1/(896*M)) ≤ y ∧ 0 < y := by
  apply p4Q2PZ37BLY_reflection G H g h x y m _ hg hh hx hy hm (by positivity) coerc
  intro j n
  rw [div_le_iff₀ (by positivity : 0 < 896*M)]
  linarith [lower j n]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_color
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_corner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_parts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_half
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_signed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_rates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_predict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_skew
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMA_limit
