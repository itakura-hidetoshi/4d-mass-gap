import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTimeBlockV1_PZ37BNJ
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

theorem p4Q2PZ37BNK_energy (E D : ℕ → ℝ) (a C : ℝ) (n : ℕ)
    (pc : 0 ≤ C) (endCost : 0 ≤ E n)
    (step : ∀ i < n, a*(D i)^2 ≤ C*(E i-E (i+1))) :
    a*(∑ i ∈ Finset.range n, D i^2) ≤ C*E 0 := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range n, C*(E i-E (i+1)) :=
      Finset.sum_le_sum fun i hi => step i (Finset.mem_range.mp hi)
    _ = C*(E 0-E n) := by
      rw [← Finset.mul_sum]
      have h (k : ℕ) : ∑ i ∈ Finset.range k, (E i-E (i+1)) = E 0-E k := by
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ,ih]; ring
      rw [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ endCost) pc

theorem p4Q2PZ37BNK_predict (E D : ℕ → ℝ) (a C K : ℝ) (n : ℕ)
    (pa : 0 < a) (pc : 0 ≤ C) (endCost : 0 ≤ E n)
    (start : E 0 ≤ K*a^2) (time : (n:ℝ)*a = 4)
    (step : ∀ i < n, a*(D i)^2 ≤ C*(E i-E (i+1))) :
    2*(∑ i ∈ Finset.range n, D i) ≤ 4+C*K := by
  have h := (p4Q2PZ37BNK_energy E D a C n pc endCost step).trans
    (mul_le_mul_of_nonneg_left start pc)
  have v : (∑ i ∈ Finset.range n, 2*a*D i) ≤
      ∑ i ∈ Finset.range n, (a^2+D i^2) := by
    apply Finset.sum_le_sum
    intro i _
    linarith [sq_nonneg (D i-a)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul] at v
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pa)
  have t : (n:ℝ)*a*a^2 = 4*a^2 := congrArg (fun x : ℝ => x*a^2) time
  linarith [mul_le_mul_of_nonneg_left v pa.le]

theorem p4Q2PZ37BNK_mixed (H : ℕ → ℕ → ℝ) (a B : ℝ) (n : ℕ)
    (time : (n:ℝ)*a=4)
    (rows : ∀ j < n, ∑ i ∈ Finset.range j, |H i j| ≤ a*B) :
    (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, |H i j|)/400 ≤ B/100 := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun j hj => rows j (Finset.mem_range.mp hj))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,time] at h
  linarith

theorem p4Q2PZ37BNK_correct (a R W C : ℝ) (pa : 0 ≤ a)
    (res : R ≤ C*a^3) (energy : W ≤ 4*a/5*R) : W ≤ 4*C*a^4/5 := by
  linarith [mul_le_mul_of_nonneg_left res pa]

theorem p4Q2PZ37BNK_speed {E : Type} [NormedAddCommGroup E] (v w : E)
    (a : ℝ) (base : ‖v‖ ≤ a/5) (err : ‖w‖ ≤ a/10) :
    ‖v+w‖^2 ≤ 9*a^2/100 := by
  have h : ‖v+w‖ ≤ 3*a/10 := by linarith [norm_add_le v w]
  linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem p4Q2PZ37BNK_diag (a B : ℝ) (n : ℕ) (d : ℕ → ℝ) (pa : 0 < a)
    (time : (n:ℝ)*a=4) (cap : ∀ i < n, |d i| ≤ B*a^2) :
    (∑ i ∈ Finset.range n, |d i|)/(400*a) ≤ B/100 := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => cap i (Finset.mem_range.mp hi))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  rw [div_le_iff₀ (by positivity : 0 < 400*a)]
  have t : (n:ℝ)*a*(B*a)=4*(B*a) := congrArg (fun x : ℝ => x*(B*a)) time
  linarith

theorem p4Q2PZ37BNK_axial (u m k : ℝ) (kp : 0 < k) :
    (3*u/k-(1-u^2))/2-(u-m) = 3*u/(2*k)+(1-u)^2/2-(1-m) := by
  field_simp
  ring

theorem p4Q2PZ37BNK_residue (S y k : ℝ) (ps : 0 ≤ S)
    (side : y^2 ≤ 2*S) :
    ((3/k-S)*y)^2 ≤ 36*S/k^2+4*S^3 := by
  have h := mul_le_mul_of_nonneg_left side (sq_nonneg (3/k-S))
  have t := mul_nonneg ps (sq_nonneg (3/k+S))
  rw [show 36*S/k^2 = 4*S*(3/k)^2 by rw [div_pow]; ring]
  linarith

theorem p4Q2PZ37BNK_cube (n : ℕ) : (n:ℝ)^3 ≤ (8:ℝ)^n := by
  have h : (n:ℝ) ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      have t : (1:ℝ) ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
      linarith
  rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h 3

theorem p4Q2PZ37BNK_space (C K L v : ℝ) (d : ℕ) (pc : 0 ≤ C) (pk : 0 ≤ K) (pl : 0 ≤ L)
    (sep : L ≤ K*d) (mix : |v| ≤ C*L^3*(1/64)^d) :
    |v| ≤ C*K^3*(1/8)^d := by
  have h : 0 ≤ K^3 := by positivity
  apply mix.trans
  calc
    _ ≤ C*(K*d)^3*(1/64)^d := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ pl sep 3) pc) (by positivity)
    _ ≤ C*(K^3*8^d)*(1/64)^d := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (p4Q2PZ37BNK_cube d) h) pc) (by positivity)
    _ = _ := by
      rw [show (1:ℝ)/8 = 8*(1/64) by norm_num,mul_pow]
      ring

theorem p4Q2PZ37BNK_white (v : ℕ → ℝ) (A : ℝ)
    (h : ∀ n, |v n| ≤ A*(1/8)^n) : Tendsto v atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => A*(1/8:ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8)
        (by norm_num : (1:ℝ)/8 < 1)).const_mul A
  exact squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact h i) t

theorem p4Q2PZ37BNK_char {ι : Type} (S : Finset ι) (f g : ι → ℂ)
    (p : ∀ i, ‖f i‖ ≤ 1) (q : ∀ i, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤ ∑ i ∈ S, ‖f i-g i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have b : ‖∏ i ∈ S, g i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ => q i)
    rw [Finset.prod_insert hx,Finset.prod_insert hx,Finset.sum_insert hx]
    rw [show f x*(∏ i ∈ S, f i)-g x*(∏ i ∈ S, g i) =
      (f x-g x)*(∏ i ∈ S, g i)+f x*((∏ i ∈ S, f i)-∏ i ∈ S, g i) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) b)
      ((mul_le_of_le_one_left (norm_nonneg _) (p x)).trans ih)

theorem p4Q2PZ37BNK_clt (v e : ℕ → ℝ) (B : ℝ)
    (limit : Tendsto e atTop (𝓝 0)) (est : ∀ i, |v i| ≤ e i*B) :
    Tendsto v atTop (𝓝 0) := by
  have t := limit.mul_const B
  rw [zero_mul] at t
  exact squeeze_zero_norm (fun i => by rw [Real.norm_eq_abs]; exact est i) t

theorem p4Q2PZ37BNK_order (s t : ℝ) (h : s ≤ t) :
    Real.exp (-|t-s|/2) = Real.exp (s/2)*Real.exp (-t/2) := by
  rw [abs_of_nonneg (sub_nonneg.mpr h),← Real.exp_add]
  congr 1
  ring

theorem p4Q2PZ37BNK_rotate (a b v : ℝ) (gap : 0 < v)
    (time : v ≤ a) (space : b=0) : a ≠ b := by
  linarith

theorem p4Q2PZ37BNK_obstruction (L k η : ℝ) (large : 47 ≤ L)
    (time : 3*L/2 ≤ k) (small : L*η ≤ 1/134217728) : η < k := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ L by linarith)
  exact small.trans_lt (p4Q2PZ37BNJ_iso L k large time)

theorem p4Q2PZ37BNK_scale (q v C : ℝ) (d : ℕ) (pc : 0 < C)
    (pq : 0 ≤ q) (hi : q ≤ 1) (nonzero : v ≤ C*q^d) :
    (d:ℝ)*(1-q)*v ≤ C-v := by
  have h (d : ℕ) : (1+(d:ℝ)*(1-q))*q^d ≤ 1 := by
    induction d with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,pow_succ]
      linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (sq_nonneg (1-q))) (pow_nonneg pq n),
        mul_nonneg (sq_nonneg (1-q)) (pow_nonneg pq n)]
  linarith [mul_le_mul_of_nonneg_left (h d) pc.le,
    mul_le_mul_of_nonneg_left nonzero (show 0 ≤ 1+(d:ℝ)*(1-q) by
      have u := sub_nonneg.mpr hi
      positivity)]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_predict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_correct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_speed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_diag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_axial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_residue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_cube
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_space
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_white
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_char
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_clt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_order
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_rotate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNK_scale
