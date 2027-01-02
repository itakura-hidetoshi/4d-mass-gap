import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonColorSurvivalV1_PZ37BNI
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

theorem p4Q2PZ37BNJ_block (m : ℝ) (L : ℕ) (hm : 0 ≤ m)
    (lp : 0 < L) (rate : 1 ≤ (8*(L:ℝ)+1)*(1-m)) :
    m^(128*L) ≤ 1/65536 := by
  have z : m^(8*L) ≤ 1/2 := by
    have w (i : ℕ) : (m+(i:ℝ)*(1-m))*m^i ≤ m := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.cast_succ,pow_succ]
        linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
          (sq_nonneg (1-m))) (pow_nonneg hm i)]
    have t := w (8*L)
    push_cast at t
    by_cases e : m = 0
    · subst m
      have l : L ≠ 0 := lp.ne'
      simp [l]
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hm (Ne.symm e))
    linarith [mul_le_mul_of_nonneg_right rate (pow_nonneg hm (8*L))]
  rw [show 128*L = 8*L*16 by omega,pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hm _) z 16).trans (by norm_num)

theorem p4Q2PZ37BNJ_row (u v q : ℝ) (time : u ≤ 1/4096)
    (space : v ≤ 1/1048576) (sum : q ≤ 8*(2*u+88*v)) : q ≤ 1/128 := by
  linarith

theorem p4Q2PZ37BNJ_path {ι : Type} [Fintype ι] (A : ι → ι → ℝ)
    (d : ℕ → ι → ℝ) (q : ℝ) (pq : 0 ≤ q)
    (pos : ∀ i j, 0 ≤ A i j) (row : ∀ i, ∑ j, A i j ≤ q)
    (start : ∀ i, d 0 i ≤ 1)
    (step : ∀ n i, d (n+1) i ≤ ∑ j, A i j*d n j) (n : ℕ) :
    ∀ i, d n i ≤ q^n := by
  induction n with
  | zero => simpa only [pow_zero] using start
  | succ n ih =>
    intro i
    apply (step n i).trans
    calc
      _ ≤ ∑ j, A i j*q^n := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (ih j) (pos i j)
      _ ≤ _ := by
        rw [← Finset.sum_mul,pow_succ']
        exact mul_le_mul_of_nonneg_right (row i) (pow_nonneg pq n)

theorem p4Q2PZ37BNJ_remove (x q C : ℝ) (pq : 0 < q)
    (all : ∀ n : ℕ, x^n ≤ C*q^n) : x ≤ q := by
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div pq).mpr h)
  rw [div_pow,lt_div_iff₀ (pow_pos pq n)] at hn
  exact (not_lt_of_ge (all n)) hn

theorem p4Q2PZ37BNJ_gap (r C : ℝ) (L : ℕ) (pr : 0 < r)
    (decay : ∀ n : ℕ, (r^(128*L))^n ≤ C*(1/128)^n) :
    Real.log 128 / 128 ≤ -(L:ℝ)*Real.log r := by
  have h := p4Q2PZ37BNJ_remove _ _ C (by norm_num : (0:ℝ) < 1/128) decay
  have t := Real.log_le_log (pow_pos pr _) h
  rw [Real.log_pow,one_div,Real.log_inv] at t
  push_cast at t
  linarith

theorem p4Q2PZ37BNJ_compare (b d : ℝ) (localBound : b ≤ 32/1048576)
    (couple : d ≤ b+d/128) : d ≤ 1/32512 := by
  linarith

theorem p4Q2PZ37BNJ_bochner (k u : ℝ) (large : 141/2 ≤ k) (lo : -1 ≤ u)
    (hi : u ≤ 1) :
    let b := k*(1-17*u/20)/3
    17*k/20 ≤ k*u-3*b*u+(b*(k-b)-17*k/60)*(1-u^2) := by
  intro b
  have pk : 0 ≤ k := by linarith
  have l : k/20 ≤ b := by unfold b; linarith [mul_le_mul_of_nonneg_left hi pk]
  have h : b ≤ 19*k/20 := by unfold b; linarith [mul_le_mul_of_nonneg_left lo pk]
  have g : 17*k/20 ≤ b*(k-b)-17*k/60 := by
    linarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left large pk]
  have t := mul_le_mul_of_nonneg_right g (show 0 ≤ 1-u^2 by nlinarith)
  unfold b at *
  linarith

theorem p4Q2PZ37BNJ_heat (v w q : ℝ) (pv : 0 ≤ v) (cap : q ≤ 1/64)
    (poincare : (1-q)*v ≤ w) : v ≤ (64/63)*w := by
  linarith [mul_le_mul_of_nonneg_right cap pv]

theorem p4Q2PZ37BNJ_fee (a R m b : ℝ) (pa : 0 < a) (small : a ≤ 1/47)
    (pm : 0 ≤ m) (score : (4-a)*m=a) (dir : R ≤ 4*a/5)
    (dual : b ≤ R*m) : b < a^2/4 := by
  have h : m ≤ 47*a/187 := by linarith [mul_le_mul_of_nonneg_right small pm]
  linarith [mul_le_mul_of_nonneg_right dir pm,mul_le_mul_of_nonneg_left h pa.le,
    sq_pos_of_pos pa]

theorem p4Q2PZ37BNJ_local (v d : ℝ) (p : 0 ≤ d) (cap : d ≤ 1/32512)
    (cmp : (7/8)^16-96*d-(16*d)^2 ≤ v) : 1/9 < v := by
  linarith [pow_le_pow_left₀ p cap 2]

theorem p4Q2PZ37BNJ_sum {ι : Type} (S : Finset ι) (f : ι → ι → ℝ)
    (diag : ∀ i ∈ S, 1/9 ≤ f i i)
    (loss : ∀ i ∈ S, f i i - ∑ j ∈ S, f i j ≤ 1/90) :
    (S.card:ℝ)/10 ≤ ∑ i ∈ S, ∑ j ∈ S, f i j := by
  calc
    _ = ∑ _i ∈ S, (1:ℝ)/10 := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      linarith [diag i hi,loss i hi]

theorem p4Q2PZ37BNJ_average (f : ℕ → ℕ → ℝ) (L : ℕ) (pl : 0 < (L:ℝ))
    (h : ∀ i < L, ∀ j < L, 1/10 ≤ f i (3*L+j)) :
    1/10 ≤ (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, f i (3*L+j))/(L:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity : 0 < (L:ℝ)^2)]
  calc
    _ = ∑ _i ∈ Finset.range L, ∑ _j ∈ Finset.range L, (1:ℝ)/10 := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      ring
    _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
      h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)

theorem p4Q2PZ37BNJ_tail (x y R : ℝ) (big : R ≤ |x| ∨ R ≤ |y|) (pr : 0 ≤ R) :
    R^2*|x*y| ≤ x^4+y^4 := by
  have h : R^2 ≤ x^2+y^2 := by
    rcases big with a|a
    · have t := pow_le_pow_left₀ pr a 2
      rw [sq_abs] at t
      linarith [sq_nonneg y]
    · have t := pow_le_pow_left₀ pr a 2
      rw [sq_abs] at t
      linarith [sq_nonneg x]
  rw [abs_mul]
  have z := mul_le_mul_of_nonneg_right h (mul_nonneg (abs_nonneg x) (abs_nonneg y))
  have b : 2 * abs x * abs y ≤ x^2+y^2 := by
    linarith [sq_nonneg (abs x - abs y),sq_abs x,sq_abs y]
  linarith [mul_le_mul_of_nonneg_right b (add_nonneg (sq_nonneg x) (sq_nonneg y)),
    sq_nonneg (x^2-y^2)]

theorem p4Q2PZ37BNJ_joint (A B D : ℕ → ℝ) (a b d : ℝ)
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (hd : Tendsto D atTop (𝓝 d))
    (lower : ∀ i, 1/10 ≤ D i-A i*B i) : 1/10 ≤ d-a*b := by
  exact ge_of_tendsto (hd.sub (ha.mul hb)) (Eventually.of_forall lower)

theorem p4Q2PZ37BNJ_mixed (H : ℕ → ℕ → ℝ) (n : ℕ) (a : ℝ)
    (time : (n:ℝ)*a=4) (bound : ∀ i < n, ∀ j < n, |H i j| ≤ a^2/100) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |H i j|) ≤ 4/25 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, a^2/100 :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        bound i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      have t : ((n:ℝ)*a)^2 = (4:ℝ)^2 := congrArg (fun x : ℝ => x^2) time
      linarith

theorem p4Q2PZ37BNJ_iso (L k : ℝ) (large : 47 ≤ L) (time : 3*L/2 ≤ k) :
    1/134217728 < L*k := by
  nlinarith

theorem p4Q2PZ37BNJ_axes (F : ℕ → Fin 4 → ℝ) (G : Fin 4 → ℝ)
    (lim : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (G i)))
    (bound : ∀ n i, 1/10 ≤ F n i) : ∀ i, 0 < G i := by
  exact p4Q2PZ37BNI_axes F G lim (fun n i => by linarith [bound n i])

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_remove
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_bochner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_heat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_fee
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_iso
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNJ_axes
