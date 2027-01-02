import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBothBranchFilterV1_PZ37BND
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

theorem p4Q2PZ37BNE_flat (x y z : ℝ) (hz : z^2 ≤ 1)
    (flat : (1-x^2)*(1-y^2)-(x*y-z)^2 ≤ 1/2) :
    1/12 ≤ x^2 ∨ 1/12 ≤ y^2 ∨ 1/12 ≤ z^2 := by
  exact p4Q2PZ37BMP_pick _ _ _ _ flat (p4Q2PZ37BMP_trace x y z hz)

theorem p4Q2PZ37BNE_charged (r a X Y Z D : ℝ) (pa : 0 < a)
    (small : D ≤ 1/2) (tr : 1-D ≤ 2*(X+Y+Z))
    (cx : (1-r)*X ≤ a/24) (cy : (1-r)*Y ≤ a/24)
    (cz : (1-r)*Z ≤ a/24) : 1-a/2 ≤ r := by
  by_contra! h
  rcases p4Q2PZ37BMP_pick X Y Z D small tr with hx|hy|hz
  · linarith [mul_lt_mul_of_pos_left h (show 0 < X by linarith), mul_le_mul_of_nonneg_right hx pa.le]
  · linarith [mul_lt_mul_of_pos_left h (show 0 < Y by linarith), mul_le_mul_of_nonneg_right hy pa.le]
  · linarith [mul_lt_mul_of_pos_left h (show 0 < Z by linarith), mul_le_mul_of_nonneg_right hz pa.le]

theorem p4Q2PZ37BNE_crossing (r : ℝ → ℝ) (a B : ℝ) (b : 0 ≤ B)
    (small : a ≤ 1) (start : r 0 = 0) (cont : ContinuousOn r (Icc 0 B))
    (top : 1-a/2 ≤ r B) : ∃ t ∈ Icc 0 B, r t = 1-a/2 := by
  exact intermediate_value_Icc b cont (show 1-a/2 ∈ Icc (r 0) (r B) from
    ⟨by linarith,top⟩)

theorem p4Q2PZ37BNE_wave {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (adj : ∀ x y, ⟪D x,y⟫_ℝ = ⟪x,D y⟫_ℝ)
    (u : ℕ → E) (base : u 0 = 0) (unit : ‖u 1‖ = 1)
    (step : ∀ i, u (i+2)-u (i+1) = u (i+1)-u i-D (D (u (i+1)))) (n : ℕ) :
    ‖u (n+1)-u n‖^2+⟪D (u n),D (u (n+1))⟫_ℝ = 1 := by
  induction n with
  | zero => simp [base,unit]
  | succ n ih =>
    have h := congrArg D (step n)
    simp only [map_sub] at h
    have k : D (u (n+2)) = D (u (n+1)) + (D (u (n+1))-D (u n)) -
        D (D (D (u (n+1)))) := by
      rw [sub_eq_iff_eq_add.mp h]
      abel
    rw [step n,k,norm_sub_sq_real,inner_sub_right,inner_add_right,inner_sub_right,
      ← adj (u (n+1)-u n),map_sub,inner_sub_left,
      ← adj (D (u (n+1))) (D (D (u (n+1)))),real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_comm (D (u n)) (D (u (n+1)))]
    linarith

theorem p4Q2PZ37BNE_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (con : ∀ x, ‖D x‖ ≤ 2*‖x‖) (x y : E)
    (energy : ‖y-x‖^2+⟪D x,D y⟫_ℝ = 1) : ‖D (x+y)‖ ≤ 2 := by
  have h := mul_self_le_mul_self (norm_nonneg _) (con (y-x))
  rw [map_sub,← pow_two,norm_sub_sq_real,real_inner_comm (D x) (D y)] at h
  have k : ‖D (x+y)‖^2 ≤ 4 := by
    rw [map_add,norm_add_sq_real]
    linarith
  nlinarith

theorem p4Q2PZ37BNE_detect {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (adj : ∀ x y, ⟪D x,y⟫_ℝ = ⟪x,D y⟫_ℝ)
    (con : ∀ x, ‖D x‖ ≤ 2*‖x‖)
    (u : ℕ → E) (base : u 0 = 0) (unit : ‖u 1‖ = 1)
    (step : ∀ i, u (i+2)-u (i+1) = u (i+1)-u i-D (D (u (i+1))))
    (n : ℕ) (a : ℝ) (pa : 0 < a)
    (test : 32 ≤ a*|⟪u 1,u n+u (n+1)⟫_ℝ|) :
    0 < ‖u n+u (n+1)‖ ∧ ‖D (u n+u (n+1))‖ ≤ a/16*‖u n+u (n+1)‖ := by
  have h := abs_real_inner_le_norm (u 1) (u n+u (n+1))
  rw [unit,one_mul] at h
  have k := test.trans (mul_le_mul_of_nonneg_left h pa.le)
  have b := p4Q2PZ37BNE_bound D con _ _ (p4Q2PZ37BNE_wave D adj u base unit step n)
  constructor
  · by_contra! bad
    linarith [mul_nonpos_of_nonneg_of_nonpos pa.le bad]
  · linarith

theorem p4Q2PZ37BNE_survival {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (u : ℕ → E) (x : E)
    (base : u 0 = 0) (first : u 1 = x) (unit : ‖x‖ = 1) (eigen : D x = 0)
    (step : ∀ i, u (i+2)-u (i+1) = u (i+1)-u i-D (D (u (i+1))))
    (n : ℕ) : ⟪x,u n+u (n+1)⟫_ℝ = 2*(n:ℝ)+1 := by
  have h (i : ℕ) : u i = (i:ℝ) • x ∧ u (i+1) = ((i:ℝ)+1) • x := by
    induction i with
    | zero => simp [base,first]
    | succ i ih =>
      constructor
      · rw [Nat.cast_succ,ih.2]
      · rw [sub_eq_iff_eq_add.mp (step i),ih.2,ih.1,map_smul,eigen,smul_zero,map_zero,
          Nat.cast_succ]
        module
  rw [(h n).1,(h n).2,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,unit]
  ring

theorem p4Q2PZ37BNE_corrector {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (z f : E) (solve : z+T z=f) :
    z-T (T z)=f-T f := by
  subst f
  rw [map_add]
  abel

theorem p4Q2PZ37BNE_score {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (adj : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ) (z f : E) (solve : z+T z=f)
    (pos : 0 ≤ ⟪z,T z⟫_ℝ) (unit : ‖f‖ = 1)
    (a : ℝ) (pa : 0 ≤ a) (band : ‖T f-(1-a/2) • f‖ ≤ a/16) :
    ‖z‖^2-‖T z‖^2 ≤ 1 ∧ ‖z‖^2-‖T z‖^2 ≤ 9*a/16 := by
  have u : ‖z+T z‖^2 = 1 := by rw [solve,unit]; norm_num
  rw [norm_add_sq_real] at u
  have v : ‖z‖ ≤ 1 := by nlinarith [sq_nonneg ‖T z‖]
  have h : ‖f-T f‖ ≤ 9*a/16 := by
    have h := norm_sub_le ((a/2) • f) (T f-(1-a/2) • f)
    rw [show (a/2) • f-(T f-(1-a/2) • f) = f-T f by module,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ a/2),unit] at h
    linarith
  have k : ‖z‖^2-‖T z‖^2 = ⟪z,f-T f⟫_ℝ := by
    rw [← p4Q2PZ37BNE_corrector T z f solve,inner_sub_right,real_inner_self_eq_norm_sq]
    rw [← adj,real_inner_self_eq_norm_sq]
  constructor
  · nlinarith [sq_nonneg ‖T z‖]
  · rw [k]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) v).trans h))

theorem p4Q2PZ37BNE_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (adj : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ)
    (con : ∀ x, ‖T x‖ ≤ ‖x‖)
    (z f : E) (solve : z+T z=f) (pos : 0 ≤ ⟪z,T z⟫_ℝ) (unit : ‖f‖ = 1)
    (g : ℕ → E) (init : g 0 = 0)
    (score : ∀ i, g (i+1) = T (g i)+(1/20:ℝ) • (z-T (T z)))
    (x δ : ℕ → ℝ) (n : ℕ) (a X b : ℝ) (pa : 0 < a) (small : a ≤ 1/32)
    (band : ‖T f-(1-a/2) • f‖ ≤ a/16)
    (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (start : x 0 = 1) (last : x n = X)
    (step : ∀ i < n, x i = (1-a/2)^2*x (i+1))
    (diff : ∀ i < n, δ i = x (i+1)-x i) (size : 188 ≤ n)
    (velocity : b ≤ a^2/4) :
    (∑ i ∈ Finset.range n, (δ i)^2*(‖z‖^2-‖T z‖^2)) ≤ 38 ∧
    3/80 ≤ ⟪f,g n⟫_ℝ ∧ ‖g n‖^2 ≤ 1/200 ∧
    (n:ℝ)*(‖z‖^2-‖T z‖^2)/400 ≤ 9/1600 ∧
    (n:ℝ)*b/(400*a) ≤ 1/400 ∧ ‖g n‖^2+(n:ℝ)*b/(400*a) ≤ 1/30 ∧
    1/64 ≤ ⟪f,f-(20:ℝ) • g n⟫_ℝ := by
  have m := p4Q2PZ37BNE_score T adj z f solve pos unit a pa.le band
  have cost := p4Q2PZ37BNB_budget x δ (fun _ => ‖z‖^2-‖T z‖^2) n a X pa.le
    time scale start last step diff size (fun _ _ => m.1)
  have info := p4Q2PZ37BND_endpoint (fun _ => T) f g n a X unit init
    (by intro i _; rw [score,p4Q2PZ37BNE_corrector T z f solve]) (fun _ _ => con)
    (fun _ _ => band) pa.le small time scale
  have fee : (n:ℝ)*b/(400*a) ≤ 1/400 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left velocity (Nat.cast_nonneg (α := ℝ) n),
      congrArg (fun t : ℝ => t*a) time]
  exact ⟨cost,info.1,info.2.2.1,by
    linarith [mul_le_mul_of_nonneg_left m.2 (Nat.cast_nonneg (α := ℝ) n)],
    fee,by linarith [info.2.2.1],info.2.2.2⟩

theorem p4Q2PZ37BNE_transverse (k u y : ℝ) (k0 : 0 < k) :
    (3+k*u)*y/k + ((k*(1-u)-3)/k)*y = y := by
  field_simp
  ring

theorem p4Q2PZ37BNE_field (P Q H A B k : ℝ) (p : 0 ≤ P) (q : 0 ≤ Q)
    (unit : P+Q ≤ 4) (axial : k^2*A ≤ 1) (side : k^2*B ≤ 9)
    (orth : H = P*A+Q*B) :
    k^2*H ≤ 36 := by
  rw [orth]
  linarith [mul_le_mul_of_nonneg_left axial p,mul_le_mul_of_nonneg_left side q]

theorem p4Q2PZ37BNE_tune (m k a : ℝ) (L : ℕ) (hm : 0 ≤ m) (top : m ≤ 1)
    (hk : 0 ≤ k) (pa : a ≤ 1/32)
    (ward : 3*m ≤ 2*k*(1-m)) (tune : m^L = 1-a/2) :
    2*(L:ℝ) ≤ k*a := by
  have h (i : ℕ) : 3*(i:ℝ)*m^i ≤ 2*k*(1-m^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,pow_succ]
      have v : m^i ≤ 1 := pow_le_one₀ hm top
      have j := mul_le_mul_of_nonneg_right ih hm
      have w := (mul_le_mul_of_nonneg_right ward (pow_nonneg hm i)).trans
        (mul_le_of_le_one_right (mul_nonneg (by positivity) (sub_nonneg.mpr top)) v)
      linarith
  have r := h L
  rw [tune] at r
  linarith [mul_le_mul_of_nonneg_left pa (Nat.cast_nonneg (α := ℝ) L)]

theorem p4Q2PZ37BNE_velocity (L : ℕ) (a k b : ℝ) (large : 47 ≤ L)
    (tune : 2*(L:ℝ) ≤ k*a) (kp : 0 < k)
    (loc : k^2*b ≤ 36*(L:ℝ)) : b ≤ a^2/4 := by
  have l : (47:ℝ) ≤ (L:ℝ) := by exact_mod_cast large
  apply le_of_mul_le_mul_left _ (show 0 < k^2 by positivity)
  nlinarith [mul_self_le_mul_self (by positivity) tune, mul_le_mul_of_nonneg_left l
    (Nat.cast_nonneg (α := ℝ) L)]

theorem p4Q2PZ37BNE_direction (b m a : ℝ) (pa : 0 ≤ a)
    (energy : m ≤ 9*a/16) (dual : b ≤ (4*a/9)*m) :
    b ≤ a^2/4 := by
  linarith [mul_le_mul_of_nonneg_left energy pa]

theorem p4Q2PZ37BNE_axes (G D W : Fin 4 → ℕ → ℝ) (g d : Fin 4 → ℝ) (c : ℝ)
    (hg : ∀ i, Tendsto (G i) atTop (𝓝 (g i)))
    (hd : ∀ i, Tendsto (D i) atTop (𝓝 (d i)))
    (hw : ∀ i, Tendsto (W i) atTop (𝓝 0))
    (gram : ∀ i n, 1/64 ≤ G i n)
    (gap : ∀ i n, c*G i n ≤ D i n + W i n) :
    0 < ∑ i, g i ∧ c ≤ (∑ i, d i)/(∑ i, g i) := by
  have h := p4Q2PZ37BND_axes G D W g d c hg hd hw gram gap
  exact ⟨h.1,(le_div_iff₀ h.1).mpr h.2⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_flat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_charged
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_crossing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_wave
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_survival
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_corrector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_score
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_transverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_field
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_tune
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_velocity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_direction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNE_axes
