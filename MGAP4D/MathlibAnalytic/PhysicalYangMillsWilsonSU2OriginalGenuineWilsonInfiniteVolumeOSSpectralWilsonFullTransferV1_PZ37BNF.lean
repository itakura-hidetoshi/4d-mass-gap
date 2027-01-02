import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonPhysicalWaveV1_PZ37BNE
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

theorem p4Q2PZ37BNF_localize {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H w f : Ω → ℝ) (Z B ε β : ℝ)
    (hp : 0 ≤ β) (bp : 0 ≤ B) (ep : 0 ≤ ε)
    (iw : Integrable w μ) (mass : (∫ x, w x ∂μ) ≤ 1)
    (iz : Integrable (fun x => Real.exp (-β*H x)*w x) μ)
    (norm : (∫ x, Real.exp (-β*H x)*w x ∂μ) = Z)
    (jf : Integrable (fun x => f x*(Real.exp (-β*H x)*w x)) μ)
    (pos : ∀ x, 0 ≤ w x) (top : ∀ x, f x ≤ B)
    (near : ∀ x, H x < ε → f x ≤ ε) :
    (∫ x, f x*(Real.exp (-β*H x)*w x) ∂μ) ≤ ε*Z+B*Real.exp (-β*ε) := by
  have ub := (iz.const_mul ε).add (iw.const_mul (B*Real.exp (-β*ε)))
  refine (integral_mono jf ub ?_).trans ?_
  · intro x
    change f x*(Real.exp (-β*H x)*w x) ≤
      ε*(Real.exp (-β*H x)*w x)+B*Real.exp (-β*ε)*w x
    have px := pos x
    by_cases h : H x < ε
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (near x h) (by positivity))
        (by positivity)
    · have he : Real.exp (-β*H x) ≤ Real.exp (-β*ε) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_gt h) (by linarith))
      rw [← mul_assoc (f x)]
      apply le_add_of_nonneg_of_le (by positivity)
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (top x)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left he bp)) px
  · simp only [Pi.add_apply]
    rw [integral_add (iz.const_mul ε) (iw.const_mul (B*Real.exp (-β*ε))),integral_const_mul,
      integral_const_mul,norm]
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) mass)

theorem p4Q2PZ37BNF_tail (b e v Z B A : ℝ) (ep : 0 < e) (vp : 0 < v)
    (zp : 0 < Z)
    (lower : v*Real.exp (-b*e/2) ≤ Z)
    (large : B ≤ e*v*(1+b*e/2))
    (estimate : A*Z ≤ e*Z+B*Real.exp (-b*e)) : A ≤ 2*e := by
  have h : B ≤ e*v*Real.exp (b*e/2) := large.trans
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b*e/2)]) (by positivity))
  have u := mul_le_mul_of_nonneg_right h (Real.exp_pos (-b*e)).le
  rw [mul_assoc (e*v),← Real.exp_add,show b*e/2 + -b*e = -b*e/2 by ring] at u
  apply le_of_mul_le_mul_right _ zp
  linarith [mul_le_mul_of_nonneg_left lower ep.le]

theorem p4Q2PZ37BNF_full (r : ℝ → ℝ) (a b X Y Z D : ℝ) (pa : 0 < a)
    (small : a ≤ 1) (hb : 0 ≤ b) (start : r 0 = 0)
    (cont : ContinuousOn r (Icc 0 b))
    (flat : D ≤ 1/2) (tr : 1-D ≤ 2*(X+Y+Z))
    (cx : (1-r b)*X ≤ a/24) (cy : (1-r b)*Y ≤ a/24)
    (cz : (1-r b)*Z ≤ a/24) :
    ∃ k ∈ Icc 0 b, r k = 1-a/2 := by
  exact p4Q2PZ37BNE_crossing r a b hb small start cont
    (p4Q2PZ37BNE_charged _ a X Y Z D pa flat tr cx cy cz)

theorem p4Q2PZ37BNF_coercive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (a : ℝ) (pa : 0 < a)
    (bound : ∀ x, ‖T x‖ ≤ (1-a/2)*‖x‖) (x : E) :
    ‖x‖^2/2 ≤ ⟪x,x-T x⟫_ℝ/a ∧
    ∀ j : ℕ, ‖T^[j] x‖ ≤ Real.exp (-(j:ℝ)*a/2)*‖x‖ := by
  constructor
  · rw [le_div_iff₀ pa,inner_sub_right,real_inner_self_eq_norm_sq]
    have h := (le_abs_self _).trans (abs_real_inner_le_norm x (T x))
    linarith [mul_le_mul_of_nonneg_left (bound x) (norm_nonneg x)]
  · intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,
        show -((j:ℝ)+1)*a/2 = -a/2 + -(j:ℝ)*a/2 by ring,Real.exp_add,mul_assoc (Real.exp (-a/2))]
      exact (bound _).trans (mul_le_mul (by linarith [Real.add_one_le_exp (-a/2)])
        ih (norm_nonneg _) (Real.exp_pos _).le)

theorem p4Q2PZ37BNF_stable (r s a d : ℝ) (centre : r = 1-a/2)
    (lip : |s-r| ≤ d) (close : d ≤ a/16) : |s-(1-a/2)| ≤ a/16 := by
  rw [← centre]
  exact lip.trans close

theorem p4Q2PZ37BNF_pick {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (f : E) (r a : ℝ) (unit : ‖f‖ = 1)
    (eig : T f = r • f) (window : |r-(1-a/2)| ≤ a/16) :
    ‖T f-(1-a/2) • f‖ ≤ a/16 := by
  rw [eig,← sub_smul,norm_smul,Real.norm_eq_abs,unit,mul_one]
  exact window

theorem p4Q2PZ37BNF_inverse (t G M : ℝ) (gp : 0 ≤ G)
    (square : ∀ r : ℝ, 2*r*t-r^2*G ≤ M) : t^2 ≤ M*G := by
  by_cases h : G = 0
  · subst G
    by_contra! bad
    have ht : t ≠ 0 := by intro z; subst t; norm_num at bad
    have u := square ((M+1)/t)
    rw [mul_zero,sub_zero,mul_assoc,div_mul_cancel₀ _ ht] at u
    linarith [square 0]
  · have u := square (t/G)
    have g : 0 < G := lt_of_le_of_ne gp (Ne.symm h)
    field_simp at u
    nlinarith

theorem p4Q2PZ37BNF_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : E) (M : ℝ) :
    ‖V‖^2 ≤ M ↔ ∀ h : E, 2*⟪V,h⟫_ℝ-‖h‖^2 ≤ M := by
  constructor
  · intro bound h
    have p := sq_nonneg ‖V-h‖
    rw [norm_sub_sq_real] at p
    linarith
  · intro test
    have p := test V
    rw [real_inner_self_eq_norm_sq] at p
    linarith

theorem p4Q2PZ37BNF_transport (b a m R : ℝ) (pa : 0 ≤ a) (pm : 0 ≤ m)
    (energy : m ≤ 9*a/16) (res : b ≤ R*m) (near : R ≤ 4*a/9) :
    b ≤ a^2/4 := by
  exact p4Q2PZ37BNE_direction b m a pa energy (res.trans (mul_le_mul_of_nonneg_right near pm))

theorem p4Q2PZ37BNF_ward (k s t : ℝ) (first : k*s ≤ 3/2)
    (second : k*t ≤ 5*s/2) (kp : 0 ≤ k) :
    k^2*t ≤ 15/4 := by
  linarith [mul_le_mul_of_nonneg_left second kp]

theorem p4Q2PZ37BNF_axial (k s A : ℝ) (kp : 0 ≤ k) (first : k*s ≤ 3/2)
    (tail : k*A ≤ 2*s/3) : k^2*A ≤ 1 := by
  linarith [mul_le_mul_of_nonneg_left tail kp]

theorem p4Q2PZ37BNF_side (k s t B : ℝ) (kp : 0 ≤ k) (sp : 0 ≤ s)
    (first : k*s ≤ 3/2) (second : k*t ≤ 5*s/2)
    (speed : k^2*B ≤ 2+(k^2*t-6*k*s+9)/2) : k^2*B ≤ 9 := by
  linarith [p4Q2PZ37BNF_ward k s t first second kp,mul_nonneg kp sp]

theorem p4Q2PZ37BNF_divergence (u y m k A B : ℝ) (kp : 0 < k) :
    A*(u-m)+B*((3+k*u)*y/k + ((k*(1-u)-3)/k)*y) = A*u+B*y-A*m := by
  rw [p4Q2PZ37BNE_transverse k u y kp]
  ring

theorem p4Q2PZ37BNF_loop (H : ℕ → ℝ) (L : ℕ) (k a b : ℝ)
    (large : 47 ≤ L) (kp : 0 < k) (tune : 2*(L:ℝ) ≤ k*a)
    (sum : b = ∑ i ∈ Finset.range L, H i)
    (localFee : ∀ i < L, k^2*H i ≤ 36) :
    b ≤ a^2/4 := by
  apply p4Q2PZ37BNE_velocity L a k b large tune kp
  rw [sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _i ∈ Finset.range L, (36:ℝ) :=
      Finset.sum_le_sum fun i hi => localFee i (Finset.mem_range.mp hi)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

theorem p4Q2PZ37BNF_transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V W : E) (a : ℝ) (base : ‖V‖ ≤ 9*a/20)
    (inc : ‖W-V‖ ≤ a/20) : ‖W‖^2 ≤ a^2/4 := by
  have h : ‖W‖ ≤ a/2 := by linarith [norm_sub_norm_le W V]
  nlinarith [mul_self_le_mul_self (norm_nonneg W) h]

theorem p4Q2PZ37BNF_mixed (d : ℕ → ℕ → ℝ) (a k : ℝ) (n L : ℕ) (kp : 0 < k)
    (time : (n:ℝ)*a = 4) (tune : 2*(L:ℝ) ≤ k*a)
    (raw : ∀ i < n, ∀ j < n, k^2*|d i j| ≤ 144*(L:ℝ)^2/400) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |d i j|) ≤ 36/25 := by
  have bound : ∀ i < n, ∀ j < n, |d i j| ≤ (a/40)^2*144 := by
    intro i hi j hj
    apply le_of_mul_le_mul_left _ (show 0 < k^2 by positivity)
    linarith [raw i hi j hj,mul_self_le_mul_self (by positivity) tune]
  linarith [p4Q2PZ37BND_mixed d a 144 n time bound]

theorem p4Q2PZ37BNF_limit (A E : ℕ → ℝ) (g d : ℝ)
    (ha : Tendsto A atTop (𝓝 g)) (he : Tendsto E atTop (𝓝 d))
    (bound : ∀ n, A n/2 ≤ E n) : g/2 ≤ d := by
  exact le_of_tendsto_of_tendsto (ha.div_const 2) he (Eventually.of_forall bound)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_localize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_full
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_coercive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_stable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_pick
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_ward
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_axial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_side
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_divergence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_loop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNF_limit
