import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonInteriorResolventV1_PZ37BMH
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

theorem p4Q2PZ37BMI_haar {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (F G : X × Y → ℝ) (hf : Integrable F (μ.prod ν)) (hg : Integrable G (μ.prod ν))
    (I : X → ℝ → ℝ) (inv : ∀ x t, I x t = I x 0)
    (diff : ∀ x, HasDerivAt (I x) ((∫ y, F (x,y) ∂ν)-(∫ y, G (x,y) ∂ν)) 0) :
    (∫ p, F p ∂(μ.prod ν)) = ∫ p, G p ∂(μ.prod ν) := by
  apply p4Q2PZ37BMH_fiber μ ν F G hf hg
  intro x
  have h : HasDerivAt (I x) 0 0 := by
    have e : I x = fun _ => I x 0 := funext (inv x)
    rw [e]
    exact hasDerivAt_const _ _
  exact sub_eq_zero.mp ((diff x).unique h)

theorem p4Q2PZ37BMI_sweeps (J S : ℕ → ℝ) (m : ℝ) (n : ℕ)
    (step : ∀ i, J i ≤ m*(S i-S (i+1))) :
    (∑ i ∈ Finset.range n, J i) ≤ m*(S 0-S n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih,step n]

theorem p4Q2PZ37BMI_split (s c u : ℝ) (pos : 0 < s+c) :
    s*(1-u)^2+c*u^2 = s*c/(s+c)+(s+c)*(u-s/(s+c))^2 := by
  field_simp [pos.ne']
  ring

theorem p4Q2PZ37BMI_direction {E F H : Type} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : E →ₗ[ℝ] F) (C : E →ₗ[ℝ] H) (v w : E)
    (eq : ∀ y, ⟪S (v-w),S y⟫_ℝ = ⟪C w,C y⟫_ℝ) (y : E) :
    ‖S (v-(w+y))‖^2+‖C (w+y)‖^2 =
      ‖S (v-w)‖^2+‖C w‖^2+‖S y‖^2+‖C y‖^2 := by
  rw [← sub_sub,map_sub S (v-w),map_add,norm_sub_sq_real,norm_add_sq_real,eq]
  ring

theorem p4Q2PZ37BMI_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (P W : ℕ → ℝ) (start : x 0 = 0)
    (step : ∀ i, x (i+1) = x i+z i) (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0)
    (bound : ∀ i, ‖z i‖^2+W i+P (i+1) ≤ P i) (n : ℕ) :
    ‖x n‖^2+(∑ i ∈ Finset.range n, W i)+P n ≤ P 0 := by
  have h := p4Q2PZ37BMB_energy x z (fun _ => 1) start (by simpa using step) orth n
  simp only [one_pow,mul_one] at h
  have d := p4Q2PZ37BMI_sweeps (fun i => ‖z i‖^2+W i) P 1 n
    (fun i => by linarith only [bound i])
  rw [Finset.sum_add_distrib] at d
  linarith

theorem p4Q2PZ37BMI_resolve {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (x z : ℕ → E) (P W : ℕ → ℝ) (n : ℕ) (r : E) (g w : U) (t : ℝ)
    (start : x 0 = 0) (step : ∀ i, x (i+1) = x i+z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0)
    (bound : ∀ i, ‖z i‖^2+W i+P (i+1) ≤ P i)
    (endP : 0 ≤ P n) (small : 30*P 0 ≤ 1)
    (ht : 0 < t) (price : ‖w‖^2 ≤ t*(∑ i ∈ Finset.range n, W i))
    (weak : ⟪x n,r⟫_ℝ+⟪w,g⟫_ℝ = ‖r‖^2+t*‖g‖^2) :
    30*‖r‖^2 ≤ 1 ∧ 30*‖t • g‖^2 ≤ t := by
  have h := p4Q2PZ37BMI_energy x z P W start step orth bound n
  apply p4Q2PZ37BMH_trial r (x n) g w t ht weak
  linarith only [price,mul_le_mul_of_nonneg_left h ht.le,mul_nonneg ht.le endP,
    mul_le_mul_of_nonneg_left small ht.le]

theorem p4Q2PZ37BMI_layer (R c D : ℝ) (pos : 0 ≤ R) (need : 1 < 31*R^2)
    (test : 30*(R-c)^2 ≤ 1-R^2) (cs : c^2 ≤ D) :
    0 < c ∧ (R-Real.sqrt ((1-R^2)/30))^2 ≤ D := by
  have h := (p4Q2PZ37BMH_reach R c c test le_rfl pos need).1
  have u : 0 ≤ (1-R^2)/30 := by nlinarith [sq_nonneg (R-c)]
  have v := Real.sq_sqrt u
  have w := Real.sqrt_nonneg ((1-R^2)/30)
  have p : 0 ≤ R-Real.sqrt ((1-R^2)/30) := by nlinarith
  have l : R-Real.sqrt ((1-R^2)/30) ≤ c := by
    by_contra! hn
    nlinarith [mul_self_lt_mul_self w (show Real.sqrt ((1-R^2)/30) < R-c by linarith)]
  exact ⟨h,(pow_le_pow_left₀ p l 2).trans cs⟩

theorem p4Q2PZ37BMI_mixed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (a b d : ℝ) (hu : ‖u‖^2 ≤ a)
    (hv : ‖v‖^2 ≤ b) (cross : ⟪u,v⟫_ℝ ≤ d) :
    ‖u+v‖^2 ≤ a+2*d+b := by
  rw [norm_add_sq_real]
  linarith

theorem p4Q2PZ37BMI_moment (U Z : ℕ → ℝ) (a b c D : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) 
    (acc : ∀ i, U (i+1) ≤ (1+b*a)*U i+D*a*Z i)
    (vel : ∀ i, Z (i+1) ≤ (1+c*a)*Z i)
    (M : ℝ) (hm : 0 ≤ M) (gap : D+M*c ≤ M*b)
    (hz : ∀ i, 0 ≤ Z i) (n : ℕ) :
    U n+M*Z n ≤ (1+b*a)^n*(U 0+M*Z 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have t := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+b*a by positivity)
    have e := mul_le_mul_of_nonneg_left (vel n) hm
    have f := mul_le_mul_of_nonneg_right gap (mul_nonneg ha (hz n))
    linarith only [t,e,f,acc n]

theorem p4Q2PZ37BMI_discount (A B : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : b < 1)
    (cost : ∀ i, 0 ≤ B i) (step : ∀ i, (1+a)*B (i+1) ≤ (1+b*a)*B i)
    (pay : ∀ i, (1+a)*A i ≤ a*B i) (n : ℕ) :
    (∑ i ∈ Finset.range n, A i) ≤ B 0/(1-b) := by
  have d := p4Q2PZ37BMI_sweeps (fun i => (1-b)*A i) B 1 n (by
    intro i
    apply le_of_mul_le_mul_left _ (show 0 < 1+a by linarith)
    linarith only [step i,mul_le_mul_of_nonneg_left (pay i) (sub_nonneg.mpr hb.le)])
  rw [← Finset.mul_sum] at d
  rw [le_div_iff₀ (by linarith : 0 < 1-b)]
  linarith [cost n]

theorem p4Q2PZ37BMI_cost (A C K v B b : ℝ) (hb : b < 1)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (bound : A ≤ B/(1-b))
    (parts : v^2 ≤ C*(A+5/4*v)) (cost : K ≤ 16*A+9*(5/4*v)) :
    K ≤ 28*(2*C+B/(1-b)) := by
  have h := p4Q2PZ37BMH_absolute A C K v 0 B (1-b) (sub_pos.mpr hb)
    (by have e := (le_div_iff₀ (sub_pos.mpr hb)).mp bound; linarith) hc ha parts cost
  simpa using h

theorem p4Q2PZ37BMI_tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    y^(n+1)+((n:ℝ)+1)*y^n*(x-y) ≤ x^(n+1) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,pow_one,pow_zero,one_mul]
    linarith
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih hx
    have e := mul_nonneg (show 0 ≤ ((n:ℝ)+1)*y^n by positivity) (sq_nonneg (x-y))
    push_cast
    simp only [pow_succ] at h ⊢
    linarith only [h,e]

theorem p4Q2PZ37BMI_weight (x y w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hw : 0 ≤ w) (cap : w ≤ 1) (hi : x ≤ 1) (n : ℕ) :
    y^(n+1)*w+(((n:ℝ)+1)*y^n)*((1-y)*w-(1-x)) ≤ w*x^(n+1) := by
  have h := mul_le_mul_of_nonneg_left (p4Q2PZ37BMI_tangent x y hx hy n) hw
  have v := mul_nonneg (show 0 ≤ ((n:ℝ)+1)*y^n by positivity)
    (mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr hi))
  linarith only [h,v]

theorem p4Q2PZ37BMI_jensen {X : Type} [MeasurableSpace X] (μ : Measure X)
    (x w : X → ℝ) (y : ℝ) (n : ℕ) (hy : 0 ≤ y) (cy : y ≤ 1)
    (hx : ∀ z, 0 ≤ x z) (hi : ∀ z, x z ≤ 1)
    (hw : ∀ z, 0 ≤ w z) (cap : ∀ z, w z ≤ 1)
    (iw : Integrable w μ) (idc : Integrable (fun z => 1-x z) μ)
    (ig : Integrable (fun z => w z*x z^(n+1)) μ)
    (mass : 30/31 ≤ ∫ z, w z ∂μ)
    (loss : (∫ z, 1-x z ∂μ) ≤ (1-y)*(30/31)) :
    30/31*y^(n+1) ≤ ∫ z, w z*x z^(n+1) ∂μ := by
  let c := ((n:ℝ)+1)*y^n
  have hc : 0 ≤ c := by unfold c; positivity
  have ib : Integrable (fun z => (1-y)*w z-(1-x z)) μ :=
    (iw.const_mul (1-y)).sub idc
  have t := integral_mono ((iw.const_mul (y^(n+1))).add (ib.const_mul c)) ig
    (fun z => p4Q2PZ37BMI_weight (x z) y (w z) (hx z) hy (hw z) (cap z) (hi z) n)
  change (∫ z, y^(n+1)*w z+c*((1-y)*w z-(1-x z)) ∂μ) ≤ _ at t
  rw [integral_add (iw.const_mul _) (ib.const_mul _),integral_const_mul,
    integral_const_mul,integral_sub (iw.const_mul _) idc,integral_const_mul] at t
  have q := loss.trans (mul_le_mul_of_nonneg_left mass (sub_nonneg.mpr cy))
  linarith only [t,mul_nonneg hc (sub_nonneg.mpr q),mul_le_mul_of_nonneg_left mass
    (pow_nonneg hy (n+1))]

theorem p4Q2PZ37BMI_reflect {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (P : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (half : v = P u) (g : ℝ) (lower : g ≤ ‖u‖^2-‖v‖^2) :
    g ≤ ⟪u,u-P (P u)⟫_ℝ := by
  rw [inner_sub_right,← sym u (P u),real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,← half]
  exact lower

theorem p4Q2PZ37BMI_limit (G H : ℕ → ℝ) (g h m b : ℝ)
    (hg : Tendsto G atTop (𝓝 g)) (hh : Tendsto H atTop (𝓝 h))
    (hm : 0 < m) (hb : 0 < b) (lower : ∀ n, 30/31*b ≤ G n)
    (coerc : ∀ n, m*G n ≤ H n) :
    0 < g ∧ m*(30/31*b) ≤ h ∧ 0 < h := by
  have u := ge_of_tendsto hg (Eventually.of_forall lower)
  have v : m*g ≤ h := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := m)).mul hg) hh (Eventually.of_forall coerc)
  have w := (mul_le_mul_of_nonneg_left u hm.le).trans v
  exact ⟨lt_of_lt_of_le (by positivity) u,w,lt_of_lt_of_le (by positivity) w⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_sweeps
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_direction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_resolve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_discount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_tangent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_jensen
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMI_limit
