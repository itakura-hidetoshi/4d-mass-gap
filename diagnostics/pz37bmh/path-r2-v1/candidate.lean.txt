import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNonlinearColorV1_PZ37BMG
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

theorem p4Q2PZ37BMH_fiber {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (F G : X × Y → ℝ) (hf : Integrable F (μ.prod ν)) (hg : Integrable G (μ.prod ν))
    (weak : ∀ x, (∫ y, F (x,y) ∂ν) = ∫ y, G (x,y) ∂ν) :
    (∫ p, F p ∂(μ.prod ν)) = ∫ p, G p ∂(μ.prod ν) := by
  rw [integral_prod F hf,integral_prod G hg]
  exact integral_congr_ae (Filter.Eventually.of_forall weak)

theorem p4Q2PZ37BMH_fixed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s y z : E) (j : ℕ) (pre : ‖s-y‖^2 ≤ j*(‖s‖^2-‖y‖^2))
    (orth : ⟪y-z,z⟫_ℝ = 0) :
    ‖s-z‖^2 ≤ (j+1:ℝ)*(‖s‖^2-‖z‖^2) := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at orth
  have h : ‖y-z‖^2 = ‖y‖^2-‖z‖^2 := by rw [norm_sub_sq_real]; linarith only [orth]
  have d := norm_add_le (s-y) (y-z)
  rw [sub_add_sub_cancel] at d
  have e := pow_le_pow_left₀ (norm_nonneg _) d 2
  have u := sq_nonneg (‖s-y‖-(j:ℝ)*‖y-z‖)
  have v := mul_le_mul_of_nonneg_left pre (show 0 ≤ (j:ℝ)+1 by positivity)
  have w : ((j:ℝ)+1)*j*‖y-z‖^2 = ((j:ℝ)+1)*j*(‖y‖^2-‖z‖^2) := by rw [h]
  by_cases hj : j = 0
  · subst j
    have zero : s = y := sub_eq_zero.mp (norm_eq_zero.mp (by rw [Nat.cast_zero,zero_mul] at pre; nlinarith [norm_nonneg (s-y)]))
    subst s
    simpa using h.le
  · apply le_of_mul_le_mul_left _ (show 0 < (j:ℝ) by exact_mod_cast Nat.pos_of_ne_zero hj)
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) j),u,v,w]

theorem p4Q2PZ37BMH_compare {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s y z : E) (m : ℕ) (P : E →ₗ[ℝ] E)
    (near : ‖s-P y‖^2 ≤ m*(‖s‖^2-‖P y‖^2))
    (orth : ⟪s-P s,P s-P y⟫_ℝ = 0) (last : ‖z‖ ≤ ‖P y‖) :
    ‖s-P s‖^2 ≤ m*(‖s‖^2-‖z‖^2) := by
  have h : ‖s-P y‖^2 = ‖s-P s‖^2+‖P s-P y‖^2 := by
    have q := norm_add_sq_real (s-P s) (P s-P y)
    rw [sub_add_sub_cancel,orth] at q
    linarith
  have w := pow_le_pow_left₀ (norm_nonneg _) last 2
  linarith [sq_nonneg ‖P s-P y‖,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) m)]

theorem p4Q2PZ37BMH_gap {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (r e : E) (g w : U) (t : ℝ)
    (weak : ⟪e,r⟫_ℝ+⟪w,g⟫_ℝ = ‖r‖^2+t*‖g‖^2) :
    t*‖e‖^2+‖w‖^2-t*(‖r‖^2+t*‖g‖^2) = t*‖e-r‖^2+‖w-t • g‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [congrArg (fun x : ℝ => t*x) weak]

theorem p4Q2PZ37BMH_trial {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (r e : E) (g w : U) (t : ℝ) (ht : 0 < t)
    (weak : ⟪e,r⟫_ℝ+⟪w,g⟫_ℝ = ‖r‖^2+t*‖g‖^2)
    (cap : 30*(t*‖e‖^2+‖w‖^2) ≤ t) :
    30*‖r‖^2 ≤ 1 ∧ 30*‖t • g‖^2 ≤ t := by
  have h := p4Q2PZ37BMH_gap r e g w t weak
  have u := mul_nonneg ht.le (sq_nonneg ‖e-r‖)
  have v := sq_nonneg ‖w-t • g‖
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖g‖)]
  · rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    linarith [mul_nonneg ht.le (sq_nonneg ‖r‖)]

theorem p4Q2PZ37BMH_reach (R c d : ℝ) (small : 30*(R-c)^2 ≤ 1-R^2)
    (bound : c ≤ d) (pos : 0 ≤ R) (need : 1 < 31*R^2) :
    0 < c ∧ 0 < d := by
  have h : 0 < c := by
    by_contra! hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos pos hc]
  exact ⟨h,h.trans_le bound⟩

theorem p4Q2PZ37BMH_front (b t L e y : ℝ) (m : ℕ)
    (hb : 0 < b) (ht : 0 < t) (err : |e| ≤ t^(m+1)*L)
    (margin : t*L < b) (expansion : y = t^m*b+e) : 0 < y := by
  rw [pow_succ] at err
  by_cases he : 0 ≤ e
  · rw [expansion]
    exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos ht m) hb) he
  · linarith [neg_le_abs e,mul_lt_mul_of_pos_left margin (pow_pos ht m)]

theorem p4Q2PZ37BMH_steps (A B H S : ℕ → ℝ) (K t : ℝ) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (boch : ∀ i, H i ≤ B i+K*A i)
    (eq : ∀ i, 2*t*A i+t^2*B i = S i-S (i+1)) (n : ℕ) :
    (∑ i ∈ Finset.range n, t^2*(H i+A i)) ≤ (1+t*(K+1)/2)*(S 0-S n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := p4Q2PZ37BMG_cost (A n) (B n) (H n) K t ht hk (ha n) (hb n) (boch n)
    rw [eq n] at h
    linarith

theorem p4Q2PZ37BMH_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h r s b : E) (t D a L k : ℝ) (n : ℕ)
    (eq : s = r+t • b) (center : ⟪b,h⟫_ℝ = 0) (proj : ⟪s,h⟫_ℝ = ‖h‖^2)
    (small : 30*‖r‖^2 ≤ 1) (loop : L ≤ D) (low : D ≤ a)
    (hk : 0 ≤ k) (time : (n:ℝ)*(5*k*a) ≤ 1) :
    L ≤ a ∧ 30*‖h‖^2 ≤ 1 ∧ 5*k*((n:ℝ)*a) ≤ 1 ∧ 0 ≤ k := by
  have q := (p4Q2PZ37BMG_implicit s r b h t eq center).1
  have u := sq_nonneg ‖r-h‖
  rw [norm_sub_sq_real,q,proj] at u
  exact ⟨loop.trans low,by linarith,by linarith,hk⟩

theorem p4Q2PZ37BMH_commute (A F J a : ℝ) (ha : 0 < a)
    (weak : (1+a)*A ≤ a*F+A+J) : A ≤ F+J/a := by
  rw [add_comm F,← sub_le_iff_le_add,le_div_iff₀ ha]
  linarith

theorem p4Q2PZ37BMH_field {E : Type} [AddCommGroup E] [Module ℝ E]
    (V W : E →ₗ[ℝ] E) (u : E) (hu : W u = 0) (hv : W (V u) = 0) (c : ℝ) :
    (c • (V+W)) ((c • (V+W)) u) = c^2 • V (V u) := by
  simp [hu,hv,smul_smul,pow_two]

theorem p4Q2PZ37BMH_absolute (A C K v F J a : ℝ) (ha : 0 < a)
    (weak : (1+a)*A ≤ a*F+A+J) (hc : 0 ≤ C) (hA : 0 ≤ A)
    (parts : v^2 ≤ C*(A+5/4*v)) (cost : K ≤ 16*A+9*(5/4*v)) :
    K ≤ 28*(2*C+F+J/a) := by
  have h := p4Q2PZ37BMH_commute A F J a ha weak
  have u : v ≤ 2*C+A := by
    by_contra! hv
    nlinarith [mul_nonneg hc hA,mul_pos (sub_pos.mpr hv) (show 0 < v-5/4*C by linarith)]
  linarith

theorem p4Q2PZ37BMH_band (x b d : ℝ) (hx : 0 ≤ x) (cap : x ≤ 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (cut : d < 1 → b ≤ x) :
    b*(1-x-d) ≤ x-x^2 := by
  by_cases h : d < 1
  · nlinarith [mul_nonneg hb hd,mul_nonneg (sub_nonneg.mpr (cut h)) (sub_nonneg.mpr cap)]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hb (show 1-x-d ≤ 0 by linarith)]

theorem p4Q2PZ37BMH_gram {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (x d : X → ℝ) (b : ℝ) (hb : 0 < b)
    (hx : ∀ z, 0 ≤ x z) (cap : ∀ z, x z ≤ 1) (hd : ∀ z, 0 ≤ d z)
    (cut : ∀ z, d z < 1 → b ≤ x z) (ix : Integrable x μ)
    (iq : Integrable (fun z => x z^2) μ) (idc : Integrable d μ)
    (loss : (∫ z, d z ∂μ) ≤ 1/2) (pred : 31*(∫ z, x z ∂μ) ≤ 1) :
    29/62*b ≤ (∫ z, x z ∂μ)-(∫ z, x z^2 ∂μ) := by
  have one : Integrable (fun _ : X => (1:ℝ)) μ := integrable_const _
  have h := integral_mono (((one.sub ix).sub idc).const_mul b) (ix.sub iq)
    (fun z => p4Q2PZ37BMH_band (x z) b (d z) (hx z) (cap z) hb.le (hd z) (cut z))
  change (∫ z, b*(1-x z-d z) ∂μ) ≤ ∫ z, x z-x z^2 ∂μ at h
  have i1 : (∫ _ : X, (1:ℝ) ∂μ) = 1 := by simp
  have i2 : Integrable (fun z => 1-x z) μ := one.sub ix
  rw [integral_const_mul,integral_sub i2 idc,integral_sub one ix,
    integral_sub ix iq,i1] at h
  linarith [mul_le_mul_of_nonneg_left loss hb.le,mul_le_mul_of_nonneg_left pred hb.le]

theorem p4Q2PZ37BMH_limit (G H : ℕ → ℝ) (g h m b : ℝ)
    (hg : Tendsto G atTop (𝓝 g)) (hh : Tendsto H atTop (𝓝 h))
    (hm : 0 < m) (hb : 0 < b) (lower : ∀ n, 29/62*b ≤ G n)
    (coerc : ∀ n, m*G n ≤ H n) :
    0 < g ∧ m*(29/62*b) ≤ h ∧ 0 < h := by
  have u := ge_of_tendsto hg (Eventually.of_forall lower)
  have v : m*g ≤ h := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := m)).mul hg) hh (Eventually.of_forall coerc)
  have w := (mul_le_mul_of_nonneg_left u hm.le).trans v
  exact ⟨lt_of_lt_of_le (by positivity) u,w,lt_of_lt_of_le (by positivity) w⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_reach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_front
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_steps
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_field
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_absolute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMH_limit
