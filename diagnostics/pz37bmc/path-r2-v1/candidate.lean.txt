import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalFisherV1_PZ37BMB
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

theorem p4Q2PZ37BMC_solver {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hb : IsCoercive B)
    (D : E →ₗ[ℝ] E) (rep : ∀ x y, B x y = ⟪D x,y⟫_ℝ) :
    ∃ S : E →ₗ[ℝ] E, (∀ g, D (S g) = g) ∧
      ∀ U : E →ₗ[ℝ] E, (∀ x, D (U x) = U (D x)) → ∀ g, S (U g) = U (S g) := by
  have ex : ∀ g : E, ∃ x, D x = g ∧ ∀ y, D y = g → y = x := by
    intro g
    exact p4Q2PZ37BLZ_lift B hb D rep g
  choose s hs hu using ex
  let S : E →ₗ[ℝ] E :=
    { toFun := s
      map_add' := by
        intro x y
        exact (hu (x+y) (s x+s y) (by rw [map_add,hs,hs])).symm
      map_smul' := by
        intro c x
        change s (c • x) = c • s x
        exact (hu (c • x) (c • s x) (by rw [map_smul,hs])).symm }
  refine ⟨S,hs,?_⟩
  intro U comm g
  exact (hu (U g) (U (s g)) (by rw [comm,hs])).symm

theorem p4Q2PZ37BMC_score {X : Type} [MeasurableSpace X] (μ : Measure X)
    (s h : X → ℝ) (hs : Integrable (fun x => s x^2) μ)
    (hh : Integrable (fun x => h x^2) μ) (hp : Integrable (fun x => s x*h x) μ)
    (test : (∫ x, s x*h x ∂μ) = ∫ x, h x^2 ∂μ) :
    (∫ x, (s x-h x)^2 ∂μ) = (∫ x, s x^2 ∂μ)-(∫ x, h x^2 ∂μ) := by
  have e : (fun x => (s x-h x)^2) = fun x => s x^2-2*(s x*h x)+h x^2 := by
    funext x
    ring
  have hd : Integrable (fun x => s x^2-2*(s x*h x)) μ := hs.sub (hp.const_mul (2:ℝ))
  rw [e,integral_add hd hh,
    integral_sub hs (hp.const_mul (2:ℝ)),integral_const_mul,test]
  ring

theorem p4Q2PZ37BMC_loss {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s h y : E) (test : ⟪s,h⟫_ℝ = ‖h‖^2) (cross : ⟪s,y⟫_ℝ = ⟪h,y⟫_ℝ) :
    2*⟪s,y⟫_ℝ-‖y‖^2 ≤ ‖h‖^2 ∧ ‖h‖^2 ≤ ‖s‖^2 := by
  have t := p4Q2PZ37BMB_projection s h y test cross
  have u := norm_sub_sq_real s h
  rw [test] at u
  constructor <;> linarith [sq_nonneg ‖s-h‖,sq_nonneg ‖h-y‖]

theorem p4Q2PZ37BMC_form {X : Type} (L : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (F : ℕ → X → ℝ) (step : ∀ j, L (F j) = F (j+1)) (m : ℕ) :
    L (∑ j ∈ Finset.range m, F j) + F 0 = (∑ j ∈ Finset.range m, F j) + F m := by
  rw [map_sum]
  simp_rw [step]
  exact (Finset.sum_range_succ' F m).symm.trans (Finset.sum_range_succ F m)

theorem p4Q2PZ37BMC_block {X : Type} (L : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (F : ℕ → X → ℝ) (step : ∀ j, L (F j) = F (j+1)) (m : ℕ)
    (pos : ∀ j x, 0 ≤ F j x) (close : ∀ x, F (m+1) x ≤ F 0 x) :
    ∃ Q : X → ℝ, (∀ x, F 0 x ≤ Q x) ∧ (∀ x, L Q x ≤ Q x) := by
  refine ⟨∑ j ∈ Finset.range (m+1), F j,?_,?_⟩
  · intro x
    rw [Finset.sum_range_succ',Pi.add_apply,Finset.sum_apply]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => pos (j+1) x)
  · intro x
    have h := congrFun (p4Q2PZ37BMC_form L F step (m+1)) x
    simp only [Pi.add_apply] at h
    linarith [close x]

theorem p4Q2PZ37BMC_amortize (J P : ℕ → ℝ) (a M : ℝ) (n : ℕ)
    (step : ∀ i < n, a*J i+P (i+1) ≤ M+P i) :
    a*(∑ i ∈ Finset.range n, J i)+P n ≤ n*M+P 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith [ih (fun i hi => step i (by omega)),step n (by omega)]

theorem p4Q2PZ37BMC_trial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (start : x 0 = 0) (step : ∀ i, x (i+1) = x i+z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (P : ℕ → ℝ) (a M : ℝ) (n : ℕ)
    (ha : 0 < a) (hn : 0 < (n:ℝ))
    (drift : ∀ i < n, a*‖z i‖^2+P (i+1) ≤ M+P i)
    (width : 30*(n*M+P 0-P n) ≤ (n:ℝ)^2*a)
    (h : E) (test : ⟪(1/(n:ℝ)) • x n,h⟫_ℝ = ‖h‖^2) :
    30*‖h‖^2 ≤ 1 := by
  have e := p4Q2PZ37BMB_energy x z (fun _ => 1) start (by simpa using step) orth n
  simp only [one_pow,mul_one] at e
  have t := p4Q2PZ37BMC_amortize (fun i => ‖z i‖^2) P a M n drift
  rw [← e] at t
  have b : 30*‖x n‖^2 ≤ (n:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ ha
    linarith
  have v : 30*‖(1/(n:ℝ)) • x n‖^2 ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow]
    field_simp
    linarith
  have w := sq_nonneg ‖(1/(n:ℝ)) • x n-h‖
  rw [norm_sub_sq_real,test] at w
  linarith

theorem p4Q2PZ37BMC_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z h : ℕ → E) (start : x 0 = 0) (step : ∀ i, x (i+1) = x i+z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (P : ℕ → ℝ) (a M R k : ℝ)
    (ha : 0 < a) (hm : 0 < M) (hr : 0 ≤ R) (hk : 0 < k)
    (drift : ∀ i, a*‖z i‖^2+P (i+1) ≤ M+P i)
    (reserve : ∀ i, P 0-P i ≤ i*R) (time : 5*k*(30*(M+R)+a) ≤ 1)
    (test : ∀ n : ℕ, 0 < (n:ℝ) → ⟪(1/(n:ℝ)) • x n,h n⟫_ℝ = ‖h n‖^2) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ 30*‖h n‖^2 ≤ 1 ∧ 5*k*(n*a) ≤ 1 := by
  obtain ⟨n,w,t⟩ := p4Q2PZ37BMB_window a (M+R) k ha (by linarith) hk time
  have pos : 0 < (n:ℝ) := by
    by_contra hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) ha.le]
  refine ⟨n,pos,p4Q2PZ37BMC_trial x z start step orth P a M n ha pos
    (fun i _ => drift i) ?_ (h n) (test n pos),t⟩
  linarith [reserve n,mul_le_mul_of_nonneg_left w pos.le]

theorem p4Q2PZ37BMC_cost {X : Type} [MeasurableSpace X] (μ : Measure X)
    (h L A W V : X → ℝ) (idn : ∀ x, A x = h x^2-L x)
    (ha : Integrable (fun x => |A x|) μ) (hh : Integrable (fun x => h x^2) μ)
    (hl : Integrable (fun x => |L x|) μ) (hw : Integrable (fun x => W x^2) μ)
    (hv : Integrable (fun x => V x^2) μ) (small : 30*(∫ x, h x^2 ∂μ) ≤ 1)
    (prod : ∀ x, L x = W x*V x) :
    (∫ x, |A x| ∂μ) ≤ ((∫ x, W x^2 ∂μ)+(∫ x, V x^2 ∂μ))/2+1/30 := by
  apply p4Q2PZ37BMB_acceleration μ h L A idn ha hh hl _ small
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,← integral_const_mul,← integral_add hw hv]
  apply integral_mono (hl.const_mul (2:ℝ)) (hw.add hv)
  intro x
  change 2*|L x| ≤ W x^2+V x^2
  rw [prod,abs_mul]
  nlinarith [sq_nonneg (|W x|-|V x|),sq_abs (W x),sq_abs (V x)]

theorem p4Q2PZ37BMC_transfer (G H D : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) (x y m M : ℝ)
    (hg : ∀ j, Tendsto (G j) atTop (𝓝 (g j))) (hh : ∀ j, Tendsto (H j) atTop (𝓝 (h j)))
    (hd : ∀ j, Tendsto (D j) atTop (𝓝 0))
    (hx : Tendsto g atTop (𝓝 x)) (hy : Tendsto h atTop (𝓝 y))
    (hm : 0 < m) (hp : 0 < M) (coerc : ∀ j n, m*G j n ≤ H j n+D j n)
    (lower : ∀ j n, ∃ p K : ℝ, 1/4 ≤ p ∧ 0 < K ∧ K ≤ 28*M ∧ p^2/(2*K) ≤ G j n) :
    m*(1/(896*M)) ≤ y ∧ 0 < y := by
  apply p4Q2PZ37BMB_limit G (fun j n => H j n+D j n) g h x y m M hg _ hx hy hm hp coerc lower
  intro j
  simpa only [add_zero] using (hh j).add (hd j)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_solver
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_score
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_form
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_amortize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMC_transfer
