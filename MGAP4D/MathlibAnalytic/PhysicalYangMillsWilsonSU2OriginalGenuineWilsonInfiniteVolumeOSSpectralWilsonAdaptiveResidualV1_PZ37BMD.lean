import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFiniteTransportV1_PZ37BMC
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

theorem p4Q2PZ37BMD_gauge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (sym : ∀ u v, ⟪P u,v⟫_ℝ = ⟪u,P v⟫_ℝ)
    (idem : ∀ u, P (P u) = P u) (s : E) :
    ‖P s‖^2 + ‖s-P s‖^2 = ‖s‖^2 := by
  have e := sym s (P s)
  rw [idem,real_inner_self_eq_norm_sq] at e
  rw [norm_sub_sq_real,← e]
  ring

theorem p4Q2PZ37BMD_sphere {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v y : E) (unit : ‖y‖ = 1) :
    ‖v-⟪v,y⟫_ℝ • y‖^2 + ⟪v,y⟫_ℝ^2 = ‖v‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,unit,mul_one,sq_abs]
  ring

theorem p4Q2PZ37BMD_poisson {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hb : IsCoercive B)
    (D : U →ₗ[ℝ] E) (G : E →ₗ[ℝ] U)
    (adj : ∀ x w, ⟪G x,w⟫_ℝ = ⟪x,D w⟫_ℝ)
    (rep : ∀ x y, B x y = ⟪D (G x),y⟫_ℝ) :
    ∃ S : E →ₗ[ℝ] U, ∀ f, D (S f) = f ∧
      ∀ w, D w = f → ‖w‖^2 = ‖S f‖^2 + ‖w-S f‖^2 := by
  obtain ⟨T,inv,_⟩ := p4Q2PZ37BMC_solver B hb (D.comp G) rep
  refine ⟨G.comp T,?_⟩
  intro f
  have h : D (G (T f)) = f := inv f
  refine ⟨h,?_⟩
  intro w hw
  change ‖w‖^2 = ‖G (T f)‖^2 + ‖w-G (T f)‖^2
  have e := adj (T f) (G (T f))
  rw [h,real_inner_self_eq_norm_sq] at e
  have sw : ⟪w,G (T f)⟫_ℝ = ⟪G (T f),w⟫_ℝ := real_inner_comm _ _
  rw [norm_sub_sq_real,sw,adj,hw,← e]
  ring

theorem p4Q2PZ37BMD_gap {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : U →ₗ[ℝ] E) (G : E →ₗ[ℝ] U)
    (adj : ∀ x w, ⟪G x,w⟫_ℝ = ⟪x,D w⟫_ℝ)
    (b r : E) (hr : r + D (G r) = b) (w : U) :
    ‖b-D w‖^2 + ‖w‖^2 = ⟪r,b⟫_ℝ + ‖w-G r‖^2 + ‖D (w-G r)‖^2 := by
  have e : b-D w = r-D (w-G r) := by rw [← hr,map_sub]; abel
  have h := adj r (G r)
  rw [real_inner_self_eq_norm_sq] at h
  have sw : ⟪w,G r⟫_ℝ = ⟪G r,w⟫_ℝ := real_inner_comm _ _
  rw [e,norm_sub_sq_real,← adj,← hr,inner_add_right,real_inner_self_eq_norm_sq,
    ← h,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,sw]
  ring

theorem p4Q2PZ37BMD_resolve {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hb : IsCoercive B)
    (D : U →ₗ[ℝ] E) (G : E →ₗ[ℝ] U)
    (adj : ∀ x w, ⟪G x,w⟫_ℝ = ⟪x,D w⟫_ℝ)
    (rep : ∀ x y, B x y = ⟪x+D (G x),y⟫_ℝ) :
    ∃ R : E →ₗ[ℝ] E, ∀ b, R b + D (G (R b)) = b ∧
      ‖R b‖^2 + ‖G (R b)‖^2 = ⟪R b,b⟫_ℝ ∧
      ∀ w, ⟪R b,b⟫_ℝ ≤ ‖b-D w‖^2 + ‖w‖^2 := by
  obtain ⟨R,inv,_⟩ := p4Q2PZ37BMC_solver B hb (LinearMap.id + D.comp G) rep
  refine ⟨R,?_⟩
  intro b
  have h : R b + D (G (R b)) = b := inv b
  refine ⟨h,?_,?_⟩
  · have t : ⟪R b,R b + D (G (R b))⟫_ℝ = ⟪R b,b⟫_ℝ := congrArg (fun z : E => ⟪R b,z⟫_ℝ) h
    rw [inner_add_right,← adj,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at t
    exact t
  · intro w
    rw [p4Q2PZ37BMD_gap D G adj b (R b) h w]
    linarith [sq_nonneg ‖w-G (R b)‖,sq_nonneg ‖D (w-G (R b))‖]

theorem p4Q2PZ37BMD_discount (F K u q : ℝ) (hf : 0 < F) (hk : 0 ≤ K)
    (trial : ∀ t : ℝ, q ≤ (1-t)^2*F+t^2*K) :
    q ≤ F*K/(F+K) ∧ (1-u)^2*F+u^2*K =
      F*K/(F+K)+(F+K)*(u-F/(F+K))^2 := by
  have eq : ∀ t : ℝ, (1-t)^2*F+t^2*K = F*K/(F+K)+(F+K)*(t-F/(F+K))^2 := by
    intro t
    have hp : 0 < F+K := by linarith
    field_simp
    ring
  refine ⟨?_,eq u⟩
  have h := trial (F/(F+K))
  rw [eq,sub_self] at h
  simpa using h

theorem p4Q2PZ37BMD_backward (J P gap : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, J i + P (i+1) = P i + gap i) :
    (∑ i ∈ Finset.range n, J i) + P n = P 0 + ∑ i ∈ Finset.range n, gap i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith [ih (fun i hi => step i (by omega)),step n (by omega)]

theorem p4Q2PZ37BMD_endpoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (start : x 0 = 0) (step : ∀ i, x (i+1) = x i+z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (P gap : ℕ → ℝ) (n : ℕ)
    (bell : ∀ i < n, ‖z i‖^2 + P (i+1) = P i + gap i)
    (terminal : P n = 0) (h : E) (test : ⟪x n,h⟫_ℝ = ‖h‖^2) :
    ‖h‖^2 + ‖x n-h‖^2 = P 0 + ∑ i ∈ Finset.range n, gap i := by
  have e := p4Q2PZ37BMB_energy x z (fun _ => 1) start (by simpa using step) orth n
  simp only [one_pow,mul_one] at e
  have t := p4Q2PZ37BMD_backward (fun i => ‖z i‖^2) P gap n bell
  rw [terminal,add_zero,← e] at t
  rw [norm_sub_sq_real,test,← t]
  ring

theorem p4Q2PZ37BMD_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (start : x 0 = 0) (step : ∀ i, x (i+1) = x i+z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0) (P gap : ℕ → ℝ) (n : ℕ)
    (bell : ∀ i < n, ‖z i‖^2 + P (i+1) = P i + gap i)
    (terminal : P n = 0) (h : E) (test : ⟪x n,h⟫_ℝ = ‖h‖^2)
    (a k M R : ℝ) (hk : 0 < k)
    (seed : n*a*P 0 ≤ M) (err : n*a*(∑ i ∈ Finset.range n, gap i) ≤ R)
    (hm : 0 < M+R) (width : 30*(M+R) ≤ n*a)
    (rounding : n*a ≤ 30*(M+R)+a) (time : 5*k*(30*(M+R)+a) ≤ 1) :
    30*‖h‖^2 ≤ 1 ∧ 5*k*(n*a) ≤ 1 := by
  have t := p4Q2PZ37BMD_endpoint x z start step orth P gap n bell terminal h test
  have hn : 0 < n*a := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith only [congrArg (fun u : ℝ => n*a*u) t,seed,err,width,
      mul_nonneg hn.le (sq_nonneg ‖x n-h‖)]
  · linarith [mul_le_mul_of_nonneg_left rounding hk.le]

theorem p4Q2PZ37BMD_derivative {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] (r b : E) (w c : U)
    (weak : ‖r‖^2+‖w‖^2 = ⟪r,b⟫_ℝ + ⟪w,c⟫_ℝ) :
    ‖r‖^2+‖w‖^2 ≤ ‖b‖^2+‖c‖^2 := by
  have h := sq_nonneg ‖r-b‖
  have t := sq_nonneg ‖w-c‖
  rw [norm_sub_sq_real] at h t
  linarith

theorem p4Q2PZ37BMD_compare {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (C δ : ℝ) (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C) (close : ‖u-v‖ ≤ δ) :
    |‖u‖^2-‖v‖^2| ≤ 2*C*δ := by
  have fac : ‖u‖^2-‖v‖^2 = (‖u‖-‖v‖)*(‖u‖+‖v‖) := by ring
  rw [fac,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
  have h := (abs_norm_sub_norm_le u v).trans close
  calc
    _ ≤ δ*(2*C) := mul_le_mul h (by linarith) (by positivity) ((abs_nonneg _).trans h)
    _ = _ := by ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_sphere
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_poisson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_resolve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_discount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_backward
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_derivative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMD_compare
