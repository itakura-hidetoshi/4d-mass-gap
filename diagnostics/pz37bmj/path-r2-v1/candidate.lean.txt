import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAdaptiveTransportV1_PZ37BMI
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

theorem p4Q2PZ37BMJ_center {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s d u : E) (hs : ⟪s,u⟫_ℝ = 0) (hd : ⟪d,u⟫_ℝ = 0) :
    ⟪s+d,u⟫_ℝ = 0 := by
  rw [inner_add_left,hs,hd,add_zero]

theorem p4Q2PZ37BMJ_count (J S : ℕ → ℝ) (m δ : ℝ) (n : ℕ)
    (step : ∀ i, J i ≤ m*(S i-S (i+1)))
    (floorJ : ∀ i < n, δ ≤ J i)
    (time : m*(S 0-1/30) ≤ n*δ) (pos : 0 < m) : S n ≤ 1/30 := by
  have h := p4Q2PZ37BMI_sweeps J S m n step
  have v : (n:ℝ)*δ ≤ ∑ i ∈ Finset.range n, J i := by
    have u := Finset.sum_le_sum (s := Finset.range n) (f := fun _ => δ) (g := J)
      (fun i hi => floorJ i (Finset.mem_range.mp hi))
    simpa using u
  apply le_of_mul_le_mul_left _ pos
  linarith

theorem p4Q2PZ37BMJ_dual {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (s r d : E) (g w : U) (adj : ⟪r,d⟫_ℝ = ⟪g,w⟫_ℝ) :
    ‖s-d‖^2+‖w‖^2-(2*⟪s,r⟫_ℝ-‖r‖^2-‖g‖^2) =
      ‖s-d-r‖^2+‖w-g‖^2 := by
  rw [norm_sub_sq_real (s-d) r,norm_sub_sq_real w g,inner_sub_left,
    real_inner_comm r d,real_inner_comm g w,adj]
  ring

theorem p4Q2PZ37BMJ_enclose {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (s r d b : E) (g w : U) (p : ℝ)
    (adj : ⟪r,d⟫_ℝ = ⟪g,w⟫_ℝ) (self : ⟪r,b⟫_ℝ = ⟪g,g⟫_ℝ)
    (value : p = ‖s-d‖^2+‖w‖^2) (test : p ≤ ‖s-b‖^2+‖g‖^2) :
    2*⟪s,r⟫_ℝ-‖r‖^2-‖g‖^2 ≤ p ∧
    p ≤ 2*⟪s,r⟫_ℝ-‖r‖^2-‖g‖^2+‖s-b-r‖^2 := by
  have h := p4Q2PZ37BMJ_dual s r d g w adj
  have e := p4Q2PZ37BMJ_dual s r b g g self
  rw [sub_self,norm_zero] at e
  constructor
  · linarith [sq_nonneg ‖s-d-r‖,sq_nonneg ‖w-g‖]
  · linarith

theorem p4Q2PZ37BMJ_solver {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hb : IsCoercive B)
    (D : U →ₗ[ℝ] E) (G : E →ₗ[ℝ] U)
    (adj : ∀ x w, ⟪G x,w⟫_ℝ = ⟪x,D w⟫_ℝ)
    (rep : ∀ x y, B x y = ⟪x+D (G x),y⟫_ℝ) :
    ∃ R : E →ₗ[ℝ] E, ∀ s r : E,
      2*⟪s,r⟫_ℝ-‖r‖^2-‖G r‖^2 ≤ ⟪R s,s⟫_ℝ ∧
      ⟪R s,s⟫_ℝ ≤ 2*⟪s,r⟫_ℝ-‖r‖^2-‖G r‖^2+‖s-D (G r)-r‖^2 := by
  obtain ⟨R,h⟩ := p4Q2PZ37BMD_resolve B hb D G adj rep
  refine ⟨R,?_⟩
  intro s r
  obtain ⟨eq,val,low⟩ := h s
  refine p4Q2PZ37BMJ_enclose s r (D (G (R s))) (D (G r)) (G r) (G (R s))
    _ (adj r _).symm (adj r _).symm ?_ (low (G r))
  have u : s-D (G (R s)) = R s := sub_eq_iff_eq_add.mpr eq.symm
  rw [u,val]

theorem p4Q2PZ37BMJ_residual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (P W err : ℕ → ℝ) (n : ℕ)
    (start : x 0 = 0) (step : ∀ i, x (i+1) = x i+z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0)
    (bound : ∀ i, ‖z i‖^2+W i+P (i+1) ≤ P i+err i) :
    ‖x n‖^2+(∑ i ∈ Finset.range n, W i)+P n ≤ P 0+∑ i ∈ Finset.range n, err i := by
  have h := p4Q2PZ37BMI_energy x z P (fun i => W i-err i) start step orth
    (fun i => by linarith only [bound i]) n
  rw [Finset.sum_sub_distrib] at h
  linarith

theorem p4Q2PZ37BMJ_mixed (H A B R K : ℝ)
    (idn : B = H+2*A+R) (signed : -K ≤ R) :
    H+2*A ≤ B+K := by
  linarith

theorem p4Q2PZ37BMJ_reverse {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (g : E) (sym : ∀ x y, ⟪x,B y⟫_ℝ = ⟪B x,y⟫_ℝ) :
    ⟪g+B g,B (g+B g)⟫_ℝ ≤ ‖g+B g‖^2 ↔
      ‖B g‖^2+⟪B g,B (B g)⟫_ℝ ≤ ‖g‖^2+⟪g,B g⟫_ℝ := by
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,sym g (B g),
    norm_add_sq_real]
  simp only [real_inner_self_eq_norm_sq]
  constructor <;> intro h <;> linarith

theorem p4Q2PZ37BMJ_response {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g y : E) (pos : 0 ≤ ⟪g,y⟫_ℝ) (small : ‖y‖^2 ≤ ‖g‖^2) :
    ‖g‖^2 ≤ ‖g+y‖^2 ∧ ‖g+y‖^2 ≤ 2*⟪g,g+y⟫_ℝ := by
  rw [norm_add_sq_real,inner_add_right,real_inner_self_eq_norm_sq]
  constructor <;> linarith [sq_nonneg ‖y‖]

theorem p4Q2PZ37BMJ_weak {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (s v : E) (z w : U) (energy : ⟪s,v⟫_ℝ = ‖z‖^2)
    (test : ⟪s,v⟫_ℝ = ⟪w,z⟫_ℝ) :
    ‖w‖^2 = ‖z‖^2+‖w-z‖^2 := by
  rw [norm_sub_sq_real,← test,energy]
  ring

theorem p4Q2PZ37BMJ_accel (H L R D Z U F : ℝ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hv : U ≤ R^2) (hh : F ≤ D^2) (prod : Z^2 ≤ U*F)
    (hu : 0 ≤ U) :
    H*U+L*Z ≤ H*R^2+L*(R*D) := by
  have h : Z^2 ≤ (R*D)^2 := by
    rw [mul_pow]
    exact prod.trans ((mul_le_mul_of_nonneg_left hh hu).trans
      (mul_le_mul_of_nonneg_right hv (sq_nonneg D)))
  have z : Z ≤ R*D := by nlinarith [mul_nonneg hR hD]
  exact add_le_add (mul_le_mul_of_nonneg_left hv hH) (mul_le_mul_of_nonneg_left z hL)

theorem p4Q2PZ37BMJ_cost (A v K H L R D d : ℝ) (hd : 0 < d)
    (acc : d*A ≤ H*R^2+L*(R*D)) (vel : d*v ≤ L*R)
    (cost : K ≤ 16*A+9*(5/4*v)) :
    K ≤ (16*(H*R^2+L*(R*D))+45/4*L*R)/d := by
  rw [le_div_iff₀ hd]
  linarith only [acc,vel,mul_le_mul_of_nonneg_left cost hd.le]

theorem p4Q2PZ37BMJ_trial {E U : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (x z : ℕ → E) (P W err : ℕ → ℝ) (n : ℕ) (r : E) (g w : U) (t : ℝ)
    (start : x 0 = 0) (step : ∀ i, x (i+1) = x i+z i)
    (orth : ∀ i, ⟪x i,z i⟫_ℝ = 0)
    (bound : ∀ i, ‖z i‖^2+W i+P (i+1) ≤ P i+err i)
    (endP : 0 ≤ P n) (small : 30*(P 0+∑ i ∈ Finset.range n, err i) ≤ 1)
    (ht : 0 < t) (price : ‖w‖^2 ≤ t*(∑ i ∈ Finset.range n, W i))
    (weak : ⟪x n,r⟫_ℝ+⟪w,g⟫_ℝ = ‖r‖^2+t*‖g‖^2) :
    30*‖r‖^2 ≤ 1 ∧ 30*‖t • g‖^2 ≤ t := by
  have h := p4Q2PZ37BMJ_residual x z P W err n start step orth bound
  apply p4Q2PZ37BMH_trial r (x n) g w t ht weak
  linarith only [price,mul_le_mul_of_nonneg_left h ht.le,mul_nonneg ht.le endP,
    mul_le_mul_of_nonneg_left small ht.le]

theorem p4Q2PZ37BMJ_gain {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (C : ℝ) (pos : 0 < ‖v‖^2+C) (t : ℝ) :
    ‖u+t • v‖^2+C*t^2 =
      ‖u‖^2-⟪u,v⟫_ℝ^2/(‖v‖^2+C)+(‖v‖^2+C)*(t+⟪u,v⟫_ℝ/(‖v‖^2+C))^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp [pos.ne']
  ring

theorem p4Q2PZ37BMJ_reflect {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (P : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (half : v = P u) (short : ‖P v‖ ≤ ‖v‖) (g : ℝ)
    (lower : g ≤ ‖u‖^2-‖v‖^2) :
    g ≤ ⟪u,u-P (P u)⟫_ℝ ∧ ‖u-P (P u)‖^2 ≤ ‖u‖^2-‖v‖^2 := by
  refine ⟨p4Q2PZ37BMI_reflect u v P sym half g lower,?_⟩
  rw [norm_sub_sq_real,← sym u (P u),real_inner_self_eq_norm_sq,← half]
  linarith [pow_le_pow_left₀ (norm_nonneg _) short 2]

theorem p4Q2PZ37BMJ_common (G H err : ℕ → ℝ) (g h m b : ℝ)
    (hg : Tendsto G atTop (𝓝 g)) (hh : Tendsto H atTop (𝓝 h))
    (he : Tendsto err atTop (𝓝 0)) (hm : 0 < m) (hb : 0 < b)
    (lower : ∀ n, 30/31*b ≤ G n) (coerc : ∀ n, m*G n ≤ H n+err n) :
    0 < g ∧ m*(30/31*b) ≤ h ∧ 0 < h := by
  have t : Tendsto (fun n => H n+err n) atTop (𝓝 h) := by
    simpa only [add_zero] using hh.add he
  exact p4Q2PZ37BMI_limit G (fun n => H n+err n) g h m b hg t hm hb lower coerc

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_enclose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_solver
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_reverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_weak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_accel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMJ_common
