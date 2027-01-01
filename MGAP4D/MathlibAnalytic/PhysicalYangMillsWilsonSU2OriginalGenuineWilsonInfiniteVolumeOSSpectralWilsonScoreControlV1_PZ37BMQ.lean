import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCenterLoopV1_PZ37BMP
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

theorem p4Q2PZ37BMQ_pair {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (τ : X → X) (odd : ∀ x, f (τ x) = -f x)
    (even : ∀ x, g (τ x) = g x)
    (inv : (∫ x, f (τ x)*g (τ x) ∂μ) = ∫ x, f x*g x ∂μ) :
    (∫ x, f x*g x ∂μ) = 0 := by
  exact p4Q2PZ37BMP_center μ (fun x => f x*g x) τ
    (fun x => by change f (τ x)*g (τ x) = -(f x*g x); rw [odd x,even x,neg_mul]) inv

theorem p4Q2PZ37BMQ_charge {G : Type} [Group G] (c x y : G)
    (comm : ∀ z, z*c = c*z) (two : c*c = 1) :
    (c*x)*(c*y) = x*y := by
  have obs : ∀ f : G → ℝ, f ((c*x)*(c*y)) = f (x*y) := by
    intro f
    rw [← mul_assoc, mul_assoc c x c,comm x,← mul_assoc c c x,two,one_mul]
  classical
  by_contra h
  have e := obs (fun z => if z = x*y then (1:ℝ) else 0)
  simp only [if_neg h] at e
  exact zero_ne_one e

theorem p4Q2PZ37BMQ_box (n p β D x y z : ℝ)
    (pos : 0 < β) (strip : β*D ≤ 2*n*p) (box : n*p ≤ β)
    (trace : 1-D/4 ≤ 2*(x+y+z)) :
    1/12 ≤ x ∨ 1/12 ≤ y ∨ 1/12 ≤ z := by
  apply p4Q2PZ37BMP_pick x y z (D/4) _ trace
  apply le_of_mul_le_mul_left _ pos
  linarith

theorem p4Q2PZ37BMQ_window (x y b : ℝ) (small : |x| ≤ 1/16)
    (var : y ≤ 1/128) (id : b = 1/8+x/4-y) :
    1/10 < b := by
  linarith only [(abs_le.mp small).1,var,id]

theorem p4Q2PZ37BMQ_tune (a C D E b : ℝ) (ha : 0 < a) (unit : C = 1)
    (tune : |D-(1-a/2)| ≤ a/16)
    (spread : E-2*(1-a/2)*D+(1-a/2)^2 ≤ a^2/128)
    (obs : a^2*b = a*(1+1/4)*(C-D)-(C-2*D+E)-(1/4)*a^2*C) :
    1/10 < b := by
  apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
  rw [unit] at obs
  linarith only [obs,spread,mul_le_mul_of_nonneg_left (abs_le.mp tune).2 ha.le,
    pow_pos ha 2]

theorem p4Q2PZ37BMQ_residual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s d : E) (l v : ℝ) (hv : 0 < v) (cov : ⟪s,d⟫_ℝ = -l)
    (var : ‖d‖^2 = v) :
    ‖s+(l/v) • d‖^2 = ‖s‖^2-l^2/v := by
  rw [norm_add_sq_real,real_inner_smul_right,cov,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,var]
  field_simp
  ring

theorem p4Q2PZ37BMQ_deficit (S d e : ℝ) (hs : 0 < S) (hd : 0 < d)
    (split : S = 1/d+e) :
    d-S⁻¹ = d^2*e/(1+d*e) := by
  have u : S*d = 1+d*e := by
    rw [split,add_mul,one_div,inv_mul_cancel₀ hd.ne',mul_comm e d]
  rw [← u,eq_div_iff (mul_pos hs hd).ne',sub_mul,← mul_assoc S⁻¹ S d,
    inv_mul_cancel₀ hs.ne',one_mul,u]
  ring

theorem p4Q2PZ37BMQ_sum (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (x (i+1)-x i)) = x n-x 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

theorem p4Q2PZ37BMQ_budget (x S e : ℕ → ℝ) (n : ℕ)
    (base : x 0 = 1)
    (dec : ∀ i < n, x (i+1)-x i-(S i)⁻¹ = e i)
    (room : (∑ i ∈ Finset.range n, e i) ≤ x n-61) :
    60 ≤ ∑ i ∈ Finset.range n, (S i)⁻¹ := by
  have h : (∑ i ∈ Finset.range n, e i) =
      ∑ i ∈ Finset.range n, (x (i+1)-x i-(S i)⁻¹) :=
    Finset.sum_congr rfl (fun i hi => (dec i (Finset.mem_range.mp hi)).symm)
  rw [h,Finset.sum_sub_distrib,p4Q2PZ37BMQ_sum,base] at room
  linarith

theorem p4Q2PZ37BMQ_clock (x S e : ℕ → ℝ) (n : ℕ)
    (base : x 0 = 1)
    (dec : ∀ i < n, x (i+1)-x i-(S i)⁻¹ = e i)
    (pos : ∀ i < n, 0 ≤ e i)
    (info : 60 ≤ ∑ i ∈ Finset.range n, (S i)⁻¹) :
    61 ≤ x n := by
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    show (S i)⁻¹ ≤ x (i+1)-x i from sub_nonneg.mp
      ((dec i (Finset.mem_range.mp hi)).symm ▸ pos i (Finset.mem_range.mp hi)))
  rw [p4Q2PZ37BMQ_sum,base] at h
  linarith

theorem p4Q2PZ37BMQ_bellman (S B h x y : ℝ)
    (hs : 0 < S) (hb : 0 ≤ B) (hh : h*(S+B) = S*B) :
    (S+B)*(S*(x-y)^2+B*y^2-h*x^2) = ((S+B)*y-S*x)^2 := by
  have hp : 0 < S+B := by linarith
  have hu : h = S*B/(S+B) := (eq_div_iff hp.ne').mpr hh
  rw [hu]
  field_simp
  ring

theorem p4Q2PZ37BMQ_split (S B h x y : ℝ)
    (hs : 0 < S) (hb : 0 ≤ B) (hh : h*(S+B) = S*B)
    (opt : (S+B)*y = S*x) :
    S*(x-y)^2+B*y^2 = h*x^2 := by
  have e := p4Q2PZ37BMQ_bellman S B h x y hs hb hh
  rw [opt,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith))

theorem p4Q2PZ37BMQ_potential (H A : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, A i+H (i+1) ≤ H i)
    (terminal : 0 ≤ H n) : (∑ i ∈ Finset.range n, A i) ≤ H 0 := by
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    show A i ≤ -(H (i+1)-H i) from by linarith only [step i (Finset.mem_range.mp hi)])
  rw [Finset.sum_neg_distrib,p4Q2PZ37BMQ_sum] at h
  linarith

theorem p4Q2PZ37BMQ_trial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℕ → E) (α B H : ℕ → ℝ) (n : ℕ)
    (orth : ∀ i < n, ∀ j < i, ⟪s j,s i⟫_ℝ = 0)
    (start : α 0 = 1) (stop : α n = 0)
    (step : ∀ i < n, (α i-α (i+1))^2*‖s i‖^2+
      (B i+H (i+1))*(α (i+1))^2 ≤ H i*(α i)^2) :
    (∑ i ∈ Finset.range n, (α i-α (i+1))) = 1 ∧
    ‖∑ i ∈ Finset.range n, (α i-α (i+1)) • s i‖^2+
      (∑ i ∈ Finset.range n, B i*(α (i+1))^2) ≤ H 0 := by
  constructor
  · have e := p4Q2PZ37BMQ_sum (fun i => -α i) n
    simp only [show ∀ a b : ℝ, -a - -b = b-a from fun a b => by ring] at e
    rw [stop,start] at e
    linarith
  · rw [p4Q2PZ37BMP_orthogonal s (fun i => α i-α (i+1)) n orth,← Finset.sum_add_distrib]
    have h := p4Q2PZ37BMQ_potential (fun i => H i*(α i)^2)
      (fun i => (α i-α (i+1))^2*‖s i‖^2+B i*(α (i+1))^2) n
      (fun i hi => by linarith only [step i hi]) (by simp [stop])
    simpa only [start,one_pow,mul_one] using h

theorem p4Q2PZ37BMQ_transport (U S W : ℕ → ℝ) (n : ℕ)
    (move : ∀ i < n, S i+W i+U (i+1) ≤ U i)
    (pos : 0 ≤ U n) (small : U 0 ≤ 1/30) :
    (∑ i ∈ Finset.range n, S i)+(∑ i ∈ Finset.range n, W i) ≤ 1/30 := by
  rw [← Finset.sum_add_distrib]
  exact (p4Q2PZ37BMQ_potential U (fun i => S i+W i) n move pos).trans small

theorem p4Q2PZ37BMQ_lift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w v : E) (zero : ⟪w,v-w⟫_ℝ = 0) :
    ‖v‖^2 = ‖w‖^2+‖v-w‖^2 := by
  have h := norm_add_sq_real w (v-w)
  rw [zero,show w+(v-w) = v by abel,mul_zero,add_zero] at h
  exact h

theorem p4Q2PZ37BMQ_stein (u v c d k ε : ℝ)
    (id : u = -2*d*c*v+k) (err : |k| ≤ ε) :
    |u| ≤ 2 * |d| * |c| * |v| + ε := by
  rw [id]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact add_le_add le_rfl err

theorem p4Q2PZ37BMQ_joint (I P A v T h D C ε : ℝ)
    (info : I ≤ P) (trial : P ≤ h) (budget : h ≤ 1/30)
    (acc : A ≤ 2*D*C+ε) (speed : v ≤ C)
    (cost : T ≤ 16*A+9*(5/4*v)) :
    I ≤ 1/30 ∧ P ≤ 1/30 ∧ T ≤ 32*D*C+16*ε+45/4*C := by
  exact ⟨info.trans (trial.trans budget),trial.trans budget,by linarith⟩

theorem p4Q2PZ37BMQ_sectors {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (m : ℝ)
    (orth : ∀ i < 4, ∀ j < i, ⟪x j,x i⟫_ℝ = 0)
    (diag : ∀ i < 4, m ≤ ‖x i‖^2) :
    4*m ≤ ‖∑ i ∈ Finset.range 4, x i‖^2 := by
  have h := p4Q2PZ37BMP_orthogonal x (fun _ => 1) 4 orth
  simp only [one_smul,one_pow,one_mul] at h
  rw [h]
  have j := Finset.sum_le_sum (s := Finset.range 4)
    (fun i hi => diag i (Finset.mem_range.mp hi))
  simpa using j

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_charge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_tune
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_deficit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_clock
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_bellman
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_potential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_stein
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMQ_sectors
