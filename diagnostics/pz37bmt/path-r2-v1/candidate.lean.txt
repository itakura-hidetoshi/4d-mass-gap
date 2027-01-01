import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonPhysicalClockV1_PZ37BMS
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

theorem p4Q2PZ37BMT_haar {ι G : Type} [Fintype ι] [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (c : ι → G) (f g A : (ι → G) → ℝ)
    (odd : ∀ x, f (c*x) = -f x) (even : ∀ x, g (c*x) = g x)
    (face : ∀ x, A (c*x) = A x) :
    (∫ x, f x*(g x*Real.exp (A x)) ∂Measure.pi (fun _ : ι => μ)) = 0 := by
  have h : MeasurePreserving (MeasurableEquiv.mulLeft c)
      (Measure.pi (fun _ : ι => μ)) (Measure.pi (fun _ : ι => μ)) :=
    measurePreserving_pi (fun _ : ι => μ) (fun _ : ι => μ)
      (f := fun i x => c i * x) (fun i => measurePreserving_mul_left μ (c i))
  exact p4Q2PZ37BMS_haar _ _ h f g A odd even face

theorem p4Q2PZ37BMT_face {G : Type} [Group G] (c x y z w : G) (F : G → ℝ)
    (comm : ∀ u, u*c = c*u) (two : c*c = 1) :
    F ((c*x)*y*(c*z)*w) = F (x*y*z*w) := by
  rw [mul_assoc c x y,p4Q2PZ37BMQ_charge c (x*y) z comm two]

theorem p4Q2PZ37BMT_window {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (x : ℕ → E) («λ₀» : ℝ) (m : ℕ)
    (step : ∀ i, T (x i) = «λ₀» • x (i+1)) :
    T (∑ i ∈ Finset.range m, x i) - «λ₀» • (∑ i ∈ Finset.range m, x i) =
      «λ₀» • (x m - x 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,map_add,step,smul_add]
    rw [show T (∑ i ∈ Finset.range m, x i) =
      «λ₀» • (x m - x 0) + «λ₀» • (∑ i ∈ Finset.range m, x i) from sub_eq_iff_eq_add.mp ih]
    simp only [smul_sub]
    abel

theorem p4Q2PZ37BMT_band (a D E b N L : ℝ) (ha : 0 < a) (hn : 0 < N)
    (edge : 256*L ≤ a^2*N)
    (id : (E-2*(1-a/2)*D+(1-a/2)^2)*N = L) (var : D^2 ≤ E)
    (obs : a^2*b = a*(1+1/4)*(1-D)-(1-2*D+E)-(1/4)*a^2) :
    1/10 < b ∧ 1-9*a/16 ≤ D := by
  apply p4Q2PZ37BMS_moments a D E b _ ha rfl _ var obs
  apply le_of_mul_le_mul_right _ hn
  linarith

theorem p4Q2PZ37BMT_speedFloor (D W w : ℝ) (n : ℕ) (hd : 0 < D)
    (floorW : w ≤ W) (room : W ≤ 1/30)
    (cap : (D^n)^2 * (1+(1/30-W)) ≤ 1/30-W) :
    0 < 1/30-w ∧ Real.log (1+1/(1/30-w)) ≤ 2*(n:ℝ)*(-Real.log D) := by
  have z : 0 < (D^n)^2 := by positivity
  have h : (D^n)^2 ≤ 1 := by
    by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr bad.le) (sub_nonneg.mpr room)]
  have p : 0 < 1/30-w := by nlinarith [mul_nonneg z.le (sub_nonneg.mpr room)]
  have a : (1+1/(1/30-w))*(D^n)^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ p
    rw [mul_right_comm,add_mul,div_mul_cancel₀ _ p.ne']
    linarith [mul_nonneg (sub_nonneg.mpr floorW) (sub_nonneg.mpr h)]
  have l := Real.log_le_log (by positivity) a
  rw [Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at l
  norm_num at l
  refine ⟨p,?_⟩
  rw [one_div]
  linarith

theorem p4Q2PZ37BMT_growth (a x : ℝ) (n : ℕ) (ha : a ≤ 1)
    (time : (n:ℝ)*a = 4) (scale : x*(1-a/2)^(2*n) = 1) :
    53 ≤ x := by
  have h : 53 ≤ Real.exp 4 := by
    have b : (101/100:ℝ) ≤ Real.exp (1/100) := by
      linarith [Real.add_one_le_exp (1/100)]
    have c := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 101/100) b 400
    rw [← Real.exp_nat_mul] at c
    norm_num at c
    apply le_trans _ c
    rw [show (400:ℕ) = (10*10)*4 by norm_num,pow_mul,pow_mul]
    have d : (11046/10000:ℝ) ≤ (101/100:ℝ)^10 := by norm_num
    have e : (27/10:ℝ) ≤ ((101/100:ℝ)^10)^10 :=
      le_trans (by norm_num : (27/10:ℝ) ≤ (11046/10000:ℝ)^10)
        (pow_le_pow_left₀ (by norm_num) d 10)
    exact le_trans (by norm_num : (53:ℝ) ≤ (27/10:ℝ)^4)
      (pow_le_pow_left₀ (by norm_num) e 4)
  have p : 0 < 1-a/2 := by linarith
  have b : 1-a/2 ≤ Real.exp (-a/2) := by linarith [Real.add_one_le_exp (-a/2)]
  have c := pow_le_pow_left₀ p.le b (2*n)
  rw [← Real.exp_nat_mul,show ((2*n:ℕ):ℝ)*(-a/2) = -4 by push_cast; linarith,
    Real.exp_neg] at c
  apply le_of_mul_le_mul_right _ (pow_pos p (2*n))
  rw [scale]
  calc
    _ ≤ Real.exp 4 * (1-a/2)^(2*n) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ Real.exp 4 * (Real.exp 4)⁻¹ := mul_le_mul_of_nonneg_left c (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

theorem p4Q2PZ37BMT_room (a : ℝ) (x d e : ℕ → ℝ) (n : ℕ)
    (ha : a ≤ 1) (time : (n:ℝ)*a = 4) (base : x 0 = 1)
    (scale : x n*(1-a/2)^(2*n) = 1)
    (dec : ∀ i < n, x (i+1)-x i = d i+e i)
    (loss : (∑ i ∈ Finset.range n, e i) ≤ 3) :
    49 ≤ ∑ i ∈ Finset.range n, d i := by
  have h := p4Q2PZ37BMQ_sum x n
  have b : (∑ i ∈ Finset.range n, (x (i+1)-x i)) =
      ∑ i ∈ Finset.range n, (d i+e i) :=
    Finset.sum_congr rfl (fun i hi => dec i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib] at b
  linarith [p4Q2PZ37BMT_growth a (x n) n ha time scale]

theorem p4Q2PZ37BMT_schedule (d : ℕ → ℝ) (n : ℕ) (R : ℝ)
    (pos : ∀ i < n, 0 ≤ d i) (hR : 0 < R) (total : (∑ i ∈ Finset.range n, d i) = R) :
    ∃ α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧
    (∀ i < n, α i-α (i+1) = d i/R) ∧ (∀ i < n, |α (i+1)| ≤ 1) := by
  refine ⟨fun j => 1-(∑ i ∈ Finset.range j, d i)/R, by simp, ?_, ?_, ?_⟩
  · dsimp only
    rw [total,div_self hR.ne',sub_self]
  · intro i _
    dsimp only
    rw [Finset.sum_range_succ,add_div]
    ring
  · intro i hi
    have h : (∑ j ∈ Finset.range (i+1), d j) ≤ R := by
      rw [← total]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
        (fun j hj _ => pos j (Finset.mem_range.mp hj))
    have l : 0 ≤ ∑ j ∈ Finset.range (i+1), d j :=
      Finset.sum_nonneg (fun j hj => pos j (by have := Finset.mem_range.mp hj; omega))
    rw [abs_le]
    constructor <;> linarith [(div_le_one hR).mpr h,div_nonneg l hR.le]

theorem p4Q2PZ37BMT_trial (S d B : ℕ → ℝ) (n : ℕ) (a R : ℝ)
    (ha : 0 ≤ a) (time : (n:ℝ)*a ≤ 4) (room : 49 ≤ R)
    (pos : ∀ i < n, 0 ≤ d i) (total : (∑ i ∈ Finset.range n, d i) = R)
    (unit : ∀ i < n, S i*d i = 1) (vel : ∀ i < n, B i ≤ a/400) :
    ∃ α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧
      (∑ i ∈ Finset.range n, S i*(α i-α (i+1))^2) = 1/R ∧
      (∑ i ∈ Finset.range n, B i*(α (i+1))^2) ≤ 1/100 := by
  have hR : 0 < R := by linarith
  obtain ⟨α,h0,hn,hs,hb⟩ := p4Q2PZ37BMT_schedule d n R pos hR total
  exact ⟨α,h0,hn,p4Q2PZ37BMS_resistance S d α R n hR total unit hs,
    p4Q2PZ37BMS_fee (fun i => B i*(α (i+1))^2) α a n ha time hb
      (fun i hi => mul_le_mul_of_nonneg_right (vel i hi) (sq_nonneg _))⟩

theorem p4Q2PZ37BMT_joint (S d B : ℕ → ℝ) (n : ℕ) (a R D C ε : ℝ)
    (I A v T : (ℕ → ℝ) → ℝ)
    (ha : 0 ≤ a) (time : (n:ℝ)*a ≤ 4) (room : 49 ≤ R)
    (pos : ∀ i < n, 0 ≤ d i) (total : (∑ i ∈ Finset.range n, d i) = R)
    (unit : ∀ i < n, S i*d i = 1) (vel : ∀ i < n, B i ≤ a/400)
    (fee : ∀ i, 0 ≤ B i)
    (bridge : ∀ α : ℕ → ℝ, α 0 = 1 → α n = 0 →
      I α ≤ (∑ i ∈ Finset.range n, S i*(α i-α (i+1))^2) ∧
      A α ≤ 2*D*C+ε ∧ v α ≤ C ∧ T α ≤ 16*A α+9*(5/4*v α)) :
    ∃ α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧ 5*(1/20:ℝ)*(n:ℝ)*a ≤ 1 ∧
      I α + (∑ i ∈ Finset.range n, B i*(α (i+1))^2) ≤ 1/30 ∧
      I α ≤ 1/30 ∧ T α ≤ 32*D*C+16*ε+45/4*C := by
  obtain ⟨α,h0,hn,hs,hb⟩ := p4Q2PZ37BMT_trial S d B n a R ha time room pos total unit vel
  obtain ⟨hi,hA,hv,ht⟩ := bridge α h0 hn
  exact ⟨α,h0,hn,p4Q2PZ37BMS_joint (fun i => S i*(α i-α (i+1))^2)
    (fun i => B i*(α (i+1))^2) n (I α) (A α) (v α) (T α) D C ε a R time room hs hb hi
    (fun i => mul_nonneg (fee i) (sq_nonneg _)) hA hv ht⟩

theorem p4Q2PZ37BMT_bellman {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (H B K : ℕ → E →ₗ[ℝ] E) (q : ℕ → E → ℝ)
    (V : ℕ → E → ℝ) (L : ℕ → E → E → ℝ) (P : ℕ → E → E)
    (symm : ∀ i x y, ⟪H i x,y⟫_ℝ = ⟪H i y,x⟫_ℝ)
    (coer : ∀ i x, ‖x‖^2 ≤ ⟪H i x,x⟫_ℝ) (law : ∀ i z, H i (K i z) = -B i z)
    (value : ∀ i z, V i z = q i z + ⟪B i z,K i z⟫_ℝ)
    (cost : ∀ i z w, L i z w + V (i+1) (P i w) =
      q i z + 2*⟪B i z,w⟫_ℝ + ⟪H i w,w⟫_ℝ)
    (x w : ℕ → E) (path : ∀ i, x (i+1) = P i (w i)) (n : ℕ) :
    V 0 (x 0) + (∑ i ∈ Finset.range n, ‖w i-K i (x i)‖^2) ≤
    (∑ i ∈ Finset.range n, L i (x i) (w i)) + V n (x n) := by
  have h (i : ℕ) : ‖w i-K i (x i)‖^2 ≤ L i (x i) (w i) +
      (V (i+1) (x (i+1))-V i (x i)) := by
    have b := p4Q2PZ37BMS_minimum (H i) (B i) (K i) (q i) (symm i) (coer i) (law i) (x i) (w i)
    rw [← value,← cost,← path] at b
    linarith
  have b := Finset.sum_le_sum (s := Finset.range n) (fun i _ => h i)
  rw [Finset.sum_add_distrib] at b
  have t := p4Q2PZ37BMQ_sum (fun i => V i (x i)) n
  linarith

theorem p4Q2PZ37BMT_optimal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H B K : E →ₗ[ℝ] E) (z : E) (q : ℝ) (law : H (K z) = -B z) :
    q + 2*⟪B z,K z⟫_ℝ + ⟪H (K z),K z⟫_ℝ = q + ⟪B z,K z⟫_ℝ := by
  rw [law,inner_neg_left]
  ring

theorem p4Q2PZ37BMT_error (u x y e : ℕ → ℝ) (D C ε : ℝ) (n : ℕ)
    (point : ∀ i < n, |u i| ≤ 2*x i*y i + |e i|)
    (dx : (∑ i ∈ Finset.range n, (x i)^2) ≤ D^2)
    (dy : (∑ i ∈ Finset.range n, (y i)^2) ≤ C^2)
    (err : (∑ i ∈ Finset.range n, |e i|) ≤ ε) :
    (∑ i ∈ Finset.range n, |u i|) ≤ D^2+C^2+ε := by
  have h := Finset.sum_le_sum (s := Finset.range n)
    (fun i hi => show |u i| ≤ (x i)^2+(y i)^2+|e i| by
      linarith [point i (Finset.mem_range.mp hi),sq_nonneg (x i-y i)])
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  linarith

theorem p4Q2PZ37BMT_coercive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → ℕ → E) (m L γ Q : ℝ) (A : ℕ → ℝ) (hm : 0 < m) (hg : 0 < γ)
    (orth : ∀ n, ∀ i < 4, ∀ j < i, ⟪x n j,x n i⟫_ℝ = 0)
    (iso : ∀ n, ∀ i < 4, ‖x n i‖ = ‖x n 0‖)
    (seed : ∀ n, m ≤ ‖x n 0‖^2)
    (lim : Tendsto (fun n => ‖∑ i ∈ Finset.range 4, x n i‖^2) atTop (𝓝 L))
    (bound : ∀ n, γ*‖∑ i ∈ Finset.range 4, x n i‖^2 ≤ A n)
    (energy : Tendsto A atTop (𝓝 Q)) : 0 < L ∧ γ*L ≤ Q ∧ 0 < Q := by
  have p := p4Q2PZ37BMS_axes x m L hm orth iso seed lim
  have h : γ*L ≤ Q := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul lim)
    energy (Eventually.of_forall bound)
  exact ⟨p,h,(mul_pos hg p).trans_le h⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_speedFloor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_growth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_room
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_schedule
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_bellman
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_optimal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMT_coercive
