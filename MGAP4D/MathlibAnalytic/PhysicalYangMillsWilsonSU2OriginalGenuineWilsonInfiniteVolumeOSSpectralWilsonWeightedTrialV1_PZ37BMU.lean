import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResistanceBudgetV1_PZ37BMT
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

theorem p4Q2PZ37BMU_square {G : Type} [Group G] (u v w z c d : G) (F : G → ℝ)
    (hc : ∀ g, g*c = c*g) (hd : ∀ g, g*d = d*g) :
    F ((c*u)*(d*v)*((d*w)*(c*z))⁻¹) = F (u*v*(w*z)⁻¹) := by
  have a : (c*u)*(d*v) = (u*v)*(c*d) := by
    rw [← hc u,← hd v,mul_assoc u c,← mul_assoc c v,← hc v]
    simp only [mul_assoc]
  have b : (d*w)*(c*z) = (w*z)*(c*d) := by
    rw [← hd w,← hc z,mul_assoc w d,← mul_assoc d z,← hd z]
    simp only [mul_assoc,← hd c]
  rw [a,b,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

theorem p4Q2PZ37BMU_slice {G : Type} [Group G] {L : ℕ}
    (x : Fin 4 → ZMod L) (i j : Fin 4) (ij : i ≠ j)
    (U : (Fin 4 → ZMod L) → Fin 4 → G) (c : Fin 4 → ZMod L → G)
    (central : ∀ k t g, g*c k t = c k t*g) (F : G → ℝ) :
    let step := fun k : Fin 4 => Function.update x k (x k+1)
    let V := fun y : Fin 4 → ZMod L => fun k => c k (y k)*U y k
    F (V x i*V (step i) j*(V x j*V (step j) i)⁻¹) =
      F (U x i*U (step i) j*(U x j*U (step j) i)⁻¹) := by
  dsimp only
  rw [Function.update_of_ne ij.symm,Function.update_of_ne ij]
  exact p4Q2PZ37BMU_square _ _ _ _ _ _ F (central i _) (central j _)

theorem p4Q2PZ37BMU_loop {G : Type} [Group G] (F : G → ℝ) (c : G)
    (odd : ∀ x, F (c*x) = -F x) (p q : List G) (g : G)
    (comm : ∀ x, x*c = c*x) :
    F ((p ++ (c*g)::q).prod) = -F ((p ++ g::q).prod) := by
  rw [List.prod_append,List.prod_append,List.prod_cons,List.prod_cons,
    mul_assoc c,← mul_assoc,comm p.prod,mul_assoc,odd]

theorem p4Q2PZ37BMU_filter (A B C : ℝ) (pos : 0 < A) (det : A*C < B^2) :
    ∃ t : ℝ, A*t^2+2*B*t+C < 0 := by
  refine ⟨-B/A,?_⟩
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [mul_zero,show A*(A*(-B/A)^2+2*B*(-B/A)+C) = A*C-B^2 by field_simp; ring]
  linarith

theorem p4Q2PZ37BMU_detect (a A B C : ℝ) (N L D E b : ℝ → ℝ)
    (ha : 0 < a) (pos : 0 < A) (det : A*C < B^2)
    (gram : ∀ t, 256*L t-a^2*N t = A*t^2+2*B*t+C)
    (norm : ∀ t, 0 ≤ L t)
    (id : ∀ t, (E t-2*(1-a/2)*D t+(1-a/2)^2)*N t = L t)
    (var : ∀ t, D t^2 ≤ E t)
    (obs : ∀ t, a^2*b t = a*(1+1/4)*(1-D t)-(1-2*D t+E t)-(1/4)*a^2) :
    ∃ t, 0 < N t ∧ 1/10 < b t ∧ 1-9*a/16 ≤ D t := by
  obtain ⟨t,h⟩ := p4Q2PZ37BMU_filter A B C pos det
  have edge : 256*L t < a^2*N t := by linarith [gram t]
  have hn : 0 < N t := by
    by_contra! bad
    linarith [norm t,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) bad]
  exact ⟨t,hn,p4Q2PZ37BMT_band a (D t) (E t) (b t) (N t) (L t) ha hn edge.le
    (id t) (var t) (obs t)⟩

theorem p4Q2PZ37BMU_time (a k D W w : ℝ) (n : ℕ) (hk : 0 ≤ k)
    (hd : 0 < D) (mean : 1-9*a/16 ≤ D)
    (time : 5*k*(n:ℝ)*a ≤ 1) (floorW : w ≤ W) (room : W ≤ 1/30)
    (cap : (D^n)^2 * (1+(1/30-W)) ≤ 1/30-W) :
    40*k*(1-9*a/16)*Real.log (1+1/(1/30-w)) ≤ 9 := by
  obtain ⟨r,low⟩ := p4Q2PZ37BMT_speedFloor D W w n hd floorW room cap
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at l
  have e := mul_le_mul_of_nonneg_left l hd.le
  rw [mul_sub,mul_inv_cancel₀ hd.ne',mul_one] at e
  have p : 0 ≤ Real.log (1+1/(1/30-w)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have b : D * Real.log (1+1/(1/30-w)) ≤ 2*(n:ℝ)*(9*a/16) := by
    linarith [mul_le_mul_of_nonneg_left low hd.le,
      mul_le_mul_of_nonneg_left (show D * -Real.log D ≤ 9*a/16 by linarith)
        (show 0 ≤ 2*(n:ℝ) by positivity)]
  linarith [mul_le_mul_of_nonneg_left b hk,mul_le_mul_of_nonneg_right mean (mul_nonneg hk p)]

theorem p4Q2PZ37BMU_limit (a : ℕ → ℝ) (k w : ℝ) (hw : w < 1/30)
    (lim : Tendsto a atTop (𝓝 0))
    (bound : ∀ i, 40*k*(1-9*a i/16)*Real.log (1+1/(1/30-w)) ≤ 9) :
    k ≤ 9/(40*Real.log (1+1/(1/30-w))) := by
  let b := Real.log (1+1/(1/30-w))
  have t : Tendsto (fun i => 40*k*(1-9*a i/16)*b) atTop
      (𝓝 (40*k*(1-9*(0:ℝ)/16)*b)) := by
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul lim).div_const 16))).mul tendsto_const_nhds
  have h := le_of_tendsto t (Eventually.of_forall bound)
  have r := sub_pos.mpr hw
  have p : 0 < b := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  change k ≤ 9/(40*b)
  apply (le_div_iff₀ (by positivity : 0 < 40*b)).mpr
  linarith

theorem p4Q2PZ37BMU_normal {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
    (D : E →ₗ[ℝ] F) (G : F →ₗ[ℝ] E) (adj : ∀ y x, ⟪G y,x⟫_ℝ = ⟪y,D x⟫_ℝ) (s : F) :
    ∃ w : E, w + G (s + D w) = 0 ∧ ∀ v : E,
      ‖s+D w‖^2+‖w‖^2+‖v-w‖^2 ≤ ‖s+D v‖^2+‖v‖^2 := by
  let H : E →ₗ[ℝ] E := LinearMap.id + G.comp D
  have h (x y : E) : ⟪H x,y⟫_ℝ = ⟪x,y⟫_ℝ+⟪D x,D y⟫_ℝ := by
    change ⟪x+G (D x),y⟫_ℝ = _
    rw [inner_add_left,adj]
  have symm (x y : E) : ⟪H x,y⟫_ℝ = ⟪H y,x⟫_ℝ := by
    rw [h,h,real_inner_comm x y,real_inner_comm (D x) (D y)]
  have coer (x : E) : ‖x‖^2 ≤ ⟪H x,x⟫_ℝ := by
    rw [h,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨w,hw,b⟩ := p4Q2PZ37BMR_feedback H (G s) (‖s‖^2) symm coer
  refine ⟨w,?_,fun v => ?_⟩
  · change w + G (D w) = -G s at hw
    rw [map_add,add_comm (G s),← add_assoc,hw,neg_add_cancel]
  · have c := congrArg (fun u => ⟪u,w⟫_ℝ) hw
    change ⟪H w,w⟫_ℝ = ⟪-G s,w⟫_ℝ at c
    rw [h,inner_neg_left,adj,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at c
    have t := b v
    rw [adj,adj,h,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at t
    rw [norm_add_sq_real,norm_add_sq_real]
    linarith

theorem p4Q2PZ37BMU_pair (δ ρ d e B a : ℝ)
    (p : 0 < δ) (r : 0 ≤ ρ) (b : 0 ≤ B)
    (eff : d*(1+δ*ρ) = δ) (loss : e = δ-d)
    (test : δ^2*ρ+300*B ≤ 3*a/4) :
    0 < d ∧ 0 ≤ e ∧ e ≤ 3*a/4 ∧ B ≤ a/400 := by
  have h : 0 < d := by
    by_contra! bad
    linarith [mul_nonpos_of_nonpos_of_nonneg bad (show 0 ≤ 1+δ*ρ by positivity)]
  have j : 0 ≤ e := by linarith [mul_nonneg h.le (mul_nonneg p.le r)]
  have t : e ≤ δ^2*ρ := by linarith [mul_nonneg (show 0 ≤ δ-d by linarith) (mul_nonneg p.le r)]
  exact ⟨h,j,by linarith,by linarith [mul_nonneg (sq_nonneg δ) r]⟩

theorem p4Q2PZ37BMU_total (δ ρ S α : ℕ → ℝ) (n : ℕ) (R : ℝ)
    (pos : 0 < R) (total : (∑ i ∈ Finset.range n, δ i) = R)
    (unit : ∀ i < n, (S i-ρ i)*δ i = 1)
    (step : ∀ i < n, α i-α (i+1) = δ i/R) :
    (∑ i ∈ Finset.range n, S i*(α i-α (i+1))^2) =
      1/R + (∑ i ∈ Finset.range n, (δ i)^2*ρ i)/R^2 := by
  have h := p4Q2PZ37BMS_resistance (fun i => S i-ρ i) δ α R n pos total unit step
  rw [← h,Finset.sum_div,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [step i (Finset.mem_range.mp hi),div_pow]
  ring

theorem p4Q2PZ37BMU_budget (R J W : ℝ) (room : 52 ≤ R) (pos : 0 ≤ J)
    (bound : J+2704*W ≤ 38) : 1/R+J/R^2+W ≤ 1/30 := by
  have a : 1/R ≤ (1:ℝ)/52 := one_div_le_one_div_of_le (by norm_num) room
  have b : J/R^2 ≤ J/2704 := div_le_div_of_nonneg_left pos (by norm_num)
    (by nlinarith)
  linarith

theorem p4Q2PZ37BMU_trial (δ ρ S B : ℕ → ℝ) (n : ℕ) (a X : ℝ)
    (ha : a ≤ 1) (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (total : (∑ i ∈ Finset.range n, δ i) = X-1)
    (unit : ∀ i < n, (S i-ρ i)*δ i = 1)
    (pos : ∀ i < n, 0 ≤ δ i) (res : ∀ i < n, 0 ≤ ρ i) (fee : ∀ i < n, 0 ≤ B i)
    (test : (∑ i ∈ Finset.range n, ((δ i)^2*ρ i+2704*B i)) ≤ 38) :
    ∃ α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧
      (∑ i ∈ Finset.range n, S i*(α i-α (i+1))^2) +
      (∑ i ∈ Finset.range n, B i*(α (i+1))^2) ≤ 1/30 := by
  have room : 52 ≤ X-1 := by linarith [p4Q2PZ37BMT_growth a X n ha time scale]
  have p : 0 < X-1 := by linarith
  obtain ⟨α,h0,hn,hs,hb⟩ := p4Q2PZ37BMT_schedule δ n (X-1) pos p total
  refine ⟨α,h0,hn,?_⟩
  rw [p4Q2PZ37BMU_total δ ρ S α n (X-1) p total unit hs]
  apply p4Q2PZ37BMU_budget _ _ _ room
  · exact Finset.sum_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (res i (Finset.mem_range.mp hi)))
  · rw [Finset.sum_add_distrib,← Finset.mul_sum] at test
    have h : (∑ i ∈ Finset.range n, B i*(α (i+1))^2) ≤ ∑ i ∈ Finset.range n, B i := by
      apply Finset.sum_le_sum
      intro i hi
      have j := Finset.mem_range.mp hi
      have q := abs_le.mp (hb i j)
      exact mul_le_of_le_one_right (fee i j) (by nlinarith [q.1,q.2])
    linarith

theorem p4Q2PZ37BMU_derivative (u x y e : ℕ → ℝ) (D C ε : ℝ) (n : ℕ)
    (point : ∀ i < n, |u i| ≤ 2*x i*y i + |e i|)
    (dx : (∑ i ∈ Finset.range n, (x i)^2) ≤ D^2)
    (dy : (∑ i ∈ Finset.range n, (y i)^2) ≤ C^2)
    (err : (∑ i ∈ Finset.range n, (e i)^2) ≤ ε^2) (he : 0 ≤ ε) :
    (∑ i ∈ Finset.range n, |u i|) ≤ D^2+C^2+Real.sqrt n*ε := by
  apply p4Q2PZ37BMT_error u x y e D C _ n point dx dy
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1:ℝ)) (fun i => |e i|)
  simp only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at h
  have s : (Real.sqrt n*ε)^2 = (n:ℝ)*ε^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left err (Nat.cast_nonneg (α := ℝ) n),
    show 0 ≤ Real.sqrt n*ε by positivity]

theorem p4Q2PZ37BMU_axes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → ℕ → E) (m L γ Q : ℝ) (A e : ℕ → ℝ) (hm : 0 < m) (hg : 0 < γ)
    (orth : ∀ n, ∀ i < 4, ∀ j < i, ⟪x n j,x n i⟫_ℝ = 0)
    (iso : ∀ n, ∀ i < 4, ‖x n i‖ = ‖x n 0‖)
    (seed : ∀ n, m ≤ ‖x n 0‖^2)
    (lim : Tendsto (fun n => ‖∑ i ∈ Finset.range 4, x n i‖^2) atTop (𝓝 L))
    (bound : ∀ n, γ*‖∑ i ∈ Finset.range 4, x n i‖^2 ≤ A n + e n)
    (energy : Tendsto A atTop (𝓝 Q)) (err : Tendsto e atTop (𝓝 0)) :
    0 < L ∧ γ*L ≤ Q ∧ 0 < Q := by
  exact p4Q2PZ37BMT_coercive x m L γ Q (fun n => A n+e n) hm hg orth iso seed lim bound
    (by simpa only [add_zero] using energy.add err)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_slice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_loop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_filter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_normal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_derivative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMU_axes
