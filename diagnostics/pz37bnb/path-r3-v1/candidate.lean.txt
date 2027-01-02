import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonProjectionVarianceV1_PZ37BNA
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

theorem p4Q2PZ37BNB_rainbow {L : ℕ} (even : 2 ∣ L)
    (x : (ZMod 2 × ZMod 2) → ZMod L) (i j : ZMod 2 × ZMod 2) (ij : i ≠ j) :
    let h := ZMod.castHom even (ZMod 2)
    let T := fun k : ZMod 2 × ZMod 2 => (k.2,k.1+k.2)
    let P := fun y : (ZMod 2 × ZMod 2) → ZMod L => ∑ k, h (y k)
    let B := fun y : (ZMod 2 × ZMod 2) → ZMod L => ∑ k, h (y k) • T k
    let C := fun y k => (k + P y • T k) + B y
    let step := fun k => x + Pi.single k (1:ZMod L)
    [C x i,C x j,C (step j) i,C (step i) j].Nodup := by
  intro h T P B C step
  have hp (k : ZMod 2 × ZMod 2) : P (step k) = P x + 1 := by
    simp [P,step,Pi.single_apply, map_add, Finset.sum_add_distrib, apply_ite h]
  have hb (k : ZMod 2 × ZMod 2) : B (step k) = B x + T k := by
    simp [B,step,Pi.single_apply, map_add, add_smul, Finset.sum_add_distrib, apply_ite h, ite_smul]
  have table : ∀ (p : ZMod 2) (a b : ZMod 2 × ZMod 2), a ≠ b →
      [a + p • T a,b + p • T b,(a + (p+1) • T a) + T b,(b + (p+1) • T b) + T a].Nodup := by
    unfold T
    decide
  have v := (table (P x) i j ij).map (f := fun z => z+B x)
    (by intro a b e; exact add_right_cancel e)
  have sw (a b : ZMod 2 × ZMod 2) :
      C (step b) a = ((a + (P x+1) • T a)+T b)+B x := by
    unfold C
    rw [hp,hb]
    abel
  rw [sw,sw]
  exact v

theorem p4Q2PZ37BNB_minimal {α : Type} [Fintype α] (a b c d : α) (h : [a,b,c,d].Nodup) :
    4 ≤ Fintype.card α := by
  have p := List.toFinset_card_of_nodup h
  have q := Finset.card_le_univ [a,b,c,d].toFinset
  rw [p] at q
  exact q

theorem p4Q2PZ37BNB_expectation {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (hm : m ≤ m₀) :
    let P := fun x : Lp ℝ 2 μ => (condExpL2 (μ := μ) ℝ ℝ hm x).val
    (∀ x, P (P x) = P x) ∧ (∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ) ∧
    (∀ x, ‖x-P x‖^2+‖P x‖^2 = ‖x‖^2) := by
  intro P
  haveI : Fact (m ≤ m₀) := ⟨hm⟩
  have idp (x : Lp ℝ 2 μ) : P (P x) = P x := by
    exact congrArg (fun y : lpMeas ℝ ℝ m 2 μ => y.val)
      (Submodule.orthogonalProjection_mem_subspace_eq_self (condExpL2 (μ := μ) ℝ ℝ hm x))
  have adj (x y : Lp ℝ 2 μ) : ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ :=
    inner_condExpL2_left_eq_right (𝕜 := ℝ) (f := x) (g := y) hm
  refine ⟨idp,adj,?_⟩
  intro x
  have e := adj x (P x)
  rw [idp,real_inner_self_eq_norm_sq] at e
  rw [norm_sub_sq_real]
  linarith

theorem p4Q2PZ37BNB_commute {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P R : E →ₗ[ℝ] E)
    (p : ∀ x, P (P x) = P x) (s : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (t : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (stable : ∀ x, P x = x → P (R x) = R x) (x : E) :
    P (R x) = R (P x) := by
  have h (z : E) : ⟪P (R x),z⟫_ℝ = ⟪R (P x),z⟫_ℝ := by
    calc
      _ = ⟪P x,R (P z)⟫_ℝ := by rw [s,t,s,stable _ (p z)]
      _ = _ := by rw [← t,← s,stable _ (p x)]
  have a := h (P (R x)-R (P x))
  rw [← sub_eq_zero,← inner_sub_left,real_inner_self_eq_norm_sq] at a
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp a))

theorem p4Q2PZ37BNB_four {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Fin 4 → ℕ → E →ₗ[ℝ] E) (S : Fin 4 → Finset ℕ)
    (T : Finset ℕ) (f : ℕ → E) (N : Fin 4 → ℕ → Finset ℕ)
    (sq : ∀ c i x, P c i (P c i x) = P c i x)
    (adj : ∀ c i x y, ⟪P c i x,y⟫_ℝ = ⟪x,P c i y⟫_ℝ)
    (stable : ∀ c i j x, P c i x = x → P c i (P c j x) = P c j x)
    (size : ∀ c t, t ∈ T → (N c t).card ≤ 1)
    (support : ∀ c t, t ∈ T → ∀ i ∈ S c, i ∉ N c t → P c i (f t) = f t) :
    (∑ c : Fin 4, ∑ i ∈ S c, ‖(∑ t ∈ T, f t)-P c i (∑ t ∈ T, f t)‖^2) ≤
      4*‖∑ t ∈ T, f t‖^2 := by
  let Q := fun c i => (LinearMap.id : E →ₗ[ℝ] E) - P c i
  have e (c : Fin 4) (i : ℕ) (x : E) : Q c i x = x-P c i x := rfl
  have a (c : Fin 4) (i : ℕ) (x : E) : Q c i (Q c i x) = Q c i x := by
    simp only [e,map_sub,sq,sub_self,sub_zero]
  have b (c : Fin 4) (i : ℕ) (x y : E) : ⟪Q c i x,y⟫_ℝ = ⟪x,Q c i y⟫_ℝ := by
    rw [e,e,inner_sub_left,inner_sub_right,adj]
  have k (c : Fin 4) (i j : ℕ) (x : E) : Q c i (Q c j x) = Q c j (Q c i x) := by
    simp only [e,map_sub]
    rw [p4Q2PZ37BNB_commute (P c i) (P c j) (sq c i) (adj c i) (adj c j) (stable c i j)]
    abel
  have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
    p4Q2PZ37BNA_split (Q c) (a c) (b c) (k c) (S c) T 1 f (N c) (size c)
      (by intro t ht i hi hn; rw [e,support c t ht i hi hn,sub_self]))
  simpa only [e,Nat.cast_one,one_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h

theorem p4Q2PZ37BNB_pairs (ν : Measure (ℝ × ℝ)) (v : ℝ → ℝ) (k : ℝ)
    (hk : 0 ≤ k)
    (lip : ∀ᵐ p ∂ν, |v (k*p.2)-v (k*p.1)| ≤ k*(p.2-p.1))
    (i : Integrable (fun p => p.2-p.1) ν)
    (j : Integrable (fun p => k*(v (k*p.2)-v (k*p.1))) ν) :
    |∫ p, k*(v (k*p.2)-v (k*p.1)) ∂ν| ≤ k^2*(∫ p, p.2-p.1 ∂ν) := by
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae j.abs (i.const_mul _) ?_)
  filter_upwards [lip] with p h
  rw [abs_mul,abs_of_nonneg hk,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hk

theorem p4Q2PZ37BNB_remainder (k F G D U : ℝ) (p : 0 < G) (f : F ≤ G)
    (e : |D| ≤ k^2*F) (u : |U| ≤ 1) : |D/G*U| ≤ k^2 := by
  rw [abs_mul,abs_div,abs_of_pos p]
  exact (mul_le_of_le_one_right (by positivity) u).trans
    ((div_le_iff₀ p).mpr (e.trans (mul_le_mul_of_nonneg_left f (sq_nonneg _))))

theorem p4Q2PZ37BNB_band {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : E →ₗ[ℝ] E) (sq : ∀ x, P (P x) = P x)
    (adj : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ) (x : E) (a : ℝ)
    (ha : a ≤ 1) :
    a^2/4*‖x‖^2 ≤ ‖P x - (1-a/2) • x‖^2 := by
  have h := adj x (P x)
  rw [sq,real_inner_self_eq_norm_sq] at h
  have p := p4Q2PZ37BNA_pythagoras P sq adj x
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x (P x),norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ‖x-P x‖),
    congrArg (fun z : ℝ => (1-a)*z) p,congrArg (fun z : ℝ => (2-a)*z) h]

theorem p4Q2PZ37BNB_transfer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P T : E →ₗ[ℝ] E) (sq : ∀ x, P (P x) = P x)
    (adj : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ) (x : E) (a : ℝ)
    (ha : a ≤ 1) (unit : ‖x‖ = 1)
    (band : ‖T x - (1-a/2) • x‖ ≤ a/16) :
    7*a/16 ≤ ‖P x-T x‖ := by
  have l := p4Q2PZ37BNB_band P sq adj x a ha
  rw [unit] at l
  have b : a/2 ≤ ‖P x - (1-a/2) • x‖ := by
    nlinarith [norm_nonneg (P x - (1-a/2) • x)]
  have e := norm_add_le (P x-T x) (T x-(1-a/2) • x)
  rw [sub_add_sub_cancel] at e
  linarith

theorem p4Q2PZ37BNB_top (a X : ℝ) (n : ℕ) (p : 0 ≤ a) (h : a ≤ 1/32)
    (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1) : X ≤ 59 := by
  have q : 0 < 1-a/2 := by linarith
  have e : 1 ≤ Real.exp (32/63*a)*(1-a/2) := by
    nlinarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (32/63*a)) q.le,
      mul_nonneg p (sub_nonneg.mpr h)]
  have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) e (2*n)
  rw [one_pow,mul_pow,← Real.exp_nat_mul,show ((2*n:ℕ):ℝ)*(32/63*a) = 256/63 by
    push_cast; linarith] at t
  have b : Real.exp (1/252) ≤ 252/251 := by
    have a' := Real.add_one_le_exp (-(1/252))
    rw [Real.exp_neg] at a'
    have d := mul_le_mul_of_nonneg_right a' (Real.exp_pos (1/252)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at d
    linarith
  have c := pow_le_pow_left₀ (Real.exp_pos _).le b 1024
  rw [← Real.exp_nat_mul, show ((1024:ℕ):ℝ)*(1/252) = 256/63 by norm_num] at c
  have u : Real.exp (256/63) ≤ 59 := by
    apply c.trans
    rw [show (1024:ℕ) = 32*32 by norm_num,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (show (252/251:ℝ)^32 ≤ 11358/10000 by norm_num) 32).trans (by norm_num)
  apply le_of_mul_le_mul_right _ (pow_pos q (2*n))
  rw [scale]
  exact t.trans (mul_le_mul_of_nonneg_right u (pow_pos q _).le)

theorem p4Q2PZ37BNB_budget (x δ m : ℕ → ℝ) (n : ℕ) (a X : ℝ)
    (p : 0 ≤ a) (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (start : x 0 = 1) (last : x n = X)
    (step : ∀ i < n, x i = (1-a/2)^2*x (i+1))
    (diff : ∀ i < n, δ i = x (i+1)-x i)
    (size : 188 ≤ n) (var : ∀ i < n, m i ≤ 1) :
    (∑ i ∈ Finset.range n, (δ i)^2*m i) ≤ 38 := by
  have h : (188:ℝ) ≤ n := by exact_mod_cast size
  have b : a ≤ 4/188 := by linarith [mul_le_mul_of_nonneg_right h p]
  have top := p4Q2PZ37BNB_top a X n p (by linarith) time scale
  have low := p4Q2PZ37BMT_growth a X n (by linarith) time scale
  have e := p4Q2PZ37BNA_mesh x δ n ((1-a/2)^2) X start last step diff
  have t : 1-(1-a/2)^2 ≤ 4/188 := by nlinarith
  have u : X^2-1 ≤ 3480 := by nlinarith
  refine le_trans (Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    mul_le_of_le_one_right (sq_nonneg (δ i)) (var i (Finset.mem_range.mp hi)))) ?_
  apply le_of_mul_le_mul_left _ (show 0 < 1+(1-a/2)^2 by positivity)
  rw [e]
  exact (mul_le_mul t u (by nlinarith) (by norm_num)).trans (by nlinarith)

theorem p4Q2PZ37BNB_fee (C z : ℝ) (hc : 0 < C) (hz : 0 ≤ z) :
    10816*((-(C/(C+2704*z)))^2*z) ≤ C := by
  have p : 0 < C+2704*z := by positivity
  field_simp
  nlinarith [sq_nonneg (C-2704*z),mul_nonneg hc.le (sq_nonneg (C-2704*z))]

theorem p4Q2PZ37BNB_joint (δ m b τ : ℕ → ℝ) (n : ℕ) (a X : ℝ)
    (ha : a ≤ 1) (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (total : (∑ i ∈ Finset.range n, δ i) = X-1)
    (pos : ∀ i < n, 0 < δ i) (hm : ∀ i < n, 0 < m i)
    (ht : ∀ i < n, 0 < τ i) (hb : ∀ i < n, 0 ≤ b i)
    (x Z : ℕ → ℝ) (K : ℝ) (start : x 0 = 1) (last : x n = X)
    (step : ∀ i < n, x i = (1-a/2)^2*x (i+1))
    (diff : ∀ i < n, δ i = x (i+1)-x i) (var : ∀ i < n, m i ≤ 1)
    (pa : 0 ≤ a) (size : 188 ≤ n) (acc : ∀ i < n, |Z i| ≤ K) :
    ∃ t α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧
      (∑ i ∈ Finset.range n, ((δ i)⁻¹+(1+t i)^2*m i)*(α i-α (i+1))^2) +
      (∑ i ∈ Finset.range n, (t i)^2*(b i/τ i)*(α (i+1))^2) ≤ 1/30 ∧
      (∑ i ∈ Finset.range n, (t i)^2*(b i/τ i)) ≤ 38/10816 ∧
      (∑ i ∈ Finset.range n, a * |(t i)^2*Z i|) ≤ 4*K := by
  have test := p4Q2PZ37BNB_budget x δ m n a X pa time scale start last step diff size var
  let C := fun i => (δ i)^2*m i
  let A := fun i => C i + 2704*(b i/τ i)
  let ρ := fun i (t : ℝ) => (1+t)^2*m i
  let V := fun i (t : ℝ) => t^2*(b i/τ i)
  have curv (i : ℕ) (hi : i < n) : 0 < A i := by
    exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos (pos i hi) 2) (hm i hi))
      (mul_nonneg (by norm_num) (div_nonneg (hb i hi) (ht i hi).le))
  have gram (i : ℕ) (_ : i < n) (t : ℝ) :
      (δ i)^2*ρ i t+2704*V i t = C i+2*C i*t+A i*t^2 := by
    unfold ρ V A C
    ring
  have cost : (∑ i ∈ Finset.range n, (C i-(C i)^2/A i)) ≤ 38 := by
    apply le_trans _ test
    refine Finset.sum_le_sum ?_
    intro i hi
    have q := Finset.mem_range.mp hi
    exact (p4Q2PZ37BMY_split (C i) (2704*(b i/τ i))
      (mul_pos (pow_pos (pos i q) 2) (hm i q))
      (mul_nonneg (by norm_num) (div_nonneg (hb i q) (ht i q).le))).trans (min_le_left _ _)
  obtain ⟨t,α,coef,h0,hn,h⟩ := p4Q2PZ37BMV_trial δ A C C ρ V n a X ha time scale total
    pos curv (fun i hi t => mul_nonneg (sq_nonneg _) (hm i hi).le)
    (fun i hi t => mul_nonneg (sq_nonneg _) (div_nonneg (hb i hi) (ht i hi).le)) gram cost
  refine ⟨t,α,h0,hn,h,?_,?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10816),mul_comm,Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum ?_) test
    intro i hi
    have q := Finset.mem_range.mp hi
    rw [coef]
    exact p4Q2PZ37BNB_fee (C i) (b i/τ i) (mul_pos (pow_pos (pos i q) 2) (hm i q))
      (div_nonneg (hb i q) (ht i q).le)
  · calc
      _ ≤ ∑ _i ∈ Finset.range n, a*K := by
        apply Finset.sum_le_sum
        intro i hi
        have q := Finset.mem_range.mp hi
        have c : 0 < C i := mul_pos (pow_pos (pos i q) 2) (hm i q)
        have w : 0 ≤ 2704*(b i/τ i) := mul_nonneg (by norm_num) (div_nonneg (hb i q) (ht i q).le)
        have l := p4Q2PZ37BNA_speed (C i) (2704*(b i/τ i)) 1 1 c w (by norm_num) (by norm_num)
        rw [div_one,mul_one] at l
        rw [coef,abs_mul,abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) l).trans (acc i q)) pa
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,time]


theorem p4Q2PZ37BNB_axes (G D W : Fin 4 → ℕ → ℝ) (g d : Fin 4 → ℝ) (c ε : ℝ)
    (hg : ∀ i, Tendsto (G i) atTop (𝓝 (g i)))
    (hd : ∀ i, Tendsto (D i) atTop (𝓝 (d i)))
    (hw : ∀ i, Tendsto (W i) atTop (𝓝 0))
    (gram : ∀ i n, ε ≤ G i n)
    (gap : ∀ i n, c*G i n ≤ D i n + W i n) (hp : 0 < ε) :
    ∀ i, 0 < g i ∧ c ≤ d i / g i := by
  refine p4Q2PZ37BNA_transfer G (fun i n => D i n + W i n) g d c ε hg ?_ gram gap hp
  intro i
  simpa only [add_zero] using (hd i).add (hw i)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_rainbow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_minimal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_expectation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_pairs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_top
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_fee
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNB_axes
