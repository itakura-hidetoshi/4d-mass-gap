import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonWeakFieldFluxV1_PZ37BMZ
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

theorem p4Q2PZ37BNA_exp (x : ℝ) (h : x ≤ 1/2) :
    0 ≤ Real.exp x - 1 - x ∧ Real.exp x - 1 - x ≤ 2*x^2 := by
  have l := Real.add_one_le_exp x
  have u := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos x).ne'] at u
  constructor
  · linarith
  · nlinarith only [u,mul_nonneg (show 0 ≤ 1/2-x by linarith) (show 0 ≤ Real.exp x-1-x by linarith)]

theorem p4Q2PZ37BNA_weight (t : ℝ) (ht : |t| ≤ 1/2) :
    |(∫ s in (0:ℝ)..1, s^2*Real.exp ((s-1)*t)) - (1/3-t/12)| ≤ 2*t^2 := by
  let P := fun s : ℝ => s^2+(s^3-s^2)*t
  let R := fun s : ℝ => s^2*Real.exp ((s-1)*t)-P s
  have cp : Continuous P := by unfold P; fun_prop
  have cr : Continuous R := by unfold R; fun_prop
  have ip : (∫ s in (0:ℝ)..1, P s) = 1/3-t/12 := by
    unfold P
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num [integral_pow]
    ring
  have b (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ R s ∧ R s ≤ 2*t^2 := by
    have a : |(s-1)*t| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg t) (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    obtain ⟨l,u⟩ := p4Q2PZ37BNA_exp _ ((le_abs_self _).trans (a.trans ht))
    have e : R s = s^2*(Real.exp ((s-1)*t)-1-(s-1)*t) := by unfold R P; ring
    rw [e]
    have z : ((s-1)*t)^2 ≤ t^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) a 2
    exact ⟨mul_nonneg (sq_nonneg _) l,
      (mul_le_of_le_one_left l (show s^2 ≤ 1 by nlinarith [hs.1,hs.2])).trans (u.trans (by linarith))⟩
  have l := intervalIntegral.integral_mono_on (μ := volume) (show (0:ℝ) ≤ 1 by norm_num)
    (intervalIntegrable_const (c := (0:ℝ))) (cr.intervalIntegrable _ _) (fun s h => (b s h).1)
  have u := intervalIntegral.integral_mono_on (μ := volume) (show (0:ℝ) ≤ 1 by norm_num)
    (cr.intervalIntegrable _ _) (intervalIntegrable_const (c := 2*t^2)) (fun s h => (b s h).2)
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at l u
  rw [← ip, ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (cp.intervalIntegrable _ _)]
  exact (abs_of_nonneg l).le.trans u

theorem p4Q2PZ37BNA_origin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : E →L[ℝ] ℝ) (A : ℝ) (R : E → ℝ)
    (unit : ∀ x, |q x| ≤ ‖x‖) (ha : |A| ≤ 1) (zero : R 0 = 0)
    (rem : ∀ᶠ x in 𝓝 (0:E), |R x| ≤ ‖x‖^2) :
    HasFDerivAt (fun x => (∫ s in (0:ℝ)..1, s^2*Real.exp ((s-1)*q x))*A + R x)
      ((-A/12) • q) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε he
  have small : ∀ᶠ x in 𝓝 (0:E), ‖x‖ < min (1/2) (ε/3) := by
    filter_upwards [Metric.ball_mem_nhds (0:E) (show 0 < min (1/2) (ε/3) by positivity)] with y hy
    simpa only [Metric.mem_ball, dist_zero_right] using hy
  filter_upwards [small,rem] with x hx hr
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hx
  have b := p4Q2PZ37BNA_weight (q x) ((unit x).trans h1.le)
  have w0 : (∫ s in (0:ℝ)..1, s^2*Real.exp ((s-1)*q 0)) = 1/3 := by
    norm_num [integral_pow]
  simp only [zero_add,w0,zero,add_zero,ContinuousLinearMap.smul_apply,smul_eq_mul,Real.norm_eq_abs]
  generalize (∫ s in (0:ℝ)..1, s^2*Real.exp ((s-1)*q x)) = w at *
  have c := mul_le_of_le_one_right (abs_nonneg (w-(1/3-q x/12))) ha
  rw [show w*A+R x-1/3*A-(-A/12)*q x = (w-(1/3-q x/12))*A+R x by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have z : (q x)^2 ≤ ‖x‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (unit x) 2
  nlinarith only [c,b,z,hr,mul_le_mul_of_nonneg_right h2.le (norm_nonneg x)]

theorem p4Q2PZ37BNA_mean (k m : ℝ)
    (b : ∀ u ∈ Ioo (-1:ℝ) 1, k*(1-m)*(1+u) ≤ 3) : k*(1-m) ≤ 3/2 := by
  by_contra! h
  have p : 0 < k*(1-m) := by linarith
  have q := b (3/2/(k*(1-m))) ⟨by linarith [show 0 < 3/2/(k*(1-m)) by positivity],
    (div_lt_one p).mpr h⟩
  have he : k*(1-m)*(3/2/(k*(1-m))) = 3/2 := by rw [← mul_div_assoc, div_eq_iff p.ne']; ring
  linarith

theorem p4Q2PZ37BNA_haar (ρ F : ℝ → ℝ) (m k : ℝ) (r : Continuous ρ)
    (center : (∫ x in (-1:ℝ)..1, (m-x)*ρ x) = 0)
    (hf : F = fun t => ∫ x in (-1:ℝ)..t, (m-x)*ρ x)
    (hk : 0 ≤ k) (hm : m ≤ 1) (left : ρ (-1) = 0)
    (pos : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < ρ x)
    (nn : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ ρ x)
    (dr : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt ρ ((k-x/(1-x^2))*ρ x) x)
    (mass : (∫ x in (-1:ℝ)..1, ρ x) = 1) :
    k*(1-m) ≤ 3/2 ∧ (∫ x in (-1:ℝ)..1, (1+k*(1-x))^6*ρ x) ≤ 675675/64 := by
  let G := fun x : ℝ => (1-x^2)*ρ x
  have df (x : ℝ) : HasDerivAt F ((m-x)*ρ x) x := by
    rw [hf]
    exact p4Q2PZ37BMX_flux ρ m x r
  have f : Continuous F := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have g : Continuous G := by unfold G; fun_prop
  have l : F (-1) = 0 := by simp [hf]
  have h : F 1 = 0 := by rw [hf]; exact center
  have dg (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt G ((k*(1-x^2)-3*x)*ρ x) x := by
    have hp : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
    unfold G
    convert (((hasDerivAt_id' x).pow 2).const_sub 1).mul (dr x hx) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have tail := p4Q2PZ37BMY_tail F ρ k m f r l h left pos (fun x _ => df x) dr
  have mean : k*(1-m) ≤ 3/2 := by
    apply p4Q2PZ37BNA_mean
    intro u hu
    have low := p4Q2PZ37BMX_lower F G ρ k m hk hm f g l h (by norm_num [G])
      (by norm_num [G]) pos (fun x _ => df x) dg u hu
    unfold G at low
    apply le_of_mul_le_mul_right _ (mul_pos (sub_pos.mpr hu.2) (pos u hu))
    linarith only [mul_le_mul_of_nonneg_left low hk,tail u hu]
  refine ⟨mean,p4Q2PZ37BMZ_moments ρ F (fun x => 1+k*(1-x)) m k r center hf rfl hk nn mean ?_ mass⟩
  intro x hx
  rcases hx.1.eq_or_lt with e|a
  · subst x; simp [l,left]
  rcases hx.2.eq_or_lt with e|b
  · subst x; simp [h]
  exact tail x ⟨a,b⟩

theorem p4Q2PZ37BNA_pythagoras {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : E →ₗ[ℝ] E) (sq : ∀ x, Q (Q x) = Q x)
    (adj : ∀ x y, ⟪Q x,y⟫_ℝ = ⟪x,Q y⟫_ℝ) (x : E) :
    ‖x-Q x‖^2+‖Q x‖^2 = ‖x‖^2 := by
  have h := adj x (Q x)
  rw [sq, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real]
  linarith

theorem p4Q2PZ37BNA_split {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : ℕ → E →ₗ[ℝ] E) (sq : ∀ i x, Q i (Q i x) = Q i x)
    (adj : ∀ i x y, ⟪Q i x,y⟫_ℝ = ⟪x,Q i y⟫_ℝ)
    (comm : ∀ i j x, Q i (Q j x) = Q j (Q i x))
    (S T : Finset ℕ) (d : ℕ) (f : ℕ → E) (N : ℕ → Finset ℕ)
    (size : ∀ t ∈ T, (N t).card ≤ d)
    (support : ∀ t ∈ T, ∀ i ∈ S, i ∉ N t → Q i (f t) = 0) :
    (∑ i ∈ S, ‖Q i (∑ t ∈ T, f t)‖^2) ≤ (d:ℝ)*‖∑ t ∈ T, f t‖^2 := by
  induction S using Finset.induction_on generalizing d f N with
  | empty => rw [Finset.sum_empty]; positivity
  | @insert i S hi ih =>
    cases d with
    | zero =>
      have z (j : ℕ) (hj : j ∈ insert i S) : Q j (∑ t ∈ T, f t) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun t ht => support t ht j hj ?_
        have e : N t = ∅ := Finset.card_eq_zero.mp ((by have := size t ht; omega))
        simp [e]
      rw [Finset.sum_eq_zero (s := insert i S) (f := fun j => ‖Q j (∑ t ∈ T, f t)‖^2)
        (fun j hj => by simp [z j hj])]
      simp
    | succ d =>
      have a := ih (d+1) (fun t => f t-Q i (f t)) N size (by
        intro t ht j hj hn
        rw [map_sub,comm j i,support t ht j (Finset.mem_insert_of_mem hj) hn,map_zero,sub_zero])
      have b := ih d (fun t => Q i (f t)) (fun t => if i ∈ N t then (N t).erase i else ∅) (by
        intro t ht
        by_cases h : i ∈ N t
        · simp only [if_pos h, Finset.card_erase_of_mem h]
          have := size t ht
          omega
        · simp [h]) (by
        intro t ht j hj hn
        by_cases h : i ∈ N t
        · rw [comm j i,support t ht j (Finset.mem_insert_of_mem hj) (by
            intro h'
            exact hn (by simp only [if_pos h]; exact Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,h'⟩)),map_zero]
        · simp only [support t ht i (Finset.mem_insert_self i S) h,map_zero])
      simp only [Finset.sum_sub_distrib, ← map_sum] at a b
      let x := ∑ t ∈ T, f t
      have e : (∑ j ∈ S, ‖Q j (x-Q i x)‖^2) + (∑ j ∈ S, ‖Q j (Q i x)‖^2) =
          ∑ j ∈ S, ‖Q j x‖^2 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sub, comm j i]
        exact p4Q2PZ37BNA_pythagoras (Q i) (sq i) (adj i) (Q j x)
      have p := p4Q2PZ37BNA_pythagoras (Q i) (sq i) (adj i) x
      rw [Finset.sum_insert hi, Nat.cast_succ]
      rw [Nat.cast_succ] at a
      dsimp [x] at e p
      linarith only [a,b,e,p,congrArg (fun z : ℝ => (d:ℝ)*z) p]

theorem p4Q2PZ37BNA_colors {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Fin 19 → ℕ → E →ₗ[ℝ] E) (S : Fin 19 → Finset ℕ)
    (T : Finset ℕ) (d : ℕ) (f : ℕ → E) (N : Fin 19 → ℕ → Finset ℕ)
    (sq : ∀ c i x, Q c i (Q c i x) = Q c i x)
    (adj : ∀ c i x y, ⟪Q c i x,y⟫_ℝ = ⟪x,Q c i y⟫_ℝ)
    (comm : ∀ c i j x, Q c i (Q c j x) = Q c j (Q c i x))
    (size : ∀ c t, t ∈ T → (N c t).card ≤ d)
    (support : ∀ c t, t ∈ T → ∀ i ∈ S c, i ∉ N c t → Q c i (f t) = 0) :
    (∑ c : Fin 19, ∑ i ∈ S c, ‖Q c i (∑ t ∈ T, f t)‖^2) ≤
      19*(d:ℝ)*‖∑ t ∈ T, f t‖^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ =>
    p4Q2PZ37BNA_split (Q c) (sq c) (adj c) (comm c) (S c) T d f (N c) (size c) (support c))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_assoc] using h

theorem p4Q2PZ37BNA_mesh (x δ : ℕ → ℝ) (n : ℕ) (r X : ℝ)
    (start : x 0 = 1) (last : x n = X)
    (step : ∀ i < n, x i = r*x (i+1))
    (diff : ∀ i < n, δ i = x (i+1)-x i) :
    (1+r)*(∑ i ∈ Finset.range n, (δ i)^2) = (1-r)*(X^2-1) := by
  have e (i : ℕ) (hi : i ∈ Finset.range n) :
      (1+r)*(δ i)^2 = (1-r)*((x (i+1))^2-(x i)^2) := by
    rw [diff i (Finset.mem_range.mp hi),step i (Finset.mem_range.mp hi)]
    ring
  rw [Finset.mul_sum,Finset.sum_congr rfl e,← Finset.mul_sum,
    Finset.sum_range_sub (fun i => (x i)^2),start,last,one_pow]

theorem p4Q2PZ37BNA_cost (x δ m W : ℕ → ℝ) (n d : ℕ) (r X : ℝ)
    (start : x 0 = 1) (last : x n = X)
    (step : ∀ i < n, x i = r*x (i+1))
    (diff : ∀ i < n, δ i = x (i+1)-x i) (hr : 0 ≤ r)
    (var : ∀ i < n, m i ≤ 19*(d:ℝ))
    (clock : (d:ℝ)*(1-r)*(X^2-1) ≤ 2*(1+r)) :
    (∑ i ∈ Finset.range n, min ((δ i)^2*m i) (W i)) ≤ 38 := by
  calc
    _ ≤ ∑ i ∈ Finset.range n, (δ i)^2*(19*(d:ℝ)) :=
      Finset.sum_le_sum fun i hi => (min_le_left _ _).trans
        (mul_le_mul_of_nonneg_left (var i (Finset.mem_range.mp hi)) (sq_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply le_of_mul_le_mul_left _ (show 0 < 1+r by positivity)
      rw [← mul_assoc, p4Q2PZ37BNA_mesh x δ n r X start last step diff]
      linarith only [clock]

theorem p4Q2PZ37BNA_clock (a X : ℝ) (n d : ℕ) (ha : 0 ≤ a) (small : a ≤ 1/32)
    (time : (n:ℝ)*a = 4) (size : 3536*(d:ℝ) ≤ n) (lo : 1 ≤ X) (hi : X ≤ 59) :
    (d:ℝ)*(1-(1-a/2)^2)*(X^2-1) ≤ 2*(1+(1-a/2)^2) := by
  have h : (d:ℝ)*a ≤ 4/3536 := by linarith [mul_le_mul_of_nonneg_right size ha]
  have b : (d:ℝ)*(1-(1-a/2)^2) ≤ 4/3536 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg a)]
  have t : X^2-1 ≤ 3480 := by nlinarith
  nlinarith [mul_le_mul b t (by nlinarith) (by norm_num)]

theorem p4Q2PZ37BNA_speed (C W b τ : ℝ) (hc : 0 < C) (hw : 0 ≤ W)
    (hb : 0 ≤ b) (ht : 0 < τ) :
    (-(C/(C+W)))^2*(b/τ) ≤ b/τ := by
  have p : 0 < C+W := by positivity
  have a : C/(C+W) ≤ 1 := (div_le_one p).mpr (by linarith)
  have z : 0 ≤ C/(C+W) := by positivity
  exact mul_le_of_le_one_left (by positivity) (by nlinarith)

theorem p4Q2PZ37BNA_shared (s U V W D K : ℝ) (hs : 0 < s) (hk : 0 ≤ K)
    (u : |U| ≤ K*s) (v : |V| ≤ 2*s) (w : |W| ≤ K*s)
    (eq : D = (U*s-V*W)/s^2) : |D| ≤ 3*K := by
  apply p4Q2PZ37BMZ_cross s D U V W (3*K) hs _ eq
  linarith only [mul_le_mul u (le_refl s) hs.le (mul_nonneg hk hs.le), mul_le_mul v w (abs_nonneg W) (by positivity)]

theorem p4Q2PZ37BNA_joint (δ m b τ : ℕ → ℝ) (n : ℕ) (a X : ℝ)
    (ha : a ≤ 1) (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (total : (∑ i ∈ Finset.range n, δ i) = X-1)
    (pos : ∀ i < n, 0 < δ i) (hm : ∀ i < n, 0 < m i)
    (ht : ∀ i < n, 0 < τ i) (hb : ∀ i < n, 0 ≤ b i)
    (x : ℕ → ℝ) (d : ℕ) (start : x 0 = 1) (last : x n = X)
    (step : ∀ i < n, x i = (1-a/2)^2*x (i+1))
    (diff : ∀ i < n, δ i = x (i+1)-x i) (var : ∀ i < n, m i ≤ 19*(d:ℝ))
    (pa : 0 ≤ a) (small : a ≤ 1/32) (size : 3536*(d:ℝ) ≤ n) (hi : X ≤ 59) :
    ∃ t α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧
      (∑ i ∈ Finset.range n, ((δ i)⁻¹+(1+t i)^2*m i)*(α i-α (i+1))^2) +
      (∑ i ∈ Finset.range n, (t i)^2*(b i/τ i)*(α (i+1))^2) ≤ 1/30 := by
  have lo := p4Q2PZ37BMT_growth a X n ha time scale
  exact p4Q2PZ37BMY_trial δ m b τ n a X ha time scale total pos hm ht hb
    (p4Q2PZ37BNA_cost x δ m (fun i => 2704*(b i/τ i)) n d _ X start last step diff (sq_nonneg _) var
      (p4Q2PZ37BNA_clock a X n d pa small time size (by linarith) hi))

theorem p4Q2PZ37BNA_transfer (G D : Fin 4 → ℕ → ℝ) (g d : Fin 4 → ℝ) (c ε : ℝ)
    (hg : ∀ i, Tendsto (G i) atTop (𝓝 (g i)))
    (hd : ∀ i, Tendsto (D i) atTop (𝓝 (d i)))
    (gram : ∀ i n, ε ≤ G i n)
    (gap : ∀ i n, c*G i n ≤ D i n) (hp : 0 < ε) :
    ∀ i, 0 < g i ∧ c ≤ d i / g i := by
  intro i
  obtain ⟨l,h⟩ := p4Q2PZ37BMZ_limit G D g d c ε hg hd gram gap i
  exact ⟨hp.trans_le l,(le_div_iff₀ (hp.trans_le l)).mpr h⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_origin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_pythagoras
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_colors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_mesh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_clock
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_speed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_shared
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNA_transfer
