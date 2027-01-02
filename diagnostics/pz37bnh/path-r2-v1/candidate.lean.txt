import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonPlaquetteGapV1_PZ37BNG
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

theorem p4Q2PZ37BNH_ratio (I : ℕ → ℝ) (d : ℕ)
    (J K : ℕ → ℝ) (base : 0 < I 1)
    (mass : ∀ n, 0 < J n) (bias : ∀ n, 0 ≤ K n ∧ K n ≤ J n)
    (axis : ∀ n, I (n+2)*J n = I (n+1)*K n) :
    0 ≤ I (d+2)/I 1 ∧ I (d+2)/I 1 ≤ I 2/I 1 := by
  have pos (n : ℕ) : 0 ≤ I (n+1) := by
    induction n with
    | zero => exact base.le
    | succ n ih =>
      apply le_of_mul_le_mul_right _ (mass n)
      rw [zero_mul]
      exact (mul_nonneg ih (bias n).1).trans (axis n).symm.le
  apply p4Q2PZ37BNG_edge I d base (fun n => pos (n+1))
  intro n
  apply le_of_mul_le_mul_right _ (mass (n+1))
  exact (axis (n+1)).le.trans (mul_le_mul_of_nonneg_left (bias (n+1)).2 (pos (n+1)))

theorem p4Q2PZ37BNH_vertex {G E : Type} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure G) (left : ∀ g : G, Measurable (fun h => g*h))
    (haar : ∀ g : G, μ.map (fun h => g*h) = μ)
    (ρ : G → E →L[ℝ] E) (act : ∀ g h x, ρ g (ρ h x) = ρ (g*h) x)
    (noFixed : ∀ x, (∀ g, ρ g x = x) → x = 0) (x : E)
    (integrable : Integrable (fun g => ρ g x) μ) :
    (∫ g, ρ g x ∂μ) = 0 := by
  apply noFixed
  intro g
  have t := integral_map (left g).aemeasurable
    (show AEStronglyMeasurable (fun h => ρ h x) (μ.map (fun h => g*h)) by
      rw [haar g]
      exact integrable.aestronglyMeasurable)
  rw [haar g] at t
  rw [← (ρ g).integral_comp_comm integrable]
  calc
    _ = ∫ h, ρ (g*h) x ∂μ := integral_congr_ae (Eventually.of_forall fun h => act g h x)
    _ = _ := t.symm

theorem p4Q2PZ37BNH_triangle (L x y z : ℤ) (large : 4 ≤ L)
    (a : x = 1 ∨ x = -1) (b : y = 1 ∨ y = -1) (c : z = 1 ∨ z = -1) :
    ¬ L ∣ x+y+z := by
  rintro ⟨q,hq⟩
  rcases lt_trichotomy q 0 with h|h|h
  · have p := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (show 0 ≤ L by omega)
    omega
  · subst q
    simp only [mul_zero] at hq
    omega
  · have p := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show 0 ≤ L by omega)
    omega

theorem p4Q2PZ37BNH_net {V : Type} [DecidableEq V] (S : Finset V)
    (N : V → Finset V) (h : V → ℤ) (L : ℤ) (large : 4 ≤ L)
    (edges : ℕ) (live : S.Nonempty) (inside : ∀ x ∈ S, N x ⊆ S)
    (degree : ∀ x ∈ S, 2 ≤ (N x).card)
    (step : ∀ x ∈ S, ∀ y ∈ N x, ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ L ∣ h y-h x-u)
    (inc : ∑ x ∈ S, (N x).card = 2*edges) : 4 ≤ edges := by
  refine p4Q2PZ37BNG_support S N edges live inside degree ?_ inc
  intro x hx y hy
  apply Finset.disjoint_left.mpr
  intro z hz hw
  obtain ⟨u,hu,du⟩ := step x hx y hy
  obtain ⟨v,hv,dv⟩ := step y (inside x hx hy) z hw
  obtain ⟨w,hw',dw⟩ := step x hx z hz
  apply p4Q2PZ37BNH_triangle L u v (-w) large hu hv (by omega)
  rw [show u+v+ -w = (h z-h x-w)-((h y-h x-u)+(h z-h y-v)) by ring]
  exact dvd_sub dw (dvd_add du dv)

theorem p4Q2PZ37BNH_fixed (a k m : ℝ) (pa : 0 < a) (hm : 0 ≤ m)
    (scale : k*a = 12) (lower : 3*m ≤ 2*k*(1-m)) (upper : 2*k*(1-m) ≤ 3) :
    1-a/2 ≤ m^4 ∧ m^4 ≤ 1-a/2+a^2/4 := by
  have l := mul_le_mul_of_nonneg_right lower pa.le
  have u := mul_le_mul_of_nonneg_right upper pa.le
  have t := congrArg (fun x : ℝ => x*m) scale
  change k*a*m = 12*m at t
  have s : a*m ≤ 8*(1-m) := by linarith
  have b : 8*(1-m) ≤ a := by linarith
  have p : 1-a/2 ≤ m^4 := by
    linarith [mul_nonneg (sq_nonneg (1-m)) (show 0 ≤ m^2+2*m+3 by positivity)]
  have j : a*m^4 ≤ 2*(1-m^4) := by
    linarith [mul_le_mul_of_nonneg_right s (pow_nonneg hm 3),
      mul_nonneg (sq_nonneg (1-m)) (show 0 ≤ 3*m^2+2*m+1 by positivity)]
  exact ⟨p,by linarith [mul_le_mul_of_nonneg_left p pa.le]⟩

theorem p4Q2PZ37BNH_window {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E) (f : E) (r a : ℝ) (unit : ‖f‖ = 1)
    (eig : T f = r • f) (pa : 0 < a) (small : a ≤ 1/32)
    (band : 1-a/2 ≤ r ∧ r ≤ 1-a/2+a^2/4) :
    ‖T f-(1-a/2) • f‖ ≤ a/128 := by
  rw [eig,← sub_smul,norm_smul,Real.norm_eq_abs,unit,mul_one,
    abs_of_nonneg (sub_nonneg.mpr band.1)]
  linarith [band.2,mul_le_mul_of_nonneg_left small pa.le]

theorem p4Q2PZ37BNH_cost (H : Fin 4 → ℝ) (a k b : ℝ) (pa : 0 < a)
    (small : a ≤ 1/32) (kp : 0 < k) (scale : k*a = 12)
    (total : b = ∑ i, H i) (fee : ∀ i, ((2-a/2)*k)^2 * H i ≤ 13) :
    b < a^2/10 ∧ b/(100*a^2) < 1/1000 := by
  exact p4Q2PZ37BNG_speed H a k b pa small kp (by linarith) total fee

theorem p4Q2PZ37BNH_pairs {ι : Type} (S : Finset ι) (w : ι → ℝ) (M : ℝ)
    (pos : ∀ i ∈ S, 0 ≤ w i)
    (cap : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → w i*w j ≤ M) :
    (∑ i ∈ S, w i^2)^2 - (∑ i ∈ S, w i^4) ≤
      M*((∑ i ∈ S, w i)^2 - ∑ i ∈ S, w i^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have sub : S ⊆ insert x S := Finset.subset_insert x S
    have h := ih (fun i hi => pos i (sub hi))
      (fun i hi j hj => cap i (sub hi) j (sub hj))
    have p : w x^2*(∑ i ∈ S, w i^2) ≤ M*w x*(∑ i ∈ S, w i) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have ne : x ≠ i := by intro e; exact hx (e.symm ▸ hi)
      have q := cap x (Finset.mem_insert_self x S) i (sub hi) ne
      linarith [mul_le_mul_of_nonneg_right q
        (mul_nonneg (pos x (Finset.mem_insert_self x S)) (pos i (sub hi)))]
    simp only [Finset.sum_insert hx]
    linarith

theorem p4Q2PZ37BNH_tail {ι : Type} (S : Finset ι) (w : ι → ℝ) (x y : ℝ)
    (px : 0 ≤ x) (py : 0 ≤ y) (pos : ∀ i ∈ S, 0 ≤ w i) :
    2*x*y ≤ (x+y+∑ i ∈ S, w i)^2 - (x^2+y^2+∑ i ∈ S, w i^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; linarith
  | @insert z S hz ih =>
    have p := pos z (Finset.mem_insert_self z S)
    have q : ∀ i ∈ S, 0 ≤ w i := fun i hi => pos i (Finset.mem_insert_of_mem hi)
    have u := mul_nonneg p (add_nonneg (add_nonneg px py) (Finset.sum_nonneg q))
    simp only [Finset.sum_insert hz]
    linarith [ih q]

theorem p4Q2PZ37BNH_trace {ι : Type} (S : Finset ι) (w : ι → ℝ) (x : ℝ)
    (spec : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ x) :
    (∑ i ∈ S, w i^2) ≤ x*(∑ i ∈ S, w i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (spec i hi).2 (spec i hi).1

theorem p4Q2PZ37BNH_period (x y A B C : ℝ) (xp : 0 < x) (yp : 0 < y)
    (ap : 0 < A) (bp : 0 < B) (ground : x^2 ≤ B) (upper : B ≤ x*A)
    (pair : 2*x*y ≤ A^2-B) (moment : B^2-C ≤ x*y*(A^2-B)) :
    (B^2-C)/((A^2-B)*B) ≤ y/x ∧ y/x ≤ ((A^2-B)/2)*(A/B)^2 := by
  have dp : 0 < A^2-B := lt_of_lt_of_le (by positivity) pair
  constructor
  · rw [div_le_div_iff₀ (mul_pos dp bp) xp]
    linarith [mul_le_mul_of_nonneg_right moment xp.le,
      mul_le_mul_of_nonneg_left ground (mul_nonneg yp.le dp.le)]
  · rw [div_pow,← mul_div_assoc,div_le_div_iff₀ xp (by positivity : 0 < B^2)]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ bp.le upper 2) yp.le,
      mul_le_mul_of_nonneg_right pair (show 0 ≤ x*A^2 by positivity)]

theorem p4Q2PZ37BNH_exhaust (A B C : ℕ → ℝ) (a b c M : ℝ)
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (hc : Tendsto C atTop (𝓝 c))
    (finite : ∀ n, B n^2-C n ≤ M*(A n^2-B n)) :
    b^2-c ≤ M*(a^2-b) := by
  exact le_of_tendsto_of_tendsto ((hb.pow 2).sub hc)
    (tendsto_const_nhds.mul ((ha.pow 2).sub hb)) (Eventually.of_forall finite)

theorem p4Q2PZ37BNH_dense {E : Type} [NormedAddCommGroup E]
    (T : ℝ → E → E) (D : Set E) (denseD : Dense D)
    (short : ∀ t x y, dist (T t x) (T t y) ≤ dist x y)
    (core : ∀ x ∈ D, Continuous (fun t => T t x)) (x : E) :
    Continuous (fun t => T t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hp
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (denseD x) (ε/3) (by positivity)
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (show ContinuousAt (fun u => T u y) t from (core y hy).continuousAt)
    (ε/3) (by positivity)
  refine ⟨δ,hd,?_⟩
  intro s hs
  have mid : dist (T s y) (T t y) < ε/3 := h hs
  have u := short t y x
  rw [dist_comm y x] at u
  change dist (T s x) (T t x) < ε
  linarith [short s x y,dist_triangle (T s x) (T s y) (T t x),
    dist_triangle (T s y) (T t y) (T t x)]

theorem p4Q2PZ37BNH_time (v : ℕ → ℝ) (n : ℕ → ℕ) (t E : ℝ)
    (pos : ∀ i, 0 < v i)
    (rate : Tendsto (fun i => (n i : ℝ)*Real.log (v i)) atTop (𝓝 (-t*E))) :
    Tendsto (fun i => v i ^ n i) atTop (𝓝 (Real.exp (-t*E))) := by
  have h := (Real.continuous_exp.tendsto (-t*E)).comp rate
  have eq : (fun i => v i ^ n i) = Real.exp ∘ (fun i => (n i : ℝ)*Real.log (v i)) := by
    funext i
    simp only [Function.comp_apply,Real.exp_nat_mul,Real.exp_log (pos i)]
  rw [eq]
  exact h

theorem p4Q2PZ37BNH_direction (G V R t a : ℝ) (gp : 0 ≤ G)
    (v : V ≤ a/3) (e : R ≤ a/6) (cost : |t| ≤ (V+R)*Real.sqrt G) :
    t^2 ≤ (a^2/4)*G := by
  have h : |t| ≤ (a/2)*Real.sqrt G :=
    cost.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg G))
  have q := pow_le_pow_left₀ (abs_nonneg t) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt gp] at q
  linarith

theorem p4Q2PZ37BNH_uniform (r E : ℕ → ℝ) (g e c : ℝ)
    (hr : Tendsto r atTop (𝓝 g)) (he : Tendsto E atTop (𝓝 e))
    (fixed : ∀ n, c ≤ r n) (gap : ∀ n, r n/2 ≤ E n) :
    c ≤ g ∧ g/2 ≤ e := by
  exact ⟨ge_of_tendsto hr (Eventually.of_forall fixed),p4Q2PZ37BNF_limit r E g e hr he gap⟩

theorem p4Q2PZ37BNH_state (F : ℕ → Fin 4 → ℝ) (G : Fin 4 → ℝ) (c : ℝ)
    (lim : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (G i)))
    (pos : ∀ n i, c ≤ F n i) : ∀ i, c ≤ G i := by
  have h := p4Q2PZ37BNG_common (fun n i => F n i-c) (fun i => G i-c)
    (fun i => (lim i).sub tendsto_const_nhds) (fun n i => sub_nonneg.mpr (pos n i))
  exact fun i => sub_nonneg.mp (h i)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_vertex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_triangle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_net
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_pairs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_period
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_exhaust
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_direction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNH_state
