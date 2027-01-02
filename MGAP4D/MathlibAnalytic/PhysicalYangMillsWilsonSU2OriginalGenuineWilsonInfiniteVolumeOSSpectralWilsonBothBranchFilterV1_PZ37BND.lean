import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEndpointResponseV1_PZ37BNC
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

theorem p4Q2PZ37BND_weight (J S : ℝ → ℝ) (j s : ℝ)
    (hJ : HasDerivAt J j 0) (hS : HasDerivAt S s 0) (one : J 0 = 1) :
    HasDerivAt (fun t => J t * Real.exp (S t - S 0)) (j+s) 0 := by
  simpa [one] using hJ.mul (hS.sub_const (S 0)).exp

theorem p4Q2PZ37BND_push {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E →ₗ[ℝ] E) (u : ℝ → E) (e g s : E)
    (base : u 0 = e) (du : HasDerivAt u g 0)
    (ds : HasDerivAt (fun t => F t e) s 0)
    (strong : ∀ (z : ℝ → E) (v : E), Tendsto z (𝓝[≠] (0:ℝ)) (𝓝 v) →
      Tendsto (fun t => F t (z t)) (𝓝[≠] (0:ℝ)) (𝓝 v)) :
    HasDerivAt (fun t => F t (u t)) (g+s) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at du ds ⊢
  apply ((strong _ _ du).add ds).congr'
  filter_upwards with t
  simp only [slope_def_module,base, map_smul,map_sub]
  module

theorem p4Q2PZ37BND_density {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℕ → ℝ → E →ₗ[ℝ] E) (T : ℕ → E →L[ℝ] E)
    (u : ℕ → ℝ → E) (e f : E) (g : ℕ → E)
    (start : ∀ t, u 0 t = e) (zero : g 0 = 0)
    (step : ∀ i t, u (i+1) t = F i t (T i (u i t)))
    (fixed : ∀ i, T i e = e) (idn : ∀ i, F i 0 e = e)
    (source : ∀ i, HasDerivAt (fun t => F i t e) ((1/20:ℝ) • (f-T i f)) 0)
    (strong : ∀ i (z : ℝ → E) (v : E), Tendsto z (𝓝[≠] (0:ℝ)) (𝓝 v) →
      Tendsto (fun t => F i t (z t)) (𝓝[≠] (0:ℝ)) (𝓝 v))
    (recg : ∀ i, g (i+1) = T i (g i)+(1/20:ℝ) • (f-T i f)) :
    ∀ i, u i 0 = e ∧ HasDerivAt (u i) (g i) 0 := by
  intro i
  induction i with
  | zero =>
    rw [show u 0 = fun _ => e from funext start,zero]
    exact ⟨rfl,hasDerivAt_const _ _⟩
  | succ i ih =>
    refine ⟨by rw [step,ih.1,fixed,idn],?_⟩
    rw [show u (i+1) = fun t => F i t (T i (u i t)) from funext (step i),recg]
    have h : HasDerivAt (fun t => T i (u i t)) (T i (g i)) 0 :=
      (T i).hasFDerivAt.comp_hasDerivAt 0 ih.2
    exact p4Q2PZ37BND_push (F i) _ e _ _ (by rw [ih.1,fixed]) h (source i) (strong i)

theorem p4Q2PZ37BND_branches {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f p : E) (a : ℝ) :
    (a/40) • (f-p) =
      (1/20:ℝ) • (f-((1-a/2) • f+(a/2) • p)) := by
  module

theorem p4Q2PZ37BND_endpoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℕ → E →ₗ[ℝ] E) (x : E) (g : ℕ → E) (n : ℕ) (a X : ℝ)
    (unit : ‖x‖ = 1) (init : g 0 = 0)
    (step : ∀ i < n, g (i+1) = T i (g i) + (1/20:ℝ) • (x-T i x))
    (contract : ∀ i < n, ∀ z, ‖T i z‖ ≤ ‖z‖)
    (band : ∀ i < n, ‖T i x-(1-a/2) • x‖ ≤ a/16)
    (ha : 0 ≤ a) (small : a ≤ 1/32)
    (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1) :
    3/80 ≤ ⟪x,g n⟫_ℝ ∧ 9/6400 ≤ ‖g n‖^2 ∧ ‖g n‖^2 ≤ 1/200 ∧
      1/64 ≤ ⟪x,x-(20:ℝ) • g n⟫_ℝ := by
  have h := p4Q2PZ37BNC_endpoint T x (fun i => (5/2:ℝ) • g i) n a X unit
    (by simp [init]) (by intro i hi; dsimp only; rw [step i hi,map_smul]; module)
    contract band ha small time scale
  have l := p4Q2PZ37BNC_response x _ unit h.1
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<5/2),
    smul_smul,real_inner_smul_right] at h l
  refine ⟨by linarith [h.1],by linarith,by linarith [h.2.1],?_⟩
  have u := h.2.2
  norm_num at u
  exact u

theorem p4Q2PZ37BND_budget {Ω : Type} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : ℕ → MeasurableSpace Ω) (hm : ∀ i, m i ≤ m₀)
    (f : Lp ℝ 2 μ) (unit : ‖f‖ = 1)
    (x δ : ℕ → ℝ) (n : ℕ) (a X : ℝ)
    (p : 0 ≤ a) (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (start : x 0 = 1) (last : x n = X)
    (step : ∀ i < n, x i = (1-a/2)^2*x (i+1))
    (diff : ∀ i < n, δ i = x (i+1)-x i) (size : 188 ≤ n) :
    (∑ i ∈ Finset.range n, (δ i)^2*‖f-(condExpL2 (μ := μ) ℝ ℝ (hm i) f).val‖^2) ≤ 38 := by
  apply p4Q2PZ37BNB_budget x δ (fun i => ‖f-(condExpL2 (μ := μ) ℝ ℝ (hm i) f).val‖^2)
    n a X p time scale start last step diff size
  intro i _
  have h := (p4Q2PZ37BNB_expectation μ (hm i)).2.2 f
  rw [unit] at h
  linarith [sq_nonneg ‖(condExpL2 (μ := μ) ℝ ℝ (hm i) f).val‖]

theorem p4Q2PZ37BND_fees (b Z : ℕ → ℝ) (a K : ℝ) (n : ℕ)
    (pa : 0 < a) (time : (n:ℝ)*a = 4)
    (speed : ∀ i < n, b i ≤ 2/3) (acc : ∀ i < n, |Z i| ≤ K) :
    (∑ i ∈ Finset.range n, (a/40)^2*b i/a) ≤ 1/600 ∧
    (∑ i ∈ Finset.range n, |(a/40)^2*Z i|/a) ≤ K/400 := by
  have aux (z : ℝ) : (a/40)^2*z/a = a*z/1600 := by field_simp; ring
  constructor
  · calc
      _ ≤ ∑ _i ∈ Finset.range n, a*(2/3)/1600 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [aux]
        gcongr
        exact speed i (Finset.mem_range.mp hi)
      _ = _ := by rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul]; linarith
  · calc
      _ ≤ ∑ _i ∈ Finset.range n, a*K/1600 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_nonneg (sq_nonneg _),aux]
        gcongr
        exact acc i (Finset.mem_range.mp hi)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul]
        linarith [congrArg (fun z : ℝ => z*K) time]

theorem p4Q2PZ37BND_mixed (d : ℕ → ℕ → ℝ) (a B : ℝ) (n : ℕ)
    (time : (n:ℝ)*a = 4)
    (bound : ∀ i < n, ∀ j < n, |d i j| ≤ (a/40)^2*B) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |d i j|) ≤ B/100 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, ∑ _j ∈ Finset.range n, (a/40)^2*B :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        bound i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      calc
        _ = ((n:ℝ)*a)^2*B/1600 := by ring
        _ = _ := by rw [time]; ring

theorem p4Q2PZ37BND_loss {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →ₗ[ℝ] E) (adj : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (con : ∀ x, ‖R x‖ ≤ ‖x‖) (x : E) :
    ‖x-R (R x)‖^2+‖R x‖^2 ≤ ‖x‖^2 := by
  have h := adj x (R x)
  rw [real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real,← h]
  nlinarith [con (R x),norm_nonneg (R (R x))]

theorem p4Q2PZ37BND_filter {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →ₗ[ℝ] E) (adj : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (con : ∀ x, ‖R x‖ ≤ ‖x‖) (y : ℕ → E)
    (step : ∀ i, y (i+1) = y i-R (R (y i))) (n : ℕ) :
    ‖y n‖^2+(n:ℝ)*‖R (y n)‖^2 ≤ ‖y 0‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := p4Q2PZ37BND_loss R adj con (y n)
    have b := p4Q2PZ37BND_loss R adj con (R (y n))
    rw [step,map_sub,Nat.cast_succ]
    have h : ‖R (y n)-R (R (R (y n)))‖^2 ≤ ‖R (y n)‖^2 := by
      linarith [sq_nonneg ‖R (R (y n))‖]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem p4Q2PZ37BND_band {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (adj : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ)
    (con : ∀ x, ‖T x‖ ≤ ‖x‖) (a : ℝ) (ha : 0 ≤ a) (small : a ≤ 1)
    (y : ℕ → E) (n : ℕ) (unit : ‖y 0‖ = 1)
    (step : ∀ i, y (i+1) = y i-(1/4:ℝ) •
      (T (T (y i)-(1-a/2) • y i)-(1-a/2) • (T (y i)-(1-a/2) • y i)))
    (survive : 1024 ≤ (n:ℝ)*a^2*‖y n‖^2) :
    ‖T (y n)-(1-a/2) • y n‖ ≤ a/16*‖y n‖ := by
  let r := 1-a/2
  let R : E →ₗ[ℝ] E := (1/2:ℝ) • (T-r • LinearMap.id)
  have eq (x : E) : R x = (1/2:ℝ) • (T x-r • x) := rfl
  have sym (x z : E) : ⟪R x,z⟫_ℝ = ⟪x,R z⟫_ℝ := by
    rw [eq,eq,real_inner_smul_left,real_inner_smul_right,inner_sub_left,
      inner_sub_right,real_inner_smul_right,real_inner_smul_left,adj]
  have pos : 0 ≤ r := by unfold r; linarith
  have c (x : E) : ‖R x‖ ≤ ‖x‖ := by
    have h := norm_sub_le (T x) (r • x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg pos] at h
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have u : r ≤ 1 := by unfold r; linarith
    linarith [con x,mul_le_of_le_one_left (norm_nonneg x) u]
  have h := p4Q2PZ37BND_filter R sym c y (by
    intro i
    rw [step,eq,eq,map_smul]
    unfold r
    module) n
  rw [eq,unit,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
  unfold r at h
  have p : 0 < (n:ℝ) := by
    by_contra! bad
    linarith [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg bad (sq_nonneg a)) (sq_nonneg ‖y n‖)]
  by_contra! bad
  have d := mul_lt_mul_of_pos_left (mul_self_lt_mul_self (by positivity) bad) p
  linarith [sq_nonneg ‖y n‖]

theorem p4Q2PZ37BND_escape {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E) (x : E) (a : ℝ) (ha : a ≤ 1/32)
    (mass : 0 < ‖x‖) (mix : ‖T x‖ ≤ ‖x‖/16) :
    a/16*‖x‖ < ‖T x-(1-a/2) • x‖ := by
  have h := norm_sub_norm_le ((1-a/2) • x) (T x)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 1-a/2 by linarith),
    norm_sub_rev] at h
  nlinarith

theorem p4Q2PZ37BND_axes (G D W : Fin 4 → ℕ → ℝ) (g d : Fin 4 → ℝ) (c : ℝ)
    (hg : ∀ i, Tendsto (G i) atTop (𝓝 (g i)))
    (hd : ∀ i, Tendsto (D i) atTop (𝓝 (d i)))
    (hw : ∀ i, Tendsto (W i) atTop (𝓝 0))
    (gram : ∀ i n, 1/64 ≤ G i n)
    (gap : ∀ i n, c*G i n ≤ D i n + W i n) :
    0 < ∑ i, g i ∧ c*(∑ i, g i) ≤ ∑ i, d i := by
  have h := p4Q2PZ37BNC_axes G D W g d c hg hd hw gram gap
  constructor
  · exact Finset.sum_pos (fun i _ => (h i).1) Finset.univ_nonempty
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (le_div_iff₀ (h i).1).mp (h i).2

theorem p4Q2PZ37BND_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V W : ℕ → E) (Q : ℕ → ℕ → E → E) (a B : ℝ) (n : ℕ)
    (pa : 0 ≤ a) (time : (n:ℝ)*a = 4)
    (v : ∀ i < n, ‖V i‖ ≤ a/40) (w : ∀ j < n, ‖W j‖ ≤ a/40*B)
    (con : ∀ i < n, ∀ j < n, ∀ x, ‖Q i j x‖ ≤ ‖x‖) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |⟪Q i j (V i),W j⟫_ℝ|) ≤ B/100 := by
  apply p4Q2PZ37BND_mixed (fun i j => ⟪Q i j (V i),W j⟫_ℝ) a B n time
  intro i hi j hj
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h := mul_le_mul ((con i hi j hj (V i)).trans (v i hi)) (w j hj)
    (norm_nonneg _) (by positivity)
  linarith

theorem p4Q2PZ37BND_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (a : ℝ) (n : ℕ) (unit : ‖x‖ = 1)
    (test : 1024 ≤ (n:ℝ)*a^2*⟪x,y⟫_ℝ^2) :
    1024 ≤ (n:ℝ)*a^2*‖y‖^2 := by
  have h := abs_real_inner_le_norm x y
  rw [unit,one_mul] at h
  have b := mul_self_le_mul_self (abs_nonneg _) h
  rw [← sq_abs (⟪x,y⟫_ℝ)] at test
  exact test.trans (mul_le_mul_of_nonneg_left (by rw [pow_two,pow_two]; exact b) (by positivity))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_push
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_branches
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_fees
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_filter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_escape
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_axes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BND_test
