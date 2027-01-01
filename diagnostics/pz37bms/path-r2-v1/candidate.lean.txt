import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEndpointGramV1_PZ37BMR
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

theorem p4Q2PZ37BMS_ratio {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℕ → E) (D : ℝ) (unit : ‖v 0‖ = 1)
    (mean : D ≤ ⟪v 0,v 1⟫_ℝ)
    (rev : ∀ i, ⟪v i,v (i+2)⟫_ℝ = ‖v (i+1)‖^2) (i : ℕ) :
    D * ‖v i‖ ≤ ‖v (i+1)‖ := by
  have cs (x y : E) : ⟪x,y⟫_ℝ ≤ ‖x‖*‖y‖ := by
    have h := norm_inner_le_norm x y (𝕜 := ℝ)
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  induction i with
  | zero =>
    have h := mean.trans (cs (v 0) (v 1))
    simpa [unit] using h
  | succ i ih =>
    have h := cs (v i) (v (i+2))
    rw [rev] at h
    change D * ‖v (i+1)‖ ≤ ‖v (i+2)‖
    have p := mul_le_mul_of_nonneg_right ih (norm_nonneg (v (i+1)))
    rcases (norm_nonneg (v i)).eq_or_lt with z | z
    · rw [← z, zero_mul] at h
      have e : ‖v (i+1)‖ = 0 := by nlinarith [norm_nonneg (v (i+1))]
      rw [e,mul_zero]
      exact norm_nonneg _
    · apply le_of_mul_le_mul_left _ z
      linarith

theorem p4Q2PZ37BMS_stride (x : ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D)
    (step : ∀ i, D*x i ≤ x (i+1)) (i n : ℕ) :
    D^n*x i ≤ x (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hd).trans (step (i+n))

theorem p4Q2PZ37BMS_tail (c : ℕ → ℝ) (z : ℝ) (hc : Summable c)
    (first : z ≤ c 0) (step : ∀ i, z*c i ≤ c (i+1)) :
    z*(1+∑' i, c i) ≤ ∑' i, c i := by
  have a := (hc.mul_left z).tsum_le_tsum step ((summable_nat_add_iff 1).mpr hc)
  rw [tsum_mul_left] at a
  have b := hc.tsum_eq_zero_add
  linarith

theorem p4Q2PZ37BMS_fisher {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : ℕ → E) (D : ℝ) (hd : 0 ≤ D) (unit : ‖v 0‖ = 1)
    (mean : D ≤ ⟪v 0,v 1⟫_ℝ)
    (rev : ∀ i, ⟪v i,v (i+2)⟫_ℝ = ‖v (i+1)‖^2)
    (n : ℕ) (s : F) (u : ℕ → F) (c : ℕ → ℝ)
    (link : ∀ i, c i = ‖v ((i+1)*n)‖^2)
    (score : ∀ i, ⟪s,u i⟫_ℝ = -c i)
    (gram : ∀ i j, ⟪u i,u j⟫_ℝ = c (i+j)-c (i+j+1))
    (W : ℝ) (cap : ‖s‖^2 + W ≤ 1/30) :
    (D^n)^2 * (1+(1/30-W)) ≤ 1/30-W := by
  have step := p4Q2PZ37BMS_ratio v D unit mean rev
  have grow (i : ℕ) : (D^n)^2 * ‖v i‖^2 ≤ ‖v (i+n)‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (p4Q2PZ37BMS_stride (fun j => ‖v j‖) D hd step i n) 2
  have first : (D^n)^2 ≤ c 0 := by
    rw [link]
    simpa [unit] using grow 0
  have jump (i : ℕ) : (D^n)^2*c i ≤ c (i+1) := by
    rw [link,link,show (i+1+1)*n = (i+1)*n+n by ring]
    exact grow ((i+1)*n)
  have pos (i : ℕ) : 0 ≤ c i := by rw [link]; exact sq_nonneg _
  obtain ⟨hc,h⟩ := p4Q2PZ37BMR_series s u c pos score gram
  have t := p4Q2PZ37BMS_tail c _ hc first jump
  have p : 0 ≤ ∑' i, c i := tsum_nonneg pos
  have l : (D^n)^2 ≤ 1 := by
    by_contra! bad
    nlinarith
  linarith [mul_le_mul_of_nonneg_left (show (∑' i, c i) ≤ 1/30-W by linarith) (sub_nonneg.mpr l)]

theorem p4Q2PZ37BMS_log (D W : ℝ) (n : ℕ) (hd : 0 < D) (hw : 0 ≤ W) (room : W ≤ 1/30)
    (cap : (D^n)^2 * (1+(1/30-W)) ≤ 1/30-W) :
    Real.log 31 ≤ 2*(n:ℝ)*(-Real.log D) := by
  have h : 31*(D^n)^2 ≤ 1 := by
    by_cases a : (D^n)^2 ≤ 1
    · linarith [mul_le_mul_of_nonneg_right a hw]
    · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge a)) (sub_nonneg.mpr room)]
  have l := Real.log_le_log (by positivity) h
  rw [Real.log_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at l
  norm_num at l
  linarith

theorem p4Q2PZ37BMS_clock (a k D : ℝ) (n : ℕ) (ha : 0 < a) (hk : 0 ≤ k)
    (hd : 0 < D) (mean : 1-9*a/16 ≤ D)
    (time : 5*k*(n:ℝ)*a ≤ 1) (low : Real.log 31 ≤ 2*(n:ℝ)*(-Real.log D)) :
    40*k*(1-9*a/16)*Real.log 31 ≤ 9 := by
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr hd)
  rw [Real.log_inv] at l
  have e := mul_le_mul_of_nonneg_left l hd.le
  rw [mul_sub,mul_inv_cancel₀ hd.ne',mul_one] at e
  have p : 0 ≤ Real.log 31 := Real.log_nonneg (by norm_num)
  have b : D * Real.log 31 ≤ 2*(n:ℝ)*(9*a/16) := by
    linarith [mul_le_mul_of_nonneg_left low hd.le,
      mul_le_mul_of_nonneg_left (show D * -Real.log D ≤ 9*a/16 by linarith)
        (show 0 ≤ 2*(n:ℝ) by positivity)]
  apply le_of_mul_le_mul_left _ ha
  apply mul_le_mul_of_nonneg_left _ ha.le
  linarith [mul_le_mul_of_nonneg_left b hk,mul_le_mul_of_nonneg_right mean (mul_nonneg hk p)]

theorem p4Q2PZ37BMS_asymptotic (a : ℕ → ℝ) (k : ℝ) (lim : Tendsto a atTop (𝓝 0))
    (bound : ∀ i, 40*k*(1-9*a i/16)*Real.log 31 ≤ 9) :
    k ≤ 9/(40*Real.log 31) := by
  have t : Tendsto (fun i => 40*k*(1-9*a i/16)*Real.log 31) atTop
      (𝓝 (40*k*(1-9*(0:ℝ)/16)*Real.log 31)) := by
    exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      ((tendsto_const_nhds.mul lim).div_const 16))).mul tendsto_const_nhds
  have h := le_of_tendsto t (Eventually.of_forall bound)
  have p : 0 < Real.log 31 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ (by positivity : 0 < 40*Real.log 31)).mpr
  linarith

theorem p4Q2PZ37BMS_policy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (H B : E →ₗ[ℝ] E)
    (coer : ∀ x, ‖x‖^2 ≤ ⟪H x,x⟫_ℝ) :
    ∃ K : E →ₗ[ℝ] E, ∀ z, H (K z) = -B z := by
  have inj : Function.Injective H := by
    intro x y h
    obtain ⟨w,_,hu⟩ := p4Q2PZ37BMR_solve H (-H y) coer
    exact (hu x (h.trans (neg_neg (H y)).symm)).trans (hu y (neg_neg (H y)).symm).symm
  let e := LinearEquiv.ofBijective H ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨e.symm.toLinearMap.comp (-B),fun z => ?_⟩
  exact e.apply_symm_apply (-B z)

theorem p4Q2PZ37BMS_minimum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (H B K : E →ₗ[ℝ] E) (q : E → ℝ)
    (symm : ∀ x y, ⟪H x,y⟫_ℝ = ⟪H y,x⟫_ℝ)
    (coer : ∀ x, ‖x‖^2 ≤ ⟪H x,x⟫_ℝ) (law : ∀ z, H (K z) = -B z)
    (z v : E) : q z + ⟪B z,K z⟫_ℝ + ‖v-K z‖^2 ≤
      q z + 2*⟪B z,v⟫_ℝ + ⟪H v,v⟫_ℝ := by
  obtain ⟨w,hw,h⟩ := p4Q2PZ37BMR_feedback H (B z) (q z) symm coer
  obtain ⟨u,_,hu⟩ := p4Q2PZ37BMR_solve H (B z) coer
  rw [(hu (K z) (law z)).trans (hu w hw).symm]
  exact h v

theorem p4Q2PZ37BMS_moments (a D E b r : ℝ) (ha : 0 < a)
    (id : r = E-2*(1-a/2)*D+(1-a/2)^2) (small : r ≤ a^2/256)
    (var : D^2 ≤ E)
    (obs : a^2*b = a*(1+1/4)*(1-D)-(1-2*D+E)-(1/4)*a^2) :
    1/10 < b ∧ 1-9*a/16 ≤ D := by
  have h : (D-(1-a/2))^2 ≤ a^2/256 := by linarith
  exact ⟨p4Q2PZ37BMR_band a D E b ha h (by nlinarith [sq_nonneg (D-(1-a/2))]) obs,
    by nlinarith⟩

theorem p4Q2PZ37BMS_haar {X : Type} [MeasurableSpace X] (μ : Measure X)
    (τ : X ≃ᵐ X) (pres : MeasurePreserving τ μ μ) (f g A : X → ℝ)
    (odd : ∀ x, f (τ x) = -f x) (even : ∀ x, g (τ x) = g x)
    (face : ∀ x, A (τ x) = A x) :
    (∫ x, f x*(g x*Real.exp (A x)) ∂μ) = 0 := by
  exact p4Q2PZ37BMR_weight μ f g (fun x => Real.exp (A x)) τ odd even
    (fun x => congrArg Real.exp (face x)) (fun F => pres.integral_comp τ.measurableEmbedding F)

theorem p4Q2PZ37BMS_resistance (S d α : ℕ → ℝ) (R : ℝ) (n : ℕ)
    (hR : 0 < R) (total : (∑ i ∈ Finset.range n, d i) = R)
    (unit : ∀ i < n, S i*d i = 1)
    (split : ∀ i < n, α i-α (i+1) = d i/R) :
    (∑ i ∈ Finset.range n, S i*(α i-α (i+1))^2) = 1/R := by
  calc
    _ = ∑ i ∈ Finset.range n, d i/R^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [split i h,div_pow,← mul_div_assoc,pow_two (d i),← mul_assoc,unit i h,one_mul]
    _ = 1/R := by rw [← Finset.sum_div,total]; field_simp

theorem p4Q2PZ37BMS_fee (W α : ℕ → ℝ) (a : ℝ) (n : ℕ) (ha : 0 ≤ a)
    (budget : (n:ℝ)*a ≤ 4)
    (amp : ∀ i < n, |α (i+1)| ≤ 1)
    (vel : ∀ i < n, W i ≤ (a/400)*(α (i+1))^2) :
    (∑ i ∈ Finset.range n, W i) ≤ 1/100 := by
  have h : (∑ i ∈ Finset.range n, W i) ≤ ∑ _i ∈ Finset.range n, a/400 := by
    apply Finset.sum_le_sum
    intro i hi
    have p := Finset.mem_range.mp hi
    have q := abs_le.mp (amp i p)
    exact (vel i p).trans (mul_le_of_le_one_right (by positivity) (by nlinarith [q.1,q.2]))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  linarith

theorem p4Q2PZ37BMS_derivative (u x y e : ℕ → ℝ) (D C ε : ℝ) (n : ℕ)
    (point : ∀ i < n, |u i| ≤ 2*x i*y i + |e i|)
    (energy : (∑ i ∈ Finset.range n, x i*y i) ≤ D*C)
    (err : (∑ i ∈ Finset.range n, |e i|) ≤ ε) :
    (∑ i ∈ Finset.range n, |u i|) ≤ 2*D*C+ε := by
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i hi => point i (Finset.mem_range.mp hi))
  simp only [mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith

theorem p4Q2PZ37BMS_joint (S W : ℕ → ℝ) (n : ℕ) (I A v T D C ε a R : ℝ)
    (time : (n:ℝ)*a ≤ 4) (room : 49 ≤ R)
    (score : (∑ i ∈ Finset.range n, S i) = 1/R)
    (fees : (∑ i ∈ Finset.range n, W i) ≤ 1/100)
    (info : I ≤ ∑ i ∈ Finset.range n, S i) (fee : ∀ i, 0 ≤ W i)
    (acc : A ≤ 2*D*C+ε) (speed : v ≤ C) (cost : T ≤ 16*A+9*(5/4*v)) :
    5*(1/20:ℝ)*(n:ℝ)*a ≤ 1 ∧ I + (∑ i ∈ Finset.range n, W i) ≤ 1/30 ∧
    I ≤ 1/30 ∧ T ≤ 32*D*C+16*ε+45/4*C := by
  let U := fun j => (∑ i ∈ Finset.range n, (S i+W i)) - ∑ i ∈ Finset.range j, (S i+W i)
  apply p4Q2PZ37BMR_path U S W n I A v T D C ε (1/20) a (by linarith) _ _ _ info fee acc speed cost
  · intro i _
    dsimp [U]
    rw [Finset.sum_range_succ]
    linarith
  · simp [U]
  · have h : 1/R ≤ (1:ℝ)/49 := one_div_le_one_div_of_le (by norm_num) room
    simp only [U,Finset.range_zero,Finset.sum_empty,Finset.sum_add_distrib]
    linarith

theorem p4Q2PZ37BMS_axes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → ℕ → E) (m L : ℝ) (hm : 0 < m)
    (orth : ∀ n, ∀ i < 4, ∀ j < i, ⟪x n j,x n i⟫_ℝ = 0)
    (iso : ∀ n, ∀ i < 4, ‖x n i‖ = ‖x n 0‖)
    (seed : ∀ n, m ≤ ‖x n 0‖^2)
    (lim : Tendsto (fun n => ‖∑ i ∈ Finset.range 4, x n i‖^2) atTop (𝓝 L)) :
    0 < L := by
  exact p4Q2PZ37BMR_limit x m L hm orth (fun n i hi => by rw [iso n i hi]; exact seed n) lim

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_stride
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_fisher
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_log
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_clock
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_asymptotic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_policy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_minimum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_resistance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_fee
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_derivative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMS_axes
