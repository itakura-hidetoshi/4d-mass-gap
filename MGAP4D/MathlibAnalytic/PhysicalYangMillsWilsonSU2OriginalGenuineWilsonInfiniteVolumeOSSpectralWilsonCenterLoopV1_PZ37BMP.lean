import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBandWitnessV1_PZ37BMO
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

theorem p4Q2PZ37BMP_center {X : Type} [MeasurableSpace X] (μ : Measure X)
    (g : X → ℝ) (flip : X → X) (odd : ∀ x, g (flip x) = -g x)
    (inv : (∫ x, g (flip x) ∂μ) = ∫ x, g x ∂μ) :
    (∫ x, g x ∂μ) = 0 := by
  simp_rw [odd] at inv
  rw [integral_neg] at inv
  linarith

theorem p4Q2PZ37BMP_trace (x y z : ℝ) (hz : z^2 ≤ 1) :
    1-((1-x^2)*(1-y^2)-(x*y-z)^2) ≤ 2*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (x+y*z),sq_nonneg z,
    mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hz)]

theorem p4Q2PZ37BMP_pick (x y z D : ℝ) (small : D ≤ 1/2)
    (tr : 1-D ≤ 2*(x+y+z)) : 1/12 ≤ x ∨ 1/12 ≤ y ∨ 1/12 ≤ z := by
  by_contra! h
  obtain ⟨h₁,h₂,h₃⟩ := h
  linarith

theorem p4Q2PZ37BMP_strip {G : Type} [Group G] [MetricSpace G]
    (left : ∀ u v w : G, dist (u*v) (u*w) = dist v w)
    (right : ∀ u v w : G, dist (v*u) (w*u) = dist v w)
    (x y : ℕ → G) (n : ℕ) :
    dist ((List.range n).map x).prod ((List.range n).map y).prod ≤
      ∑ i ∈ Finset.range n, dist (x i) (y i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_append,List.prod_append,List.prod_append,
      Finset.sum_range_succ]
    simp only [List.map_singleton,List.prod_singleton]
    exact (dist_triangle _ (((List.range n).map y).prod*x n) _).trans
      (by rw [right,left]; exact add_le_add ih le_rfl)

theorem p4Q2PZ37BMP_seed (a β Y Z M : ℝ) (ha : 0 < a) (hb : 0 < β)
    (mass : 1/12 ≤ Z) (energy : β*(a*Z*M) ≤ 4*Y)
    (box : 384*Y ≤ a*β) : M ≤ 1/8 := by
  have h : 0 < Z := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < β*a*Z by positivity)
  linarith only [energy,box,mul_le_mul_of_nonneg_left mass (mul_pos ha hb).le]

theorem p4Q2PZ37BMP_moments (a δ C D E b : ℝ) (ha : 0 < a)
    (formula : b = (1+δ)*((C-D)/a)-(C-2*D+E)/a^2-δ*C) :
    a^2*b = a*(1+δ)*(C-D)-(C-2*D+E)-δ*a^2*C := by
  rw [formula]
  field_simp

theorem p4Q2PZ37BMP_interval (a δ C D E c d e u v w : ℝ)
    (hc : |C-c| ≤ u) (hd : |D-d| ≤ v) (he : |E-e| ≤ w)
    (p : 0 ≤ (1-a)*(1-a*δ)) (q : 0 ≤ 2-a*(1+δ))
    (check : (1-a)*(1-a*δ)*(c+u)+(e+w) < (2-a*(1+δ))*(d-v)) :
    0 < a*(1+δ)*(C-D)-(C-2*D+E)-δ*a^2*C := by
  have l : C ≤ c+u := by linarith [(abs_le.mp hc).2]
  have j : d-v ≤ D := by linarith [(abs_le.mp hd).1]
  have k : E ≤ e+w := by linarith [(abs_le.mp he).2]
  linarith only [check,k,mul_le_mul_of_nonneg_left l p,mul_le_mul_of_nonneg_left j q]

theorem p4Q2PZ37BMP_step (a γ δ Z M Y b N : ℝ)
    (ha : 0 < a) (hg : 0 < γ) (hd : 0 ≤ δ) (cap : 4*δ ≤ γ)
    (mass : 1/2 ≤ Z) (gap : γ*Z ≤ M)
    (form : b = (1+δ)*M-Y-δ*Z)
    (drop : a*Y ≤ 2*(M-N)) (miss : b ≤ γ/8) :
    a*M ≤ 4*(M-N) ∧ a*γ ≤ 8*(M-N) := by
  have u : γ/2 ≤ M := by linarith [mul_le_mul_of_nonneg_left mass hg.le]
  have h : M ≤ 2*Y := by
    linarith only [gap,form,miss,u,mul_nonneg hd (show 0 ≤ M by linarith),
      mul_le_mul_of_nonneg_right cap (show 0 ≤ Z by linarith)]
  have t := mul_le_mul_of_nonneg_left h ha.le
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_left u ha.le]

theorem p4Q2PZ37BMP_survive (Z M b : ℕ → ℝ) (a γ : ℝ) (n : ℕ)
    (start : Z 0 = 1) (slow : M 0 ≤ 1/8) (pos : ∀ i, 0 ≤ M i)
    (loss : ∀ i, Z i-Z (i+1) ≤ a*M i)
    (step : ∀ i, 1/2 ≤ Z i → b i ≤ γ/8 →
      a*M i ≤ 4*(M i-M (i+1)) ∧ a*γ ≤ 8*(M i-M (i+1)))
    (miss : ∀ i < n, b i ≤ γ/8) :
    1/2+4*M n ≤ Z n ∧ (n:ℝ)*a*γ+8*M n ≤ 1 := by
  induction n with
  | zero => norm_num; constructor <;> linarith
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (fun i hi => miss i (by omega))
    obtain ⟨u,v⟩ := step n (by linarith [pos n]) (miss n (by omega))
    rw [Nat.cast_succ]
    constructor <;> linarith [loss n]

theorem p4Q2PZ37BMP_hit (Z M b : ℕ → ℝ) (a γ : ℝ) (N : ℕ)
    (start : Z 0 = 1) (slow : M 0 ≤ 1/8) (pos : ∀ i, 0 ≤ M i)
    (loss : ∀ i, Z i-Z (i+1) ≤ a*M i)
    (step : ∀ i, 1/2 ≤ Z i → b i ≤ γ/8 →
      a*M i ≤ 4*(M i-M (i+1)) ∧ a*γ ≤ 8*(M i-M (i+1)))
    (long : 1 < (N:ℝ)*a*γ) :
    ∃ i < N, γ/8 < b i ∧ 1/2+4*M i ≤ Z i := by
  by_contra! h
  have miss : ∀ i < N, b i ≤ γ/8 := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have k := p4Q2PZ37BMP_survive Z M b a γ i start slow pos loss step
        (fun j hj => ih j hj (by omega))
      exact le_of_not_gt (fun t => (not_lt_of_ge k.1) (h i hi t))
  have t := (p4Q2PZ37BMP_survive Z M b a γ N start slow pos loss step miss).2
  linarith [pos N]

theorem p4Q2PZ37BMP_mass (Z M : ℕ → ℝ) (a : ℝ) (r n : ℕ)
    (ha : 0 ≤ a) (enough : 1/2+4*M r ≤ Z r) (pos : 0 ≤ M r)
    (time : (n:ℝ)*a ≤ 4)
    (loss : ∀ i, Z i-Z (i+1) ≤ a*M i) (mono : ∀ i, M (i+1) ≤ M i) :
    1/2 ≤ Z (r+n) := by
  have h : ∀ j : ℕ, M (r+j) ≤ M r ∧ Z r-(j:ℝ)*a*M r ≤ Z (r+j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show r+j.succ = r+j+1 from rfl,Nat.cast_succ]
      refine ⟨(mono (r+j)).trans ih.1,?_⟩
      have u := mul_le_mul_of_nonneg_left ih.1 ha
      linarith only [ih.2,loss (r+j),u]
  linarith only [(h n).2,enough,mul_le_mul_of_nonneg_right time pos]

theorem p4Q2PZ37BMP_smooth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (a Z M Y W : ℝ)
    (norm : Z = ‖u‖^2) (first : M = ⟪u,v⟫_ℝ) (second : Y = ‖v‖^2)
    (next : W = ‖u-(a/2) • v‖^2) :
    Z-W = a*M-a^2*Y/4 := by
  rw [norm,first,second,next,norm_sub_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem p4Q2PZ37BMP_drop (a M Y R N : ℝ) (ha : 0 ≤ a)
    (top : a*R ≤ 2*Y) (next : N = M-a*Y+a^2*R/4) :
    a*Y ≤ 2*(M-N) := by
  linarith only [next,mul_le_mul_of_nonneg_left top ha]

theorem p4Q2PZ37BMP_normalize {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (g : E) (δ v b : ℝ)
    (ord : δ < 1) (hv : 0 < v) (hit : 0 < b)
    (sym : ∀ x y, ⟪x,B y⟫_ℝ = ⟪B x,y⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ)
    (band : v^2*b ≤ (1-δ)*(1*‖g+B g‖^2-⟪g+B g,B (g+B g)⟫_ℝ))
    (mass : 1/2 ≤ ‖g‖^2) :
    1/2 ≤ ‖g+B g‖^2 ∧ ‖g+B g‖^2 ≤ 2*⟪g,g+B g⟫_ℝ ∧
      ⟪g+B g,B (g+B g)⟫_ℝ < ‖g+B g‖^2 := by
  have h := p4Q2PZ37BMO_low B g δ 1 v b ord le_rfl hv hit sym pos band
  refine ⟨?_,h.2.1,by simpa using h.2.2⟩
  rw [norm_add_sq_real]
  linarith [pos g,sq_nonneg ‖B g‖]

theorem p4Q2PZ37BMP_shift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s w u : E) (a b : ℝ) (lift : s+w = 0) :
    a • s+b • (w+u) = (a-b) • s+b • u := by
  have e : w = -s := by
    calc
      _ = -s+(s+w) := by abel
      _ = -s := by rw [lift,add_zero]
  rw [e,smul_add,smul_neg,sub_smul]
  abel

theorem p4Q2PZ37BMP_orthogonal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℕ → E) (w : ℕ → ℝ) (n : ℕ)
    (orth : ∀ i < n, ∀ j < i, ⟪s j,s i⟫_ℝ = 0) :
    ‖∑ i ∈ Finset.range n, w i • s i‖^2 =
      ∑ i ∈ Finset.range n, (w i)^2*‖s i‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ⟪∑ i ∈ Finset.range n, w i • s i,w n • s n⟫_ℝ = 0 := by
      rw [sum_inner]
      apply Finset.sum_eq_zero
      intro j hj
      rw [real_inner_smul_left,real_inner_smul_right,orth n (by omega) j
        (Finset.mem_range.mp hj),mul_zero,mul_zero]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,norm_add_sq_real,h,
      ih (fun i hi => orth i (by omega)),norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring

theorem p4Q2PZ37BMP_harmonic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℕ → E) (n : ℕ) (R : ℝ)
    (orth : ∀ i < n, ∀ j < i, ⟪s j,s i⟫_ℝ = 0)
    (pos : ∀ i < n, 0 < ‖s i‖^2)
    (mass : R = ∑ i ∈ Finset.range n, (‖s i‖^2)⁻¹) (hr : 0 < R) :
    (∑ i ∈ Finset.range n, (‖s i‖^2)⁻¹/R) = 1 ∧
    ‖∑ i ∈ Finset.range n, ((‖s i‖^2)⁻¹/R) • s i‖^2 = 1/R := by
  constructor
  · rw [← Finset.sum_div,← mass,div_self hr.ne']
  · rw [p4Q2PZ37BMP_orthogonal s (fun i => (‖s i‖^2)⁻¹/R) n orth]
    calc
      _ = ∑ i ∈ Finset.range n, (‖s i‖^2)⁻¹/R^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hp := pos i (Finset.mem_range.mp hi)
        field_simp
      _ = 1/R := by rw [← Finset.sum_div,← mass]; field_simp

theorem p4Q2PZ37BMP_linear (S : ℕ → ℝ) (n : ℕ) (a K : ℝ)
    (ha : 0 < a) (hk : 0 < K) (pos : ∀ i < n, 0 < S i)
    (bound : ∀ i < n, a*S i ≤ K) :
    (n:ℝ)*a/K ≤ ∑ i ∈ Finset.range n, (S i)⁻¹ := by
  have h := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
    show a/K ≤ (S i)⁻¹ from by
      have hp := pos i (Finset.mem_range.mp hi)
      have hb := bound i (Finset.mem_range.mp hi)
      have hq : 0 < a/K := div_pos ha hk
      have h1 : S i ≤ K/a := (le_div_iff₀ ha).mpr (by linarith only [hb])
      have h2 := mul_le_mul_of_nonneg_right h1 hq.le
      apply le_of_mul_le_mul_left _ hp
      rw [mul_inv_cancel₀ hp.ne']
      exact h2.trans_eq (by field_simp))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc] at h
  exact h

theorem p4Q2PZ37BMP_defect {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s e : E) (R ε : ℝ) (hs : ‖s‖^2 = 1/R) (he : ‖e‖^2 ≤ ε) :
    ‖s+e‖^2 ≤ 2/R+2*ε := by
  have h := sq_nonneg ‖s-e‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  rw [show (2:ℝ)/R = 2*(1/R) by ring]
  linarith

theorem p4Q2PZ37BMP_time (a k K : ℝ) (ha : 0 < a) (hk : 0 < k)
    (small : 5*k*a ≤ 1) (budget : 5*k*(60*K+a) ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 60*K < (n:ℝ)*a ∧ 5*k*((n:ℝ)*a) ≤ 1 := by
  obtain ⟨n,hn,h,j⟩ := p4Q2PZ37BMK_time a k ha hk small
  refine ⟨n,hn,?_,h⟩
  by_contra! e
  linarith only [budget,j,mul_le_mul_of_nonneg_left e hk.le]

theorem p4Q2PZ37BMP_cross (x y z : ℝ) :
    (y^2+z^2)+(z^2+x^2)+(x^2+y^2) = 2*(x^2+y^2+z^2) := by
  ring

theorem p4Q2PZ37BMP_gauge (F U J : ℝ) (orbit : 4*U ≤ J)
    (frame : J ≤ 12*F) : U ≤ 3*F := by
  linarith

theorem p4Q2PZ37BMP_floor (a β F U S p h : ℝ)
    (hb : 0 ≤ β) (gauge : U ≤ 3*F)
    (lower : (1-a)^2/(2*a-a^2) ≤ S) (space : -16*β*U ≤ p)
    (temporal : S-β*U ≤ h) (boch : F = 1-2*U+p+2*h) :
    1+2*((1-a)^2/(2*a-a^2)) ≤ (7+54*β)*F := by
  have e := p4Q2PZ37BMO_obstacle a β F U S p h lower space temporal boch
  linarith only [e,mul_le_mul_of_nonneg_left gauge (show 0 ≤ 2+18*β by positivity)]

theorem p4Q2PZ37BMP_direction {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G V X Y : E) (H L : ℝ) (hu : ‖G‖ ≤ L) (hh : ‖X‖ ≤ H*‖V‖) :
    |⟪X,V⟫_ℝ+⟪G,Y⟫_ℝ| ≤ H*‖V‖^2+L*‖Y‖ := by
  have u := p4Q2PZ37BMO_gradient X V (H*‖V‖) ‖V‖ hh le_rfl
  have v := p4Q2PZ37BMO_gradient G Y L ‖Y‖ hu le_rfl
  exact (abs_add_le _ _).trans (by linarith only [u,v])

theorem p4Q2PZ37BMP_flux {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r s e : E) (K C ε : ℝ) (split : r = s+e) (bound : ‖s‖ ≤ K*C)
    (err : ‖e‖ ≤ ε) : ‖r‖ ≤ K*C+ε := by
  rw [split]
  exact (norm_add_le s e).trans (add_le_add bound err)

theorem p4Q2PZ37BMP_joint (I P R W t A v T H L U D C J : ℝ)
    (info : 60 ≤ R) (fee : 60*W ≤ t) (ht : 0 < t)
    (projection : I ≤ 1/R) (trial : P ≤ 1/R+W/t)
    (velocity : v ≤ L*Real.sqrt U)
    (acc : A ≤ H*U+L*D)
    (bound : H*U+L*D ≤ J) (speed : L*Real.sqrt U ≤ C)
    (cost : T ≤ 16*A+9*(5/4*v)) :
    60*I ≤ 1 ∧ 30*P ≤ 1 ∧ T ≤ 16*J+45/4*C := by
  have d : 1/R ≤ 1/60 := by
    rw [div_le_div_iff₀ (show 0 < R by linarith) (by norm_num : (0:ℝ) < 60)]
    linarith
  have f : W/t ≤ 1/60 := by rw [div_le_iff₀ ht]; linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem p4Q2PZ37BMP_axes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (m r : ℝ)
    (diag : ∀ i < 4, m ≤ ‖x i‖^2)
    (close : ∀ i < 4, ‖x i-x 0‖^2 ≤ r) :
    16*m-24*r ≤ ‖∑ i ∈ Finset.range 4, x i‖^2 := by
  exact p4Q2PZ37BMN_orbit x (x 0) m r diag close

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_pick
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_strip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_seed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_interval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_survive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_hit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_smooth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_normalize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_harmonic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_defect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_direction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMP_axes
