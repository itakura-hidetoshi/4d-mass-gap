import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTerminalCurvatureV1_PZ37BMK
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

theorem p4Q2PZ37BML_parallel {G : Type} [Group G] [MetricSpace G]
    (a b c d : G) :
    (∀ x, dist (a*x*b) (c*x*d) = 0) ↔
      c⁻¹*a = d*b⁻¹ ∧ ∀ x, (c⁻¹*a)*x = x*(c⁻¹*a) := by
  have h : ∀ x, a*x*b = c*x*d ↔ (c⁻¹*a)*x = x*(d*b⁻¹) := by
    intro x
    constructor
    · intro e
      calc
        _ = c⁻¹*(a*x*b)*b⁻¹ := by group
        _ = _ := by rw [e]; group
    · intro e
      calc
        _ = c*((c⁻¹*a)*x)*b := by group
        _ = _ := by rw [e]; group
  simp only [dist_eq_zero,h]
  constructor
  · intro e
    have u : c⁻¹*a = d*b⁻¹ := by simpa using e 1
    exact ⟨u,fun x => (e x).trans (by rw [u])⟩
  · rintro ⟨u,e⟩ x
    exact (e x).trans (by rw [u])

theorem p4Q2PZ37BML_row (x y : Fin 4 → ℝ) (i : Fin 4) :
    (∑ j : Fin 4, ((if i=j then (1:ℝ) else 0)-x i*x j)*
      ((if i=j then (1:ℝ) else 0)-y i*y j)) =
      1-x i^2-y i^2+x i*y i*(∑ j : Fin 4, x j*y j) := by
  have e : ∀ j : Fin 4, ((if i=j then (1:ℝ) else 0)-x i*x j)*
      ((if i=j then (1:ℝ) else 0)-y i*y j) =
      (if j=i then 1-x i^2-y i^2 else 0)+x i*y i*(x j*y j) := by
    intro j
    by_cases h : i = j
    · subst j
      simp
      ring
    · rw [if_neg h,if_neg (Ne.symm h)]
      ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  simp

theorem p4Q2PZ37BML_trace (x y : Fin 4 → ℝ)
    (hx : ∑ i, x i^2 = 1) (hy : ∑ i, y i^2 = 1) :
    2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ((if i=j then (1:ℝ) else 0)-x i*x j)*
      ((if i=j then (1:ℝ) else 0)-y i*y j) := by
  simp_rw [p4Q2PZ37BML_row]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hx,hy,
    ← Finset.sum_mul]
  have z : (∑ _i : Fin 4, (1:ℝ)) = 4 := by norm_num
  rw [z]
  linarith only [sq_nonneg (∑ i, x i*y i)]

theorem p4Q2PZ37BML_axis (κ z v a b : ℝ) (hk : 0 ≤ κ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (trans : 1 ≤ (4+κ)*z) (ax : 3*z ≤ (3+2*κ)*v) :
    3*z*a+(1-z)*b ≤ (3+2*κ)*(v*a+z*b) := by
  have p := (p4Q2PZ37BMG_axis κ z v hk trans ax).2
  have hz : 0 ≤ z := le_trans (by positivity) p
  have e : 1-z ≤ (3+2*κ)*z := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right ax ha,mul_le_mul_of_nonneg_right e hb]

theorem p4Q2PZ37BML_variance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s u v : E) (hu : ⟪s,u⟫_ℝ = 0) (hv : ⟪s,v⟫_ℝ = 0) (cross : ⟪u,v⟫_ℝ = 0) :
    ‖u‖^2+‖v‖^2 ≤ ‖s+(u+v)‖^2 := by
  rw [norm_add_sq_real,inner_add_right,hu,hv,norm_add_sq_real,cross]
  linarith [sq_nonneg ‖s‖]

theorem p4Q2PZ37BML_three {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v w : E) :
    ‖u+v+w‖^2 ≤ 3*(‖u‖^2+‖v‖^2+‖w‖^2) := by
  have a := sq_nonneg ‖u-v‖
  have b := sq_nonneg ‖v-w‖
  have c := sq_nonneg ‖u-w‖
  rw [norm_sub_sq_real] at a b c
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left]
  linarith

theorem p4Q2PZ37BML_discount {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s u v w : E) (J L : ℝ) (sum : J = ‖u‖^2+‖v‖^2+‖w‖^2)
    (ip : ⟪s,u+v+w⟫_ℝ = -J) (price : 2*L ≤ J) :
    ‖s+(2/7:ℝ) • (u+v+w)‖^2+(2/7:ℝ)^2*L ≤ ‖s‖^2-2/7*J := by
  have h := p4Q2PZ37BML_three u v w
  rw [norm_add_sq_real,real_inner_smul_right,ip,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith

theorem p4Q2PZ37BML_uniform (β Z A J S P : ℝ) (hb : 1 ≤ β)
    (ha : 0 ≤ A) (hj : 0 ≤ J) (proj : 2*β^2*Z ≤ (4+6*β)*A)
    (rev : A ≤ (3+12*β)*J) (gain : P ≤ S-2/7*J) :
    2/525*Z ≤ S-P := by
  have bp : 0 < β := by linarith
  have a : 2*β^2*Z ≤ 10*β*A := by nlinarith
  have j : A ≤ 15*β*J := by nlinarith
  have h : Z ≤ 75*J := by
    apply le_of_mul_le_mul_left _ (show 0 < β^2 by positivity)
    linarith only [a,mul_le_mul_of_nonneg_left j (show 0 ≤ β by linarith)]
  linarith

theorem p4Q2PZ37BML_matrix {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪x,D y⟫_ℝ = ⟪D x,y⟫_ℝ)
    (b u w : E) (eqn : D u = b) :
    ⟪w,D w⟫_ℝ-2*⟪b,w⟫_ℝ = -⟪b,u⟫_ℝ+⟪w-u,D (w-u)⟫_ℝ := by
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,sym u w,eqn,
    real_inner_comm b w,real_inner_comm b u]
  ring

theorem p4Q2PZ37BML_barrier {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪x,D y⟫_ℝ = ⟪D x,y⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪x,D x⟫_ℝ) (b u : E) (eqn : D u = b) (p c K : ℝ) :
    p-2*(c-⟪b,u⟫_ℝ) ≤ K ↔
      ∀ w, 0 ≤ K-p+2*c+2*(⟪w,D w⟫_ℝ-2*⟪b,w⟫_ℝ) := by
  constructor
  · intro h w
    linarith only [h,p4Q2PZ37BML_matrix D sym b u w eqn,pos (w-u)]
  · intro h
    have e := h u
    rw [eqn,real_inner_comm b u] at e
    linarith

theorem p4Q2PZ37BML_error {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u r : E) (d : ℝ) (hd : 0 < d) (coerc : d*‖u‖^2 ≤ ⟪u,r⟫_ℝ) :
    ⟪u,r⟫_ℝ ≤ ‖r‖^2/d := by
  have h := sq_nonneg ‖d • u-r‖
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  rw [le_div_iff₀ hd]
  linarith only [h,mul_le_mul_of_nonneg_left coerc hd.le]

theorem p4Q2PZ37BML_pass (P Q U : ℕ → ℝ) (n : ℕ)
    (tail : 2/525*U n ≤ P n-Q n)
    (step : ∀ i < n, P (i+1)-Q (i+1) ≤ P i-Q i) :
    2/525*U n ≤ P 0-Q 0 := by
  have h : ∀ j ≤ n, P j-Q j ≤ P 0-Q 0 := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih =>
      intro hj
      exact (step j hj).trans (ih (by omega))
  exact tail.trans (h n le_rfl)

theorem p4Q2PZ37BML_reach (U L : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, U i-U (i+1) ≤ L i) :
    U 0-(∑ i ∈ Finset.range n, L i) ≤ U n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih (fun i hi => step i (by omega)),step n (by omega)]

theorem p4Q2PZ37BML_window (P Q U : ℕ → ℝ) (L : ℕ → ℝ) (n : ℕ)
    (tail : 2/525*U n ≤ P n-Q n)
    (step : ∀ i < n, P (i+1)-Q (i+1) ≤ P i-Q i)
    (loss : ∀ i < n, U i-U (i+1) ≤ L i)
    (price : P 0 ≤ 1/30+2/525*(U 0-∑ i ∈ Finset.range n, L i)) :
    30*Q 0 ≤ 1 := by
  linarith only [p4Q2PZ37BML_pass P Q U n tail step,
    p4Q2PZ37BML_reach U L n loss,price]

theorem p4Q2PZ37BML_same {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (g : E) (sym : ∀ x y, ⟪x,B y⟫_ℝ = ⟪B x,y⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ)
    (low : ‖B g‖^2+⟪B g,B (B g)⟫_ℝ ≤ ‖g‖^2+⟪g,B g⟫_ℝ)
    (mass : 0 < ‖g‖) :
    0 < ‖g+B g‖ ∧ ‖g+B g‖^2 ≤ 2*⟪g,g+B g⟫_ℝ ∧
    ⟪g+B g,B (g+B g)⟫_ℝ ≤ ‖g+B g‖^2 := by
  have h := p4Q2PZ37BMK_moments B g sym pos low
  have d := (p4Q2PZ37BMJ_response g (B g) (pos g) h.1).1
  exact ⟨by nlinarith [norm_nonneg (g+B g)],h.2,(p4Q2PZ37BMJ_reverse B g sym).mpr low⟩

theorem p4Q2PZ37BML_cost (F U p h P q K A v T H L R d lo hi : ℝ)
    (boch : F = 1-2*U+p+2*h) (split : P = h+q) (left : lo ≤ q)
    (right : q ≤ hi) (cap : 30*(h+hi) ≤ 1) (signed : p-2*lo ≤ K)
    (hu : 0 ≤ U) (hd : 0 < d) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (acc : d*A ≤ H*R^2+L*(R*Real.sqrt F)) (vel : d*v ≤ L*R)
    (cost : T ≤ 16*A+9*(5/4*v)) :
    30*P ≤ 1 ∧ T ≤ (16*(H*R^2+L*(R*Real.sqrt (16/15+K)))+45/4*L*R)/d := by
  have e : 30*P ≤ 1 := by linarith
  exact ⟨e,p4Q2PZ37BMK_cost F U p h P q K A v T H L R d boch split e
    (by linarith) hu hd hl hr acc vel cost⟩

theorem p4Q2PZ37BML_axes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (g δ : ℝ) (hg : δ < 8/3*g)
    (diag : ∀ i < 4, g ≤ ‖x i‖^2)
    (pair : ∀ i < 4, ∀ j < i, ‖x j-x i‖^2 ≤ δ) :
    0 < ‖∑ i ∈ Finset.range 4, x i‖^2 := by
  have u := p4Q2PZ37BMK_axes x 4 g (δ/2-g) diag (by
    intro i hi j hj
    have h := pair i hi j hj
    rw [norm_sub_sq_real] at h
    linarith [diag i hi,diag j (by omega)])
  norm_num at u
  linarith

theorem p4Q2PZ37BML_integrate {X : Type} [MeasurableSpace X] (μ : Measure X)
    (Z A J S P : X → ℝ) (β : ℝ) (hb : 1 ≤ β)
    (iz : Integrable Z μ) (iscore : Integrable S μ) (ip : Integrable P μ)
    (ha : ∀ x, 0 ≤ A x) (hj : ∀ x, 0 ≤ J x)
    (proj : ∀ x, 2*β^2*Z x ≤ (4+6*β)*A x)
    (rev : ∀ x, A x ≤ (3+12*β)*J x)
    (gain : ∀ x, P x ≤ S x-2/7*J x) :
    2/525*(∫ x, Z x ∂μ) ≤ (∫ x, S x ∂μ)-(∫ x, P x ∂μ) := by
  have v := integral_mono (iz.const_mul (2/525:ℝ)) (iscore.sub ip)
    (fun x => p4Q2PZ37BML_uniform β (Z x) (A x) (J x) (S x) (P x)
      hb (ha x) (hj x) (proj x) (rev x) (gain x))
  change (∫ x, 2/525*Z x ∂μ) ≤ ∫ x, S x-P x ∂μ at v
  rw [integral_const_mul,integral_sub iscore ip] at v
  exact v

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_parallel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_axis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_three
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_discount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_matrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_barrier
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_pass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_reach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_same
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_axes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BML_integrate
