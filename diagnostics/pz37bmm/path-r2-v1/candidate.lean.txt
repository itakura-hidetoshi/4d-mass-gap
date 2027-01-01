import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransverseMatrixV1_PZ37BML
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

theorem p4Q2PZ37BMM_bridge {X : Type} [MeasurableSpace X] (μ : Measure X)
    (h A B V F : X → ℝ) (s t l : ℝ) (hs : s ≠ 0) (hl : l ≠ 0)
    (hp : ∀ y, h y ≠ 0) :
    (∫ y, (A y * Real.exp (V y/2) * h y/(l*s)) *
      (B y * Real.exp (V y/2) * t/(l*h y)) * F y ∂μ) =
      t/(l^2*s) * ∫ y, A y*B y*Real.exp (V y)*F y ∂μ := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have he : Real.exp (V y/2)*Real.exp (V y/2) = Real.exp (V y) := by
    rw [← Real.exp_add,show V y/2+V y/2 = V y by ring]
  rw [← he]
  have hy := hp y
  field_simp

theorem p4Q2PZ37BMM_pair {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (a f : X → ℝ) (b g : Y → ℝ) :
    (∫ x, (∫ y, a x*b y*(f x*g y) ∂ν) ∂μ) =
      (∫ x, a x*f x ∂μ)*(∫ y, b y*g y ∂ν) := by
  have h : ∀ x y, a x*b y*(f x*g y) = (a x*f x)*(b y*g y) := by
    intros; ring
  simp_rw [h,integral_const_mul]
  rw [integral_mul_const]

theorem p4Q2PZ37BMM_incidence (W : Fin 3 → ℝ) (β Z A : ℝ)
    (count : ∑ i, W i = 2*Z)
    (bound : ∀ i, 2*β^2*W i ≤ (4+6*β)*A) :
    4/3*β^2*Z ≤ (4+6*β)*A := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.mul_sum,count,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  linarith

theorem p4Q2PZ37BMM_gain {X : Type} [MeasurableSpace X] (μ : Measure X)
    (Z A J S P : X → ℝ) (β : ℝ) (hb : 1 ≤ β)
    (iz : Integrable Z μ) (iscore : Integrable S μ) (ip : Integrable P μ)
    (ha : ∀ x, 0 ≤ A x) (hj : ∀ x, 0 ≤ J x)
    (proj : ∀ x, 4/3*β^2*Z x ≤ (4+6*β)*A x)
    (rev : ∀ x, A x ≤ (3+12*β)*J x)
    (gain : ∀ x, P x ≤ S x-2/7*J x) :
    4/1575*(∫ x, Z x ∂μ) ≤ (∫ x, S x ∂μ)-(∫ x, P x ∂μ) := by
  have h := p4Q2PZ37BML_integrate μ (fun x => 2/3*Z x) A J S P β hb
    (iz.const_mul (2/3:ℝ)) iscore ip ha hj (fun x => by linarith only [proj x]) rev gain
  rw [integral_const_mul] at h
  linarith

theorem p4Q2PZ37BMM_skew {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y v : E) (r : ℝ) (orth : ⟪x,v⟫_ℝ = 0) :
    ‖r • x+v‖^2 = r^2*‖x‖^2+‖v‖^2 ∧
    ⟪y,r • x+v⟫_ℝ = r*⟪y,x⟫_ℝ+⟪y-x,v⟫_ℝ := by
  rw [norm_add_sq_real,real_inner_smul_left,orth,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,inner_add_right,real_inner_smul_right,inner_sub_left,orth]
  constructor <;> ring

theorem p4Q2PZ37BMM_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪x,D y⟫_ℝ = ⟪D x,y⟫_ℝ)
    (x w y b ρ : E) (eqn : D w = b+ρ) :
    ‖x‖^2-‖w‖^2 = 2*⟪y,D x-(b+ρ)⟫_ℝ+‖x-D y‖^2-‖w-D y‖^2 := by
  rw [← eqn,inner_sub_right,sym y x,sym y w,norm_sub_sq_real,norm_sub_sq_real,
    real_inner_comm (D y) x,real_inner_comm (D y) w]
  ring

theorem p4Q2PZ37BMM_reach {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : ℕ → E →ₗ[ℝ] E) (x y b ρ : ℕ → E) (n : ℕ)
    (sym : ∀ i, ∀ u v, ⟪u,D i v⟫_ℝ = ⟪D i u,v⟫_ℝ)
    (eqn : ∀ i < n, D i (x (i+1)) = b i+ρ i) :
    ‖x 0‖^2-(∑ i ∈ Finset.range n,
      (2*⟪y i,D i (x i)-(b i+ρ i)⟫_ℝ+‖x i-D i (y i)‖^2)) ≤ ‖x n‖^2 := by
  refine p4Q2PZ37BML_reach (fun i => ‖x i‖^2) _ n ?_
  intro i hi
  exact (p4Q2PZ37BMM_dual (D i) (sym i) (x i) (x (i+1)) (y i) (b i) (ρ i)
    (eqn i hi)).le.trans (sub_le_self _ (sq_nonneg _))

theorem p4Q2PZ37BMM_trial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪x,D y⟫_ℝ = ⟪D x,y⟫_ℝ)
    (b u w : E) (d : ℝ) (hd : 0 < d)
    (coerc : ∀ z, d*‖z‖^2 ≤ ⟪z,D z⟫_ℝ) (eqn : D u = b) :
    ⟪w,D w⟫_ℝ-2*⟪b,w⟫_ℝ+⟪b,u⟫_ℝ ≤ ‖D w-b‖^2/d := by
  have h := p4Q2PZ37BML_error (w-u) (D (w-u)) d hd (coerc _)
  rw [p4Q2PZ37BML_matrix D sym b u w eqn]
  rw [map_sub,eqn] at h ⊢
  linarith

theorem p4Q2PZ37BMM_window (P Q L e : ℕ → ℝ) (U Z I : ℝ) (n : ℕ)
    (reach : U-(∑ i ∈ Finset.range n, L i) ≤ Z)
    (tail : 4/1575*Z ≤ P n-Q n)
    (step : ∀ i < n, P (i+1)-Q (i+1) ≤ P i-Q i+e i)
    (budget : P 0+(∑ i ∈ Finset.range n, e i) ≤
      1/30+4/1575*(U-∑ i ∈ Finset.range n, L i))
    (projection : I ≤ Q 0) : 30*Q 0 ≤ 1 ∧ 30*I ≤ 1 := by
  have h := p4Q2PZ37BML_reach (fun i => Q i-P i) e n (fun i hi => by
    linarith only [step i hi])
  constructor <;> linarith

theorem p4Q2PZ37BMM_block {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (b w : E) (p c K d : ℝ) (hd : 0 < d)
    (coerc : ∀ z, d*‖z‖^2 ≤ ⟪z,D z⟫_ℝ)
    (slack : 2*‖b‖^2 ≤ d*(K-p+2*c)) :
    p-2*(c+⟪w,D w⟫_ℝ-2*⟪b,w⟫_ℝ) ≤ K := by
  have h := sq_nonneg ‖d • w-b‖
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,
    sq_abs,real_inner_comm b w] at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [slack,h,mul_le_mul_of_nonneg_left (coerc w) hd.le]

theorem p4Q2PZ37BMM_local {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪x,D y⟫_ℝ = ⟪D x,y⟫_ℝ)
    (b w y : E) (p c K d : ℝ) (hd : 0 < d)
    (coerc : ∀ z, d*‖z‖^2 ≤ ⟪z,D z⟫_ℝ)
    (slack : 2*‖b-D y‖^2 ≤ d*(K-p+2*(c+⟪y,D y⟫_ℝ-2*⟪b,y⟫_ℝ))) :
    p-2*(c+⟪w,D w⟫_ℝ-2*⟪b,w⟫_ℝ) ≤ K := by
  have h := p4Q2PZ37BMM_block D (b-D y) (w-y) p
    (c+⟪y,D y⟫_ℝ-2*⟪b,y⟫_ℝ) K d hd coerc slack
  simp only [map_sub,inner_sub_left,inner_sub_right] at h
  rw [sym y w,real_inner_comm w (D y),real_inner_comm y (D y)] at h
  linarith

theorem p4Q2PZ37BMM_same {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (g : E) (sym : ∀ x y, ⟪x,B y⟫_ℝ = ⟪B x,y⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ) (mass : 0 < ‖g‖)
    (contract : ‖B g‖ ≤ ‖g‖) (second : ‖B (B g)‖ ≤ ‖B g‖)
    (H L R C : ℝ) (hc : 0 ≤ C) (bound : H*R^2+L*R ≤ C*‖g‖) :
    0 < ‖g+B g‖ ∧ ‖g+B g‖^2 ≤ 2*⟪g,g+B g⟫_ℝ ∧
    ⟪g+B g,B (g+B g)⟫_ℝ ≤ ‖g+B g‖^2 ∧ H*R^2+L*R ≤ C*‖g+B g‖ := by
  have h := pos (g-B g)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,sym g (B g),
    real_inner_self_eq_norm_sq] at h
  have j := sq_nonneg ‖B g-B (B g)‖
  rw [norm_sub_sq_real] at j
  have u : ‖B (B g)‖^2 ≤ ‖B g‖^2 := by nlinarith [norm_nonneg (B (B g))]
  have v : ‖B g‖^2 ≤ ‖g‖^2 := by nlinarith [norm_nonneg (B g)]
  have t := p4Q2PZ37BML_same B g sym pos (by linarith) mass
  have m : ‖g‖ ≤ ‖g+B g‖ := by
    have z := norm_add_sq_real g (B g)
    nlinarith [pos g,sq_nonneg ‖B g‖,norm_nonneg (g+B g)]
  exact ⟨t.1,t.2.1,t.2.2,bound.trans (mul_le_mul_of_nonneg_left m hc)⟩

theorem p4Q2PZ37BMM_time (a k R : ℝ) (n : ℕ)
    (clock : 5*k*((n:ℝ)*a) ≤ 1) (loss : 1-(n:ℝ)*a ≤ R)
    (cap : 31*R^2 ≤ 1) : k < 1/4 := by
  by_contra! h
  have r : R < 1/5 := by nlinarith
  have z : 4/5 < (n:ℝ)*a := by linarith
  nlinarith

theorem p4Q2PZ37BMM_cost {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪x,D y⟫_ℝ = ⟪D x,y⟫_ℝ)
    (b w y : E) (c m : ℝ) (hm : 0 < m)
    (coerc : ∀ z, m*‖z‖^2 ≤ ⟪z,D z⟫_ℝ)
    (F U p h P q K A v T H L R d : ℝ)
    (boch : F = 1-2*U+p+2*h) (split : P = h+q) (cap : 30*P ≤ 1)
    (policy : q = c+⟪w,D w⟫_ℝ-2*⟪b,w⟫_ℝ)
    (slack : 2*‖b-D y‖^2 ≤ m*(K-p+2*(c+⟪y,D y⟫_ℝ-2*⟪b,y⟫_ℝ)))
    (hu : 0 ≤ U) (hd : 0 < d) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (acc : d*A ≤ H*R^2+L*(R*Real.sqrt F)) (vel : d*v ≤ L*R)
    (cost : T ≤ 16*A+9*(5/4*v)) :
    30*P ≤ 1 ∧ T ≤ (16*(H*R^2+L*(R*Real.sqrt (16/15+K)))+45/4*L*R)/d := by
  have s := p4Q2PZ37BMM_local D sym b w y p c K m hm coerc slack
  rw [← policy] at s
  exact p4Q2PZ37BML_cost F U p h P q K A v T H L R d q q boch split le_rfl le_rfl
    (by linarith) s hu hd hl hr acc vel cost

theorem p4Q2PZ37BMM_axes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (g δ : ℝ)
    (diag : ∀ i < 4, g ≤ ‖x i‖^2)
    (pair : ∀ i < 4, ∀ j < i, ‖x j-x i‖^2 ≤ δ) :
    16*g-6*δ ≤ ‖∑ i ∈ Finset.range 4, x i‖^2 := by
  have u := p4Q2PZ37BMK_axes x 4 g (δ/2-g) diag (by
    intro i hi j hj
    have h := pair i hi j hj
    rw [norm_sub_sq_real] at h
    linarith [diag i hi,diag j (by omega)])
  norm_num at u
  linarith

theorem p4Q2PZ37BMM_limit (G A : ℕ → ℝ) (g a m δ c : ℝ)
    (hg : Tendsto G atTop (𝓝 g)) (ha : Tendsto A atTop (𝓝 a))
    (gap : 6*δ < 16*m) (hc : 0 < c)
    (lower : ∀ i, 16*m-6*δ ≤ G i) (coerc : ∀ i, c*G i ≤ A i) :
    0 < g ∧ 0 < a ∧ c*g ≤ a := by
  have h := ge_of_tendsto hg (Eventually.of_forall lower)
  have j : c*g ≤ a := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := c)).mul hg) ha (Eventually.of_forall coerc)
  have p : 0 < g := by linarith
  exact ⟨p,(mul_pos hc p).trans_le j,j⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_bridge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_incidence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_skew
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_reach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_same
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_axes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMM_limit
