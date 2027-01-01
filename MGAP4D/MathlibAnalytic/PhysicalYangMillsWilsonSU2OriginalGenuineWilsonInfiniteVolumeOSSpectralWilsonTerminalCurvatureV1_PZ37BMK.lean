import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalControlV1_PZ37BMJ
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

theorem p4Q2PZ37BMK_equiv {E F : Type} (L : E → F) (R : F → E)
    (u : E → E) (v : F → F) (uniq : Function.Injective L)
    (inv : ∀ b, L (R b) = b) (gauge : ∀ x, L (u x) = v (L x)) (b : F) :
    R (v b) = u (R b) := by
  let e : E ≃ F := Equiv.ofBijective L ⟨uniq,fun y => ⟨R y,inv y⟩⟩
  have idR : R = ⇑e.symm := by
    funext y
    rw [← e.injective.eq_iff,e.apply_symm_apply]
    exact inv y
  have law : ∀ x, e (u x) = v (e x) := gauge
  rw [idR,← e.injective.eq_iff,e.apply_symm_apply,law,e.apply_symm_apply]

theorem p4Q2PZ37BMK_project {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s h d : E) (test : ⟪s,h⟫_ℝ = ‖h‖^2) (center : ⟪d,h⟫_ℝ = 0) :
    ‖s+d‖^2 = ‖h‖^2+‖s+d-h‖^2 ∧ ‖s‖^2 = ‖h‖^2+‖s-h‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,inner_add_left,test,center]
  constructor <;> ring

theorem p4Q2PZ37BMK_terminal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s h d : E) (price : ℝ) (center : ⟪d,h⟫_ℝ = 0)
    (solve : s+d = h) (pos : 0 < ‖s-h‖^2+price) (a : ℝ) :
    ‖s+a • d‖^2+price*a^2 =
      ‖s‖^2-(‖s-h‖^2)^2/(‖s-h‖^2+price)+
      (‖s-h‖^2+price)*(a-‖s-h‖^2/(‖s-h‖^2+price))^2 := by
  have q : s-h = -d := by rw [← solve]; abel
  have w : ‖s-h‖^2 = ‖d‖^2 := by rw [q,norm_neg]
  have v : ⟪s,d⟫_ℝ = -‖s-h‖^2 := by
    rw [← solve,inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm s d] at center
    linarith
  rw [w] at pos
  have e := p4Q2PZ37BMJ_gain s d price pos a
  rw [v,← w] at e
  rw [e]
  ring

theorem p4Q2PZ37BMK_drop (S J H L P : ℝ) (eq : S = H+J)
    (pos : 0 < J+L)
    (trial : P ≤ S-J^2/(J+L)) :
    P ≤ H+L ∧ P ≤ S := by
  have e : S-J^2/(J+L) ≤ H+L := by
    have u : S-(H+L) ≤ J^2/(J+L) := by
      rw [le_div_iff₀ pos]
      subst S
      nlinarith [sq_nonneg L]
    linarith
  exact ⟨trial.trans e,trial.trans (sub_le_self _ (div_nonneg (sq_nonneg _) pos.le))⟩

theorem p4Q2PZ37BMK_cancel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s w : E) (c h k p : ℝ) (score : ‖s‖^2 = c+h)
    (cross : ⟪s,w⟫_ℝ = -c) (ward : ‖w‖^2 = c-p-k) (a b : ℝ) :
    ‖a • s+b • w‖^2+b^2*k = a^2*h+c*(a-b)^2-b^2*p := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,cross,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs,score,ward]
  ring

theorem p4Q2PZ37BMK_telescope (h c p a J : ℕ → ℝ) (n : ℕ)
    (step : ∀ i, J i+(a (i+1))^2*h (i+1) =
      (a i)^2*h i+c i*(a i-a (i+1))^2-(a (i+1))^2*p (i+1)) :
    (∑ i ∈ Finset.range n, J i)+(a n)^2*h n = (a 0)^2*h 0+
      ∑ i ∈ Finset.range n, (c i*(a i-a (i+1))^2-(a (i+1))^2*p (i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith only [ih,step n]

theorem p4Q2PZ37BMK_bellman (c h k p q fee a : ℝ) (pos : 0 < c-p+q+fee) :
    c+h-2*c*a+a^2*(c-p-k)+a^2*(k+q+fee) =
      h+(c-c^2/(c-p+q+fee))+(c-p+q+fee)*(a-c/(c-p+q+fee))^2 := by
  field_simp [pos.ne']
  ring

theorem p4Q2PZ37BMK_barrier (c p q fee b : ℝ) (pos : 0 < c-p+q+fee) :
    -b ≤ c-c^2/(c-p+q+fee) ↔ c^2 ≤ (c+b)*(c-p+q+fee) := by
  rw [← div_le_iff₀ pos]
  constructor <;> intro h <;> linarith

theorem p4Q2PZ37BMK_stable (c d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    (c-c^2/e)-(c-c^2/d) = c^2/(d*e)*(e-d) := by
  field_simp
  ring

theorem p4Q2PZ37BMK_curvature (F U p h P q K : ℝ)
    (boch : F = 1-2*U+p+2*h) (split : P = h+q)
    (cap : 30*P ≤ 1) (signed : p-2*q ≤ K) :
    F+2*U ≤ 16/15+K := by
  linarith

theorem p4Q2PZ37BMK_moments {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (g : E) (sym : ∀ x y, ⟪x,B y⟫_ℝ = ⟪B x,y⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ)
    (low : ‖B g‖^2+⟪B g,B (B g)⟫_ℝ ≤ ‖g‖^2+⟪g,B g⟫_ℝ) :
    ‖B g‖^2 ≤ ‖g‖^2 ∧ ‖g+B g‖^2 ≤ 2*⟪g,g+B g⟫_ℝ := by
  have v := pos (g-B g)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,sym g (B g),
    real_inner_self_eq_norm_sq] at v
  have w := sq_nonneg ‖g-B g‖
  rw [norm_sub_sq_real] at w
  have u : ‖B g‖^2 ≤ ‖g‖^2 := by linarith
  exact ⟨u,(p4Q2PZ37BMJ_response g (B g) (pos g) u).2⟩

theorem p4Q2PZ37BMK_time (a k : ℝ) (ha : 0 < a) (hk : 0 < k)
    (small : 5*k*a ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 5*k*(n*a) ≤ 1 ∧ 1 < 5*k*((n+1:ℝ)*a) := by
  let x := 1/(5*k*a)
  have hx : 1 ≤ x := (le_div_iff₀ (by positivity : 0 < 5*k*a)).mpr (by simpa using small)
  refine ⟨⌊x⌋₊,Nat.le_floor (by simpa using hx),?_,?_⟩
  · have e := (le_div_iff₀ (show 0 < 5*k*a by positivity)).mp
      (show (⌊x⌋₊:ℝ) ≤ 1/(5*k*a) from Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  · have e := (div_lt_iff₀ (show 0 < 5*k*a by positivity)).mp
      (show 1/(5*k*a) < (⌊x⌋₊:ℝ)+1 from Nat.lt_floor_add_one x)
    linarith

theorem p4Q2PZ37BMK_cost (F U p h P q K A v T H L R d : ℝ)
    (boch : F = 1-2*U+p+2*h) (split : P = h+q)
    (cap : 30*P ≤ 1) (signed : p-2*q ≤ K)
    (hu : 0 ≤ U) (hd : 0 < d) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (acc : d*A ≤ H*R^2+L*(R*Real.sqrt F)) (vel : d*v ≤ L*R)
    (cost : T ≤ 16*A+9*(5/4*v)) :
    T ≤ (16*(H*R^2+L*(R*Real.sqrt (16/15+K)))+45/4*L*R)/d := by
  have e := p4Q2PZ37BMK_curvature F U p h P q K boch split cap signed
  have w := Real.sqrt_le_sqrt (show F ≤ 16/15+K by linarith)
  refine p4Q2PZ37BMJ_cost A v T H L R (Real.sqrt (16/15+K)) d hd ?_ vel cost
  linarith only [acc,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w hr) hl]

theorem p4Q2PZ37BMK_charge (P J D : ℕ → ℝ) (n : ℕ) (m : ℝ)
    (step : ∀ i, P (i+1)+J i ≤ P i+D i) (cap : P 0+∑ i ∈ Finset.range n, D i ≤ m) :
    P n+(∑ i ∈ Finset.range n, J i) ≤ m := by
  have h := p4Q2PZ37BMI_sweeps (fun i => J i-D i) P 1 n
    (fun i => by linarith only [step i])
  rw [Finset.sum_sub_distrib] at h
  linarith

theorem p4Q2PZ37BMK_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (P : E →ₗ[ℝ] E) (sym : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (half : v = P u) (short : ‖P v‖ ≤ ‖v‖) (unit : ‖u‖ ≤ 1)
    (g : ℝ) (hg : 0 ≤ g) (lower : g ≤ ‖u‖^2-‖v‖^2) :
    g^2 ≤ ‖u-P (P u)‖^2 ∧ ‖u-P (P u)‖^2 ≤ ‖u‖^2-‖v‖^2 := by
  obtain ⟨l,h⟩ := p4Q2PZ37BMJ_reflect u v P sym half short g lower
  have t := l.trans (real_inner_le_norm u (u-P (P u)))
  have w := mul_le_mul_of_nonneg_right unit (norm_nonneg (u-P (P u)))
  exact ⟨pow_le_pow_left₀ hg (by linarith) 2,h⟩

theorem p4Q2PZ37BMK_axes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (m : ℕ) (g ε : ℝ)
    (diag : ∀ i < m, g ≤ ‖x i‖^2)
    (off : ∀ i < m, ∀ j < i, -ε ≤ ⟪x j,x i⟫_ℝ) :
    (m:ℝ)*g-m*(m-1:ℝ)*ε ≤ ‖∑ i ∈ Finset.range m, x i‖^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := ih (fun i hi => diag i (by omega))
      (fun i hi j hj => off i (by omega) j hj)
    have e : (m:ℝ)*(-ε) ≤ ⟪∑ i ∈ Finset.range m, x i,x m⟫_ℝ := by
      rw [sum_inner]
      have u := Finset.sum_le_sum (s := Finset.range m)
        (f := fun _ => -ε) (g := fun j => ⟪x j,x m⟫_ℝ)
        (fun j hj => off m (by omega) j (Finset.mem_range.mp hj))
      simpa using u
    rw [Finset.sum_range_succ,norm_add_sq_real]
    push_cast
    linarith only [h,e,diag m (by omega)]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_equiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_terminal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_telescope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_bellman
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_barrier
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_stable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_curvature
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_charge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMK_axes
