import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarAngleBoundaryV1_PZ37BLU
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

theorem p4Q2PZ37BLV_limit (u : ℕ → ℝ) (C q : ℝ) (hq : q < 1)
    (step : ∀ i, |u (i+1)-u i| ≤ C*q^i) :
    ∃ h, Tendsto u atTop (𝓝 h) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric q C hq
  intro i
  simp only [Real.dist_eq]
  first | exact step i | exact (abs_sub_comm _ _).le.trans (step i)

theorem p4Q2PZ37BLV_width (w : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (step : ∀ i, w (i+1) ≤ q*w i) (i : ℕ) :
    w i ≤ w 0*q^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ ≤ q*w i := step i
      _ ≤ q*(w 0*q^i) := mul_le_mul_of_nonneg_left ih hq
      _ = _ := by rw [pow_succ]; ring

theorem p4Q2PZ37BLV_normalize (x y a w M m : ℝ) (hm : 0 < m)
    (ha : m ≤ a) (_hx : 0 ≤ x) (upper : x*m ≤ M)
    (hw : 0 ≤ w) (osc : |a*y-a*x| ≤ x*w) :
    |y-x| ≤ M/m^2*w := by
  have t : a*|y-x| ≤ x*w := by
    rw [← abs_of_pos (hm.trans_le ha), ← abs_mul, mul_sub]
    exact osc
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < m^2)]
  calc
    _ = (m*|y-x|)*m := by ring
    _ ≤ (x*w)*m := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans t) hm.le
    _ = x*m*w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right upper hw

theorem p4Q2PZ37BLV_iterate {X : Type} (u : ℕ → X → ℝ) (a w : ℕ → ℝ)
    (M m q : ℝ) (hm : 0 < m) (hM : 0 ≤ M) (hq : 0 ≤ q) (hs : q < 1)
    (contract : ∀ i, w (i+1) ≤ q*w i) (hw : ∀ i, 0 ≤ w i)
    (ha : ∀ i, m ≤ a i) (hx : ∀ i x, 0 ≤ u i x) (upper : ∀ i x, u i x*m ≤ M)
    (osc : ∀ i x, |a i*u (i+1) x-a i*u i x| ≤ u i x*w i)
    (norm : ∀ i, |a (i+1)-a i| ≤ w i) :
    (∃ h : X → ℝ, ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (h x))) ∧
    ∃ r, Tendsto a atTop (𝓝 r) := by
  have e := p4Q2PZ37BLV_width w q hq contract
  constructor
  · have conv (x : X) : ∃ y : ℝ, Tendsto (fun i => u i x) atTop (𝓝 y) := by
      refine p4Q2PZ37BLV_limit (fun i => u i x) (M/m^2*w 0) q hs ?_
      intro i
      rw [mul_assoc (M/m^2) (w 0) (q^i)]
      exact (p4Q2PZ37BLV_normalize (u i x) (u (i+1) x) (a i) (w i) M m hm (ha i) (hx i x)
        (upper i x) (hw i) (osc i x)).trans
        (mul_le_mul_of_nonneg_left (e i) (by positivity))
    exact ⟨fun x => Classical.choose (conv x), fun x => Classical.choose_spec (conv x)⟩
  exact p4Q2PZ37BLV_limit a (w 0) q hs (fun i => (norm i).trans (e i))

theorem p4Q2PZ37BLV_path {G : Type} [Group G] (t v g : ℕ → G)
    (h : ∀ i, t (i+1) = t i*v i) (s : ℕ → G)
    (base : s 0 = g 0*t 0*(g 0)⁻¹)
    (next : ∀ i, s (i+1) = s i*(g i*v i*(g (i+1))⁻¹)) (i : ℕ) :
    s i = g 0*t i*(g i)⁻¹ := by
  refine Classical.byContradiction (fun hne => hne ?_)
  clear hne
  induction i with
  | zero => exact base
  | succ i ih => rw [next, ih, h]; group

theorem p4Q2PZ37BLV_flow {G : Type} [Group G] (x y z w P : G) :
    (x*y⁻¹)*(y*z⁻¹)*(z*w⁻¹)*(w*(P*x*P⁻¹)⁻¹)*P = x*P*x⁻¹ := by
  group

theorem p4Q2PZ37BLV_ordered {R : Type} [Ring R] (a b c d : R) :
    a^2+b^2+c^2+d^2+2*(a*b+a*c+a*d+b*c+b*d+c*d) =
    (a+b+c+d)^2+(a*b-b*a)+(a*c-c*a)+(a*d-d*a)+(b*c-c*b)+(b*d-d*b)+(c*d-d*c) := by
  refine Classical.byContradiction (fun hne => hne ?_)
  clear hne
  noncomm_ring

theorem p4Q2PZ37BLV_gradient {R : Type} [Ring R] (x y z w t : R) :
    (x-y)^2+(y-z)^2+(z-w)^2+(w-t)^2+
      2*((x-y)*(y-z)+(x-y)*(z-w)+(x-y)*(w-t)+(y-z)*(z-w)+(y-z)*(w-t)+(z-w)*(w-t))
      -(x*y-y*x)-(y*z-z*y)-(z*w-w*z)-(w*t-t*w) =
      x^2-2*x*t+t^2 := by
  refine Classical.byContradiction (fun hne => hne ?_)
  clear hne
  noncomm_ring

theorem p4Q2PZ37BLV_trace {R : Type} [Ring R] (χ : R →+ ℝ)
    (cyc : ∀ a b, χ (a*b) = χ (b*a)) (x t P : R) (ht : t*P = P*x) :
    χ ((x^2-2*x*t+t^2)*P) = 0 := by
  have e : (x^2-2*x*t+t^2)*P = x*(x*P-P*x)-(x*P-P*x)*x := by
    rw [add_mul, sub_mul, mul_assoc (2*x) t P, ht, pow_two t, mul_assoc t t P, ht,
      ← mul_assoc t P x, ht]
    noncomm_ring
  rw [e,map_sub,cyc x,sub_self]

theorem p4Q2PZ37BLV_residual {R : Type} [Ring R] (a b c d e f g h : R) :
    (a+e)^2+(b+f)^2+(c+g)^2+(d+h)^2+
      2*((a+e)*((b+f)+(c+g)+(d+h))+(b+f)*((c+g)+(d+h))+(c+g)*(d+h))
      -(a^2+b^2+c^2+d^2+2*(a*(b+c+d)+b*(c+d)+c*d))
      -(e^2+f^2+g^2+h^2+2*(e*(f+g+h)+f*(g+h)+g*h)) =
    a*e+e*a+b*f+f*b+c*g+g*c+d*h+h*d+
      2*(a*(f+g+h)+e*(b+c+d)+b*(g+h)+f*(c+d)+c*h+g*d) := by
  refine Classical.byContradiction (fun hne => hne ?_)
  clear hne
  noncomm_ring

theorem p4Q2PZ37BLV_obstruction {R : Type} [Ring R] (x y : R) :
    x^2+y^2+(-x)^2+(-y)^2+2*(x*y+x*(-x)+x*(-y)+y*(-x)+y*(-y)+(-x)*(-y)) =
    2*(x*y-y*x) := by
  refine Classical.byContradiction (fun hne => hne ?_)
  clear hne
  noncomm_ring

theorem p4Q2PZ37BLV_optimal (s B n j : ℝ) (hs : 0 ≤ s) (hn : 0 < n) (hj : 0 < j)
    (sep : j = n ∨ j+1 ≤ n ∨ n+1 ≤ j)
    (left : s*n*(n-1) ≤ 2*B) (right : 2*B ≤ s*n*(n+1)) :
    s*n+2*B/n ≤ s*j+2*B/j := by
  rcases sep with h|h|h
  · rw [h]
  · field_simp
    nlinarith only [mul_nonneg (show 0 ≤ n-j by linarith)
      (show 0 ≤ 2*B-s*n*j by nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hs hn.le)])]
  · field_simp
    nlinarith only [mul_nonneg (show 0 ≤ j-n by linarith)
      (show 0 ≤ s*n*j-2*B by nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hs hn.le)])]

theorem p4Q2PZ37BLV_window (a t : ℝ) (ha : 0 < a) (ht : 2*a ≤ t) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ t/2 ≤ (n:ℝ)*a ∧ (n:ℝ)*a ≤ t := by
  let n := ⌊t/a⌋₊
  have lo : t < ((n:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (t/a))
  have hi : (n:ℝ)*a ≤ t := (le_div_iff₀ ha).mp (Nat.floor_le (by
    exact div_nonneg (by linarith) ha.le))
  exact ⟨n, pos_of_mul_pos_left (by linarith : 0 < (n:ℝ)*a) ha.le, by linarith, hi⟩

theorem p4Q2PZ37BLV_budget (a t k n R S B r s b : ℝ)
    (hn : 0 < n) (hk : 0 < k) (lo : t/2 ≤ n*a) (hi : n*a ≤ t)
    (time : 5*k*t ≤ 1) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hr : R ≤ r) (space : S ≤ s*(n*a)) (temp : B*a ≤ b)
    (ht : 0 < t) (slack : (r+s*t)*t+4*b ≤ 16/15*t) :
    5*k*(n*a) ≤ 1 ∧ 15*n*(R+S-1)+30*B ≤ n := by
  refine ⟨(mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 5*k)).trans time, ?_⟩
  have e : R+S ≤ r+s*t := add_le_add hr (space.trans (mul_le_mul_of_nonneg_left hi hs))
  have f : 0 ≤ 16/15-(r+s*t) := by
    apply nonneg_of_mul_nonneg_left _ ht
    linarith
  have g : 2*(B*a) ≤ (16/15-(R+S))*(n*a) := by
    linarith only [temp,slack,mul_le_mul_of_nonneg_left lo f,
      mul_le_mul_of_nonneg_right (sub_le_sub_left e (16/15)) (show 0 ≤ n*a by linarith)]
  have ha : 0 < a := pos_of_mul_pos_right (by linarith : 0 < n*a) hn.le
  apply le_of_mul_le_mul_right _ ha
  linarith only [g]

theorem p4Q2PZ37BLV_noWindow (a n k R S B : ℝ) (hn : 0 < n) (_hk : 0 < k)
    (time : 5*k*(n*a) ≤ 1) (hb : 0 ≤ B) (bad : 16/15 < R+S+10*k*(a*B)) :
    16/15 < R+S+2*B/n := by
  have h : 10*k*(a*B) ≤ 2*B/n := by
    rw [le_div_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right time hb]
  linarith

theorem p4Q2PZ37BLV_probability (p v A C K D P : ℝ) (hp : 1/4 ≤ p)
    (hc : 0 ≤ C) (ha : 0 ≤ A) (parts : v^2 ≤ C*(A+5/4*v))
    (tail : (p-1/8)^2 ≤ P*v^2) (hP : 0 ≤ P) (cap : 2*C+A ≤ D)
    (cost : K ≤ 16*A+9*(5/4*v)) :
    1 ≤ 64*P*D^2 ∧ K ≤ 28*D := by
  have h : v^2 ≤ (2*C+A)^2 := by
    nlinarith [sq_nonneg (v-5/4*C),mul_nonneg ha hc,sq_nonneg A,sq_nonneg C]
  have hv : v ≤ 2*C+A := by nlinarith
  constructor
  · have b : v^2 ≤ D^2 := h.trans (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left b hP,show 1/8 ≤ p-1/8 by linarith]
  · linarith

theorem p4Q2PZ37BLV_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (pos : ∀ y, 0 ≤ ⟪y,B y⟫_ℝ)
    (symm : ∀ y z, ⟪y,B z⟫_ℝ = ⟪z,B y⟫_ℝ)
    (u s : E) (x : ℕ → E) (eqn : x 0 = u+B u) (unit : ‖x 0‖ = 1)
    (short : ⟪x 0,B (x 0)⟫_ℝ ≤ 1) (hx : ∀ j, ‖x j‖ ≤ 1)
    (n : ℕ) (P : E →ₗ[ℝ] E) (proj : ∀ y, ‖P y‖ ≤ ‖y‖)
    (zero : P s = 0) (tower : ‖x n‖ ≤ ‖P (x 0)‖)
    (b : E) (orth : ⟪x 0,b⟫_ℝ = 0) (defS : s = (15/16:ℝ) • (x 0+b))
    (energy R S T : ℝ) (hn : 0 < (n:ℝ)) (project : 1+‖b‖^2 ≤ energy)
    (cancel : energy ≤ R+S+2*T/(n:ℝ)) (budgetA : 15*(n:ℝ)*(R+S-1)+30*T ≤ n)
    (q a L k : ℝ) (step : ∀ j, B (a • x j) = x j-x (j+1))
    (hk : 0 < k) (budget : 5*k*((n:ℝ)*a) ≤ 1)
    (hq : 0 ≤ q) (ha : 0 < a) (low : L ≤ q*a) (high : 16*(q*a) ≤ k) :
    ‖P (x 0)‖ ≤ 1/4 ∧
    k*L/8 ≤ q*(a*⟪u,B u⟫_ℝ)-2*q^2*(a^2*‖B u‖^2) := by
  have small := p4Q2PZ37BLU_action _ _ _ _ _ _ hn project cancel budgetA
  have gain : 15/16 ≤ 2*⟪x 0,s⟫_ℝ-‖s‖^2 := by
    rw [defS,real_inner_smul_right,inner_add_right,orth,real_inner_self_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 15/16),mul_pow,
      norm_add_sq_real,orth,unit]
    linarith
  exact p4Q2PZ37BLS_common B pos symm u s x eqn unit short hx n P proj zero tower gain
    q a L k step hk budget hq ha low high

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_width
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_normalize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_flow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_ordered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_gradient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_optimal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_noWindow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLV_gram
