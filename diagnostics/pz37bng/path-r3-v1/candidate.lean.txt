import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonFullTransferV1_PZ37BNF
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

theorem p4Q2PZ37BNG_support {V : Type} [DecidableEq V] (S : Finset V)
    (N : V → Finset V) (n : ℕ) (live : S.Nonempty)
    (inside : ∀ x ∈ S, N x ⊆ S)
    (degree : ∀ x ∈ S, 2 ≤ (N x).card)
    (triangle : ∀ x ∈ S, ∀ y ∈ N x, Disjoint (N x) (N y))
    (incidence : ∑ x ∈ S, (N x).card = 2*n) : 4 ≤ n := by
  obtain ⟨x,hx⟩ := live
  have dx := degree x hx
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (N x).card by omega)
  have ys := inside x hx hy
  have dy := degree y ys
  have u := Finset.card_le_card (Finset.union_subset (inside x hx) (inside y ys))
  rw [Finset.card_union_of_disjoint (triangle x hx y hy)] at u
  have v : ∑ _x ∈ S, (2 : ℕ) ≤ 2*n := by
    rw [← incidence]
    exact Finset.sum_le_sum degree
  rw [Finset.sum_const,smul_eq_mul] at v
  omega

theorem p4Q2PZ37BNG_edge (I : ℕ → ℝ) (d : ℕ) (base : 0 < I 1)
    (pos : ∀ j, 0 ≤ I (j+2)) (step : ∀ j, I (j+3) ≤ I (j+2)) :
    0 ≤ I (d+2)/I 1 ∧ I (d+2)/I 1 ≤ I 2/I 1 := by
  refine ⟨div_nonneg (pos d) base.le, div_le_div_of_nonneg_right ?_ base.le⟩
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (step d).trans ih

theorem p4Q2PZ37BNG_product {ι : Type} (S : Finset ι) (w : ι → ℝ)
    (m : ℝ) (hm : 0 ≤ m) (top : m ≤ 1) (count : 4 ≤ S.card)
    (edge : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ m) :
    0 ≤ ∏ i ∈ S, w i ∧ ∏ i ∈ S, w i ≤ m^4 := by
  refine ⟨Finset.prod_nonneg fun i hi => (edge i hi).1, ?_⟩
  calc
    _ ≤ ∏ _i ∈ S, m := Finset.prod_le_prod (fun i hi => (edge i hi).1)
      (fun i hi => (edge i hi).2)
    _ = m^S.card := Finset.prod_const m
    _ ≤ _ := pow_le_pow_of_le_one hm top count

theorem p4Q2PZ37BNG_parseval {ι : Type} (c w : ι → ℝ) (x y r : ℝ)
    (px : 0 ≤ x) (pr : 0 ≤ r)
    (src : HasSum (fun i => c i ^ 2) (x^2))
    (dst : HasSum (fun i => w i ^ 2 * c i ^ 2) (y^2))
    (bound : ∀ i, 0 ≤ w i ∧ w i ≤ r) : y ≤ r*x := by
  have h : y^2 ≤ r^2*x^2 := hasSum_le (fun i =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (bound i).1 (bound i).2 2)
      (sq_nonneg (c i))) dst (src.mul_left (r^2))
  nlinarith [mul_nonneg pr px]

theorem p4Q2PZ37BNG_second {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E → E) (f : E) (m : ℝ) (unit : ‖f‖ = 1)
    (face : T f = m^4 • f) (upper : ∀ x, ‖T x‖ ≤ m^4*‖x‖) :
    IsLeast {r : ℝ | ∀ x, ‖T x‖ ≤ r*‖x‖} (m^4) := by
  refine ⟨upper, ?_⟩
  intro r hr
  have h := hr f
  rw [face,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ m^4),
    unit,mul_one,mul_one] at h
  exact h

theorem p4Q2PZ37BNG_tune (m k a : ℝ) (hm : 0 ≤ m) (top : m ≤ 1)
    (hk : 0 ≤ k) (ward : 3*m ≤ 2*k*(1-m)) (tune : m^4 = 1-a/2) :
    12*(1-a/2) ≤ k*a := by
  have h (i : ℕ) : 3*(i:ℝ)*m^i ≤ 2*k*(1-m^i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,pow_succ]
      have v : m^i ≤ 1 := pow_le_one₀ hm top
      have j := mul_le_mul_of_nonneg_right ih hm
      have w := (mul_le_mul_of_nonneg_right ward (pow_nonneg hm i)).trans
        (mul_le_of_le_one_right (mul_nonneg (by positivity) (sub_nonneg.mpr top)) v)
      linarith
  have r := h 4
  rw [tune] at r
  norm_num at r
  linarith

theorem p4Q2PZ37BNG_side (k s t B : ℝ) (kp : 0 ≤ k)
    (lower : 3*(63/64) ≤ 2*k*s) (second : k*t ≤ 5*s/2)
    (speed : k^2*B ≤ 2+(k^2*t-6*k*s+9)/2) : k^2*B ≤ 4 := by
  linarith [mul_le_mul_of_nonneg_left second kp]

theorem p4Q2PZ37BNG_haar (A B u v h : ℝ) (up : 0 ≤ u) (ratio : v = 3*u)
    (axis : A ≤ 1) (side : B ≤ 4) (cost : h ≤ A*u+B*v) : h ≤ 13*u := by
  subst v
  linarith [mul_le_mul_of_nonneg_right axis up,mul_le_mul_of_nonneg_right side up]

theorem p4Q2PZ37BNG_speed (H : Fin 4 → ℝ) (a k b : ℝ)
    (pa : 0 < a) (small : a ≤ 1/32) (kp : 0 < k)
    (tune : 12*(1-a/2) ≤ k*a) (total : b = ∑ i, H i)
    (fee : ∀ i, ((2-a/2)*k)^2 * H i ≤ 13) :
    b < a^2/10 ∧ b/(100*a^2) < 1/1000 := by
  have h : ((2-a/2)*k)^2*b ≤ 52 := by
    rw [total,Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Fin 4, (13:ℝ) := Finset.sum_le_sum fun i _ => fee i
      _ = _ := by norm_num
  have v : 23 ≤ (2-a/2)*k*a := by
    linarith [mul_le_mul_of_nonneg_right (show (127:ℝ)/64 ≤ 2-a/2 by linarith)
      (show 0 ≤ k*a by positivity)]
  have q := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 23) v
  have z : b < a^2/10 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg ((2-a/2)*k))
    linarith
  exact ⟨z,(div_lt_iff₀ (by positivity : 0 < 100*a^2)).mpr (by linarith)⟩

theorem p4Q2PZ37BNG_energy {ι : Type} (S : Finset ι) (d : ι → ℝ)
    (count : 4 ≤ S.card) (label : ∀ i ∈ S, 1 ≤ d i) :
    (1:ℝ)/2 ≤ (∑ i ∈ S, d i*(d i+2))/24 := by
  have h : ∑ _i ∈ S, (3:ℝ) ≤ ∑ i ∈ S, d i*(d i+2) := by
    apply Finset.sum_le_sum
    intro i hi
    linarith only [label i hi, sq_nonneg (d i - 1)]
  rw [Finset.sum_const,nsmul_eq_mul] at h
  have c : (4:ℝ) ≤ S.card := by exact_mod_cast count
  linarith

theorem p4Q2PZ37BNG_face (t : ℝ) :
    Real.exp (-t*((∑ _i : Fin 4, (1:ℝ)*(1+2))/24)) = Real.exp (-t/2) := by
  congr 1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem p4Q2PZ37BNG_semigroup (E s t : ℝ) (gap : 1/2 ≤ E) (pt : 0 ≤ t) :
    Real.exp (-(s+t)*E) = Real.exp (-s*E)*Real.exp (-t*E) ∧
    Real.exp (-t*E) ≤ Real.exp (-t/2) ∧ Continuous (fun u : ℝ => Real.exp (-u*E)) := by
  refine ⟨?_,Real.exp_le_exp.mpr (by nlinarith),by fun_prop⟩
  rw [← Real.exp_add]
  congr 1
  ring

theorem p4Q2PZ37BNG_reflect {ι : Type} (S : Finset ι) (c t : ι → ℝ) (E : ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i*c j*Real.exp (-(t i+t j)*E) := by
  have h := sq_nonneg (∑ i ∈ S, c i*Real.exp (-t i*E))
  rw [pow_two,Finset.sum_mul] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show -(t i+t j)*E = -t i*E + -t j*E by ring,Real.exp_add]
  ring

theorem p4Q2PZ37BNG_radius (L η a : ℝ) (pl : 0 < L) (pa : 0 < a)
    (locality : 6*L^3*η ≤ a/16) (mesh : L*a = 1) :
    η ≤ 1/(96*L^4) := by
  rw [le_div_iff₀ (by positivity : 0 < 96*L^4)]
  apply le_of_mul_le_mul_right _ pa
  have q : L*a*a = 1*a := congrArg (fun x : ℝ => x * a) mesh
  linarith [mul_le_mul_of_nonneg_left locality (mul_nonneg pl.le pa.le)]

theorem p4Q2PZ37BNG_residual (t G a u v : ℝ)
    (approx : |u| ≤ (a/3)*Real.sqrt G) (err : |v| ≤ (a/6)*Real.sqrt G)
    (split : t = u+v) (gp : 0 ≤ G) : t^2 ≤ (a^2/4)*G := by
  have h : |t| ≤ (a/2)*Real.sqrt G := by
    rw [split]
    linarith [abs_add_le u v]
  have q := pow_le_pow_left₀ (abs_nonneg t) h 2
  rw [sq_abs,mul_pow,Real.sq_sqrt gp] at q
  linarith

theorem p4Q2PZ37BNG_filter {ι : Type} (S : Finset ι) (w : ι → ℝ)
    (c M : ℝ) (j : ℕ) (spec : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ M)
    (den : 0 < ∑ i ∈ S, w i^j*(w i-c)^2) :
    (∑ i ∈ S, w i^(j+1)*(w i-c)^2)/(∑ i ∈ S, w i^j*(w i-c)^2) ≤ M := by
  rw [div_le_iff₀ den,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨p,q⟩ := spec i hi
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right q
    (show 0 ≤ w i^j*(w i-c)^2 by positivity)]

theorem p4Q2PZ37BNG_common (F : ℕ → Fin 4 → ℝ) (G : Fin 4 → ℝ)
    (lim : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (G i)))
    (pos : ∀ n i, 0 ≤ F n i) : ∀ i, 0 ≤ G i := by
  intro i
  exact ge_of_tendsto (lim i) (Eventually.of_forall fun n => pos n i)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_parseval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_tune
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_side
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_speed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_semigroup
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_radius
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_filter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNG_common
