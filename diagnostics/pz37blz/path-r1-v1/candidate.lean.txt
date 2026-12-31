import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonRotorComparisonV1_PZ37BLYH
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

local notation "LinkGroupB" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local instance : IsTopologicalGroup LinkGroupB := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace LinkGroupB := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology LinkGroupB := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace LinkGroupB := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace LinkGroupB := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar LinkGroupB) :=
  normalizedCompactHaar_isProbabilityMeasure LinkGroupB
local notation "DH" => (normalizedCompactHaar LinkGroupB)
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter

theorem p4Q2PZ37BLZ_cubic {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f g ψ : E) (ρ m h t : ℝ)
    (parts : ⟪d+e,ψ⟫_ℝ = 2*(1-ρ)*m-4*t)
    (marg : ⟪f+g,ψ⟫_ℝ = 2*(1-ρ)*m-2*h) :
    ⟪(1+ρ) • (d+e)-(f+g),ψ⟫_ℝ = 2*ρ*(1-ρ)*m+2*h-4*(1+ρ)*t := by
  rw [inner_sub_left,real_inner_smul_left,parts,marg]
  ring

theorem p4Q2PZ37BLZ_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W ψ : E) (Δ R V : ℝ) (hr : 0 < R) (hv : 0 ≤ V)
    (factor : R^2*Δ = (R+‖W‖^2)*(R+V))
    (test : 31*R*‖ψ‖^2 < 225*⟪W,ψ⟫_ℝ^2) :
    (16/15:ℝ)^2 < Δ := by
  have cs : ⟪W,ψ⟫_ℝ^2 ≤ ‖W‖^2*‖ψ‖^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm W ψ) 2
  have bad : 31*R < 225*‖W‖^2 := by
    apply lt_of_mul_lt_mul_right _ (sq_nonneg ‖ψ‖)
    linarith
  apply lt_of_mul_lt_mul_left _ (sq_nonneg R)
  linarith only [factor,mul_lt_mul_of_pos_left bad hr,
    mul_nonneg (add_nonneg hr.le (sq_nonneg ‖W‖)) hv]

theorem p4Q2PZ37BLZ_lift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hb : IsCoercive B)
    (D : E →ₗ[ℝ] E) (rep : ∀ x y, B x y = ⟪D x,y⟫_ℝ) (g : E) :
    ∃! x, D x = g := by
  obtain ⟨x,hx,un⟩ := p4Q2PZ37BLS_poisson B hb g
  refine ⟨x,?_,?_⟩
  · have t := hx (D x-g)
    rw [rep] at t
    have z : ⟪D x-g,D x-g⟫_ℝ = 0 := by rw [inner_sub_left,t,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp z)
  · intro y hy
    apply un
    intro w
    rw [rep,hy]

theorem p4Q2PZ37BLZ_bridge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (S : F →ₗ[ℝ] E) (r l h : E) (left : ∀ b, ⟪l,S b⟫_ℝ = 0)
    (right : ∀ b, ⟪h,S b⟫_ℝ = 0) (cross : ⟪l,h⟫_ℝ = 0)
    (lift : ∃ a, r-(l+h) = S a) :
    ∃ a, r-S a = l+h ∧ ∀ b, ‖r-S b‖^2 = ‖l‖^2+‖h‖^2+‖S (a-b)‖^2 := by
  obtain ⟨a,ha⟩ := lift
  have t : r-S a = l+h := by rw [← ha,sub_sub_cancel]
  refine ⟨a,t,?_⟩
  intro b
  have u : r-S b = l+h+S (a-b) := by rw [← t,map_sub]; abel
  rw [u,norm_add_sq_real,inner_add_left,left,right,norm_add_sq_real,cross]
  ring

theorem p4Q2PZ37BLZ_trial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (S : F →ₗ[ℝ] E) (r : E) (b : F) (cap : 15*‖r-S b‖^2 ≤ 1) :
    ∃ c, (∀ a, ⟪r-S c,S a⟫_ℝ = 0) ∧ 15*‖r-S c‖^2 ≤ 1 := by
  obtain ⟨c,h,k⟩ := p4Q2PZ37BLS_best S r
  exact ⟨c,h,by linarith [k b,sq_nonneg ‖S (c-b)‖]⟩

theorem p4Q2PZ37BLZ_edge {G : Type} [Group G] (x y a b : G) :
    (a*x)⁻¹*(b*y) = x⁻¹*(a⁻¹*b)*y ∧ (a*x)⁻¹*(a*y) = x⁻¹*y := by
  refine Classical.byContradiction (fun hne => hne ?_)
  clear hne
  simp [mul_assoc]

theorem p4Q2PZ37BLZ_walk {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : ℕ → E) (v : ℝ) (init : x 0 = 0) (step : ∀ j, x (j+1) = x j+z j)
    (mart : ∀ j, ⟪x j,z j⟫_ℝ = 0) (size : ∀ j, ‖z j‖^2 ≤ v) (n : ℕ) :
    ‖x n‖^2 ≤ n*v := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [step,norm_add_sq_real,mart,Nat.cast_succ]
    linarith [size n]

theorem p4Q2PZ37BLZ_taper {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l h : E) (n β : ℝ) (hb : 0 < β) (hn : 20*β ≤ n)
    (cross : ⟪l,h⟫_ℝ = 0) (hl : ‖l‖^2 ≤ n*(β/3)) (hh : ‖h‖^2 ≤ n*(β/3)) :
    30*‖(1/n) • (l+h)‖^2 ≤ 1 := by
  have hp : 0 < n := by linarith
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real,cross,div_pow]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hn hp.le]

theorem p4Q2PZ37BLZ_error {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b e : E) (hb : 30*‖b‖^2 ≤ 1) (he : 20*‖e‖ ≤ 1) :
    1+‖b+e‖^2 ≤ 16/15 := by
  have t : ‖b+e‖ ≤ 1/4 := by
    have l : ‖b‖ ≤ 1/5 := by nlinarith
    linarith [norm_add_le b e]
  nlinarith [norm_nonneg (b+e)]

theorem p4Q2PZ37BLZ_window (β : ℝ) (hb : 4 ≤ β) (n : ℕ)
    (hn : (n:ℝ) ≤ 20*β+1) :
    1-(∫ y : LinkGroupB, chi y*Real.exp (β*chi y) ∂DH)/
      (∫ y : LinkGroupB, Real.exp (β*chi y) ∂DH) ≤ 3/(2*β) ∧
    5*(1/160:ℝ)*((n:ℝ)*(3/(2*β))) ≤ 1 := by
  have pos : 0 < β := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < 2*β)]
    linarith [p4Q2PZ37BLYH_mean β pos (p4Q2PZ37BLYH_mass β pos)]
  · field_simp
    linarith

theorem p4Q2PZ37BLZ_response (x c : ℝ) (hx : x^2 ≤ 4) (low : 1/2 ≤ c) (high : c ≤ 1) :
    0 ≤ c*(4-x^2)/3 ∧ c*(4-x^2)/3 ≤ 4/3 ∧
      |-(2*x*c*(4-x^2))/9| ≤ 16/9 := by
  have l : 0 ≤ c*(4-x^2) := mul_nonneg (by linarith) (by linarith)
  have h : c*(4-x^2) ≤ 4 := by nlinarith
  refine ⟨by linarith,by linarith,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [mul_le_mul_of_nonneg_right (show x ≤ 2 by nlinarith) l]
  · linarith [mul_le_mul_of_nonneg_right (show -2 ≤ x by nlinarith) l]

theorem p4Q2PZ37BLZ_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u f b : E) (unit : ‖f‖ = 1) (hu : ‖u‖ ≤ 1) (overlap : 1/2 ≤ ⟪u,f⟫_ℝ)
    (orth : ⟪f,b⟫_ℝ = 0) (d e : E) (split : b = d+e) (hd : 30*‖d‖^2 ≤ 1) (he : 20*‖e‖ ≤ 1)
    (p A C v K P M : ℝ) (ibp : ⟪u,((15/16:ℝ) • (f+b))⟫_ℝ ≤ p)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (parts : v^2 ≤ C*(A+5/4*v))
    (cost : K ≤ 16*A+9*(5/4*v)) (tail : (p-1/8)^2 ≤ P*v^2) (hP : 0 ≤ P)
    (budget : 2*C+A ≤ M) :
    1/4 ≤ p ∧ 1 ≤ 64*P*M^2 ∧ K ≤ 28*M := by
  have cap : 1+‖b‖^2 ≤ 16/15 := by rw [split]; exact p4Q2PZ37BLZ_error d e hd he
  exact p4Q2PZ37BLX_joint u f b unit hu overlap orth _ le_rfl cap p A C v K P M ibp ha hc parts cost tail hP budget

theorem p4Q2PZ37BLZ_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (pos : ∀ y, 0 ≤ ⟪y,B y⟫_ℝ)
    (symm : ∀ y z, ⟪y,B z⟫_ℝ = ⟪z,B y⟫_ℝ)
    (u s : E) (x : ℕ → E) (eqn : x 0 = u+B u) (unit : ‖x 0‖ = 1)
    (short : ⟪x 0,B (x 0)⟫_ℝ ≤ 1) (hx : ∀ j, ‖x j‖ ≤ 1)
    (n : ℕ) (P : E →ₗ[ℝ] E) (proj : ∀ y, ‖P y‖ ≤ ‖y‖)
    (zero : P s = 0) (tower : ‖x n‖ ≤ ‖P (x 0)‖)
    (b : E) (orth : ⟪x 0,b⟫_ℝ = 0) (defS : s = (15/16:ℝ) • (x 0+b))
    (d e : E) (split : b = d+e) (hd : 30*‖d‖^2 ≤ 1) (he : 20*‖e‖ ≤ 1)
    (q a L k : ℝ) (step : ∀ j, B (a • x j) = x j-x (j+1))
    (hk : 0 < k) (budget : 5*k*((n:ℝ)*a) ≤ 1)
    (hq : 0 ≤ q) (ha : 0 < a) (low : L ≤ q*a) (high : 16*(q*a) ≤ k) :
    ‖P (x 0)‖ ≤ 1/4 ∧
    k*L/8 ≤ q*(a*⟪u,B u⟫_ℝ)-2*q^2*(a^2*‖B u‖^2) := by
  have cap : 1+‖b‖^2 ≤ 16/15 := by rw [split]; exact p4Q2PZ37BLZ_error d e hd he
  exact p4Q2PZ37BLX_gram B pos symm u s x eqn unit short hx n P proj zero tower b orth defS _ le_rfl cap q a L k step hk budget hq ha low high

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_cubic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_test
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_bridge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_walk
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_taper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLZ_gram
