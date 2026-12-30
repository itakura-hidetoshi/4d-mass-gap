import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConstrainedV1_PZ37BLD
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

theorem p4Q2PZ37BLE_regular (u m k : ℝ) (hm : m ≠ 0) (hk : k ≠ 0)
    (hu : Real.cos u = -(1/5 : ℝ)) :
    let Z := fun y : ℝ => m*k^2*(Real.sin y - Real.sin u)
    Z u = 0 ∧ HasDerivAt Z (m*k^2*(-(1/5))) u ∧ m*k^2*(-(1/5)) ≠ 0 := by
  refine ⟨by simp, ?_, by exact mul_ne_zero (mul_ne_zero hm (pow_ne_zero 2 hk)) (by norm_num)⟩
  simpa only [hu] using (((Real.hasDerivAt_sin u).sub_const (Real.sin u)).const_mul (m*k^2))

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ι : Type} [Fintype ι]

theorem p4Q2PZ37BLE_solve (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (δ : ℝ) (hd : 0 < δ) (lower : ∀ x, δ * ‖x‖ ≤ ‖T x‖) (b : ι → ℝ) :
    ∃ x, T x = b ∧ ‖x‖ ≤ ‖b‖ / δ := by
  have hin : Function.Injective T := by
    intro x y h
    have z := lower (x-y)
    rw [map_sub,h,sub_self,norm_zero] at z
    by_contra hn
    exact (not_lt_of_ge z) (mul_pos hd (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp hin) b
  refine ⟨x,hx,(le_div_iff₀ hd).mpr ?_⟩
  rw [← hx,mul_comm]
  exact lower x

theorem p4Q2PZ37BLE_overlap (D : ι → H) (K : (ι → ℝ) →ₗ[ℝ] H)
    (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (W : H)
    (link : ∀ x i, T x i = ⟪D i,K x⟫_ℝ)
    (δ C : ℝ) (hd : 0 < δ) (hc : 0 ≤ C)
    (lower : ∀ x, δ * ‖x‖ ≤ ‖T x‖) (upper : ∀ x, ‖K x‖ ≤ C * ‖x‖) :
    ∃ x, (∀ i, ⟪D i,W - K x⟫_ℝ = 0) ∧
      ‖K x‖ ≤ C * (‖fun i => ⟪D i,W⟫_ℝ‖ / δ) := by
  obtain ⟨x,hx,hb⟩ := p4Q2PZ37BLE_solve T δ hd lower (fun i => ⟪D i,W⟫_ℝ)
  refine ⟨x,?_,(upper x).trans (mul_le_mul_of_nonneg_left hb hc)⟩
  intro i
  rw [inner_sub_right,← link,hx,sub_self]

theorem p4Q2PZ37BLE_defect (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (r : ℝ) (small : ∀ x, ‖x - T x‖ ≤ r * ‖x‖) (x : ι → ℝ) :
    (1-r)*‖x‖ ≤ ‖T x‖ := by
  have h := norm_sub_norm_le x (T x)
  linarith [small x]

theorem p4Q2PZ37BLE_kernel (Q P U : H) (R : ι → H) (c : ι → ℝ)
    (dec : Q = P + ∑ i, c i • R i) (quiet : ∀ i, ⟪U,R i⟫_ℝ = 0) :
    |⟪U,Q⟫_ℝ| ≤ ‖U‖ * ‖P‖ := by
  rw [dec,inner_add_right,inner_sum]
  simp only [inner_smul_right,quiet,mul_zero,Finset.sum_const_zero,add_zero]
  exact abs_real_inner_le_norm U P

theorem p4Q2PZ37BLE_active (Q P U : H) (R : ι → H) (c : ι → ℝ)
    (dec : Q = P + ∑ i, c i • R i) (quiet : ∀ i, ⟪U,R i⟫_ℝ = 0)
    (signal : ⟪U,Q⟫_ℝ ≠ 0) : P ≠ 0 := by
  intro h
  have e := p4Q2PZ37BLE_kernel Q P U R c dec quiet
  rw [h,norm_zero,mul_zero] at e
  exact (not_lt_of_ge e) (abs_pos.mpr signal)

theorem p4Q2PZ37BLE_trial (Z L : H) (hl : L ≠ 0) (s t C E : ℝ)
    (trial : ‖Z+t • L‖^2 ≤ C)
    (err : (s*‖L‖^2+⟪Z,L⟫_ℝ)^2 ≤ E*‖L‖^2) :
    ‖Z+s • L‖^2 ≤ C+E := by
  have hp := pow_pos (norm_pos_iff.mpr hl) 2
  rw [p4Q2PZ37BLD_split Z L hl t] at trial
  rw [p4Q2PZ37BLD_split Z L hl s]
  exact add_le_add ((le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hp.le)).trans trial)
    ((div_le_iff₀ hp).mpr err)

theorem p4Q2PZ37BLE_collective (G : ι → H) (Z : H) (a : ℝ)
    (matched : ∀ i, ⟪G i,Z⟫_ℝ = -a) :
    (Fintype.card ι : ℝ)*a ≤ ‖∑ i, G i‖ * ‖Z‖ := by
  have h := abs_real_inner_le_norm (∑ i, G i) Z
  rw [sum_inner] at h
  simp only [matched,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_neg,abs_neg] at h
  exact (le_abs_self _).trans h

theorem p4Q2PZ37BLE_gram (G : ι → H) (C : ℝ)
    (row : ∀ i, ∑ j, ⟪G i,G j⟫_ℝ ≤ C) :
    ‖∑ i, G i‖^2 ≤ (Fintype.card ι : ℝ)*C := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i))

theorem p4Q2PZ37BLE_cost [Nonempty ι] (G : ι → H) (Z : H) (a C : ℝ)
    (matched : ∀ i, ⟪G i,Z⟫_ℝ = -a) (row : ∀ i, ∑ j, ⟪G i,G j⟫_ℝ ≤ C) :
    (Fintype.card ι : ℝ)*a^2 ≤ C*‖Z‖^2 := by
  have h := p4Q2PZ37BLE_collective G Z a matched
  have e := p4Q2PZ37BLE_gram G C row
  have k : 0 < (Fintype.card ι : ℝ) := by positivity
  by_cases ha : 0 ≤ a
  · apply le_of_mul_le_mul_left _ k
    calc
      _ = ((Fintype.card ι : ℝ)*a)^2 := by ring
      _ ≤ (‖∑ i, G i‖ * ‖Z‖)^2 := pow_le_pow_left₀ (mul_nonneg k.le ha) h 2
      _ ≤ _ := by rw [mul_pow,← mul_assoc (Fintype.card ι : ℝ) C]; exact mul_le_mul_of_nonneg_right e (sq_nonneg _)
  · have hh := p4Q2PZ37BLE_collective G (-Z) (-a) (by intro i; rw [inner_neg_right,matched])
    rw [norm_neg] at hh
    apply le_of_mul_le_mul_left _ k
    calc
      _ = ((Fintype.card ι : ℝ)*(-a))^2 := by ring
      _ ≤ (‖∑ i, G i‖ * ‖Z‖)^2 := pow_le_pow_left₀ (mul_nonneg k.le (by linarith)) hh 2
      _ ≤ _ := by rw [mul_pow,← mul_assoc (Fintype.card ι : ℝ) C]; exact mul_le_mul_of_nonneg_right e (sq_nonneg _)
end

theorem p4Q2PZ37BLE_common {X : Type} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
    (x : ℕ → X) (A B : Set X) (ha : IsClosed A) (hb : IsClosed B)
    (xa : ∀ᶠ n in atTop, x n ∈ A) (xb : ∀ᶠ n in atTop, x n ∈ B) :
    ∃ y ∈ A ∩ B, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y) := by
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq x
  exact ⟨y, (ha.inter hb).mem_of_tendsto hy (hφ.tendsto_atTop.eventually (xa.and xb)), φ,hφ,hy⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_regular
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_solve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_defect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_active
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_collective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLE_common
