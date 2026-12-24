import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSpatialFluxBlockEnergyV5_PZ37BGE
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

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000

theorem p4Q2PZ37BGF_yoshida (β : ℝ) (hb : |β| ≤ 1/6912)
    (r n : ℕ) (x u v c m a : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (i l : (Fin 3 → ℤ)) (sep : (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) ≤ 3 * (n : ℝ))
    (rate : 3*((2*m)*a) ≤ 7/23040) (hm : 0 ≤ m*a)
    (near : |x| ≤ u*v)
    (far : r < n → |x| ≤ c * Real.exp (-(7/23040 : ℝ)*((n-r : ℕ) : ℝ))) :
    |x| ≤ (max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ))) * Real.exp (-((2*m)*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) := by
  exact p4Q2PZ37BGC_yoshida β hb r n x u v c (2*m) a hu hv i l sep rate
    (by linarith only [hm]) near far

theorem p4Q2PZ37BGF_tail (x C m a d : ℝ) (hC : 0 ≤ C)
    (mix : |x| ≤ C * Real.exp (-((2*m)*a)*d))
    (cut : Real.exp (-(m*a)*d) ≤ a) :
    |x| ≤ a*C * Real.exp (-(m*a)*d) := by
  have e : -((2*m)*a)*d = -(m*a)*d + -(m*a)*d := by ring
  rw [e,Real.exp_add] at mix
  exact mix.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right cut (Real.exp_pos _).le) hC).trans_eq (by ring))

theorem p4Q2PZ37BGF_cost (a E S : ℝ) (ha : 0 < a) (gap : S - Real.log a ≤ E) :
    Real.exp S * Real.exp (-E) ≤ a := by
  rw [← Real.exp_add]
  exact (Real.exp_le_exp.mpr (show S + -E ≤ Real.log a by linarith)).trans_eq (Real.exp_log ha)

theorem p4Q2PZ37BGF_entropy {ι : Type*} (t : Finset ι) (w : ι → ℝ)
    (a E S H u : ℝ) (ha : 0 < a) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (count : (t.card : ℝ) ≤ Real.exp S) (gap : S - Real.log a ≤ E)
    (term : ∀ j ∈ t, |w j| ≤ Real.exp (-E)*(H*u)) :
    |∑ j ∈ t, w j| ≤ a*H*u := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum term).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,mul_assoc a H u]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right count
    (Real.exp_pos _).le).trans (p4Q2PZ37BGF_cost a E S ha gap)) (mul_nonneg hH hu)

theorem p4Q2PZ37BGF_cancel {ι : Type*} (s : Finset ι) (F : ι → ℝ) (b : ι → ι)
    (stay : ∀ k ∈ s, b k ∈ s) (inv : ∀ k ∈ s, b (b k) = k) :
    (∑ k ∈ s, F k) = ∑ k ∈ s, (F k + F (b k))/2 := by
  have h : (∑ k ∈ s, F (b k)) = ∑ k ∈ s, F k := by
    refine Finset.sum_bij (fun k _ => b k) stay ?_ ?_ (fun _ _ => rfl)
    · intro k hk l hl e
      exact (inv k hk).symm.trans ((congrArg b e).trans (inv l hl))
    · intro k hk
      exact ⟨b k,stay k hk,inv k hk⟩
  rw [← Finset.sum_div,Finset.sum_add_distrib,h]
  ring

theorem p4Q2PZ37BGF_flow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → ℝ) (b : ι → ι) (l : ι) (hl : l ∈ s) :
    let J := fun k => if b k = k then (0 : ℝ) else F k
    F l = J l - (∑ k ∈ s, if b k = l then J k else 0) + (∑ k ∈ s, if b k = l then F k else 0) := by
  let J := fun k => if b k = k then (0 : ℝ) else F k
  have h : (∑ k ∈ s, if b k = l then F k else 0) -
      (∑ k ∈ s, if b k = l then J k else 0) = F l - J l := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem l hl]
    · by_cases h : b l = l <;> simp [J,h]
    · intro k _ hk
      by_cases h : b k = l
      · have ne : b k ≠ k := by rw [h]; exact Ne.symm hk
        simp only [J,if_neg ne,sub_self]
      · simp [h]
  change F l = J l - (∑ k ∈ s, if b k = l then J k else 0) + (∑ k ∈ s, if b k = l then F k else 0)
  linarith only [h]

theorem p4Q2PZ37BGF_balance {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → ℝ) (b : ι → ι) (stay : ∀ k ∈ s, b k ∈ s) :
    (∑ k ∈ s, F k) = ∑ l ∈ s, (∑ k ∈ s, if b k = l then F k else 0) := by
  exact p4Q2PZ37BGE_balance s F (fun k => if b k = k then 0 else F k) _ b stay
    (fun l hl => p4Q2PZ37BGF_flow s F b l hl)

theorem p4Q2PZ37BGF_local (a L R d f g : ℝ) (ha : 0 < a) (hL : 0 ≤ L)
    (step : d ≤ R) (lip : |f-g| ≤ L*(a*d)) :
    |a^3*f - a^3*g| ≤ a*(L*R)*a^3 := by
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < a^3)]
  exact (mul_le_mul_of_nonneg_left (lip.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left step ha.le) hL)) (by positivity : 0 ≤ a^3)).trans_eq (by ring)

theorem p4Q2PZ37BGF_residual
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, |F l| ≤ C * Real.exp (-((2*m)*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (t : Finset ℕ) (w : ℕ → ℝ) (E S : ℝ), (∑ k ∈ s, if b k = l then F k else 0) = ∑ j ∈ t, w j ∧
        (t.card : ℝ) ≤ Real.exp S ∧ S - Real.log a ≤ E ∧
        ∀ j ∈ t, |w j| ≤ Real.exp (-E)*(C*Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (l : (Fin 3 → ℤ)) (hl : l ∈ s) :
    |(∑ k ∈ s, if b k = l then F k else 0)| ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) := by
  rcases le_or_gt (Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) a with h | h
  · have eq : (∑ k ∈ s, if b k = l then F k else 0) = F l := by
      rw [Finset.sum_eq_single_of_mem l hl]
      · exact if_pos ((far l hl h l hl).2 rfl)
      · intro k hk ne
        exact if_neg (fun e => ne ((far l hl h k hk).1 e))
    rw [eq]
    exact p4Q2PZ37BGF_tail _ C m a _ hC (mix l hl) h
  · obtain ⟨t,w,E,S,eq,count,cost,term⟩ := near l hl h
    rw [eq]
    exact p4Q2PZ37BGF_entropy t w a E S C _ ha hC (Real.exp_pos _).le count cost term

theorem p4Q2PZ37BGF_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, |F l| ≤ C * Real.exp (-((2*m)*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (t : Finset ℕ) (w : ℕ → ℝ) (E S : ℝ), (∑ k ∈ s, if b k = l then F k else 0) = ∑ j ∈ t, w j ∧
        (t.card : ℝ) ≤ Real.exp S ∧ S - Real.log a ≤ E ∧
        ∀ j ∈ t, |w j| ≤ Real.exp (-E)*(C*Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (stay : ∀ k ∈ s, b k ∈ s) (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    a^3 * |∑ k ∈ s, F k| ≤ a*C*(A+2/m)^3 := by
  rw [p4Q2PZ37BGF_balance s F b stay]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ a^3)).trans ?_
  rw [Finset.mul_sum]
  refine p4Q2PZ37BGC_row s a A m ha haA hm i _ (a*C) (mul_nonneg ha.le hC) ?_
  intro l hl
  exact (mul_le_mul_of_nonneg_left (p4Q2PZ37BGF_residual s i F b a m C ha hC mix near far l hl)
    (by positivity : 0 ≤ a^3)).trans_eq (by ring)

theorem p4Q2PZ37BGF_flux (x C m a d : ℝ) (hC : 0 ≤ C) (hm : 0 < m)
    (ha : 0 < a) (hd : 0 ≤ d) (mix : |x| ≤ C * Real.exp (-((2*m)*a)*d)) :
    |x| ≤ C * Real.exp (-(m*a)*d) := by
  apply mix.trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  linarith only [show 0 ≤ m*a*d by positivity]

theorem p4Q2PZ37BGF_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω)
    (p : (Fin 3 → ℤ) → E)
    (s : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → ℝ) (a A m W : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (mass : (∑ i ∈ s, |z i|) ≤ W)
    (K : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (b : (Fin 3 → ℤ) → (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (stay : ∀ i ∈ s, ∀ k ∈ s, b i k ∈ s)
    (L C P : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (grad : ∀ i ∈ s, ∀ l ∈ s, |z l - z (b i l)| ≤ a*L*a^3)
    (size : ∀ l ∈ s, |z l| ≤ P*a^3)
    (mix : ∀ i ∈ s, ∀ l ∈ s, |K 0 i l - K 1 i l| ≤ C * Real.exp (-((2*m)*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (near : ∀ i ∈ s, ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (t : Finset ℕ) (w : ℕ → ℝ) (E S : ℝ), (∑ k ∈ s, if b i k = l then (K 0 i k - K 1 i k) else 0) = ∑ j ∈ t, w j ∧
        (t.card : ℝ) ≤ Real.exp S ∧ S - Real.log a ≤ E ∧
        ∀ j ∈ t, |w j| ≤ Real.exp (-E)*(C*Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (far : ∀ i ∈ s, ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b i k = l ↔ k = l)
    (raw : ∀ j i l, K j i l = ⟪p i,((U^2)^j) (p l)⟫_ℝ - ⟪Ω,p i⟫_ℝ * ⟪Ω,p l⟫_ℝ) :
    let x := ∑ i ∈ s, z i • (p i - ⟪Ω,p i⟫_ℝ • Ω)
    ⟪Ω,x⟫_ℝ = 0 ∧ ‖x‖^2 - ‖U x‖^2 ≤ a*(W*(L*C+P*C)*(A+2/m)^3) := by
  let F := fun i l => K 0 i l - K 1 i l
  let J := fun i k => if b i k = k then (0 : ℝ) else F i k
  let R := fun i l => ∑ k ∈ s, if b i k = l then F i k else 0
  refine p4Q2PZ37BGE_energy U ad Ω unit fix p s z a A m W ha haA hm mass K b J R stay
    (fun i _ l hl => p4Q2PZ37BGF_flow s (F i) (b i) l hl) L C P C hL hC hP hC grad size ?_ ?_ raw
  · intro i hi l hl
    unfold J
    split
    · rw [abs_zero]
      exact mul_nonneg hC (Real.exp_pos _).le
    · exact p4Q2PZ37BGF_flux _ C m a (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) hC hm ha (by positivity) (mix i hi l hl)
  · intro i hi
    exact p4Q2PZ37BGF_residual s i (F i) (b i) a m C ha hC (mix i hi) (near i hi) (far i hi)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_yoshida
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_flow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGF_energy
