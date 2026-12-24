import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralReflectionPositiveBlockLowerV5_PZ37BGD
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

theorem p4Q2PZ37BGE_parts {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z F J R : ι → ℝ) (b : ι → ι) (stay : ∀ k ∈ s, b k ∈ s)
    (divg : ∀ l ∈ s, F l = J l - (∑ k ∈ s, if b k = l then J k else 0) + R l) :
    (∑ l ∈ s, z l * F l) = ∑ l ∈ s, ((z l - z (b l))*J l + z l*R l) := by
  have transport : (∑ l ∈ s, z l * (∑ k ∈ s, if b k = l then J k else 0)) =
      ∑ k ∈ s, z (b k)*J k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single_of_mem (b k) (stay k hk)]
    · simp
    · intro l _ h
      simp [Ne.symm h]
  calc
    _ = ∑ l ∈ s, z l * (J l - (∑ k ∈ s, if b k = l then J k else 0) + R l) :=
      Finset.sum_congr rfl fun l hl => by rw [divg l hl]
    _ = _ := by
      simp only [mul_add,mul_sub,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rw [transport]

theorem p4Q2PZ37BGE_balance {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F J R : ι → ℝ) (b : ι → ι) (stay : ∀ k ∈ s, b k ∈ s)
    (divg : ∀ l ∈ s, F l = J l - (∑ k ∈ s, if b k = l then J k else 0) + R l) :
    (∑ l ∈ s, F l) = ∑ l ∈ s, R l := by
  simpa using p4Q2PZ37BGE_parts s (fun _ => 1) F J R b stay divg

theorem p4Q2PZ37BGE_anchor {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F R : ι → ℝ) (i : ι) (hi : i ∈ s) :
    (∑ l ∈ s, F l) = (∑ l ∈ s, R l) ↔
      ∃ J : ι → ℝ, ∀ l ∈ s, F l = J l - (∑ k ∈ s, if i = l then J k else 0) + R l := by
  constructor
  · intro h
    refine ⟨fun l => F l - R l,fun l _ => ?_⟩
    by_cases e : i = l
    · simp [e,Finset.sum_sub_distrib,h]
    · simp [e]
  · rintro ⟨J,h⟩
    exact p4Q2PZ37BGE_balance s F J R (fun _ => i) (fun _ _ => hi) h

theorem p4Q2PZ37BGE_envelope (u v j r a L C P H e : ℝ)
    (hu : |u| ≤ a*L*a^3) (hv : |v| ≤ P*a^3) (hj : |j| ≤ C*e) (hr : |r| ≤ a*H*e) :
    |u*j + v*r| ≤ a*(L*C+P*H)*(a^3*e) := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul hu hj (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul hv hr (abs_nonneg _) ((abs_nonneg _).trans hv))).trans_eq (by ring)

theorem p4Q2PZ37BGE_sum
    (s : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → ℝ) (a A m W : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (mass : (∑ i ∈ s, |z i|) ≤ W)
    (K : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (b : (Fin 3 → ℤ) → (Fin 3 → ℤ) → (Fin 3 → ℤ)) (J R : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (stay : ∀ i ∈ s, ∀ k ∈ s, b i k ∈ s)
    (divg : ∀ i ∈ s, ∀ l ∈ s, K 0 i l - K 1 i l =
      J i l - (∑ k ∈ s, if b i k = l then J i k else 0) + R i l)
    (L C P H : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (grad : ∀ i ∈ s, ∀ l ∈ s, |z l - z (b i l)| ≤ a*L*a^3)
    (size : ∀ l ∈ s, |z l| ≤ P*a^3)
    (flux : ∀ i ∈ s, ∀ l ∈ s, |J i l| ≤ C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (remn : ∀ i ∈ s, ∀ l ∈ s, |R i l| ≤ a*H * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) :
    (∑ i ∈ s, ∑ l ∈ s, z i * (z l * (K 0 i l - K 1 i l))) ≤ a*(W*(L*C+P*H)*(A+2/m)^3) := by
  let G := fun i l => (z l - z (b i l))*J i l + z l*R i l
  have eq (i) (hi : i ∈ s) : (∑ l ∈ s, z i * (z l * (K 0 i l - K 1 i l))) =
      ∑ l ∈ s, z i * G i l := by
    rw [← Finset.mul_sum,← Finset.mul_sum]
    exact congrArg (z i * ·) (p4Q2PZ37BGE_parts s z (fun l => K 0 i l - K 1 i l)
      (J i) (R i) (b i) (stay i hi) (divg i hi))
  rw [Finset.sum_congr rfl eq]
  refine (p4Q2PZ37BGC_sum s a A m ha haA hm z W mass (fun i l => z i * G i l)
    (a*(L*C+P*H)) (by positivity) ?_).trans_eq (by ring)
  intro i hi l hl
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_assoc |z i|]
  exact mul_le_mul_of_nonneg_left (p4Q2PZ37BGE_envelope _ _ _ _ a L C P H _
    (grad i hi l hl) (size l hl) (flux i hi l hl) (remn i hi l hl)) (abs_nonneg _)

theorem p4Q2PZ37BGE_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω)
    (p : (Fin 3 → ℤ) → E)
    (s : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → ℝ) (a A m W : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (mass : (∑ i ∈ s, |z i|) ≤ W)
    (K : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (b : (Fin 3 → ℤ) → (Fin 3 → ℤ) → (Fin 3 → ℤ)) (J R : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (stay : ∀ i ∈ s, ∀ k ∈ s, b i k ∈ s)
    (divg : ∀ i ∈ s, ∀ l ∈ s, K 0 i l - K 1 i l =
      J i l - (∑ k ∈ s, if b i k = l then J i k else 0) + R i l)
    (L C P H : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (grad : ∀ i ∈ s, ∀ l ∈ s, |z l - z (b i l)| ≤ a*L*a^3)
    (size : ∀ l ∈ s, |z l| ≤ P*a^3)
    (flux : ∀ i ∈ s, ∀ l ∈ s, |J i l| ≤ C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (remn : ∀ i ∈ s, ∀ l ∈ s, |R i l| ≤ a*H * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (raw : ∀ j i l, K j i l = ⟪p i,((U^2)^j) (p l)⟫_ℝ - ⟪Ω,p i⟫_ℝ * ⟪Ω,p l⟫_ℝ) :
    let x := ∑ i ∈ s, z i • (p i - ⟪Ω,p i⟫_ℝ • Ω)
    ⟪Ω,x⟫_ℝ = 0 ∧ ‖x‖^2 - ‖U x‖^2 ≤ a*(W*(L*C+P*H)*(A+2/m)^3) := by
  obtain ⟨orth,expand⟩ := p4Q2PZ37BGB_average U ad Ω unit fix s z p K raw
  refine ⟨orth,?_⟩
  have h := p4Q2PZ37BGE_sum s z a A m W ha haA hm mass K b J R stay divg L C P H hL hC hP hH grad size flux remn
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  rw [← expand 0,← expand 1,pow_zero,ContinuousLinearMap.one_apply,pow_one] at h
  exact h

theorem p4Q2PZ37BGE_form {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (x : E) : ⟪x,x - (U^2) x⟫_ℝ = ‖x‖^2 - ‖U x‖^2 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq,(p4Q2PZ37BDH_square U ad).2.2]

theorem p4Q2PZ37BGE_split {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E →L[ℝ] E) (y r : E) :
    ‖y+r‖^2 - ‖U (y+r)‖^2 = (‖y‖^2 - ‖U y‖^2) + (‖r‖^2 - ‖U r‖^2) +
      2*(⟪y,r⟫_ℝ - ⟪U y,U r⟫_ℝ) := by
  rw [map_add]
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right]
  rw [real_inner_comm y r,real_inner_comm (U y) (U r)]
  ring

theorem p4Q2PZ37BGE_upper {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (y r : E) (a D G : ℝ)
    (upper : ‖y‖^2 - ‖U y‖^2 ≤ a*D) (fine : ‖r‖^2 ≤ a*G) :
    ‖y+r‖^2 - ‖U (y+r)‖^2 ≤ a*(2*(D+G)) := by
  rw [p4Q2PZ37BGE_split]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((U.le_opNorm (y + -r)).trans
    ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (one_mul _))) 2
  have pos := sub_nonneg.mpr h
  rw [p4Q2PZ37BGE_split,map_neg,norm_neg,norm_neg,inner_neg_right,inner_neg_right] at pos
  linarith only [pos,upper,fine,sq_nonneg ‖U r‖]

theorem p4Q2PZ37BGE_coarse {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (y r : E) (a D G α γ θ : ℝ)
    (upper : ‖y‖^2 - ‖U y‖^2 ≤ a*D) (fine : ‖r‖^2 ≤ a*G)
    (hy : α*‖y‖^2 ≤ ‖y‖^2 - ‖U y‖^2) (hr : γ*‖r‖^2 ≤ ‖r‖^2 - ‖U r‖^2)
    (ht : θ < 1) (cross : -(θ*((‖y‖^2 - ‖U y‖^2)+(‖r‖^2 - ‖U r‖^2))) ≤
      2*(⟪y,r⟫_ℝ - ⟪U y,U r⟫_ℝ)) :
    (1-θ)*min α γ*(‖y‖^2+‖r‖^2) ≤ ‖y+r‖^2 - ‖U (y+r)‖^2 ∧
      ‖y+r‖^2 - ‖U (y+r)‖^2 ≤ a*(2*(D+G)) := by
  rw [p4Q2PZ37BGE_split]
  refine ⟨p4Q2PZ37BFN_block _ _ _ _ _ _ _ _ (sq_nonneg _) (sq_nonneg _) hy hr ht cross,?_⟩
  rw [← p4Q2PZ37BGE_split]
  exact p4Q2PZ37BGE_upper U hn y r a D G upper fine

theorem p4Q2PZ37BGE_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω)
    (hn : ‖U‖ ≤ 1) (p : (Fin 3 → ℤ) → E)
    (s : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → ℝ) (a A m W : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (mass : (∑ i ∈ s, |z i|) ≤ W)
    (K : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (b : (Fin 3 → ℤ) → (Fin 3 → ℤ) → (Fin 3 → ℤ)) (J R : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (stay : ∀ i ∈ s, ∀ k ∈ s, b i k ∈ s)
    (divg : ∀ i ∈ s, ∀ l ∈ s, K 0 i l - K 1 i l =
      J i l - (∑ k ∈ s, if b i k = l then J i k else 0) + R i l)
    (L C P H : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (grad : ∀ i ∈ s, ∀ l ∈ s, |z l - z (b i l)| ≤ a*L*a^3)
    (size : ∀ l ∈ s, |z l| ≤ P*a^3)
    (flux : ∀ i ∈ s, ∀ l ∈ s, |J i l| ≤ C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (remn : ∀ i ∈ s, ∀ l ∈ s, |R i l| ≤ a*H * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (raw : ∀ j i l, K j i l = ⟪p i,((U^2)^j) (p l)⟫_ℝ - ⟪Ω,p i⟫_ℝ * ⟪Ω,p l⟫_ℝ)
    (v : E) (q : ℕ) (B η ρ M : ℝ)
    (near : η ≤ ⟪∑ i ∈ s, z i • (p i - ⟪Ω,p i⟫_ℝ • Ω),v⟫_ℝ) (hi : ‖v‖^2 ≤ B)
    (hr : 0 ≤ ρ) (budget : 2*(q : ℝ)*(a*(W*(L*C+P*H)*(A+2/m)^3))*B ≤ ρ^2)
    (gap : ρ < η) (hM : 0 < M) (test : ‖∑ i ∈ s, z i • (p i - ⟪Ω,p i⟫_ℝ • Ω)‖^2 ≤ M) :
    0 < (η-ρ)^2/M ∧ (η-ρ)^2/M ≤ ‖(U^q) v‖^2 := by
  have loss := (p4Q2PZ37BGE_energy U ad Ω unit fix p s z a A m W ha haA hm mass K b J R stay divg L C P H hL hC hP hH grad size flux remn raw).2
  exact p4Q2PZ37BGD_lower U ad hn _ v q a _ B η ρ near hi loss hr budget gap M hM test

theorem p4Q2PZ37BGE_survive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (hn : ‖U‖ ≤ 1) (y r v : E) (q : ℕ) (a D G B η ρ : ℝ)
    (upper : ‖y‖^2 - ‖U y‖^2 ≤ a*D) (fine : ‖r‖^2 ≤ a*G)
    (near : η ≤ ⟪y+r,v⟫_ℝ) (hi : ‖v‖^2 ≤ B)
    (hr : 0 ≤ ρ) (budget : 2*(q : ℝ)*(a*(2*(D+G)))*B ≤ ρ^2)
    (gap : ρ < η) (M : ℝ) (hM : 0 < M) (test : ‖y+r‖^2 ≤ M)
    (δ L : ℝ) (ha : 0 < a) (hd : 0 < δ) (depth : δ ≤ a*((q : ℝ)+1))
    (hL : 0 ≤ L) (small : 2*a*L ≤ 1) (rate : B/δ ≤ L*((η-ρ)^2/M)) :
    let b := (η-ρ)^2/M
    let C := fun j : ℕ => ‖(U^j) v‖^2
    0 < b ∧ b ≤ C q ∧ C q ≤ B ∧ 0 ≤ C q - C (q+1) ∧ C q - C (q+1) ≤ a*(B/δ) ∧
      ∀ k : ℕ, Real.exp (-L*(2*a*k))*b ≤ C (q+k) := by
  refine p4Q2PZ37BGD_survive U ad hn (y+r) v q a (2*(D+G)) B η ρ near hi ?_ hr budget
    gap M hM test δ L ha hd depth hL small rate
  exact p4Q2PZ37BGE_upper U hn y r a D G upper fine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_parts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_anchor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_envelope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_form
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_coarse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGE_survive
