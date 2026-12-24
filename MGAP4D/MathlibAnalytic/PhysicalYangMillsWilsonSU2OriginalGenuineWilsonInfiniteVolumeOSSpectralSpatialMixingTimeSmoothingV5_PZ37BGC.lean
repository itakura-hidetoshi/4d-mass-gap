import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCenteredPlaquetteCovarianceV5_PZ37BGB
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

theorem p4Q2PZ37BGC_lattice (s : Finset (Fin 3 → ℤ)) (a A m : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (i : (Fin 3 → ℤ)) :
    a^3 * (∑ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) ≤ (A + 2/m)^3 := by
  let f : (Fin 3 → ℤ) → ℤ × ℤ × ℤ := fun l => (l 0 - i 0,l 1 - i 1,l 2 - i 2)
  let d := fun (j : Fin 3) => s.image (fun l => l j - i j)
  let b := d 0 ∪ d 1 ∪ d 2
  let F := fun x : ℤ × ℤ × ℤ =>
    Real.exp (-(m*a) * ((x.1.natAbs : ℝ) + x.2.1.natAbs + x.2.2.natAbs))
  have inj : Function.Injective f := by
    intro x y h
    simp only [f,Prod.mk.injEq,sub_left_inj] at h
    funext j
    fin_cases j
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have sub : s.image f ⊆ b ×ˢ (b ×ˢ b) := by
    intro x hx
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
    have mem (j : Fin 3) : l j - i j ∈ d j := Finset.mem_image.mpr ⟨l,hl,rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (mem 0)))),Finset.mem_product.mpr ⟨Finset.mem_union.mpr
      (Or.inl (Finset.mem_union.mpr (Or.inr (mem 1)))),Finset.mem_union.mpr (Or.inr (mem 2))⟩⟩
  have h : (∑ x ∈ s.image f, F x) ≤ ∑ x ∈ b ×ˢ (b ×ˢ b), F x :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_image inj.injOn,Finset.sum_product] at h
  simp only [Finset.sum_product] at h
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg ha.le 3)).trans
    (p4Q2PZ37BFS_lattice a A m ha haA hm b)

theorem p4Q2PZ37BGC_yoshida (β : ℝ) (hb : |β| ≤ 1/6912)
    (r n : ℕ) (x u v c m a : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (i l : (Fin 3 → ℤ)) (sep : (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) ≤ 3 * (n : ℝ))
    (rate : 3*(m*a) ≤ 7/23040) (hm : 0 ≤ m*a)
    (near : |x| ≤ u*v)
    (far : r < n → |x| ≤ c * Real.exp (-(7/23040 : ℝ)*((n-r : ℕ) : ℝ))) :
    |x| ≤ (max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ))) * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) := by
  have h := p4Q2PZ37BCZ_envelope β hb 0 r n |x| u v c hu hv
    (by simpa using near) (fun hn => by simpa using far hn)
  simp only [NNReal.coe_zero,mul_zero,zero_sub,← neg_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    ((mul_nonneg hu hv).trans (le_max_left _ _)) (Real.exp_pos _).le)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left sep hm,
    mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

theorem p4Q2PZ37BGC_row (s : Finset (Fin 3 → ℤ)) (a A m : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (env : ∀ l ∈ s, F l ≤ C * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))) :
    (∑ l ∈ s, F l) ≤ C * (A + 2/m)^3 := by
  refine (Finset.sum_le_sum env).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (p4Q2PZ37BGC_lattice s a A m ha haA hm i) hC

theorem p4Q2PZ37BGC_sum (s : Finset (Fin 3 → ℤ)) (a A m : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (w : (Fin 3 → ℤ) → ℝ) (W : ℝ) (mass : (∑ i ∈ s, |w i|) ≤ W)
    (F : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (env : ∀ i ∈ s, ∀ l ∈ s, F i l ≤ (|w i| * C) * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))) :
    (∑ i ∈ s, ∑ l ∈ s, F i l) ≤ W * C * (A + 2/m)^3 := by
  have h (i) (hi : i ∈ s) := p4Q2PZ37BGC_row s a A m ha haA hm i (F i) (|w i| * C)
    (mul_nonneg (abs_nonneg _) hC) (env i hi)
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  have hA := ha.trans_le haA
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mass hC) (by positivity)

theorem p4Q2PZ37BGC_variance (s : Finset (Fin 3 → ℤ)) (a A m : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (w : (Fin 3 → ℤ) → ℝ) (W : ℝ) (mass : (∑ i ∈ s, |w i|) ≤ W)
    (F : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (q : ℕ)
    (M ε : ℝ) (hM : 0 ≤ M) (he : 0 ≤ ε) (u : (Fin 3 → ℤ) → ℝ) (b : ℝ)
    (mix : ∀ i ∈ s, ∀ l ∈ s, |F 0 i l| ≤ (|w i| * M) * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (core : ∀ i ∈ s, ∀ l ∈ s, u i * u l - F q i l ≤ (|w i| * ε) * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (margin : b ≤ (∑ i ∈ s, u i)^2 - W * ε * (A + 2/m)^3) :
    b ≤ (∑ i ∈ s, ∑ l ∈ s, F q i l) ∧ (∑ i ∈ s, ∑ l ∈ s, F 0 i l) ≤ W * M * (A + 2/m)^3 := by
  have low := p4Q2PZ37BGC_sum s a A m ha haA hm w W mass
    (fun i l => u i * u l - F q i l) ε he core
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul] at low
  rw [pow_two] at margin
  refine ⟨by linarith only [margin,low],?_⟩
  exact p4Q2PZ37BGC_sum s a A m ha haA hm w W mass (F 0) M hM
    (fun i hi l hl => (le_abs_self _).trans (mix i hi l hl))

theorem p4Q2PZ37BGC_time {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (hn : ‖U‖ ≤ 1) (v : E) (C : ℕ → ℝ)
    (curve : ∀ j, C j = ‖(U^j) v‖^2) :
    Antitone C ∧ ∀ q : ℕ, ((q : ℝ)+1) * (C q - C (q+1)) ≤ C 0 := by
  have dec : Antitone C := by
    apply antitone_nat_of_succ_le
    intro n
    rw [curve,curve,pow_succ' U n,ContinuousLinearMap.mul_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) ((U.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (one_mul _))) 2
  have convex (n : ℕ) : C (n+1) - C (n+2) ≤ C n - C (n+1) := by
    have h := p4Q2PZ37BGB_moments U ad v C curve n
    have pos : 0 ≤ C n := by rw [curve]; exact sq_nonneg _
    have pos' : 0 ≤ C (n+2) := by rw [curve]; exact sq_nonneg _
    by_contra! bad
    have hp : 0 < 2*C (n+1) - (C n+C (n+2)) := by linarith
    have hq : 0 < 2*C (n+1) + (C n+C (n+2)) := by linarith
    nlinarith only [h,sq_nonneg (C n - C (n+2)),mul_pos hp hq]
  have aux (n : ℕ) : ((n : ℝ)+1) * (C n - C (n+1)) + C (n+1) ≤ C 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith only [ih,mul_le_mul_of_nonneg_left (convex n) (by positivity : 0 ≤ (n:ℝ)+1)]
  refine ⟨dec,fun q => le_trans (le_add_of_nonneg_right ?_) (aux q)⟩
  rw [curve]
  exact sq_nonneg _

theorem p4Q2PZ37BGC_loss {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (hn : ‖U‖ ≤ 1) (v : E) (C : ℕ → ℝ)
    (curve : ∀ j, C j = ‖(U^j) v‖^2) (q : ℕ) (a δ B : ℝ)
    (ha : 0 < a) (hd : 0 < δ) (depth : δ ≤ a*((q : ℝ)+1)) (hi : C 0 ≤ B) :
    C q ≤ B ∧ 0 ≤ C q - C (q+1) ∧ C q - C (q+1) ≤ a*(B/δ) := by
  obtain ⟨dec,bound⟩ := p4Q2PZ37BGC_time U ad hn v C curve
  have pos := sub_nonneg.mpr (dec (Nat.le_succ q))
  refine ⟨(dec (Nat.zero_le q)).trans hi,pos,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right depth pos,
    mul_le_mul_of_nonneg_left ((bound q).trans hi) ha.le]

theorem p4Q2PZ37BGC_order (a C D : ℕ → ℝ) (δ B : ℝ) (hd : 0 < δ)
    (q : ℕ → ℕ) (h : ∀ᶠ n in atTop, 0 < a n ∧ δ ≤ a n*((q n : ℝ)+1) ∧
      0 ≤ D n ∧ ((q n : ℝ)+1) * D n ≤ C n ∧ C n ≤ B) :
    Asymptotics.IsBigO atTop D a := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨B/δ,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨ha,depth,pos,bound,hi⟩ := hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pos,abs_of_pos ha,
    mul_comm (B/δ),← mul_div_assoc,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right depth pos,mul_le_mul_of_nonneg_left (bound.trans hi) ha.le]

theorem p4Q2PZ37BGC_mix (s : Finset (Fin 3 → ℤ)) (a A m : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (β : ℝ) (hb : |β| ≤ 1/6912) (rate : 3*(m*a) ≤ 7/23040)
    (i : (Fin 3 → ℤ)) (K w : (Fin 3 → ℤ) → ℝ) (P u v c : ℝ) (hP : 0 ≤ P)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (r : ℕ) (n : (Fin 3 → ℤ) → ℕ)
    (weight : ∀ l ∈ s, |w l| ≤ P*a^3)
    (sep : ∀ l ∈ s, (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) ≤ 3 * (n l : ℝ))
    (near : ∀ l ∈ s, |K l| ≤ u*v)
    (far : ∀ l ∈ s, r < n l → |K l| ≤ c * Real.exp (-(7/23040 : ℝ)*((n l-r : ℕ) : ℝ))) :
    let C := max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ))
    (∀ l ∈ s, |w i * (w l * K l)| ≤ (|w i| * (P*C)) * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))) ∧
    (∑ l ∈ s, |w i * (w l * K l)|) ≤ |w i| * (P*C) * (A + 2/m)^3 := by
  let C := max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ))
  have pos : 0 ≤ C := mul_nonneg ((mul_nonneg hu hv).trans (le_max_left _ _)) (Real.exp_pos _).le
  have h (l) (hl : l ∈ s) : |w i * (w l * K l)| ≤ (|w i| * (P*C)) * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) := by
    have hk := p4Q2PZ37BGC_yoshida β hb r (n l) (K l) u v c m a hu hv i l (sep l hl)
      rate (mul_nonneg hm.le ha.le) (near l hl) (far l hl)
    rw [abs_mul,abs_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (weight l hl) hk (abs_nonneg _) (by positivity))
      (abs_nonneg (w i))).trans_eq ?_
    dsimp only [C]
    ring
  exact ⟨h,p4Q2PZ37BGC_row s a A m ha haA hm i (fun l => |w i * (w l * K l)|)
    (|w i| * (P*C)) (by positivity) h⟩

theorem p4Q2PZ37BGC_direct (s : Finset (Fin 3 → ℤ)) (a A m : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (w : (Fin 3 → ℤ) → ℝ) (W : ℝ) (mass : (∑ i ∈ s, |w i|) ≤ W)
    (F : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (diff : ∀ i ∈ s, ∀ l ∈ s,
      |F 0 i l - F 1 i l| ≤ (|w i| * (a*D)) * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))) :
    |(∑ i ∈ s, ∑ l ∈ s, F 0 i l) - (∑ i ∈ s, ∑ l ∈ s, F 1 i l)| ≤ a*(W*D*(A + 2/m)^3) := by
  have h := p4Q2PZ37BGC_sum s a A m ha haA hm w W mass
    (fun i l => |F 0 i l - F 1 i l|) (a*D) (mul_nonneg ha.le hD) diff
  rw [show a*(W*D*(A + 2/m)^3) = W*(a*D)*(A + 2/m)^3 by ring]
  simp only [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans h)

theorem p4Q2PZ37BGC_estimate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (hn : ‖U‖ ≤ 1)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω)
    (s : Finset (Fin 3 → ℤ)) (a A m : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m)
    (w : (Fin 3 → ℤ) → ℝ) (W : ℝ) (mass : (∑ i ∈ s, |w i|) ≤ W) (p : (Fin 3 → ℤ) → E)
    (K : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (raw : ∀ j i l, K j i l = ⟪p i,((U^2)^j) (p l)⟫_ℝ - ⟪Ω,p i⟫_ℝ * ⟪Ω,p l⟫_ℝ)
    (F : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (eq : ∀ j i l, F j i l = w i * (w l * K j i l)) (q : ℕ)
    (M ε : ℝ) (hM : 0 ≤ M) (he : 0 ≤ ε) (u : (Fin 3 → ℤ) → ℝ) (b : ℝ)
    (mix : ∀ i ∈ s, ∀ l ∈ s, |F 0 i l| ≤ (|w i| * M) * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (core : ∀ i ∈ s, ∀ l ∈ s, u i * u l - F q i l ≤ (|w i| * ε) * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (margin : b ≤ (∑ i ∈ s, u i)^2 - W * ε * (A + 2/m)^3)
    (δ L : ℝ) (hd : 0 < δ) (depth : δ ≤ a*((q:ℝ)+1))
    (hb : 0 < b) (hL : 0 ≤ L) (small : 2*a*L ≤ 1) (budget : W*M*(A + 2/m)^3/δ ≤ L*b) :
    let v := ∑ i ∈ s, w i • (p i - ⟪Ω,p i⟫_ℝ • Ω)
    let C := fun j : ℕ => ‖(U^j) v‖^2
    ⟪Ω,v⟫_ℝ = 0 ∧ b ≤ C q ∧ C q ≤ W*M*(A + 2/m)^3 ∧
      0 ≤ C q - C (q+1) ∧ C q - C (q+1) ≤ a*(W*M*(A + 2/m)^3/δ) ∧
      ∀ k : ℕ, b * Real.exp (-L*(2*a*k)) ≤ C (q+k) := by
  let v := ∑ i ∈ s, w i • (p i - ⟪Ω,p i⟫_ℝ • Ω)
  let C := fun j : ℕ => ‖(U^j) v‖^2
  obtain ⟨orth,h⟩ := p4Q2PZ37BGB_average U ad Ω unit fix s w p K raw
  have expand (j : ℕ) : C j = ∑ i ∈ s, ∑ l ∈ s, F j i l := by
    simp only [eq]
    exact h j
  obtain ⟨lo,hi⟩ := p4Q2PZ37BGC_variance s a A m ha haA hm w W mass F q M ε hM he u b mix core margin
  rw [← expand] at lo hi
  obtain ⟨up,pos,loss⟩ := p4Q2PZ37BGC_loss U ad hn v C (fun _ => rfl) q a δ _ ha hd depth hi
  have curve (k : ℕ) : C (q+k) = ‖(U^k) ((U^q) v)‖^2 := by
    unfold C
    rw [Nat.add_comm q k,pow_add,ContinuousLinearMap.mul_apply]
  have step : C q - C (q+1) ≤ a*L*b :=
    loss.trans ((mul_le_mul_of_nonneg_left budget ha.le).trans_eq (mul_assoc a L b).symm)
  have low := p4Q2PZ37BGB_propagate U ad ((U^q) v) (fun k => C (q+k)) curve a L b
    hb ha hL small lo step
  refine ⟨orth,lo,up,pos,loss,?_⟩
  intro k
  rw [mul_comm b]
  exact low k

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_lattice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_yoshida
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_order
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_direct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGC_estimate
