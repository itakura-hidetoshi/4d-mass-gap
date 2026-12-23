import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralBochnerResolventInverseV5_PZ37BFX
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

theorem p4Q2PZ37BFY_origin {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (R : H →L[ℂ] H) (rep : ∀ x, R x = ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x) (y z : H) :
    R (y+z) = y ↔ HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0 := by
  simpa only [show y - (y+z) = -z by abel] using
    p4Q2PZ37BFX_inverse T init law contract sc R rep (y+z) y

theorem p4Q2PZ37BFY_injective {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (R : H →L[ℂ] H) (rep : ∀ x, R x = ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x) :
    Function.Injective R := by
  intro f g h
  have hf := (p4Q2PZ37BFX_inverse T init law contract sc R rep f (R g)).mp h
  have hg := (p4Q2PZ37BFX_inverse T init law contract sc R rep g (R g)).mp rfl
  have e := UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffOn_Ici 0 0 self_mem_Ici) hf hg
  rw [sub_eq_add_neg,sub_eq_add_neg,add_right_inj,neg_inj] at e
  exact e

theorem p4Q2PZ37BFY_symmetric {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (init : ∀ x, T 0 x = x)
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a)
    (Q : Submodule ℂ (H × H))
    (origin : ∀ y z, (y,z) ∈ Q → HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0) :
    Q ≤ Q.adjoint := by
  rintro ⟨x,w⟩ hx
  rw [Submodule.mem_adjoint_iff]
  intro y z hy
  have l := (origin y z hy).inner ℂ (hasDerivAt_const (0 : ℝ) x).hasDerivWithinAt
  have r := (hasDerivAt_const (0 : ℝ) y).hasDerivWithinAt.inner ℂ (origin x w hx)
  have eq (a : ℝ) (ha : a ∈ Ici (0 : ℝ)) : ⟪y,T a x⟫_ℂ = ⟪T a y,x⟫_ℂ :=
    (congrArg (fun A : H →L[ℂ] H => ⟪y,A x⟫_ℂ) (sym a ha).symm).trans
      (ContinuousLinearMap.adjoint_inner_right (T a) y x)
  have e := l.congr (f₁ := fun a => ⟪y,T a x⟫_ℂ) eq (by simp only [init])
  have he := UniqueDiffWithinAt.eq_deriv (Ici (0 : ℝ)) (uniqueDiffOn_Ici 0 0 self_mem_Ici) e r
  change ⟪z,x⟫_ℂ - ⟪y,w⟫_ℂ = 0
  apply sub_eq_zero.mpr
  simpa only [inner_zero_right,inner_zero_left,zero_add,add_zero,inner_neg_left,
    inner_neg_right,neg_inj] using he

theorem p4Q2PZ37BFY_adjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (Q : Submodule ℂ (H × H))
    (mem : ∀ x w, (x,w) ∈ Q ↔ R (x+w) = x) (hs : Q ≤ Q.adjoint) :
    R.adjoint = R ∧ Q.adjoint = Q := by
  have pair (f : H) : (R f,f - R f) ∈ Q := by
    rw [mem,show R f + (f - R f) = f by abel]
  have sa := p4Q2PZ37BFT_symmetric Q hs R (fun f => by
    rw [neg_one_smul,← sub_eq_add_neg]
    exact pair f)
  refine ⟨sa,le_antisymm ?_ hs⟩
  rintro ⟨x,w⟩ hx
  rw [mem]
  refine ext_inner_left ℂ fun f => ?_
  have h := (Submodule.mem_adjoint_iff Q _).mp hx _ _ (pair f)
  change ⟪f - R f,x⟫_ℂ - ⟪R f,w⟫_ℂ = 0 at h
  rw [inner_sub_left] at h
  have e := ContinuousLinearMap.adjoint_inner_right R f (x+w)
  rw [sa,inner_add_right] at e
  rw [e,← sub_eq_zero.mp h]
  abel

theorem p4Q2PZ37BFY_dense {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (R : H →L[ℂ] H) (sa : R.adjoint = R) (inj : Function.Injective R) :
    DenseRange R := by
  have hk : R.ker = ⊥ := LinearMap.ker_eq_bot.mpr inj
  have h := R.orthogonal_ker
  rw [sa,hk,Submodule.bot_orthogonal_eq_top] at h
  intro x
  change x ∈ R.range.topologicalClosure
  rw [← h]
  exact Submodule.mem_top

theorem p4Q2PZ37BFY_graph {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a) :
    ∃ (R : H →L[ℂ] H) (Q : Submodule ℂ (H × H)),
      ‖R‖ ≤ 1 ∧ (∀ x, R x = ∫ u : ℝ in Ioi 0, Real.exp (-u) • T u x) ∧
      R.adjoint = R ∧ Function.Injective R ∧
      (∀ x w, (x,w) ∈ Q ↔ R (x+w) = x) ∧
      IsClosed (Q : Set (H × H)) ∧ Q.adjoint = Q ∧
      (∀ x w z, (x,w) ∈ Q → (x,z) ∈ Q → w = z) ∧
      {x | ∃ z, (x,z) ∈ Q} = Set.range R ∧ Dense {x | ∃ z, (x,z) ∈ Q} ∧
      (∀ y z, (y,z) ∈ Q ↔ HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0) := by
  obtain ⟨R,bound,rep⟩ := p4Q2PZ37BFX_construct T contract sc
  let A := ContinuousLinearMap.fst ℂ H H
  let B := ContinuousLinearMap.snd ℂ H H
  let L := R.comp (A + B) - A
  let Q := L.ker
  have mem (x w : H) : (x,w) ∈ Q ↔ R (x+w) = x := by
    change R (x+w) - x = 0 ↔ _
    exact sub_eq_zero
  have origin (y z : H) := (mem y z).trans (p4Q2PZ37BFY_origin T init law contract sc R rep y z)
  have inj := p4Q2PZ37BFY_injective T init law contract sc R rep
  have hs := p4Q2PZ37BFY_symmetric T init sym Q (fun y z => (origin y z).mp)
  obtain ⟨sa,ha⟩ := p4Q2PZ37BFY_adjoint R Q mem hs
  have dom : {x | ∃ z, (x,z) ∈ Q} = Set.range R := by
    ext x
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨x+z,(mem x z).mp hz⟩
    · rintro ⟨f,rfl⟩
      refine ⟨f - R f,?_⟩
      rw [mem,show R f + (f - R f) = f by abel]
  refine ⟨R,Q,bound,rep,sa,inj,mem,L.isClosed_ker,ha,?_,dom,?_,origin⟩
  · intro x w z hw hz
    exact add_left_cancel (inj (((mem x w).mp hw).trans ((mem x z).mp hz).symm))
  · rw [dom]
    exact p4Q2PZ37BFY_dense R sa inj

theorem p4Q2PZ37BFY_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (dense : DenseRange X)
    (T : ℝ → H →L[ℂ] H) (τ : ℕ → ℝ) (Ntest C : D → ℕ → ℝ) (t m : ℝ)
    (ht0 : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (Ntest f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,T t (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * Ntest f n ^ 2)
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (one : ∀ x, P univ x = x) (zero : ∀ x, P ∅ x = 0)
    (pos : ∀ x, P (Iio 0) x = 0)
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (sa : ∀ A, MeasurableSet A → (P A).adjoint = P A)
    (sigma : ∀ {ι : Type} [Countable ι] (U : ι → Set ℝ), (∀ i, MeasurableSet (U i)) →
      Pairwise (fun i j => Disjoint (U i) (U j)) → ∀ x, HasSum (fun i => P (U i) x) (P (⋃ i, U i) x))
    (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a)
    (lap : ∀ x, ∀ u : ℝ, 0 < u → (⟪x,T u x⟫_ℂ).re = ∫ s, Real.exp (-s * u) ∂μ x) :
    ∃ Q : Submodule ℂ (H × H), (∀ y z, (y,z) ∈ Q ↔ HasDerivWithinAt (fun a => T a y) (-z) (Ici 0) 0) ∧
      IsClosed (Q : Set (H × H)) ∧ Q.adjoint = Q ∧
    {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  obtain ⟨_,Q,_,_,_,_,_,hcQ,ha,_,_,_,origin⟩ := p4Q2PZ37BFY_graph T init law contract sc sym
  exact ⟨Q,origin,hcQ,ha,p4Q2PZ37BFX_gap X dense T τ Ntest C t m ht0 tk hn hc h P μ mass
    one zero pos mul Q hcQ ha sa sigma init law contract sc (fun y z => (origin y z).mp) lap⟩

theorem p4Q2PZ37BFY_average {ι : Type*} (s : Finset ι) (A : ℕ → ℝ)
    (d e loss : ι → ℝ) (a L b B : ℝ)
    (center : A 0 = ∑ i ∈ s, (d i + e i))
    (budget : (∑ i ∈ s, |e i|) ≤ min ((∑ i ∈ s, d i) - b) (B - ∑ i ∈ s, d i))
    (step : A 0 - A 1 = ∑ i ∈ s, loss i)
    (cost : ∀ i ∈ s, loss i ≤ (1 - Real.exp (-L*(2*a))) * (d i + e i))
    (hp : ∀ j, 0 < A j) (ratio : ∀ j, A (j+1) / A j ≤ A (j+2) / A (j+1)) :
    (b ≤ A 0 ∧ A 0 ≤ B) ∧ ∀ k : ℕ, Real.exp (-L*(2*a*k)) * b ≤ A k := by
  obtain ⟨hl,hu⟩ := le_min_iff.mp budget
  refine p4Q2PZ37BFO_variance A (∑ i ∈ s, d i) (∑ i ∈ s, |e i|) a L b B ?_
    (by linarith) (by linarith) ?_ hp ratio
  · rw [center,Finset.sum_add_distrib,add_sub_cancel_left]
    exact Finset.abs_sum_le_sum_abs _ _
  · rw [step,center,Finset.mul_sum]
    exact Finset.sum_le_sum cost

theorem p4Q2PZ37BFY_block (X Y P Q R α γ η : ℝ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hp : α*X ≤ P) (hq : γ*Y ≤ Q)
    (p : 0 ≤ P) (q : 0 ≤ Q) (h0 : 0 ≤ η) (hη : η < 1)
    (cross : R^2 ≤ η^2 * (P*Q)) :
    (1-η)*min α γ*(X+Y) ≤ P+Q+2*R := by
  apply p4Q2PZ37BFN_block X Y P Q R α γ η hx hy hp hq hη
  have sq : (2*R)^2 ≤ (η*(P+Q))^2 := by
    nlinarith only [cross,sq_nonneg (η*(P-Q))]
  nlinarith only [sq,mul_nonneg h0 (add_nonneg p q)]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFY_origin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFY_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFY_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFY_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFY_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFY_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFY_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFY_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFY_block
