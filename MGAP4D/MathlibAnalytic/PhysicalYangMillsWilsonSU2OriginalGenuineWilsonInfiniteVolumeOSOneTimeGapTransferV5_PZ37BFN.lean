import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSFiniteEnergyBandV5_PZ37BFM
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

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000

/-- Pass the centered diagonal form at a single physical Euclidean time. -/
theorem p4Q2PZ37BFN_pass (τ N C : ℕ → ℝ) (t m r c : ℝ)
    (ht : Tendsto τ atTop (𝓝 t)) (hn : Tendsto N atTop (𝓝 r))
    (hc : Tendsto C atTop (𝓝 c))
    (h : ∀ᶠ n in atTop, 0 ≤ C n ∧ C n ≤ Real.exp (-m * τ n) * N n ^ 2) :
    0 ≤ c ∧ c ≤ Real.exp (-m * t) * r ^ 2 := by
  have he := ((tendsto_const_nhds (x := -m)).mul ht).rexp.mul (hn.pow 2)
  exact ⟨ge_of_tendsto hc (h.mono fun _ a => a.1),
    le_of_tendsto_of_tendsto hc he (h.mono fun _ a => a.2)⟩

/-- H is the specified vacuum complement. D consists of all finite test sums. -/
theorem p4Q2PZ37BFN_dense {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (hd : DenseRange X)
    (S : H →L[ℂ] H) (τ : ℕ → ℝ) (N C : D → ℕ → ℝ) (t m : ℝ)
    (ht : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (N f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,S (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * N f n ^ 2) :
    ∀ x, 0 ≤ (⟪x,S x⟫_ℂ).re ∧ (⟪x,S x⟫_ℂ).re ≤ Real.exp (-m * t) * ‖x‖ ^ 2 := by
  have cq : Continuous (fun x : H => (⟪x,S x⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_id.inner S.continuous)
  have cu : Continuous (fun x : H => Real.exp (-m * t) * ‖x‖ ^ 2) := by fun_prop
  intro x
  refine closure_minimal (s := Set.range X) ?_
    ((isClosed_le continuous_const cq).inter (isClosed_le cq cu)) (hd x)
  rintro _ ⟨f,rfl⟩
  exact p4Q2PZ37BFN_pass τ (N f) (C f) t m _ _ ht (hn f) (hc f) (h f)

/-- Spectral theorem input: each upper cut above a spectral point admits a
unit vector localized below that cut, with its own Laplace spectral law. -/
theorem p4Q2PZ37BFN_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : H →L[ℂ] H) (t m : ℝ) (ht : 0 < t) (σ : Set ℝ)
    (bound : ∀ x, 0 ≤ (⟪x,S x⟫_ℂ).re ∧ (⟪x,S x⟫_ℂ).re ≤ Real.exp (-m * t) * ‖x‖ ^ 2)
    (loc : ∀ energyPt ∈ σ, ∀ b : ℝ, energyPt < b → ∃ x : H, ‖x‖ = 1 ∧
      ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ y ∂ρ, y ≤ b) ∧
        Integrable (fun y => Real.exp (-y * t)) ρ ∧
        (⟪x,S x⟫_ℂ).re = ∫ y, Real.exp (-y * t) ∂ρ) :
    σ ⊆ Ici m := by
  intro z hz
  change m ≤ z
  by_contra! h
  obtain ⟨b,hb,bm⟩ := exists_between h
  obtain ⟨x,hx,ρ,hρ,hs,hi,he⟩ := loc z hz b hb
  letI : IsProbabilityMeasure ρ := hρ
  have lo : Real.exp (-b*t) ≤ ∫ y, Real.exp (-y*t) ∂ρ := by
    have aux := integral_mono_ae (integrable_const (μ := ρ) (Real.exp (-b*t))) hi
      (hs.mono fun y hy => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hy) ht.le))
    simpa using aux
  have up := (bound x).2
  rw [hx, one_pow, mul_one, he] at up
  exact (not_le_of_gt (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg bm) ht)))
    (lo.trans up)

/-- Nontriviality requires a separate positive lower bound for the same vector. -/
theorem p4Q2PZ37BFN_band {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) (S : H →L[ℂ] H) (ρ : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ρ n)]
    (τ : ℕ → ℝ) (m t B ε : ℝ) (hm : 0 ≤ m) (ht : 0 < t) (he : 0 < ε)
    (tk : Tendsto τ atTop (𝓝 t)) (hρ : ∀ᶠ n in atTop, ∀ᵐ y ∂ρ n, m ≤ y)
    (hb : ∀ᶠ n in atTop, (ρ n).real univ ≤ B)
    (hc : ∀ᶠ n in atTop, ε ≤ ∫ y, Real.exp (-(τ n)*y) ∂ρ n)
    (conv : Tendsto (fun n => ∫ y, Real.exp (-(τ n)*y) ∂ρ n) atTop (𝓝 (⟪x,S x⟫_ℂ).re)) :
    x ≠ 0 ∧ ∀ᶠ n in atTop, ε/2 ≤ (ρ n).real (Icc m (2*Real.log (2*B/ε)/t)) := by
  refine ⟨?_,p4Q2PZ37BFM_sequence ρ τ m t B ε hm ht he tk hρ hb hc⟩
  have lo := ge_of_tendsto conv hc
  intro h
  subst x
  exact (not_le_of_gt he) (by simpa using lo)

/-- A one-step estimate propagated by adjacent correlation ratios. -/
theorem p4Q2PZ37BFN_lower (A : ℕ → ℝ) (a L b : ℝ) (hb : b ≤ A 0)
    (hp : ∀ j, 0 < A j) (step : Real.exp (-L*(2*a)) * A 0 ≤ A 1)
    (ratio : ∀ j, A (j+1) / A j ≤ A (j+2) / A (j+1)) (k : ℕ) :
    Real.exp (-L*(2*a*k)) * b ≤ A k := by
  have q : ∀ j, Real.exp (-L*(2*a)) ≤ A (j+1) / A j := by
    intro j
    induction j with
    | zero => exact (le_div_iff₀ (hp 0)).mpr step
    | succ j ih => exact ih.trans (ratio j)
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    rw [Nat.cast_succ, show -L*(2*a*((k:ℝ)+1)) = -L*(2*a) + -L*(2*a*k) by ring,
      Real.exp_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans
      ((le_div_iff₀ (hp k)).mp (q k))

/-- One blocking step with relative control of the real cross form. -/
theorem p4Q2PZ37BFN_block (X Y P Q R α γ η : ℝ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hp : α*X ≤ P) (hq : γ*Y ≤ Q)
    (hη : η < 1) (cross : -(η*(P+Q)) ≤ 2*R) :
    (1-η)*min α γ*(X+Y) ≤ P+Q+2*R := by
  have h := add_le_add ((mul_le_mul_of_nonneg_right (min_le_left α γ) hx).trans hp)
    ((mul_le_mul_of_nonneg_right (min_le_right α γ) hy).trans hq)
  rw [mul_assoc, mul_add (min α γ)]
  exact (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hη.le)).trans (by linarith)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFN_pass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFN_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFN_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFN_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFN_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFN_block
