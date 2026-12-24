import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSymmetricSemigroupGeneratorV5_PZ37BFY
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

theorem p4Q2PZ37BFZ_half {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a)
    (x : H) (u m : ℝ) (hu : 0 < u)
    (h : (⟪x,T u x⟫_ℂ).re ≤ Real.exp (-m*u) * ‖x‖ ^ 2) :
    (⟪x,T (u/2) x⟫_ℂ).re ≤ Real.exp (-m*(u/2)) * ‖x‖ ^ 2 := by
  have e := ContinuousLinearMap.adjoint_inner_right (T (u/2)) x (T (u/2) x)
  rw [sym _ (by positivity),← law _ _ (by positivity) (by positivity),add_halves] at e
  have hn : ‖T (u/2) x‖ ^ 2 ≤ Real.exp (-m*u) * ‖x‖ ^ 2 := by
    rw [e] at h
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (T (u/2) x)).symm.trans_le h
  have hb : ‖T (u/2) x‖ ≤ Real.exp (-m*(u/2)) * ‖x‖ := by
    have eq : (Real.exp (-m*(u/2)) * ‖x‖)^2 = Real.exp (-m*u) * ‖x‖^2 := by
      rw [mul_pow,pow_two,← Real.exp_add,show -m*(u/2) + -m*(u/2) = -m*u by ring]
    exact le_of_sq_le_sq (hn.trans_eq eq.symm) (by positivity)
  calc
    _ ≤ ‖⟪x,T (u/2) x⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ ‖x‖ * ‖T (u/2) x‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (Real.exp (-m*(u/2)) * ‖x‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

theorem p4Q2PZ37BFZ_dyadic {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a)
    (x : H) (t m : ℝ) (ht : 0 < t)
    (h : (⟪x,T t x⟫_ℂ).re ≤ Real.exp (-m*t) * ‖x‖ ^ 2) (n : ℕ) :
    (⟪x,T (t*(1/2)^n) x⟫_ℂ).re ≤ Real.exp (-m*(t*(1/2)^n)) * ‖x‖ ^ 2 := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [show t * (1/2 : ℝ)^(n+1) = t * (1/2)^n / 2 by rw [pow_succ]; ring]
    exact p4Q2PZ37BFZ_half T law sym x _ m (by positivity) ih

theorem p4Q2PZ37BFZ_energy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a)
    (init : ∀ x, T 0 x = x) (x y : H)
    (der : HasDerivWithinAt (fun a => T a x) (-y) (Ici 0) 0)
    (t m : ℝ) (ht : 0 < t)
    (h : (⟪x,T t x⟫_ℂ).re ≤ Real.exp (-m*t) * ‖x‖ ^ 2) :
    m * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re := by
  letI := InnerProductSpace.rclikeToReal ℂ H
  let L : H →L[ℝ] ℝ := innerSL ℝ x
  let u : ℕ → ℝ := fun n => t * (1/2)^n
  have hp (n : ℕ) : 0 < u n := by unfold u; positivity
  have hz : Tendsto u atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).const_mul t
  have hr : Tendsto u atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall hp⟩
  have hs : Tendsto u atTop (𝓝[Ici 0 \ {(0:ℝ)}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz,Eventually.of_forall fun n => ⟨(hp n).le,(hp n).ne'⟩⟩
  have hd : HasDerivAt (fun r : ℝ => Real.exp (-m*r)) (-m) 0 := by
    simpa only [mul_zero,Real.exp_zero,one_mul] using
      (Real.hasDerivAt_exp (-m*0)).comp (0 : ℝ) (hasDerivAt_const_mul (-m))
  have hl : Tendsto (fun r : ℝ => -(r⁻¹ * (Real.exp (-m*r) - 1)) * ‖x‖^2)
      (𝓝[>] (0 : ℝ)) (𝓝 (m*‖x‖^2)) := by
    simpa only [zero_add,mul_zero,Real.exp_zero,smul_eq_mul,neg_neg] using
      (hd.tendsto_slope_zero_right.neg.mul_const (‖x‖^2))
  have hv := ((hasDerivWithinAt_iff_tendsto_slope.mp der).comp hs).neg
  rw [neg_neg] at hv
  have hw := (L.continuous.tendsto y).comp hv
  change m * ‖x‖ ^ 2 ≤ L y
  apply le_of_tendsto_of_tendsto (hl.comp hr) hw
  apply Eventually.of_forall
  intro n
  have hn : L (T (u n) x) ≤ Real.exp (-m * u n) * ‖x‖^2 :=
    p4Q2PZ37BFZ_dyadic T law sym x t m ht h n
  have ex : L x = ‖x‖ ^ 2 := by
    change ⟪x,x⟫_ℝ = _
    exact real_inner_self_eq_norm_sq x
  change -((u n)⁻¹ * (Real.exp (-m * u n) - 1)) * ‖x‖^2 ≤
    L (-(slope (fun a => T a x) 0 (u n)))
  rw [slope_def_module,sub_zero,init,map_neg,map_smul,map_sub,ex,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (hp n).le)]

theorem p4Q2PZ37BFZ_lower {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x y : H) (m t : ℝ)
    (he : m * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re) :
    (m-t) * ‖x‖ ≤ ‖y - (t:ℂ) • x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  calc
    ‖x‖ * ((m-t) * ‖x‖) ≤ (⟪x,y - (t:ℂ) • x⟫_ℂ).re := by
      have ex : (⟪x,x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
      rw [inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,sub_zero,ex]
      linarith
    _ ≤ ‖⟪x,y - (t:ℂ) • x⟫_ℂ‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
    _ ≤ _ := norm_inner_le_norm _ _

theorem p4Q2PZ37BFZ_resolvent {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (hc : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q)
    (m : ℝ) (energy : ∀ x y, (x,y) ∈ Q → m * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re)
    (t : ℝ) (ht : t < m) :
    ∃ V : H →L[ℂ] H, ‖V‖ ≤ (m-t)⁻¹ ∧
      ∀ f x : H, V f = x ↔ (x,f + (t:ℂ) • x) ∈ Q := by
  have hp := sub_pos.mpr ht
  have low (x y : H) (h : (x,y) ∈ Q) :=
    p4Q2PZ37BFZ_lower x y m t (energy x y h)
  have free (x : H) (h : (x,(t:ℂ) • x) ∈ Q) : x = 0 := by
    have e := low x _ h
    rw [sub_self,norm_zero] at e
    by_contra hx
    exact (mul_pos hp (norm_pos_iff.mpr hx)).not_ge e
  obtain ⟨V,hv⟩ := p4Q2PZ37BEQ_inverse Q hc t (p4Q2PZ37BEQ_dense Q ha t free) (m-t) hp low
  refine ⟨V,V.opNorm_le_bound (inv_nonneg.mpr hp.le) ?_,hv⟩
  intro f
  have e := low (V f) _ ((hv f _).mp rfl)
  rw [add_sub_cancel_right] at e
  exact (le_inv_mul_iff₀ hp).mpr e

theorem p4Q2PZ37BFZ_spectrum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (hc : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q)
    (m : ℝ) (energy : ∀ x y, (x,y) ∈ Q → m * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re) :
    {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  intro z hz
  by_cases h : z.im = 0
  · have e : (z.re : ℂ) = z := Complex.ext rfl (by simp [h])
    refine ⟨z.re,mem_Ici.mpr (le_of_not_gt ?_),e⟩
    intro ht
    obtain ⟨V,_,hv⟩ := p4Q2PZ37BFZ_resolvent Q hc ha m energy z.re ht
    rw [e] at hv
    exact hz ⟨V,hv⟩
  · obtain ⟨V,_,hv⟩ := p4Q2PZ37BDT_nonreal Q ha hc z h
    exact False.elim (hz ⟨V,hv⟩)

theorem p4Q2PZ37BFZ_transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a)
    (t m : ℝ) (ht : 0 < t)
    (h : ∀ x, (⟪x,T t x⟫_ℂ).re ≤ Real.exp (-m*t) * ‖x‖ ^ 2) :
    ∃ Q : Submodule ℂ (H × H),
      (∀ x y, (x,y) ∈ Q ↔ HasDerivWithinAt (fun a => T a x) (-y) (Ici 0) 0) ∧
      IsClosed (Q : Set (H × H)) ∧ Q.adjoint = Q ∧
      (∀ x y, (x,y) ∈ Q → m * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re) ∧
      {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  obtain ⟨_,Q,_,_,_,_,_,hc,ha,_,_,_,origin⟩ := p4Q2PZ37BFY_graph T init law contract sc sym
  have energy (x y : H) (mem : (x,y) ∈ Q) :=
    p4Q2PZ37BFZ_energy T law sym init x y ((origin x y).mp mem) t m ht (h x)
  exact ⟨Q,origin,hc,ha,energy,p4Q2PZ37BFZ_spectrum Q hc ha m energy⟩

theorem p4Q2PZ37BFZ_nonnegative {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℝ → H →L[ℂ] H) (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a) :
    ∃ Q : Submodule ℂ (H × H),
      (∀ x y, (x,y) ∈ Q ↔ HasDerivWithinAt (fun a => T a x) (-y) (Ici 0) 0) ∧
      IsClosed (Q : Set (H × H)) ∧ Q.adjoint = Q ∧
      (∀ x y, (x,y) ∈ Q → 0 ≤ (⟪x,y⟫_ℂ).re) ∧
      {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici 0 := by
  have h (x : H) : (⟪x,T 1 x⟫_ℂ).re ≤ Real.exp (-(0:ℝ)*1) * ‖x‖ ^ 2 := by
    simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul,pow_two] using
      (le_abs_self _).trans ((p4Q2PZ37BFW_bounds T contract sc x x).2 1 one_pos)
  simpa only [zero_mul] using p4Q2PZ37BFZ_transfer T init law contract sc sym 1 0 one_pos h

theorem p4Q2PZ37BFZ_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (dense : DenseRange X)
    (T : ℝ → H →L[ℂ] H) (τ : ℕ → ℝ) (Ntest C : D → ℕ → ℝ) (t m : ℝ)
    (ht0 : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (Ntest f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,T t (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * Ntest f n ^ 2)
    (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a) :
    ∃ Q : Submodule ℂ (H × H),
      (∀ x y, (x,y) ∈ Q ↔ HasDerivWithinAt (fun a => T a x) (-y) (Ici 0) 0) ∧
      IsClosed (Q : Set (H × H)) ∧ Q.adjoint = Q ∧
      (∀ x y, (x,y) ∈ Q → m * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re) ∧
      {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  have bound := p4Q2PZ37BFN_dense X dense (T t) τ Ntest C t m tk hn hc h
  exact p4Q2PZ37BFZ_transfer T init law contract sc sym t m ht0 (fun x => (bound x).2)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFZ_half
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFZ_dyadic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFZ_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFZ_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFZ_resolvent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFZ_spectrum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFZ_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFZ_nonnegative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFZ_gap
