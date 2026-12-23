import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralProjectionLocalizationV5_PZ37BFO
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

open scoped Polynomial NNReal
open Polynomial WithLp ComplexConjugate
set_option quotPrecheck false
local notation "UnitSeg" => Set.Icc (0 : ℝ) 1
local notation "CX(" H ")" => WithLp 2 (H × H)
local notation "InvC(" H "," Q "," z ")" =>
  (∃ R : H →L[ℂ] H, ∀ f x : H, R f = x ↔ (x,f + (z : ℂ) • x) ∈ Q)
local notation "CapY" => Real.exp (-(7/11520 : ℝ))
local notation "CoordEK" => (⟨fun t => t.val,continuous_subtype_val⟩ : C(UnitSeg,ℝ))
local notation "MassY(" t ")" => (-(Real.log t)/2)
local notation "PosEK" => {r : UnitSeg | 0 < r.val}
local notation "EnergyEK" => (fun r : UnitSeg => MassY(r.val))
local notation "PushEK(" ν ")" => (((ν).restrict PosEK).map EnergyEK)
local notation "BaseEJ" => (⟨0,le_rfl,zero_le_one⟩ : UnitSeg)
local notation "TipEJ" => (⟨1,zero_le_one,le_rfl⟩ : UnitSeg)
local notation "WindowEJ(" U "," t "," f "," h ")" =>
  (f t = 1 ∧ tsupport f ⊆ U ∧ HasCompactSupport f ∧
   (∀ s : ℝ, 0 ≤ f s ∧ f s ≤ 1) ∧ h BaseEJ = 0 ∧ h TipEJ = 0 ∧
   (∀ r : UnitSeg, 0 < r.val → h r = f MassY(r.val)))
local notation "EmbedOS(" H "," x ")" => toLp 2 (x,(0:H))
local notation "SeesEI(" E "," g ")" => (∃ u, E (g u) ≠ 0 ∧ 0 < ‖E (g u)‖^2)
local notation "OpenEJ(" M "," S "," Q "," v "," g ")" =>
  (∃ Ψ : C(UnitSeg,ℝ) →L[ℝ] (M →L[ℝ] M),
    (∀ p : ℝ[X], Ψ (p.toContinuousMapOn UnitSeg) = aeval (S 2) p) ∧
    (∀ h k, Ψ (h*k) = Ψ h * Ψ k) ∧ (∀ h, (Ψ h).adjoint = Ψ h) ∧
    ∀ (U : Set ℝ) (t : ℝ), IsOpen U → (0:ℝ) ∉ U → t ∈ U →
      ¬ InvC(CX(M),Q,(t:ℂ)) →
      ∃ (f : C(ℝ,ℝ)) (h : C(UnitSeg,ℝ)) (F : CX(M) →L[ℂ] CX(M)),
        WindowEJ(U,t,f,h) ∧
        (∀ z : CX(M), F z = toLp 2 (Ψ h z.fst,Ψ h z.snd)) ∧
        F EmbedOS(M,v) = 0 ∧ F ≠ 0 ∧ SeesEI(F,g))
set_option quotPrecheck true

/-- A gap in the union of supports gives coercivity on the closed graph. -/
theorem p4Q2PZ37BFP_outside {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q : Submodule ℂ (H × H)) (hc : IsClosed (Q : Set (H × H)))
    (ha : Q.adjoint = Q) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x, μ x univ = ENNReal.ofReal (‖x‖ ^ 2))
    (moment : ∀ (t : ℝ) x y, (x,y) ∈ Q → Integrable (fun s : ℝ => dist s t ^ 2) (μ x) ∧
      (∫ s, dist s t ^ 2 ∂μ x) = ‖y - (t:ℂ) • x‖ ^ 2)
    (t : ℝ) (ht : t ∉ closure (⋃ x, (μ x).support)) : InvC(H,Q,(t:ℂ)) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds ht)
  have low (x y : H) (h : (x,y) ∈ Q) : r * ‖x‖ ≤ ‖y - (t:ℂ) • x‖ := by
    obtain ⟨hi,eq⟩ := moment t x y h
    have ae : ∀ᵐ s ∂μ x, r ^ 2 ≤ dist s t ^ 2 := by
      filter_upwards [show ∀ᵐ s ∂μ x, s ∈ (μ x).support from Measure.support_mem_ae] with s hs
      have le : r ≤ dist s t := le_of_not_gt fun lt =>
        (sub (Metric.mem_ball.mpr lt)) (subset_closure (mem_iUnion.mpr ⟨x,hs⟩))
      exact pow_le_pow_left₀ hr.le le 2
    have aux := integral_mono_ae (integrable_const (μ := μ x) (r ^ 2)) hi ae
    have total : (μ x).real univ = ‖x‖ ^ 2 := by
      change (μ x univ).toReal = _
      rw [mass, ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [integral_const,smul_eq_mul,total,eq] at aux
    have sq : (r * ‖x‖)^2 ≤ ‖y - (t:ℂ) • x‖ ^ 2 := by rw [mul_pow,mul_comm]; exact aux
    exact le_of_sq_le_sq sq (norm_nonneg _)
  have free (x : H) (h : (x,(t:ℂ) • x) ∈ Q) : x = 0 := by
    have hx := low _ _ h
    rw [sub_self,norm_zero] at hx
    by_contra hn
    exact (mul_pos hr (norm_pos_iff.mpr hn)).not_ge hx
  exact p4Q2PZ37BEQ_inverse Q hc t (p4Q2PZ37BEQ_dense Q ha t free) r hr low

/-- Restrict to a ball smaller than the inverse norm scale. The resolvent
estimate forces every such restricted vector to vanish. -/
theorem p4Q2PZ37BFP_inside {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q : Submodule ℂ (H × H)) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x, μ x univ = ENNReal.ofReal (‖x‖ ^ 2))
    (moment : ∀ (t : ℝ) x y, (x,y) ∈ Q → Integrable (fun s : ℝ => dist s t ^ 2) (μ x) ∧
      (∫ s, dist s t ^ 2 ∂μ x) = ‖y - (t:ℂ) • x‖ ^ 2)
    (window : ∀ x (t r : ℝ), 0 < r → ∃ v y, (v,y) ∈ Q ∧ μ v = (μ x).restrict (Metric.ball t r))
    (t : ℝ) (ht : t ∈ closure (⋃ x, (μ x).support)) : ¬ InvC(H,Q,(t:ℂ)) := by
  rintro ⟨R,inv⟩
  let r := (‖R‖ + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have small : ‖R‖ * r < 1 := by
    unfold r
    rw [← div_eq_mul_inv]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have null (x : H) : μ x (Metric.ball t r) = 0 := by
    obtain ⟨v,y,hv,law⟩ := window x t r hr
    obtain ⟨hi,eq⟩ := moment t v y hv
    have ae : ∀ᵐ s ∂μ v, dist s t ^ 2 ≤ r ^ 2 := by
      rw [law]
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with s hs
      exact pow_le_pow_left₀ dist_nonneg (Metric.mem_ball.mp hs).le 2
    have aux := integral_mono_ae hi (integrable_const (μ := μ v) (r ^ 2)) ae
    have total : (μ v).real univ = ‖v‖ ^ 2 := by
      change (μ v univ).toReal = _
      rw [mass, ENNReal.toReal_ofReal (sq_nonneg _)]
    rw [integral_const,smul_eq_mul,total,eq] at aux
    have up : ‖y - (t:ℂ) • v‖ ≤ r * ‖v‖ := by
      apply le_of_sq_le_sq _ (mul_nonneg hr.le (norm_nonneg _))
      rw [mul_pow,mul_comm (r^2)]
      exact aux
    have back : R (y - (t:ℂ) • v) = v := (inv _ _).mpr (by rw [sub_add_cancel]; exact hv)
    have zv : v = 0 := by
      by_contra hn
      have le := (R.le_opNorm (y - (t:ℂ) • v)).trans (mul_le_mul_of_nonneg_left up (norm_nonneg R))
      rw [back,← mul_assoc] at le
      exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) small).not_ge le
    have e := mass v
    rw [law,Measure.restrict_apply_univ,zv] at e
    simpa using e
  have sub : (⋃ x, (μ x).support) ⊆ (Metric.ball t r)ᶜ := by
    apply iUnion_subset
    intro x
    apply Measure.support_subset_of_isClosed Metric.isOpen_ball.isClosed_compl
    change ∀ᵐ s ∂μ x, s ∈ (Metric.ball t r)ᶜ
    rw [ae_iff]
    simpa using null x
  exact (closure_minimal sub Metric.isOpen_ball.isClosed_compl ht) (Metric.mem_ball_self hr)

/-- Full complex graph spectrum, including any zero component. -/
theorem p4Q2PZ37BFP_exact {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q : Submodule ℂ (H × H)) (hc : IsClosed (Q : Set (H × H)))
    (ha : Q.adjoint = Q) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x, μ x univ = ENNReal.ofReal (‖x‖ ^ 2))
    (moment : ∀ (t : ℝ) x y, (x,y) ∈ Q → Integrable (fun s : ℝ => dist s t ^ 2) (μ x) ∧
      (∫ s, dist s t ^ 2 ∂μ x) = ‖y - (t:ℂ) • x‖ ^ 2)
    (window : ∀ x (t r : ℝ), 0 < r → ∃ v y, (v,y) ∈ Q ∧ μ v = (μ x).restrict (Metric.ball t r)) :
    {z : ℂ | ¬ InvC(H,Q,z)} = Complex.ofReal '' closure (⋃ x, (μ x).support) := by
  ext z
  constructor
  · intro hz
    by_cases h : z.im = 0
    · have e : (z.re : ℂ) = z := Complex.ext rfl (by simp [h])
      refine ⟨z.re,?_,e⟩
      by_contra hn
      have inv := p4Q2PZ37BFP_outside Q hc ha μ mass moment z.re hn
      rw [e] at inv
      exact hz inv
    · obtain ⟨R,_,hr⟩ := p4Q2PZ37BDT_nonreal Q ha hc z h
      exact False.elim (hz ⟨R,hr⟩)
  · rintro ⟨t,ht,rfl⟩
    exact p4Q2PZ37BFP_inside Q μ mass moment window t ht

/-- The BFO family itself supplies restriction by every bounded ball.
A finite shifted second moment gives membership in the graph domain. -/
theorem p4Q2PZ37BFP_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (hd : DenseRange X)
    (S : H →L[ℂ] H) (τ : ℕ → ℝ) (N C : D → ℕ → ℝ) (t m : ℝ)
    (ht : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (N f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,S (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * N f n ^ 2)
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (one : ∀ x, P univ x = x) (zero : ∀ x, P ∅ x = 0)
    (pos : ∀ x, P (Iio 0) x = 0)
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (lap : ∀ x, (⟪x,S x⟫_ℂ).re = ∫ y, Real.exp (-y * t) ∂μ x)
    (Q : Submodule ℂ (H × H)) (hcQ : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q)
    (dom : ∀ (a : ℝ) x, Integrable (fun s : ℝ => dist s a ^ 2) (μ x) → ∃ y, (x,y) ∈ Q)
    (moment : ∀ (a : ℝ) x y, (x,y) ∈ Q → Integrable (fun s : ℝ => dist s a ^ 2) (μ x) ∧
      (∫ s, dist s a ^ 2 ∂μ x) = ‖y - (a:ℂ) • x‖ ^ 2) :
    {z : ℂ | ¬ InvC(H,Q,z)} ⊆ Complex.ofReal '' Ici m := by
  have total (x : H) : μ x univ = ENNReal.ofReal (‖x‖ ^ 2) := by
    rw [mass _ _ MeasurableSet.univ, one]
  have win : ∀ x (a r : ℝ), 0 < r → ∃ v y, (v,y) ∈ Q ∧ μ v = (μ x).restrict (Metric.ball a r) := by
    intro x a r _hr
    let A := Metric.ball a r
    have ma : MeasurableSet A := Metric.isOpen_ball.measurableSet
    have law : μ (P A x) = (μ x).restrict A := by
      apply Measure.ext
      intro B mb
      rw [Measure.restrict_apply mb, mass _ _ mb, mul B A mb ma, mass _ _ (mb.inter ma)]
    have hi : Integrable (fun s : ℝ => dist s a ^ 2) (μ (P A x)) := by
      rw [law]
      refine (integrable_const (r ^ 2)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem ma] with s hs
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ dist_nonneg (Metric.mem_ball.mp hs).le 2
    obtain ⟨y,hy⟩ := dom a _ hi
    exact ⟨P A x,y,hy,law⟩
  rw [p4Q2PZ37BFP_exact Q hcQ ha μ total moment win]
  exact Set.image_mono (p4Q2PZ37BFO_transfer X hd S τ N C t m ht tk hn hc h P μ mass one zero pos mul lap)

/-- Recover the full spectrum from the actual BEK positive-energy family
and the distinguished vacuum. The transfer atom at zero is not pushed forward. -/
theorem p4Q2PZ37BFP_wilson {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) {M Y : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [CompleteSpace M] [InnerProductSpace ℂ CX(M)] (T : E →L[ℝ] E) (cap : ‖T‖ ≤ CapY)
    (one : Φ 1 = 1) (idT : Φ CoordEK = T) (mul : ∀ h k, Φ (h*k) = Φ h * Φ k)
    (sa : ∀ h, (Φ h).adjoint = Φ h)
    (poly : ∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p)
    (S : ℝ≥0 → (M →L[ℝ] M)) (J : (ℝ × E) ≃L[ℝ] M)
    (step : ∀ a x, S 2 (J (a,x)) = J (a,T x))
    (Q : Submodule ℂ (CX(M) × CX(M))) (v : M) (g : Y → CX(M))
    (real : ∀ u, (g u).snd = 0) (det : OpenEJ(M,S,Q,v,g))
    (sp : ∀ t : ℝ, 0 < t → (¬ InvC(CX(M),Q,(t:ℂ)) ↔ Real.exp (-2*t) ∈ spectrum ℝ T))
    (vac : ¬ InvC(CX(M),Q,(0:ℂ)))
    (bd : {z : ℂ | ¬ InvC(CX(M),Q,z)} ⊆ ({0} : Set ℂ) ∪ Complex.ofReal '' Ici (7/23040)) :
    ∃ ν : Y → Measure UnitSeg,
      (∀ u, IsFiniteMeasure PushEK((ν u))) ∧
      closure (⋃ u, PushEK((ν u)).support) = {t : ℝ | 0 < t ∧ ¬ InvC(CX(M),Q,(t:ℂ))} ∧
      {z : ℂ | ¬ InvC(CX(M),Q,z)} =
        ({0} : Set ℂ) ∪ Complex.ofReal '' closure (⋃ u, PushEK((ν u)).support) := by
  obtain ⟨ν,info,_,eq⟩ := p4Q2PZ37BEK_family Φ T cap one idT mul sa poly S J step Q v g real det sp
  refine ⟨ν,fun u => (info u).2.2.2.1,eq,?_⟩
  rw [eq]
  ext z
  constructor
  · intro hz
    rcases bd hz with h | ⟨t,ht,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨t,⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 7/23040) ht,hz⟩,rfl⟩
  · rintro (h | ⟨t,⟨_,ht⟩,rfl⟩)
    · have e : z = 0 := h
      subst z
      exact vac
    · exact ht

/-- Sum weighted spatial covariance rows, without a sign assumption. -/
theorem p4Q2PZ37BFP_rows {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (w : ι → ℝ) (K : ι → ι → ℝ) (R : ι → ℝ)
    (row : ∀ i ∈ s, ∑ j ∈ s.erase i, |w j| * |K i j| ≤ R i) :
    |(∑ i ∈ s, ∑ j ∈ s, w i * (w j * K i j)) -
      ∑ i ∈ s, w i * (w i * K i i)| ≤ ∑ i ∈ s, |w i| * R i := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have split := Finset.sum_erase_add (s := s) (fun j => w i * (w j * K i j)) hi
  rw [← split,add_sub_cancel_right,← Finset.mul_sum,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  exact row i hi

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFP_outside
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFP_inside
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFP_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFP_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFP_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFP_rows
