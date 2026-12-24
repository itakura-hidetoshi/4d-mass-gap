import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralDyadicGeneratorSpectralGapV5_PZ37BFZ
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

theorem p4Q2PZ37BGA_limit (τ N C : ℕ → ℝ) (t m L b r c : ℝ)
    (ht : Tendsto τ atTop (𝓝 t)) (hn : Tendsto N atTop (𝓝 r))
    (hc : Tendsto C atTop (𝓝 c))
    (upper : ∀ᶠ n in atTop, 0 ≤ C n ∧ C n ≤ Real.exp (-m * τ n) * N n ^ 2)
    (lower : ∀ᶠ n in atTop, b * Real.exp (-L * τ n) ≤ C n) :
    b * Real.exp (-L*t) ≤ c ∧ b * Real.exp ((m-L)*t) ≤ r^2 := by
  have lo : b * Real.exp (-L*t) ≤ c :=
    le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := -L)).mul ht).rexp.const_mul b) hc lower
  have hi := (p4Q2PZ37BFN_pass τ N C t m r c ht hn hc upper).2
  refine ⟨lo,?_⟩
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-m*t))
  calc
    _ = b * Real.exp (-L*t) := by
      rw [← mul_assoc,mul_comm (Real.exp _),mul_assoc,← Real.exp_add]
      ring_nf
    _ ≤ _ := lo.trans hi

section
local instance {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    IsScalarTower ℝ ℂ H := ⟨fun r c x => by
  rw [Complex.real_smul]
  exact mul_smul (r : ℂ) c x⟩

theorem p4Q2PZ37BGA_pole {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (R : H →L[ℂ] H)
    (mem : ∀ x y, (x,y) ∈ Q ↔ R (x+y) = x)
    (r : ℝ) (hr : 0 < r) (sp : r ∈ spectrum ℝ (R.restrictScalars ℝ)) :
    r⁻¹ - 1 ∈ {t : ℝ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + (t:ℂ) • x) ∈ Q)} := by
  rintro ⟨V,hv⟩
  let D := V.restrictScalars ℝ
  let S := R.restrictScalars ℝ
  have shift (x y : H) : R (x + (y + ((r⁻¹ - 1 : ℝ) : ℂ) • x)) = x ↔
      R (y + r⁻¹ • x) = x := by
    change R (x + (y + (r⁻¹ - 1 : ℝ) • x)) = x ↔ _
    rw [show x + (y + (r⁻¹ - 1 : ℝ) • x) = y + r⁻¹ • x by module]
  have a (x : H) : S (x + r⁻¹ • D x) = D x :=
    (shift (V x) x).mp ((mem _ _).mp ((hv x _).mp rfl))
  have b (x : H) : D (x - r⁻¹ • S x) = S x := by
    apply (hv (x - r⁻¹ • R x) (R x)).mpr
    rw [mem,shift,sub_add_cancel]
  have u := p4Q2PZ37BEA_unit S D r⁻¹ (inv_ne_zero hr.ne') a b
  rw [inv_inv] at u
  rw [spectrum.mem_iff] at sp
  exact sp u

theorem p4Q2PZ37BGA_top {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (R : H →L[ℂ] H)
    (mem : ∀ x y, (x,y) ∈ Q ↔ R (x+y) = x)
    (sa : R.adjoint = R) (inj : Function.Injective R)
    (energy : ∀ x y, (x,y) ∈ Q → 0 ≤ (⟪x,y⟫_ℂ).re)
    (v : H) (hv : v ≠ 0) :
    0 < ‖R‖ ∧ ‖R‖⁻¹ - 1 ∈ {t : ℝ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + (t:ℂ) • x) ∈ Q)} := by
  letI : Nontrivial H := ⟨v,0,hv⟩
  letI := InnerProductSpace.rclikeToReal ℂ H
  let S := R.restrictScalars ℝ
  have pos : S.IsPositive := by
    apply (ContinuousLinearMap.isPositive_iff S).mpr
    constructor
    · intro x y
      have e := ContinuousLinearMap.adjoint_inner_left R y x
      rw [sa] at e
      exact congrArg Complex.re e
    · intro x
      have h : (R x,x-R x) ∈ Q := by
        rw [mem,show R x + (x-R x) = x by abel]
      have a : 0 ≤ ⟪R x,x-R x⟫_ℝ := energy _ _ h
      rw [inner_sub_right,real_inner_self_eq_norm_sq] at a
      change 0 ≤ ⟪R x,x⟫_ℝ
      exact (sq_nonneg _).trans (sub_nonneg.mp a)
  have eq : ‖S‖ = ‖R‖ := by
    apply le_antisymm
    · exact S.opNorm_le_bound (norm_nonneg _) (fun x => R.le_opNorm x)
    · exact R.opNorm_le_bound (norm_nonneg _) (fun x => S.le_opNorm x)
  have hn : 0 < ‖R‖ := norm_pos_iff.mpr (by
    intro h
    apply hv
    apply inj
    simp only [h,ContinuousLinearMap.zero_apply])
  refine ⟨hn,p4Q2PZ37BGA_pole Q R mem _ hn ?_⟩
  have hs := p4Q2PZ37BEC_norm S pos
  rwa [eq] at hs

end

theorem p4Q2PZ37BGA_below {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (R : H →L[ℂ] H)
    (mem : ∀ x y, (x,y) ∈ Q ↔ R (x+y) = x)
    (hc : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q) (hr : 0 < ‖R‖)
    (t : ℝ) (ht : 0 ≤ t) (low : t < ‖R‖⁻¹ - 1) :
    (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + (t:ℂ) • x) ∈ Q) := by
  have hp : 0 < ‖R‖⁻¹ - 1 - t := by linarith
  have bound (x y : H) (h : (x,y) ∈ Q) :
      (‖R‖⁻¹ - 1 - t) * ‖x‖ ≤ ‖y - (t:ℂ) • x‖ := by
    have he := R.le_opNorm (x+y)
    rw [(mem _ _).mp h] at he
    have h1 := (inv_mul_le_iff₀ hr).mpr he
    have h2 : ‖x+y‖ ≤ (1+t) * ‖x‖ + ‖y - (t:ℂ) • x‖ := by
      have e : x+y = (1+t) • x + (y - (t:ℂ) • x) := by
        change x+y = (1+t) • x + (y - t • x)
        module
      rw [e]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+t)])
    linarith
  have free (x : H) (h : (x,(t:ℂ) • x) ∈ Q) : x = 0 := by
    have e := bound x _ h
    rw [sub_self,norm_zero] at e
    by_contra hx
    exact (mul_pos hp (norm_pos_iff.mpr hx)).not_ge e
  exact p4Q2PZ37BEQ_inverse Q hc t (p4Q2PZ37BEQ_dense Q ha t free) _ hp bound

theorem p4Q2PZ37BGA_minimum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : Submodule ℂ (H × H)) (R : H →L[ℂ] H)
    (mem : ∀ x y, (x,y) ∈ Q ↔ R (x+y) = x)
    (hc : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q)
    (sa : R.adjoint = R) (inj : Function.Injective R)
    (m : ℝ) (hm : 0 < m) (energy : ∀ x y, (x,y) ∈ Q → m * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re)
    (sp : {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m) (v : H) (hv : v ≠ 0) :
    0 < ‖R‖ ∧ m ≤ ‖R‖⁻¹ - 1 ∧ 0 < ‖R‖⁻¹ - 1 ∧
    IsLeast {t : ℝ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + (t:ℂ) • x) ∈ Q)} (‖R‖⁻¹ - 1) := by
  have lower (t : ℝ) (h : t ∈ {t : ℝ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + (t:ℂ) • x) ∈ Q)}) : m ≤ t := by
    obtain ⟨u,hu,e⟩ := sp (show (t:ℂ) ∈ {z : ℂ | ¬ (∃ V : H →L[ℂ] H,
      ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} from h)
    exact Complex.ofReal_injective e ▸ (mem_Ici.mp hu)
  obtain ⟨hr,hp⟩ := p4Q2PZ37BGA_top Q R mem sa inj
    (fun x y h => (mul_nonneg hm.le (sq_nonneg _)).trans (energy x y h)) v hv
  refine ⟨hr,lower _ hp,hm.trans_le (lower _ hp),hp,?_⟩
  intro t h
  exact le_of_not_gt fun lt => h (p4Q2PZ37BGA_below Q R mem hc ha hr t
    (hm.le.trans (lower t h)) lt)

theorem p4Q2PZ37BGA_joint {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (dense : DenseRange X)
    (T : ℝ → H →L[ℂ] H) (τ : ℕ → ℝ) (Ntest C : D → ℕ → ℝ) (t m : ℝ)
    (ht0 : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (Ntest f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,T t (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * Ntest f n ^ 2)
    (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a)
    (f : D) (b L : ℝ) (hb : 0 < b) (hm : 0 < m)
    (lower : ∀ᶠ n in atTop, b * Real.exp (-L * τ n) ≤ C f n) :
    0 < b * Real.exp ((m-L)*t) ∧ b * Real.exp ((m-L)*t) ≤ ‖X f‖^2 ∧
    X f ≠ 0 ∧ Nontrivial H ∧
    0 < (⟪X f,T t (X f)⟫_ℂ).re ∧
    ∃ Q : Submodule ℂ (H × H),
      (∀ x y, (x,y) ∈ Q ↔ HasDerivWithinAt (fun a => T a x) (-y) (Ici 0) 0) ∧
      IsClosed (Q : Set (H × H)) ∧ Q.adjoint = Q ∧
      (∀ x y, (x,y) ∈ Q → m * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re) ∧
      {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m ∧
      ∃ R : H →L[ℂ] H, (∀ x y, (x,y) ∈ Q ↔ R (x+y) = x) ∧
        0 < ‖R‖ ∧ m ≤ ‖R‖⁻¹ - 1 ∧ 0 < ‖R‖⁻¹ - 1 ∧
        IsLeast {t : ℝ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + (t:ℂ) • x) ∈ Q)} (‖R‖⁻¹ - 1) := by
  obtain ⟨lo,sz⟩ := p4Q2PZ37BGA_limit τ (Ntest f) (C f) t m L b _ _ tk (hn f) (hc f) (h f) lower
  have hp := mul_pos hb (Real.exp_pos ((m-L)*t))
  have hv : X f ≠ 0 := by
    intro he
    rw [he,norm_zero] at sz
    exact hp.not_ge (by simpa using sz)
  obtain ⟨Q,origin,cl,ha,energy,sp⟩ :=
    p4Q2PZ37BFZ_gap X dense T τ Ntest C t m ht0 tk hn hc h init law contract sc sym
  obtain ⟨R,_,rep⟩ := p4Q2PZ37BFX_construct T contract sc
  have mem (x y : H) := (origin x y).trans
    (p4Q2PZ37BFY_origin T init law contract sc R rep x y).symm
  have hs := p4Q2PZ37BFY_symmetric T init sym Q (fun x y => (origin x y).mp)
  have sa := (p4Q2PZ37BFY_adjoint R Q mem hs).1
  have inj := p4Q2PZ37BFY_injective T init law contract sc R rep
  exact ⟨hp,sz,hv,⟨X f,0,hv⟩,(mul_pos hb (Real.exp_pos _)).trans_le lo,Q,origin,cl,ha,
    energy,sp,R,mem,p4Q2PZ37BGA_minimum Q R mem cl ha sa inj m hm energy sp (X f) hv⟩

theorem p4Q2PZ37BGA_average {ι : Type*} (s : ℕ → Finset ι) (A : ℕ → ℕ → ℝ)
    (d e loss : ℕ → ι → ℝ) (a : ℕ → ℝ) (k : ℕ → ℕ) (L b B : ℝ)
    (data : ∀ᶠ n in atTop,
      A n 0 = (∑ i ∈ s n, (d n i + e n i)) ∧
      (∑ i ∈ s n, |e n i|) ≤ min ((∑ i ∈ s n, d n i) - b) (B - ∑ i ∈ s n, d n i) ∧
      A n 0 - A n 1 = (∑ i ∈ s n, loss n i) ∧
      (∀ i ∈ s n, loss n i ≤ (1 - Real.exp (-L*(2*a n))) * (d n i + e n i)) ∧
      (∀ j, 0 < A n j) ∧ (∀ j, A n (j+1) / A n j ≤ A n (j+2) / A n (j+1))) :
    ∀ᶠ n in atTop, b * Real.exp (-L * (2*a n*k n)) ≤ A n (k n) := by
  filter_upwards [data] with n h
  obtain ⟨center,budget,step,cost,hp,ratio⟩ := h
  rw [mul_comm b]
  exact (p4Q2PZ37BFY_average (s n) (A n) (d n) (e n) (loss n) (a n) L b B
    center budget step cost hp ratio).2 (k n)

theorem p4Q2PZ37BGA_lattice {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (dense : DenseRange X)
    (T : ℝ → H →L[ℂ] H) (τ : ℕ → ℝ) (Ntest C : D → ℕ → ℝ) (t m : ℝ)
    (ht0 : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (Ntest f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,T t (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * Ntest f n ^ 2)
    (init : ∀ x, T 0 x = x)
    (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0))
    (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a)
    (f : D) (hm : 0 < m) {ι : Type*} (s : ℕ → Finset ι) (A : ℕ → ℕ → ℝ)
    (d e loss : ℕ → ι → ℝ) (a : ℕ → ℝ) (k : ℕ → ℕ) (L b B : ℝ)
    (data : ∀ᶠ n in atTop,
      A n 0 = (∑ i ∈ s n, (d n i + e n i)) ∧
      (∑ i ∈ s n, |e n i|) ≤ min ((∑ i ∈ s n, d n i) - b) (B - ∑ i ∈ s n, d n i) ∧
      A n 0 - A n 1 = (∑ i ∈ s n, loss n i) ∧
      (∀ i ∈ s n, loss n i ≤ (1 - Real.exp (-L*(2*a n))) * (d n i + e n i)) ∧
      (∀ j, 0 < A n j) ∧ (∀ j, A n (j+1) / A n j ≤ A n (j+2) / A n (j+1)))
    (hb : 0 < b) (time : ∀ᶠ n in atTop, τ n = 2*a n*k n)
    (obs : ∀ᶠ n in atTop, C f n = A n (k n)) :
    0 < b * Real.exp ((m-L)*t) ∧ b * Real.exp ((m-L)*t) ≤ ‖X f‖^2 ∧
    X f ≠ 0 ∧ Nontrivial H ∧
    0 < (⟪X f,T t (X f)⟫_ℂ).re ∧
    ∃ Q : Submodule ℂ (H × H),
      (∀ x y, (x,y) ∈ Q ↔ HasDerivWithinAt (fun a => T a x) (-y) (Ici 0) 0) ∧
      IsClosed (Q : Set (H × H)) ∧ Q.adjoint = Q ∧
      (∀ x y, (x,y) ∈ Q → m * ‖x‖ ^ 2 ≤ (⟪x,y⟫_ℂ).re) ∧
      {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m ∧
      ∃ R : H →L[ℂ] H, (∀ x y, (x,y) ∈ Q ↔ R (x+y) = x) ∧
        0 < ‖R‖ ∧ m ≤ ‖R‖⁻¹ - 1 ∧ 0 < ‖R‖⁻¹ - 1 ∧
        IsLeast {t : ℝ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + (t:ℂ) • x) ∈ Q)} (‖R‖⁻¹ - 1) := by
  apply p4Q2PZ37BGA_joint X dense T τ Ntest C t m ht0 tk hn hc h init law contract sc sym f b L hb hm
  filter_upwards [time,obs,p4Q2PZ37BGA_average s A d e loss a k L b B data] with n ht he hl
  rw [ht,he]
  exact hl

theorem p4Q2PZ37BGA_obstruction (τ C : ℕ → ℝ) (t L b : ℝ)
    (tk : Tendsto τ atTop (𝓝 t)) (hb : 0 < b)
    (lower : ∀ᶠ n in atTop, b * Real.exp (-L * τ n) ≤ C n) :
    ¬ Tendsto C atTop (𝓝 0) := by
  intro hz
  have le : b * Real.exp (-L*t) ≤ 0 :=
    le_of_tendsto_of_tendsto (((tendsto_const_nhds (x := -L)).mul tk).rexp.const_mul b) hz lower
  exact (mul_pos hb (Real.exp_pos _)).not_ge le

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGA_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGA_pole
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGA_top
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGA_below
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGA_minimum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGA_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGA_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGA_lattice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGA_obstruction
