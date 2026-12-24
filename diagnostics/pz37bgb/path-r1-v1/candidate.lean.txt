import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralOneTimeSurvivalSpectralMinimumV5_PZ37BGA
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

theorem p4Q2PZ37BGB_kernel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω) (x y : E) (j : ℕ) :
    ⟪x - ⟪Ω,x⟫_ℝ • Ω,((U^2)^j) (y - ⟪Ω,y⟫_ℝ • Ω)⟫_ℝ =
      ⟪x,((U^2)^j) y⟫_ℝ - ⟪Ω,x⟫_ℝ * ⟪Ω,y⟫_ℝ := by
  have vacuum (n : ℕ) : (U^n) Ω = Ω := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',ContinuousLinearMap.mul_apply,ih,fix]
  have mean (n : ℕ) : ⟪Ω,(U^n) y⟫_ℝ = ⟪Ω,y⟫_ℝ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := ContinuousLinearMap.adjoint_inner_left U ((U^n) y) Ω
      rw [ad,fix] at e
      rw [pow_succ',ContinuousLinearMap.mul_apply,← e,ih]
  rw [← pow_mul,map_sub,map_smul,vacuum,inner_sub_left,real_inner_smul_left,
    inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    mean,unit,real_inner_comm Ω x]
  ring

theorem p4Q2PZ37BGB_average {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → E)
    (K : ℕ → ι → ι → ℝ)
    (raw : ∀ j i l, K j i l = ⟪p i,((U^2)^j) (p l)⟫_ℝ - ⟪Ω,p i⟫_ℝ * ⟪Ω,p l⟫_ℝ) :
    let v := ∑ i ∈ s, w i • (p i - ⟪Ω,p i⟫_ℝ • Ω)
    ⟪Ω,v⟫_ℝ = 0 ∧ ∀ j : ℕ, ‖(U^j) v‖^2 = ∑ i ∈ s, ∑ l ∈ s, w i * (w l * K j i l) := by
  let q (i : ι) := p i - ⟪Ω,p i⟫_ℝ • Ω
  have center (i : ι) (_hi : i ∈ s) : ⟪Ω,q i⟫_ℝ = 0 := by
    simp only [q,inner_sub_right,real_inner_smul_right,unit,mul_one,sub_self]
  obtain ⟨orth,expand⟩ := p4Q2PZ37BFO_average s w q Ω (U^2) center
  have sym (x y : E) : ⟪U x,y⟫_ℝ = ⟪x,U y⟫_ℝ := by
    have e := ContinuousLinearMap.adjoint_inner_left U y x
    rwa [ad] at e
  dsimp only
  refine ⟨orth,?_⟩
  intro j
  change ‖(U^j) (∑ i ∈ s, w i • q i)‖^2 = _
  rw [p4Q2PZ37BDG_even U sym,← two_mul,pow_mul,expand]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [q,raw,p4Q2PZ37BGB_kernel U ad Ω unit fix]

theorem p4Q2PZ37BGB_moments {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (v : E) (A : ℕ → ℝ)
    (curve : ∀ n, A n = ‖(U^n) v‖^2) (n : ℕ) :
    A (n+1)^2 ≤ A n * A (n+2) := by
  let y := (U^n) v
  have e : A (n+1) = ‖U y‖^2 := by rw [curve,pow_succ' U n,ContinuousLinearMap.mul_apply]
  have f : A (n+2) = ‖(U^2) y‖^2 := by
    rw [curve,Nat.add_comm n 2,pow_add,ContinuousLinearMap.mul_apply]
  have a : A n = ‖y‖^2 := curve n
  rw [a,e,f]
  have k := norm_inner_le_norm (𝕜 := ℝ) y ((U^2) y)
  rw [(p4Q2PZ37BDH_square U ad).2.2,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at k
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) k 2

theorem p4Q2PZ37BGB_ratio (A : ℕ → ℝ) (h0 : 0 < A 0) (h1 : 0 < A 1)
    (logc : ∀ n, A (n+1)^2 ≤ A n * A (n+2)) :
    (∀ n, 0 < A n) ∧ ∀ n, A (n+1) / A n ≤ A (n+2) / A (n+1) := by
  have step (n : ℕ) : 0 < A n ∧ 0 < A (n+1) := by
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      exact ⟨ih.2,pos_of_mul_pos_right ((sq_pos_of_pos ih.2).trans_le (logc n)) ih.1.le⟩
  refine ⟨fun n => (step n).1,?_⟩
  intro n
  apply (div_le_div_iff₀ (step n).1 (step n).2).2
  rw [← sq,mul_comm (A (n+2))]
  exact logc n

theorem p4Q2PZ37BGB_rows {ι : Type*} (s : Finset ι) (w : ι → ℝ) (K : ℕ → ι → ι → ℝ)
    (d r loss : ι → ℝ) (a L b B : ℝ)
    (approx : ∀ i ∈ s, |(∑ l ∈ s, w i * (w l * K 0 i l)) - d i| ≤ r i)
    (lo : b ≤ (∑ i ∈ s, d i) - ∑ i ∈ s, r i) (hi : (∑ i ∈ s, d i) + (∑ i ∈ s, r i) ≤ B)
    (step : ∀ i ∈ s, (∑ l ∈ s, w i * (w l * (K 0 i l - K 1 i l))) ≤ loss i)
    (cost : (∑ i ∈ s, loss i) ≤ a*L*b)
    (A : ℕ → ℝ) (eq : ∀ j, A j = ∑ i ∈ s, ∑ l ∈ s, w i * (w l * K j i l)) :
    (b ≤ A 0 ∧ A 0 ≤ B) ∧ A 0 - A 1 ≤ a*L*b := by
  have off : |A 0 - ∑ i ∈ s, d i| ≤ ∑ i ∈ s, r i := by
    rw [eq,← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum approx)
  obtain ⟨hl,hu⟩ := abs_le.mp off
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rw [eq,eq,← Finset.sum_sub_distrib]
  apply le_trans _ cost
  refine Finset.sum_le_sum fun i hi' => ?_
  simpa only [mul_sub,Finset.sum_sub_distrib] using step i hi'

theorem p4Q2PZ37BGB_rate (a L b x : ℝ)
    (hb : 0 < b) (ha : 0 < a) (hL : 0 ≤ L) (small : 2*a*L ≤ 1) (hx : b ≤ x) :
    a*L*b ≤ (1 - Real.exp (-L*(2*a))) * x := by
  have h0 : 0 ≤ a*L := mul_nonneg ha.le hL
  have e := Real.add_one_le_exp (L*(2*a))
  have pos := Real.exp_pos (L*(2*a))
  have rate : a*L ≤ 1 - Real.exp (-L*(2*a)) := by
    rw [neg_mul,Real.exp_neg]
    suffices hh : (Real.exp (L*(2*a)))⁻¹ * 1 ≤ 1-a*L by linarith
    apply (inv_mul_le_iff₀ pos).mpr
    have k := mul_le_mul_of_nonneg_right e (show 0 ≤ 1-a*L by linarith)
    nlinarith only [k,mul_nonneg h0 (sub_nonneg.mpr small)]
  exact mul_le_mul rate hx hb.le (h0.trans rate)

theorem p4Q2PZ37BGB_propagate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (v : E) (A : ℕ → ℝ) (curve : ∀ n, A n = ‖(U^n) v‖^2)
    (a L b : ℝ)
    (hb : 0 < b) (ha : 0 < a) (hL : 0 ≤ L) (small : 2*a*L ≤ 1)
    (lo : b ≤ A 0) (loss : A 0 - A 1 ≤ a*L*b) :
    ∀ k : ℕ, Real.exp (-L*(2*a*k)) * b ≤ A k := by
  have bound := loss.trans (p4Q2PZ37BGB_rate a L b _ hb ha hL small lo)
  have step : Real.exp (-L*(2*a)) * A 0 ≤ A 1 := by linarith
  have h0 := hb.trans_le lo
  have h1 := (mul_pos (Real.exp_pos _) h0).trans_le step
  obtain ⟨hp,ratio⟩ := p4Q2PZ37BGB_ratio A h0 h1 (p4Q2PZ37BGB_moments U ad v A curve)
  exact p4Q2PZ37BFN_lower A a L b lo hp step ratio

theorem p4Q2PZ37BGB_estimate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω)
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (p : ι → E)
    (K : ℕ → ι → ι → ℝ)
    (raw : ∀ j i l, K j i l = ⟪p i,((U^2)^j) (p l)⟫_ℝ - ⟪Ω,p i⟫_ℝ * ⟪Ω,p l⟫_ℝ)
    (d r loss : ι → ℝ) (a L b B : ℝ)
    (approx : ∀ i ∈ s, |(∑ l ∈ s, w i * (w l * K 0 i l)) - d i| ≤ r i)
    (lo : b ≤ (∑ i ∈ s, d i) - ∑ i ∈ s, r i) (hi : (∑ i ∈ s, d i) + (∑ i ∈ s, r i) ≤ B)
    (step : ∀ i ∈ s, (∑ l ∈ s, w i * (w l * (K 0 i l - K 1 i l))) ≤ loss i)
    (cost : (∑ i ∈ s, loss i) ≤ a*L*b)
    (hb : 0 < b) (ha : 0 < a) (hL : 0 ≤ L) (small : 2*a*L ≤ 1) :
    let v := ∑ i ∈ s, w i • (p i - ⟪Ω,p i⟫_ℝ • Ω)
    ⟪Ω,v⟫_ℝ = 0 ∧ (b ≤ ‖v‖^2 ∧ ‖v‖^2 ≤ B) ∧
      ‖v‖^2 - ⟪v,(U^2) v⟫_ℝ ≤ a*L*b ∧
      ∀ k : ℕ, Real.exp (-L*(2*a*k)) * b ≤ ⟪v,((U^2)^k) v⟫_ℝ := by
  let v := ∑ i ∈ s, w i • (p i - ⟪Ω,p i⟫_ℝ • Ω)
  let A := fun n : ℕ => ‖(U^n) v‖^2
  obtain ⟨orth,eq⟩ := p4Q2PZ37BGB_average U ad Ω unit fix s w p K raw
  obtain ⟨bounds,cost'⟩ := p4Q2PZ37BGB_rows s w K d r loss a L b B approx lo hi step cost A eq
  have lower := p4Q2PZ37BGB_propagate U ad v A (fun _ => rfl) a L b hb ha hL small bounds.1 cost'
  have even (n : ℕ) : A n = ⟪v,((U^2)^n) v⟫_ℝ := by
    rw [← pow_mul,two_mul]
    exact p4Q2PZ37BDG_even U (fun x y => by
      have e := ContinuousLinearMap.adjoint_inner_left U y x
      rwa [ad] at e) v n
  have zero : A 0 = ‖v‖^2 := by simp [A]
  rw [zero] at bounds
  rw [zero,even 1,pow_one] at cost'
  exact ⟨orth,bounds,cost',fun k => (lower k).trans_eq (even k)⟩

theorem p4Q2PZ37BGB_support {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset (Fin 3 → ℤ)) (φ : (Fin 3 → ℝ) → ℝ) (a Z : ℝ)
    (p : (Fin 3 → ℤ) → E) (Ω : E)
    (cover : ∀ i : Fin 3 → ℤ, φ (fun d => a * (i d : ℝ)) ≠ 0 → i ∈ s) :
    (∑' i : Fin 3 → ℤ, (Z*a^3*φ (fun d => a * (i d : ℝ))) • (p i - ⟪Ω,p i⟫_ℝ • Ω)) =
      ∑ i ∈ s, (Z*a^3*φ (fun d => a * (i d : ℝ))) • (p i - ⟪Ω,p i⟫_ℝ • Ω) := by
  apply tsum_eq_sum
  intro i hi
  have he : φ (fun d => a * (i d : ℝ)) = 0 := by
    by_contra h
    exact hi (cover i h)
  rw [he,mul_zero,zero_smul]

theorem p4Q2PZ37BGB_joint {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (dense : DenseRange X)
    (T : ℝ → H →L[ℂ] H) (τ : ℕ → ℝ) (Ntest C : D → ℕ → ℝ) (t m : ℝ)
    (ht0 : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (Ntest f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,T t (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * Ntest f n ^ 2)
    (init : ∀ x, T 0 x = x) (law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ y, T (a+b) y = T a (T b y))
    (contract : ∀ a : ℝ, 0 ≤ a → ∀ y, ‖T a y‖ ≤ ‖y‖)
    (sc : ∀ y, ContinuousOn (fun a => T a y) (Ici 0)) (sym : ∀ a : ℝ, 0 ≤ a → (T a).adjoint = T a)
    (f : D) (b L : ℝ) (hb : 0 < b) (hm : 0 < m)
    (E : ℕ → Type) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)] [∀ n, CompleteSpace (E n)]
    (U : ∀ n, E n →L[ℝ] E n) (Ω : ∀ n, E n) (p : ∀ n, (Fin 3 → ℤ) → E n)
    (s : ℕ → Finset (Fin 3 → ℤ)) (a Z : ℕ → ℝ) (φ : (Fin 3 → ℝ) → ℝ) (k : ℕ → ℕ) (B : ℝ)
    (hL : 0 ≤ L) (data : ∀ᶠ n in atTop,
      let w := fun i : Fin 3 → ℤ => Z n * (a n)^3 * φ (fun u => a n * (i u : ℝ))
      let K := fun (j : ℕ) i l => ⟪p n i,(((U n)^2)^j) (p n l)⟫_ℝ - ⟪Ω n,p n i⟫_ℝ * ⟪Ω n,p n l⟫_ℝ
      let v := ∑ i ∈ s n, w i • (p n i - ⟪Ω n,p n i⟫_ℝ • Ω n)
      (U n).adjoint = U n ∧ ⟪Ω n,Ω n⟫_ℝ = 1 ∧ U n (Ω n) = Ω n ∧ 0 < a n ∧ 2*a n*L ≤ 1 ∧
      τ n = 2*a n*k n ∧ C f n = ⟪v,(((U n)^2)^(k n)) v⟫_ℝ ∧
      ∃ d r loss : (Fin 3 → ℤ) → ℝ, (∀ i ∈ s n, |(∑ l ∈ s n, w i * (w l * K 0 i l)) - d i| ≤ r i) ∧
      b ≤ (∑ i ∈ s n, d i) - (∑ i ∈ s n, r i) ∧ (∑ i ∈ s n, d i) + (∑ i ∈ s n, r i) ≤ B ∧
      (∀ i ∈ s n, (∑ l ∈ s n, w i * (w l * (K 0 i l - K 1 i l))) ≤ loss i) ∧ (∑ i ∈ s n, loss i) ≤ a n*L*b) :
    b * Real.exp ((m-L)*t) ≤ ‖X f‖^2 ∧ X f ≠ 0 ∧ 0 < (⟪X f,T t (X f)⟫_ℂ).re ∧
    ∃ Q : Submodule ℂ (H × H), (∀ x y, (x,y) ∈ Q ↔ HasDerivWithinAt (fun a => T a x) (-y) (Ici 0) 0) ∧
      Q.adjoint = Q ∧ ∃ Δ : ℝ, m ≤ Δ ∧ 0 < Δ ∧
        IsLeast {u : ℝ | ¬ (∃ V : H →L[ℂ] H, ∀ g x : H, V g = x ↔ (x,g + (u:ℂ) • x) ∈ Q)} Δ := by
  have lower : ∀ᶠ n in atTop, b * Real.exp (-L * τ n) ≤ C f n := by
    filter_upwards [data] with n hn'
    let w := fun i : Fin 3 → ℤ => Z n * (a n)^3 * φ (fun u => a n * (i u : ℝ))
    let K := fun (j : ℕ) i l => ⟪p n i,(((U n)^2)^j) (p n l)⟫_ℝ - ⟪Ω n,p n i⟫_ℝ * ⟪Ω n,p n l⟫_ℝ
    obtain ⟨ad,unit,fix,ha,small,time,obs,d,r,loss,ap,lo,hi,st,co⟩ := hn'
    have est := p4Q2PZ37BGB_estimate (U n) ad (Ω n) unit fix (s n) w (p n) K
      (fun _ _ _ => rfl) d r loss (a n) L b B ap lo hi st co hb ha hL small
    rw [time,obs,mul_comm b]
    exact est.2.2.2 (k n)
  obtain ⟨_,size,hv,_,pos,Q,origin,_,sa,_,_,R,_,_,lb,gt,least⟩ :=
    p4Q2PZ37BGA_joint X dense T τ Ntest C t m ht0 tk hn hc h init law contract sc sym f b L hb hm lower
  exact ⟨size,hv,pos,Q,origin,sa,‖R‖⁻¹-1,lb,gt,least⟩

section
set_option maxRecDepth 6000
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Site" => IntegerHypercubicVertex
local notation "Obs" => C(Cfg, ℝ)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
set_option quotPrecheck false
local notation "ShiftE" => (fun (a : Site) (e : IE) =>
  ((Prod.fst e + a, Prod.snd e) : IE))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
local notation "Axis" => (fun (i : Fin 4) (n : ℕ) =>
  (fun j : Fin 4 => if j = i then (n : ℤ) else 0 : Site))
local notation "Perm4" => Equiv.Perm (Fin 4)
local notation "Bits" => (Fin 4 → Bool)
local notation "Un" => integerHypercubicUnit
local notation "Position" => (fun (σ : Perm4) (b : Bits) (x : Site) =>
  (fun j => ite (b (Equiv.symm σ j) = true) (-x (Equiv.symm σ j)) (x (Equiv.symm σ j)) : Site))
local notation "Offset" => (fun (σ : Perm4) (b : Bits) (i : Fin 4) =>
  ite (b i = true) (-Un (σ i)) (0 : Site))
local notation "Move" => (fun (σ : Perm4) (b : Bits) (e : IE) =>
  ((Position σ b (Prod.fst e) + Offset σ b (Prod.snd e), σ (Prod.snd e)) : IE))
local notation "Field" => (fun (σ : Perm4) (b : Bits) (U : Cfg) (e : IE) =>
  ite (b (Prod.snd e) = true) ((U (Move σ b e))⁻¹) (U (Move σ b e)))
local notation "IdAxes" => (Equiv.refl (Fin 4))
local notation "TimeBit" => (fun i : Fin 4 => decide (i = 0))
local notation "Theta" => (Field IdAxes TimeBit)
local notation "PathOS(" μ "," f "," g "," n ")" =>
  (∫ U, f (Theta U) * g (Tr (-Axis 0 n) U) ∂μ)
local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "WilsonX" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))
local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopY" => WilsonX (Face SqFace)
local notation "Spatial" => (Field (Equiv.swap (0 : Fin 4) 2) (fun _ => false))
set_option quotPrecheck true

theorem p4Q2PZ37BGB_wilson {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H)
    (a : D) (one : a.val = 1)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (i l : Site) (p : Site → D) (shape : ∀ u ∈ ({i,l} : Set Site), ∀ U, (p u).val U = LoopY (Spatial (Tr u U)))
     (k : ℕ) :
    ⟪j (p i),((A^2)^k) (j (p l))⟫_ℝ - ⟪j a,j (p i)⟫_ℝ * ⟪j a,j (p l)⟫_ℝ =
      (∫ U, LoopY (Spatial (Tr i (Theta U))) * LoopY (Spatial (Tr l (Tr (-Axis 0 (2*k)) U))) ∂μ) -
      (∫ U, LoopY (Spatial (Tr i U)) ∂μ) * (∫ U, LoopY (Spatial (Tr l U)) ∂μ) := by
  rw [← pow_mul,mat,p4Q2PZ37BDW_mean μ D j A a one mat,p4Q2PZ37BDW_mean μ D j A a one mat]
  simp only [shape i (by simp),shape l (by simp)]

end
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_propagate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_estimate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGB_wilson
