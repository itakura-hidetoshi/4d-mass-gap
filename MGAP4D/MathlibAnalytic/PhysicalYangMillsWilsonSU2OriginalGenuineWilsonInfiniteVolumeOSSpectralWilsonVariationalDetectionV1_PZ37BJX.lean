import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTrialOverlapSurvivalV1_PZ37BJW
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

theorem p4Q2PZ37BJX_loss {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (v : E) : ‖U v‖^2 ≤ ‖v‖^2 := by
  exact pow_le_pow_left₀ (norm_nonneg _) ((U.le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) hn)) 2

theorem p4Q2PZ37BJX_kernel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (a : ℝ) (ha : 0 < a)
    {F : Type} [AddCommGroup F] [Module ℝ F] (X : F →ₗ[ℝ] E) (w : F) :
    0 ≤ (1+a)*‖X w‖^2 - ‖U (X w)‖^2 ∧
    ((∀ q, (1+a)*⟪X w,X q⟫_ℝ - ⟪U (X w),U (X q)⟫_ℝ = 0) ↔ X w = 0) := by
  have lo := p4Q2PZ37BJX_loss U hn (X w)
  refine ⟨by linarith only [lo,mul_nonneg ha.le (sq_nonneg ‖X w‖)],?_⟩
  constructor
  · intro h
    have e := h w
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
    by_contra bad
    linarith only [lo,e,mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr bad))]
  · intro h q
    simp [h]

theorem p4Q2PZ37BJX_solve {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (a : ℝ) (ha : 0 < a)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (y : E) :
    ∃ x ∈ V, ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let R : V →L[ℝ] E := V.subtypeL
  let Y := U.comp R
  let K : V →ₗ[ℝ] V := (1+a) • (LinearMap.id : V →ₗ[ℝ] V) -
    (Y.adjoint.comp Y).toLinearMap
  have form (u v : V) : ⟪K u,v⟫_ℝ =
      (1+a)*⟪R u,R v⟫_ℝ - ⟪U (R u),U (R v)⟫_ℝ := by
    change ⟪(1+a) • u - Y.adjoint (Y u),v⟫_ℝ = (1+a)*⟪u,v⟫_ℝ - ⟪Y u,Y v⟫_ℝ
    rw [inner_sub_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
  have inj : Function.Injective K := by
    intro u v he
    have hk : K (u-v) = 0 := by rw [map_sub,he,sub_self]
    have e := form (u-v) (u-v)
    rw [hk,inner_zero_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
    by_contra bad
    have pos : 0 < ‖R (u-v)‖ := by
      change 0 < ‖u-v‖
      exact norm_pos_iff.mpr (sub_ne_zero.mpr bad)
    linarith only [e,p4Q2PZ37BJX_loss U hn (R (u-v)),mul_pos ha (sq_pos_of_pos pos)]
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective.mp inj) (a • R.adjoint y)
  refine ⟨R u,u.property,?_⟩
  intro v hv
  have e := form u ⟨v,hv⟩
  rw [hu,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left] at e
  exact e

theorem p4Q2PZ37BJX_unique {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (a : ℝ) (ha : 0 < a)
    (V : Submodule ℝ E) (y x : E) (hx : x ∈ V)
    (normal : ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ)
    (z : E) (hz : z ∈ V)
    (other : ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪z,v⟫_ℝ - ⟪U z,U v⟫_ℝ) : x = z := by
  have e : (1+a)*⟪x-z,x-z⟫_ℝ - ⟪U (x-z),U (x-z)⟫_ℝ = 0 := by
    have h := (normal (x-z) (V.sub_mem hx hz)).symm.trans (other (x-z) (V.sub_mem hx hz))
    rw [map_sub] at h
    rw [map_sub,inner_sub_left,inner_sub_left]
    linarith only [h]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  by_contra bad
  linarith only [e,p4Q2PZ37BJX_loss U hn (x-z),
    mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr bad)))]

theorem p4Q2PZ37BJX_score {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (a : ℝ) (ha : 0 < a)
    (V : Submodule ℝ E) (y x : E) (hx : x ∈ V)
    (normal : ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ) :
    ‖x‖^2 ≤ ⟪y,x⟫_ℝ ∧ ⟪y,x⟫_ℝ ≤ ‖y‖^2 ∧
    ‖x‖^2 - ‖U x‖^2 ≤ a*‖y‖^2 := by
  have e := normal x hx
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  have low : ‖x‖^2 ≤ ⟪y,x⟫_ℝ := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [e,p4Q2PZ37BJX_loss U hn x]
  have p := sq_nonneg ‖y-x‖
  rw [norm_sub_sq_real] at p
  have high : ⟪y,x⟫_ℝ ≤ ‖y‖^2 := by linarith only [p,low]
  refine ⟨low,high,?_⟩
  linarith only [e,mul_le_mul_of_nonneg_left high ha.le,
    mul_nonneg ha.le (sq_nonneg ‖x‖)]

theorem p4Q2PZ37BJX_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (a : ℝ) (ha : 0 < a)
    (V : Submodule ℝ E) (y x : E) (hx : x ∈ V)
    (normal : ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ)
    (v : E) (hv : v ∈ V) :
    2*a*⟪y,v⟫_ℝ - ((1+a)*‖v‖^2 - ‖U v‖^2) ≤ a*⟪y,x⟫_ℝ := by
  have e := normal x hx
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  have h : 0 ≤ (1+a)*‖x-v‖^2 - ‖U (x-v)‖^2 := by
    linarith only [p4Q2PZ37BJX_loss U hn (x-v),mul_nonneg ha.le (sq_nonneg ‖x-v‖)]
  rw [map_sub,norm_sub_sq_real,norm_sub_sq_real] at h
  linarith only [e,h,normal v hv]

theorem p4Q2PZ37BJX_detect {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (a : ℝ) (ha : 0 < a)
    (V : Submodule ℝ E) (y x : E) (hx : x ∈ V)
    (normal : ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ)
    (v : E) (hv : v ∈ V) (h B D : ℝ) (hp : 0 < B+D)
    (hit : h ≤ ⟪y,v⟫_ℝ) (hh : 0 ≤ h) (cap : ‖v‖^2 ≤ B)
    (loss : ‖v‖^2 - ‖U v‖^2 ≤ a*D) : h^2/(B+D) ≤ ⟪y,x⟫_ℝ := by
  let t := h/(B+D)
  have ht : 0 ≤ t := div_nonneg hh hp.le
  have test := p4Q2PZ37BJX_dual U hn a ha V y x hx normal (t • v) (V.smul_mem t hv)
  rw [real_inner_smul_right,map_smul,norm_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht] at test
  have cost : (1+a)*‖v‖^2 - ‖U v‖^2 ≤ a*(B+D) := by
    linarith only [loss,mul_le_mul_of_nonneg_left cap ha.le]
  have e : t*(B+D) = h := div_mul_cancel₀ _ hp.ne'
  have lower : t*h ≤ ⟪y,x⟫_ℝ := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [test,mul_le_mul_of_nonneg_left cost (sq_nonneg t),
      mul_le_mul_of_nonneg_left hit (mul_nonneg ha.le ht),
      congrArg (fun r : ℝ => a*t*r) e]
  rw [show h^2/(B+D) = t*h by dsimp [t]; ring]
  exact lower

theorem p4Q2PZ37BJX_obstruction {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (a : ℝ) (ha : 0 < a)
    (V : Submodule ℝ E) (y x : E) (hx : x ∈ V)
    (normal : ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ)
    (r B : ℝ) (cap : ‖y‖^2 ≤ B) (gap : ∀ v ∈ V, ‖U v‖^2 ≤ r*‖v‖^2)
    (hr : r ≤ 1) : (a+1-r)*⟪y,x⟫_ℝ ≤ a*B := by
  have e := normal x hx
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  have c := abs_real_inner_le_norm y x
  have cs := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs,mul_pow] at cs
  have lo : (a+1-r)*‖x‖^2 ≤ a*⟪y,x⟫_ℝ := by linarith only [e,gap x hx]
  have hb := (sq_nonneg ‖y‖).trans cap
  by_cases pos : 0 < ⟪y,x⟫_ℝ
  · apply le_of_mul_le_mul_right _ pos
    have b := cs.trans (mul_le_mul_of_nonneg_right cap (sq_nonneg ‖x‖))
    linarith only [mul_le_mul_of_nonneg_left b (show 0 ≤ a+1-r by linarith),
      mul_le_mul_of_nonneg_left lo hb]
  · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ a+1-r)
      (le_of_not_gt pos)).trans (mul_nonneg ha.le hb)

theorem p4Q2PZ37BJX_uniform {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] [∀ n, CompleteSpace (E n)]
    (U : ∀ n, E n →L[ℝ] E n) (hn : ∀ n, ‖U n‖ ≤ 1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (V : ∀ n, Submodule ℝ (E n))
    (y x : ∀ n, E n) (hx : ∀ n, x n ∈ V n)
    (normal : ∀ n, ∀ v ∈ V n, a n*⟪y n,v⟫_ℝ =
      (1+a n)*⟪x n,v⟫_ℝ - ⟪U n (x n),U n v⟫_ℝ)
    (B : ℝ) (hb : 0 < B) (cap : ∀ᶠ n in atTop, ‖y n‖^2 ≤ B) :
    (∃ s : ℝ, 0 < s ∧ ∀ᶠ n in atTop, s ≤ ⟪y n,x n⟫_ℝ) ↔
    (∃ h C D : ℝ, 0 < h ∧ 0 < C+D ∧ ∀ᶠ n in atTop,
      ∃ v ∈ V n, h ≤ ⟪y n,v⟫_ℝ ∧ ‖v‖^2 ≤ C ∧ ‖v‖^2 - ‖U n v‖^2 ≤ a n*D) := by
  constructor
  · rintro ⟨s,hs,low⟩
    refine ⟨s,B,B,hs,add_pos hb hb,?_⟩
    filter_upwards [cap,low] with n h l
    obtain ⟨p,q,r⟩ := p4Q2PZ37BJX_score (U n) (hn n) (a n) (ha n) (V n)
      (y n) (x n) (hx n) (normal n)
    exact ⟨x n,hx n,l,p.trans (q.trans h),r.trans (mul_le_mul_of_nonneg_left h (ha n).le)⟩
  · rintro ⟨h,C,D,hh,hp,tests⟩
    refine ⟨h^2/(C+D),by positivity,?_⟩
    filter_upwards [tests] with n t
    obtain ⟨v,hv,hit,size,loss⟩ := t
    exact p4Q2PZ37BJX_detect (U n) (hn n) (a n) (ha n) (V n) (y n) (x n)
      (hx n) (normal n) v hv h C D hp hit hh.le size loss

theorem p4Q2PZ37BJX_mix {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (a : ℝ) (ha : 0 < a)
    (V : Submodule ℝ E) (y x : E) (hx : x ∈ V)
    (normal : ∀ v ∈ V, a*⟪y,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ)
    (v : E) (hv : v ∈ V) (h B : ℝ) (hh : 0 ≤ h) (hit : h ≤ ⟪y,v⟫_ℝ)
    (cap : ‖v‖^2 ≤ B) (s : Finset (Fin 3 → ℤ)) (A m : ℝ) (haA : a ≤ A) (hm : 0 < m)
    (w : (Fin 3 → ℤ) → ℝ) (W : ℝ) (mass : (∑ i ∈ s, |w i|) ≤ W)
    (F : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (diff : ∀ i ∈ s, ∀ l ∈ s,
      |F 0 i l - F 1 i l| ≤ (|w i| * (a*D)) * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (curve : ∀ j : ℕ, ‖(U^j) v‖^2 = ∑ i ∈ s, ∑ l ∈ s, F j i l)
    (pos : 0 < B+W*D*(A+2/m)^3) :
    h^2/(B+W*D*(A+2/m)^3) ≤ ⟪y,x⟫_ℝ := by
  have t := p4Q2PZ37BGC_direct s a A m ha haA hm w W mass F D hD diff
  rw [← curve 0,← curve 1,pow_zero,ContinuousLinearMap.one_apply,pow_one] at t
  exact p4Q2PZ37BJX_detect U hn a ha V y x hx normal v hv h B _ pos hit hh cap
    (le_trans (le_abs_self _) t)

theorem p4Q2PZ37BJX_balance {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (Δ : ι → ι → ℝ) (a D : ℝ) (ha : 0 ≤ a) (W : ℝ) (hd : 0 ≤ D)
    (mass : (∑ i ∈ s, |w i|) ≤ W)
    (row : ∀ i ∈ s, |w i * (∑ l ∈ s, Δ i l)| +
      (∑ l ∈ s, |(w l-w i)*Δ i l|) ≤ a*D) :
    (∑ i ∈ s, ∑ l ∈ s, w i * (w l * Δ i l)) ≤ a*(W*D) := by
  calc
    _ ≤ ∑ i ∈ s, |w i| * (a*D) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have eq : (∑ l ∈ s, w l * Δ i l) = w i * (∑ l ∈ s, Δ i l) +
          ∑ l ∈ s, (w l-w i)*Δ i l := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      rw [← Finset.mul_sum,eq]
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_add_le _ _).trans ((add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)).trans
        (row i hi))
    _ = (∑ i ∈ s, |w i|) * (a*D) := (Finset.sum_mul _ _ _).symm
    _ ≤ W*(a*D) := mul_le_mul_of_nonneg_right mass (mul_nonneg ha hd)
    _ = _ := by ring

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


local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G
local notation "DH" => (normalizedCompactHaar G)
local notation "SK" => p4Q2PZ37AYY_singleKernel
local notation "WtS" => (fun (b : ℝ) (p : Site) => p4Q2PZ37AYF_weight b {(p,(0:Fin 4))})

theorem p4Q2PZ37BJX_haar (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (p : Site) (Z : Cfg → G) (cZ : Continuous Z)
    (chart : ∀ U : Cfg, ∃ g : G → G, Continuous g ∧ MeasurePreserving g DH DH ∧
      ∀ V : Cfg, (∀ l : IE, l ≠ (p,0) → V l = U l) → Z V = g (V (p,0)))
    (h : Cfg → ℝ) (mh : Measurable h) (ih : Integrable h μ)
    (ex : ∀ U V : Cfg, (∀ l : IE, l ≠ (p,0) → U l = V l) → h U = h V)
    (f : C(G,ℝ))
    (zero : (∫ g, f g ∂DH) = 0) :
    (∫ U, h U * (f (Z U)/WtS b p U) ∂μ) = 0 := by
  rw [p4Q2PZ37BJT_correct b μ hi p Z cZ chart h mh ih ex f,zero,mul_zero]

theorem p4Q2PZ37BJX_wilson {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H)
    (a : D) (one : a.val = 1)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (i l : Site) (p : Site → D) (shape : ∀ u ∈ ({i,l} : Set Site), ∀ U, (p u).val U = LoopY (Spatial (Tr u U)))
    (n : ℕ) :
    ⟪j (p i),(((A^2)^2)^n) (j (p l))⟫_ℝ - ⟪j a,j (p i)⟫_ℝ * ⟪j a,j (p l)⟫_ℝ =
      (∫ U, LoopY (Spatial (Tr i (Theta U))) * LoopY (Spatial (Tr l (Tr (-Axis 0 (2*(2*n))) U))) ∂μ) -
      (∫ U, LoopY (Spatial (Tr i U)) ∂μ) * (∫ U, LoopY (Spatial (Tr l U)) ∂μ) := by
  rw [← pow_mul (A^2) 2 n]
  exact p4Q2PZ37BGB_wilson μ D j A a one mat i l p shape (2*n)

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_solve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_score
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJX_wilson
