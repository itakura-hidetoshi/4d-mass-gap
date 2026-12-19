import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSRealBernsteinCalculusV5_PZ37BDM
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

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

open scoped Polynomial
open Polynomial
local notation "UnitSeg" => Set.Icc (0 : ℝ) 1
set_option quotPrecheck false
local notation "LogDomain(" P ")" =>
  (let T := P; {x | Summable (fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • (((1-T)^(n+1)) x))})
set_option quotPrecheck true
set_option quotPrecheck false
local notation "Terms(" T "," x ")" =>
  (let R := 1-T; fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • ((R^(n+1)) x))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "IdSeg" => (⟨fun t => t.val,continuous_subtype_val⟩ : C(UnitSeg,ℝ))
local notation "ResFn" => (fun t : ℝ => if t = 0 then (0:ℝ) else 2/(2-Real.log t))
local notation "ExpFn" => (fun s : ℝ => if s = 0 then (0:ℝ) else Real.exp (2-2/s))
set_option quotPrecheck true

theorem p4Q2PZ37BDN_scalar (t : ℝ) (ht : t ∈ UnitSeg) :
    ResFn t ∈ UnitSeg ∧ ExpFn (ResFn t) = t ∧
      ResFn t * (-Real.log t) = 2*(1-ResFn t) ∨ t = 0 := by
  by_cases h : t = 0
  · exact Or.inr h
  have ht' := lt_of_le_of_ne ht.1 (Ne.symm h)
  have hl := Real.log_nonpos ht.1 ht.2
  have hp : 0 < 2-Real.log t := by linarith
  have he : 0 < 2/(2-Real.log t) := by positivity
  left
  simp only [h,if_false,ne_of_gt he]
  refine ⟨⟨he.le,(div_le_one hp).mpr (by linarith)⟩,?_,?_⟩
  · rw [show 2-2/(2/(2-Real.log t)) = Real.log t by field_simp; ring]
    exact Real.exp_log ht'
  · field_simp
    ring

theorem p4Q2PZ37BDN_continuous :
    ∃ g e : C(UnitSeg,ℝ), (∀ t, g t = ResFn t.val) ∧ (∀ s, e s = ExpFn s.val) ∧
      (∀ t, g t ∈ UnitSeg) ∧ (∀ t (ht : g t ∈ UnitSeg), e ⟨g t,ht⟩ = t.val) := by
  have a : Tendsto (fun x : ℝ => 2-Real.log x) (𝓝[>] 0) atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (2-b))] with x hx
    change Real.log x ≤ 2-b at hx
    linarith
  have b : Tendsto (fun x : ℝ => 2-2/x) (𝓝[>] 0) atBot := by
    rw [tendsto_atBot]
    intro r
    have lim : Tendsto (fun x : ℝ => 2*x⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
    filter_upwards [lim.eventually (eventually_ge_atTop (2-r))] with x hx
    change 2-r ≤ 2*x⁻¹ at hx
    rw [div_eq_mul_inv]
    linarith
  have cg : ContinuousOn ResFn UnitSeg := by
    intro t ht
    by_cases h : t = 0
    · subst t
      have lim : ContinuousWithinAt ResFn (Set.Ioi 0) 0 := by
        change Tendsto ResFn (𝓝[>] 0) (𝓝 (ResFn 0))
        rw [show ResFn 0 = 0 by simp]
        refine ((tendsto_const_nhds (x := (2:ℝ))).div_atTop a).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [if_neg (ne_of_gt (show 0 < x from hx))]
      have c : ContinuousWithinAt ResFn (Set.Ici 0) 0 := by
        have eq : Set.Ici (0:ℝ) = insert 0 (Set.Ioi 0) := by
          ext z
          change 0 ≤ z ↔ z = 0 ∨ 0 < z
          exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
        rw [eq,continuousWithinAt_insert_self]
        exact lim
      exact c.mono (fun _ h => h.1)
    have hp := Real.log_nonpos ht.1 ht.2
    have ct : ContinuousAt (fun x => 2/(2-Real.log x)) t :=
      continuousAt_const.div (continuousAt_const.sub (Real.continuousAt_log h)) (by dsimp; linarith)
    exact (ct.congr (by filter_upwards [eventually_ne_nhds h] with x hx; simp [hx])).continuousWithinAt
  have ce : ContinuousOn ExpFn UnitSeg := by
    intro t _
    by_cases h : t = 0
    · subst t
      have lim : ContinuousWithinAt ExpFn (Set.Ioi 0) 0 := by
        change Tendsto ExpFn (𝓝[>] 0) (𝓝 (ExpFn 0))
        rw [show ExpFn 0 = 0 by simp]
        refine (Real.tendsto_exp_atBot.comp b).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp only [Function.comp_apply,if_neg (ne_of_gt (show 0 < x from hx))]
      have c : ContinuousWithinAt ExpFn (Set.Ici 0) 0 := by
        have eq : Set.Ici (0:ℝ) = insert 0 (Set.Ioi 0) := by
          ext z
          change 0 ≤ z ↔ z = 0 ∨ 0 < z
          exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
        rw [eq,continuousWithinAt_insert_self]
        exact lim
      exact c.mono (fun _ h => h.1)
    have ct : ContinuousAt (fun x : ℝ => Real.exp (2-2/x)) t :=
      by fun_prop (disch := exact h)
    exact (ct.congr (by filter_upwards [eventually_ne_nhds h] with x hx; simp [hx])).continuousWithinAt
  let g : C(UnitSeg,ℝ) := ⟨Set.restrict UnitSeg ResFn,continuousOn_iff_continuous_restrict.mp cg⟩
  let e : C(UnitSeg,ℝ) := ⟨Set.restrict UnitSeg ExpFn,continuousOn_iff_continuous_restrict.mp ce⟩
  refine ⟨g,e,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro t
    change ResFn t.val ∈ UnitSeg
    rcases p4Q2PZ37BDN_scalar t.val t.property with H|H
    · exact H.1
    · simp [H]
  · intro t ht
    change ExpFn (ResFn t.val) = t.val
    rcases p4Q2PZ37BDN_scalar t.val t.property with H|H
    · exact H.2.1
    · simp [H]


local notation "LnTerm" => (fun (n : ℕ) =>
  (((n+1 : ℕ) : ℝ)⁻¹) • ((1-IdSeg)^(n+1) : C(UnitSeg,ℝ)))

theorem p4Q2PZ37BDN_dini (g : C(UnitSeg,ℝ)) (hg : ∀ t, g t = ResFn t.val)
    (rangeG : ∀ t, g t ∈ UnitSeg) :
    Tendsto (fun m : ℕ => ∑ n ∈ Finset.range m, IdSeg*g*LnTerm n) atTop
      (𝓝 ((2:ℝ) • (IdSeg - IdSeg*g))) := by
  let U := fun n : ℕ => IdSeg*g*LnTerm n
  have ev (n : ℕ) (t : UnitSeg) :
      U n t = t.val * g t * ((1-t.val)^(n+1) / ((n:ℝ)+1)) := by
    change t.val * g t * ((((n+1 : ℕ) : ℝ)⁻¹) * (1-t.val)^(n+1)) = _
    rw [Nat.cast_add,Nat.cast_one,div_eq_inv_mul]
  apply ContinuousMap.tendsto_of_monotone_of_pointwise
  · apply monotone_nat_of_le_succ
    intro n
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (show 0 ≤ U n from fun t => by
      change 0 ≤ U n t
      rw [ev]
      have a := t.property.1
      have b : 0 ≤ 1-t.val := sub_nonneg.mpr t.property.2
      have c := (rangeG t).1
      positivity)
  intro t
  change Tendsto (fun m => (∑ n ∈ Finset.range m, U n) t) atTop (𝓝 (2*(t.val-t.val*g t)))
  simp only [ContinuousMap.sum_apply,ev]
  by_cases h : t.val = 0
  · simp [h]
  have hp : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm h)
  have ht : |1-t.val| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    linarith
  have eq := ((p4Q2PZ37BDN_scalar t.val t.property).resolve_right h).2.2
  rw [← hg] at eq
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one ht).mul_left (t.val * g t)
  rw [sub_sub_cancel,mul_assoc,eq,show t.val*(2*(1-g t)) = 2*(t.val-t.val*g t) by ring] at hs
  exact hs.tendsto_sum_nat

theorem p4Q2PZ37BDN_apply {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) (one : Φ 1 = 1) (idT : Φ IdSeg = T)
    (mul : ∀ f g, Φ (f*g) = Φ f * Φ g) (g : C(UnitSeg,ℝ)) (hg : ∀ t, g t = ResFn t.val)
    (rangeG : ∀ t, g t ∈ UnitSeg) (x : E) (hx : x ∈ LogDomain(T)) :
    T (Φ g ((1/2 : ℝ) • ∑' n, Terms(T,x) n)) = T (x - Φ g x) := by
  have pw (n : ℕ) : Φ ((1-IdSeg)^n) = (1-T)^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one]
    | succ n ih => rw [pow_succ,mul,ih,map_sub,one,idT,pow_succ]
  let U := fun n : ℕ => IdSeg*g*LnTerm n
  have ev (n : ℕ) : Φ (U n) x = T (Φ g (Terms(T,x) n)) := by
    dsimp only [U]
    rw [mul,mul,idT,map_smul,pw,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.smul_apply]
  have lim := (Φ.continuous.tendsto _).comp (p4Q2PZ37BDN_dini g hg rangeG)
  have ce : Continuous (fun A : E →L[ℝ] E => A x) := by fun_prop
  have limx := (ce.tendsto _).comp lim
  change Summable Terms(T,x) at hx
  have hs := (T.hasSum ((Φ g).hasSum hx.hasSum)).tendsto_sum_nat
  have eql : Φ ((2:ℝ) • (IdSeg - IdSeg*g)) x = T (Φ g (∑' n, Terms(T,x) n)) := by
    apply tendsto_nhds_unique limx
    refine hs.congr' (Eventually.of_forall ?_)
    intro m
    change (∑ n ∈ Finset.range m, T (Φ g (Terms(T,x) n))) = Φ (∑ n ∈ Finset.range m, U n) x
    rw [map_sum,ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun n _ => (ev n).symm
  rw [map_smul,map_sub,mul,idT,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply] at eql
  rw [map_smul,map_smul,← eql,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul,map_sub]

theorem p4Q2PZ37BDN_inverse {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (inj : Function.Injective T)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) (one : Φ 1 = 1) (idT : Φ IdSeg = T)
    (mul : ∀ f g, Φ (f*g) = Φ f * Φ g) (g : C(UnitSeg,ℝ)) (hg : ∀ t, g t = ResFn t.val)
    (rangeG : ∀ t, g t ∈ UnitSeg) (D : Submodule ℝ E) (hd : (D : Set E) = LogDomain(T))
    (L : D →ₗ[ℝ] E) (hl : ∀ u : D, L u = (1/2 : ℝ) • ∑' n, Terms(T,u.val) n)
    (res : ∀ z : E, ∃ u : D, u.val + L u = z) (x y : E) :
    (∃ u : D, u.val = x ∧ L u = y) ↔ Φ g (x+y) = x := by
  have re (u : D) : Φ g (u.val + L u) = u.val := by
    have hm : u.val ∈ (D : Set E) := u.property
    rw [hd] at hm
    have h := inj (p4Q2PZ37BDN_apply T Φ one idT mul g hg rangeG u.val hm)
    rw [map_add,hl,h]
    abel
  constructor
  · rintro ⟨u,rfl,rfl⟩
    exact re u
  · intro h
    obtain ⟨u,hu⟩ := res (x+y)
    have e := re u
    rw [hu,h] at e
    exact ⟨u,e.symm,by rw [← e] at hu; exact add_left_cancel hu⟩


set_option quotPrecheck false
local notation "Wlog" => (⟨fun t : UnitSeg => Real.negMulLog t.val / 2,
  (Real.continuous_negMulLog.comp continuous_subtype_val).div_const 2⟩ : C(UnitSeg,ℝ))
set_option quotPrecheck true

theorem p4Q2PZ37BDN_weighted {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (inj : Function.Injective T)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) (idT : Φ IdSeg = T)
    (mul : ∀ f g, Φ (f*g) = Φ f * Φ g) (g : C(UnitSeg,ℝ)) (hg : ∀ t, g t = ResFn t.val)
    (gi : Function.Injective (Φ g)) (x y : E) :
    Φ g (x+y) = x ↔ T y = Φ Wlog x := by
  have sc : g*Wlog = IdSeg-IdSeg*g := by
    ext t
    change g t * (Real.negMulLog t.val / 2) = t.val - t.val * g t
    rw [hg,Real.negMulLog]
    rcases p4Q2PZ37BDN_scalar t.val t.property with H|H
    · linarith only [congrArg (fun v : ℝ => t.val*v) H.2.2]
    · simp [H]
  have he : Φ g (Φ Wlog x) = T x - T (Φ g x) := by
    rw [← ContinuousLinearMap.mul_apply,← mul,sc,map_sub,mul,idT,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply]
  have com : T (Φ g y) = Φ g (T y) := by
    rw [← idT,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,← mul,← mul,mul_comm]
  have eq : T (Φ g (x+y)) = T x ↔ Φ g (T y) = Φ g (Φ Wlog x) := by
    rw [map_add,map_add,com,he]
    rw [eq_sub_iff_add_eq,add_comm]
  exact inj.eq_iff.symm.trans (eq.trans gi.eq_iff)

theorem p4Q2PZ37BDN_recover {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) (one : Φ 1 = 1) (idT : Φ IdSeg = T)
    (mul : ∀ f g, Φ (f*g) = Φ f * Φ g) (g e : C(UnitSeg,ℝ))
    (rg : ∀ t, g t ∈ UnitSeg) (recov : ∀ t (h : g t ∈ UnitSeg), e ⟨g t,h⟩ = t.val) :
    ∃ Ψ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E), Ψ 1 = 1 ∧ Ψ IdSeg = Φ g ∧
      (∀ f h, Ψ (f*h) = Ψ f * Ψ h) ∧ Ψ e = T := by
  let u : C(UnitSeg,UnitSeg) := ⟨fun t => ⟨g t,rg t⟩,g.continuous.subtype_mk _⟩
  let J : C(UnitSeg,ℝ) →ₗ[ℝ] C(UnitSeg,ℝ) := {
    toFun := fun f => f.comp u
    map_add' := by intro f h; rfl
    map_smul' := by intro a f; rfl }
  have b (f : C(UnitSeg,ℝ)) : ‖J f‖ ≤ 1*‖f‖ := by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t => f.norm_coe_le_norm (u t)
  let Ψ := Φ.comp (J.mkContinuous 1 b)
  refine ⟨Ψ,?_,?_,?_,?_⟩
  · change Φ (J 1) = 1
    rw [show J 1 = 1 by rfl,one]
  · change Φ (J IdSeg) = Φ g
    exact congrArg Φ (show J IdSeg = g by rfl)
  · intro f h
    change Φ (J (f*h)) = Φ (J f) * Φ (J h)
    rw [show J (f*h) = J f*J h by rfl,mul]
  · change Φ (J e) = T
    have h : J e = IdSeg := by
      ext t
      exact recov t (rg t)
    rw [h,idT]

theorem p4Q2PZ37BDN_unique {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) (one : Φ 1 = 1) (idA : Φ IdSeg = A)
    (mul : ∀ f g, Φ (f*g) = Φ f * Φ g) (p : ℝ[X]) :
    Φ (p.toContinuousMapOn UnitSeg) = aeval A p := by
  induction p using Polynomial.induction_on with
  | C a =>
    have h : (Polynomial.C a).toContinuousMapOn UnitSeg = a • (1 : C(UnitSeg,ℝ)) := by
      ext t
      change (Polynomial.C a).eval t.val = a * 1
      rw [Polynomial.eval_C,mul_one]
    rw [h,map_smul,one,aeval_C,Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    have h : (p+q).toContinuousMapOn UnitSeg = p.toContinuousMapOn UnitSeg + q.toContinuousMapOn UnitSeg := by
      ext t
      change (p+q).eval t.val = p.eval t.val + q.eval t.val
      rw [Polynomial.eval_add]
    rw [h,map_add,map_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    have h (u : ℝ[X]) : (u*X).toContinuousMapOn UnitSeg = u.toContinuousMapOn UnitSeg * IdSeg := by
      ext t
      change (u*X).eval t.val = u.eval t.val * t.val
      rw [Polynomial.eval_mul,Polynomial.eval_X]
    rw [h,mul,ih,idA,map_mul (aeval A) _ X,aeval_X]


theorem p4Q2PZ37BDN_identify {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T)
    (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) (inj : Function.Injective T)
    (D : Submodule ℝ E) (hd : (D : Set E) = LogDomain(T))
    (L : D →ₗ[ℝ] E) (hl : ∀ u : D, L u = (1/2 : ℝ) • ∑' n, Terms(T,u.val) n)
    (res : ∀ z : E, ∃ u : D, u.val + L u = z) :
    ∃ (Φ Ψ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) (g e : C(UnitSeg,ℝ)),
      (∀ t, g t = ResFn t.val) ∧ (∀ t, e t = ExpFn t.val) ∧
      (∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p) ∧
      (∀ p : ℝ[X], Ψ (p.toContinuousMapOn UnitSeg) = aeval (Φ g) p) ∧
      (∀ x y : E, (∃ u : D, u.val = x ∧ L u = y) ↔ Φ g (x+y) = x) ∧
      (∀ x y : E, (∃ u : D, u.val = x ∧ L u = y) ↔ T y = Φ Wlog x) ∧
      Ψ e = T := by
  obtain ⟨Φ,_,poly,one,idT,mul,_⟩ := p4Q2PZ37BDM_calculus T ad step
  obtain ⟨g,e,hg,he,rg,ee⟩ := p4Q2PZ37BDN_continuous
  obtain ⟨Ψ,h1,h2,h3,h4⟩ := p4Q2PZ37BDN_recover T Φ one idT mul g e rg ee
  have eq := p4Q2PZ37BDN_inverse T inj Φ one idT mul g hg rg D hd L hl res
  have gi : Function.Injective (Φ g) := by
    intro z w h
    have hz : Φ g (0+(z-w)) = 0 := by rw [zero_add,map_sub,h,sub_self]
    obtain ⟨u,hu,lu⟩ := (eq 0 _).mpr hz
    have u0 : u = 0 := Subtype.ext hu
    rw [u0,map_zero] at lu
    exact sub_eq_zero.mp lu.symm
  exact ⟨Φ,Ψ,g,e,hg,he,poly,p4Q2PZ37BDN_unique _ Ψ h1 h2 h3,eq,
    fun x y => (eq x y).trans (p4Q2PZ37BDN_weighted T inj Φ idT mul g hg gi x y),h4⟩

theorem p4Q2PZ37BDN_canonical {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E)
    (Φ Ψ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E))
    (hΦ : ∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval A p)
    (hΨ : ∀ p : ℝ[X], Ψ (p.toContinuousMapOn UnitSeg) = aeval A p) :
    Φ = Ψ := by
  apply ContinuousLinearMap.ext
  intro f
  have cl : IsClosed {w | Φ w = Ψ w} := isClosed_eq Φ.continuous Ψ.continuous
  have hd : f ∈ closure (Set.range (fun p : ℝ[X] => p.toContinuousMapOn UnitSeg)) := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε he
    refine ⟨p.toContinuousMapOn UnitSeg,⟨p,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    exact hp
  refine closure_minimal ?_ cl hd
  rintro _ ⟨p,rfl⟩
  exact (hΦ p).trans (hΨ p).symm


local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Site" => IntegerHypercubicVertex
local notation "Obs" => C(Cfg, ℝ)
local notation "Local" => p4Q2PZ37AXY_local
local notation "Front" => (fun e : IE => 0 ≤ Prod.fst e 0)
local notation "ShiftE" => (fun (a : Site) (e : IE) =>
  ((Prod.fst e + a, Prod.snd e) : IE))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
set_option quotPrecheck false
local notation "Axis" => (fun (i : Fin 4) (n : ℕ) =>
  (fun j : Fin 4 => if j = i then (n : ℤ) else 0 : Site))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "Law" => (fun (b : ℝ) (μ : Measure Cfg) =>
  ∀ E : Finset IE, p4Q2PZ37AYY_singleKernel b E ∘ₘ μ = μ)
local notation "Ctwo" => (fun (μ : Measure Cfg) (f : Obs) =>
  ∫ U, f U * f (Tr (-Axis 0 2) U) ∂μ)
set_option quotPrecheck true

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37BDN_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      Law beta μ ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
      DenseRange j ∧ A.adjoint = A ∧ a.val = 1 ∧ A (j a) = j a ∧
      (∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) ∧ (∀ z : K, (B z).val = A z.val) ∧
      B.adjoint = B ∧ ‖B‖ ≤ Real.exp (-(7/23040 : ℝ)) ∧ (B^2).IsPositive ∧
      (B^2).ker = B.ker ∧ 0 < Ctwo μ f.val ∧ Nontrivial (B^2).kerᗮ ∧
      ∃ T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ, (∀ x : (B^2).kerᗮ, (T x).val = (B^2) x.val) ∧
      T.adjoint = T ∧ T.IsPositive ∧ T.ker = ⊥ ∧ Function.Injective T ∧ DenseRange T ∧
      0 < ‖T‖ ∧ ‖T‖ ≤ Real.exp (-(7/11520 : ℝ)) ∧
      ∃ (V : Submodule ℝ (B^2).kerᗮ) (L : V →ₗ[ℝ] (B^2).kerᗮ), (V : Set (B^2).kerᗮ) = LogDomain(T) ∧
      Dense (V : Set (B^2).kerᗮ) ∧ (∀ x : V, L x = (1/2 : ℝ) • ∑' n, Terms(T,x.val) n) ∧
      (∃ u : V, u.val ≠ 0) ∧ (∀ x y : V, ⟪L x,y.val⟫_ℝ = ⟪x.val,L y⟫_ℝ) ∧
      IsClosed {p : (B^2).kerᗮ × (B^2).kerᗮ | ∃ u : V, u.val = p.1 ∧ L u = p.2} ∧
      (∀ x y : (B^2).kerᗮ, (∃ u : V, u.val = x ∧ L u = y) ↔ ∀ v : V, ⟪L v,x⟫_ℝ = ⟪v.val,y⟫_ℝ) ∧
      (∀ u : V, (7/23040 : ℝ) * ‖u.val‖^2 ≤ ⟪u.val,L u⟫_ℝ) ∧
      ∃ (Φ Ψ : C(UnitSeg,ℝ) →L[ℝ] ((B^2).kerᗮ →L[ℝ] (B^2).kerᗮ)) (g e : C(UnitSeg,ℝ)),
      (∀ t, g t = ResFn t.val) ∧ (∀ t, e t = ExpFn t.val) ∧
      (∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p) ∧
      (∀ p : ℝ[X], Ψ (p.toContinuousMapOn UnitSeg) = aeval (Φ g) p) ∧
      (∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ Φ g (x+y) = x) ∧
      (∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ T y = Φ Wlog x) ∧ Ψ e = T := by
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,hk,
    strict,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,V,L,hv,dv,hl,ex,sy,closed,eq,co,res⟩ :=
    p4Q2PZ37BDL_joint beta hn hb
  letI : IsProbabilityMeasure μ := hp
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : CompleteSpace K := ck
  letI : Nontrivial K := nt
  letI : Nontrivial (B^2).kerᗮ := ns
  have step (x : (B^2).kerᗮ) : ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    change ‖(T x).val‖ ^ 2 + ‖x.val - (T x).val‖ ^ 2 ≤ ‖x.val‖ ^ 2
    rw [atT]
    exact p4Q2PZ37BDH_step B ad (b.trans (Real.exp_le_one_iff.mpr (by norm_num))) x.val
  have onto (z : (B^2).kerᗮ) : ∃ u : V, u.val + L u = z := by
    obtain ⟨R,_,hR⟩ := res (-1) (by norm_num)
    obtain ⟨u,hu,lu⟩ := (hR z (R z)).mp rfl
    refine ⟨u,?_⟩
    rw [lu,hu,neg_one_smul]
    abel
  exact ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,hk,
    strict,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,V,L,hv,dv,hl,ex,sy,closed,eq,co,
    p4Q2PZ37BDN_identify T sa step inj V hv L hl onto⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_scalar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_dini
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_recover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_identify
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_canonical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDN_joint
