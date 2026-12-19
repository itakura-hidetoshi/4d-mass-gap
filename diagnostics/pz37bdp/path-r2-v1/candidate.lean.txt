import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSVacuumDirectSumGapV5_PZ37BDO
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

set_option quotPrecheck false
local notation "Wlog" => (⟨fun t : UnitSeg => Real.negMulLog t.val / 2,
  (Real.continuous_negMulLog.comp continuous_subtype_val).div_const 2⟩ : C(UnitSeg,ℝ))
set_option quotPrecheck true
set_option quotPrecheck false
local notation "PairOS" => (fun x y => Prod.fst x * Prod.fst y + ⟪Prod.snd x,Prod.snd y⟫_ℝ)
local notation "Full(" V "," L ")" =>
  (fun x y => Prod.fst y = (0:ℝ) ∧ ∃ u : V, u.val = Prod.snd x ∧ L u = Prod.snd y)
local notation "Resol(" V "," L "," E "," t ")" =>
  (∃ R : (ℝ × E) →L[ℝ] (ℝ × E), ∀ z x, R z = x ↔ Full(V,L) x (z + t • x))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "GapOS(" E "," V "," L ")" =>
  ((∃ J F : (ℝ × V) →ₗ[ℝ] (ℝ × E), DenseRange J ∧ Function.Injective J ∧
      (∀ u, J u = (u.1,u.2.val)) ∧ (∀ u, F u = (0,L u.2)) ∧
      ∀ x y : ℝ × E, Full(V,L) x y ↔ ∃ u, J u = x ∧ F u = y) ∧
   IsClosed {p : (ℝ × E) × (ℝ × E) | Full(V,L) p.1 p.2} ∧
   (∀ x y : ℝ × E, Full(V,L) x y ↔ ∀ u v : ℝ × E, Full(V,L) u v → PairOS v x = PairOS u y) ∧
   (∀ x y : ℝ × E, Full(V,L) x y → (7/23040:ℝ) * ‖x.2‖^2 ≤ PairOS x y) ∧
   (∀ x : ℝ × E, Full(V,L) x (0 : ℝ × E) ↔ ∃ r : ℝ, x = r • ((1,0) : ℝ × E)) ∧
   (0:ℝ) ∈ {t : ℝ | ¬ Resol(V,L,E,t)} ∧
   {t : ℝ | ¬ Resol(V,L,E,t)} ⊆ ({0} : Set ℝ) ∪ Set.Ici (7/23040))
set_option quotPrecheck true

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
open scoped NNReal
set_option quotPrecheck false
local notation "PhysicalOS(" E "," I "," A "," v "," T "," Φ ")" =>
  (IsClosed (Set.range I) ∧
   ∃ (_cp : CompleteSpace (LinearMap.range I)) (J : (ℝ × E) ≃L[ℝ] LinearMap.range I),
    (∀ x, (J x).val = I x) ∧ (∀ x y, ⟪J x,J y⟫_ℝ = PairOS x y) ∧ (J (1,0)).val = v ∧
    (∀ x, ‖I x‖^2 = x.1^2 + ‖x.2‖^2 ∧ ‖x‖ ≤ ‖I x‖ ∧ ‖I x‖ ≤ Real.sqrt 2 * ‖x‖) ∧
    ∃ U : ℝ≥0 → (E →L[ℝ] E), (∃ f : ℝ≥0 → C(UnitSeg,ℝ),
      (∀ t x, f t x = x.val ^ ((t:ℝ)/2)) ∧ ∀ t, U t = Φ (f t)) ∧
      U 0 = 1 ∧ U 2 = T ∧ (∀ s t, U (s+t) = U s * U t) ∧
      (∀ t, (U t).adjoint = U t) ∧ (∀ t, (U t).IsPositive) ∧ (∀ t, ‖U t‖ ≤ 1) ∧
      (∀ x, Continuous (fun t => U t x)) ∧ (∀ t, ‖U t‖ ≤ Real.exp (-(7/23040 : ℝ) * t)) ∧
    ∃ S : ℝ≥0 → (LinearMap.range I →L[ℝ] LinearMap.range I),
      (∀ t x, S t (J x) = J (x.1,U t x.2)) ∧
      S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧ (∀ t, (S t).adjoint = S t) ∧
      (∀ t, (S t).IsPositive) ∧ (∀ t, ‖S t‖ ≤ 1) ∧ (∀ x, Continuous (fun t => S t x)) ∧
      (∀ t, S t (J (1,0)) = J (1,0)) ∧ (∀ t x, ⟪J (1,0),x⟫_ℝ = 0 →
        ‖S t x‖ ≤ Real.exp (-(7/23040 : ℝ) * t) * ‖x‖) ∧
      ∀ x, (S 2 x).val = (A^2) x.val)
set_option quotPrecheck true


theorem p4Q2PZ37BDP_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (I : (ℝ × E) →ₗ[ℝ] H) (ip : ∀ x y, ⟪I x,I y⟫_ℝ = PairOS x y) (x : ℝ × E) :
    ‖I x‖^2 = x.1^2 + ‖x.2‖^2 ∧ ‖x‖ ≤ ‖I x‖ ∧ ‖I x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  have h := ip x x
  change ⟪I x,I x⟫_ℝ = x.1 * x.1 + ⟪x.2,x.2⟫_ℝ at h
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← sq] at h
  refine ⟨h,?_,?_⟩
  · rw [Prod.norm_def,Real.norm_eq_abs]
    apply max_le
    · nlinarith [sq_abs x.1,sq_nonneg ‖x.2‖,norm_nonneg (I x)]
    · nlinarith [sq_nonneg x.1,norm_nonneg (I x)]
  · have a : |x.1| ≤ ‖x‖ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact le_max_left _ _
    have b : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    have d : (Real.sqrt 2 * ‖x‖)^2 = 2 * ‖x‖^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith [sq_abs x.1,pow_le_pow_left₀ (abs_nonneg _) a 2,
      pow_le_pow_left₀ (norm_nonneg _) b 2,show 0 ≤ Real.sqrt 2 * ‖x‖ by positivity]

theorem p4Q2PZ37BDP_space {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace E]
    (I : (ℝ × E) →ₗ[ℝ] H) (hi : Function.Injective I)
    (ip : ∀ x y, ⟪I x,I y⟫_ℝ = PairOS x y) :
    IsClosed (LinearMap.range I : Set H) ∧ CompleteSpace (LinearMap.range I) ∧
    ∃ J : (ℝ × E) ≃L[ℝ] LinearMap.range I, ∀ x, (J x).val = I x := by
  have b := p4Q2PZ37BDP_norm I ip
  let F := I.mkContinuous (Real.sqrt 2) (fun x => (b x).2.2)
  have anti : AntilipschitzWith 1 F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
    exact (b _).2.1
  have cl : IsClosed (LinearMap.range I : Set H) := anti.isClosed_range F.uniformContinuous
  let e := LinearEquiv.ofInjective I hi
  have be (x : LinearMap.range I) : ‖e.symm x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    have a := (b (e.symm x)).2.1
    change ‖e.symm x‖ ≤ ‖e (e.symm x)‖ at a
    rwa [e.apply_symm_apply] at a
  have ci : IsComplete (LinearMap.range I : Set H) := anti.isComplete_range F.uniformContinuous
  exact ⟨cl,ci.completeSpace_coe,
    ⟨e,(e.toLinearMap.mkContinuous (Real.sqrt 2) (fun x => (b x).2.2)).continuous,
      (e.symm.toLinearMap.mkContinuous 1 be).continuous⟩,fun _ => rfl⟩

theorem p4Q2PZ37BDP_unit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) (bd : ‖Φ‖ ≤ 2) (one : Φ 1 = 1)
    (mul : ∀ f g, Φ (f*g) = Φ f * Φ g) (ad : ∀ f, (Φ f).adjoint = Φ f)
    (f : C(UnitSeg,ℝ)) (hf : ‖f‖ ≤ 1) : ‖Φ f‖ ≤ 1 := by
  have pw (n : ℕ) : (Φ f)^n = Φ (f^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one]
    | succ n ih => rw [pow_succ,pow_succ,ih,mul]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply p4Q2PZ37BDG_orbit
  · intro u v
    have h := ContinuousLinearMap.adjoint_inner_left (Φ f) v u
    rwa [ad] at h
  · refine ⟨(2*‖x‖)^2,?_⟩
    rintro _ ⟨n,rfl⟩
    change ‖((Φ f)^n) x‖^2 ≤ (2*‖x‖)^2
    rw [pw]
    have hn := (norm_pow_le f n).trans (pow_le_one₀ (norm_nonneg _) hf)
    have a := (Φ.le_opNorm (f^n)).trans (mul_le_mul bd hn (norm_nonneg _) (by norm_num))
    rw [mul_one] at a
    exact pow_le_pow_left₀ (norm_nonneg _) (((Φ (f^n)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right a (norm_nonneg _))) 2

theorem p4Q2PZ37BDP_scalar :
    ∃ f : ℝ≥0 → C(UnitSeg,ℝ), (∀ t x, f t x = x.val ^ ((t:ℝ)/2)) ∧
      f 0 = 1 ∧ f 2 = IdSeg ∧ (∀ s t, f (s+t) = f s * f t) ∧
      (∀ t, ‖f t‖ ≤ 1) ∧ Continuous (fun t => f t * IdSeg) := by
  let f : ℝ≥0 → C(UnitSeg,ℝ) := fun t => ⟨fun x => x.val ^ ((t:ℝ)/2),
    (Real.continuous_rpow_const (by positivity : 0 ≤ (t:ℝ)/2)).comp continuous_subtype_val⟩
  refine ⟨f,fun _ _ => rfl,?_,?_,?_,?_,?_⟩
  · ext x
    change x.val ^ (((0:ℝ≥0):ℝ)/2) = (1:ℝ)
    simp
  · ext x
    change x.val ^ (((2:ℝ≥0):ℝ)/2) = x.val
    norm_num
  · intro s t
    ext x
    change x.val ^ (((s+t:ℝ≥0):ℝ)/2) = x.val ^ ((s:ℝ)/2) * x.val ^ ((t:ℝ)/2)
    rw [NNReal.coe_add,add_div,Real.rpow_add_of_nonneg x.property.1 (by positivity) (by positivity)]
  · intro t
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro x
    change ‖x.val ^ ((t:ℝ)/2)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg x.property.1 _)]
    exact Real.rpow_le_one x.property.1 x.property.2 (by positivity)
  · let w : C(ℝ≥0 × UnitSeg,ℝ) := ⟨fun p => p.2.val ^ ((p.1:ℝ)/2 + 1),
      (show Continuous (fun p : ℝ≥0 × UnitSeg => p.2.val) by fun_prop).rpow
        (show Continuous (fun p : ℝ≥0 × UnitSeg => (p.1:ℝ)/2 + 1) by fun_prop)
        (fun p => Or.inr (by positivity))⟩
    have he : (fun t => f t * IdSeg) = ⇑w.curry := by
      funext t
      ext x
      change x.val ^ ((t:ℝ)/2) * x.val = x.val ^ ((t:ℝ)/2 + 1)
      rw [Real.rpow_add_of_nonneg x.property.1 (by positivity) zero_le_one,Real.rpow_one]
    rw [he]
    exact w.curry.continuous
theorem p4Q2PZ37BDP_strong {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E →L[ℝ] E) (dr : DenseRange T)
    (U : ℝ≥0 → (E →L[ℝ] E)) (bd : ∀ t, ‖U t‖ ≤ 1)
    (ct : ∀ y, Continuous (fun t => U t (T y))) (x : E) :
    Continuous (fun t => U t x) := by
  have h (t : ℝ≥0) (u v : E) : dist (U t u) (U t v) ≤ dist u v := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((U t).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (bd t))
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (dr x) (ε/3) (by positivity)
  obtain ⟨δ,hδ,hc⟩ := Metric.continuous_iff.mp (ct y) t (ε/3) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro s hs
  have a : dist (U s (T y)) (U t (T y)) < ε/3 := hc s hs
  have b := h t (T y) x
  rw [dist_comm (T y) x] at b
  exact lt_of_le_of_lt (dist_triangle (U s x) (U s (T y)) (U t x))
    (by linarith [h s x (T y),dist_triangle (U s (T y)) (U t (T y)) (U t x)])

theorem p4Q2PZ37BDP_decay {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (U : ℝ≥0 → (E →L[ℝ] E))
    (one : U 0 = 1) (mul : ∀ s t, U (s+t) = U s * U t)
    (ad : ∀ t, (U t).adjoint = U t) (bd : ∀ t, ‖U t‖ ≤ 1)
    (ub : ‖U 2‖ ≤ Real.exp (-(7/11520 : ℝ))) (t : ℝ≥0) :
    ‖U t‖ ≤ Real.exp (-(7/23040 : ℝ) * t) := by
  have pw (s : ℝ≥0) (n : ℕ) : U ((n:ℝ≥0)*s) = (U s)^n := by
    induction n with
    | zero => rw [Nat.cast_zero,zero_mul,one,pow_zero]
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,mul,ih,pow_succ]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro x
  rw [neg_mul]
  apply p4Q2PZ37BDG_rescale _ (ad t) x _ (‖x‖ * (Real.exp (7/11520) * ‖x‖))
  intro n
  let m : ℕ := ⌊((n:ℝ) * t) / 2⌋₊
  have lo : (m:ℝ) ≤ ((n:ℝ)*t)/2 := Nat.floor_le (by positivity)
  have hi : ((n:ℝ)*t)/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : (m:ℝ≥0)*2 ≤ (n:ℝ≥0)*t := by
    exact_mod_cast (show (m:ℝ)*2 ≤ (n:ℝ)*t by linarith)
  let r := (n:ℝ≥0)*t - (m:ℝ≥0)*2
  have eq : (U t)^n = (U 2)^m * U r := by
    rw [← pw,← pw,← mul,show (m:ℝ≥0)*2 + r = (n:ℝ≥0)*t from add_tsub_cancel_of_le hm]
  have est : ‖(U t)^n‖ ≤ Real.exp (7/11520) * Real.exp (-(7/23040 * (t:ℝ)) * n) := by
    rw [eq,← Real.exp_add]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (bd r)).trans
    have pm (k : ℕ) : ‖(U 2)^k‖ ≤ ‖U 2‖^k := by
      induction k with
      | zero => rw [pow_zero,pow_zero,← one]; exact bd 0
      | succ k ih =>
        rw [pow_succ,pow_succ]
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    apply (pm m).trans
    apply (pow_le_pow_left₀ (norm_nonneg _) ub m).trans
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith
  apply (abs_real_inner_le_norm x _).trans
  apply (mul_le_mul_of_nonneg_left ((((U t)^n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right est (norm_nonneg _))) (norm_nonneg x)).trans
  exact le_of_eq (by ring)

theorem p4Q2PZ37BDP_positive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (U : ℝ≥0 → (E →L[ℝ] E))
    (mul : ∀ s t, U (s+t) = U s * U t) (ad : ∀ t, (U t).adjoint = U t)
    (t : ℝ≥0) : (U t).IsPositive := by
  have h := ContinuousLinearMap.isPositive_adjoint_comp_self (U (t/2))
  rw [ad] at h
  have eq : U t = U (t/2) * U (t/2) := by rw [← mul,add_halves]
  rw [eq]
  exact h

theorem p4Q2PZ37BDP_evolution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (sa : T.adjoint = T)
    (step : ∀ x, ‖T x‖^2 + ‖x-T x‖^2 ≤ ‖x‖^2) (dr : DenseRange T)
    (ub : ‖T‖ ≤ Real.exp (-(7/11520 : ℝ)))
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E))
    (poly : ∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p) :
    ∃ U : ℝ≥0 → (E →L[ℝ] E), (∃ f : ℝ≥0 → C(UnitSeg,ℝ),
      (∀ t x, f t x = x.val ^ ((t:ℝ)/2)) ∧ ∀ t, U t = Φ (f t)) ∧
      U 0 = 1 ∧ U 2 = T ∧ (∀ s t, U (s+t) = U s * U t) ∧
      (∀ t, (U t).adjoint = U t) ∧ (∀ t, (U t).IsPositive) ∧ (∀ t, ‖U t‖ ≤ 1) ∧
      (∀ x, Continuous (fun t => U t x)) ∧ ∀ t, ‖U t‖ ≤ Real.exp (-(7/23040 : ℝ) * t) := by
  obtain ⟨Φ₀,bd,hp,one,idf,mul,ad⟩ := p4Q2PZ37BDM_calculus T sa step
  have eq := p4Q2PZ37BDN_canonical T Φ Φ₀ poly hp
  subst Φ₀
  obtain ⟨f,hf,h0,h2,add,b,c⟩ := p4Q2PZ37BDP_scalar
  let U := fun t => Φ (f t)
  have z : U 0 = 1 := by rw [show U 0 = Φ (f 0) from rfl,h0,one]
  have two : U 2 = T := by rw [show U 2 = Φ (f 2) from rfl,h2,idf]
  have law (s t) : U (s+t) = U s * U t := by unfold U; rw [add,mul]
  have a (t) : (U t).adjoint = U t := ad _
  have h (t) : ‖U t‖ ≤ 1 := p4Q2PZ37BDP_unit Φ bd one mul ad _ (b t)
  refine ⟨U,⟨f,hf,fun _ => rfl⟩,z,two,law,a,p4Q2PZ37BDP_positive U law a,h,
    p4Q2PZ37BDP_strong T dr U h ?_,p4Q2PZ37BDP_decay U z law a h (two.symm ▸ ub)⟩
  intro y
  have ce : Continuous (fun R : E →L[ℝ] E => R y) := by fun_prop
  have he : (fun t => U t (T y)) = fun t => Φ (f t * IdSeg) y := by
    funext t
    rw [mul,idf,ContinuousLinearMap.mul_apply]
  rw [he]
  exact ce.comp (Φ.continuous.comp c)
theorem p4Q2PZ37BDP_lift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : (ℝ × E) ≃L[ℝ] H) (ip : ∀ x y, ⟪J x,J y⟫_ℝ = PairOS x y)
    (U : ℝ≥0 → (E →L[ℝ] E)) (one : U 0 = 1)
    (mul : ∀ s t, U (s+t) = U s * U t)
    (sym : ∀ t x y, ⟪U t x,y⟫_ℝ = ⟪x,U t y⟫_ℝ)
    (ct : ∀ x, Continuous (fun t => U t x))
    (dec : ∀ t, ‖U t‖ ≤ Real.exp (-(7/23040 : ℝ) * t)) :
    ∃ S : ℝ≥0 → (H →L[ℝ] H), (∀ t x, S t (J x) = J (x.1,U t x.2)) ∧
      S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧ (∀ t, (S t).adjoint = S t) ∧
      (∀ t, (S t).IsPositive) ∧ (∀ t, ‖S t‖ ≤ 1) ∧ (∀ x, Continuous (fun t => S t x)) ∧
      (∀ t, S t (J (1,0)) = J (1,0)) ∧ ∀ t x, ⟪J (1,0),x⟫_ℝ = 0 →
        ‖S t x‖ ≤ Real.exp (-(7/23040 : ℝ) * t) * ‖x‖ := by
  let S := fun t => J.toContinuousLinearMap.comp
    (((ContinuousLinearMap.id ℝ ℝ).prodMap (U t)).comp J.symm.toContinuousLinearMap)
  have act (t) (x : ℝ × E) : S t (J x) = J (x.1,U t x.2) := by
    change J ((J.symm (J x)).1,U t (J.symm (J x)).2) = _
    rw [J.symm_apply_apply]
  have law (s t) : S (s+t) = S s * S t := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := J.surjective x
    rw [ContinuousLinearMap.mul_apply,act,act,act,mul,ContinuousLinearMap.mul_apply]
  have ad (t) : (S t).adjoint = S t := by
    apply p4Q2PZ37BCS_adjoint
    intro x y
    obtain ⟨u,rfl⟩ := J.surjective x
    obtain ⟨v,rfl⟩ := J.surjective y
    rw [act,act,ip,ip]
    change u.1*v.1 + ⟪U t u.2,v.2⟫_ℝ = u.1*v.1 + ⟪u.2,U t v.2⟫_ℝ
    rw [sym]
  have n (x : ℝ × E) := (p4Q2PZ37BDP_norm J.toLinearEquiv.toLinearMap ip x).1
  change ∀ x : ℝ × E, ‖J x‖^2 = x.1^2 + ‖x.2‖^2 at n
  refine ⟨S,act,?_,law,ad,p4Q2PZ37BDP_positive S law ad,?_,?_,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    obtain ⟨u,rfl⟩ := J.surjective x
    rw [act,one]
    rfl
  · intro t
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    obtain ⟨u,rfl⟩ := J.surjective x
    rw [one_mul,act]
    have b := (dec t).trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) t.property))
    have h := ((U t).le_opNorm u.2).trans (mul_le_of_le_one_left (norm_nonneg _) b)
    have a : ‖J (u.1,U t u.2)‖^2 = u.1^2 + ‖U t u.2‖^2 := n _
    nlinarith [n u,pow_le_pow_left₀ (norm_nonneg _) h 2,norm_nonneg (J u)]
  · intro x
    obtain ⟨u,rfl⟩ := J.surjective x
    simp only [act]
    exact J.continuous.comp (continuous_const.prodMk (ct u.2))
  · intro t
    rw [act]
    simp
  · intro t x
    obtain ⟨⟨r,y⟩,rfl⟩ := J.surjective x
    rw [ip,act]
    change 1*r + ⟪(0:E),y⟫_ℝ = 0 → ‖J (r,U t y)‖ ≤ _ * ‖J (r,y)‖
    rw [one_mul,inner_zero_left,add_zero]
    intro hr
    subst r
    have nz (z : E) : ‖J (0,z)‖ = ‖z‖ := by
      have a : ‖J (0,z)‖^2 = (0:ℝ)^2 + ‖z‖^2 := n _
      nlinarith [norm_nonneg (J (0,z)),norm_nonneg z]
    rw [nz,nz]
    exact ((U t).le_opNorm y).trans (mul_le_mul_of_nonneg_right (dec t) (norm_nonneg _))
theorem p4Q2PZ37BDP_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      Law beta μ ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
      DenseRange j ∧ A.adjoint = A ∧ a.val = 1 ∧ ⟪j a,j a⟫_ℝ = 1 ∧ A (j a) = j a ∧
      (∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) ∧ (∀ z : K, (B z).val = A z.val) ∧
      B.adjoint = B ∧ ‖B‖ ≤ Real.exp (-(7/23040 : ℝ)) ∧ (B^2).IsPositive ∧
      (B^2).ker = B.ker ∧ 0 < Ctwo μ f.val ∧ Nontrivial (B^2).kerᗮ ∧
      ∃ T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ, (∀ x : (B^2).kerᗮ, (T x).val = (B^2) x.val) ∧
      T.adjoint = T ∧ T.IsPositive ∧ T.ker = ⊥ ∧ Function.Injective T ∧ DenseRange T ∧
      0 < ‖T‖ ∧ ‖T‖ ≤ Real.exp (-(7/11520 : ℝ)) ∧
      ∃ (V : Submodule ℝ (B^2).kerᗮ) (L : V →ₗ[ℝ] (B^2).kerᗮ), (V : Set (B^2).kerᗮ) = LogDomain(T) ∧
      Dense (V : Set (B^2).kerᗮ) ∧ (∀ x : V, L x = (1/2 : ℝ) • ∑' n, Terms(T,x.val) n) ∧
      (∃ u : V, u.val ≠ 0) ∧ GapOS((B^2).kerᗮ,V,L) ∧
      ∃ (Φ : C(UnitSeg,ℝ) →L[ℝ] ((B^2).kerᗮ →L[ℝ] (B^2).kerᗮ)) (g : C(UnitSeg,ℝ)),
      (∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p) ∧ (∀ t, g t = ResFn t.val) ∧
      (∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ Φ g (x+y) = x) ∧
      ∃ I : (ℝ × (B^2).kerᗮ) →ₗ[ℝ] H, (∀ x, I x = x.1 • j a + x.2.val.val) ∧
      PhysicalOS((B^2).kerᗮ,I,A,j a,T,Φ) := by
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,hvac,fix,mem,act,ad,b,
    pos,hk,strict,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,V,L,hv,dv,hl,ex,gap,
    embedding,Φ,_,gf,_,hg,_,poly,_,graphG,_,_⟩ := p4Q2PZ37BDO_joint beta hn hb
  letI : IsProbabilityMeasure μ := hp
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : CompleteSpace K := ck
  letI : Nontrivial K := nt
  letI : Nontrivial (B^2).kerᗮ := ns
  obtain ⟨I,vac,ii,form,ip,sqI⟩ := embedding
  obtain ⟨cl,cp,J,jval⟩ := p4Q2PZ37BDP_space I ii ip
  letI : CompleteSpace (LinearMap.range I) := cp
  have step (x : (B^2).kerᗮ) : ‖T x‖^2 + ‖x-T x‖^2 ≤ ‖x‖^2 := by
    change ‖(T x).val‖^2 + ‖x.val-(T x).val‖^2 ≤ ‖x.val‖^2
    rw [atT]
    exact p4Q2PZ37BDH_step B ad (b.trans (Real.exp_le_one_iff.mpr (by norm_num))) x.val
  obtain ⟨U,hf,z,two,law,ua,up,bd,ct,dec⟩ := p4Q2PZ37BDP_evolution T sa step dr ub Φ poly
  have jip (x y) : ⟪J x,J y⟫_ℝ = PairOS x y := by
    change ⟪(J x).val,(J y).val⟫_ℝ = _
    rw [jval,jval,ip]
  obtain ⟨S,move,sz,sl,ss,sp,sb,sc,sv,sd⟩ := p4Q2PZ37BDP_lift J jip U z law
    (fun t x y => by
      have h := ContinuousLinearMap.adjoint_inner_left (U t) y x
      rwa [ua] at h) ct dec
  have sameRange : Set.range I = (LinearMap.range I : Set H) := rfl
  have closedRange : IsClosed (Set.range I) := by rw [sameRange]; exact cl
  refine ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,hvac,fix,mem,act,ad,b,
    pos,hk,strict,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,V,L,hv,dv,hl,ex,gap,Φ,gf,poly,hg,
    graphG,I,form,closedRange,cp,J,jval,jip,?_,p4Q2PZ37BDP_norm I ip,U,hf,z,two,law,ua,up,bd,
    ct,dec,S,move,sz,sl,ss,sp,sb,sc,sv,sd,?_⟩
  · rw [jval,vac]
  · intro x
    obtain ⟨y,rfl⟩ := J.surjective x
    rw [move,two,jval,jval,sqI]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_space
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_unit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_scalar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_strong
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_evolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDP_joint
