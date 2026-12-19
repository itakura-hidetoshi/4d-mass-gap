import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalTransferLogSeriesV5_PZ37BDK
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
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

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

/- The domain is defined by convergence in the Hilbert space of the logarithmic
series, before multiplication by 1/2. No logarithm is assigned to zero. -/
set_option quotPrecheck false
local notation "LogDomain(" P ")" =>
  (let T := P; {x | Summable (fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • (((1-T)^(n+1)) x))})
set_option quotPrecheck true
set_option quotPrecheck false
local notation "Law" => (fun (b : ℝ) (μ : Measure Cfg) =>
  ∀ E : Finset IE, p4Q2PZ37AYY_singleKernel b E ∘ₘ μ = μ)
local notation "Ctwo" => (fun (μ : Measure Cfg) (f : Obs) =>
  ∫ U, f U * f (Tr (-Axis 0 2) U) ∂μ)
set_option quotPrecheck true

set_option quotPrecheck false
local notation "Terms(" T "," x ")" =>
  (let R := 1-T; fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • ((R^(n+1)) x))
set_option quotPrecheck true

theorem p4Q2PZ37BDL_power {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →L[ℝ] E) (sym : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ)
    (r : ℝ) (hr : 0 ≤ r) (co : ∀ z, r * ‖z‖^2 ≤ ⟪z,R z⟫_ℝ) (x : E) (n : ℕ) :
    r^n * ‖x‖^2 ≤ ⟪x,(R^n) x⟫_ℝ := by
  have h (z : E) : r * ‖z‖ ≤ ‖R z‖ := by
    by_cases hz : 0 < ‖z‖
    · apply le_of_mul_le_mul_left _ hz
      linarith only [co z,(le_abs_self ⟪z,R z⟫_ℝ).trans (abs_real_inner_le_norm z (R z))]
    · rw [le_antisymm (le_of_not_gt hz) (norm_nonneg _),mul_zero]
      exact norm_nonneg _
  have move (k : ℕ) (y : E) : ⟪(R^k) x,y⟫_ℝ = ⟪x,(R^k) y⟫_ℝ := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      calc
        _ = ⟪R ((R^k) x),y⟫_ℝ := by rw [pow_succ',ContinuousLinearMap.mul_apply]
        _ = ⟪x,(R^k) (R y)⟫_ℝ := (sym _ _).trans (ih (R y))
        _ = _ := by rw [pow_succ,ContinuousLinearMap.mul_apply]
  have low (k : ℕ) : r^(k+k) * ‖x‖^2 ≤ ‖(R^k) x‖^2 := by
    have q : r^k * ‖x‖ ≤ ‖(R^k) x‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ',mul_assoc,pow_succ' R,ContinuousLinearMap.mul_apply]
        exact (mul_le_mul_of_nonneg_left ih hr).trans (h _)
    rw [pow_add,← pow_two,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) q 2
  rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [← p4Q2PZ37BDG_even R sym]
    exact low k
  · rw [two_mul,pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (low k) hr).trans ((co _).trans_eq ?_)
    rw [move,show k+k+1 = k+(k+1) by omega,pow_add,ContinuousLinearMap.mul_apply,
      pow_succ',ContinuousLinearMap.mul_apply]

theorem p4Q2PZ37BDL_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T) (c : ℝ) (hc : 0 < c)
    (b : ‖T‖ ≤ Real.exp (-2*c)) (x : E) (hx : x ∈ LogDomain(T)) :
    c * ‖x‖^2 ≤ ⟪x,(1/2 : ℝ) • ∑' n, Terms(T,x) n⟫_ℝ := by
  let R : E →L[ℝ] E := 1-T
  let r : ℝ := 1 - Real.exp (-2*c)
  have hr : 0 ≤ r := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have lt : |r| < 1 := by rw [abs_of_nonneg hr]; exact sub_lt_self _ (Real.exp_pos _)
  have sym (u v : E) : ⟪R u,v⟫_ℝ = ⟪u,R v⟫_ℝ := by
    change ⟪u - T u,v⟫_ℝ = ⟪u,v - T v⟫_ℝ
    have h := ContinuousLinearMap.adjoint_inner_left T v u
    rw [ad] at h
    rw [inner_sub_left,inner_sub_right,h]
  have co (z : E) : r * ‖z‖^2 ≤ ⟪z,R z⟫_ℝ := by
    change (1 - Real.exp (-2*c)) * ‖z‖^2 ≤ ⟪z,z - T z⟫_ℝ
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    have h := (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right b (norm_nonneg z))
    linarith only [(le_abs_self ⟪z,T z⟫_ℝ).trans (abs_real_inner_le_norm z (T z)),
      mul_le_mul_of_nonneg_left h (norm_nonneg z)]
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one lt).mul_right (‖x‖^2)
  rw [show 1-r = Real.exp (-2*c) by dsimp [r]; ring,Real.log_exp] at hs
  change Summable Terms(T,x) at hx
  have sm := (innerSL ℝ x).hasSum hx.hasSum
  have le : -(-2*c) * ‖x‖^2 ≤ ⟪x,∑' n, Terms(T,x) n⟫_ℝ := by
    refine hasSum_le ?_ hs sm
    intro n
    change r^(n+1) / (n+1 : ℝ) * ‖x‖^2 ≤ ⟪x,(((n+1 : ℕ) : ℝ)⁻¹) • ((R^(n+1)) x)⟫_ℝ
    rw [real_inner_smul_right,Nat.cast_add,Nat.cast_one,div_eq_inv_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p4Q2PZ37BDL_power R sym r hr co x (n+1)) (by positivity)
  rw [real_inner_smul_right]
  linarith

theorem p4Q2PZ37BDL_acute {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) [CompleteSpace E] (ad : T.adjoint = T) (b : ‖T‖ ≤ 1)
    (x : E) (i j : ℕ) : 0 ≤ ⟪Terms(T,x) i,Terms(T,x) j⟫_ℝ := by
  let R : E →L[ℝ] E := 1-T
  have sym (u v : E) : ⟪R u,v⟫_ℝ = ⟪u,R v⟫_ℝ := by
    change ⟪u - T u,v⟫_ℝ = ⟪u,v - T v⟫_ℝ
    have h := ContinuousLinearMap.adjoint_inner_left T v u
    rw [ad] at h
    rw [inner_sub_left,inner_sub_right,h]
  have co (z : E) : 0 * ‖z‖^2 ≤ ⟪z,R z⟫_ℝ := by
    change 0 * ‖z‖^2 ≤ ⟪z,z - T z⟫_ℝ
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    have h := (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right b (norm_nonneg z))
    linarith only [(le_abs_self ⟪z,T z⟫_ℝ).trans (abs_real_inner_le_norm z (T z)),
      mul_le_mul_of_nonneg_left h (norm_nonneg z)]
  have move (k : ℕ) (y : E) : ⟪(R^k) x,y⟫_ℝ = ⟪x,(R^k) y⟫_ℝ := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      calc
        _ = ⟪R ((R^k) x),y⟫_ℝ := by rw [pow_succ',ContinuousLinearMap.mul_apply]
        _ = ⟪x,(R^k) (R y)⟫_ℝ := (sym _ _).trans (ih (R y))
        _ = _ := by rw [pow_succ,ContinuousLinearMap.mul_apply]
  rw [real_inner_smul_left,real_inner_smul_right]
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  change 0 ≤ ⟪(R^(i+1)) x,(R^(j+1)) x⟫_ℝ
  rw [move,← ContinuousLinearMap.mul_apply,← pow_add]
  exact le_trans (by positivity) (p4Q2PZ37BDL_power R sym 0 le_rfl co x _)

theorem p4Q2PZ37BDL_bounded {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : ℕ → E) (pos : ∀ i j, 0 ≤ ⟪f i,f j⟫_ℝ) :
    (Summable f → ∀ F : Finset ℕ, ‖∑ i ∈ F, f i‖ ≤ ‖∑' i, f i‖) ∧
    (∀ C : ℝ, (∀ F : Finset ℕ, ‖∑ i ∈ F, f i‖ ≤ C) → Summable f) := by
  let S := fun F : Finset ℕ => ∑ i ∈ F, f i
  have nonneg (F : Finset ℕ) (j : ℕ) : 0 ≤ ⟪S F,f j⟫_ℝ := by
    dsimp only [S]
    rw [sum_inner]
    exact Finset.sum_nonneg fun i _ => pos i j
  constructor
  · intro hf F
    have h : HasSum (fun n => ⟪S F,f n⟫_ℝ) ⟪S F,∑' i, f i⟫_ℝ := (innerSL ℝ (S F)).hasSum hf.hasSum
    have a : ⟪S F,S F⟫_ℝ ≤ ⟪S F,∑' i, f i⟫_ℝ := by
      change ⟪S F,∑ i ∈ F, f i⟫_ℝ ≤ _
      rw [inner_sum]
      exact (h.summable.sum_le_tsum F (fun i _ => nonneg F i)).trans_eq h.tsum_eq
    rw [real_inner_self_eq_norm_sq] at a
    change ‖S F‖ ≤ _
    by_cases hp : 0 < ‖S F‖
    · apply le_of_mul_le_mul_left _ hp
      rw [← pow_two]
      exact a.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    exact (le_of_not_gt hp).trans (norm_nonneg _)
  · intro C bd
    let m := fun F : Finset ℕ => ‖S F‖^2
    have ub : BddAbove (Set.range m) := by
      refine ⟨C^2,?_⟩
      rintro _ ⟨F,rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (bd F) 2
    rw [summable_iff_vanishing_norm]
    intro ε he
    obtain ⟨_,⟨F,rfl⟩,hF⟩ := exists_lt_of_lt_csSup (Set.range_nonempty m)
      (show sSup (Set.range m) - ε^2 < sSup (Set.range m) from sub_lt_self _ (by positivity))
    refine ⟨F,fun tailSet hd => ?_⟩
    have h : 0 ≤ ⟪S F,S tailSet⟫_ℝ := by
      change 0 ≤ ⟪S F,∑ i ∈ tailSet, f i⟫_ℝ
      rw [inner_sum]
      exact Finset.sum_nonneg fun i _ => nonneg F i
    have big := le_csSup ub (show m (F ∪ tailSet) ∈ Set.range m from Set.mem_range_self _)
    change ‖S (F ∪ tailSet)‖^2 ≤ _ at big
    rw [show S (F ∪ tailSet) = S F + S tailSet from Finset.sum_union hd.symm,norm_add_sq_real] at big
    change _ < ‖S F‖^2 at hF
    change ‖S tailSet‖ < ε
    nlinarith only [big,hF,h,he,norm_nonneg (S tailSet)]

theorem p4Q2PZ37BDL_decay {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (dr : DenseRange T)
    (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) (x : E) :
    Tendsto (fun n : ℕ => ((1-T)^n) x) atTop (𝓝 0) := by
  let R : E →L[ℝ] E := 1-T
  have h (z : E) (n : ℕ) : ‖(R^n) z‖ ≤ ‖z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      refine le_trans ?_ ih
      change ‖(R^n) z - T ((R^n) z)‖ ≤ _
      nlinarith [step ((R^n) z),sq_nonneg ‖T ((R^n) z)‖,norm_nonneg ((R^n) z)]
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp (dr x) (ε/2) (half_pos he)
  rw [dist_eq_norm] at hy
  have lim := (p4Q2PZ37BDH_dissipation T step y).tendsto_atTop_zero
  filter_upwards [lim.eventually (gt_mem_nhds (show (0 : ℝ) < (ε/2)^2 by positivity))] with n hn
  rw [dist_zero_right]
  have a : ‖(R^n) (T y)‖ < ε/2 := by
    dsimp only [R]
    rw [p4Q2PZ37BDH_orbit]
    change ‖T (((1-T)^n) y)‖^2 < (ε/2)^2 at hn
    nlinarith
  have k := (h (x-T y) n).trans_lt hy
  rw [map_sub] at k
  have bound := norm_add_le ((R^n) x - (R^n) (T y)) ((R^n) (T y))
  rw [sub_add_cancel] at bound
  exact bound.trans_lt (by linarith only [a,k])

theorem p4Q2PZ37BDL_commute {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (D : Submodule ℝ E) (hd : (D : Set E) = LogDomain(T)) (L : D →ₗ[ℝ] E)
    (hl : ∀ x : D, L x = (1/2 : ℝ) • ∑' n, Terms(T,x.val) n) :
    ∃ W : E →ₗ[ℝ] D, (∀ x : E, (W x).val = T x) ∧ ∀ u : D, L (W u.val) = T (L u) := by
  have hm (x : E) : T x ∈ D := by
    change T x ∈ (D : Set E)
    rw [hd]
    exact p4Q2PZ37BDK_series T step x
  let W := T.toLinearMap.codRestrict D hm
  refine ⟨W,fun _ => rfl,?_⟩
  intro u
  have hu : u.val ∈ (D : Set E) := u.property
  rw [hd] at hu
  change Summable Terms(T,u.val) at hu
  rw [hl,hl,map_smul,T.map_tsum hu]
  congr 1
  apply tsum_congr
  intro n
  change (((n+1 : ℕ) : ℝ)⁻¹) • (((1-T)^(n+1)) (T u.val)) =
    T ((((n+1 : ℕ) : ℝ)⁻¹) • (((1-T)^(n+1)) u.val))
  rw [map_smul,p4Q2PZ37BDH_orbit]

theorem p4Q2PZ37BDL_regular {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T)
    (D : Submodule ℝ E) (dense : Dense (D : Set E)) (L : D →ₗ[ℝ] E)
    (sy : ∀ x y : D, ⟪L x,y.val⟫_ℝ = ⟪x.val,L y⟫_ℝ)
    (W : E →ₗ[ℝ] D) (hw : ∀ x : E, (W x).val = T x) (comm : ∀ u : D, L (W u.val) = T (L u))
    (x y : E) (h : ∀ u : D, ⟪L u,x⟫_ℝ = ⟪u.val,y⟫_ℝ) (m : ℕ) :
    ∃ u : D, u.val = x - ((1-T)^m) x ∧ L u = y - ((1-T)^m) y := by
  have sym (u v : E) : ⟪T u,v⟫_ℝ = ⟪u,T v⟫_ℝ := by
    have e := ContinuousLinearMap.adjoint_inner_left T v u
    rwa [ad] at e
  have lift (a b : E) (e : ∀ u : D, ⟪L u,a⟫_ℝ = ⟪u.val,b⟫_ℝ) : L (W a) = T b := by
    apply ext_inner_left ℝ
    intro v
    refine closure_minimal (t := {z : E | ⟪z,L (W a)⟫_ℝ = ⟪z,T b⟫_ℝ}) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) (dense v)
    intro z hz
    let u : D := ⟨z,hz⟩
    change ⟪u.val,L (W a)⟫_ℝ = ⟪u.val,T b⟫_ℝ
    rw [← sy,hw,← sym,← comm,e,hw,sym]
  induction m with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨u,hu,lu⟩ := ih
    have e (v : D) : ⟪L v,((1-T)^m) x⟫_ℝ = ⟪v.val,((1-T)^m) y⟫_ℝ := by
      rw [show ((1-T)^m) x = x-u.val by rw [hu]; abel,
          show ((1-T)^m) y = y-L u by rw [lu]; abel,
          inner_sub_right,inner_sub_right,h,sy]
    refine ⟨u + W (((1-T)^m) x),?_,?_⟩
    · rw [Submodule.coe_add,hw,hu,pow_succ',ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
      abel
    · rw [map_add,lu,lift _ _ e,pow_succ',ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]
      abel

theorem p4Q2PZ37BDL_adjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T) (b : ‖T‖ ≤ 1) (dr : DenseRange T)
    (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (D : Submodule ℝ E) (hd : (D : Set E) = LogDomain(T)) (dense : Dense (D : Set E))
    (L : D →ₗ[ℝ] E) (hl : ∀ x : D, L x = (1/2 : ℝ) • ∑' n, Terms(T,x.val) n)
    (x y : E) : (∃ u : D, u.val = x ∧ L u = y) ↔ ∀ v : D, ⟪L v,x⟫_ℝ = ⟪v.val,y⟫_ℝ := by
  have sy := p4Q2PZ37BDK_symmetry T ad D hd L hl
  constructor
  · rintro ⟨u,rfl,rfl⟩ v
    exact sy v u
  intro h
  obtain ⟨W,hw,comm⟩ := p4Q2PZ37BDL_commute T step D hd L hl
  choose u hu lu using p4Q2PZ37BDL_regular T ad D dense L sy W hw comm x y h
  have lim (z : E) : Tendsto (fun n : ℕ => z - ((1-T)^n) z) atTop (𝓝 z) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := z)).sub (p4Q2PZ37BDL_decay T dr step z)
  have xu : Tendsto (fun n => (u n).val) atTop (𝓝 x) := by simp_rw [hu]; exact lim x
  have yu : Tendsto (fun n => L (u n)) atTop (𝓝 y) := by simp_rw [lu]; exact lim y
  have mem : x ∈ (D : Set E) := by
    rw [hd]
    refine (p4Q2PZ37BDL_bounded _ (p4Q2PZ37BDL_acute T ad b x)).2 (2*‖y‖) ?_
    intro F
    have ct : Continuous (fun z : E => ‖∑ i ∈ F, Terms(T,z) i‖) := by
      apply Continuous.norm
      apply continuous_finset_sum
      intro i _
      exact continuous_const.smul (((1-T)^(i+1) : E →L[ℝ] E).continuous)
    refine le_of_tendsto_of_tendsto (ct.continuousAt.tendsto.comp xu) (yu.norm.const_mul 2) ?_
    filter_upwards with n
    have hm : (u n).val ∈ (D : Set E) := (u n).property
    rw [hd] at hm
    have est := (p4Q2PZ37BDL_bounded _ (p4Q2PZ37BDL_acute T ad b (u n).val)).1 hm F
    change ‖∑ i ∈ F, Terms(T,(u n).val) i‖ ≤ 2*‖L (u n)‖
    rw [hl,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact est.trans_eq (by ring)
  let w : D := ⟨x,mem⟩
  refine ⟨w,rfl,?_⟩
  apply ext_inner_left ℝ
  intro v
  refine closure_minimal (t := {z : E | ⟪z,L w⟫_ℝ = ⟪z,y⟫_ℝ}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) (dense v)
  intro z hz
  exact (sy ⟨z,hz⟩ w).symm.trans (h ⟨z,hz⟩)

theorem p4Q2PZ37BDL_graph {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (D : Submodule ℝ E) (L : D →ₗ[ℝ] E)
    (sa : ∀ x y : E, (∃ u : D, u.val = x ∧ L u = y) ↔
      ∀ v : D, ⟪L v,x⟫_ℝ = ⟪v.val,y⟫_ℝ)
    (c : ℝ) (co : ∀ u : D, c * ‖u.val‖^2 ≤ ⟪u.val,L u⟫_ℝ) :
    IsClosed {p : E × E | ∃ u : D, u.val = p.1 ∧ L u = p.2} ∧
    ∀ a : ℝ, a < c → ∃ R : E →L[ℝ] E, ‖R‖ ≤ (c-a)⁻¹ ∧
      ∀ f x : E, R f = x ↔ ∃ u : D, u.val = x ∧ L u = f + a • x := by
  constructor
  · simp only [sa,Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_eq (by fun_prop) (by fun_prop)
  let W : Submodule ℝ (E × E) := LinearMap.range (D.subtype.prod (-L))
  have eq (x y : E) : (x,y) ∈ W ↔ ∃ u : D, u.val = x ∧ L u = -y := by
    change (∃ u : D, (u.val,-L u) = (x,y)) ↔ _
    simp only [Prod.mk.injEq,neg_eq_iff_eq_neg]
  have hs (x y : E) : (x,y) ∈ W ↔ ∀ u v : E, (u,v) ∈ W → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ := by
    rw [eq,sa]
    constructor
    · intro h u v huv
      obtain ⟨w,rfl,hw⟩ := (eq u v).mp huv
      have e := h w
      rwa [hw,inner_neg_left,inner_neg_right,neg_inj] at e
    · intro h w
      have e := h w.val (-L w) ((eq _ _).mpr ⟨w,rfl,(neg_neg _).symm⟩)
      rw [inner_neg_left] at e
      rw [inner_neg_right,← e,neg_neg]
  have he (x y : E) (h : (x,y) ∈ W) : c * ‖x‖^2 ≤ ⟪x,-y⟫_ℝ := by
    obtain ⟨u,rfl,hu⟩ := (eq x y).mp h
    rw [← hu]
    exact co u
  intro a ha
  obtain ⟨R,b,inv⟩ := p4Q2PZ37BCJ_inverse W hs c a ha he
  refine ⟨R,b,fun f x => ?_⟩
  rw [inv,eq,show -(-f - a • x) = f + a • x by abel]

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37BDL_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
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
      ∀ t : ℝ, t < 7/23040 → ∃ R : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ,
        ‖R‖ ≤ (7/23040-t)⁻¹ ∧ ∀ z x, R z = x ↔ ∃ u : V, u.val = x ∧ L u = z + t • x := by
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,hk,_,
    strict,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,lt,_,step,V,L,hv,dv,hl,sy⟩ :=
    p4Q2PZ37BDK_joint beta hn hb
  letI : IsProbabilityMeasure μ := hp
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : CompleteSpace K := ck
  letI : Nontrivial K := nt
  letI : Nontrivial (B^2).kerᗮ := ns
  have eq := p4Q2PZ37BDL_adjoint T sa (ub.trans lt.le) dr step V hv dv L hl
  have co (u : V) : (7/23040 : ℝ) * ‖u.val‖^2 ≤ ⟪u.val,L u⟫_ℝ := by
    rw [hl]
    have h : u.val ∈ (V : Set (B^2).kerᗮ) := u.property
    rw [hv] at h
    exact p4Q2PZ37BDL_lower T sa _ (by norm_num : (0:ℝ) < 7/23040)
      (ub.trans_eq (congrArg Real.exp (by norm_num))) _ h
  obtain ⟨closed,res⟩ := p4Q2PZ37BDL_graph V L eq _ co
  obtain ⟨x,hx⟩ := exists_ne (0 : (B^2).kerᗮ)
  have hm : T x ∈ (V : Set (B^2).kerᗮ) := by rw [hv]; exact p4Q2PZ37BDK_series T step x
  exact ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,hk,strict,ns,
    T,atT,sa,pt,kt,inj,dr,nz,ub,V,L,hv,dv,hl,⟨⟨T x,hm⟩,fun e => hx (inj (e.trans (map_zero T).symm))⟩,
    sy,closed,eq,co,res⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_acute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_bounded
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_regular
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDL_joint
