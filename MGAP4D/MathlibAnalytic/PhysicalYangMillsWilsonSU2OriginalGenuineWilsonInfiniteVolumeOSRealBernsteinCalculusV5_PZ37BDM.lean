import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSelfAdjointLogHamiltonianV5_PZ37BDL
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
local notation "Bw" => bernsteinPolynomial ℝ
local notation "GridPt" => (fun (n k : ℕ) => (k : ℝ) / n)
set_option quotPrecheck false
local notation "DeltaP" => (fun (p : ℝ[X]) (s : ℝ) => p - Polynomial.C (p.eval s))
set_option quotPrecheck true

theorem p4Q2PZ37BDM_grid (n k : ℕ) (hn : 0 < n) (hk : k ∈ Finset.range (n+1)) :
    GridPt n k ∈ UnitSeg := by
  have h : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  exact ⟨by dsimp; positivity, (div_le_one (by exact_mod_cast hn : (0:ℝ) < n)).mpr (by exact_mod_cast h)⟩

theorem p4Q2PZ37BDM_variance (F : ℝ[X] →ₗ[ℝ] ℝ) (p : ℝ[X]) (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.range (n+1), F (Bw n k * ((X - Polynomial.C (GridPt n k))*p)^2)) =
      F (X * (1-X) * p^2) / n := by
  have h (k : ℕ) : (n : ℝ)^2 • (Bw n k * ((X - Polynomial.C (GridPt n k))*p)^2) =
      ((n • X - (k : ℝ[X]))^2 * Bw n k) * p^2 := by
    have e : Polynomial.C (n:ℝ) * (X - Polynomial.C (GridPt n k)) =
        n • X - (k : ℝ[X]) := by
      have hn' : (n:ℝ) ≠ 0 := by positivity
      rw [mul_sub,← Polynomial.C_mul,show (n:ℝ)*GridPt n k = (k:ℝ) from mul_div_cancel₀ _ hn',
        map_natCast,map_natCast,nsmul_eq_mul]
    rw [Polynomial.smul_eq_C_mul,map_pow,← e]
    ring
  have e : (n:ℝ)^2 * (∑ k ∈ Finset.range (n+1),
      F (Bw n k * ((X - Polynomial.C (GridPt n k))*p)^2)) =
      (n:ℝ) * F (X*(1-X)*p^2) := by
    rw [← map_sum,← smul_eq_mul,← map_smul,Finset.smul_sum]
    simp_rw [h]
    rw [← Finset.sum_mul,bernsteinPolynomial.variance,smul_mul_assoc,smul_mul_assoc,map_nsmul,
      nsmul_eq_mul]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hn').mpr
  apply mul_left_cancel₀ hn'
  linarith only [e]

theorem p4Q2PZ37BDM_quad (F : ℝ[X] →ₗ[ℝ] ℝ) (w : ℝ[X])
    (pos : ∀ p, 0 ≤ F (w*p^2)) (u v : ℝ[X]) :
    F (w*(u+v)^2) ≤ 2*F (w*u^2) + 2*F (w*v^2) := by
  have e : w*(u+v)^2 + w*(u-v)^2 = (w*u^2 + w*u^2) + (w*v^2 + w*v^2) := by ring
  have h := congrArg F e
  simp only [map_add] at h
  linarith only [h,pos (u-v)]

theorem p4Q2PZ37BDM_scale (F : ℝ[X] →ₗ[ℝ] ℝ) (w u : ℝ[X]) (s : ℝ) :
    F (w*(Polynomial.C s * u)^2) = s^2 * F (w*u^2) := by
  rw [show w*(Polynomial.C s * u)^2 = s^2 • (w*u^2) by rw [Polynomial.smul_eq_C_mul,map_pow]; ring,
    map_smul,smul_eq_mul]

theorem p4Q2PZ37BDM_error (F : ℝ[X] →ₗ[ℝ] ℝ)
    (pos : ∀ n k p, 0 ≤ F (Bw n k*p^2)) (p : ℝ[X]) :
    ∃ M : ℝ, ∀ n : ℕ, 0 < n →
      (∑ k ∈ Finset.range (n+1), F (Bw n k * (DeltaP p (GridPt n k))^2)) ≤ M/n := by
  let D := fun (u : ℝ[X]) (n k : ℕ) => F (Bw n k * (DeltaP u (GridPt n k))^2)
  let Good := fun u => ∃ M : ℝ, ∀ n : ℕ, 0 < n → (∑ k ∈ Finset.range (n+1), D u n k) ≤ M/n
  have add (u v : ℝ[X]) (hu : Good u) (hv : Good v) : Good (u+v) := by
    obtain ⟨a,ha⟩ := hu
    obtain ⟨b,hb⟩ := hv
    refine ⟨2*a+2*b,fun n hn => ?_⟩
    have e (k : ℕ) : D (u+v) n k ≤ 2*D u n k + 2*D v n k := by
      have he : DeltaP (u+v) (GridPt n k) = DeltaP u (GridPt n k) + DeltaP v (GridPt n k) := by
        dsimp only
        rw [Polynomial.eval_add,map_add]
        abel
      unfold D
      rw [he]
      exact p4Q2PZ37BDM_quad F _ (pos n k) _ _
    refine (Finset.sum_le_sum (s := Finset.range (n+1)) (fun k _ => e k)).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,add_div,mul_div_assoc,mul_div_assoc]
    linarith only [ha n hn,hb n hn]
  have mulX (u : ℝ[X]) (hu : Good u) : Good (u*X) := by
    obtain ⟨a,ha⟩ := hu
    refine ⟨2*a+2*F (X*(1-X)*u^2),fun n hn => ?_⟩
    have e (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        D (u*X) n k ≤ 2*D u n k + 2*F (Bw n k * ((X - Polynomial.C (GridPt n k))*u)^2) := by
      let s := GridPt n k
      have hs : s ∈ UnitSeg := p4Q2PZ37BDM_grid n k hn hk
      have h2 : s^2 ≤ 1 := by nlinarith [hs.1,hs.2]
      have he : DeltaP (u*X) s = Polynomial.C s * DeltaP u s + (X-Polynomial.C s)*u := by
        dsimp only
        rw [Polynomial.eval_mul,Polynomial.eval_X,map_mul]
        ring
      change F (Bw n k * (DeltaP (u*X) s)^2) ≤ _
      rw [he]
      refine (p4Q2PZ37BDM_quad F _ (pos n k) _ _).trans ?_
      rw [p4Q2PZ37BDM_scale]
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pos n k _) h2)
        (by norm_num : (0:ℝ) ≤ 2)) le_rfl
    refine (Finset.sum_le_sum e).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,p4Q2PZ37BDM_variance F u n hn,
      add_div,mul_div_assoc,mul_div_assoc]
    linarith only [ha n hn]
  change Good p
  refine Polynomial.induction_on p ?_ add ?_
  · intro a
    refine ⟨0,fun n _ => ?_⟩
    simp [D]
  · intro n a ih
    rw [pow_succ,← mul_assoc]
    exact mulX _ ih

theorem p4Q2PZ37BDM_control (F : ℝ[X] →ₗ[ℝ] ℝ) (pos : ∀ n k p, 0 ≤ F (Bw n k*p^2))
    (p : ℝ[X]) (C₀ : ℝ) (h : ∀ t ∈ UnitSeg, |p.eval t| ≤ C₀) :
    F (p^2) ≤ 2*C₀^2*F 1 := by
  obtain ⟨M,hm⟩ := p4Q2PZ37BDM_error F pos p
  have e (n : ℕ) (hn : 0 < n) : F (p^2) ≤ 2*(M/n) + 2*C₀^2*F 1 := by
    have est (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
        F (Bw n k * p^2) ≤ 2*F (Bw n k * (DeltaP p (GridPt n k))^2) + 2*C₀^2*F (Bw n k) := by
      let s := GridPt n k
      have hu := h s (p4Q2PZ37BDM_grid n k hn hk)
      have sq := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [sq_abs] at sq
      have hi := p4Q2PZ37BDM_quad F _ (pos n k) (DeltaP p s) (Polynomial.C (p.eval s)*1)
      rw [p4Q2PZ37BDM_scale,mul_one,one_pow,mul_one] at hi
      have ew : DeltaP p s + Polynomial.C (p.eval s) = p := sub_add_cancel _ _
      rw [ew] at hi
      have hw : 0 ≤ F (Bw n k) := by simpa using pos n k 1
      refine hi.trans (add_le_add le_rfl ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sq hw) (by norm_num)
    have full := Finset.sum_le_sum est
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← map_sum,
      ← Finset.sum_mul,bernsteinPolynomial.sum,one_mul] at full
    have one : (∑ k ∈ Finset.range (n+1), F (Bw n k)) = F 1 := by
      rw [← map_sum,bernsteinPolynomial.sum]
    rw [one] at full
    exact full.trans (add_le_add (mul_le_mul_of_nonneg_left (hm n hn) (by norm_num)) le_rfl)
  have lim : Tendsto (fun n : ℕ => 2*(M/(n:ℝ)) + 2*C₀^2*F 1) atTop (𝓝 (2*C₀^2*F 1)) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h0 := (tendsto_const_nhds (x := M)).div_atTop ht
    simpa only [mul_zero,zero_add] using (h0.const_mul (2:ℝ)).add_const (2*C₀^2*F 1)
  exact ge_of_tendsto lim (eventually_atTop.2 ⟨1,fun n hn => e n hn⟩)

theorem p4Q2PZ37BDM_sym {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T)
    (p : ℝ[X]) (x y : E) : ⟪(aeval T p) x,y⟫_ℝ = ⟪x,(aeval T p) y⟫_ℝ := by
  have st (u v : E) : ⟪T u,v⟫_ℝ = ⟪u,T v⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_left T v u
    rwa [ad] at h
  induction p using Polynomial.induction_on generalizing x y with
  | C a =>
    rw [aeval_C,Algebra.algebraMap_eq_smul_one]
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
      real_inner_smul_left,real_inner_smul_right]
  | add p q hp hq =>
    rw [map_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
      inner_add_left,inner_add_right,hp,hq]
  | monomial n a ih =>
    let u := Polynomial.C a * X^n
    have he : Polynomial.C a * X^(n+1) = u * X := by rw [pow_succ,← mul_assoc]
    calc
      _ = ⟪aeval T u (T x),y⟫_ℝ := by rw [he,map_mul,aeval_X,ContinuousLinearMap.mul_apply]
      _ = ⟪x,T (aeval T u y)⟫_ℝ := (ih _ _).trans (st _ _)
      _ = _ := by rw [he,mul_comm u X,map_mul (aeval T) X u,aeval_X,ContinuousLinearMap.mul_apply]

theorem p4Q2PZ37BDM_positive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T)
    (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) (m n : ℕ) (x : E) :
    0 ≤ ⟪x,aeval T (X^m * (1-X)^n : ℝ[X]) x⟫_ℝ := by
  have base : ∀ i j : ℕ, i ≤ 1 → j ≤ 1 → ∀ y : E,
      0 ≤ ⟪y,aeval T (X^i * (1-X)^j : ℝ[X]) y⟫_ℝ := by
    intro i j hi hj y
    have h := step y
    rw [norm_sub_sq_real] at h
    have st := ContinuousLinearMap.adjoint_inner_left T (T y) y
    rw [ad,real_inner_self_eq_norm_sq] at st
    interval_cases i <;> interval_cases j <;>
      simp only [pow_zero,pow_one,one_mul,mul_one,map_mul,map_sub,map_one,aeval_X,
        ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.sub_apply,
        map_sub,inner_sub_right,real_inner_self_eq_norm_sq] <;>
      nlinarith [norm_sub_sq_real y (T y),sq_nonneg ‖y - T y‖,sq_nonneg ‖T y‖]
  have split (k : ℕ) : ∃ a i : ℕ, i ≤ 1 ∧ k = a+a+i := by
    exact ⟨k/2,k%2,by omega,by omega⟩
  obtain ⟨a,i,hi,rfl⟩ := split m
  obtain ⟨b,j,hj,rfl⟩ := split n
  let u : ℝ[X] := X^a * (1-X)^b
  let v : ℝ[X] := X^i * (1-X)^j
  rw [show (X^(a+a+i)*(1-X)^(b+b+j) : ℝ[X]) = u*(v*u) by
    dsimp only [u,v]; simp only [pow_add]; ring,
    map_mul (aeval T) u (v*u),map_mul (aeval T) v u,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← p4Q2PZ37BDM_sym T ad u]
  exact base i j hi hj _

theorem p4Q2PZ37BDM_moment {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T)
    (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) (x : E) :
    ∃ F : ℝ[X] →ₗ[ℝ] ℝ, F 1 = ‖x‖^2 ∧
      (∀ p, F (p^2) = ‖aeval T p x‖^2) ∧ ∀ n k p, 0 ≤ F (Bw n k*p^2) := by
  let F : ℝ[X] →ₗ[ℝ] ℝ := {
    toFun := fun p => ⟪x,aeval T p x⟫_ℝ
    map_add' := by intro p q; rw [map_add,ContinuousLinearMap.add_apply,inner_add_right]
    map_smul' := by
      intro r p
      rw [map_smul,ContinuousLinearMap.smul_apply,real_inner_smul_right,RingHom.id_apply,smul_eq_mul] }
  refine ⟨F,?_,?_,?_⟩
  · change ⟪x,aeval T (1 : ℝ[X]) x⟫_ℝ = _
    rw [map_one,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq]
  · intro p
    change ⟪x,aeval T (p^2) x⟫_ℝ = _
    rw [pow_two,map_mul,ContinuousLinearMap.mul_apply,← p4Q2PZ37BDM_sym T ad,
      real_inner_self_eq_norm_sq]
  · intro n k p
    let v : ℝ[X] := X^k * (1-X)^(n-k)
    have e : Bw n k*p^2 = (n.choose k : ℝ) • (p*(v*p)) := by
      rw [Polynomial.smul_eq_C_mul,map_natCast]
      dsimp only [bernsteinPolynomial,v]
      ring
    rw [e,map_smul,smul_eq_mul]
    apply mul_nonneg (by positivity)
    change 0 ≤ ⟪x,aeval T (p*(v*p)) x⟫_ℝ
    rw [map_mul,map_mul,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← p4Q2PZ37BDM_sym T ad p]
    exact p4Q2PZ37BDM_positive T ad step _ _ _

theorem p4Q2PZ37BDM_norm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T)
    (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) (p : ℝ[X]) :
    ‖aeval T p‖ ≤ 2 * ‖p.toContinuousMapOn UnitSeg‖ := by
  let C₀ := ‖p.toContinuousMapOn UnitSeg‖
  have hc : 0 ≤ C₀ := norm_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hc)
  intro x
  obtain ⟨F,h1,h2,hp⟩ := p4Q2PZ37BDM_moment T ad step x
  have h (t : ℝ) (ht : t ∈ UnitSeg) : |p.eval t| ≤ C₀ := by
    exact (p.toContinuousMapOn UnitSeg).norm_coe_le_norm ⟨t,ht⟩
  have est := p4Q2PZ37BDM_control F hp p C₀ h
  rw [h2,h1] at est
  have b : ‖aeval T p x‖^2 ≤ (2*C₀*‖x‖)^2 := by
    nlinarith only [est,sq_nonneg (C₀*‖x‖)]
  exact le_of_sq_le_sq b (by positivity)

theorem p4Q2PZ37BDM_calculus {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T)
    (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E), ‖Φ‖ ≤ 2 ∧
      (∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p) ∧
      Φ 1 = 1 ∧ Φ (⟨fun t => t.val,continuous_subtype_val⟩ : C(UnitSeg,ℝ)) = T ∧
      (∀ f g, Φ (f*g) = Φ f * Φ g) ∧ (∀ f, (Φ f).adjoint = Φ f) := by
  let J : ℝ[X] →ₗ[ℝ] C(UnitSeg,ℝ) := {
    toFun := fun p => p.toContinuousMapOn UnitSeg
    map_add' := by
      intro p q
      ext t
      exact Polynomial.eval_add
    map_smul' := by
      intro r p
      ext t
      change (r • p).eval t.val = r * p.eval t.val
      rw [Polynomial.smul_eq_C_mul,Polynomial.eval_mul,Polynomial.eval_C] }
  have hd : DenseRange J := by
    intro f
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 f ε he
    refine ⟨J p,⟨p,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    exact hp
  let A : ℝ[X] →ₗ[ℝ] (E →L[ℝ] E) := (aeval T).toLinearMap
  have b (p : ℝ[X]) : ‖A p‖ ≤ 2 * ‖J p‖ := p4Q2PZ37BDM_norm T ad step p
  let Φ := A.extendOfNorm J
  have eq (p : ℝ[X]) : Φ (J p) = aeval T p :=
    LinearMap.extendOfNorm_eq (f := A) hd ⟨2,b⟩ p
  refine ⟨Φ,LinearMap.opNorm_extendOfNorm_le hd (by norm_num : (0:ℝ) ≤ 2) b,eq,?_,?_,?_,?_⟩
  · have e : J 1 = 1 := by ext t; exact Polynomial.eval_one
    rw [← e,eq,map_one]
  · have e : J X = (⟨fun t => t.val,continuous_subtype_val⟩ : C(UnitSeg,ℝ)) := by
      ext t
      exact Polynomial.eval_X
    rw [← e,eq,aeval_X]
  · intro f g
    have aux (p : ℝ[X]) : Φ (J p*g) = Φ (J p)*Φ g := by
      have cl : IsClosed {y | Φ (J p*y) = Φ (J p)*Φ y} := isClosed_eq (by fun_prop) (by fun_prop)
      refine closure_minimal ?_ cl (hd g)
      rintro _ ⟨q,rfl⟩
      change Φ (J p*J q) = Φ (J p)*Φ (J q)
      have e : J (p*q) = J p*J q := by ext t; exact Polynomial.eval_mul
      rw [← e,eq,eq,eq,map_mul]
    have cl : IsClosed {y | Φ (y*g) = Φ y*Φ g} := isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ cl (hd f)
    rintro _ ⟨p,rfl⟩
    exact aux p
  · intro f
    apply p4Q2PZ37BCS_adjoint
    intro x y
    have cl : IsClosed {g | ⟪Φ g x,y⟫_ℝ = ⟪x,Φ g y⟫_ℝ} := isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ cl (hd f)
    rintro _ ⟨p,rfl⟩
    change ⟪Φ (J p) x,y⟫_ℝ = ⟪x,Φ (J p) y⟫_ℝ
    rw [eq]
    exact p4Q2PZ37BDM_sym T ad p x y

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_grid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_quad
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_control
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_sym
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDM_calculus
