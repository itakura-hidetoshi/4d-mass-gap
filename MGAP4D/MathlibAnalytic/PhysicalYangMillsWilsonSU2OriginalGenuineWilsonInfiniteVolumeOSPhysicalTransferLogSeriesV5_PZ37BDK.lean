import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSFourLinkStrictExcitationV5_PZ37BDJ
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

theorem p4Q2PZ37BDK_space {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (P : E →L[ℝ] E) (cl : closure LogDomain(P) = (P.kerᗮ : Set E))
    (ex : ∃ x : E, x ≠ 0 ∧ x ∈ LogDomain(P)) :
    Nontrivial P.kerᗮ := by
  obtain ⟨x,hx,hm⟩ := ex
  have h : x ∈ closure LogDomain(P) := subset_closure hm
  rw [cl] at h
  exact ⟨⟨⟨x,h⟩,0,fun e => hx (congrArg Subtype.val e)⟩⟩

theorem p4Q2PZ37BDK_restrict {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (P : E →L[ℝ] E) (ad : P.adjoint = P) (pos : P.IsPositive)
    (T : P.kerᗮ →L[ℝ] P.kerᗮ) (act : ∀ x : P.kerᗮ, (T x).val = P x.val) :
    T.adjoint = T ∧ T.IsPositive ∧ ‖T‖ ≤ ‖P‖ := by
  have sym (x y : P.kerᗮ) : ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ := by
    change ⟪(T x).val,y.val⟫_ℝ = ⟪x.val,(T y).val⟫_ℝ
    rw [act,act]
    have h := ContinuousLinearMap.adjoint_inner_left P y.val x.val
    rwa [ad] at h
  refine ⟨p4Q2PZ37BCS_adjoint T sym,(ContinuousLinearMap.isPositive_iff T).mpr ⟨sym,?_⟩,?_⟩
  · intro x
    change 0 ≤ ⟪(T x).val,x.val⟫_ℝ
    rw [act]
    exact ((ContinuousLinearMap.isPositive_iff P).mp pos).2 x.val
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖(T x).val‖ ≤ ‖P‖ * ‖x.val‖
    rw [act]
    exact P.le_opNorm _

theorem p4Q2PZ37BDK_dense {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (T : E →L[ℝ] E) (ad : T.adjoint = T) (inj : Function.Injective T) :
    T.ker = ⊥ ∧ DenseRange T := by
  have hk : T.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    rw [Submodule.mem_bot]
    exact (inj (show T x = T 0 from (show T x = 0 from hx).trans (map_zero T).symm))
  have h := (p4Q2PZ37BDH_split T ad).2.1
  rw [hk,Submodule.bot_orthogonal_eq_top] at h
  refine ⟨hk,?_⟩
  intro x
  change x ∈ T.range.topologicalClosure
  rw [← h]
  trivial

theorem p4Q2PZ37BDK_spectrum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E]
    (T : E →L[ℝ] E) (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) (t : ℝ) (ht : t ∈ spectrum ℝ T) :
    0 ≤ t ∧ t ≤ ‖T‖ := by
  have h : ‖1-T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    change ‖x - T x‖ ≤ ‖x‖
    nlinarith [step x,sq_nonneg ‖T x‖,norm_nonneg x]
  have he : 1-t ∈ spectrum ℝ (1-T) := by
    rw [spectrum.mem_iff,map_sub,map_one,show (1 : E →L[ℝ] E) - algebraMap ℝ (E →L[ℝ] E) t - (1-T) =
      -(algebraMap ℝ (E →L[ℝ] E) t - T) by abel,IsUnit.neg_iff]
    exact ht
  have hn : |1-t| ≤ 1 := (spectrum.norm_le_norm_of_mem he).trans h
  have hu : |t| ≤ ‖T‖ := spectrum.norm_le_norm_of_mem ht
  exact ⟨by linarith [le_abs_self (1-t)],(le_abs_self t).trans hu⟩

theorem p4Q2PZ37BDK_series {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (T : E →L[ℝ] E) (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) (x : E) : T x ∈ LogDomain(T) := by
  refine p4Q2PZ37BDH_weight (fun n : ℕ => ((1-T)^n) (T x)) ?_
  simp only [p4Q2PZ37BDH_orbit]
  exact p4Q2PZ37BDH_dissipation T step x

set_option quotPrecheck false
local notation "Terms(" T "," x ")" =>
  (let R := 1-T; fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • ((R^(n+1)) x))
set_option quotPrecheck true

theorem p4Q2PZ37BDK_linear {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (T : E →L[ℝ] E) (step : ∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) (dr : DenseRange T) :
    ∃ (D : Submodule ℝ E) (L : D →ₗ[ℝ] E), (D : Set E) = LogDomain(T) ∧
      Dense (D : Set E) ∧ ∀ x : D, L x = (1/2 : ℝ) • ∑' n, Terms(T,x.val) n := by
  let F := fun x : E => Terms(T,x)
  have add (x y : E) : F (x+y) = fun n => F x n + F y n := by
    funext n
    simp only [F,map_add,smul_add]
  have sm (a : ℝ) (x : E) : F (a • x) = fun n => a • F x n := by
    funext n
    simp only [F,map_smul]
    exact smul_comm _ _ _
  let D : Submodule ℝ E := {
    carrier := {x | Summable (F x)}
    zero_mem' := by
      change Summable (F 0)
      have hz : F 0 = fun _ => (0 : E) := by
        funext n
        simp only [F,map_zero,smul_zero]
      rw [hz]
      exact summable_zero
    add_mem' := by
      intro x y hx hy
      change Summable (F (x+y))
      rw [add]
      exact Summable.add (show Summable (F x) from hx) hy
    smul_mem' := by
      intro a x hx
      change Summable (F (a • x))
      rw [sm]
      exact (show Summable (F x) from hx).const_smul a }
  have hs (x : D) : Summable (F x.val) := x.property
  let L : D →ₗ[ℝ] E := {
    toFun := fun x => (1/2 : ℝ) • ∑' n, F x.val n
    map_add' := by
      intro x y
      rw [Submodule.coe_add,add,(hs x).tsum_add (hs y),smul_add]
    map_smul' := by
      intro a x
      change (1/2 : ℝ) • (∑' n, F (a • x.val) n) = a • ((1/2 : ℝ) • ∑' n, F x.val n)
      rw [sm,((hs x).hasSum.const_smul a).tsum_eq,smul_comm] }
  refine ⟨D,L,rfl,(show Dense (Set.range T) from dr).mono ?_,fun _ => rfl⟩
  rintro _ ⟨x,rfl⟩
  exact p4Q2PZ37BDK_series T step x

theorem p4Q2PZ37BDK_symmetry {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (T : E →L[ℝ] E) (ad : T.adjoint = T) (D : Submodule ℝ E)
    (hd : (D : Set E) = LogDomain(T)) (L : D →ₗ[ℝ] E)
    (hl : ∀ x : D, L x = (1/2 : ℝ) • ∑' n, Terms(T,x.val) n) (x y : D) :
    ⟪L x,y.val⟫_ℝ = ⟪x.val,L y⟫_ℝ := by
  let R : E →L[ℝ] E := 1-T
  have sym (u v : E) : ⟪R u,v⟫_ℝ = ⟪u,R v⟫_ℝ := by
    change ⟪u - T u,v⟫_ℝ = ⟪u,v - T v⟫_ℝ
    have h := ContinuousLinearMap.adjoint_inner_left T v u
    rw [ad] at h
    rw [inner_sub_left,inner_sub_right,h]
  have pw (n : ℕ) (u v : E) : ⟪(R^n) u,v⟫_ℝ = ⟪u,(R^n) v⟫_ℝ := by
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,sym,ih,← ContinuousLinearMap.mul_apply,
        ← pow_succ,pow_succ']
  have hs (u : D) : Summable Terms(T,u.val) := by
    have h : u.val ∈ (D : Set E) := u.property
    rw [hd] at h
    exact h
  have h (u v : D) : (∑' n, ⟪v.val,Terms(T,u.val) n⟫_ℝ) = ⟪v.val,∑' n, Terms(T,u.val) n⟫_ℝ :=
    ((innerSL ℝ v.val).hasSum (hs u).hasSum).tsum_eq
  rw [hl,hl,real_inner_smul_left,real_inner_smul_right,real_inner_comm y.val _,← h x y,← h y x]
  congr 1
  apply tsum_congr
  intro n
  change ⟪y.val,Terms(T,x.val) n⟫_ℝ = ⟪x.val,Terms(T,y.val) n⟫_ℝ
  rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm _ y.val]
  exact congrArg (fun t : ℝ => (((n+1 : ℕ) : ℝ)⁻¹) * t) (pw (n+1) x.val y.val)

theorem p4Q2PZ37BDK_transfer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E]
    (B : E →L[ℝ] E) (ad : B.adjoint = B) (b : ‖B‖ ≤ Real.exp (-(7/23040 : ℝ)))
    [Nontrivial (B^2).kerᗮ] :
    ∃ T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ, (∀ x : (B^2).kerᗮ, (T x).val = (B^2) x.val) ∧
      T.adjoint = T ∧ T.IsPositive ∧ T.ker = ⊥ ∧ Function.Injective T ∧ DenseRange T ∧
      0 < ‖T‖ ∧ ‖T‖ ≤ Real.exp (-(7/11520 : ℝ)) ∧ Real.exp (-(7/11520 : ℝ)) < 1 ∧
      (∀ t ∈ spectrum ℝ T, 0 ≤ t ∧ t ≤ Real.exp (-(7/11520 : ℝ))) ∧
      (∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) := by
  have pa := (p4Q2PZ37BDH_square B ad).1
  obtain ⟨pos,bd,_⟩ := p4Q2PZ37BDG_transfer B ad (7/23040) b
  obtain ⟨T,act,inj⟩ := p4Q2PZ37BDH_faithful (B^2) pa
  obtain ⟨adj,hp,hn⟩ := p4Q2PZ37BDK_restrict (B^2) pa pos T act
  obtain ⟨hk,dr⟩ := p4Q2PZ37BDK_dense T adj inj
  have nz : T ≠ 0 := by
    obtain ⟨x,hx⟩ := exists_ne (0 : (B^2).kerᗮ)
    intro he
    exact hx (inj (by rw [he]; exact rfl))
  have ub : ‖T‖ ≤ Real.exp (-(7/11520 : ℝ)) := hn.trans (bd.trans_eq (congrArg Real.exp (by norm_num)))
  have step (x : (B^2).kerᗮ) : ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    change ‖(T x).val‖ ^ 2 + ‖x.val - (T x).val‖ ^ 2 ≤ ‖x.val‖ ^ 2
    rw [act]
    exact p4Q2PZ37BDH_step B ad (b.trans (Real.exp_le_one_iff.mpr (by norm_num))) x.val
  have hnz : 0 < ‖T‖ := by
    by_contra hnon
    have he : ‖T‖ ≤ 0 := le_of_not_gt hnon
    apply nz
    apply ContinuousLinearMap.ext
    intro x
    have e : ‖T x‖ ≤ 0 := (T.le_opNorm x).trans (mul_nonpos_of_nonpos_of_nonneg he (norm_nonneg x))
    exact norm_eq_zero.mp (le_antisymm e (norm_nonneg _))
  refine ⟨T,act,adj,hp,hk,inj,dr,hnz,ub,Real.exp_lt_one_iff.mpr (by norm_num),?_,step⟩
  intro t ht
  have h := p4Q2PZ37BDK_spectrum T step t ht
  exact ⟨h.1,h.2.trans ub⟩

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37BDK_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      Law beta μ ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
      DenseRange j ∧ A.adjoint = A ∧ a.val = 1 ∧ A (j a) = j a ∧
      (∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) ∧ (∀ z : K, (B z).val = A z.val) ∧
      B.adjoint = B ∧ ‖B‖ ≤ Real.exp (-(7/23040 : ℝ)) ∧ (B^2).IsPositive ∧
      (B^2).ker = B.ker ∧ closure LogDomain(B^2) = ((B^2).kerᗮ : Set K) ∧
      0 < Ctwo μ f.val ∧ Nontrivial (B^2).kerᗮ ∧
      ∃ T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ, (∀ x : (B^2).kerᗮ, (T x).val = (B^2) x.val) ∧
      T.adjoint = T ∧ T.IsPositive ∧ T.ker = ⊥ ∧ Function.Injective T ∧ DenseRange T ∧
      0 < ‖T‖ ∧ ‖T‖ ≤ Real.exp (-(7/11520 : ℝ)) ∧ Real.exp (-(7/11520 : ℝ)) < 1 ∧
      (∀ t ∈ spectrum ℝ T, 0 ≤ t ∧ t ≤ Real.exp (-(7/11520 : ℝ))) ∧
      (∀ x, ‖T x‖ ^ 2 + ‖x - T x‖ ^ 2 ≤ ‖x‖ ^ 2) ∧
      ∃ (V : Submodule ℝ (B^2).kerᗮ) (L : V →ₗ[ℝ] (B^2).kerᗮ), (V : Set (B^2).kerᗮ) = LogDomain(T) ∧
      Dense (V : Set (B^2).kerᗮ) ∧ (∀ x : V, L x = (1/2 : ℝ) • ∑' n, Terms(T,x.val) n) ∧
      ∀ x y : V, ⟪L x,y.val⟫_ℝ = ⟪x.val,L y⟫_ℝ := by
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,hk,cl,
    _,_,_,_,_,_,_,strict,_,ex⟩ := p4Q2PZ37BDJ_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : CompleteSpace K := ck
  letI : Nontrivial K := nt
  letI ns := p4Q2PZ37BDK_space (B^2) cl (ex.mpr hn)
  obtain ⟨T,atT,sa,pt,kt,inj,dr,nz,ub,lt,sp,step⟩ := p4Q2PZ37BDK_transfer B ad b
  obtain ⟨V,L,hv,dv,hl⟩ := p4Q2PZ37BDK_linear T step dr
  exact ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,hk,cl,
    strict.mpr hn,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,lt,sp,step,V,L,hv,dv,hl,
    p4Q2PZ37BDK_symmetry T sa V hv L hl⟩

end

end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDK_space
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDK_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDK_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDK_spectrum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDK_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDK_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDK_symmetry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDK_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDK_joint
