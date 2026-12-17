import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeCenteredResolventV5_PZ37BCJ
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
local notation "Single" => p4Q2PZ37AYY_single
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bckProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball


local notation "Obs" => C(Cfg, ℝ)

local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "T2" => p4Q2PZ37BAA_semigroup
local notation "Embed" => p4Q2PZ37BAY_inclusion
local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "Pair" => (fun (b : ℝ) (t : NNReal) (S : Finset IE) (A : Cfg) (f g : Obs) =>
  ⟪I2[Single b S A] g, T2 b S A (t : ℝ) (I2[Single b S A] f)⟫_ℝ)

local notation "Hil[" μ "]" => (Lp ℝ (2 : ℝ≥0∞) μ)

local notation "NN" => p4Q2PZ37BAA_nonnegative

local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local notation "Tilt" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) (a : ℝ) (X : Cfg) =>
  1 + (f X - (∫ Y, f Y ∂μ))/(2*a))
local notation "Cost" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) (a : ℝ) =>
  ∫ X, Psi (Tilt μ f a X) ∂μ)
local notation "Amp" => (fun (J F : Finset IE) (a b h : ℝ) =>
  2*a*b*((1 + 4*(Finset.card F : ℝ))*Real.sqrt (2*h) + (Finset.card J : ℝ)/9))


local notation "RG(" T "," x "," y ")" =>
  (Tendsto (fun h : ℝ => h⁻¹ • (T (Real.toNNReal h) x - x)) (𝓝[>] (0 : ℝ)) (𝓝 y))

local notation "DT(" n ")" => ((1/2 : ℝ) ^ (n : ℕ))
local notation "Q(" T "," x "," n ")" =>
  (DT(n)⁻¹ * ⟪x,x - T (Real.toNNReal DT(n)) x⟫_ℝ)
local notation "En(" T "," x ")" => (⨆ n : ℕ, Q(T,x,n))

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem p4Q2PZ37BCK_steps (T : NNReal → E →L[ℝ] E)
    (hn : ∀ t, ‖T t‖ ≤ 1) (ha : ∀ s t, T (s+t) = T s * T t)
    (hs : ∀ t, (T t).adjoint = T t) (x : E) :
    (∀ n : ℕ, 0 ≤ Q(T,x,n)) ∧ Monotone (fun n : ℕ => Q(T,x,n)) := by
  constructor
  · intro n
    apply mul_nonneg (by positivity)
    have h := p4Q2PZ37BCH_energy x (T (Real.toNNReal DT(n)) x) 1
      (((T _).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hn _) (norm_nonneg x)))
    simpa using h
  apply monotone_nat_of_le_succ
  intro n
  let t := Real.toNNReal DT(n+1)
  have ht : Real.toNNReal DT(n) = t+t := by
    apply NNReal.eq
    unfold t
    rw [NNReal.coe_add,Real.coe_toNNReal _ (by positivity),Real.coe_toNNReal _ (by positivity),pow_succ]
    ring
  have h : ⟪T t x,T t x⟫_ℝ = ⟪x,T t (T t x)⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hs]
  have k : ⟪x,x - T t (T t x)⟫_ℝ ≤ 2 * ⟪x,x - T t x⟫_ℝ := by
    have u : 0 ≤ ⟪x - T t x,x - T t x⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; positivity
    simp only [inner_sub_left,inner_sub_right,h,real_inner_comm (T t x) x] at u ⊢
    linarith
  change DT(n)⁻¹ * ⟪x,x - T (Real.toNNReal DT(n)) x⟫_ℝ ≤ DT(n+1)⁻¹ * ⟪x,x - T t x⟫_ℝ
  rw [ht,ha,ContinuousLinearMap.mul_apply,show DT(n+1)⁻¹ = DT(n)⁻¹ * 2 by
    rw [pow_succ,mul_inv_rev]; ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left k (by positivity)

omit [CompleteSpace E] in
theorem p4Q2PZ37BCK_closed (T : NNReal → E →L[ℝ] E)
    (h : ∀ x : E, (∀ n : ℕ, 0 ≤ Q(T,x,n)) ∧ Monotone (fun n : ℕ => Q(T,x,n))) :
    ∃ V : Submodule ℝ E, (∀ x, x ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧
      (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧
      (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧
      (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧
      ∀ b : ℝ, IsClosed {x : E | x ∈ V ∧ En(T,x) ≤ b} := by
  have sm (a : ℝ) (x : E) (n : ℕ) : Q(T,a • x,n) = a^2 * Q(T,x,n) := by
    simp only [map_smul,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    ring
  have par (x y : E) (n : ℕ) : Q(T,x+y,n) + Q(T,x-y,n) = 2*Q(T,x,n) + 2*Q(T,y,n) := by
    simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
    ring
  let V : Submodule ℝ E := {
    carrier := {x | BddAbove (Set.range fun n : ℕ => Q(T,x,n))}
    zero_mem' := by exact ⟨0,by rintro _ ⟨n,rfl⟩; simp⟩
    add_mem' := by
      rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      refine ⟨2*a+2*b,?_⟩
      rintro _ ⟨n,rfl⟩
      linarith only [par x y n,(h (x-y)).1 n,show Q(T,x,n) ≤ a from ha ⟨n,rfl⟩,
        show Q(T,y,n) ≤ b from hb ⟨n,rfl⟩]
    smul_mem' := by
      rintro a x ⟨b,hb⟩
      refine ⟨a^2*b,?_⟩
      rintro _ ⟨n,rfl⟩
      change Q(T,a • x,n) ≤ a^2*b
      rw [sm]
      exact mul_le_mul_of_nonneg_left (hb ⟨n,rfl⟩) (sq_nonneg a) }
  have lim (x : E) (hx : x ∈ V) : Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x)) :=
    tendsto_atTop_ciSup (h x).2 hx
  refine ⟨V,fun _ => Iff.rfl,fun x hx => ⟨ge_of_tendsto (lim x hx) (Eventually.of_forall (h x).1),lim x hx⟩,?_,?_,?_⟩
  · intro x hx a
    exact tendsto_nhds_unique (lim _ (V.smul_mem a hx))
      (((lim x hx).const_mul (a^2)).congr (fun n => (sm a x n).symm))
  · intro x hx y hy
    exact tendsto_nhds_unique ((lim _ (V.add_mem hx hy)).add (lim _ (V.sub_mem hx hy)))
      ((((lim x hx).const_mul 2).add ((lim y hy).const_mul 2)).congr
        (fun n => (par x y n).symm))
  intro b
  have eq : {x : E | x ∈ V ∧ En(T,x) ≤ b} = ⋂ n : ℕ, {x : E | Q(T,x,n) ≤ b} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · rintro ⟨hx,hb⟩ n
      exact (le_ciSup (f := fun k : ℕ => Q(T,x,k)) hx n).trans hb
    intro k
    exact ⟨⟨b,by rintro _ ⟨n,rfl⟩; exact k n⟩,ciSup_le k⟩
  rw [eq]
  exact isClosed_iInter fun n => isClosed_le (by fun_prop) continuous_const

omit [CompleteSpace E] in
theorem p4Q2PZ37BCK_generator (T : NNReal → E →L[ℝ] E)
    (x y : E) (hg : RG(T,x,y)) (hm : Monotone (fun n : ℕ => Q(T,x,n))) :
    BddAbove (Set.range fun n : ℕ => Q(T,x,n)) ∧ En(T,x) = ⟪x,-y⟫_ℝ := by
  have ht : Tendsto (fun n : ℕ => DT(n)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => show 0 < DT(n) by positivity⟩
  have hr : Tendsto (fun r : ℝ => ⟪x,-(r⁻¹ • (T r.toNNReal x - x))⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪x,-y⟫_ℝ) := tendsto_const_nhds.inner hg.neg
  have k : Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 ⟪x,-y⟫_ℝ) := by
    simpa only [Function.comp_def,← smul_neg,neg_sub,real_inner_smul_right] using hr.comp ht
  exact ⟨k.bddAbove_range,tendsto_nhds_unique (tendsto_atTop_ciSup hm k.bddAbove_range) k⟩

theorem p4Q2PZ37BCK_shift (T : NNReal → E →L[ℝ] E)
    (hs : ∀ t, (T t).adjoint = T t) (e : E) (ho : ∀ t, T t e = e)
    (x : E) (a : ℝ) (n : ℕ) : Q(T,x - a • e,n) = Q(T,x,n) := by
  have k (t : NNReal) : ⟪e,T t x⟫_ℝ = ⟪e,x⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,hs,ho]
  rw [map_sub,map_smul,ho,show x - a • e - (T (Real.toNNReal DT(n)) x - a • e) = x - T (Real.toNNReal DT(n)) x by abel,inner_sub_left,real_inner_smul_left,
    inner_sub_right e,k]
  ring

end

theorem p4Q2PZ37BCK_markov (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]) (hs : ∀ t, (T t).adjoint = T t)
    (ho : ∀ t, T t (I2[μ] 1) = I2[μ] 1) (hp : ∀ t x, NN μ x → NN μ (T t x))
    (h : ∀ x : Hil[μ], ∀ n : ℕ, 0 ≤ Q(T,x,n)) (x : Hil[μ]) (n : ℕ) :
    Q(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x),n) ≤ Q(T,x,n) := by
  let t := Real.toNNReal DT(n)
  have pos (y : Hil[μ]) : Q(T,Lp.posPart y,n) ≤ Q(T,y,n) := by
    let p := Lp.posPart y
    let m := p-y
    have mp : NN μ m := by
      filter_upwards [Lp.coeFn_sub p y,Lp.coeFn_posPart y] with X h1 h2
      change 0 ≤ (p-y) X
      rw [h1]
      apply sub_nonneg.mpr
      change p X = max (y X) 0 at h2
      rw [h2]
      exact le_max_left _ _
    have ort : ⟪m,p⟫_ℝ = 0 := by
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [Lp.coeFn_sub p y,Lp.coeFn_posPart y] with X h1 h2
      change p X * (p-y) X = 0
      change p X = max (y X) 0 at h2
      rw [h1]
      change p X * (p X - y X) = 0
      rw [h2]
      rcases le_total (y X) 0 with k|k
      · rw [max_eq_right k,zero_mul]
      · rw [max_eq_left k,sub_self,mul_zero]
    have cross : 0 ≤ ⟪m,T t p⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_nonneg_of_ae
      filter_upwards [mp,hp t p (p4Q2PZ37BAA_posPart_nonnegative μ y)] with X a b
      exact mul_nonneg b a
    have sym : ⟪p,T t m⟫_ℝ = ⟪m,T t p⟫_ℝ := by
      rw [real_inner_comm,← ContinuousLinearMap.adjoint_inner_right,hs]
    have k : Q(T,p,n) ≤ Q(T,p-m,n) := by
      have hm := h m n
      change 0 ≤ DT(n)⁻¹ * ⟪m,m - T t m⟫_ℝ at hm
      change DT(n)⁻¹ * ⟪p,p - T t p⟫_ℝ ≤ DT(n)⁻¹ * ⟪p-m,p-m - T t (p-m)⟫_ℝ
      simp only [map_sub,inner_sub_left,inner_sub_right,sym,ort,show ⟪p,m⟫_ℝ = 0 by rw [real_inner_comm,ort]] at hm ⊢
      linarith only [hm,mul_nonneg (show 0 ≤ DT(n)⁻¹ by positivity) cross]
    rwa [show p-m = y by unfold m; abel] at k
  have flip (y : Hil[μ]) : Q(T,I2[μ] 1 - y,n) = Q(T,y,n) := by
    have k := p4Q2PZ37BCK_shift T hs (I2[μ] 1) ho y 1 n
    rw [one_smul] at k
    rw [← k,show I2[μ] 1 - y = -(y - I2[μ] 1) by abel,map_neg]
    simp only [inner_sub_right,inner_neg_left,inner_neg_right,neg_neg]
    ring
  rw [flip]
  exact (pos _).trans ((flip _).le.trans (pos x))

theorem p4Q2PZ37BCK_poincare {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : NNReal → E →L[ℝ] E) (x : E) (c : ℝ)
    (he : ∀ t : NNReal, (1 - Real.exp (-c*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x - T t x⟫_ℝ)
    (b : ℝ) (hu : ∀ n : ℕ, Q(T,x,n) ≤ b) : c*‖x‖^2 ≤ b := by
  have hd : HasDerivAt (fun r : ℝ => Real.exp (-c*r)) (-c) 0 := by
    simpa only [mul_zero,Real.exp_zero,one_mul] using (Real.hasDerivAt_exp (-c*0)).comp (0 : ℝ) (hasDerivAt_const_mul (-c))
  have hl : Tendsto (fun r : ℝ => -(r⁻¹ * (Real.exp (-c*r) - 1)) * ‖x‖^2)
      (𝓝[>] (0 : ℝ)) (𝓝 (c*‖x‖^2)) := by
    simpa only [zero_add,mul_zero,Real.exp_zero,smul_eq_mul,neg_neg] using
      (hd.tendsto_slope_zero_right.neg.mul_const (‖x‖^2))
  have ht : Tendsto (fun n : ℕ => DT(n)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => show 0 < DT(n) by positivity⟩
  apply le_of_tendsto (hl.comp ht)
  refine Eventually.of_forall fun n => ?_
  have k := mul_le_mul_of_nonneg_left (he (Real.toNNReal DT(n))) (show 0 ≤ DT(n)⁻¹ by positivity)
  rw [Real.coe_toNNReal _ (by positivity)] at k
  apply le_trans _ (hu n)
  simp only [Function.comp_apply]
  linarith only [k]

theorem p4Q2PZ37BCK_dirichlet (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧
      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧
      (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧
      (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧ (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧
        ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧ (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧
      (∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) →
        ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J → Cost μ f.val a ≤ Real.log 2 ∧
        |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖))
            (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧
      ∃ V : Submodule ℝ Hil[μ], Dense (V : Set Hil[μ]) ∧
        (∀ x, x ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧
        (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧
        (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧
        (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧
        (∀ b : ℝ, IsClosed {x : Hil[μ] | x ∈ V ∧ En(T,x) ≤ b}) ∧
        (∀ x y : Hil[μ], RG(T,x,y) → x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ) ∧
        (∀ x ∈ V, I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x) ∈ V ∧ En(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x)) ≤ En(T,x)) ∧
        ∀ x ∈ V, (1-72*|beta|)*‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ En(T,x) ∧ ‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(T,x) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    W,_,eq,_,hden,_⟩ := p4Q2PZ37BCJ_resolvent beta hb
  letI : IsProbabilityMeasure μ := hp
  have steps := p4Q2PZ37BCK_steps T hn ha hadj
  obtain ⟨V,hV,hlim,hsm,hpar,hcl⟩ := p4Q2PZ37BCK_closed T steps
  have gen (x y : Hil[μ]) (hg : RG(T,x,y)) : x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ := by
    rw [hV]
    exact p4Q2PZ37BCK_generator T x y hg (steps x).2
  have upper (x : Hil[μ]) (hx : x ∈ V) (n : ℕ) : Q(T,x,n) ≤ En(T,x) :=
    le_ciSup (f := fun k : ℕ => Q(T,x,k)) ((hV x).mp hx) n
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    V,?_,hV,hlim,hsm,hpar,hcl,gen,?_,?_⟩
  · apply hden.mono
    rintro x ⟨y,hy⟩
    exact (gen x y ((eq x y).mp hy)).1
  · intro x hx
    have k := fun n => (p4Q2PZ37BCK_markov μ T hadj ho hpos (fun y => (steps y).1) x n).trans (upper x hx n)
    rw [hV]
    exact ⟨⟨En(T,x),by rintro _ ⟨n,rfl⟩; exact k n⟩,ciSup_le k⟩
  intro x hx
  have unit : ⟪I2[μ] (1 : Obs),I2[μ] (1 : Obs)⟫_ℝ = 1 := by
    rw [p4Q2PZ37BCF_mean,integral_congr_ae (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞))
      (μ := μ) (𝕜 := ℝ) (1 : Obs))]
    simp
  let z := x - (∫ X, x X ∂μ) • I2[μ] 1
  have hz0 : (∫ X, z X ∂μ) = 0 := by
    rw [← p4Q2PZ37BCF_mean]
    unfold z
    rw [inner_sub_right,real_inner_smul_right,unit,p4Q2PZ37BCF_mean,mul_one,sub_self]
  have k := p4Q2PZ37BCK_poincare T z (1-72*|beta|) (fun t => (he t z hz0).2.2)
    En(T,x) (fun n => (p4Q2PZ37BCK_shift T hadj _ ho x (∫ X, x X ∂μ) n).le.trans (upper x hx n))
  refine ⟨k,?_⟩
  change ‖z‖^2 ≤ (96/95)*En(T,x)
  linarith only [k,mul_le_mul_of_nonneg_right (p4Q2PZ37BCG_rate beta hb 0).1 (sq_nonneg ‖z‖)]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCK_steps
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCK_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCK_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCK_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCK_markov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCK_poincare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCK_dirichlet
