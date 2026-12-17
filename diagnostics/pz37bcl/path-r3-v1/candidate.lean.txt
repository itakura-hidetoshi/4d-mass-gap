import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeDirichletFormV5_PZ37BCK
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
local instance bclProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "Phi" => (fun x : ℝ => x * Real.log x)
local notation "Rate(" t ")" => (Real.exp (-(7/20 : ℝ)*(t : ℝ)))
local notation "Hx(" μ "," x "," y ")" =>
  (⟪y,x⟫_ℝ - Phi ⟪I2[μ] 1,x⟫_ℝ)

theorem p4Q2PZ37BCL_tangent (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (v : L μ) (hv : 0 ≤ v) (hp : Integrable (fun X => Psi (v X)) μ)
    (f g : Obs) (he : ∀ X, f X = Real.exp (g X)) (hm : (∫ X, v X ∂μ) = ∫ X, f X ∂μ) :
    (∫ X, v X * g X ∂μ) ≤ Ent μ (fun X => v X) + Phi (∫ X, f X ∂μ) := by
  have hi := L1.integrable_coeFn v
  have hf : Integrable (fun X => f X) μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg : Integrable (fun X => g X) μ := g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvG : Integrable (fun X => v X * g X) μ := by
    apply (hi.abs.mul_const ‖g‖).mono' (hi.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards [] with X
    change ‖v X * g X‖ ≤ |v X| * ‖g‖
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm X) (abs_nonneg _)
  have h : (∫ X, v X * g X ∂μ) ≤ ∫ X, Psi (v X) + f X - 1 ∂μ := by
    apply integral_mono_ae hvG ((hp.add hf).sub (integrable_const _))
    filter_upwards [(Lp.coeFn_nonneg v).mpr hv] with X hx
    change (0 : ℝ) ≤ v X at hx
    change v X * g X ≤ v X * Real.log (v X) - v X + 1 + f X - 1
    rw [he X]
    rcases hx.eq_or_lt with h0|h0
    · rw [← h0]
      linarith [Real.exp_pos (g X)]
    have k := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g X - Real.log (v X))) h0.le
    rw [Real.exp_sub,Real.exp_log h0] at k
    rw [show v X * (Real.exp (g X) / v X) = Real.exp (g X) by rw [← mul_div_assoc,mul_comm (v X),mul_div_cancel_right₀ _ h0.ne']] at k
    linarith
  have hsub : (∫ X, Psi (v X) + f X - 1 ∂μ) = (∫ X, Psi (v X) + f X ∂μ) - ∫ _ : Cfg, (1 : ℝ) ∂μ := integral_sub (hp.add hf) (integrable_const _)
  rw [hsub,integral_add hp hf,integral_const,probReal_univ,one_smul] at h
  rw [p4Q2PZ37BBC_entropy_corrected μ _ hi hp,hm]
  dsimp only
  linarith

theorem p4Q2PZ37BCL_finite (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (S : Finset IE) (hS : S.Nonempty) (A : Cfg) (t : NNReal)
    (f g : Obs) (he : ∀ X, f X = Real.exp (g X)) :
    Pair beta t S A f g ≤ Rate(t) * ((∫ X, f X * g X ∂Single beta S A) -
      Phi (∫ X, f X ∂Single beta S A)) + Phi (∫ X, f X ∂Single beta S A) := by
  let μ := Single beta S A
  let u := Embed μ (I2[μ] f)
  have hf : (fun X => u X) =ᵐ[μ] (fun X => f X) :=
    (p4Q2PZ37BAY_toL1_ae μ (I2[μ] f)).trans
      (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) f)
  have hu : 0 ≤ u := by
    apply (Lp.coeFn_nonneg u).1
    filter_upwards [hf] with X h
    rw [h,he]
    exact (Real.exp_pos _).le
  have hp : Integrable (fun X => Psi (u X)) μ := by
    apply ((p4Q2PZ37BBC_psi_continuous.comp f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).congr
    exact hf.symm.fun_comp Psi
  obtain ⟨hi,hd⟩ := p4Q2PZ37BBC_initial_decay beta S hS hb A u hu hp t
  have k := p4Q2PZ37BCL_tangent μ (T1 beta S A t u)
    (p4Q2PZ37BAZ_semigroupL1_nonnegative beta S A t u hu) hi f g he
    (by rw [p4Q2PZ37BAZ_semigroupL1_mass,integral_congr_ae hf])
  have eq : Ent μ (fun X => u X) = (∫ X, f X * g X ∂μ) - Phi (∫ X, f X ∂μ) := by
    rw [p4Q2PZ37BBC_entropy_congr μ _ _ hf]
    unfold p4Q2PZ37AZY_entropy p4Q2PZ37AZY_phi
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun X => by dsimp; rw [he,Real.log_exp]
  rw [eq] at hd
  rw [p4Q2PZ37BCA_pair]
  exact k.trans (add_le_add hd le_rfl)

theorem p4Q2PZ37BCL_transfer (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ μ = μ)
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (t : NNReal) (f g : D) (he : ∀ X, f.val X = Real.exp (g.val X)) :
    (1 - Rate(t)) * Hx(μ,I2[μ] f.val,I2[μ] g.val) ≤
      ⟪I2[μ] g.val,I2[μ] f.val - T t (I2[μ] f.val)⟫_ℝ := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  let ν := fun n => Single beta (S n) (A n)
  have hm : Tendsto (fun n => Phi (∫ X, f.val X ∂ν n)) atTop (𝓝 (Phi (∫ X, f.val X ∂μ))) :=
    (Real.continuous_mul_log.tendsto _).comp (p4Q2PZ37BCE_static beta hb μ hi f.val S A hs)
  have hg : Tendsto (fun n => ∫ X, f.val X * g.val X ∂ν n) atTop (𝓝 (∫ X, f.val X * g.val X ∂μ)) :=
    p4Q2PZ37BCE_static beta hb μ hi (f.val * g.val) S A hs
  have k : ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ ≤ Rate(t) *
      ((∫ X, f.val X * g.val X ∂μ) - Phi (∫ X, f.val X ∂μ)) + Phi (∫ X, f.val X ∂μ) := by
    apply le_of_tendsto_of_tendsto (ht t f g S A hs) (((hg.sub hm).const_mul Rate(t)).add hm)
    let e := Classical.choice (inferInstance : Nonempty IE)
    filter_upwards [hs {e}] with n h
    exact p4Q2PZ37BCL_finite beta hb (S n) ⟨e,Finset.singleton_subset_iff.mp h⟩ (A n) t f.val g.val he
  have ae (w : Obs) : (fun X => I2[μ] w X) =ᵐ[μ] (fun X => w X) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) w
  have eq : ⟪I2[μ] g.val,I2[μ] f.val⟫_ℝ = ∫ X, f.val X * g.val X ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae f.val,ae g.val] with X h l
    change I2[μ] f.val X * I2[μ] g.val X = _
    rw [h,l]
  rw [inner_sub_right,eq,p4Q2PZ37BCF_mean,integral_congr_ae (ae f.val)]
  linarith only [k]

theorem p4Q2PZ37BCL_inverse :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ a, Real.exp (r a) + r a = a := by
  let F : ℝ → ℝ := fun z => Real.exp z + z
  have h : ∀ a : ℝ, ∃ z, F z = a := by
    intro a
    have h1 : F (min 0 (a-1)) ≤ a := by
      unfold F
      linarith [Real.exp_le_exp.mpr (min_le_left (0 : ℝ) (a-1)),Real.exp_zero,min_le_right (0 : ℝ) (a-1)]
    have h2 : a ≤ F a := by unfold F; linarith [Real.exp_pos a]
    exact (intermediate_value_Icc (show min 0 (a-1) ≤ a by linarith [min_le_right (0 : ℝ) (a-1)])
      (show Continuous F by unfold F; fun_prop).continuousOn ⟨h1,h2⟩).imp fun _ k => k.2
  choose r hr using h
  refine ⟨r,?_,hr⟩
  have step (a b : ℝ) : r a - r b ≤ |a-b| := by
    rcases le_total (r a) (r b) with k|k
    · exact (sub_nonpos.mpr k).trans (abs_nonneg _)
    have ha := hr a
    have hb := hr b
    unfold F at ha hb
    linarith [Real.exp_le_exp.mpr k,le_abs_self (a-b)]
  apply Metric.continuous_iff.mpr
  intro a ε hε
  refine ⟨ε,hε,?_⟩
  intro b hb
  rw [Real.dist_eq] at hb ⊢
  exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [step a b,abs_sub_comm a b],step b a⟩) hb

theorem p4Q2PZ37BCL_dense (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (hd : ∀ f : Obs, f ∈ D ↔ ∃ J : Finset IE, Local J f)
    (de : DenseRange (fun f : D => I2[μ] f.val)) (x y : Hil[μ])
    (he : ∀ᵐ X ∂μ, x X = Real.exp (y X)) :
    ∃ f g : ℕ → D, (∀ n X, (f n).val X = Real.exp ((g n).val X)) ∧
      Tendsto (fun n => I2[μ] (f n).val) atTop (𝓝 x) ∧
      Tendsto (fun n => I2[μ] (g n).val) atTop (𝓝 y) := by
  obtain ⟨r,hc,hr⟩ := p4Q2PZ37BCL_inverse
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (de (x+y))
  choose w hw using (show ∀ n, ∃ a : D, I2[μ] a.val = u n from hu)
  have lift (n : ℕ) : ∃ f g : D, (∀ X, f.val X = Real.exp (g.val X)) ∧ f.val + g.val = (w n).val := by
    obtain ⟨J,hJ⟩ := (hd _).mp (w n).property
    let g : Obs := ⟨fun X => r ((w n).val X),hc.comp (w n).val.continuous⟩
    have hg : Local J g := fun U V k => congrArg r (hJ U V k)
    let f : Obs := ⟨fun X => Real.exp (g X),Real.continuous_exp.comp g.continuous⟩
    have hf : Local J f := fun U V k => congrArg Real.exp (hg U V k)
    refine ⟨⟨f,(hd _).mpr ⟨J,hf⟩⟩,⟨g,(hd _).mpr ⟨J,hg⟩⟩,fun _ => rfl,?_⟩
    ext X
    exact hr _
  choose f g hf hsum using lift
  let a := fun n => I2[μ] (f n).val
  let b := fun n => I2[μ] (g n).val
  have ae (v : Obs) : (fun X => I2[μ] v X) =ᵐ[μ] (fun X => v X) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) v
  have bound (n : ℕ) : ‖a n - x‖ ≤ ‖u n - (x+y)‖ ∧ ‖b n - y‖ ≤ ‖u n - (x+y)‖ := by
    have cross : 0 ≤ ⟪a n - x,b n - y⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_nonneg_of_ae
      filter_upwards [Lp.coeFn_sub (a n) x,Lp.coeFn_sub (b n) y,ae (f n).val,ae (g n).val,he] with X k l p q s
      change 0 ≤ (b n - y) X * (a n - x) X
      change (a n - x) X = a n X - x X at k
      change (b n - y) X = b n X - y X at l
      change a n X = _ at p
      change b n X = _ at q
      rw [k,l,p,q,hf,s]
      rcases le_total (y X) ((g n).val X) with j|j
      · exact mul_nonneg (sub_nonneg.mpr j) (sub_nonneg.mpr (Real.exp_le_exp.mpr j))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr j) (sub_nonpos.mpr (Real.exp_le_exp.mpr j))
    have eq : u n - (x+y) = (a n - x) + (b n - y) := by
      rw [← hw,← hsum,map_add]
      unfold a b
      abel
    rw [eq]
    have k := norm_add_sq_real (a n - x) (b n - y)
    constructor
    · nlinarith [norm_nonneg (a n - x + (b n - y)),sq_nonneg ‖b n - y‖]
    · nlinarith [norm_nonneg (a n - x + (b n - y)),sq_nonneg ‖a n - x‖]
  have lim := tendsto_iff_norm_sub_tendsto_zero.mp ht
  exact ⟨f,g,hf,tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (bound n).1) lim),
    tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => (bound n).2) lim)⟩

theorem p4Q2PZ37BCL_polarize {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : NNReal → E →L[ℝ] E) (hs : ∀ t, (T t).adjoint = T t)
    (x y : E) (a : ℝ) (hp : Tendsto (fun n : ℕ => Q(T,x+y,n)) atTop (𝓝 En(T,x+y)))
    (hm : Tendsto (fun n : ℕ => Q(T,x-y,n)) atTop (𝓝 En(T,x-y)))
    (he : ∀ t : NNReal, (1-Rate(t))*a ≤ ⟪y,x - T t x⟫_ℝ) :
    (7/20)*a ≤ (En(T,x+y) - En(T,x-y))/4 := by
  have hd : HasDerivAt (fun r : ℝ => Real.exp (-(7/20 : ℝ)*r)) (-(7/20 : ℝ)) 0 := by
    simpa only [mul_zero,Real.exp_zero,one_mul] using
      (Real.hasDerivAt_exp (-(7/20 : ℝ)*0)).comp (0 : ℝ) (hasDerivAt_const_mul (-(7/20 : ℝ)))
  have hl : Tendsto (fun r : ℝ => -(r⁻¹ * (Real.exp (-(7/20 : ℝ)*r) - 1)) * a)
      (𝓝[>] (0 : ℝ)) (𝓝 ((7/20)*a)) := by
    simpa only [zero_add,mul_zero,Real.exp_zero,smul_eq_mul,neg_neg] using
      (hd.tendsto_slope_zero_right.neg.mul_const a)
  have ht : Tendsto (fun n : ℕ => DT(n)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => show 0 < DT(n) by positivity⟩
  apply le_of_tendsto_of_tendsto (hl.comp ht) ((hp.sub hm).div_const 4)
  refine Eventually.of_forall fun n => ?_
  have k := mul_le_mul_of_nonneg_left (he (Real.toNNReal DT(n))) (show 0 ≤ DT(n)⁻¹ by positivity)
  rw [Real.coe_toNNReal _ (by positivity)] at k
  have sym (t : NNReal) : ⟪x,T t y⟫_ℝ = ⟪y,T t x⟫_ℝ := by
    rw [real_inner_comm,← ContinuousLinearMap.adjoint_inner_right,hs]
  simp only [Function.comp_apply,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right] at k ⊢
  rw [sym,real_inner_comm y x]
  linarith only [k]

theorem p4Q2PZ37BCL_mlsi (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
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
        (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧ (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧
        (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧
        (∀ b : ℝ, IsClosed {x : Hil[μ] | x ∈ V ∧ En(T,x) ≤ b}) ∧
        (∀ x y : Hil[μ], RG(T,x,y) → x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ) ∧
        (∀ x ∈ V, I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x) ∈ V ∧ En(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x)) ≤ En(T,x)) ∧
        (∀ x ∈ V, (1-72*|beta|)*‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ En(T,x) ∧ ‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(T,x)) ∧
        ∀ x y : Hil[μ], (∀ᵐ X ∂μ, x X = Real.exp (y X)) →
          (∀ t : NNReal, (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ) ∧
          (x ∈ V → y ∈ V → (7/20)*Ent μ (fun X => x X) ≤ (En(T,x+y) - En(T,x-y))/4) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    V,hden,hV,hlim,hsm,hpar,hcl,gen,clip,poin⟩ := p4Q2PZ37BCK_dirichlet beta hb
  letI : IsProbabilityMeasure μ := hp
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    V,hden,hV,hlim,hsm,hpar,hcl,gen,clip,poin,?_⟩
  intro x y hxy
  obtain ⟨f,g,hfg,hf,hg⟩ := p4Q2PZ37BCL_dense μ D hd de x y hxy
  have eq : Ent μ (fun X => x X) = Hx(μ,x,y) := by
    unfold p4Q2PZ37AZY_entropy p4Q2PZ37AZY_phi
    rw [p4Q2PZ37BCF_mean,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hxy] with X h
    change x X * Real.log (x X) = x X * y X
    rw [h,Real.log_exp]
  have k (t : NNReal) : (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ := by
    rw [eq]
    have hm : Tendsto (fun n => ⟪I2[μ] 1,I2[μ] (f n).val⟫_ℝ) atTop (𝓝 ⟪I2[μ] 1,x⟫_ℝ) :=
      tendsto_const_nhds.inner hf
    have hphi := (Real.continuous_mul_log.tendsto _).comp hm
    apply le_of_tendsto_of_tendsto (((hg.inner hf).sub hphi).const_mul (1-Rate(t)))
      (hg.inner (hf.sub (((T t).continuous.tendsto x).comp hf)))
    exact Eventually.of_forall fun n => p4Q2PZ37BCL_transfer beta hb μ hi D T ht t (f n) (g n) (hfg n)
  refine ⟨k,?_⟩
  intro hx hy
  exact p4Q2PZ37BCL_polarize T hadj x y _ (hlim _ (V.add_mem hx hy)).2 (hlim _ (V.sub_mem hx hy)).2 k

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCL_tangent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCL_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCL_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCL_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCL_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCL_polarize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCL_mlsi
