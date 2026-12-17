import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeModifiedLogSobolevV5_PZ37BCL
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
local instance bcmProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCM_dual (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (v : L μ) (hv : 0 ≤ v) (hp : Integrable (fun X => Psi (v X)) μ)
    (f g : Obs) (he : ∀ X, f X = Real.exp (g X)) :
    (∫ X, v X * g X ∂μ) - (∫ X, f X ∂μ) + (∫ X, v X ∂μ) ≤ Ent μ (fun X => v X) + Phi (∫ X, v X ∂μ) := by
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
  rw [p4Q2PZ37BBC_entropy_corrected μ _ hi hp]
  dsimp only
  linarith

theorem p4Q2PZ37BCM_finite (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (S : Finset IE) (hS : S.Nonempty) (A : Cfg) (t : NNReal)
    (f g w z : Obs) (hw : ∀ X, w X = Real.exp (z X)) (he : ∀ X, f X = Real.exp (g X)) :
    Pair beta t S A f z - (∫ X, w X ∂Single beta S A) + (∫ X, f X ∂Single beta S A) ≤ Rate(t) * ((∫ X, f X * g X ∂Single beta S A) -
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
  have k := p4Q2PZ37BCM_dual μ (T1 beta S A t u)
    (p4Q2PZ37BAZ_semigroupL1_nonnegative beta S A t u hu) hi w z hw
  rw [p4Q2PZ37BAZ_semigroupL1_mass,integral_congr_ae hf] at k
  have eq : Ent μ (fun X => u X) = (∫ X, f X * g X ∂μ) - Phi (∫ X, f X ∂μ) := by
    rw [p4Q2PZ37BBC_entropy_congr μ _ _ hf]
    unfold p4Q2PZ37AZY_entropy p4Q2PZ37AZY_phi
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun X => by dsimp; rw [he,Real.log_exp]
  rw [eq] at hd
  rw [p4Q2PZ37BCA_pair]
  exact k.trans (add_le_add hd le_rfl)

theorem p4Q2PZ37BCM_transfer (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ μ = μ)
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (t : NNReal) (f g w z : D) (hw : ∀ X, w.val X = Real.exp (z.val X))
    (he : ∀ X, f.val X = Real.exp (g.val X)) :
    ⟪I2[μ] z.val,T t (I2[μ] f.val)⟫_ℝ - ⟪I2[μ] 1,I2[μ] w.val⟫_ℝ + ⟪I2[μ] 1,I2[μ] f.val⟫_ℝ ≤
      Rate(t)*Hx(μ,I2[μ] f.val,I2[μ] g.val) + Phi ⟪I2[μ] 1,I2[μ] f.val⟫_ℝ := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  let ν := fun n => Single beta (S n) (A n)
  have hm : Tendsto (fun n => Phi (∫ X, f.val X ∂ν n)) atTop (𝓝 (Phi (∫ X, f.val X ∂μ))) :=
    (Real.continuous_mul_log.tendsto _).comp (p4Q2PZ37BCE_static beta hb μ hi f.val S A hs)
  have hg : Tendsto (fun n => ∫ X, f.val X * g.val X ∂ν n) atTop (𝓝 (∫ X, f.val X * g.val X ∂μ)) :=
    p4Q2PZ37BCE_static beta hb μ hi (f.val * g.val) S A hs
  have k : ⟪I2[μ] z.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, w.val X ∂μ) + (∫ X, f.val X ∂μ) ≤ Rate(t) *
      ((∫ X, f.val X * g.val X ∂μ) - Phi (∫ X, f.val X ∂μ)) + Phi (∫ X, f.val X ∂μ) := by
    apply le_of_tendsto_of_tendsto (((ht t f z S A hs).sub (p4Q2PZ37BCE_static beta hb μ hi w.val S A hs)).add (p4Q2PZ37BCE_static beta hb μ hi f.val S A hs)) (((hg.sub hm).const_mul Rate(t)).add hm)
    let e := Classical.choice (inferInstance : Nonempty IE)
    filter_upwards [hs {e}] with n h
    exact p4Q2PZ37BCM_finite beta hb (S n) ⟨e,Finset.singleton_subset_iff.mp h⟩ (A n) t f.val g.val w.val z.val hw he
  have ae (w : Obs) : (fun X => I2[μ] w X) =ᵐ[μ] (fun X => w X) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) w
  have eq : ⟪I2[μ] g.val,I2[μ] f.val⟫_ℝ = ∫ X, f.val X * g.val X ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ae f.val,ae g.val] with X h l
    change I2[μ] f.val X * I2[μ] g.val X = _
    rw [h,l]
  rw [eq,p4Q2PZ37BCF_mean,p4Q2PZ37BCF_mean,integral_congr_ae (ae w.val),integral_congr_ae (ae f.val)]
  exact k

theorem p4Q2PZ37BCM_pair (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ μ = μ)
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ J : Finset IE, Local J f)
    (de : DenseRange (fun f : D => I2[μ] f.val))
    (t : NNReal) (x y z : Hil[μ]) (hxy : ∀ᵐ X ∂μ, x X = Real.exp (y X))
    (hvz : ∀ᵐ X ∂μ, T t x X = Real.exp (z X))
    (hm : (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) :
    Ent μ (fun X => T t x X) ≤ Rate(t)*Ent μ (fun X => x X) := by
  obtain ⟨f,g,hfg,hf,hg⟩ := p4Q2PZ37BCL_dense μ D hd de x y hxy
  obtain ⟨w,b,hwb,hw,hb'⟩ := p4Q2PZ37BCL_dense μ D hd de (T t x) z hvz
  have eq (x y : Hil[μ]) (hxy : ∀ᵐ X ∂μ, x X = Real.exp (y X)) :
      Ent μ (fun X => x X) = Hx(μ,x,y) := by
    unfold p4Q2PZ37AZY_entropy p4Q2PZ37AZY_phi
    rw [p4Q2PZ37BCF_mean,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hxy] with X h
    change x X * Real.log (x X) = x X * y X
    rw [h,Real.log_exp]
  have mx : Tendsto (fun n => ⟪I2[μ] 1,I2[μ] (f n).val⟫_ℝ) atTop (𝓝 ⟪I2[μ] 1,x⟫_ℝ) :=
    tendsto_const_nhds.inner hf
  have mv : Tendsto (fun n => ⟪I2[μ] 1,I2[μ] (w n).val⟫_ℝ) atTop (𝓝 ⟪I2[μ] 1,T t x⟫_ℝ) :=
    tendsto_const_nhds.inner hw
  have ph := (Real.continuous_mul_log.tendsto _).comp mx
  have k : ⟪z,T t x⟫_ℝ - ⟪I2[μ] 1,T t x⟫_ℝ + ⟪I2[μ] 1,x⟫_ℝ ≤
      Rate(t)*Hx(μ,x,y) + Phi ⟪I2[μ] 1,x⟫_ℝ := by
    apply le_of_tendsto_of_tendsto (((hb'.inner (((T t).continuous.tendsto x).comp hf)).sub mv).add mx)
      ((((hg.inner hf).sub ph).const_mul Rate(t)).add ph)
    exact Eventually.of_forall fun n => p4Q2PZ37BCM_transfer beta hb μ hi D T ht t (f n) (g n) (w n) (b n) (hwb n) (hfg n)
  have m : ⟪I2[μ] 1,T t x⟫_ℝ = ⟪I2[μ] 1,x⟫_ℝ := by
    rw [p4Q2PZ37BCF_mean,p4Q2PZ37BCF_mean,hm]
  rw [eq _ _ hvz,eq _ _ hxy,m]
  rw [m] at k
  linarith only [k]

local notation "Shift(" μ "," x "," e ")" => (show Hil[μ] from x + e • I2[μ] 1)

theorem p4Q2PZ37BCM_log (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (x : Hil[μ]) (hx : NN μ x) (e : ℝ) (he : 0 < e) :
    ∃ y : Hil[μ], ∀ᵐ X ∂μ, Shift(μ,x,e) X = Real.exp (y X) := by
  let v := Shift(μ,x,e)
  have hv : ∀ᵐ X ∂μ, e ≤ v X := by
    let u : Hil[μ] := I2[μ] (1 : Obs)
    let w : Hil[μ] := e • u
    filter_upwards [hx,Lp.coeFn_add x w,Lp.coeFn_smul (e) u,
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) (1 : Obs)] with X h a b c
    change u X = (1 : ℝ) at c
    change w X = e * u X at b
    change v X = x X + w X at a
    rw [a,b,c]
    linarith
  have hl : MemLp (fun X => Real.log (v X)) (2 : ℝ≥0∞) μ := by
    apply ((Lp.memLp v).add (memLp_const |Real.log e|)).mono'
      ((Lp.aestronglyMeasurable v).aemeasurable.log.aestronglyMeasurable)
    filter_upwards [hv] with X h
    change ‖Real.log (v X)‖ ≤ v X + |Real.log e|
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [Real.log_le_log he h,neg_abs_le (Real.log e)],
      by linarith [Real.log_le_sub_one_of_pos (he.trans_le h),abs_nonneg (Real.log e)]⟩
  refine ⟨hl.toLp _,?_⟩
  filter_upwards [hv,hl.coeFn_toLp] with X h k
  rw [k,Real.exp_log (he.trans_le h)]

theorem p4Q2PZ37BCM_limit (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (x : Hil[μ]) (hx : NN μ x) (e : ℕ → ℝ)
    (he : ∀ n, 0 < e n) (hu : ∀ n, e n ≤ 1) (ht : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => Ent μ (fun X => Shift(μ,x,e n) X)) atTop (𝓝 (Ent μ (fun X => x X))) := by
  let v := fun n => Shift(μ,x,e n)
  have ae (n : ℕ) : ∀ᵐ X ∂μ, v n X = x X + e n := by
    let u : Hil[μ] := I2[μ] (1 : Obs)
    let w : Hil[μ] := e n • u
    filter_upwards [Lp.coeFn_add x w,Lp.coeFn_smul (e n) u,
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) (1 : Obs)] with X a b c
    change u X = (1 : ℝ) at c
    change w X = e n * u X at b
    change v n X = x X + w X at a
    rw [a,b,c]
    exact congrArg (x X + ·) (mul_one (e n))
  have hv : Tendsto v atTop (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      ((tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := (I2[μ] (1 : Obs) : Hil[μ])))))
  have hm : Tendsto (fun n => ⟪I2[μ] 1,v n⟫_ℝ) atTop (𝓝 ⟪I2[μ] 1,x⟫_ℝ) :=
    tendsto_const_nhds.inner hv
  simp_rw [p4Q2PZ37BCF_mean] at hm
  unfold p4Q2PZ37AZY_entropy p4Q2PZ37AZY_phi
  refine Tendsto.sub ?_ ((Real.continuous_mul_log.tendsto _).comp hm)
  apply tendsto_integral_of_dominated_convergence (fun X => 1+(x X+1)^2)
  · intro n
    exact Real.continuous_mul_log.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (v n))
  · have h : MemLp (fun X => x X+1) (2 : ℝ≥0∞) μ := (Lp.memLp x).add (memLp_const (1 : ℝ))
    exact (integrable_const (1 : ℝ)).add h.integrable_sq
  · intro n
    filter_upwards [hx,ae n] with X h k
    apply (p4Q2PZ37BAW_phi_bound (v n X) (by rw [k]; exact add_nonneg h (he n).le)).trans
    rw [k]
    exact add_le_add le_rfl (pow_le_pow_left₀ (add_nonneg h (he n).le) (add_le_add le_rfl (hu n)) 2)
  · filter_upwards [ae_all_iff.mpr ae] with X h
    have l : Tendsto (fun n => v n X) atTop (𝓝 (x X)) := by
      simp_rw [h]
      simpa only [add_zero] using (tendsto_const_nhds (x := x X)).add ht
    exact Real.continuous_mul_log.continuousAt.tendsto.comp l

theorem p4Q2PZ37BCM_decay (beta : ℝ) (hb : |beta| ≤ 1/6912) :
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
        (∀ x y : Hil[μ], (∀ᵐ X ∂μ, x X = Real.exp (y X)) →
          (∀ t : NNReal, (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ) ∧
          (x ∈ V → y ∈ V → (7/20)*Ent μ (fun X => x X) ≤ (En(T,x+y) - En(T,x-y))/4)) ∧
        ∀ (x : Hil[μ]), NN μ x → ∀ t : NNReal,
          Ent μ (fun X => T t x X) ≤ Rate(t)*Ent μ (fun X => x X) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    V,hden,hV,hlim,hsm,hpar,hcl,gen,clip,poin,mlsi⟩ := p4Q2PZ37BCL_mlsi beta hb
  letI : IsProbabilityMeasure μ := hp
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    V,hden,hV,hlim,hsm,hpar,hcl,gen,clip,poin,mlsi,?_⟩
  intro x hx t
  let e := fun n : ℕ => ((n : ℝ)+1)⁻¹
  have ep (n : ℕ) : 0 < e n := by unfold e; positivity
  have eu (n : ℕ) : e n ≤ 1 := by
    unfold e
    rw [← one_div]
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have et : Tendsto e atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
      exact tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ)+1 by linarith) tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hn
  apply le_of_tendsto_of_tendsto (p4Q2PZ37BCM_limit μ (T t x) (hpos t x hx) e ep eu et)
    ((p4Q2PZ37BCM_limit μ x hx e ep eu et).const_mul Rate(t))
  refine Eventually.of_forall fun n => ?_
  obtain ⟨y,hy⟩ := p4Q2PZ37BCM_log μ x hx (e n) (ep n)
  obtain ⟨z,hz'⟩ := p4Q2PZ37BCM_log μ (T t x) (hpos t x hx) (e n) (ep n)
  have h : T t Shift(μ,x,e n) = Shift(μ,T t x,e n) := by rw [map_add,map_smul,ho]
  have hzT : ∀ᵐ X ∂μ, T t Shift(μ,x,e n) X = Real.exp (z X) := by
    rw [h]
    exact hz'
  have k := p4Q2PZ37BCM_pair beta hb μ hi D T ht hd de t Shift(μ,x,e n) y z hy hzT (hm t _)
  rw [h] at k
  exact k

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCM_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCM_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCM_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCM_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCM_log
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCM_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCM_decay
