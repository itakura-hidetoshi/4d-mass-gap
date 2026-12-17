import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeDynamicalClusteringV5_PZ37BCE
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
local instance bcfProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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
local notation "Gen" => p4Q2PZ37AZU_generator

theorem p4Q2PZ37BCF_exp {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (h : ∀ u v, ⟪B u,v⟫_ℝ = ⟪u,B v⟫_ℝ)
    (u v : E) : ⟪v,NormedSpace.exp B u⟫_ℝ = ⟪u,NormedSpace.exp B v⟫_ℝ := by
  have hp (n : ℕ) (x y : E) : ⟪(B^n) x,y⟫_ℝ = ⟪x,(B^n) y⟫_ℝ := by
    induction n generalizing x y with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,h,ih]
      rw [← ContinuousLinearMap.mul_apply,← pow_succ, pow_succ']
  have hs (x y : E) : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ⟪y,(B^n) x⟫_ℝ)
      ⟪y,NormedSpace.exp B x⟫_ℝ := by
    have a := (ContinuousLinearMap.apply ℝ E x).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
    have z := (innerSL ℝ y).hasSum a
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,map_smul,
      innerSL_apply_apply] using z
  apply (hs u v).unique
  have he (n : ℕ) : ⟪v,(B^n) u⟫_ℝ = ⟪u,(B^n) v⟫_ℝ := by rw [← hp,real_inner_comm]
  simpa only [he] using hs v u

theorem p4Q2PZ37BCF_finite (beta : ℝ) (S : Finset IE) (A : Cfg) (t : NNReal)
    (f g : Obs) :
    Pair beta t S A f g = Pair beta t S A g f ∧
    ((∀ X, 0 ≤ f X) → (∀ X, 0 ≤ g X) → 0 ≤ Pair beta t S A f g) := by
  let m := Single beta S A
  constructor
  · refine p4Q2PZ37BCF_exp ((t : ℝ) • Gen beta S A) ?_ (I2[m] f) (I2[m] g)
    intro x y
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      real_inner_smul_left,real_inner_smul_right,p4Q2PZ37AZU_generator_inner_symmetric]
  intro hf hg
  have hn (a : Obs) (ha : ∀ X, 0 ≤ a X) : NN m (I2[m] a) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := m) (𝕜 := ℝ) a] with X h
    rw [h]
    exact ha X
  have hx := p4Q2PZ37BAA_semigroup_nonnegative beta S A t t.property (I2[m] f) (hn f hf)
  change 0 ≤ ⟪I2[m] g,T2 beta S A t (I2[m] f)⟫_ℝ
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hx,hn g hg] with X h k
  exact mul_nonneg h k

theorem p4Q2PZ37BCF_transfer (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f)
    (de : DenseRange (fun f : D => I2[μ] f.val))
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) (t : NNReal) (x y : Hil[μ]) :
    ⟪y,T t x⟫_ℝ = ⟪x,T t y⟫_ℝ ∧ 0 ≤ ⟪Lp.posPart y,T t (Lp.posPart x)⟫_ℝ := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  let P := fun u v : Hil[μ] => ⟪v,T t u⟫_ℝ = ⟪u,T t v⟫_ℝ ∧
    0 ≤ ⟪Lp.posPart v,T t (Lp.posPart u)⟫_ℝ
  have hp : Continuous (fun z : Hil[μ] => Lp.posPart z) := Lp.continuous_posPart
  refine de.induction_on (p := fun u => P u y) x ?_ ?_
  · have h1 : IsClosed {u : Hil[μ] | ⟪y,T t u⟫_ℝ = ⟪u,T t y⟫_ℝ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : IsClosed {u : Hil[μ] | 0 ≤ ⟪Lp.posPart y,T t (Lp.posPart u)⟫_ℝ} :=
      isClosed_le continuous_const (by fun_prop)
    exact h1.inter h2
  intro f
  refine de.induction_on (p := fun v => P (I2[μ] f.val) v) y ?_ ?_
  · have h1 : IsClosed {v : Hil[μ] | ⟪v,T t (I2[μ] f.val)⟫_ℝ = ⟪(I2[μ] f.val),T t v⟫_ℝ} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : IsClosed {v : Hil[μ] | 0 ≤ ⟪Lp.posPart v,T t (Lp.posPart (I2[μ] f.val))⟫_ℝ} :=
      isClosed_le continuous_const (by fun_prop)
    exact h1.inter h2
  intro g
  constructor
  · apply tendsto_nhds_unique (ht t f g S A hs)
    apply (ht t g f S A hs).congr'
    exact Eventually.of_forall fun n => (p4Q2PZ37BCF_finite beta (S n) (A n) t g.val f.val).1
  have hpos (a : D) : ∃ b : D, Lp.posPart (I2[μ] a.val) = I2[μ] b.val ∧ ∀ X, 0 ≤ b.val X := by
    obtain ⟨J,hJ⟩ := (hd _).mp a.property
    let b : Obs := ⟨fun X => max (a.val X) 0,a.val.continuous.max continuous_const⟩
    have hb : b ∈ D := (hd b).mpr ⟨J,fun U V h => congrArg (fun r : ℝ => max r 0) (hJ U V h)⟩
    exact ⟨⟨b,hb⟩,p4Q2PZ37BAA_posPart_toLp μ a.val,fun X => le_max_right _ _⟩
  obtain ⟨u,hu,hu'⟩ := hpos f
  obtain ⟨v,hv,hv'⟩ := hpos g
  change 0 ≤ ⟪Lp.posPart (I2[μ] g.val),T t (Lp.posPart (I2[μ] f.val))⟫_ℝ
  rw [hu,hv]
  apply ge_of_tendsto (ht t u v S A hs)
  exact Eventually.of_forall fun n =>
    (p4Q2PZ37BCF_finite beta (S n) (A n) t u.val v.val).2 hu' hv'

theorem p4Q2PZ37BCF_positive (μ : Measure Cfg) (x : Hil[μ])
    (h : ∀ y : Hil[μ], 0 ≤ ⟪Lp.posPart y,x⟫_ℝ) : NN μ x := by
  let z := Lp.posPart (-x)
  have he : ⟪z,x⟫_ℝ = -⟪z,z⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_posPart (-x),Lp.coeFn_neg x] with X hp hn
    change x X * z X = -(z X * z X)
    have hz : z X = max (-x X) 0 := by
      change z X = max ((-x) X) 0 at hp
      rw [hn] at hp
      exact hp
    rw [hz]
    rcases le_total (-x X) 0 with k|k
    · rw [max_eq_right k]
      ring
    · rw [max_eq_left k]
      ring
  have h0 : 0 ≤ ⟪z,x⟫_ℝ := h (-x)
  rw [he,real_inner_self_eq_norm_sq] at h0
  have hz : Lp.posPart (-x) = 0 := norm_eq_zero.mp
    (show ‖z‖ = 0 by nlinarith [norm_nonneg z])
  filter_upwards [Lp.coeFn_posPart (-x),Lp.coeFn_neg x,Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := μ)] with X hp hn ho
  have k : (-x) X ≤ Lp.posPart (-x) X := by rw [hp]; exact le_max_left _ _
  rw [hz,hn,ho] at k
  exact neg_nonpos.mp k

theorem p4Q2PZ37BCF_one (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]) (hz : T 0 = 1)
    (hl : ∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal,
        ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤
          (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) (t : NNReal) :
    T t (I2[μ] 1) = I2[μ] 1 := by
  have h := hl ∅ (1 : D) (fun _ _ _ => rfl) t 0
  change ‖T t (I2[μ] 1) - T 0 (I2[μ] 1)‖ ≤ _ at h
  rw [hz,ContinuousLinearMap.one_apply] at h
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa using h

theorem p4Q2PZ37BCF_mean (μ : Measure Cfg) [IsProbabilityMeasure μ] (x : Hil[μ]) :
    ⟪I2[μ] 1,x⟫_ℝ = ∫ X, x X ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ)
    (1 : Obs)] with X h
  change x X * I2[μ] 1 X = x X
  rw [h]
  exact mul_one _

theorem p4Q2PZ37BCF_markov (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs)
      (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧
      DenseRange (fun f : D => I2[μ] f.val) ∧
      (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧
      (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal,
        ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤
          (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧
      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧
      (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧
      (∀ t, (T t).adjoint = T t) ∧
      (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧
      (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ -
        (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧
      ∀ (J F : Finset IE) (f g : D)
    (_hl : Local J f.val) (_hlg : Local F g.val) (a b : ℝ) (_ha : 0 ≤ a) (_hb' : 0 ≤ b)
    (_hf : ∀ U, |f.val U| ≤ a) (_hgb : ∀ U, |g.val U| ≤ b) (t : NNReal)
    (k : ℕ) (_hk : 0 < k) (_hd : Disjoint (Ball F (k-1)) J),
        |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ -
        (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ 2*a*b*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *
      Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,hct,hbnd⟩ := p4Q2PZ37BCE_clustering beta hb
  letI : IsProbabilityMeasure μ := hp
  have ho := p4Q2PZ37BCF_one μ D T hz hl
  have h := p4Q2PZ37BCF_transfer beta μ D T hd de ht
  have hm (t : NNReal) (x : Hil[μ]) : (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ := by
    rw [← p4Q2PZ37BCF_mean,← p4Q2PZ37BCF_mean,(h t x (I2[μ] 1)).1,ho,real_inner_comm]
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,?_,?_,hm,
    fun t x hx => (hm t x).trans hx,hct,hbnd⟩
  · intro t
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
    exact (h t y x).1
  · intro t x hx
    apply p4Q2PZ37BCF_positive
    intro y
    have k := (h t x y).2
    rw [(p4Q2PZ37BAA_nonnegative_iff_posPart μ x).mp hx] at k
    exact k

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCF_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCF_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCF_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCF_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCF_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCF_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCF_markov
