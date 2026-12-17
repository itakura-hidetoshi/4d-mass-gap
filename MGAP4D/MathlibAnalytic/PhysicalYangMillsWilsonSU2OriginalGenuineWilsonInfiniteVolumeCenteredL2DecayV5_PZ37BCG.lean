import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeReversibleMarkovV5_PZ37BCF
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
local instance bcgProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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
local notation "One" => p4Q2PZ37AZT_oneL2

theorem p4Q2PZ37BCG_rate (beta : ℝ) (hb : |beta| ≤ 1/6912) (t : NNReal) :
    95/96 ≤ 1-72*|beta| ∧
    Real.exp (-(1-72*|beta|)*(t : ℝ)) ≤ Real.exp (-95*(t : ℝ)/96) := by
  have h : (95:ℝ)/96 ≤ 1-72*|beta| := by linarith
  exact ⟨h,Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right h t.property])⟩

theorem p4Q2PZ37BCG_projection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e x : H) (he : ⟪e,e⟫_ℝ = 1) :
    ⟪e,x - ⟪e,x⟫_ℝ • e⟫_ℝ = 0 ∧ ‖x - ⟪e,x⟫_ℝ • e‖ ≤ ‖x‖ := by
  constructor
  · rw [inner_sub_right,real_inner_smul_right,he,mul_one,sub_self]
  · have h : ‖x - ⟪e,x⟫_ℝ • e‖ ^ 2 = ‖x‖ ^ 2 - ⟪e,x⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left,inner_sub_right,real_inner_smul_right,
        he,real_inner_comm,real_inner_self_eq_norm_sq x]
      ring
    nlinarith [norm_nonneg x,sq_nonneg ⟪e,x⟫_ℝ]

theorem p4Q2PZ37BCG_finite (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (S : Finset IE) (hS : S.Nonempty) (A : Cfg) (t : NNReal)
    (x y : Hil[Single beta S A]) :
    |⟪y,T2 beta S A (t : ℝ) x⟫_ℝ - ⟪One beta S A,x⟫_ℝ * ⟪y,One beta S A⟫_ℝ| ≤
      ‖y‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖) := by
  let e := One beta S A
  obtain ⟨hu,hn⟩ := p4Q2PZ37BCG_projection e x (p4Q2PZ37AZU_one_unit_pairing beta S A)
  let u : p4Q2PZ37AZU_centered beta S A :=
    ⟨x - ⟪e,x⟫_ℝ • e,(p4Q2PZ37AZU_mem_centered beta S A _).mpr hu⟩
  have h := p4Q2PZ37AZW_semigroup_decay beta S hS (by linarith) A u t t.property
  have hk : ‖T2 beta S A (t : ℝ) (x - ⟪e,x⟫_ℝ • e)‖ ≤
      Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ := by
    change ‖T2 beta S A (t : ℝ) (u : Hil[Single beta S A])‖ ≤ _
    rw [← p4Q2PZ37BAA_semigroup_centered]
    exact h.trans (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)
  have k := (abs_real_inner_le_norm y _).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg y))
  unfold e at k
  rw [map_sub,map_smul,p4Q2PZ37BAA_semigroup_one,inner_sub_right,real_inner_smul_right] at k
  exact k

theorem p4Q2PZ37BCG_mean (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]) (hz : T 0 = 1)
    (f : Obs) (S : ℕ → Finset IE) (A : ℕ → Cfg)
    (h0 : Tendsto (fun n => Pair beta 0 (S n) (A n) f 1) atTop
      (𝓝 ⟪I2[μ] 1,T 0 (I2[μ] f)⟫_ℝ)) :
    Tendsto (fun n => ⟪One beta (S n) (A n),I2[Single beta (S n) (A n)] f⟫_ℝ)
      atTop (𝓝 ⟪I2[μ] 1,I2[μ] f⟫_ℝ) := by
  rw [hz,ContinuousLinearMap.one_apply] at h0
  apply h0.congr'
  filter_upwards with n
  let x := I2[Single beta (S n) (A n)] f
  change ⟪One beta (S n) (A n),T2 beta (S n) (A n) 0 x⟫_ℝ = _
  rw [p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply]

theorem p4Q2PZ37BCG_transfer (beta : ℝ) (hb : |beta| ≤ 1/6912) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (hz : T 0 = 1)
    (de : DenseRange (fun f : D => I2[μ] f.val))
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) (t : NNReal) (x y : Hil[μ]) :
    |⟪y,T t x⟫_ℝ - ⟪I2[μ] 1,x⟫_ℝ * ⟪I2[μ] 1,y⟫_ℝ| ≤
      ‖y‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖) := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  let e := Classical.choice (inferInstance : Nonempty IE)
  have hn : ∀ᶠ n in atTop, (S n).Nonempty := by
    filter_upwards [hs {e}] with n h
    exact ⟨e,Finset.singleton_subset_iff.mp h⟩
  let r := Real.exp (-(1-72*|beta|)*(t : ℝ))
  let P := fun u v : Hil[μ] =>
    |⟪v,T t u⟫_ℝ - ⟪I2[μ] 1,u⟫_ℝ * ⟪I2[μ] 1,v⟫_ℝ| ≤ ‖v‖ * (r * ‖u‖)
  refine de.induction_on (p := fun u => P u y) x ?_ ?_
  · unfold P
    exact isClosed_le (by fun_prop) (by fun_prop)
  intro f
  refine de.induction_on (p := fun v => P (I2[μ] f.val) v) y ?_ ?_
  · unfold P
    exact isClosed_le (by fun_prop) (by fun_prop)
  intro g
  have nrm (u : D) := p4Q2PZ37BCD_norm beta μ T hz u.val S A (ht 0 u u S A hs)
  have avg (u : D) := p4Q2PZ37BCG_mean beta μ T hz u.val S A (ht 0 u 1 S A hs)
  apply le_of_tendsto_of_tendsto ((ht t f g S A hs).sub ((avg f).mul (avg g))).abs
    ((nrm g).mul ((nrm f).const_mul r))
  filter_upwards [hn] with n h
  have k := p4Q2PZ37BCG_finite beta hb (S n) h (A n) t
    (I2[Single beta (S n) (A n)] f.val) (I2[Single beta (S n) (A n)] g.val)
  have hc : ⟪I2[Single beta (S n) (A n)] g.val,One beta (S n) (A n)⟫_ℝ =
      ⟪One beta (S n) (A n),I2[Single beta (S n) (A n)] g.val⟫_ℝ := real_inner_comm _ _
  rw [hc] at k
  exact k

theorem p4Q2PZ37BCG_decay (beta : ℝ) (hb : |beta| ≤ 1/6912) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (hz : T 0 = 1)
    (de : DenseRange (fun f : D => I2[μ] f.val))
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) (t : NNReal) (x : Hil[μ])
    (hx : (∫ X, x X ∂μ) = 0) :
    ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧
    ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ := by
  have h := p4Q2PZ37BCG_transfer beta hb μ D T hz de ht t x (T t x)
  rw [p4Q2PZ37BCF_mean μ x,hx,zero_mul,sub_zero,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),pow_two] at h
  have k : ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ := by
    by_cases hy : 0 < ‖T t x‖
    · exact le_of_mul_le_mul_left h hy
    · exact (le_of_not_gt hy).trans (by positivity)
  exact ⟨k,k.trans (mul_le_mul_of_nonneg_right (p4Q2PZ37BCG_rate beta hb t).2 (norm_nonneg x))⟩

theorem p4Q2PZ37BCG_gap (beta : ℝ) (hb : |beta| ≤ 1/6912) :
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
      (∀ (J F : Finset IE) (f g : D)
    (_hl : Local J f.val) (_hlg : Local F g.val) (a b : ℝ) (_ha : 0 ≤ a) (_hb' : 0 ≤ b)
    (_hf : ∀ U, |f.val U| ≤ a) (_hgb : ∀ U, |g.val U| ≤ b) (t : NNReal)
    (k : ℕ) (_hk : 0 < k) (_hd : Disjoint (Ball F (k-1)) J),
        |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ -
        (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ 2*a*b*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *
      Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ))) ∧
      (∀ (t : NNReal) (x y : Hil[μ]),
        |⟪y,T t x⟫_ℝ - ⟪I2[μ] 1,x⟫_ℝ * ⟪I2[μ] 1,y⟫_ℝ| ≤
          ‖y‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖)) ∧
      ∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 →
        ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧
        ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,hbnd⟩ :=
    p4Q2PZ37BCF_markov beta hb
  letI : IsProbabilityMeasure μ := hp
  exact ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,hbnd,
    p4Q2PZ37BCG_transfer beta hb μ D T hz de ht,
    p4Q2PZ37BCG_decay beta hb μ D T hz de ht⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCG_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCG_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCG_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCG_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCG_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCG_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCG_gap
