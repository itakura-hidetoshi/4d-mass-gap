import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeStrongContinuityV5_PZ37BCD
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
local instance bceProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCE_identify (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ μ = μ)
    (ν : Measure Cfg) [IsProbabilityMeasure ν]
    (hj : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ ν = ν) :
    μ = ν := by
  obtain ⟨ρ,_,_,_,_,hu⟩ := p4Q2PZ37BBZ_unique beta hb
  have h (m : Measure Cfg) [IsProbabilityMeasure m]
      (hm : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ m = m) : m = ρ := by
    apply hu m inferInstance
    intro U f
    exact p4Q2PZ37BBZ_dlr beta U m (hm U) f f.continuous.measurable
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  exact (h μ hi).trans (h ν hj).symm

theorem p4Q2PZ37BCE_static (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ μ = μ)
    (f : Obs) (S : ℕ → Finset IE) (A : ℕ → Cfg)
    (hs : ∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) :
    Tendsto (fun n => ∫ X, f X ∂Single beta (S n) (A n)) atTop (𝓝 (∫ X, f X ∂μ)) := by
  obtain ⟨ν,_,hp,hj,ht⟩ := p4Q2PZ37BBZ_limit beta hb
  letI : IsProbabilityMeasure ν := hp
  rw [p4Q2PZ37BCE_identify beta hb μ hi ν hj]
  exact ht f S A hs

theorem p4Q2PZ37BCE_scalar (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (J F : Finset IE) (f g : Obs)
    (hl : Local J f) (hlg : Local F g) (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hf : ∀ U, |f U| ≤ a) (hgb : ∀ U, |g U| ≤ b) (t : NNReal)
    (k : ℕ) (hk : 0 < k) (hd : Disjoint (Ball F (k-1)) J)
    (S : ℕ → Finset IE) (A : ℕ → Cfg)
    (hs : ∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) :
    ∃ c : ℝ, |c| ≤ 2*a*b*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *
      Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)) ∧
      Tendsto (fun n => Pair beta t (S n) (A n) f g -
        (∫ X, f X ∂Single beta (S n) (A n)) * (∫ X, g X ∂Single beta (S n) (A n))) atTop (𝓝 c) := by
  obtain ⟨c,hc,hlim⟩ := p4Q2PZ37BBU_clustering beta hb J F f g f.continuous g.continuous
    hl hlg a b ha hb' hf hgb t k hk hd
  refine ⟨c,hc,?_⟩
  let e := Classical.choice (inferInstance : Nonempty IE)
  have hn : ∀ᶠ n in atTop, (S n).Nonempty := by
    filter_upwards [hs {e}] with n h
    exact ⟨e,Finset.singleton_subset_iff.mp h⟩
  let m := fun n => Single beta (S n) (A n)
  let v := fun n => Embed (m n) (I2[m n] f)
  have hv (n : ℕ) : (fun X => f X) =ᵐ[m n] (fun X => v n X) :=
    ((p4Q2PZ37BAY_toL1_ae (m n) (I2[m n] f)).trans
      (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := m n) (𝕜 := ℝ) f)).symm
  apply (hlim S A hn hs v hv).congr'
  filter_upwards with n
  exact congrArg (fun z : ℝ => z - (∫ X, f X ∂m n) * (∫ X, g X ∂m n))
    (p4Q2PZ37BCA_pair beta (S n) (A n) t f g).symm

theorem p4Q2PZ37BCE_transfer (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ μ = μ)
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg)
    (hs : ∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) :
    Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val -
        (∫ X, f.val X ∂Single beta (S n) (A n)) * (∫ X, g.val X ∂Single beta (S n) (A n))) atTop
      (𝓝 (⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ -
        (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ))) := by
  exact (ht t f g S A hs).sub ((p4Q2PZ37BCE_static beta hb μ hi f.val S A hs).mul
    (p4Q2PZ37BCE_static beta hb μ hi g.val S A hs))

theorem p4Q2PZ37BCE_decay (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ μ = μ)
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (J F : Finset IE) (f g : D)
    (hl : Local J f.val) (hlg : Local F g.val) (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hf : ∀ U, |f.val U| ≤ a) (hgb : ∀ U, |g.val U| ≤ b) (t : NNReal)
    (k : ℕ) (hk : 0 < k) (hd : Disjoint (Ball F (k-1)) J) :
    |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ -
        (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ 2*a*b*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *
      Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)) := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  obtain ⟨c,hc,hlim⟩ := p4Q2PZ37BCE_scalar beta hb J F f.val g.val hl hlg
    a b ha hb' hf hgb t k hk hd S A hs
  have he := tendsto_nhds_unique
    (p4Q2PZ37BCE_transfer beta hb μ hi D T ht t f g S A hs) hlim
  rw [he]
  exact hc

theorem p4Q2PZ37BCE_continuous (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]) (hc : ∀ x : Hil[μ], Continuous (fun t => T t x))
    (f g : Obs) :
    Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ -
        (∫ X, f X ∂μ) * (∫ X, g X ∂μ)) := by
  exact (continuous_const.inner (hc (I2[μ] f))).sub continuous_const

theorem p4Q2PZ37BCE_clustering (beta : ℝ) (hb : |beta| ≤ 1/6912) :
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
      (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ -
        (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧
      ∀ (J F : Finset IE) (f g : D)
    (_hl : Local J f.val) (_hlg : Local F g.val) (a b : ℝ) (_ha : 0 ≤ a) (_hb' : 0 ≤ b)
    (_hf : ∀ U, |f.val U| ≤ a) (_hgb : ∀ U, |g.val U| ≤ b) (t : NNReal)
    (k : ℕ) (_hk : 0 < k) (_hd : Disjoint (Ball F (k-1)) J),
        |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ -
        (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ 2*a*b*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Real.log 2) + (J.card : ℝ)/9) *
      Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht⟩ := p4Q2PZ37BCD_strong beta hb
  letI : IsProbabilityMeasure μ := hp
  exact ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,p4Q2PZ37BCE_continuous μ T hc,
    p4Q2PZ37BCE_decay beta hb μ hi D T ht⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCE_identify
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCE_static
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCE_scalar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCE_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCE_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCE_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCE_clustering
