import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeDLRUniquenessV5_PZ37BBZ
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
local instance bcaProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCA_pair (beta : ℝ) (S : Finset IE) (A : Cfg) (t : NNReal) (f g : Obs) :
    Pair beta t S A f g =
      ∫ X, T1 beta S A t (Embed (Single beta S A) (I2[Single beta S A] f)) X * g X
        ∂Single beta S A := by
  let μ := Single beta S A
  let x := I2[μ] f
  have ht : (fun X => T1 beta S A t (Embed μ x) X) =ᵐ[μ]
      (fun X => T2 beta S A (t : ℝ) x X) := by
    rw [p4Q2PZ37BAY_semigroupL1_agrees]
    exact p4Q2PZ37BAY_toL1_ae μ _
  have hg : (fun X => I2[μ] g X) =ᵐ[μ] (fun X => g X) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) g
  change ⟪I2[μ] g, T2 beta S A (t : ℝ) x⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht,hg] with X h k
  change T2 beta S A (t : ℝ) x X * I2[μ] g X = T1 beta S A t (Embed μ x) X * g X
  rw [h,k]

theorem p4Q2PZ37BCA_square (μ : Measure Cfg) [IsProbabilityMeasure μ] (f : Obs) :
    ‖I2[μ] f‖ ^ 2 = ∫ X, (f * f) X ∂μ := by
  have hf : (fun X => I2[μ] f X) =ᵐ[μ] (fun X => f X) :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) f
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with X h
  exact congrArg₂ (· * ·) h h

theorem p4Q2PZ37BCA_norm (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (ν : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (ν n)]
    (h : ∀ g : Obs, Tendsto (fun n => ∫ X, g X ∂ν n) atTop (𝓝 (∫ X, g X ∂μ)))
    (f : Obs) : Tendsto (fun n => ‖I2[ν n] f‖) atTop (𝓝 ‖I2[μ] f‖) := by
  have he (ρ : Measure Cfg) [IsProbabilityMeasure ρ] :
      Real.sqrt (∫ X, (f * f) X ∂ρ) = ‖I2[ρ] f‖ := by
    rw [← p4Q2PZ37BCA_square, Real.sqrt_sq (norm_nonneg _)]
  have ht := (h (f * f)).sqrt
  simp_rw [he] at ht
  exact ht

theorem p4Q2PZ37BCA_limit (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (t : NNReal) (f g : Obs) (J F : Finset IE) (hf : Local J f) (hg : Local F g) :
    ∃ z : ℝ, ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
      Tendsto (fun n => Pair beta t (S n) (A n) f g) atTop (𝓝 z) := by
  have bd (k : Obs) (U : Cfg) : |k U| ≤ ‖k‖ := by
    rw [← Real.norm_eq_abs]
    exact k.norm_coe_le_norm U
  obtain ⟨z,hz⟩ := p4Q2PZ37BBU_limit beta hb J F f g f.continuous g.continuous
    hf hg ‖f‖ ‖g‖ (norm_nonneg _) (norm_nonneg _) (bd f) (bd g) t
  refine ⟨z,?_⟩
  intro S A hs
  let μ := fun n => Single beta (S n) (A n)
  let v := fun n => Embed (μ n) (I2[μ n] f)
  have hv (n : ℕ) : (fun X => f X) =ᵐ[μ n] (fun X => v n X) :=
    ((p4Q2PZ37BAY_toL1_ae (μ n) (I2[μ n] f)).trans
      (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ n) (𝕜 := ℝ) f)).symm
  apply (hz S A (fun r d => hs (Ball (Ball J r ∪ F) d)) v hv).congr'
  exact Eventually.of_forall fun n => (p4Q2PZ37BCA_pair beta (S n) (A n) t f g).symm

theorem p4Q2PZ37BCA_bound (beta : ℝ) (S : Finset IE) (A : Cfg) (t : NNReal) (f g : Obs) :
    |Pair beta t S A f g| ≤ ‖I2[Single beta S A] f‖ * ‖I2[Single beta S A] g‖ := by
  rw [mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (p4Q2PZ37BAA_semigroup_contract beta S A t t.property _)
      (norm_nonneg _))

theorem p4Q2PZ37BCA_linear (beta : ℝ) (S : Finset IE) (A : Cfg) (t : NNReal)
    (a : ℝ) (f g h : Obs) :
    Pair beta t S A (a • f + g) h = a * Pair beta t S A f h + Pair beta t S A g h ∧
    Pair beta t S A h (a • f + g) = a * Pair beta t S A h f + Pair beta t S A h g := by
  dsimp only
  constructor
  · rw [map_add, map_smul, map_add, map_smul, inner_add_right, real_inner_smul_right]
  · rw [map_add, map_smul, inner_add_left, real_inner_smul_left]

theorem p4Q2PZ37BCA_form (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧
      ∀ t : NNReal, ∃ B : D → D → ℝ,
      (∀ (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 (B f g))) ∧
      (∀ (a : ℝ) (f g h : D),
        B (a • f + g) h = a * B f h + B g h ∧
        B h (a • f + g) = a * B h f + B h g) ∧
      ∀ f g : D, |B f g| ≤ ‖I2[μ] f.val‖ * ‖I2[μ] g.val‖ := by
  obtain ⟨μ,_,hp,hi,ht⟩ := p4Q2PZ37BBZ_limit beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨D,hd⟩ := p4Q2PZ37BBV_algebra
  refine ⟨μ,hp,D,hi,hd,?_⟩
  intro t
  have ex (f g : D) : ∃ z : ℝ, ∀ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
      Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 z) := by
    obtain ⟨J,hf⟩ := (hd f.val).mp f.property
    obtain ⟨F,hg⟩ := (hd g.val).mp g.property
    exact p4Q2PZ37BCA_limit beta hb t f.val g.val J F hf hg
  choose B hB using ex
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  have l (f g : D) := hB f g S A hs
  refine ⟨B,hB,?_,?_⟩
  · intro a f g h
    constructor
    · apply tendsto_nhds_unique (l (a • f + g) h)
      apply (((l f h).const_mul a).add (l g h)).congr'
      exact Eventually.of_forall fun n =>
        (p4Q2PZ37BCA_linear beta (S n) (A n) t a f.val g.val h.val).1.symm
    · apply tendsto_nhds_unique (l h (a • f + g))
      apply (((l h f).const_mul a).add (l h g)).congr'
      exact Eventually.of_forall fun n =>
        (p4Q2PZ37BCA_linear beta (S n) (A n) t a f.val g.val h.val).2.symm
  · intro f g
    have hn := p4Q2PZ37BCA_norm μ (fun n => Single beta (S n) (A n)) (fun k => ht k S A hs)
    exact le_of_tendsto_of_tendsto (l f g).abs ((hn f.val).mul (hn g.val))
      (Eventually.of_forall fun n => p4Q2PZ37BCA_bound beta (S n) (A n) t f.val g.val)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCA_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCA_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCA_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCA_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCA_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCA_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCA_form
