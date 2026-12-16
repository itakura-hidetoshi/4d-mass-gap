import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeBoundedBilinearFormV5_PZ37BCA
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
local instance bcbProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCB_dense (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (hd : ∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) :
    DenseRange (fun f : D => I2[μ] f.val) := by
  have h : Dense (D : Set Obs) := by
    have he : (D : Set Obs) = {g : Obs | ∃ F : Finset IE, Local F g} :=
      Set.ext fun f => hd f
    rw [he]
    exact p4Q2PZ37BBW_dense
  have hi : DenseRange (I2[μ] : Obs →L[ℝ] Hil[μ]) :=
    ContinuousMap.toLp_denseRange ℝ μ ℝ (by norm_num)
  exact hi.comp h.denseRange_val (I2[μ] : Obs →L[ℝ] Hil[μ]).continuous

theorem p4Q2PZ37BCB_separate
    {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : V →ₗ[ℝ] H) (hd : DenseRange e)
    (x y : H) (he : ∀ f, ⟪x,e f⟫_ℝ = ⟪y,e f⟫_ℝ) : x = y := by
  apply (InnerProductSpace.toDual ℝ H).injective
  apply ContinuousLinearMap.ext
  have h := hd.equalizer (g := fun z : H => ⟪x,z⟫_ℝ) (h := fun z : H => ⟪y,z⟫_ℝ)
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) (funext he)
  exact fun z => congrFun h z

theorem p4Q2PZ37BCB_dual
    {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : V →ₗ[ℝ] H) (hd : DenseRange e)
    (b : V → ℝ) (hl : ∀ (a : ℝ) (f g : V), b (a • f + g) = a * b f + b g)
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ f, |b f| ≤ C * ‖e f‖) :
    ∃ L : H →L[ℝ] ℝ, ‖L‖ ≤ C ∧ ∀ f, L (e f) = b f := by
  have hz : b 0 = 0 := by
    have h := hl 1 0 0
    rw [one_smul,zero_add,one_mul] at h
    linarith
  let l : V →ₗ[ℝ] ℝ := {
    toFun := b
    map_add' := fun f g => by simpa only [one_smul,one_mul] using hl 1 f g
    map_smul' := fun a f => by simpa only [add_zero,hz,RingHom.id_apply,smul_eq_mul] using hl a f 0 }
  have hn (f : V) : ‖l f‖ ≤ C * ‖e f‖ := by
    rw [Real.norm_eq_abs]
    exact hb f
  exact ⟨l.extendOfNorm e,LinearMap.opNorm_extendOfNorm_le hd hc hn,
    fun f => LinearMap.extendOfNorm_eq (f := l) hd ⟨C,hn⟩ f⟩

theorem p4Q2PZ37BCB_represent
    {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : V →ₗ[ℝ] H) (hd : DenseRange e)
    (B : V → V → ℝ)
    (hl : ∀ (a : ℝ) (f g h : V),
      B (a • f + g) h = a * B f h + B g h ∧
      B h (a • f + g) = a * B h f + B h g)
    (hb : ∀ f g, |B f g| ≤ ‖e f‖ * ‖e g‖) :
    ∃ u : V → H, (∀ f, ‖u f‖ ≤ ‖e f‖) ∧ ∀ f g, ⟪u f,e g⟫_ℝ = B f g := by
  have ex (f : V) := p4Q2PZ37BCB_dual e hd (B f)
    (fun a g h => (hl a g h f).2) ‖e f‖ (norm_nonneg _) (hb f)
  choose L hn he using ex
  refine ⟨fun f => (InnerProductSpace.toDual ℝ H).symm (L f),?_,?_⟩
  · intro f
    exact ((InnerProductSpace.toDual ℝ H).symm.norm_map (L f)).le.trans (hn f)
  · intro f g
    rw [InnerProductSpace.toDual_symm_apply]
    exact he f g

theorem p4Q2PZ37BCB_extend
    {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : V →ₗ[ℝ] H) (hd : DenseRange e)
    (B : V → V → ℝ)
    (hl : ∀ (a : ℝ) (f g h : V),
      B (a • f + g) h = a * B f h + B g h ∧
      B h (a • f + g) = a * B h f + B h g)
    (hb : ∀ f g, |B f g| ≤ ‖e f‖ * ‖e g‖) :
    ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧ ∀ f g, ⟪e g,T (e f)⟫_ℝ = B f g := by
  obtain ⟨u,hn,he⟩ := p4Q2PZ37BCB_represent e hd B hl hb
  have h (a : ℝ) (f g : V) : u (a • f + g) = a • u f + u g := by
    apply p4Q2PZ37BCB_separate e hd
    intro k
    rw [inner_add_left,real_inner_smul_left,he,he,he]
    exact (hl a f g k).1
  have hz : u 0 = 0 := by
    apply norm_le_zero_iff.mp
    simpa only [map_zero,norm_zero] using hn 0
  let l : V →ₗ[ℝ] H := {
    toFun := u
    map_add' := fun f g => by simpa only [one_smul] using h 1 f g
    map_smul' := fun a f => by simpa only [add_zero,hz,RingHom.id_apply] using h a f 0 }
  have hc (f : V) : ‖l f‖ ≤ 1 * ‖e f‖ := by rw [one_mul]; exact hn f
  refine ⟨l.extendOfNorm e,LinearMap.opNorm_extendOfNorm_le hd zero_le_one hc,?_⟩
  intro f g
  rw [LinearMap.extendOfNorm_eq (f := l) hd ⟨1,hc⟩ f,real_inner_comm]
  exact he f g

theorem p4Q2PZ37BCB_unique
    {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : V →ₗ[ℝ] H) (hd : DenseRange e)
    (T U : H →L[ℝ] H)
    (he : ∀ f g, ⟪e g,T (e f)⟫_ℝ = ⟪e g,U (e f)⟫_ℝ) : T = U := by
  have h : (T : H → H) ∘ e = (U : H → H) ∘ e := by
    funext f
    apply p4Q2PZ37BCB_separate e hd
    intro g
    exact (real_inner_comm _ _).trans ((he f g).trans (real_inner_comm _ _))
  exact ContinuousLinearMap.ext (congrFun (hd.equalizer T.continuous U.continuous h))

theorem p4Q2PZ37BCB_operator (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧
      DenseRange (fun f : D => I2[μ] f.val) ∧
      ∀ t : NNReal, ∃! T : Hil[μ] →L[ℝ] Hil[μ], ‖T‖ ≤ 1 ∧
      ∀ (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T (I2[μ] f.val)⟫_ℝ) := by
  obtain ⟨μ,hp,D,hi,hd,ht⟩ := p4Q2PZ37BCA_form beta hb
  letI : IsProbabilityMeasure μ := hp
  let e : D →ₗ[ℝ] Hil[μ] := (I2[μ] : Obs →L[ℝ] Hil[μ]).toLinearMap.comp D.val.toLinearMap
  have de : DenseRange e := p4Q2PZ37BCB_dense μ D hd
  refine ⟨μ,hp,D,hi,hd,de,?_⟩
  intro t
  obtain ⟨B,hB,hl,hn⟩ := ht t
  obtain ⟨T,hT,he⟩ := p4Q2PZ37BCB_extend e de B hl hn
  refine ⟨T,⟨hT,?_⟩,?_⟩
  · intro f g S A hs
    change Tendsto _ _ (𝓝 ⟪e g,T (e f)⟫_ℝ)
    rw [he]
    exact hB f g S A hs
  · intro U hu
    obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
    apply p4Q2PZ37BCB_unique e de
    intro f g
    exact (tendsto_nhds_unique (hu.2 f g S (fun _ => 1) hs)
      (hB f g S (fun _ => 1) hs)).trans (he f g).symm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCB_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCB_separate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCB_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCB_represent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCB_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCB_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCB_operator
