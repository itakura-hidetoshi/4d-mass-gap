import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonL1ContractionV5_PZ37BAX
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic

/-! Uncertified BAY candidate: dense linear inclusion and genuine Wilson L1 extension.
The time parameter is nonnegative. No positivity, mass preservation, semigroup law,
or entropy limit is claimed in this first candidate. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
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
local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "T" => p4Q2PZ37BAA_semigroup
local notation "J" => p4Q2PZ37BAX_toL1
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bayProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAY_toL1_ae (mu : Measure Cfg) [IsFiniteMeasure mu] (u : H mu) :
    J mu u =ᵐ[mu] u := by
  exact ((Lp.memLp u).integrable (by norm_num)).coeFn_toL1

def p4Q2PZ37BAY_inclusion (mu : Measure Cfg) [IsFiniteMeasure mu] :
    H mu →ₗ[ℝ] L mu where
  toFun := J mu
  map_add' u v := by
    apply Lp.ext
    filter_upwards [p4Q2PZ37BAY_toL1_ae mu (u+v),
      p4Q2PZ37BAY_toL1_ae mu u, p4Q2PZ37BAY_toL1_ae mu v,
      Lp.coeFn_add u v, Lp.coeFn_add (J mu u) (J mu v)] with U huv hu hv h2 h1
    change J mu (u+v) U = (u+v) U at huv
    change J mu u U = u U at hu
    change J mu v U = v U at hv
    change (u+v) U = u U + v U at h2
    change (J mu u + J mu v) U = J mu u U + J mu v U at h1
    exact huv.trans (h2.trans (by rw [h1,hu,hv]))
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [p4Q2PZ37BAY_toL1_ae mu (c • u),
      p4Q2PZ37BAY_toL1_ae mu u, Lp.coeFn_smul c u,
      Lp.coeFn_smul c (J mu u)] with U hcu hu h2 h1
    change J mu (c • u) U = (c • u) U at hcu
    change J mu u U = u U at hu
    change (c • u) U = c • u U at h2
    change (c • J mu u) U = c • J mu u U at h1
    exact hcu.trans (h2.trans (by rw [RingHom.id_apply, h1, hu]))

local notation "E" => p4Q2PZ37BAY_inclusion

theorem p4Q2PZ37BAY_inclusion_apply (mu : Measure Cfg) [IsFiniteMeasure mu] (u : H mu) :
    E mu u = J mu u := rfl

theorem p4Q2PZ37BAY_inclusion_dense (mu : Measure Cfg) [IsFiniteMeasure mu] :
    DenseRange (E mu) := by
  have hd : DenseRange ((↑) : Lp.simpleFunc ℝ (1 : ℝ≥0∞) mu → L mu) :=
    Lp.simpleFunc.denseRange (by norm_num)
  intro v
  apply closure_mono _ (hd v)
  rintro _ ⟨s,rfl⟩
  let q := Lp.simpleFunc.toSimpleFunc s
  have hq : MemLp q (2 : ℝ≥0∞) mu := SimpleFunc.memLp_of_isFiniteMeasure q 2 mu
  let w : H mu := hq.toLp q
  refine ⟨w, ?_⟩
  apply Lp.ext
  rw [p4Q2PZ37BAY_inclusion_apply]
  filter_upwards [p4Q2PZ37BAY_toL1_ae mu w, hq.coeFn_toLp,
    Lp.simpleFunc.toSimpleFunc_eq_toFun s] with U h1 h2 h3
  exact h1.trans (h2.trans h3)

def p4Q2PZ37BAY_semigroupL1 (beta : ℝ) (S : Finset IE) (A : Cfg) (t : NNReal) :
    L (Single beta S A) →L[ℝ] L (Single beta S A) :=
  ((E (Single beta S A)).comp (T beta S A (t : ℝ)).toLinearMap).extendOfNorm
    (E (Single beta S A))

local notation "T1" => p4Q2PZ37BAY_semigroupL1

theorem p4Q2PZ37BAY_semigroupL1_agrees (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : NNReal) (u : H (Single beta S A)) :
    T1 beta S A t (E (Single beta S A) u) =
      E (Single beta S A) (T beta S A (t : ℝ) u) := by
  unfold p4Q2PZ37BAY_semigroupL1
  apply LinearMap.extendOfNorm_eq (p4Q2PZ37BAY_inclusion_dense _)
  refine ⟨1, fun v => ?_⟩
  simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    p4Q2PZ37BAY_inclusion_apply, one_mul] using
      p4Q2PZ37BAX_semigroup_L1_contract beta S A (t : ℝ) t.coe_nonneg v

theorem p4Q2PZ37BAY_semigroupL1_contract (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : NNReal) (u : L (Single beta S A)) :
    ‖T1 beta S A t u‖ ≤ ‖u‖ := by
  unfold p4Q2PZ37BAY_semigroupL1
  simpa only [one_mul] using
    (LinearMap.norm_extendOfNorm_apply_le
      (f := (E (Single beta S A)).comp (T beta S A (t : ℝ)).toLinearMap)
      (p4Q2PZ37BAY_inclusion_dense (Single beta S A)) 1
      (fun v => by
        simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          p4Q2PZ37BAY_inclusion_apply, one_mul] using
          p4Q2PZ37BAX_semigroup_L1_contract beta S A (t : ℝ) t.coe_nonneg v) u)

theorem p4Q2PZ37BAY_semigroupL1_unique (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : NNReal) (F : L (Single beta S A) →L[ℝ] L (Single beta S A))
    (hF : ∀ u : H (Single beta S A), F (E (Single beta S A) u) =
      E (Single beta S A) (T beta S A (t : ℝ) u)) :
    T1 beta S A t = F := by
  unfold p4Q2PZ37BAY_semigroupL1
  apply LinearMap.extendOfNorm_unique (p4Q2PZ37BAY_inclusion_dense _) 1
  · intro v
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      p4Q2PZ37BAY_inclusion_apply, one_mul] using
        p4Q2PZ37BAX_semigroup_L1_contract beta S A (t : ℝ) t.coe_nonneg v
  · apply LinearMap.ext
    intro v
    exact hF v

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAY_toL1_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAY_inclusion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAY_inclusion_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAY_inclusion_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAY_semigroupL1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAY_semigroupL1_agrees
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAY_semigroupL1_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAY_semigroupL1_unique
