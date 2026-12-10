import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonStationaryLocalMismatchComparisonV5_PZ37AZC
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfluencePropagationV5_PZ37AYV
import Mathlib.Tactic

/-! Boundary-source separation for the actual Wilson Gibbs stationary
coupling, followed by the certified AYV finite influence propagation.
No finite disagreement assumption on exterior configurations. The
geometric comparison is conditional on the stated small-beta bound. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "P" => (Cfg × Cfg)
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Supp" => p4Q2PZ37AYE_support
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Single" => p4Q2PZ37AYY_single
local notation "Scan" => p4Q2PZ37AZA_scan
local notation "Nbr" => p4Q2PZ37AZC_neighbors
local notation "Bad" => p4Q2PZ37AZC_bad
local notation "C" => p4Q2PZ37AYU_influence
local notation "Q" => p4Q2PZ37AYV_rate
local notation "T" => p4Q2PZ37AYV_transfer
local notation "Reach" => p4Q2PZ37AYV_reach
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AZD_single_exterior_zero (beta : ℝ) (S : Finset IE)
    (A : Cfg) (f : IE) (hf : f ∉ S) :
    Single beta S A {U | U f ≠ A f} = 0 := by
  have hc : Continuous (Patch S A) := by
    have hm : Continuous (fun x : S → G => (A,x)) := continuous_const.prodMk continuous_id
    exact (p4Q2PZ37AYF_patch_cont S).comp hm
  have he : MeasurableSet {U : Cfg | U f ≠ A f} :=
    (isClosed_eq (continuous_apply f) continuous_const).isOpen_compl.measurableSet
  unfold p4Q2PZ37AYY_single
  rw [Measure.map_apply hc.measurable he]
  have hz : (Patch S A) ⁻¹' {U : Cfg | U f ≠ A f} = ∅ := by
    ext x
    simp [p4Q2PZ37AYF_patch,hf]
  rw [hz,measure_empty]

theorem p4Q2PZ37AZD_exterior_mismatch (beta : ℝ) (S : Finset IE)
    (A B : Cfg) (gamma : ProbabilityMeasure P)
    (hA : Measure.map Prod.fst (gamma : Measure P) = Single beta S A)
    (hB : Measure.map Prod.snd (gamma : Measure P) = Single beta S B)
    (f : IE) (hf : f ∉ S) :
    (gamma : Measure P) (Bad f) = if A f ≠ B f then 1 else 0 := by
  let mu : Measure P := gamma
  have hEa : MeasurableSet {U : Cfg | U f ≠ A f} :=
    (isClosed_eq (continuous_apply f) continuous_const).isOpen_compl.measurableSet
  have hEb : MeasurableSet {U : Cfg | U f ≠ B f} :=
    (isClosed_eq (continuous_apply f) continuous_const).isOpen_compl.measurableSet
  have ha : ∀ᵐ p ∂mu, p.1 f = A f := by
    apply ae_iff.mpr
    change mu (Prod.fst ⁻¹' {U : Cfg | U f ≠ A f}) = 0
    rw [← Measure.map_apply measurable_fst hEa,hA]
    exact p4Q2PZ37AZD_single_exterior_zero beta S A f hf
  have hb : ∀ᵐ p ∂mu, p.2 f = B f := by
    apply ae_iff.mpr
    change mu (Prod.snd ⁻¹' {U : Cfg | U f ≠ B f}) = 0
    rw [← Measure.map_apply measurable_snd hEb,hB]
    exact p4Q2PZ37AZD_single_exterior_zero beta S B f hf
  by_cases h : A f ≠ B f
  · rw [if_pos h]
    have he : Bad f =ᵐ[mu] (Set.univ : Set P) := by
      filter_upwards [ha,hb] with p hp hq
      apply propext
      change (p.1 f ≠ p.2 f) ↔ True
      rw [hp,hq]
      exact ⟨fun _ => trivial, fun _ => h⟩
    exact (measure_congr he).trans (measure_univ (μ := (gamma : Measure P)))
  · rw [if_neg h]
    have he : Bad f =ᵐ[mu] (∅ : Set P) := by
      filter_upwards [ha,hb] with p hp hq
      apply propext
      change (p.1 f ≠ p.2 f) ↔ False
      rw [hp,hq]
      exact ⟨h, False.elim⟩
    exact (measure_congr he).trans (measure_empty (μ := (gamma : Measure P)))

def p4Q2PZ37AZD_mismatch (gamma : ProbabilityMeasure P) (f : IE) : ℝ :=
  ((gamma : Measure P) (Bad f)).toReal
local notation "V" => p4Q2PZ37AZD_mismatch

theorem p4Q2PZ37AZD_mismatch_bounds (gamma : ProbabilityMeasure P) (f : IE) :
    0 ≤ V gamma f ∧ V gamma f ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  have h := ENNReal.toReal_mono (measure_ne_top (gamma : Measure P) Set.univ)
    (measure_mono (Set.subset_univ (Bad f)) (μ := (gamma : Measure P)))
  rw [measure_univ,ENNReal.toReal_one] at h
  exact h

theorem p4Q2PZ37AZD_real_exterior (beta : ℝ) (S : Finset IE)
    (A B : Cfg) (gamma : ProbabilityMeasure P)
    (hA : Measure.map Prod.fst (gamma : Measure P) = Single beta S A)
    (hB : Measure.map Prod.snd (gamma : Measure P) = Single beta S B)
    (f : IE) (hf : f ∉ S) :
    V gamma f = if A f ≠ B f then 1 else 0 := by
  unfold p4Q2PZ37AZD_mismatch
  rw [p4Q2PZ37AZD_exterior_mismatch beta S A B gamma hA hB f hf]
  by_cases h : A f ≠ B f
  · simp [h]
  · simp [h]

theorem p4Q2PZ37AZD_real_local (beta : ℝ)
    (gamma : ProbabilityMeasure P) (e : IE)
    (h : (gamma : Measure P) (Bad e) ≤
      ∑ f ∈ Nbr e, ENNReal.ofReal (C beta e f) * (gamma : Measure P) (Bad f)) :
    V gamma e ≤ ∑ f ∈ Nbr e, C beta e f * V gamma f := by
  have hf : ∀ f ∈ Nbr e,
      ENNReal.ofReal (C beta e f) * (gamma : Measure P) (Bad f) ≠ ∞ :=
    fun f _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (gamma : Measure P) (Bad f))
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hf) h
  rw [ENNReal.toReal_sum hf] at hr
  unfold p4Q2PZ37AZD_mismatch
  calc
    _ ≤ ∑ f ∈ Nbr e, (ENNReal.ofReal (C beta e f) * (gamma : Measure P) (Bad f)).toReal := hr
    _ = _ := Finset.sum_congr rfl (fun f _ =>
      ENNReal.toReal_ofReal_mul _ _ (p4Q2PZ37AYU_influence_bound beta e f).1)

def p4Q2PZ37AZD_interior (S : Finset IE) (gamma : ProbabilityMeasure P) (e : IE) : ℝ :=
  if e ∈ S then V gamma e else 0
local notation "W" => p4Q2PZ37AZD_interior

def p4Q2PZ37AZD_source (beta : ℝ) (S : Finset IE) (A B : Cfg) (e : IE) : ℝ :=
  if e ∈ S then ∑ f ∈ Nbr e, if f ∉ S ∧ A f ≠ B f then C beta e f else 0 else 0
local notation "U" => p4Q2PZ37AZD_source

def p4Q2PZ37AZD_boundary (S : Finset IE) (A B : Cfg) : Finset IE :=
  S.filter (fun e => ∃ f ∈ Nbr e, f ∉ S ∧ A f ≠ B f)
local notation "D" => p4Q2PZ37AZD_boundary

theorem p4Q2PZ37AZD_interior_bounds (S : Finset IE) (gamma : ProbabilityMeasure P) (e : IE) :
    0 ≤ W S gamma e ∧ W S gamma e ≤ 1 := by
  unfold p4Q2PZ37AZD_interior
  by_cases he : e ∈ S
  · rw [if_pos he]
    exact p4Q2PZ37AZD_mismatch_bounds gamma e
  · simp [he]

theorem p4Q2PZ37AZD_source_bounds (beta : ℝ) (S : Finset IE) (A B : Cfg) (e : IE) :
    0 ≤ U beta S A B e ∧ U beta S A B e ≤ Q beta := by
  unfold p4Q2PZ37AZD_source
  by_cases he : e ∈ S
  · rw [if_pos he]
    constructor
    · apply Finset.sum_nonneg
      intro f _
      by_cases h : f ∉ S ∧ A f ≠ B f
      · rw [if_pos h]
        exact (p4Q2PZ37AYU_influence_bound beta e f).1
      · rw [if_neg h]
    · calc
        _ ≤ ∑ f ∈ Nbr e, C beta e f := by
          apply Finset.sum_le_sum
          intro f _
          by_cases h : f ∉ S ∧ A f ≠ B f
          · rw [if_pos h]
          · rw [if_neg h]
            exact (p4Q2PZ37AYU_influence_bound beta e f).1
        _ ≤ Q beta := p4Q2PZ37AYU_row_bound beta e (Supp (Inc {e}))
  · rw [if_neg he]
    exact ⟨le_rfl,p4Q2PZ37AYV_rate_nonneg beta⟩

theorem p4Q2PZ37AZD_source_support (beta : ℝ) (S : Finset IE) (A B : Cfg)
    (e : IE) (he : e ∉ D S A B) : U beta S A B e = 0 := by
  unfold p4Q2PZ37AZD_source
  by_cases hs : e ∈ S
  · rw [if_pos hs]
    apply Finset.sum_eq_zero
    intro f hf
    have hn : ¬ (f ∉ S ∧ A f ≠ B f) := fun h =>
      he (Finset.mem_filter.mpr ⟨hs,⟨f,hf,h⟩⟩)
    rw [if_neg hn]
  · rw [if_neg hs]

theorem p4Q2PZ37AZD_interior_transfer (beta : ℝ) (S : Finset IE)
    (gamma : ProbabilityMeasure P) (e : IE) :
    (∑ f ∈ Nbr e, C beta e f * W S gamma f) ≤ T beta S (W S gamma) e := by
  have hsum : (∑ f ∈ Nbr e, C beta e f * W S gamma f) =
      ∑ f ∈ (Nbr e).filter (fun f => f ∈ S), C beta e f * W S gamma f := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : f ∈ S
    · rw [if_pos hf]
    · simp [p4Q2PZ37AZD_interior,hf]
  rw [hsum]
  unfold p4Q2PZ37AYV_transfer
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro f hf
    have hh := Finset.mem_filter.mp hf
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hh.1).1,hh.2⟩
  · intro f _ _
    exact mul_nonneg (p4Q2PZ37AYU_influence_bound beta e f).1
      (p4Q2PZ37AZD_interior_bounds S gamma f).1

theorem p4Q2PZ37AZD_comparison (beta : ℝ) (S : Finset IE)
    (A B : Cfg) (gamma : ProbabilityMeasure P)
    (hA : Measure.map Prod.fst (gamma : Measure P) = Single beta S A)
    (hB : Measure.map Prod.snd (gamma : Measure P) = Single beta S B)
    (hlocal : ∀ e ∈ S, (gamma : Measure P) (Bad e) ≤
      ∑ f ∈ Nbr e, ENNReal.ofReal (C beta e f) * (gamma : Measure P) (Bad f)) :
    ∀ e, W S gamma e ≤ U beta S A B e + T beta S (W S gamma) e := by
  intro e
  by_cases he : e ∈ S
  · have hp (f : IE) : C beta e f * V gamma f =
        (if f ∉ S ∧ A f ≠ B f then C beta e f else 0) + C beta e f * W S gamma f := by
      by_cases hf : f ∈ S
      · simp [p4Q2PZ37AZD_interior,hf]
      · rw [p4Q2PZ37AZD_real_exterior beta S A B gamma hA hB f hf]
        by_cases hab : A f ≠ B f
        · simp [p4Q2PZ37AZD_interior,hf,hab]
        · simp [p4Q2PZ37AZD_interior,hf,hab]
    have hs : (∑ f ∈ Nbr e, C beta e f * V gamma f) =
        U beta S A B e + ∑ f ∈ Nbr e, C beta e f * W S gamma f := by
      rw [p4Q2PZ37AZD_source,if_pos he,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun f _ => hp f)
    have h := p4Q2PZ37AZD_real_local beta gamma e (hlocal e he)
    rw [hs] at h
    have hw : W S gamma e = V gamma e := if_pos he
    rw [hw]
    exact h.trans (add_le_add (le_refl (U beta S A B e)) (p4Q2PZ37AZD_interior_transfer beta S gamma e))
  · have hw : W S gamma e = 0 := if_neg he
    rw [hw]
    exact add_nonneg (p4Q2PZ37AZD_source_bounds beta S A B e).1
      (p4Q2PZ37AYV_transfer_nonneg beta S (W S gamma)
        (fun f => (p4Q2PZ37AZD_interior_bounds S gamma f).1) e)

theorem p4Q2PZ37AZD_genuine_spatial_comparison (beta : ℝ) (S : Finset IE)
    (A B : Cfg) (hq : Q beta < 1) :
    ∃ gamma : ProbabilityMeasure P,
      (gamma : Measure P).bind (Scan beta S) = (gamma : Measure P) ∧
      Measure.map Prod.fst (gamma : Measure P) = Single beta S A ∧
      Measure.map Prod.snd (gamma : Measure P) = Single beta S B ∧
      ∀ (e : IE) (d : ℕ), e ∈ S → (∀ k < d, ¬ Reach S (D S A B) k e) →
        V gamma e ≤ (Q beta)^d * Q beta / (1-Q beta) := by
  obtain ⟨gamma,hstat,hA,hB,hl⟩ := p4Q2PZ37AZC_genuine_coupling_comparison beta S A B
  refine ⟨gamma,hstat,hA,hB,?_⟩
  intro e d he hr
  have h := p4Q2PZ37AYV_spatial_comparison beta S (D S A B)
    (U beta S A B) (W S gamma) (Q beta) 1
    (p4Q2PZ37AYV_rate_nonneg beta) (by norm_num)
    (fun f => (p4Q2PZ37AZD_source_bounds beta S A B f).2)
    (fun f => (p4Q2PZ37AZD_interior_bounds S gamma f).2)
    (p4Q2PZ37AZD_source_support beta S A B) hq
    (p4Q2PZ37AZD_comparison beta S A B gamma hA hB hl) d e hr
  simpa only [p4Q2PZ37AZD_interior,if_pos he] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_single_exterior_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_exterior_mismatch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_mismatch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_mismatch_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_real_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_real_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_interior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_source
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_interior_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_source_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_source_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_interior_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZD_genuine_spatial_comparison
