import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfluencePropagationV5_PZ37AYV
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! Exact common-density coupling for the genuine finite-block Wilson laws.
The local coupling has both original marginals, including zero residual mass.
Its mismatch is bounded by the actual AYU coefficients via finite telescoping.
No global Gibbs update, stationary joint law or continuum gap is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "H" => p4Q2PZ37AYF_haar
local notation "Rho" => p4Q2PZ37AYT_density
local notation "Law" => p4Q2PZ37AYT_law
local notation "WD" => p4Q2PZ37AYJ_weighted
local notation "C" => p4Q2PZ37AYU_influence
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AYW_density_nonneg (beta : ℝ) (D : Finset IE) (A : Cfg)
    (x : D → G) : 0 ≤ Rho beta D A x :=
  (p4Q2PZ37AYT_delta_bounds beta D).1.le.trans (p4Q2PZ37AYT_density_lower beta D A x)

theorem p4Q2PZ37AYW_density_cont (beta : ℝ) (D : Finset IE) (A : Cfg) :
    Continuous (Rho beta D A) := by
  unfold p4Q2PZ37AYT_density
  have hw : Continuous (fun y : D → G =>
      p4Q2PZ37AYF_weight beta D (p4Q2PZ37AYF_patch D A y)) :=
    (p4Q2PZ37AYF_weight_cont beta D).comp
      ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
  exact hw.div_const (p4Q2PZ37AYF_average D (p4Q2PZ37AYF_weight beta D) A)

def p4Q2PZ37AYW_overlap (beta : ℝ) (D : Finset IE) (A B : Cfg) (x : D → G) : ℝ :=
  min (Rho beta D A x) (Rho beta D B x)
local notation "O" => p4Q2PZ37AYW_overlap

theorem p4Q2PZ37AYW_overlap_cont (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    Continuous (O beta D A B) :=
  (p4Q2PZ37AYW_density_cont beta D A).min (p4Q2PZ37AYW_density_cont beta D B)

theorem p4Q2PZ37AYW_overlap_nonneg (beta : ℝ) (D : Finset IE) (A B : Cfg)
    (x : D → G) : 0 ≤ O beta D A B x :=
  le_min (p4Q2PZ37AYW_density_nonneg beta D A x) (p4Q2PZ37AYW_density_nonneg beta D B x)

def p4Q2PZ37AYW_mass (beta : ℝ) (D : Finset IE) (A B : Cfg) : ℝ :=
  ∫ x, O beta D A B x ∂H D
local notation "M" => p4Q2PZ37AYW_mass

theorem p4Q2PZ37AYW_mass_symm (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    M beta D A B = M beta D B A := by
  unfold p4Q2PZ37AYW_mass p4Q2PZ37AYW_overlap
  simp only [min_comm]

theorem p4Q2PZ37AYW_mass_bounds (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    0 ≤ M beta D A B ∧ M beta D A B ≤ 1 := by
  letI := p4Q2PZ37AYF_haar_probability D
  have ho : Integrable (O beta D A B) (H D) :=
    (p4Q2PZ37AYW_overlap_cont beta D A B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ha : Integrable (Rho beta D A) (H D) :=
    (p4Q2PZ37AYW_density_cont beta D A).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨integral_nonneg (p4Q2PZ37AYW_overlap_nonneg beta D A B),?_⟩
  rw [← p4Q2PZ37AYT_density_integral beta D A]
  exact integral_mono ho ha (fun x => min_le_left _ _)

def p4Q2PZ37AYW_residual (beta : ℝ) (D : Finset IE) (A B : Cfg) (x : D → G) : ℝ :=
  Rho beta D A x - O beta D A B x
local notation "R" => p4Q2PZ37AYW_residual

theorem p4Q2PZ37AYW_residual_nonneg (beta : ℝ) (D : Finset IE) (A B : Cfg)
    (x : D → G) : 0 ≤ R beta D A B x :=
  sub_nonneg.mpr (min_le_left _ _)

theorem p4Q2PZ37AYW_residual_cont (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    Continuous (R beta D A B) :=
  (p4Q2PZ37AYW_density_cont beta D A).sub (p4Q2PZ37AYW_overlap_cont beta D A B)

theorem p4Q2PZ37AYW_residual_integral (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    (∫ x, R beta D A B x ∂H D) = 1 - M beta D A B := by
  letI := p4Q2PZ37AYF_haar_probability D
  have ha : Integrable (Rho beta D A) (H D) :=
    (p4Q2PZ37AYW_density_cont beta D A).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ho : Integrable (O beta D A B) (H D) :=
    (p4Q2PZ37AYW_overlap_cont beta D A B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AYW_residual p4Q2PZ37AYW_mass
  rw [integral_sub ha ho,p4Q2PZ37AYT_density_integral]

theorem p4Q2PZ37AYW_mass_single (beta : ℝ) (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) :
    p4Q2PZ37AYU_floor beta e f ≤ M beta {e} A B := by
  let D : Finset IE := {e}
  letI := p4Q2PZ37AYF_haar_probability D
  have hb : Integrable (Rho beta D B) (H D) :=
    (p4Q2PZ37AYW_density_cont beta D B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ho : Integrable (O beta D A B) (H D) :=
    (p4Q2PZ37AYW_overlap_cont beta D A B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hb.const_mul (p4Q2PZ37AYU_floor beta e f)) ho (fun x =>
    le_min (p4Q2PZ37AYU_density_compare beta e f A B hAB x)
      (mul_le_of_le_one_left (p4Q2PZ37AYW_density_nonneg beta D B x)
        (p4Q2PZ37AYU_floor_bounds beta e f).2))
  rw [integral_const_mul,p4Q2PZ37AYT_density_integral,mul_one] at h
  exact h

theorem p4Q2PZ37AYW_gap_triangle (beta : ℝ) (D : Finset IE) (A B Z : Cfg) :
    1 - M beta D A Z ≤ (1 - M beta D A B) + (1 - M beta D B Z) := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hi (U V : Cfg) : Integrable (R beta D U V) (H D) :=
    (p4Q2PZ37AYW_residual_cont beta D U V).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp (x : D → G) : R beta D A Z x ≤ R beta D A B x + R beta D B Z x := by
    unfold p4Q2PZ37AYW_residual p4Q2PZ37AYW_overlap
    rcases le_total (Rho beta D A x) (Rho beta D B x) with h₁|h₁ <;>
      rcases le_total (Rho beta D B x) (Rho beta D Z x) with h₂|h₂ <;>
      rcases le_total (Rho beta D A x) (Rho beta D Z x) with h₃|h₃ <;>
      simp only [min_eq_left, min_eq_right, h₁,h₂,h₃] <;> linarith
  have h := integral_mono (hi A Z) ((hi A B).add (hi B Z)) hp
  change (∫ x, R beta D A Z x ∂H D) ≤
    (∫ x, R beta D A B x + R beta D B Z x ∂H D) at h
  rw [integral_add (hi A B) (hi B Z),p4Q2PZ37AYW_residual_integral,
    p4Q2PZ37AYW_residual_integral,p4Q2PZ37AYW_residual_integral] at h
  exact h

theorem p4Q2PZ37AYW_gap_telescope (beta : ℝ) (e : IE) (F : Finset IE)
    (A B : Cfg) (hAB : ∀ f, f ∉ F → A f = B f) :
    1 - M beta {e} A B ≤ ∑ f ∈ F, C beta e f := by
  induction F using Finset.induction_on generalizing A B with
  | empty =>
    have heq : A = B := funext (fun f => hAB f (by simp))
    subst B
    have hm : M beta {e} A A = 1 := by
      unfold p4Q2PZ37AYW_mass p4Q2PZ37AYW_overlap
      simp only [min_self,p4Q2PZ37AYT_density_integral]
    simp [hm]
  | insert f F hf ih =>
    let Z : Cfg := fun g => if g = f then B g else A g
    have hAZ : ∀ g : IE, g ≠ f → A g = Z g := by
      intro g hg
      simp [Z,hg]
    have hZB : ∀ g : IE, g ∉ F → Z g = B g := by
      intro g hg
      by_cases hgf : g = f
      · simp [Z,hgf]
      · exact (if_neg hgf).trans (hAB g (by simp [hgf,hg]))
    have h1 : 1 - M beta {e} A Z ≤ C beta e f :=
      sub_le_sub_left (p4Q2PZ37AYW_mass_single beta e f A Z hAZ) 1
    rw [Finset.sum_insert hf]
    exact (p4Q2PZ37AYW_gap_triangle beta {e} A Z B).trans
      (add_le_add h1 (ih Z B hZB))

def p4Q2PZ37AYW_commonMeasure (beta : ℝ) (D : Finset IE) (A B : Cfg) : Measure (D → G) :=
  WD (H D) (O beta D A B)
local notation "CM" => p4Q2PZ37AYW_commonMeasure

def p4Q2PZ37AYW_residualMeasure (beta : ℝ) (D : Finset IE) (A B : Cfg) : Measure (D → G) :=
  WD (H D) (R beta D A B)
local notation "RM" => p4Q2PZ37AYW_residualMeasure

theorem p4Q2PZ37AYW_common_symm (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    CM beta D A B = CM beta D B A := by
  unfold p4Q2PZ37AYW_commonMeasure p4Q2PZ37AYW_overlap
  simp only [min_comm]

theorem p4Q2PZ37AYW_residual_mass (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    RM beta D A B Set.univ = ENNReal.ofReal (1 - M beta D A B) := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hi : Integrable (R beta D A B) (H D) :=
    (p4Q2PZ37AYW_residual_cont beta D A B).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AYW_residualMeasure p4Q2PZ37AYJ_weighted
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (p4Q2PZ37AYW_residual_nonneg beta D A B)),
    p4Q2PZ37AYW_residual_integral]

theorem p4Q2PZ37AYW_split (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    Law beta D A = CM beta D A B + RM beta D A B := by
  unfold p4Q2PZ37AYT_law p4Q2PZ37AYW_commonMeasure p4Q2PZ37AYW_residualMeasure
    p4Q2PZ37AYJ_weighted
  rw [← withDensity_add_left ((p4Q2PZ37AYW_overlap_cont beta D A B).measurable.ennreal_ofReal)]
  congr 1
  funext x
  change ENNReal.ofReal (Rho beta D A x) =
    ENNReal.ofReal (O beta D A B x) + ENNReal.ofReal (R beta D A B x)
  rw [← ENNReal.ofReal_add (p4Q2PZ37AYW_overlap_nonneg beta D A B x)
    (p4Q2PZ37AYW_residual_nonneg beta D A B x)]
  congr 1
  unfold p4Q2PZ37AYW_residual
  ring

def p4Q2PZ37AYW_offDiagonal (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    Measure ((D → G) × (D → G)) :=
  let t := ENNReal.ofReal (1 - M beta D A B)
  if t = 0 then 0 else t⁻¹ • (RM beta D A B).prod (RM beta D B A)
local notation "Off" => p4Q2PZ37AYW_offDiagonal

theorem p4Q2PZ37AYW_off_marginals (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    Measure.map Prod.fst (Off beta D A B) = RM beta D A B ∧
      Measure.map Prod.snd (Off beta D A B) = RM beta D B A := by
  let t := ENNReal.ofReal (1 - M beta D A B)
  have ha : RM beta D A B Set.univ = t := p4Q2PZ37AYW_residual_mass beta D A B
  have hb : RM beta D B A Set.univ = t := by
    rw [p4Q2PZ37AYW_residual_mass,p4Q2PZ37AYW_mass_symm beta D B A]
  have ht : t ≠ ∞ := ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure (RM beta D A B) := ⟨ha.trans_lt (lt_top_iff_ne_top.mpr ht)⟩
  letI : IsFiniteMeasure (RM beta D B A) := ⟨hb.trans_lt (lt_top_iff_ne_top.mpr ht)⟩
  change Measure.map Prod.fst (if t = 0 then 0 else t⁻¹ •
      (RM beta D A B).prod (RM beta D B A)) = RM beta D A B ∧
    Measure.map Prod.snd (if t = 0 then 0 else t⁻¹ •
      (RM beta D A B).prod (RM beta D B A)) = RM beta D B A
  by_cases h : t = 0
  · have hA := Measure.measure_univ_eq_zero.mp (ha.trans h)
    have hB := Measure.measure_univ_eq_zero.mp (hb.trans h)
    simp only [if_pos h,Measure.map_zero,hA,hB,and_self]
  · rw [if_neg h]
    constructor
    · rw [Measure.map_smul,Measure.map_fst_prod,hb,smul_smul,ENNReal.inv_mul_cancel h ht,one_smul]
    · rw [Measure.map_smul,Measure.map_snd_prod,ha,smul_smul,ENNReal.inv_mul_cancel h ht,one_smul]

def p4Q2PZ37AYW_coupling (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    Measure ((D → G) × (D → G)) :=
  Measure.map (fun x : D → G => (x,x)) (CM beta D A B) + Off beta D A B
local notation "Coupling" => p4Q2PZ37AYW_coupling

theorem p4Q2PZ37AYW_coupling_marginals (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    Measure.map Prod.fst (Coupling beta D A B) = Law beta D A ∧
      Measure.map Prod.snd (Coupling beta D A B) = Law beta D B := by
  have h := p4Q2PZ37AYW_off_marginals beta D A B
  have hd : Measurable (fun x : D → G => (x,x)) := measurable_id.prodMk measurable_id
  unfold p4Q2PZ37AYW_coupling
  constructor
  · rw [Measure.map_add _ _ measurable_fst,Measure.map_map measurable_fst hd,h.1]
    change Measure.map id (CM beta D A B) + RM beta D A B = Law beta D A
    rw [Measure.map_id,← p4Q2PZ37AYW_split]
  · rw [Measure.map_add _ _ measurable_snd,Measure.map_map measurable_snd hd,h.2]
    change Measure.map id (CM beta D A B) + RM beta D B A = Law beta D B
    rw [Measure.map_id,p4Q2PZ37AYW_common_symm beta D A B,← p4Q2PZ37AYW_split]

theorem p4Q2PZ37AYW_coupling_probability (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    IsProbabilityMeasure (Coupling beta D A B) := by
  letI := p4Q2PZ37AYT_law_probability beta D A
  constructor
  have h := congrArg (fun m : Measure (D → G) => m Set.univ)
    (p4Q2PZ37AYW_coupling_marginals beta D A B).1
  change (Measure.map Prod.fst (Coupling beta D A B)) Set.univ =
    Law beta D A Set.univ at h
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
  have hLaw : Law beta D A Set.univ = 1 := measure_univ
  exact h.trans hLaw

theorem p4Q2PZ37AYW_mismatch (beta : ℝ) (D : Finset IE) (A B : Cfg) :
    Coupling beta D A B {p | p.1 ≠ p.2} ≤ ENNReal.ofReal (1 - M beta D A B) := by
  let E : Set ((D → G) × (D → G)) := {p | p.1 ≠ p.2}
  have he : MeasurableSet E := (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  have hd : Measurable (fun x : D → G => (x,x)) := measurable_id.prodMk measurable_id
  have hp : (fun x : D → G => (x,x)) ⁻¹' E = ∅ := by
    ext x
    simp [E]
  have ho := congrArg (fun m : Measure (D → G) => m Set.univ)
    (p4Q2PZ37AYW_off_marginals beta D A B).1
  change (Measure.map Prod.fst (Off beta D A B)) Set.univ =
    RM beta D A B Set.univ at ho
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,
    p4Q2PZ37AYW_residual_mass] at ho
  change Coupling beta D A B E ≤ ENNReal.ofReal (1 - M beta D A B)
  unfold p4Q2PZ37AYW_coupling
  rw [Measure.add_apply,Measure.map_apply hd he,hp,measure_empty,zero_add,← ho]
  exact measure_mono (Set.subset_univ E)

theorem p4Q2PZ37AYW_single_mismatch (beta : ℝ) (e f : IE) (A B : Cfg)
    (hAB : ∀ g : IE, g ≠ f → A g = B g) :
    Coupling beta {e} A B {p | p.1 ≠ p.2} ≤ ENNReal.ofReal (C beta e f) :=
  (p4Q2PZ37AYW_mismatch beta {e} A B).trans
    (ENNReal.ofReal_le_ofReal (sub_le_sub_left (p4Q2PZ37AYW_mass_single beta e f A B hAB) 1))

theorem p4Q2PZ37AYW_finite_mismatch (beta : ℝ) (e : IE) (F : Finset IE)
    (A B : Cfg) (hAB : ∀ f, f ∉ F → A f = B f) :
    Coupling beta {e} A B {p | p.1 ≠ p.2} ≤ ENNReal.ofReal (∑ f ∈ F, C beta e f) :=
  (p4Q2PZ37AYW_mismatch beta {e} A B).trans
    (ENNReal.ofReal_le_ofReal (p4Q2PZ37AYW_gap_telescope beta e F A B hAB))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_density_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_density_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_overlap_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_overlap_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_mass_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_mass_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_residual_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_residual_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_residual_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_mass_single
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_gap_triangle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_gap_telescope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_commonMeasure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_residualMeasure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_common_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_residual_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_offDiagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_off_marginals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_coupling
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_coupling_marginals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_coupling_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_mismatch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_single_mismatch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYW_finite_mismatch
