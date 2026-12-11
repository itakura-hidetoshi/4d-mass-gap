import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonL2GeneratorCenteredCoercivityV5_PZ37AZU
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Tactic

/-! Restrict the actual finite-volume Wilson heat-bath generator to the
closed mean-zero Gibbs L2 submodule constructed in AZU. Transfer its
coercivity to the real Banach-algebra spectrum by proving invertibility
of every scalar shift below the uniform threshold. No eigenbasis or
finite-dimensional assumption, no physical Hamiltonian, and no
continuum Yang-Mills mass gap is assumed or asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace NNReal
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
local notation "Gen" => p4Q2PZ37AZU_generator
local notation "Centered" => p4Q2PZ37AZU_centered
local notation "Dir2" => p4Q2PZ37AZQ_dirichletL2
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance azvProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37AZV_centered_complete (beta : ℝ) (S : Finset IE) (A : Cfg) :
    CompleteSpace (Centered beta S A) :=
  (p4Q2PZ37AZU_centered_closed beta S A).completeSpace_coe

local instance azvCenteredComplete (beta : ℝ) (S : Finset IE) (A : Cfg) :
    CompleteSpace (Centered beta S A) :=
  p4Q2PZ37AZV_centered_complete beta S A

def p4Q2PZ37AZV_restrictedGenerator (beta : ℝ) (S : Finset IE) (A : Cfg) :
    Centered beta S A →L[ℝ] Centered beta S A :=
  ((Gen beta S A).comp (Centered beta S A).subtypeL).codRestrict
    (Centered beta S A) (fun u => p4Q2PZ37AZU_generator_mem_centered beta S A u)
local notation "Res" => p4Q2PZ37AZV_restrictedGenerator

def p4Q2PZ37AZV_positiveGenerator (beta : ℝ) (S : Finset IE) (A : Cfg) :
    Centered beta S A →L[ℝ] Centered beta S A :=
  -Res beta S A
local notation "Pos" => p4Q2PZ37AZV_positiveGenerator

theorem p4Q2PZ37AZV_restrictedGenerator_coe (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : Centered beta S A) :
    (Res beta S A u : H (Single beta S A)) = Gen beta S A u :=
  rfl

theorem p4Q2PZ37AZV_positiveGenerator_coe (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : Centered beta S A) :
    (Pos beta S A u : H (Single beta S A)) = -Gen beta S A u :=
  rfl

theorem p4Q2PZ37AZV_positiveGenerator_symmetric (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u v : Centered beta S A) :
    ⟪Pos beta S A u,v⟫_ℝ = ⟪u,Pos beta S A v⟫_ℝ := by
  change ⟪-Gen beta S A (u : H (Single beta S A)),(v : H (Single beta S A))⟫_ℝ =
    ⟪(u : H (Single beta S A)),-Gen beta S A (v : H (Single beta S A))⟫_ℝ
  rw [inner_neg_left,inner_neg_right,p4Q2PZ37AZU_generator_inner_symmetric]

theorem p4Q2PZ37AZV_positiveGenerator_adjoint (beta : ℝ) (S : Finset IE) (A : Cfg) :
    (Pos beta S A).adjoint = Pos beta S A := by
  apply LinearMap.IsSymmetric.clm_adjoint_eq
  intro u v
  exact p4Q2PZ37AZV_positiveGenerator_symmetric beta S A u v

theorem p4Q2PZ37AZV_positiveGenerator_energy (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : Centered beta S A) :
    ⟪u,Pos beta S A u⟫_ℝ = Dir2 beta S A u := by
  change ⟪(u : H (Single beta S A)),-Gen beta S A (u : H (Single beta S A))⟫_ℝ = _
  exact p4Q2PZ37AZU_generator_energy beta S A u

theorem p4Q2PZ37AZV_positiveGenerator_nonnegative (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : Centered beta S A) :
    0 ≤ ⟪u,Pos beta S A u⟫_ℝ := by
  change 0 ≤ ⟪(u : H (Single beta S A)),-Gen beta S A (u : H (Single beta S A))⟫_ℝ
  rw [inner_neg_right]
  exact neg_nonneg.mpr (p4Q2PZ37AZU_generator_nonpositive beta S A u)

theorem p4Q2PZ37AZV_positiveGenerator_coercivity (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (u : Centered beta S A) :
    (1-72*|beta|)*‖u‖^2 ≤ ⟪Pos beta S A u,u⟫_ℝ := by
  rw [real_inner_comm]
  change (1-72*|beta|)*‖(u : H (Single beta S A))‖^2 ≤
    ⟪(u : H (Single beta S A)),-Gen beta S A (u : H (Single beta S A))⟫_ℝ
  exact p4Q2PZ37AZU_volume_uniform_coercivity beta S hS hb A u u.property

theorem p4Q2PZ37AZV_gap_positive (beta : ℝ) (hb : |beta| < 1/72) :
    0 < 1-72*|beta| := by
  linarith

theorem p4Q2PZ37AZV_shift_inner (beta : ℝ) (S : Finset IE) (A : Cfg)
    (r : ℝ) (u : Centered beta S A) :
    ⟪(algebraMap ℝ (Centered beta S A →L[ℝ] Centered beta S A) r -
      Pos beta S A) u,u⟫_ℝ =
      r*‖u‖^2 - ⟪Pos beta S A u,u⟫_ℝ := by
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.algebraMap_apply]
  exact (show
    ⟪r • (u : H (Single beta S A)) - (Pos beta S A u : H (Single beta S A)),
      (u : H (Single beta S A))⟫_ℝ =
    r*‖(u : H (Single beta S A))‖^2 -
      ⟪(Pos beta S A u : H (Single beta S A)),(u : H (Single beta S A))⟫_ℝ by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq])

theorem p4Q2PZ37AZV_below_gap_isUnit (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (r : ℝ) (hr : r < 1-72*|beta|) :
    IsUnit (algebraMap ℝ (Centered beta S A →L[ℝ] Centered beta S A) r -
      Pos beta S A) := by
  let c : ℝ≥0 := ⟨1-72*|beta|-r,sub_nonneg.mpr (le_of_lt hr)⟩
  have hc : 0 < c := by
    exact_mod_cast (sub_pos.mpr hr : 0 < 1-72*|beta|-r)
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
    (algebraMap ℝ (Centered beta S A →L[ℝ] Centered beta S A) r - Pos beta S A) hc ?_
  intro u
  have h := p4Q2PZ37AZV_positiveGenerator_coercivity beta S hS hb A u
  calc
    ‖u‖^2*(c : ℝ) = (1-72*|beta|)*‖u‖^2-r*‖u‖^2 := by
      change ‖u‖^2*(1-72*|beta|-r) = _
      ring
    _ ≤ ⟪Pos beta S A u,u⟫_ℝ-r*‖u‖^2 := sub_le_sub_right h _
    _ = -⟪(algebraMap ℝ (Centered beta S A →L[ℝ] Centered beta S A) r -
        Pos beta S A) u,u⟫_ℝ := by
      rw [p4Q2PZ37AZV_shift_inner]
      ring
    _ ≤ _ := by
      rw [Real.norm_eq_abs]
      exact neg_le_abs _

theorem p4Q2PZ37AZV_below_gap_not_mem_spectrum (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg)
    (r : ℝ) (hr : r < 1-72*|beta|) :
    r ∉ spectrum ℝ (Pos beta S A) :=
  spectrum.notMem_iff.mpr (p4Q2PZ37AZV_below_gap_isUnit beta S hS hb A r hr)

theorem p4Q2PZ37AZV_real_spectrum_lower (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg) :
    spectrum ℝ (Pos beta S A) ⊆ Set.Ici (1-72*|beta|) := by
  intro r hr
  change 1-72*|beta| ≤ r
  by_contra! h
  exact p4Q2PZ37AZV_below_gap_not_mem_spectrum beta S hS hb A r h hr

theorem p4Q2PZ37AZV_zero_not_mem_real_spectrum (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| < 1/72) (A : Cfg) :
    (0 : ℝ) ∉ spectrum ℝ (Pos beta S A) :=
  p4Q2PZ37AZV_below_gap_not_mem_spectrum beta S hS hb A 0
    (p4Q2PZ37AZV_gap_positive beta hb)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_centered_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_restrictedGenerator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_positiveGenerator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_restrictedGenerator_coe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_positiveGenerator_coe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_positiveGenerator_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_positiveGenerator_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_positiveGenerator_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_positiveGenerator_nonnegative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_positiveGenerator_coercivity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_gap_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_shift_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_below_gap_isUnit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_below_gap_not_mem_spectrum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_real_spectrum_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZV_zero_not_mem_real_spectrum
