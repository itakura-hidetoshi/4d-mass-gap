import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonMarginalMeasuresMutualInformationV5_PZ37AYJ
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic

/-! Finite-volume Wilson free energy relative to normalized product Haar.
The real-valued functional is defined on the finite-KL domain. Its exact
variational identity, minimizer and equality criterion require no coupling
threshold. No information scaling limit or Hamiltonian gap is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Cfg" => fun n : ℕ => (Edge n → G)
local notation "Haar" => normalizedCompactHaar G
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G
local notation "H" => p4Q2PZ37AYA_haar
local notation "Mu" => p4Q2PZ37AYA_gibbs
local notation "ExpArg" => p4Q2PZ37AYA_exponent

variable (n : ℕ) [NeZero n]

def p4Q2PZ37AYK_energy (beta : ℝ) (U : Cfg n) : ℝ :=
  beta * p4Q2PZ37AWJ_action U
local notation "E" => p4Q2PZ37AYK_energy

theorem p4Q2PZ37AYK_exponent_eq (beta : ℝ) :
    ExpArg n beta = fun U => -E n beta U := by
  funext U
  unfold p4Q2PZ37AYA_exponent p4Q2PZ37AYK_energy
  ring

theorem p4Q2PZ37AYK_energy_cont (beta : ℝ) : Continuous (E n beta) := by
  have h : Continuous (fun U : Cfg n => p4Q2PZ37AWJ_action U) := by
    simp_rw [p4Q2PZ37AWJ_action_eq]
    exact continuous_const.sub p4Q2PZ37AWJ_total_cont
  exact continuous_const.mul h

theorem p4Q2PZ37AYK_energy_integrable (beta : ℝ)
    (nu : Measure (Cfg n)) [IsFiniteMeasure nu] : Integrable (E n beta) nu :=
  (p4Q2PZ37AYK_energy_cont n beta).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37AYK_exponent_integrable (beta : ℝ)
    (nu : Measure (Cfg n)) [IsFiniteMeasure nu] : Integrable (ExpArg n beta) nu := by
  rw [p4Q2PZ37AYK_exponent_eq]
  exact (p4Q2PZ37AYK_energy_integrable n beta nu).neg

theorem p4Q2PZ37AYK_exp_integrable (beta : ℝ) :
    Integrable (fun U => Real.exp (ExpArg n beta U)) (H n) :=
  p4Q2PZ37AYA_weight_integrable n beta

def p4Q2PZ37AYK_partition (beta : ℝ) : ℝ :=
  ∫ U, Real.exp (ExpArg n beta U) ∂(H n)
local notation "Z" => p4Q2PZ37AYK_partition

theorem p4Q2PZ37AYK_partition_pos (beta : ℝ) : 0 < Z n beta := by
  letI := p4Q2PZ37AYA_haar_probability n
  exact integral_exp_pos (p4Q2PZ37AYK_exp_integrable n beta)

theorem p4Q2PZ37AYK_partition_energy (beta : ℝ) :
    Z n beta = ∫ U, Real.exp (-E n beta U) ∂(H n) := by
  unfold p4Q2PZ37AYK_partition
  rw [p4Q2PZ37AYK_exponent_eq]

theorem p4Q2PZ37AYK_gibbs_ac (beta : ℝ) : Mu n beta ≪ H n :=
  tilted_absolutelyContinuous (H n) (ExpArg n beta)

theorem p4Q2PZ37AYK_haar_ac (beta : ℝ) : H n ≪ Mu n beta :=
  absolutelyContinuous_tilted (p4Q2PZ37AYK_exp_integrable n beta)

theorem p4Q2PZ37AYK_llr_transport (beta : ℝ)
    (nu : Measure (Cfg n)) [IsProbabilityMeasure nu] (hnu : nu ≪ H n) :
    llr nu (Mu n beta) =ᵐ[nu] fun U =>
      llr nu (H n) U + E n beta U + Real.log (Z n beta) := by
  letI := p4Q2PZ37AYA_haar_probability n
  have h := llr_tilted_right (f := ExpArg n beta) hnu
    (p4Q2PZ37AYK_exp_integrable n beta)
  change llr nu (Mu n beta) =ᵐ[nu] _ at h
  filter_upwards [h] with U hU
  change llr nu (Mu n beta) U =
    -(ExpArg n beta U) + Real.log (Z n beta) + llr nu (H n) U at hU
  rw [hU, p4Q2PZ37AYK_exponent_eq]
  ring

theorem p4Q2PZ37AYK_kl_finite_transport (beta : ℝ)
    (nu : Measure (Cfg n)) [IsProbabilityMeasure nu]
    (hnu : klDiv nu (H n) ≠ ⊤) : klDiv nu (Mu n beta) ≠ ⊤ := by
  letI := p4Q2PZ37AYA_haar_probability n
  have h := klDiv_ne_top_iff.mp hnu
  have hi := integrable_llr_tilted_right (f := ExpArg n beta) h.1
    (p4Q2PZ37AYK_exponent_integrable n beta nu) h.2
    (p4Q2PZ37AYK_exp_integrable n beta)
  exact klDiv_ne_top (h.1.trans (p4Q2PZ37AYK_haar_ac n beta)) hi

theorem p4Q2PZ37AYK_kl_finite_iff (beta : ℝ)
    (nu : Measure (Cfg n)) [IsProbabilityMeasure nu] :
    klDiv nu (H n) ≠ ⊤ ↔ klDiv nu (Mu n beta) ≠ ⊤ := by
  constructor
  · exact p4Q2PZ37AYK_kl_finite_transport n beta nu
  · intro hnu
    letI := p4Q2PZ37AYA_haar_probability n
    letI := p4Q2PZ37AYA_gibbs_probability n beta
    have h := klDiv_ne_top_iff.mp hnu
    have ha : nu ≪ H n := h.1.trans (p4Q2PZ37AYK_gibbs_ac n beta)
    have ht := p4Q2PZ37AYK_llr_transport n beta nu ha
    have heq : llr nu (H n) =ᵐ[nu] fun U =>
        llr nu (Mu n beta) U - E n beta U - Real.log (Z n beta) := by
      filter_upwards [ht] with U hU
      linarith
    exact klDiv_ne_top ha ((integrable_congr heq).2
      ((h.2.sub (p4Q2PZ37AYK_energy_integrable n beta nu)).sub (integrable_const _)))

theorem p4Q2PZ37AYK_gibbs_kl_finite (beta : ℝ) :
    klDiv (Mu n beta) (H n) ≠ ⊤ := by
  letI := p4Q2PZ37AYA_gibbs_probability n beta
  exact (p4Q2PZ37AYK_kl_finite_iff n beta (Mu n beta)).2 (by simp)

-- The subtype excludes infinite KL before conversion to real values.
def p4Q2PZ37AYK_freeEnergy (beta : ℝ)
    (nu : {m : Measure (Cfg n) // klDiv m (H n) ≠ ⊤}) : ℝ :=
  (∫ U, E n beta U ∂nu.val) + (klDiv nu.val (H n)).toReal
local notation "F" => p4Q2PZ37AYK_freeEnergy

def p4Q2PZ37AYK_gibbsFinite (beta : ℝ) :
    {m : Measure (Cfg n) // klDiv m (H n) ≠ ⊤} :=
  ⟨Mu n beta, p4Q2PZ37AYK_gibbs_kl_finite n beta⟩
local notation "GF" => p4Q2PZ37AYK_gibbsFinite

theorem p4Q2PZ37AYK_variational_identity (beta : ℝ)
    (nu : Measure (Cfg n)) [IsProbabilityMeasure nu] (hnu : klDiv nu (H n) ≠ ⊤) :
    F n beta ⟨nu,hnu⟩ =
      -Real.log (Z n beta) + (klDiv nu (Mu n beta)).toReal := by
  letI := p4Q2PZ37AYA_haar_probability n
  letI := p4Q2PZ37AYA_gibbs_probability n beta
  have h := klDiv_ne_top_iff.mp hnu
  have hg := klDiv_ne_top_iff.mp (p4Q2PZ37AYK_kl_finite_transport n beta nu hnu)
  have hi := integral_llr_tilted_right (f := ExpArg n beta) h.1
    (p4Q2PZ37AYK_exponent_integrable n beta nu)
    (p4Q2PZ37AYK_exp_integrable n beta) h.2
  change (∫ U, llr nu (Mu n beta) U ∂nu) =
    (∫ U, llr nu (H n) U ∂nu) - (∫ U, ExpArg n beta U ∂nu) +
      Real.log (Z n beta) at hi
  rw [p4Q2PZ37AYK_exponent_eq, integral_neg] at hi
  have hm : nu Set.univ = (H n) Set.univ := by simp
  have hm' : nu Set.univ = (Mu n beta) Set.univ := by simp
  unfold p4Q2PZ37AYK_freeEnergy
  rw [toReal_klDiv_of_measure_eq h.1 hm, toReal_klDiv_of_measure_eq hg.1 hm']
  linarith

theorem p4Q2PZ37AYK_gibbs_value (beta : ℝ) :
    F n beta (GF n beta) = -Real.log (Z n beta) := by
  letI := p4Q2PZ37AYA_gibbs_probability n beta
  have h := p4Q2PZ37AYK_variational_identity n beta (Mu n beta)
    (p4Q2PZ37AYK_gibbs_kl_finite n beta)
  simpa [p4Q2PZ37AYK_gibbsFinite] using h

theorem p4Q2PZ37AYK_free_energy_gap (beta : ℝ)
    (nu : Measure (Cfg n)) [IsProbabilityMeasure nu] (hnu : klDiv nu (H n) ≠ ⊤) :
    F n beta ⟨nu,hnu⟩ - F n beta (GF n beta) =
      (klDiv nu (Mu n beta)).toReal := by
  rw [p4Q2PZ37AYK_variational_identity, p4Q2PZ37AYK_gibbs_value]
  ring

theorem p4Q2PZ37AYK_minimality (beta : ℝ)
    (nu : Measure (Cfg n)) [IsProbabilityMeasure nu] (hnu : klDiv nu (H n) ≠ ⊤) :
    F n beta (GF n beta) ≤ F n beta ⟨nu,hnu⟩ := by
  have h := p4Q2PZ37AYK_free_energy_gap n beta nu hnu
  have hn : 0 ≤ (klDiv nu (Mu n beta)).toReal := ENNReal.toReal_nonneg
  linarith

theorem p4Q2PZ37AYK_equality_iff (beta : ℝ)
    (nu : Measure (Cfg n)) [IsProbabilityMeasure nu] (hnu : klDiv nu (H n) ≠ ⊤) :
    F n beta ⟨nu,hnu⟩ = F n beta (GF n beta) ↔ nu = Mu n beta := by
  letI := p4Q2PZ37AYA_gibbs_probability n beta
  have hf := p4Q2PZ37AYK_kl_finite_transport n beta nu hnu
  have hg := p4Q2PZ37AYK_free_energy_gap n beta nu hnu
  constructor
  · intro he
    have hz : (klDiv nu (Mu n beta)).toReal = 0 := by linarith
    have hz' : klDiv nu (Mu n beta) = 0 := by
      calc
        _ = ENNReal.ofReal (klDiv nu (Mu n beta)).toReal :=
          (ENNReal.ofReal_toReal hf).symm
        _ = 0 := by rw [hz]; simp
    exact klDiv_eq_zero_iff.mp hz'
  · intro he
    have hz : klDiv nu (Mu n beta) = 0 := klDiv_eq_zero_iff.mpr he
    rw [hz, ENNReal.toReal_zero] at hg
    linarith

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_exponent_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_energy_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_energy_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_exponent_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_exp_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_partition_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_partition_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_gibbs_ac
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_haar_ac
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_llr_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_kl_finite_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_kl_finite_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_gibbs_kl_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_freeEnergy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_gibbsFinite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_variational_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_gibbs_value
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_free_energy_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_minimality
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYK_equality_iff
