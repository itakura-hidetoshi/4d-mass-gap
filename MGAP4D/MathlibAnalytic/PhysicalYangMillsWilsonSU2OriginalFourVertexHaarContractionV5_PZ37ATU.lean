import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalConnectedPathHaarContractionV5_PZ37ATS
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalHaarFourthMomentV5_PZ37ATT
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATU R2A: genuine SU(2) character fourth moment from ATT and ADT, then actual connected-path vertex contraction with fixed spectators and the full Haar average. The four factors share the same vertex variable. No claim of arbitrary network contraction or a volume-uniform spectral estimate. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATU_two_pos : 0 < (2 : ℕ) := by decide

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Cfg" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceConfiguration
local notation "Mu" => periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
local notation "K" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonal
local notation "Phys" => PeriodicHypercubicEvenSpecialUnitaryTransferWordPhysicalHilbert
local notation "Emb" => periodicHypercubicEvenSpecialUnitaryPhysicalExcitationL2LinearIsometry
local notation "Step" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonalTransferOperator
local notation "Raw" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2
local notation "Kernel" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel
local notation "L" => periodicHypercubicEvenSpatialSliceLinkList
local notation "NK" => p4Q2PZ37ARA_normalizedKernel
local notation "h2" => p4Q2PZ37ATU_two_pos

local instance p4Q2PZ37ATU_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATU_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATU_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATU_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATU_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATU_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATU_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATU_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATU_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATU_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00








local notation "GaugeT" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
local notation "GT" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform
local notation "Vtx" => PeriodicHypercubicEvenSpatialSliceVertex
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Shift" => periodicHypercubicEvenSpatialSliceShift
local notation "Nu" => p4Q2PZ37ATM_gaugeHaar
local notation "Avg" => p4Q2PZ37ATO_averageRight
local notation "W" => periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight
local notation "eta" => normalizedCompactHaar G
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "SG" => p4Q2PZ37ATR_single
local notation "Act" => p4Q2PZ37ATR_action
local notation "VA" => p4Q2PZ37ATR_vertexAverage

local instance p4Q2PZ37ATU_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37ATU_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)


local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Conn" => p4Q2PZ37ATS_connected
local notation "Word" => p4Q2PZ37ATS_word

/-- The original normalized Wilson character and ADR coordinates coincide
in the relative presentation, by the already certified ADT trace bridge. -/
theorem p4Q2PZ37ATU_relative_inner (a b : G) :
    chi (a⁻¹*b) = inner ℝ (V a) (V b) := by
  calc
    _ = specialUnitaryNormalizedTraceRelativeKernel 2 a b := by
      rw [specialUnitaryNormalizedTraceRelativeKernel_eq_scaled]
      change 1 - (1 - (Matrix.trace ((a⁻¹*b : G) : Mat)).re / (2 : ℝ)) =
        (1 / (2 : ℝ)) * (Matrix.trace ((a⁻¹*b : G) : Mat)).re
      ring
    _ = _ := p4Q2PZ37ADT_originalRelativeTrace_eq_sphereInner a b

theorem p4Q2PZ37ATU_incoming_relative (x u : G) :
    chi (x*u⁻¹) = chi (x⁻¹*u) := by
  have h := p4Q2PZ35D5_originalCharacter_inv (x*u⁻¹)
  rw [mul_inv_rev, inv_inv] at h
  calc
    _ = chi (u*x⁻¹) := h.symm
    _ = _ := p4Q2PZ35D5_originalCharacter_mul_comm u x⁻¹

theorem p4Q2PZ37ATU_outgoing_relative (y u : G) :
    chi (u*y) = chi ((y⁻¹)⁻¹*u) := by
  rw [inv_inv]
  exact p4Q2PZ35D5_originalCharacter_mul_comm u y

/-- Four relative characters integrated over ONE actual Haar variable. -/
theorem p4Q2PZ37ATU_relative_four (a b c d : G) :
    (∫ u : G, chi (a⁻¹*u)*chi (b⁻¹*u)*chi (c⁻¹*u)*chi (d⁻¹*u) ∂eta) =
      (chi (a⁻¹*b)*chi (c⁻¹*d) + chi (a⁻¹*c)*chi (b⁻¹*d) +
        chi (a⁻¹*d)*chi (b⁻¹*c))/24 := by
  simp_rw [p4Q2PZ37ATU_relative_inner]
  exact p4Q2PZ37ATT_linear_fourth (V a) (V b) (V c) (V d)

/-- All three real tensor pairings, including the same-side contraction. -/
def p4Q2PZ37ATU_contracted (x₁ x₂ y₁ y₂ : G) : ℝ :=
  (chi (x₁⁻¹*x₂)*chi (y₁*y₂⁻¹) +
    chi (x₁*y₁)*chi (x₂*y₂) + chi (x₁*y₂)*chi (x₂*y₁))/24
local notation "R" => p4Q2PZ37ATU_contracted

theorem p4Q2PZ37ATU_mixed_four (x₁ x₂ y₁ y₂ : G) :
    (∫ u : G, chi (x₁*u⁻¹)*chi (x₂*u⁻¹)*chi (u*y₁)*chi (u*y₂) ∂eta) =
      R x₁ x₂ y₁ y₂ := by
  have h := p4Q2PZ37ATU_relative_four x₁ x₂ y₁⁻¹ y₂⁻¹
  simp only [inv_inv] at h
  have hp (x y : G) : chi (x⁻¹*y⁻¹) = chi (x*y) := by
    simpa only [inv_inv] using (p4Q2PZ37ATU_incoming_relative x y⁻¹).symm
  rw [hp x₁ y₁, hp x₂ y₂, hp x₁ y₂, hp x₂ y₁] at h
  calc
    _ = ∫ u : G, chi (x₁⁻¹*u)*chi (x₂⁻¹*u)*chi (y₁*u)*chi (y₂*u) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change chi (x₁*u⁻¹)*chi (x₂*u⁻¹)*chi (u*y₁)*chi (u*y₂) =
        chi (x₁⁻¹*u)*chi (x₂⁻¹*u)*chi (y₁*u)*chi (y₂*u)
      rw [p4Q2PZ37ATU_incoming_relative x₁ u,
        p4Q2PZ37ATU_incoming_relative x₂ u,
        p4Q2PZ35D5_originalCharacter_mul_comm u y₁,
        p4Q2PZ35D5_originalCharacter_mul_comm u y₂]
    _ = _ := h

/-- Literal connected paths; the two incoming sources and two outgoing
targets are off the averaged vertex. Internal paths may overlap. -/
theorem p4Q2PZ37ATU_vertex_contract (H : ℕ) (es₁ es₂ fs₁ fs₂ : List (Link H))
    (s₁ s₂ v t₁ t₂ : Vtx H)
    (he₁ : Conn H s₁ v es₁) (he₂ : Conn H s₂ v es₂)
    (hf₁ : Conn H v t₁ fs₁) (hf₂ : Conn H v t₂ fs₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (A : Cfg H 2) :
    VA H v (fun B => chi (Word H B es₁)*chi (Word H B es₂)*
      chi (Word H B fs₁)*chi (Word H B fs₂)) A =
      R (Word H A es₁) (Word H A es₂) (Word H A fs₁) (Word H A fs₂) := by
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ u : G, chi (Word H A es₁*u⁻¹)*chi (Word H A es₂*u⁻¹)*
        chi (u*Word H A fs₁)*chi (u*Word H A fs₂) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change chi (Word H (Act H v u A) es₁)*chi (Word H (Act H v u A) es₂)*
        chi (Word H (Act H v u A) fs₁)*chi (Word H (Act H v u A) fs₂) = _
      rw [p4Q2PZ37ATS_word_incoming H es₁ s₁ v he₁ hs₁ u A,
        p4Q2PZ37ATS_word_incoming H es₂ s₂ v he₂ hs₂ u A,
        p4Q2PZ37ATS_word_outgoing H fs₁ v t₁ hf₁ ht₁ u A,
        p4Q2PZ37ATS_word_outgoing H fs₂ v t₂ hf₂ ht₂ u A]
    _ = _ := p4Q2PZ37ATU_mixed_four _ _ _ _

/-- An invariant spectator may be kept without factorizing any other
variable of the interacting physical kernel. -/
theorem p4Q2PZ37ATU_vertex_spectator (H : ℕ) (es₁ es₂ fs₁ fs₂ : List (Link H))
    (s₁ s₂ v t₁ t₂ : Vtx H)
    (he₁ : Conn H s₁ v es₁) (he₂ : Conn H s₂ v es₂)
    (hf₁ : Conn H v t₁ fs₁) (hf₂ : Conn H v t₂ fs₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (F : Cfg H 2 → ℝ) (hF : ∀ u B, F (Act H v u B) = F B) (A : Cfg H 2) :
    VA H v (fun B => F B*(chi (Word H B es₁)*chi (Word H B es₂)*
      chi (Word H B fs₁)*chi (Word H B fs₂))) A =
      F A*R (Word H A es₁) (Word H A es₂) (Word H A fs₁) (Word H A fs₂) := by
  rw [p4Q2PZ37ATS_vertexAverage_mul_fixed H v F _ hF A,
    p4Q2PZ37ATU_vertex_contract H es₁ es₂ fs₁ fs₂ s₁ s₂ v t₁ t₂
      he₁ he₂ hf₁ hf₂ hs₁ hs₂ ht₁ ht₂ A]

theorem p4Q2PZ37ATU_vertex_weighted (H : ℕ) (beta : ℝ)
    (es₁ es₂ fs₁ fs₂ : List (Link H)) (s₁ s₂ v t₁ t₂ : Vtx H)
    (he₁ : Conn H s₁ v es₁) (he₂ : Conn H s₂ v es₂)
    (hf₁ : Conn H v t₁ fs₁) (hf₂ : Conn H v t₂ fs₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (A : Cfg H 2) :
    VA H v (fun B => W H 2 beta B*(chi (Word H B es₁)*chi (Word H B es₂)*
      chi (Word H B fs₁)*chi (Word H B fs₂))) A =
      W H 2 beta A*R (Word H A es₁) (Word H A es₂) (Word H A fs₁) (Word H A fs₂) := by
  have hw (u : G) (B : Cfg H 2) : W H 2 beta (Act H v u B) = W H 2 beta B :=
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta (SG H v u) B
  exact p4Q2PZ37ATU_vertex_spectator H es₁ es₂ fs₁ fs₂ s₁ s₂ v t₁ t₂
    he₁ he₂ hf₁ hf₂ hs₁ hs₂ ht₁ ht₂ (W H 2 beta) hw A

private theorem p4Q2PZ37ATU_chi_cont : Continuous chi :=
  continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)

/-- Full averaging accepts the exact locally contracted integrand, provided
the spectator is continuous and fixed by the averaged vertex action. -/
theorem p4Q2PZ37ATU_full_spectator (H : ℕ) (es₁ es₂ fs₁ fs₂ : List (Link H))
    (s₁ s₂ v t₁ t₂ : Vtx H)
    (he₁ : Conn H s₁ v es₁) (he₂ : Conn H s₂ v es₂)
    (hf₁ : Conn H v t₁ fs₁) (hf₂ : Conn H v t₂ fs₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (F : Cfg H 2 → ℝ) (hF : ∀ u B, F (Act H v u B) = F B)
    (hcF : Continuous F) (A : Cfg H 2) :
    Avg H (fun B => F B*(chi (Word H B es₁)*chi (Word H B es₂)*
      chi (Word H B fs₁)*chi (Word H B fs₂))) A =
      Avg H (fun B => F B*R (Word H B es₁) (Word H B es₂)
        (Word H B fs₁) (Word H B fs₂)) A := by
  let f : Cfg H 2 → ℝ := fun B => F B*(chi (Word H B es₁)*chi (Word H B es₂)*
    chi (Word H B fs₁)*chi (Word H B fs₂))
  have hc (es : List (Link H)) : Continuous (fun B : Cfg H 2 => chi (Word H B es)) :=
    p4Q2PZ37ATU_chi_cont.comp (p4Q2PZ37ATS_word_continuous H es)
  have hcf : Continuous f := hcF.mul ((((hc es₁).mul (hc es₂)).mul (hc fs₁)).mul (hc fs₂))
  have hh : VA H v f = fun B => F B*R (Word H B es₁) (Word H B es₂)
      (Word H B fs₁) (Word H B fs₂) :=
    funext (p4Q2PZ37ATU_vertex_spectator H es₁ es₂ fs₁ fs₂ s₁ s₂ v t₁ t₂
      he₁ he₂ hf₁ hf₂ hs₁ hs₂ ht₁ ht₂ F hF)
  calc
    _ = Avg H (VA H v f) A := (p4Q2PZ37ATR_global_after_local H v f hcf A).symm
    _ = _ := congrArg (fun k : Cfg H 2 → ℝ => Avg H k A) hh

theorem p4Q2PZ37ATU_full_weighted (H : ℕ) (beta : ℝ)
    (es₁ es₂ fs₁ fs₂ : List (Link H)) (s₁ s₂ v t₁ t₂ : Vtx H)
    (he₁ : Conn H s₁ v es₁) (he₂ : Conn H s₂ v es₂)
    (hf₁ : Conn H v t₁ fs₁) (hf₂ : Conn H v t₂ fs₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (A : Cfg H 2) :
    Avg H (fun B => W H 2 beta B*(chi (Word H B es₁)*chi (Word H B es₂)*
      chi (Word H B fs₁)*chi (Word H B fs₂))) A =
      Avg H (fun B => W H 2 beta B*R (Word H B es₁) (Word H B es₂)
        (Word H B fs₁) (Word H B fs₂)) A := by
  have hw (u : G) (B : Cfg H 2) : W H 2 beta (Act H v u B) = W H 2 beta B :=
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta (SG H v u) B
  exact p4Q2PZ37ATU_full_spectator H es₁ es₂ fs₁ fs₂ s₁ s₂ v t₁ t₂
    he₁ he₂ hf₁ hf₂ hs₁ hs₂ ht₁ ht₂ (W H 2 beta) hw
    (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_continuous H 2 beta) A

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_relative_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_incoming_relative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_outgoing_relative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_relative_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_contracted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_mixed_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_vertex_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_vertex_spectator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_vertex_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_full_spectator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATU_full_weighted
