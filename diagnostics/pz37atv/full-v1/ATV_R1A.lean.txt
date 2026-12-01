import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalFourVertexHaarContractionV5_PZ37ATU
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATV R1A: genuine directed path words, reversal and endpoint-typed joining, exact two and four vertex contraction closed in the resulting oriented path expressions, and spectator/full-average insertion. Each path is generated from an actual connected lattice path, not an arbitrary replacement holonomy. No arbitrary network termination or uniform spectral claim. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATV_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATV_two_pos

local instance p4Q2PZ37ATV_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATV_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATV_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATV_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATV_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATV_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATV_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATV_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATV_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATV_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ATV_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37ATV_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)


local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Conn" => p4Q2PZ37ATS_connected
local notation "Word" => p4Q2PZ37ATS_word


/-- Every object is built from a certified genuine directed lattice path
by reversal and joining at a matching endpoint. -/
inductive p4Q2PZ37ATV_Path (H : ℕ) : Vtx H → Vtx H → Type where
  | forward (s t : Vtx H) (es : List (Link H)) (he : Conn H s t es) :
      p4Q2PZ37ATV_Path H s t
  | reverse (s t : Vtx H) (p : p4Q2PZ37ATV_Path H s t) :
      p4Q2PZ37ATV_Path H t s
  | join (s v t : Vtx H) (p : p4Q2PZ37ATV_Path H s v)
      (q : p4Q2PZ37ATV_Path H v t) : p4Q2PZ37ATV_Path H s t

local notation "Pth" => p4Q2PZ37ATV_Path

def p4Q2PZ37ATV_rev (H : ℕ) {s t : Vtx H} (p : Pth H s t) : Pth H t s :=
  .reverse s t p
local notation "Rev" => p4Q2PZ37ATV_rev

def p4Q2PZ37ATV_join (H : ℕ) {s v t : Vtx H} (p : Pth H s v)
    (q : Pth H v t) : Pth H s t := .join s v t p q
local notation "Join" => p4Q2PZ37ATV_join

def p4Q2PZ37ATV_hol (H : ℕ) (A : Cfg H 2) {s t : Vtx H} :
    Pth H s t → G
  | .forward _ _ es _ => Word H A es
  | .reverse _ _ p => (p4Q2PZ37ATV_hol H A p)⁻¹
  | .join _ _ _ p q => p4Q2PZ37ATV_hol H A p * p4Q2PZ37ATV_hol H A q
local notation "Hol" => p4Q2PZ37ATV_hol

theorem p4Q2PZ37ATV_hol_rev (H : ℕ) {s t : Vtx H} (p : Pth H s t)
    (A : Cfg H 2) : Hol H A (Rev H p) = (Hol H A p)⁻¹ := rfl

theorem p4Q2PZ37ATV_hol_join (H : ℕ) {s v t : Vtx H} (p : Pth H s v)
    (q : Pth H v t) (A : Cfg H 2) :
    Hol H A (Join H p q) = Hol H A p * Hol H A q := rfl

theorem p4Q2PZ37ATV_hol_continuous (H : ℕ) {s t : Vtx H} (p : Pth H s t) :
    Continuous (fun A : Cfg H 2 => Hol H A p) := by
  induction p with
  | forward s t es he => exact p4Q2PZ37ATS_word_continuous H es
  | reverse s t p ih => exact ih.inv
  | join s v t p q ihp ihq => exact ihp.mul ihq

theorem p4Q2PZ37ATV_hol_covariant (H : ℕ) {s t : Vtx H} (p : Pth H s t)
    (g : GaugeT H 2) (A : Cfg H 2) :
    Hol H (GT H 2 g A) p = g s * Hol H A p * (g t)⁻¹ := by
  induction p with
  | forward s t es he => exact p4Q2PZ37ATS_word_covariant H es s t he g A
  | reverse s t p ih =>
    change (Hol H (GT H 2 g A) p)⁻¹ = g t * (Hol H A p)⁻¹ * (g s)⁻¹
    rw [ih]
    group
  | join s v t p q ihp ihq =>
    change Hol H (GT H 2 g A) p * Hol H (GT H 2 g A) q =
      g s * (Hol H A p * Hol H A q) * (g t)⁻¹
    rw [ihp,ihq]
    group

private theorem p4Q2PZ37ATV_single_self (H : ℕ) (v : Vtx H) (u : G) :
    SG H v u v = u := by
  unfold p4Q2PZ37ATR_single
  exact if_pos rfl

private theorem p4Q2PZ37ATV_single_other (H : ℕ) (v s : Vtx H) (u : G)
    (hs : s ≠ v) : SG H v u s = 1 := by
  unfold p4Q2PZ37ATR_single
  exact if_neg hs

theorem p4Q2PZ37ATV_incoming (H : ℕ) {s v : Vtx H} (p : Pth H s v)
    (hs : s ≠ v) (u : G) (A : Cfg H 2) :
    Hol H (Act H v u A) p = Hol H A p*u⁻¹ := by
  change Hol H (GT H 2 (SG H v u) A) p = _
  rw [p4Q2PZ37ATV_hol_covariant H p (SG H v u) A,
    p4Q2PZ37ATV_single_other H v s u hs,p4Q2PZ37ATV_single_self,one_mul]

theorem p4Q2PZ37ATV_outgoing (H : ℕ) {v t : Vtx H} (p : Pth H v t)
    (ht : t ≠ v) (u : G) (A : Cfg H 2) :
    Hol H (Act H v u A) p = u*Hol H A p := by
  change Hol H (GT H 2 (SG H v u) A) p = _
  rw [p4Q2PZ37ATV_hol_covariant H p (SG H v u) A,
    p4Q2PZ37ATV_single_self,p4Q2PZ37ATV_single_other H v t u ht,inv_one,mul_one]

theorem p4Q2PZ37ATV_off (H : ℕ) {s t : Vtx H} (p : Pth H s t)
    (v : Vtx H) (hs : s ≠ v) (ht : t ≠ v) (u : G) (A : Cfg H 2) :
    Hol H (Act H v u A) p = Hol H A p := by
  change Hol H (GT H 2 (SG H v u) A) p = _
  rw [p4Q2PZ37ATV_hol_covariant H p (SG H v u) A,
    p4Q2PZ37ATV_single_other H v s u hs,p4Q2PZ37ATV_single_other H v t u ht,
    inv_one,one_mul,mul_one]

def p4Q2PZ37ATV_char (H : ℕ) {s t : Vtx H} (p : Pth H s t)
    (A : Cfg H 2) : ℝ := chi (Hol H A p)
local notation "Ch" => p4Q2PZ37ATV_char

theorem p4Q2PZ37ATV_char_rev (H : ℕ) {s t : Vtx H} (p : Pth H s t)
    (A : Cfg H 2) : Ch H (Rev H p) A = Ch H p A := by
  change chi ((Hol H A p)⁻¹) = chi (Hol H A p)
  exact p4Q2PZ35D5_originalCharacter_inv _

theorem p4Q2PZ37ATV_char_continuous (H : ℕ) {s t : Vtx H} (p : Pth H s t) :
    Continuous (Ch H p) := by
  have hc : Continuous chi := continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)
  exact hc.comp (p4Q2PZ37ATV_hol_continuous H p)

theorem p4Q2PZ37ATV_char_off (H : ℕ) {s t : Vtx H} (p : Pth H s t)
    (v : Vtx H) (hs : s ≠ v) (ht : t ≠ v) (u : G) (A : Cfg H 2) :
    Ch H p (Act H v u A) = Ch H p A := by
  unfold p4Q2PZ37ATV_char
  rw [p4Q2PZ37ATV_off H p v hs ht u A]

theorem p4Q2PZ37ATV_two_closed (H : ℕ) {s v t : Vtx H}
    (p : Pth H s v) (q : Pth H v t) (hs : s ≠ v) (ht : t ≠ v) (A : Cfg H 2) :
    VA H v (fun B => Ch H p B*Ch H q B) A = (1/4 : ℝ)*Ch H (Join H p q) A := by
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ u : G, chi (Hol H A p*u⁻¹)*chi (u*Hol H A q) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change chi (Hol H (Act H v u A) p)*chi (Hol H (Act H v u A) q) = _
      rw [p4Q2PZ37ATV_incoming H p hs u A,p4Q2PZ37ATV_outgoing H q ht u A]
    _ = _ := p4Q2PZ37ATR_character_contract (Hol H A p) (Hol H A q)

/-- The three terms are all products of actual oriented path characters.
The same-side term uses an actual reversed path on each side. -/
def p4Q2PZ37ATV_pairSum (H : ℕ) {s₁ s₂ v t₁ t₂ : Vtx H}
    (p₁ : Pth H s₁ v) (p₂ : Pth H s₂ v) (q₁ : Pth H v t₁) (q₂ : Pth H v t₂)
    (A : Cfg H 2) : ℝ :=
  (Ch H (Join H p₁ (Rev H p₂)) A*Ch H (Join H (Rev H q₁) q₂) A +
    Ch H (Join H p₁ q₁) A*Ch H (Join H p₂ q₂) A +
    Ch H (Join H p₁ q₂) A*Ch H (Join H p₂ q₁) A)/24
local notation "Pair" => p4Q2PZ37ATV_pairSum

theorem p4Q2PZ37ATV_pairSum_eq (H : ℕ) {s₁ s₂ v t₁ t₂ : Vtx H}
    (p₁ : Pth H s₁ v) (p₂ : Pth H s₂ v) (q₁ : Pth H v t₁) (q₂ : Pth H v t₂)
    (A : Cfg H 2) :
    Pair H p₁ p₂ q₁ q₂ A =
      p4Q2PZ37ATU_contracted (Hol H A p₁) (Hol H A p₂) (Hol H A q₁) (Hol H A q₂) := by
  unfold p4Q2PZ37ATV_pairSum p4Q2PZ37ATV_char p4Q2PZ37ATU_contracted
  simp only [p4Q2PZ37ATV_hol_join,p4Q2PZ37ATV_hol_rev]
  rw [p4Q2PZ37ATU_incoming_relative (Hol H A p₁) (Hol H A p₂),
    ← p4Q2PZ37ATU_incoming_relative (Hol H A q₁) (Hol H A q₂)]

theorem p4Q2PZ37ATV_four_closed (H : ℕ) {s₁ s₂ v t₁ t₂ : Vtx H}
    (p₁ : Pth H s₁ v) (p₂ : Pth H s₂ v) (q₁ : Pth H v t₁) (q₂ : Pth H v t₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (A : Cfg H 2) :
    VA H v (fun B => Ch H p₁ B*Ch H p₂ B*Ch H q₁ B*Ch H q₂ B) A =
      Pair H p₁ p₂ q₁ q₂ A := by
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ u : G, chi (Hol H A p₁*u⁻¹)*chi (Hol H A p₂*u⁻¹)*
        chi (u*Hol H A q₁)*chi (u*Hol H A q₂) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change chi (Hol H (Act H v u A) p₁)*chi (Hol H (Act H v u A) p₂)*
        chi (Hol H (Act H v u A) q₁)*chi (Hol H (Act H v u A) q₂) = _
      rw [p4Q2PZ37ATV_incoming H p₁ hs₁ u A,p4Q2PZ37ATV_incoming H p₂ hs₂ u A,
        p4Q2PZ37ATV_outgoing H q₁ ht₁ u A,p4Q2PZ37ATV_outgoing H q₂ ht₂ u A]
    _ = _ := (p4Q2PZ37ATU_mixed_four _ _ _ _).trans
      (p4Q2PZ37ATV_pairSum_eq H p₁ p₂ q₁ q₂ A).symm

/-- No output path has the eliminated vertex as an endpoint. -/
theorem p4Q2PZ37ATV_pairSum_fixed (H : ℕ) {s₁ s₂ v t₁ t₂ : Vtx H}
    (p₁ : Pth H s₁ v) (p₂ : Pth H s₂ v) (q₁ : Pth H v t₁) (q₂ : Pth H v t₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (u : G) (A : Cfg H 2) :
    Pair H p₁ p₂ q₁ q₂ (Act H v u A) = Pair H p₁ p₂ q₁ q₂ A := by
  unfold p4Q2PZ37ATV_pairSum
  rw [p4Q2PZ37ATV_char_off H (Join H p₁ (Rev H p₂)) v hs₁ hs₂ u A,
    p4Q2PZ37ATV_char_off H (Join H (Rev H q₁) q₂) v ht₁ ht₂ u A,
    p4Q2PZ37ATV_char_off H (Join H p₁ q₁) v hs₁ ht₁ u A,
    p4Q2PZ37ATV_char_off H (Join H p₂ q₂) v hs₂ ht₂ u A,
    p4Q2PZ37ATV_char_off H (Join H p₁ q₂) v hs₁ ht₂ u A,
    p4Q2PZ37ATV_char_off H (Join H p₂ q₁) v hs₂ ht₁ u A]

theorem p4Q2PZ37ATV_four_spectator (H : ℕ) {s₁ s₂ v t₁ t₂ : Vtx H}
    (p₁ : Pth H s₁ v) (p₂ : Pth H s₂ v) (q₁ : Pth H v t₁) (q₂ : Pth H v t₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (F : Cfg H 2 → ℝ) (hF : ∀ u B, F (Act H v u B) = F B) (A : Cfg H 2) :
    VA H v (fun B => F B*(Ch H p₁ B*Ch H p₂ B*Ch H q₁ B*Ch H q₂ B)) A =
      F A*Pair H p₁ p₂ q₁ q₂ A := by
  rw [p4Q2PZ37ATS_vertexAverage_mul_fixed H v F _ hF A,
    p4Q2PZ37ATV_four_closed H p₁ p₂ q₁ q₂ hs₁ hs₂ ht₁ ht₂ A]

theorem p4Q2PZ37ATV_four_full (H : ℕ) {s₁ s₂ v t₁ t₂ : Vtx H}
    (p₁ : Pth H s₁ v) (p₂ : Pth H s₂ v) (q₁ : Pth H v t₁) (q₂ : Pth H v t₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (F : Cfg H 2 → ℝ) (hF : ∀ u B, F (Act H v u B) = F B)
    (hcF : Continuous F) (A : Cfg H 2) :
    Avg H (fun B => F B*(Ch H p₁ B*Ch H p₂ B*Ch H q₁ B*Ch H q₂ B)) A =
      Avg H (fun B => F B*Pair H p₁ p₂ q₁ q₂ B) A := by
  let f : Cfg H 2 → ℝ := fun B => F B*(Ch H p₁ B*Ch H p₂ B*Ch H q₁ B*Ch H q₂ B)
  have hc : Continuous f := hcF.mul ((((p4Q2PZ37ATV_char_continuous H p₁).mul
    (p4Q2PZ37ATV_char_continuous H p₂)).mul (p4Q2PZ37ATV_char_continuous H q₁)).mul
      (p4Q2PZ37ATV_char_continuous H q₂))
  have hh : VA H v f = fun B => F B*Pair H p₁ p₂ q₁ q₂ B :=
    funext (p4Q2PZ37ATV_four_spectator H p₁ p₂ q₁ q₂ hs₁ hs₂ ht₁ ht₂ F hF)
  calc
    _ = Avg H (VA H v f) A := (p4Q2PZ37ATR_global_after_local H v f hc A).symm
    _ = _ := congrArg (fun k : Cfg H 2 → ℝ => Avg H k A) hh

theorem p4Q2PZ37ATV_four_weighted (H : ℕ) (beta : ℝ) {s₁ s₂ v t₁ t₂ : Vtx H}
    (p₁ : Pth H s₁ v) (p₂ : Pth H s₂ v) (q₁ : Pth H v t₁) (q₂ : Pth H v t₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (A : Cfg H 2) :
    Avg H (fun B => W H 2 beta B*(Ch H p₁ B*Ch H p₂ B*Ch H q₁ B*Ch H q₂ B)) A =
      Avg H (fun B => W H 2 beta B*Pair H p₁ p₂ q₁ q₂ B) A := by
  have hw (u : G) (B : Cfg H 2) : W H 2 beta (Act H v u B) = W H 2 beta B :=
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta (SG H v u) B
  exact p4Q2PZ37ATV_four_full H p₁ p₂ q₁ q₂ hs₁ hs₂ ht₁ ht₂ (W H 2 beta) hw
    (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_continuous H 2 beta) A

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_Path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_rev
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_join
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_hol
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_hol_rev
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_hol_join
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_hol_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_hol_covariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_incoming
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_outgoing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_char
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_char_rev
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_char_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_char_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_two_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_pairSum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_pairSum_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_four_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_pairSum_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_four_spectator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_four_full
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATV_four_weighted
