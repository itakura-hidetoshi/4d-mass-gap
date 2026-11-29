import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalCheckerboardHaarTransportV5_PZ37ASZ
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! ATA R1A: measurable reconstruction, independent anchor Haar resampling, Fubini descent for a.e. black gauge invariance, exact invariant L2 range. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATA_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATA_two_pos

local instance p4Q2PZ37ATA_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATA_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATA_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATA_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATA_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATA_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATA_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATA_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATA_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATA_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00


local notation "Gauge" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
local notation "GT" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform
local notation "Pull" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugePullbackLinearIsometry
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Vtx" => PeriodicHypercubicEvenSpatialSliceVertex
local notation "Shift" => periodicHypercubicEvenSpatialSliceShift
local notation "NIdx" => PZ37ASJNormalIndex
local notation "NS" => p4Q2PZ37ASK_normalSurvivors
local notation "Lift" => p4Q2PZ37ASK_normalLift
local notation "W" => periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight
local notation "U" => p4Q2PZ37ASN_rawSpan
local notation "DG" => p4Q2PZ37ASN_rawGaugeDifferences
local notation "D" => p4Q2PZ37ASN_gaugeDifferences
local notation "V" => p4Q2PZ37ASH_survivorSpan
local notation "Y" => fun H : ℕ => Lp ℝ 2 (Mu H 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ


local notation "Color" => p4Q2PZ37AST_color
local notation "CS" => p4Q2PZ37AST_colorSet
local notation "Anchor" => p4Q2PZ37AST_anchor
local notation "Anchors" => p4Q2PZ37AST_anchors
local notation "Axis1" => p4Q2PZ37ASS_axisOne
local notation "FreeSet" => p4Q2PZ37ASY_freeSet
local notation "NG" => p4Q2PZ37ASY_normalGauge
local notation "Normal" => p4Q2PZ37ASY_normal
local notation "Coords" => p4Q2PZ37ASY_coords
local notation "Free" => fun H : ℕ => {e : Link H // e ∈ FreeSet H}
local notation "Off" => fun H : ℕ => {e : Link H // e ∉ FreeSet H}
local notation "η" => normalizedCompactHaar G

-- Match the generic finite-subtype presentations used by the product split.
local instance p4Q2PZ37ATA_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATA_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ν" => p4Q2PZ37ASZ_freeHaar
local notation "αH" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATA_freeProb (H : ℕ) : IsProbabilityMeasure (ν H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATA_anchorProb (H : ℕ) : IsProbabilityMeasure (αH H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance

/-- Positive anchor gauge, inverse of the previously certified normalizing gauge. -/
def p4Q2PZ37ATA_positiveGauge (H : ℕ) (a : Off H → G) : Gauge H 2 :=
  fun v => (GF H a v)⁻¹

local notation "PG" => p4Q2PZ37ATA_positiveGauge

theorem p4Q2PZ37ATA_positive_supported (H : ℕ) (a : Off H → G) :
    Supported H (PG H a) := by
  intro v hv
  unfold p4Q2PZ37ATA_positiveGauge
  rw [p4Q2PZ37ASZ_gaugeFrom_white H a v hv]
  exact inv_one

theorem p4Q2PZ37ATA_positive_mul (H : ℕ) (a x : Off H → G) :
    PG H (fun e => a e * x e) = fun v => PG H a v * PG H x v := by
  funext v
  unfold p4Q2PZ37ATA_positiveGauge
  by_cases hv : Color H v = 0
  · rw [p4Q2PZ37ASZ_gaugeFrom_black H _ v hv,
      p4Q2PZ37ASZ_gaugeFrom_black H a v hv,
      p4Q2PZ37ASZ_gaugeFrom_black H x v hv]
    simp only [inv_inv]
  · rw [p4Q2PZ37ASZ_gaugeFrom_white H _ v hv,
      p4Q2PZ37ASZ_gaugeFrom_white H a v hv,
      p4Q2PZ37ASZ_gaugeFrom_white H x v hv]
    simp only [inv_one,mul_one]

theorem p4Q2PZ37ATA_positive_measurable (H : ℕ) (v : Vtx H) :
    Measurable (fun a : Off H → G => PG H a v) :=
  (p4Q2PZ37ASZ_gaugeFrom_measurable H v).inv

theorem p4Q2PZ37ATA_extend_measurable (H : ℕ) (e : Link H) :
    Measurable (fun z : Free H → G => Extend H z e) := by
  classical
  by_cases he : e ∈ FreeSet H
  · have h : (fun z : Free H → G => Extend H z e) = fun z => z ⟨e,he⟩ := by
      funext z
      unfold p4Q2PZ37ASY_extend
      rw [dif_pos he]
    rw [h]
    exact measurable_pi_apply _
  · have h : (fun z : Free H → G => Extend H z e) = fun _ => 1 := by
      funext z
      unfold p4Q2PZ37ASY_extend
      rw [dif_neg he]
    rw [h]
    exact measurable_const

/-- Reconstruct a configuration using arbitrary anchor values and quotient coordinates. -/
def p4Q2PZ37ATA_reconstruct (H : ℕ) (a : Off H → G) (z : Free H → G) : Cfg H 2 :=
  GT H 2 (PG H a) (Extend H z)

local notation "Rec" => p4Q2PZ37ATA_reconstruct

theorem p4Q2PZ37ATA_reconstruct_joint_measurable (H : ℕ) :
    Measurable (Function.uncurry (Rec H)) := by
  apply measurable_pi_iff.mpr
  intro e
  change Measurable (fun p : (Off H → G) × (Free H → G) =>
    PG H p.1 e.1 * Extend H p.2 e * (PG H p.1 (Shift H e.1 e.2))⁻¹)
  exact (((p4Q2PZ37ATA_positive_measurable H e.1).comp measurable_fst).mul
    ((p4Q2PZ37ATA_extend_measurable H e).comp measurable_snd)).mul
      (((p4Q2PZ37ATA_positive_measurable H (Shift H e.1 e.2)).comp measurable_fst).inv)

private theorem p4Q2PZ37ATA_section_left_aux
    {X Z C : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace C]
    (r : X → Z → C) (hr : Measurable (Function.uncurry r)) (a : X) :
    Measurable (r a) :=
  hr.of_uncurry_left

private theorem p4Q2PZ37ATA_section_right_aux
    {X Z C : Type*} [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace C]
    (r : X → Z → C) (hr : Measurable (Function.uncurry r)) (z : Z) :
    Measurable (fun a => r a z) :=
  hr.of_uncurry_right

theorem p4Q2PZ37ATA_reconstruct_section_measurable (H : ℕ) (a : Off H → G) :
    Measurable (Rec H a) := by
  exact p4Q2PZ37ATA_section_left_aux (Rec H)
    (p4Q2PZ37ATA_reconstruct_joint_measurable H) a

theorem p4Q2PZ37ATA_reconstruct_anchor_measurable (H : ℕ) (z : Free H → G) :
    Measurable (fun a => Rec H a z) := by
  exact p4Q2PZ37ATA_section_right_aux (Rec H)
    (p4Q2PZ37ATA_reconstruct_joint_measurable H) z

theorem p4Q2PZ37ATA_reconstruct_original (H : ℕ) (A : Cfg H 2) :
    Rec H (Split H A).2 (Coords H A) = A := by
  unfold p4Q2PZ37ATA_reconstruct p4Q2PZ37ATA_positiveGauge
  rw [p4Q2PZ37ASZ_gaugeFrom_eq,p4Q2PZ37ASY_extend_coords]
  exact p4Q2PZ37ASY_gauge_undo H (NG H A) A

theorem p4Q2PZ37ATA_resample_action (H : ℕ) (a : Off H → G) (A : Cfg H 2) :
    Rec H (fun e => a e * (Split H A).2 e) (Coords H A) =
      GT H 2 (PG H a) A := by
  unfold p4Q2PZ37ATA_reconstruct
  rw [p4Q2PZ37ATA_positive_mul,← p4Q2PZ37ASY_gauge_mul]
  change GT H 2 (PG H a) (Rec H (Split H A).2 (Coords H A)) = _
  rw [p4Q2PZ37ATA_reconstruct_original]

/-- At each fixed configuration the reparameterization of fresh anchor Haar
variables is a right translation, and therefore preserves their product law. -/
theorem p4Q2PZ37ATA_anchor_translate_preserving (H : ℕ) (x : Off H → G) :
    MeasurePreserving (fun a : Off H → G => fun e => a e * x e) (αH H) (αH H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  exact measurePreserving_pi (fun _ : Off H => η) (fun _ : Off H => η)
    (fun e => by
      simpa only [one_mul] using
        normalizedCompactHaar_measurePreserving_mul_left_right G 1 (x e))

theorem p4Q2PZ37ATA_resample_joint_measurable (H : ℕ) :
    Measurable (fun p : (Off H → G) × Cfg H 2 =>
      Rec H (fun e => p.1 e * (Split H p.2).2 e) (Coords H p.2)) := by
  have he : (fun p : (Off H → G) × Cfg H 2 =>
      Rec H (fun e => p.1 e * (Split H p.2).2 e) (Coords H p.2)) =
      (fun p : (Off H → G) × Cfg H 2 => GT H 2 (PG H p.1) p.2) := by
    funext p
    exact p4Q2PZ37ATA_resample_action H p.1 p.2
  rw [he]
  apply measurable_pi_iff.mpr
  intro e
  change Measurable (fun p : (Off H → G) × Cfg H 2 =>
    PG H p.1 e.1 * p.2 e * (PG H p.1 (Shift H e.1 e.2))⁻¹)
  have hl : Measurable (fun p : (Off H → G) × Cfg H 2 => PG H p.1 e.1) :=
    (p4Q2PZ37ATA_positive_measurable H e.1).comp measurable_fst
  have hm : Measurable (fun p : (Off H → G) × Cfg H 2 => p.2 e) :=
    (measurable_pi_apply e).comp measurable_snd
  have hr : Measurable (fun p : (Off H → G) × Cfg H 2 =>
      (PG H p.1 (Shift H e.1 e.2))⁻¹) :=
    ((p4Q2PZ37ATA_positive_measurable H (Shift H e.1 e.2)).comp measurable_fst).inv
  exact (hl.mul hm).mul hr

/-- Fubini exchanges the two a.e. quantifiers, without claiming a common
pointwise exceptional set for the uncountable gauge group. -/
theorem p4Q2PZ37ATA_resample_ae (H : ℕ) (f : Cfg H 2 → ℝ)
    (hf : Measurable f)
    (hfix : ∀ g : Gauge H 2, Supported H g →
      (fun A => f (GT H 2 g A)) =ᵐ[Mu H 2] f) :
    ∀ᵐ A ∂Mu H 2, ∀ᵐ b ∂αH H, f (Rec H b (Coords H A)) = f A := by
  have h0 : ∀ᵐ a ∂αH H, ∀ᵐ A ∂Mu H 2,
      f (Rec H (fun e => a e * (Split H A).2 e) (Coords H A)) = f A := by
    apply Filter.Eventually.of_forall
    intro a
    filter_upwards [hfix (PG H a) (p4Q2PZ37ATA_positive_supported H a)] with A hA
    rw [p4Q2PZ37ATA_resample_action]
    exact hA
  have hleft : Measurable (fun p : (Off H → G) × Cfg H 2 =>
      f (Rec H (fun e => p.1 e * (Split H p.2).2 e) (Coords H p.2))) :=
    hf.comp (p4Q2PZ37ATA_resample_joint_measurable H)
  have hright : Measurable (fun p : (Off H → G) × Cfg H 2 => f p.2) :=
    hf.comp measurable_snd
  have hs : MeasurableSet {p : (Off H → G) × Cfg H 2 |
      f (Rec H (fun e => p.1 e * (Split H p.2).2 e) (Coords H p.2)) = f p.2} :=
    measurableSet_eq_fun hleft hright
  have h1 : ∀ᵐ A ∂Mu H 2, ∀ᵐ a ∂αH H,
      f (Rec H (fun e => a e * (Split H A).2 e) (Coords H A)) = f A :=
    (Measure.ae_ae_comm hs).mp h0
  filter_upwards [h1] with A hA
  let t : (Off H → G) → (Off H → G) := fun a e => a e * (Split H A).2 e
  have ht : MeasurePreserving t (αH H) (αH H) :=
    p4Q2PZ37ATA_anchor_translate_preserving H (Split H A).2
  have hrec : Measurable (fun b : Off H → G => Rec H b (Coords H A)) :=
    p4Q2PZ37ATA_reconstruct_anchor_measurable H (Coords H A)
  have hleft : Measurable (fun b : Off H → G => f (Rec H b (Coords H A))) :=
    hf.comp hrec
  have hright : Measurable (fun _ : Off H → G => f A) := measurable_const
  have hm : MeasurableSet {b : Off H → G | f (Rec H b (Coords H A)) = f A} :=
    measurableSet_eq_fun hleft hright
  have hmap : ∀ᵐ b ∂(αH H).map t, f (Rec H b (Coords H A)) = f A :=
    (ae_map_iff ht.measurable.aemeasurable hm).mpr hA
  rwa [ht.map_eq] at hmap

private theorem p4Q2PZ37ATA_swap_comp_aux
    {X A Z C : Type*} [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace Z] [MeasurableSpace C]
    (r : A → Z → C) (hr : Measurable (Function.uncurry r))
    (q : X → Z) (hq : Measurable q) :
    Measurable (fun p : X × A => r p.2 (q p.1)) :=
  hr.comp (measurable_snd.prodMk (hq.comp measurable_fst))

/-- Choose a genuinely a.e.-valid anchor section; do not evaluate an L2
representative on the deterministic all-identity slice. -/
theorem p4Q2PZ37ATA_ae_descend (H : ℕ) (f : Cfg H 2 → ℝ)
    (hf : Measurable f)
    (hfix : ∀ g : Gauge H 2, Supported H g →
      (fun A => f (GT H 2 g A)) =ᵐ[Mu H 2] f) :
    ∃ q : (Free H → G) → ℝ, Measurable q ∧
      (fun A => q (Coords H A)) =ᵐ[Mu H 2] f := by
  have hr : Measurable (fun p : Cfg H 2 × (Off H → G) =>
      Rec H p.2 (Coords H p.1)) :=
    p4Q2PZ37ATA_swap_comp_aux (Rec H) (p4Q2PZ37ATA_reconstruct_joint_measurable H)
      (Coords H) (p4Q2PZ37ASZ_coords_measurable H)
  have hleft : Measurable (fun p : Cfg H 2 × (Off H → G) =>
      f (Rec H p.2 (Coords H p.1))) := hf.comp hr
  have hright : Measurable (fun p : Cfg H 2 × (Off H → G) => f p.1) :=
    hf.comp measurable_fst
  have hm : MeasurableSet {p : Cfg H 2 × (Off H → G) |
      f (Rec H p.2 (Coords H p.1)) = f p.1} :=
    measurableSet_eq_fun hleft hright
  have h : ∀ᵐ b ∂αH H, ∀ᵐ A ∂Mu H 2, f (Rec H b (Coords H A)) = f A :=
    (Measure.ae_ae_comm hm).mp (p4Q2PZ37ATA_resample_ae H f hf hfix)
  obtain ⟨b,hb⟩ := h.exists
  have hs : Measurable (fun z : Free H → G => Rec H b z) :=
    p4Q2PZ37ATA_reconstruct_section_measurable H b
  have hq : Measurable (fun z : Free H → G => f (Rec H b z)) := hf.comp hs
  exact ⟨fun z => f (Rec H b z),hq,hb⟩

/-- The true invariant L2 submodule, not an assertion about representatives. -/
def p4Q2PZ37ATA_fixedL2 (H : ℕ) : Submodule ℝ (Y H) where
  carrier := {f | ∀ g : Gauge H 2, Supported H g → Pull H 2 g f = f}
  zero_mem' := by
    intro g _
    exact map_zero (Pull H 2 g)
  add_mem' := by
    intro f k hf hk g hg
    change Pull H 2 g (f+k) = f+k
    rw [map_add,hf g hg,hk g hg]
  smul_mem' := by
    intro c f hf g hg
    change Pull H 2 g (c • f) = c • f
    rw [map_smul,hf g hg]

local notation "FixL2" => p4Q2PZ37ATA_fixedL2

theorem p4Q2PZ37ATA_fixed_ae (H : ℕ) (f : Y H) (hf : f ∈ FixL2 H)
    (g : Gauge H 2) (hg : Supported H g) :
    (fun A => f (GT H 2 g A)) =ᵐ[Mu H 2] (fun A => f A) := by
  have hp := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 g
  have h : (fun A => Pull H 2 g f A) =ᵐ[Mu H 2] (fun A => f (GT H 2 g A)) :=
    Lp.coeFn_compMeasurePreserving f hp
  have he : Pull H 2 g f = f := hf g hg
  rw [he] at h
  exact h.symm

theorem p4Q2PZ37ATA_descend_memLp (H : ℕ) (f : Y H) (hf : f ∈ FixL2 H) :
    ∃ q : (Free H → G) → ℝ, MemLp q 2 (ν H) ∧
      (fun A => q (Coords H A)) =ᵐ[Mu H 2] (fun A => f A) := by
  have hfmeas : Measurable (fun A : Cfg H 2 => f A) :=
    (Lp.stronglyMeasurable (f : Lp ℝ 2 (Mu H 2))).measurable
  obtain ⟨q,hq,he⟩ := p4Q2PZ37ATA_ae_descend H f hfmeas
    (fun g hg => p4Q2PZ37ATA_fixed_ae H f hf g hg)
  have hp := p4Q2PZ37ASZ_coords_preserving H
  have hfm : MemLp (fun A : Cfg H 2 => f A) 2 (Mu H 2) :=
    Lp.memLp (f : Lp ℝ 2 (Mu H 2))
  have hc : MemLp (q ∘ Coords H) 2 (Mu H 2) := hfm.ae_eq he.symm
  have hq' : AEStronglyMeasurable q ((Mu H 2).map (Coords H)) :=
    hq.aestronglyMeasurable
  have hm := (memLp_map_measure_iff hq' hp.measurable.aemeasurable).mpr hc
  rw [hp.map_eq] at hm
  exact ⟨q,hm,he⟩

theorem p4Q2PZ37ATA_pullback_onto_fixed (H : ℕ) (f : Y H) (hf : f ∈ FixL2 H) :
    ∃ u : Lp ℝ 2 (ν H), Qpull H u = f := by
  obtain ⟨q,hq,he⟩ := p4Q2PZ37ATA_descend_memLp H f hf
  let u := hq.toLp q
  refine ⟨u,?_⟩
  have hu : (fun z => u z) =ᵐ[ν H] q := hq.coeFn_toLp
  have hc := (p4Q2PZ37ASZ_coords_preserving H).quasiMeasurePreserving.ae_eq hu
  apply Lp.ext
  filter_upwards [p4Q2PZ37ASZ_pullback_ae H u,hc,he] with A hA hB hC
  exact hA.trans (hB.trans hC)

/-- Both directions of the exact fixed-subspace range statement. -/
theorem p4Q2PZ37ATA_range_eq_fixed (H : ℕ) :
    LinearMap.range (Qpull H).toLinearMap = FixL2 H := by
  apply le_antisymm
  · rintro f ⟨u,rfl⟩
    intro g hg
    exact p4Q2PZ37ASZ_pullback_fixed H g hg u
  · intro f hf
    obtain ⟨u,hu⟩ := p4Q2PZ37ATA_pullback_onto_fixed H f hf
    exact ⟨u,hu⟩

theorem p4Q2PZ37ATA_unique_descend (H : ℕ) (f : Y H) (hf : f ∈ FixL2 H) :
    ∃! u : Lp ℝ 2 (ν H), Qpull H u = f := by
  obtain ⟨u,hu⟩ := p4Q2PZ37ATA_pullback_onto_fixed H f hf
  exact ⟨u,hu,fun v hv => (Qpull H).injective (hv.trans hu.symm)⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_positiveGauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_positive_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_positive_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_positive_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_extend_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_reconstruct_joint_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_reconstruct_section_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_reconstruct_anchor_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_reconstruct_original
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_resample_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_anchor_translate_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_resample_joint_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_resample_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_ae_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_fixedL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_fixed_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_descend_memLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_pullback_onto_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_range_eq_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATA_unique_descend
