import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalAnchorHaarDescentV5_PZ37ATA
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! ATB R2A: residual white gauge action on the exact quotient, Haar transport and full invariant L2 equivalence. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATB_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATB_two_pos

local instance p4Q2PZ37ATB_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATB_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATB_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATB_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATB_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATB_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATB_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATB_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATB_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATB_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATB_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATB_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ν" => p4Q2PZ37ASZ_freeHaar
local notation "αH" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATB_freeProb (H : ℕ) : IsProbabilityMeasure (ν H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATB_anchorProb (H : ℕ) : IsProbabilityMeasure (αH H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ν H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2

def p4Q2PZ37ATB_white (H : ℕ) (w : Gauge H 2) : Prop :=
  ∀ v : Vtx H, Color H v = 0 → w v = 1

local notation "White" => p4Q2PZ37ATB_white

theorem p4Q2PZ37ATB_commute (H : ℕ) (b w : Gauge H 2)
    (hb : Supported H b) (hw : White H w) (A : Cfg H 2) :
    GT H 2 b (GT H 2 w A) = GT H 2 w (GT H 2 b A) := by
  rw [p4Q2PZ37ASY_gauge_mul, p4Q2PZ37ASY_gauge_mul]
  congr 1
  funext v
  by_cases hv : Color H v = 0
  · rw [hw v hv, mul_one, one_mul]
  · rw [hb v hv, one_mul, mul_one]

def p4Q2PZ37ATB_action (H : ℕ) (w : Gauge H 2) (z : Free H → G) :
    Free H → G :=
  Coords H (GT H 2 w (Extend H z))

local notation "Tbar" => p4Q2PZ37ATB_action

/-- The residual action is independent of the representative by disjoint support. -/
theorem p4Q2PZ37ATB_coords_equivariant (H : ℕ) (w : Gauge H 2)
    (hw : White H w) (A : Cfg H 2) :
    Coords H (GT H 2 w A) = Tbar H w (Coords H A) := by
  obtain ⟨b,hb,he⟩ := (p4Q2PZ37ASY_coords_orbit_iff H
    (Extend H (Coords H A)) A).mp (p4Q2PZ37ASY_coords_extend H (Coords H A))
  calc
    Coords H (GT H 2 w A) =
        Coords H (GT H 2 w (GT H 2 b (Extend H (Coords H A)))) :=
      congrArg (fun B => Coords H (GT H 2 w B)) he.symm
    _ = Coords H (GT H 2 b (GT H 2 w (Extend H (Coords H A)))) :=
      congrArg (Coords H) (p4Q2PZ37ATB_commute H b w hb hw _).symm
    _ = Tbar H w (Coords H A) :=
      p4Q2PZ37ASY_coords_gauge H b hb _

theorem p4Q2PZ37ATB_action_one (H : ℕ) (z : Free H → G) :
    Tbar H (fun _ => (1 : G)) z = z := by
  unfold p4Q2PZ37ATB_action
  rw [p4Q2PZ37ASY_gauge_one, p4Q2PZ37ASY_coords_extend]

theorem p4Q2PZ37ATB_action_mul (H : ℕ) (w u : Gauge H 2)
    (hw : White H w) (z : Free H → G) :
    Tbar H w (Tbar H u z) = Tbar H (fun v => w v * u v) z := by
  change Tbar H w (Coords H (GT H 2 u (Extend H z))) = _
  rw [← p4Q2PZ37ATB_coords_equivariant H w hw, p4Q2PZ37ASY_gauge_mul]
  rfl

theorem p4Q2PZ37ATB_action_undo (H : ℕ) (w : Gauge H 2)
    (hw : White H w) (z : Free H → G) :
    Tbar H (fun v => (w v)⁻¹) (Tbar H w z) = z := by
  have hi : White H (fun v => (w v)⁻¹) := by
    intro v hv
    change (w v)⁻¹ = 1
    rw [hw v hv, inv_one]
  rw [p4Q2PZ37ATB_action_mul H _ w hi]
  have he : (fun v : Vtx H => (w v)⁻¹ * w v) = (fun _ => (1 : G)) := by
    funext v
    exact inv_mul_cancel _
  rw [he, p4Q2PZ37ATB_action_one]

theorem p4Q2PZ37ATB_action_measurable (H : ℕ) (w : Gauge H 2) :
    Measurable (Tbar H w) := by
  have he : Measurable (Extend H) := measurable_pi_iff.mpr
    (p4Q2PZ37ATA_extend_measurable H)
  exact (p4Q2PZ37ASZ_coords_measurable H).comp
    ((periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 w).measurable.comp he)

private theorem p4Q2PZ37ATB_transport_aux
    {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (mu : Measure X) (nu : Measure S) (q : X → S) (t : X → X) (u : S → S)
    (hq : MeasurePreserving q mu nu) (ht : MeasurePreserving t mu mu)
    (hu : Measurable u) (he : u ∘ q = q ∘ t) :
    MeasurePreserving u nu nu := by
  refine ⟨hu, ?_⟩
  calc
    nu.map u = (mu.map q).map u := congrArg (fun m : Measure S => m.map u) hq.map_eq.symm
    _ = mu.map (u ∘ q) := Measure.map_map hu hq.measurable
    _ = mu.map (q ∘ t) := congrArg (fun k : X → S => mu.map k) he
    _ = (mu.map t).map q := (Measure.map_map hq.measurable ht.measurable).symm
    _ = mu.map q := congrArg (fun m : Measure X => m.map q) ht.map_eq
    _ = nu := hq.map_eq

/-- Haar law is transported through the equivariant quotient, not through its section. -/
theorem p4Q2PZ37ATB_action_preserving (H : ℕ) (w : Gauge H 2)
    (hw : White H w) : MeasurePreserving (Tbar H w) (ν H) (ν H) := by
  have he : Tbar H w ∘ Coords H = Coords H ∘ GT H 2 w := by
    funext A
    exact (p4Q2PZ37ATB_coords_equivariant H w hw A).symm
  exact p4Q2PZ37ATB_transport_aux (Mu H 2) (ν H) (Coords H) (GT H 2 w)
    (Tbar H w) (p4Q2PZ37ASZ_coords_preserving H)
    (periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 w)
    (p4Q2PZ37ATB_action_measurable H w) he

def p4Q2PZ37ATB_pull (H : ℕ) (w : Gauge H 2) (hw : White H w) :
    Z H →ₗᵢ[ℝ] Z H :=
  Lp.compMeasurePreservingₗᵢ ℝ (Tbar H w) (p4Q2PZ37ATB_action_preserving H w hw)

local notation "Ubar" => p4Q2PZ37ATB_pull

theorem p4Q2PZ37ATB_pull_ae (H : ℕ) (w : Gauge H 2) (hw : White H w)
    (f : Z H) :
    (fun z => Ubar H w hw f z) =ᵐ[ν H] (fun z => f (Tbar H w z)) := by
  exact Lp.coeFn_compMeasurePreserving f (p4Q2PZ37ATB_action_preserving H w hw)

theorem p4Q2PZ37ATB_intertwine (H : ℕ) (w : Gauge H 2) (hw : White H w)
    (f : Z H) : Pull H 2 w (Qpull H f) = Qpull H (Ubar H w hw f) := by
  have ht := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 w
  have hq := p4Q2PZ37ASZ_coords_preserving H
  have h0 := p4Q2PZ37ASZ_pullback_ae H f
  have h1 : (fun A => Pull H 2 w (Qpull H f) A) =ᵐ[Mu H 2]
      (fun A => Qpull H f (GT H 2 w A)) :=
    Lp.coeFn_compMeasurePreserving _ ht
  have hcompAE := ht.quasiMeasurePreserving.ae_eq h0
  have h3 := p4Q2PZ37ASZ_pullback_ae H (Ubar H w hw f)
  have h4 := hq.quasiMeasurePreserving.ae_eq (p4Q2PZ37ATB_pull_ae H w hw f)
  apply Lp.ext
  filter_upwards [h1,hcompAE,h3,h4] with A ha hb hc hd
  calc
    _ = Qpull H f (GT H 2 w A) := ha
    _ = f (Coords H (GT H 2 w A)) := hb
    _ = f (Tbar H w (Coords H A)) :=
      congrArg (fun z => f z) (p4Q2PZ37ATB_coords_equivariant H w hw A)
    _ = Ubar H w hw f (Coords H A) := hd.symm
    _ = _ := hc.symm

/-- Pullbacks reverse the order of composition of configuration transformations. -/
theorem p4Q2PZ37ATB_split_pull (H : ℕ) (g : Gauge H 2) (f : Y H) :
    Pull H 2 g f =
      Pull H 2 (p4Q2PZ37ASY_whitePart H g)
        (Pull H 2 (p4Q2PZ37ASY_blackPart H g) f) := by
  let b := p4Q2PZ37ASY_blackPart H g
  let w := p4Q2PZ37ASY_whitePart H g
  have hg := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 g
  have hb := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 b
  have hw := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 w
  have h0 : (fun A => Pull H 2 g f A) =ᵐ[Mu H 2] (fun A => f (GT H 2 g A)) :=
    Lp.coeFn_compMeasurePreserving _ hg
  have h1 : (fun A => Pull H 2 w (Pull H 2 b f) A) =ᵐ[Mu H 2]
      (fun A => Pull H 2 b f (GT H 2 w A)) :=
    Lp.coeFn_compMeasurePreserving _ hw
  have hcompAE : (fun A => Pull H 2 b f A) =ᵐ[Mu H 2] (fun A => f (GT H 2 b A)) :=
    Lp.coeFn_compMeasurePreserving _ hb
  have h3 := hw.quasiMeasurePreserving.ae_eq hcompAE
  apply Lp.ext
  filter_upwards [h0,h1,h3] with A ha hc hd
  calc
    _ = f (GT H 2 g A) := ha
    _ = f (GT H 2 b (GT H 2 w A)) :=
      congrArg (fun B => f B) (p4Q2PZ37ASY_split_action H g A).symm
    _ = Pull H 2 b f (GT H 2 w A) := hd.symm
    _ = _ := hc.symm

def p4Q2PZ37ATB_fullFixed (H : ℕ) : Submodule ℝ (Y H) where
  carrier := {f | ∀ g : Gauge H 2, Pull H 2 g f = f}
  zero_mem' := by
    intro g
    exact map_zero (Pull H 2 g)
  add_mem' := by
    intro f k hf hk g
    change Pull H 2 g (f+k) = f+k
    rw [map_add,hf g,hk g]
  smul_mem' := by
    intro c f hf g
    change Pull H 2 g (c • f) = c • f
    rw [map_smul,hf g]

def p4Q2PZ37ATB_whiteFixed (H : ℕ) : Submodule ℝ (Z H) where
  carrier := {f | ∀ w : Gauge H 2, ∀ hw : White H w, Ubar H w hw f = f}
  zero_mem' := by
    intro w hw
    exact map_zero (Ubar H w hw)
  add_mem' := by
    intro f k hf hk w hw
    change Ubar H w hw (f+k) = f+k
    rw [map_add,hf w hw,hk w hw]
  smul_mem' := by
    intro c f hf w hw
    change Ubar H w hw (c • f) = c • f
    rw [map_smul,hf w hw]

local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed

theorem p4Q2PZ37ATB_full_iff (H : ℕ) (f : Y H) :
    f ∈ FullFix H ↔ f ∈ BlackFix H ∧
      (∀ w : Gauge H 2, White H w → Pull H 2 w f = f) := by
  constructor
  · intro h
    exact ⟨fun g _ => h g, fun w _ => h w⟩
  · rintro ⟨hb,hw⟩ g
    change Pull H 2 g f = f
    rw [p4Q2PZ37ATB_split_pull H g f,
      hb _ (p4Q2PZ37ASY_blackPart_supported H g),
      hw _ (p4Q2PZ37ASY_whitePart_supported H g)]

theorem p4Q2PZ37ATB_pullback_full_iff (H : ℕ) (f : Z H) :
    Qpull H f ∈ FullFix H ↔ f ∈ WhiteFix H := by
  constructor
  · intro hf w hw
    change Ubar H w hw f = f
    apply (Qpull H).injective
    rw [← p4Q2PZ37ATB_intertwine H w hw f, hf w]
  · intro hf
    apply (p4Q2PZ37ATB_full_iff H (Qpull H f)).2
    refine ⟨?_,?_⟩
    · intro b hb
      exact p4Q2PZ37ASZ_pullback_fixed H b hb f
    · intro w hw
      rw [p4Q2PZ37ATB_intertwine H w hw f, hf w hw]

def p4Q2PZ37ATB_fixedPullback (H : ℕ) : ↥(WhiteFix H) →ₗᵢ[ℝ] ↥(FullFix H) where
  toLinearMap :=
    { toFun := fun u => ⟨Qpull H u.val, (p4Q2PZ37ATB_pullback_full_iff H u.val).2 u.property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact map_add (Qpull H) x.val y.val
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact map_smul (Qpull H) c x.val }
  norm_map' := by
    intro u
    exact (Qpull H).norm_map u.val

theorem p4Q2PZ37ATB_fixedPullback_surjective (H : ℕ) :
    Function.Surjective (p4Q2PZ37ATB_fixedPullback H) := by
  intro f
  have hb := ((p4Q2PZ37ATB_full_iff H f.val).mp f.property).1
  obtain ⟨u,hu⟩ := p4Q2PZ37ATA_pullback_onto_fixed H f.val hb
  have hw : u ∈ WhiteFix H := by
    apply (p4Q2PZ37ATB_pullback_full_iff H u).mp
    rw [hu]
    exact f.property
  refine ⟨⟨u,hw⟩,?_⟩
  apply Subtype.ext
  exact hu

/-- Exact linear isometric equivalence of the genuine fixed L2 submodules. -/
def p4Q2PZ37ATB_fixedEquiv (H : ℕ) : ↥(WhiteFix H) ≃ₗᵢ[ℝ] ↥(FullFix H) :=
  LinearIsometryEquiv.ofSurjective (p4Q2PZ37ATB_fixedPullback H)
    (p4Q2PZ37ATB_fixedPullback_surjective H)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_white
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_coords_equivariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_action_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_action_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_action_undo
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_action_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_action_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_pull_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_intertwine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_split_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_fullFixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_whiteFixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_full_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_pullback_full_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_fixedPullback
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_fixedPullback_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATB_fixedEquiv
