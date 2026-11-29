import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalResidualWhiteGaugeL2V5_PZ37ATB
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! ATC R5A: exact quotient image of the genuine physical excitation space, conjugated transfer, operator norm and quadratic form. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATC_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATC_two_pos

local instance p4Q2PZ37ATC_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATC_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATC_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATC_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATC_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATC_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATC_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATC_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATC_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATC_nontrivial : Nontrivial G := by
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
local instance p4Q2PZ37ATC_freeFintype (H : ℕ) : Fintype (Free H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∈ FreeSet H)
local instance p4Q2PZ37ATC_offFintype (H : ℕ) : Fintype (Off H) := by
  classical
  exact Subtype.fintype (fun e : Link H => e ∉ FreeSet H)


local notation "ν" => p4Q2PZ37ASZ_freeHaar
local notation "αH" => p4Q2PZ37ASZ_anchorHaar
local notation "Split" => p4Q2PZ37ASZ_split
local notation "GF" => p4Q2PZ37ASZ_gaugeFrom
local notation "Extend" => p4Q2PZ37ASY_extend
local notation "Supported" => p4Q2PZ37ASY_supported
local notation "Qpull" => p4Q2PZ37ASZ_pullback

local instance p4Q2PZ37ATC_freeProb (H : ℕ) : IsProbabilityMeasure (ν H) := by
  unfold p4Q2PZ37ASZ_freeHaar
  infer_instance
local instance p4Q2PZ37ATC_anchorProb (H : ℕ) : IsProbabilityMeasure (αH H) := by
  unfold p4Q2PZ37ASZ_anchorHaar
  infer_instance


local notation "Z" => fun H : ℕ => Lp ℝ 2 (ν H)
local notation "BlackFix" => p4Q2PZ37ATA_fixedL2


local notation "FullFix" => p4Q2PZ37ATB_fullFixed
local notation "WhiteFix" => p4Q2PZ37ATB_whiteFixed
local notation "Jq" => p4Q2PZ37ATB_fixedEquiv

/-- Identify the exact original physical invariant submodule. -/
theorem p4Q2PZ37ATC_full_eq_physical (H : ℕ) :
    FullFix H = periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeInvariantL2Submodule H 2 := by
  ext f
  change (∀ g : Gauge H 2, Pull H 2 g f = f) ↔
    f ∈ periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeInvariantL2Submodule H 2
  exact (periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeInvariantL2Submodule_mem H 2 f).symm

/-- The actual physical excitation isometry, with its full gauge-invariant codomain. -/
def p4Q2PZ37ATC_inFull (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ↥(K H 2 h2 beta hb) →ₗᵢ[ℝ] ↥(FullFix H) where
  toLinearMap :=
    { toFun := fun x => ⟨Emb H 2 h2 beta hb x, fun g =>
          p4Q2PZ37ASN_embedding_fixed H beta hb g x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact map_add (Emb H 2 h2 beta hb) x y
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact map_smul (Emb H 2 h2 beta hb) c x }
  norm_map' := by
    intro x
    exact (Emb H 2 h2 beta hb).norm_map x

/-- Transport the existing excitation space to the quotient ambient L2. -/
def p4Q2PZ37ATC_lift (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ↥(K H 2 h2 beta hb) →ₗᵢ[ℝ] Z H :=
  (WhiteFix H).subtypeₗᵢ.comp
    ((Jq H).symm.toLinearIsometry.comp (p4Q2PZ37ATC_inFull H beta hb))

local notation "QLift" => p4Q2PZ37ATC_lift

theorem p4Q2PZ37ATC_pull_lift (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x : ↥(K H 2 h2 beta hb)) :
    Qpull H (QLift H beta hb x) = Emb H 2 h2 beta hb x := by
  let y := p4Q2PZ37ATC_inFull H beta hb x
  have he := (Jq H).apply_symm_apply y
  have hv := congrArg (fun u : ↥(FullFix H) => u.val) he
  exact hv

theorem p4Q2PZ37ATC_lift_white (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x : ↥(K H 2 h2 beta hb)) : QLift H beta hb x ∈ WhiteFix H := by
  exact ((Jq H).symm (p4Q2PZ37ATC_inFull H beta hb x)).property

/-- The exact transported excitation subspace, without identifying it with all invariants. -/
def p4Q2PZ37ATC_range (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) : Submodule ℝ (Z H) :=
  LinearMap.range (QLift H beta hb).toLinearMap

local notation "QR" => p4Q2PZ37ATC_range

theorem p4Q2PZ37ATC_range_le_white (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    QR H beta hb ≤ WhiteFix H := by
  rintro z ⟨x,rfl⟩
  exact p4Q2PZ37ATC_lift_white H beta hb x

theorem p4Q2PZ37ATC_range_iff (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (z : Z H) :
    z ∈ QR H beta hb ↔
      ∃ x : ↥(K H 2 h2 beta hb), Qpull H z = Emb H 2 h2 beta hb x := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,p4Q2PZ37ATC_pull_lift H beta hb x⟩
  · rintro ⟨x,hx⟩
    refine ⟨x,?_⟩
    apply (Qpull H).injective
    exact (p4Q2PZ37ATC_pull_lift H beta hb x).trans hx.symm

/-- The true excitation Hilbert space is isometrically equivalent to its quotient image. -/
def p4Q2PZ37ATC_equiv (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ↥(K H 2 h2 beta hb) ≃ₗᵢ[ℝ] ↥(QR H beta hb) :=
  (QLift H beta hb).equivRange

local notation "JE" => p4Q2PZ37ATC_equiv

theorem p4Q2PZ37ATC_equiv_val (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x : ↥(K H 2 h2 beta hb)) :
    (JE H beta hb x).val = QLift H beta hb x := by
  rfl

private def p4Q2PZ37ATC_conj
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) : F →L[ℝ] F :=
  e.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp e.symm.toLinearIsometry.toContinuousLinearMap)

private theorem p4Q2PZ37ATC_conj_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) (x : E) :
    p4Q2PZ37ATC_conj e T (e x) = e (T x) := by
  change e (T (e.symm (e x))) = e (T x)
  rw [e.symm_apply_apply]

private theorem p4Q2PZ37ATC_conj_norm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) :
    ‖p4Q2PZ37ATC_conj e T‖ = ‖T‖ := by
  let S := p4Q2PZ37ATC_conj e T
  change ‖S‖ = ‖T‖
  apply le_antisymm
  · apply S.opNorm_le_bound (norm_nonneg T)
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    change ‖p4Q2PZ37ATC_conj e T (e x)‖ ≤ ‖T‖ * ‖e x‖
    rw [p4Q2PZ37ATC_conj_apply, e.norm_map, e.norm_map]
    exact T.le_opNorm x
  · apply T.opNorm_le_bound (norm_nonneg S)
    intro x
    calc
      ‖T x‖ = ‖e (T x)‖ := (e.norm_map _).symm
      _ = ‖S (e x)‖ :=
        congrArg norm (p4Q2PZ37ATC_conj_apply e T x).symm
      _ ≤ ‖S‖ * ‖e x‖ := S.le_opNorm (e x)
      _ = ‖S‖ * ‖x‖ := by rw [e.norm_map]

private theorem p4Q2PZ37ATC_conj_inner
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) (x y : E) :
    inner ℝ (p4Q2PZ37ATC_conj e T (e x)) (e y) = inner ℝ (T x) y := by
  rw [p4Q2PZ37ATC_conj_apply, e.inner_map_map]

private theorem p4Q2PZ37ATC_conj_positive
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) (hp : (T : E →ₗ[ℝ] E).IsPositive) :
    ((p4Q2PZ37ATC_conj e T : F →L[ℝ] F) : F →ₗ[ℝ] F).IsPositive := by
  let S := p4Q2PZ37ATC_conj e T
  refine ⟨?_,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    change inner ℝ (S (e x)) (e y) = inner ℝ (e x) (S (e y))
    change inner ℝ (p4Q2PZ37ATC_conj e T (e x)) (e y) =
      inner ℝ (e x) (p4Q2PZ37ATC_conj e T (e y))
    simp only [p4Q2PZ37ATC_conj_apply, e.inner_map_map]
    exact hp.isSymmetric x y
  · intro u
    obtain ⟨x,rfl⟩ := e.surjective u
    change 0 ≤ RCLike.re (inner ℝ (p4Q2PZ37ATC_conj e T (e x)) (e x))
    rw [p4Q2PZ37ATC_conj_inner]
    exact hp.re_inner_nonneg_left x


private theorem p4Q2PZ37ATC_inner_from_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) (S : F →L[ℝ] F)
    (ha : ∀ x : E, S (e x) = e (T x)) (x y : E) :
    inner ℝ (S (e x)) (e y) = inner ℝ (T x) y := by
  calc
    _ = inner ℝ (e (T x)) (e y) :=
      congrArg (fun z : F => inner ℝ z (e y)) (ha x)
    _ = _ := e.inner_map_map (T x) y

private theorem p4Q2PZ37ATC_positive_from_inner
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) (S : F →L[ℝ] F)
    (hi : ∀ x y : E, inner ℝ (S (e x)) (e y) = inner ℝ (T x) y)
    (hp : T.toLinearMap.IsPositive) : S.toLinearMap.IsPositive := by
  refine ⟨?_,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    change inner ℝ (S (e x)) (e y) = inner ℝ (e x) (S (e y))
    calc
      _ = inner ℝ (T x) y := hi x y
      _ = inner ℝ x (T y) := hp.isSymmetric x y
      _ = inner ℝ (T y) x := real_inner_comm _ _
      _ = inner ℝ (S (e y)) (e x) := (hi y x).symm
      _ = _ := real_inner_comm _ _
  · intro u
    obtain ⟨x,rfl⟩ := e.surjective u
    change 0 ≤ RCLike.re (inner ℝ (S (e x)) (e x))
    rw [hi x x]
    exact hp.re_inner_nonneg_left x

private theorem p4Q2PZ37ATC_restrict_positive_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Submodule ℝ E) (T : E →L[ℝ] E) (R : ↥P →L[ℝ] ↥P)
    (hc : ∀ x : ↥P, (R x : E) = T (x : E))
    (hp : T.toLinearMap.IsPositive) : R.toLinearMap.IsPositive := by
  refine ⟨?_,?_⟩
  · intro x y
    change inner ℝ (R x : E) (y : E) = inner ℝ (x : E) (R y : E)
    rw [hc x, hc y]
    exact hp.isSymmetric (x : E) (y : E)
  · intro x
    change 0 ≤ RCLike.re (inner ℝ (R x : E) (x : E))
    rw [hc x]
    exact hp.re_inner_nonneg_left (x : E)

private theorem p4Q2PZ37ATC_restrict_transport_positive
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : Submodule ℝ E) (T : E →L[ℝ] E) (R : ↥P →L[ℝ] ↥P)
    (e : ↥P ≃ₗᵢ[ℝ] F) (S : F →L[ℝ] F)
    (hc : ∀ x : ↥P, (R x : E) = T (x : E))
    (hi : ∀ x y : ↥P, inner ℝ (S (e x)) (e y) = inner ℝ (R x) y)
    (hp : T.toLinearMap.IsPositive) : S.toLinearMap.IsPositive := by
  exact p4Q2PZ37ATC_positive_from_inner e R S hi
    (p4Q2PZ37ATC_restrict_positive_aux P T R hc hp)

private theorem p4Q2PZ37ATC_conj_apply_ip
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) (x : E) :
    p4Q2PZ37ATC_conj e T (e x) = e (T x) := by
  exact p4Q2PZ37ATC_conj_apply e T x

private theorem p4Q2PZ37ATC_norm_from_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (T : E →L[ℝ] E) (S : F →L[ℝ] F)
    (ha : ∀ x : E, S (e x) = e (T x)) :
    ‖S‖ = ‖T‖ := by
  apply le_antisymm
  · apply S.opNorm_le_bound (norm_nonneg T)
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [ha x, e.norm_map, e.norm_map]
    exact T.le_opNorm x
  · apply T.opNorm_le_bound (norm_nonneg S)
    intro x
    calc
      ‖T x‖ = ‖e (T x)‖ := (e.norm_map _).symm
      _ = ‖S (e x)‖ := congrArg norm (ha x).symm
      _ ≤ ‖S‖ * ‖e x‖ := S.le_opNorm (e x)
      _ = ‖S‖ * ‖x‖ := by rw [e.norm_map]

/-- The genuine normalized excitation transfer on its exact quotient image. -/
def p4Q2PZ37ATC_transfer (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ↥(QR H beta hb) →L[ℝ] ↥(QR H beta hb) :=
  p4Q2PZ37ATC_conj (E := ↥(K H 2 h2 beta hb)) (F := ↥(QR H beta hb))
    (JE H beta hb) (Step H 2 h2 beta hb)

local notation "QS" => p4Q2PZ37ATC_transfer

theorem p4Q2PZ37ATC_transfer_apply (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x : ↥(K H 2 h2 beta hb)) :
    QS H beta hb (JE H beta hb x) =
      JE H beta hb (Step H 2 h2 beta hb x) := by
  exact @p4Q2PZ37ATC_conj_apply_ip
    ↥(K H 2 h2 beta hb) ↥(QR H beta hb)
    inferInstance inferInstance inferInstance inferInstance
    (JE H beta hb) (Step H 2 h2 beta hb) x

theorem p4Q2PZ37ATC_transfer_norm (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖QS H beta hb‖ = ‖Step H 2 h2 beta hb‖ := by
  exact @p4Q2PZ37ATC_norm_from_apply
    ↥(K H 2 h2 beta hb) ↥(QR H beta hb)
    inferInstance inferInstance inferInstance inferInstance
    (JE H beta hb) (Step H 2 h2 beta hb) (QS H beta hb)
    (p4Q2PZ37ATC_transfer_apply H beta hb)

theorem p4Q2PZ37ATC_transfer_inner (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x y : ↥(K H 2 h2 beta hb)) :
    inner ℝ (QS H beta hb (JE H beta hb x)) (JE H beta hb y) =
      inner ℝ (Step H 2 h2 beta hb x) y := by
  exact @p4Q2PZ37ATC_inner_from_apply
    ↥(K H 2 h2 beta hb) ↥(QR H beta hb)
    inferInstance inferInstance inferInstance inferInstance
    (JE H beta hb) (Step H 2 h2 beta hb) (QS H beta hb)
    (p4Q2PZ37ATC_transfer_apply H beta hb) x y

theorem p4Q2PZ37ATC_transfer_positive (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ((QS H beta hb : ↥(QR H beta hb) →L[ℝ] ↥(QR H beta hb)) :
      ↥(QR H beta hb) →ₗ[ℝ] ↥(QR H beta hb)).IsPositive := by
  let N : Phys H 2 →L[ℝ] Phys H 2 :=
    periodicHypercubicEvenSpecialUnitaryNormalizedPhysicalOneSlabTransferOperator H 2 h2 beta hb
  have hpN : N.toLinearMap.IsPositive :=
    periodicHypercubicEvenSpecialUnitaryNormalizedPhysicalOneSlabTransferOperator_isPositive H 2 h2 beta hb
  have hc (x : ↥(K H 2 h2 beta hb)) :
      ((Step H 2 h2 beta hb x : ↥(K H 2 h2 beta hb)) : Phys H 2) =
        N (x : Phys H 2) := by
    rfl
  exact @p4Q2PZ37ATC_restrict_transport_positive
    (Phys H 2) ↥(QR H beta hb)
    inferInstance inferInstance inferInstance inferInstance
    (K H 2 h2 beta hb) N (Step H 2 h2 beta hb)
    (JE H beta hb) (QS H beta hb) hc
    (p4Q2PZ37ATC_transfer_inner H beta hb) hpN

theorem p4Q2PZ37ATC_transfer_norm_lt_one (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    ‖QS H beta hb‖ < 1 := by
  rw [p4Q2PZ37ATC_transfer_norm]
  exact periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonalTransferOperator_norm_lt_one
    H 2 h2 beta hb

theorem p4Q2PZ37ATC_gap_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) :
    1 - ‖QS H beta hb‖ =
      periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceTransferGap H 2 h2 beta hb := by
  rw [p4Q2PZ37ATC_transfer_norm]
  rfl

theorem p4Q2PZ37ATC_eigen_iff (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x : ↥(K H 2 h2 beta hb)) (a : ℝ) :
    QS H beta hb (JE H beta hb x) = a • JE H beta hb x ↔
      Step H 2 h2 beta hb x = a • x := by
  rw [p4Q2PZ37ATC_transfer_apply, ← map_smul]
  constructor
  · intro he
    exact (JE H beta hb).injective he
  · intro h
    exact congrArg (JE H beta hb) h

theorem p4Q2PZ37ATC_kernel_inner (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (x y : ↥(K H 2 h2 beta hb)) :
    inner ℝ (realL2ExternalTensor (Qpull H (QLift H beta hb x))
      (Qpull H (QLift H beta hb y))) (NK H beta hb) =
        inner ℝ (QS H beta hb (JE H beta hb x)) (JE H beta hb y) := by
  rw [p4Q2PZ37ATC_pull_lift, p4Q2PZ37ATC_pull_lift, p4Q2PZ37ATC_transfer_inner]
  exact p4Q2PZ37ARA_kernel_inner H beta hb x y

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_full_eq_physical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_inFull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_pull_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_lift_white
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_range_le_white
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_range_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_equiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_equiv_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_transfer_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_transfer_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_transfer_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_transfer_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_transfer_norm_lt_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_gap_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_eigen_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATC_kernel_inner
