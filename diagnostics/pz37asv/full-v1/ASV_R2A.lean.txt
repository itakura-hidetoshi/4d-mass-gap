import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalEvenStarCompressionV5_PZ37ASU
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! ASV R2A: exact Gram kernel of the retained projected generators and a genuine link-indexed independent family of new coefficient relations. No physical lower rank or mass gap asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASV_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASV_two_pos

local instance p4Q2PZ37ASV_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASV_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASV_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASV_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASV_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASV_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASV_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASV_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASV_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASV_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ASV_haarOpen : Measure.IsOpenPosMeasure (normalizedCompactHaar G) := by
  dsimp [normalizedCompactHaar]
  infer_instance

local instance p4Q2PZ37ASV_sliceOpen (H : ℕ) : Measure.IsOpenPosMeasure (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance






local notation "Dir" => PeriodicHypercubicEvenSpatialDirection
local notation "F" => ZMod 2
local notation "Side" => PeriodicHypercubicEvenSideLength
local notation "Keep" => p4Q2PZ37ASS_kept
local notation "Sq" => p4Q2PZ37ASO_squareIndex
local notation "Z" => p4Q2PZ37ASO_zeroIndex
local notation "Tot" => p4Q2PZ37ASM_total
local notation "Axis1" => p4Q2PZ37ASS_axisOne
local notation "Slot" => Bool × Dir


local notation "Deg" => p4Q2PZ37ASJ_degree
local notation "Mlt" => p4Q2PZ37ASL_localMultiplicity
local notation "Star" => p4Q2PZ37AST_star
local notation "Color" => p4Q2PZ37AST_color
local notation "CS" => p4Q2PZ37AST_colorSet
local notation "Back" => p4Q2PZ37AST_back
local notation "NP" => p4Q2PZ37ASL_pattern
local notation "Closed" => p4Q2PZ37ASB_closedPatterns
local notation "Inc" => p4Q2PZ37ASA_incidence
local notation "Bd" => p4Q2PZ37ASB_boundary


open Matrix

/-- Finite coefficient synthesis, with no independence premise. -/
def p4Q2PZ37ASV_synthesis {J E : Type*} [Fintype J]
    [AddCommGroup E] [Module ℝ E] (v : J → E) :
    (J → ℝ) →ₗ[ℝ] E where
  toFun c := ∑ j, c j • v j
  map_add' c d := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r c := by
    change (∑ j, (r*c j) • v j) = r • ∑ j, c j • v j
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_smul r (c j) (v j)

local notation "Syn" => p4Q2PZ37ASV_synthesis

def p4Q2PZ37ASV_unit {J : Type*} (j : J) : J → ℝ := by
  classical
  exact fun k => if k = j then 1 else 0

local notation "UnitC" => p4Q2PZ37ASV_unit

theorem p4Q2PZ37ASV_synthesis_unit {J E : Type*} [Fintype J]
    [AddCommGroup E] [Module ℝ E] (v : J → E) (j : J) :
    Syn v (UnitC j) = v j := by
  classical
  change (∑ k : J, UnitC j k • v k) = v j
  rw [Finset.sum_eq_single j]
  · simp [p4Q2PZ37ASV_unit]
  · intro k _ hk
    simp [p4Q2PZ37ASV_unit,hk]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

theorem p4Q2PZ37ASV_synthesis_range {J E : Type*} [Fintype J]
    [AddCommGroup E] [Module ℝ E] (v : J → E) :
    LinearMap.range (Syn v) = Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · rintro x ⟨c,rfl⟩
    change (∑ j, c j • v j) ∈ Submodule.span ℝ (Set.range v)
    exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    exact ⟨UnitC j,p4Q2PZ37ASV_synthesis_unit v j⟩

def p4Q2PZ37ASV_gram {J E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : J → E) : Matrix J J ℝ :=
  Matrix.gram ℝ v

local notation "Gram" => p4Q2PZ37ASV_gram

theorem p4Q2PZ37ASV_gram_psd {J E : Type*}
    [Finite J] [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : J → E) :
    (Gram v).PosSemidef :=
  Matrix.posSemidef_gram ℝ v

theorem p4Q2PZ37ASV_gram_row {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : J → E)
    (c : J → ℝ) (j : J) :
    (Gram v).mulVecLin c j = inner ℝ (v j) (Syn v c) := by
  change (∑ k : J, inner ℝ (v j) (v k)*c k) =
    inner ℝ (v j) (∑ k, c k • v k)
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_smul_right,mul_comm]

/-- Exact kernel equality: Gram degeneracy is actual synthesis degeneracy. -/
theorem p4Q2PZ37ASV_gram_ker {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : J → E) :
    LinearMap.ker (Gram v).mulVecLin = LinearMap.ker (Syn v) := by
  ext c
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    have hrow : ∀ j, inner ℝ (v j) (Syn v c) = 0 := by
      intro j
      rw [← p4Q2PZ37ASV_gram_row v c j]
      exact congrFun h j
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change inner ℝ (∑ j, c j • v j) (Syn v c) = 0
    rw [sum_inner]
    simp only [real_inner_smul_left,hrow,mul_zero,Finset.sum_const_zero]
  · intro h
    funext j
    change (Gram v).mulVecLin c j = 0
    rw [p4Q2PZ37ASV_gram_row v c j,h,inner_zero_right]

theorem p4Q2PZ37ASV_gram_rank {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : J → E) :
    Module.finrank ℝ (LinearMap.range (Gram v).mulVecLin) =
      Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
  have h := (Gram v).mulVecLin.finrank_range_add_finrank_ker
  have hs := (Syn v).finrank_range_add_finrank_ker
  rw [p4Q2PZ37ASV_gram_ker v] at h
  rw [p4Q2PZ37ASV_synthesis_range v] at hs
  omega

theorem p4Q2PZ37ASV_gram_rank_nullity {J E : Type*} [Fintype J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : J → E) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) +
      Module.finrank ℝ (LinearMap.ker (Gram v).mulVecLin) = Fintype.card J := by
  have h := (Gram v).mulVecLin.finrank_range_add_finrank_ker
  rw [p4Q2PZ37ASV_gram_rank v,Module.finrank_pi] at h
  exact h

local notation "I" => p4Q2PZ37ASO_index
local notation "C" => p4Q2PZ37ASO_coord
local notation "B" => p4Q2PZ37ASO_generator
local notation "Proj" => p4Q2PZ37ASH_rightProjected
local notation "P" => p4Q2PZ37ASN_project

/-- Actual retained projected family on the same physical excitation carrier. -/
def p4Q2PZ37ASV_family (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) : ↥(Keep H m hm) → ↥(K H 2 h2 beta hb) :=
  fun k => Proj H beta hb m (Lift H m k.val)

local notation "Fam" => p4Q2PZ37ASV_family

theorem p4Q2PZ37ASV_span (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Submodule.span ℝ (Set.range (Fam H beta hb m hm)) = V H beta hb m :=
  (p4Q2PZ37ASS_span_eq_kept H beta hb m hm).symm

theorem p4Q2PZ37ASV_physical_rank (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (LinearMap.range (Gram (Fam H beta hb m hm)).mulVecLin) =
      Module.finrank ℝ (V H beta hb m) :=
  (p4Q2PZ37ASV_gram_rank (Fam H beta hb m hm)).trans
    (congrArg (fun s : Submodule ℝ ↥(K H 2 h2 beta hb) => Module.finrank ℝ s)
      (p4Q2PZ37ASV_span H beta hb m hm))

theorem p4Q2PZ37ASV_physical_nullity (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) +
      Module.finrank ℝ (LinearMap.ker (Gram (Fam H beta hb m hm)).mulVecLin) =
      (Keep H m hm).card := by
  have h := p4Q2PZ37ASV_gram_rank_nullity (Fam H beta hb m hm)
  rw [p4Q2PZ37ASV_span H beta hb m hm,Fintype.card_coe] at h
  exact h

theorem p4Q2PZ37ASV_coord_two_identity : (C 2 (1 : G))^2 = 0 := by
  change ((1 : Mat) 1 0).re ^ 2 = 0
  norm_num [Matrix.one_apply]

theorem p4Q2PZ37ASV_coord_two_K : (C 2 p4Q2PZ35B_quaternionK)^2 = 0 := by
  change ((p4Q2PZ35A_pauliQ2 1 0).re)^2 = 0
  norm_num [p4Q2PZ35A_pauliQ2]

theorem p4Q2PZ37ASV_square_two_ne_one (m : ℕ) (hm : 2 ≤ m) :
    Sq m hm 2 ≠ Sq m hm 1 := by
  intro h
  have he := congrArg (fun k : NIdx m => p4Q2PZ37ASR_eval m k
    p4Q2PZ35B_quaternionK) h
  change p4Q2PZ37ASR_eval m (Sq m hm 2) p4Q2PZ35B_quaternionK =
    p4Q2PZ37ASR_eval m (Sq m hm 1) p4Q2PZ35B_quaternionK at he
  rw [p4Q2PZ37ASR_eval_square,p4Q2PZ37ASR_eval_square,
    p4Q2PZ37ASV_coord_two_K,p4Q2PZ37ASQ_coord_K_one] at he
  exact zero_ne_one he

theorem p4Q2PZ37ASV_square_zero_ne_two (m : ℕ) (hm : 2 ≤ m) :
    Sq m hm 0 ≠ Sq m hm 2 := by
  intro h
  have he := congrArg (fun k : NIdx m => p4Q2PZ37ASR_eval m k (1 : G)) h
  change p4Q2PZ37ASR_eval m (Sq m hm 0) (1 : G) =
    p4Q2PZ37ASR_eval m (Sq m hm 2) (1 : G) at he
  rw [p4Q2PZ37ASR_eval_square,p4Q2PZ37ASR_eval_square,
    p4Q2PZ37ASQ_coord_one_zero,p4Q2PZ37ASV_coord_two_identity] at he
  exact one_ne_zero he

theorem p4Q2PZ37ASV_index_kept (H m : ℕ) (hm : 2 ≤ m) (a : Link H) (q : Fin 3)
    (hq : Sq m hm q ≠ Sq m hm 1) : I H m hm a q ∈ Keep H m hm := by
  apply (p4Q2PZ37ASS_kept_mem H m hm _).mpr
  refine ⟨p4Q2PZ37ASO_index_mem H m hm a q,?_⟩
  intro e he
  have h := he.1
  change I H m hm a q e = Sq m hm 1 at h
  unfold p4Q2PZ37ASO_index at h
  by_cases h₁ : e = a
  · rw [if_pos h₁] at h
    exact hq h
  · rw [if_neg h₁] at h
    exact p4Q2PZ37ASS_square_nonconstant m hm 1 h.symm

def p4Q2PZ37ASV_idx0 (H m : ℕ) (hm : 2 ≤ m) (a : Link H) : ↥(Keep H m hm) :=
  ⟨I H m hm a 0,p4Q2PZ37ASV_index_kept H m hm a 0
    (p4Q2PZ37ASR_square_ne m hm)⟩

def p4Q2PZ37ASV_idx2 (H m : ℕ) (hm : 2 ≤ m) (a : Link H) : ↥(Keep H m hm) :=
  ⟨I H m hm a 2,p4Q2PZ37ASV_index_kept H m hm a 2
    (p4Q2PZ37ASV_square_two_ne_one m hm)⟩

local notation "I0" => p4Q2PZ37ASV_idx0
local notation "I2" => p4Q2PZ37ASV_idx2

theorem p4Q2PZ37ASV_index_link (H m : ℕ) (hm : 2 ≤ m) (a b : Link H)
    (q r : Fin 3) (h : I H m hm a q = I H m hm b r) : a = b := by
  by_contra hn
  have he := congrFun h a
  unfold p4Q2PZ37ASO_index at he
  rw [if_pos rfl,if_neg hn] at he
  exact p4Q2PZ37ASS_square_nonconstant m hm q he

theorem p4Q2PZ37ASV_idx0_inj (H m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (I0 H m hm) := by
  intro a b h
  exact p4Q2PZ37ASV_index_link H m hm a b 0 0 (congrArg Subtype.val h)

theorem p4Q2PZ37ASV_idx0_ne_idx2 (H m : ℕ) (hm : 2 ≤ m) (a b : Link H) :
    I0 H m hm a ≠ I2 H m hm b := by
  intro h
  have he : I H m hm a 0 = I H m hm b 2 := congrArg Subtype.val h
  have hab := p4Q2PZ37ASV_index_link H m hm a b 0 2 he
  subst b
  have hs : I H m hm a 0 a = I H m hm a 2 a := congrFun he a
  have h0 : I H m hm a 0 a = Sq m hm 0 := by
    unfold p4Q2PZ37ASO_index
    exact if_pos rfl
  have h2' : I H m hm a 2 a = Sq m hm 2 := by
    unfold p4Q2PZ37ASO_index
    exact if_pos rfl
  exact p4Q2PZ37ASV_square_zero_ne_two m hm (h0.symm.trans (hs.trans h2'))

/-- A second genuine quaternion action, different from ASS's K action. -/
def p4Q2PZ37ASV_gamma (H : ℕ) (a : Link H) : Gauge H 2 :=
  fun v => if v = a.1 then p4Q2PZ35B_quaternionJ else 1

theorem p4Q2PZ37ASV_square_swap (H : ℕ) (a : Link H) (A : Cfg H 2) :
    (C 0 (GT H 2 (p4Q2PZ37ASV_gamma H a) A a))^2 = (C 2 (A a))^2 := by
  have h : GT H 2 (p4Q2PZ37ASV_gamma H a) A a = p4Q2PZ35B_quaternionJ * A a := by
    rw [periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply]
    simp [p4Q2PZ37ASV_gamma,p4Q2PZ37ASO_no_loop H a]
  rw [h]
  change (((p4Q2PZ35A_pauliQ1 * (A a : Mat)) 0 0).re)^2 =
    (((A a : Mat) 1 0).re)^2
  simp [p4Q2PZ35A_pauliQ1,Matrix.mul_apply,Fin.sum_univ_two]

theorem p4Q2PZ37ASV_pull_swap (H : ℕ) (beta : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (a : Link H) :
    Pull H 2 (p4Q2PZ37ASV_gamma H a) (B H beta m hm a 0) = B H beta m hm a 2 := by
  let gamma := p4Q2PZ37ASV_gamma H a
  have hmp := periodicHypercubicEvenSpecialUnitarySpatialSliceHaar_measurePreserving H 2 gamma
  have h1 : (fun A => Pull H 2 gamma (B H beta m hm a 0) A) =ᵐ[Mu H 2]
      (fun A => B H beta m hm a 0 (GT H 2 gamma A)) :=
    Lp.coeFn_compMeasurePreserving _ hmp
  have h2' := hmp.quasiMeasurePreserving.ae_eq (p4Q2PZ37ASO_generator_ae H beta m hm a 0)
  have h3 := p4Q2PZ37ASO_generator_ae H beta m hm a 2
  apply Lp.ext
  filter_upwards [h1,h2',h3] with A ha hb hc
  calc
    _ = B H beta m hm a 0 (GT H 2 gamma A) := ha
    _ = p4Q2PZ37ASA_weightedRight H beta m (Lift H m (I H m hm a 0))
          (GT H 2 gamma A) := hb
    _ = W H 2 beta A * (C 2 (A a))^2 := by
      rw [p4Q2PZ37ASO_weighted,
        periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant,
        p4Q2PZ37ASV_square_swap]
    _ = _ := (p4Q2PZ37ASO_weighted H beta m hm a 2 A).symm.trans hc.symm

theorem p4Q2PZ37ASV_family_eq (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) :
    Fam H beta hb m hm (I0 H m hm a) = Fam H beta hb m hm (I2 H m hm a) := by
  change Proj H beta hb m (Lift H m (I H m hm a 0)) =
    Proj H beta hb m (Lift H m (I H m hm a 2))
  rw [← p4Q2PZ37ASN_project_right,← p4Q2PZ37ASN_project_right]
  change P H beta hb (B H beta m hm a 0) = P H beta hb (B H beta m hm a 2)
  rw [← p4Q2PZ37ASV_pull_swap H beta m hm a,p4Q2PZ37ASN_project_gauge]

/-- The two distinct indices survived ASS, but their physical projections coincide. -/
def p4Q2PZ37ASV_relation (H m : ℕ) (hm : 2 ≤ m) (a : Link H) :
    ↥(Keep H m hm) → ℝ :=
  UnitC (I0 H m hm a) - UnitC (I2 H m hm a)

local notation "Rel" => p4Q2PZ37ASV_relation

theorem p4Q2PZ37ASV_relation_kernel (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) (a : Link H) :
    Rel H m hm a ∈ LinearMap.ker (Gram (Fam H beta hb m hm)).mulVecLin := by
  rw [p4Q2PZ37ASV_gram_ker,LinearMap.mem_ker]
  unfold p4Q2PZ37ASV_relation
  rw [map_sub,p4Q2PZ37ASV_synthesis_unit,p4Q2PZ37ASV_synthesis_unit,
    p4Q2PZ37ASV_family_eq,sub_self]

theorem p4Q2PZ37ASV_relation_eval (H m : ℕ) (hm : 2 ≤ m) (a b : Link H) :
    Rel H m hm a (I0 H m hm b) = UnitC a b := by
  classical
  have hn : I0 H m hm b ≠ I2 H m hm a := p4Q2PZ37ASV_idx0_ne_idx2 H m hm b a
  change UnitC (I0 H m hm a) (I0 H m hm b) -
    UnitC (I2 H m hm a) (I0 H m hm b) = UnitC a b
  unfold p4Q2PZ37ASV_unit
  rw [if_neg hn,sub_zero]
  by_cases h : b = a
  · subst b
    rw [if_pos rfl,if_pos rfl]
  · have hi : I0 H m hm b ≠ I0 H m hm a :=
      fun he => h (p4Q2PZ37ASV_idx0_inj H m hm he)
    rw [if_neg hi,if_neg h]

theorem p4Q2PZ37ASV_relation_synthesis_eval (H m : ℕ) (hm : 2 ≤ m)
    (c : Link H → ℝ) (a : Link H) :
    Syn (Rel H m hm) c (I0 H m hm a) = c a := by
  classical
  change (∑ e : Link H, c e • Rel H m hm e) (I0 H m hm a) = c a
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,p4Q2PZ37ASV_relation_eval]
  rw [Finset.sum_eq_single a]
  · simp [p4Q2PZ37ASV_unit]
  · intro b _ hb
    have hn : a ≠ b := Ne.symm hb
    simp [p4Q2PZ37ASV_unit,hn]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

theorem p4Q2PZ37ASV_relation_synthesis_inj (H m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (Syn (Rel H m hm)) := by
  intro c d h
  funext a
  have he := congrFun h (I0 H m hm a)
  rw [p4Q2PZ37ASV_relation_synthesis_eval,p4Q2PZ37ASV_relation_synthesis_eval] at he
  exact he

theorem p4Q2PZ37ASV_relation_range_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    LinearMap.range (Syn (Rel H m hm)) ≤
      LinearMap.ker (Gram (Fam H beta hb m hm)).mulVecLin := by
  rw [p4Q2PZ37ASV_synthesis_range]
  apply Submodule.span_le.mpr
  rintro x ⟨a,rfl⟩
  exact p4Q2PZ37ASV_relation_kernel H beta hb m hm a

theorem p4Q2PZ37ASV_nullity_ge_links (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    24*(H+1)^3 ≤ Module.finrank ℝ
      (LinearMap.ker (Gram (Fam H beta hb m hm)).mulVecLin) := by
  classical
  have h := Submodule.finrank_mono (p4Q2PZ37ASV_relation_range_le H beta hb m hm)
  rw [LinearMap.finrank_range_of_inj (p4Q2PZ37ASV_relation_synthesis_inj H m hm),
    Module.finrank_pi,Fintype.card_eq_nat_card,p4Q2PZ37ASD_link_card] at h
  exact h

theorem p4Q2PZ37ASV_rank_discount (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) + 24*(H+1)^3 ≤ (Keep H m hm).card := by
  have h := p4Q2PZ37ASV_physical_nullity H beta hb m hm
  have hd := p4Q2PZ37ASV_nullity_ge_links H beta hb m hm
  omega

theorem p4Q2PZ37ASV_rank_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    (m : ℕ) (hm : 2 ≤ m) :
    Module.finrank ℝ (V H beta hb m) ≤
      (p4Q2PZ37ASU_E6 m-3)^(4*(H+1)^3)-24*(H+1)^3 := by
  have h := (p4Q2PZ37ASV_rank_discount H beta hb m hm).trans
    (p4Q2PZ37ASU_kept_card_le H m hm)
  omega

theorem p4Q2PZ37ASV_count_le (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (basis : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (basis k) = rho k • basis k)
    (m : ℕ) (hm : 2 ≤ m) (r : ℝ) (hr : 0 < r)
    (hc : p4Q2PZ37ARW_normalizedError H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r ≤
      ((((p4Q2PZ37ASU_E6 m-3)^(4*(H+1)^3)-24*(H+1)^3 : ℕ)) : ℝ≥0∞) := by
  have h := p4Q2PZ37ASV_rank_le H beta hb m hm
  exact (p4Q2PZ37ASH_count_le_span H beta hb basis rho he m r hr hc).trans (by exact_mod_cast h)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_unit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_synthesis_unit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_synthesis_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_gram_psd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_gram_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_gram_ker
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_gram_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_gram_rank_nullity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_span
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_physical_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_physical_nullity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_coord_two_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_coord_two_K
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_square_two_ne_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_square_zero_ne_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_index_kept
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_idx0
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_idx2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_index_link
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_idx0_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_idx0_ne_idx2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_gamma
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_square_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_pull_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_family_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_relation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_relation_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_relation_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_relation_synthesis_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_relation_synthesis_inj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_relation_range_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_nullity_ge_links
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_rank_discount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_rank_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASV_count_le
