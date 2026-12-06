import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalProjectedSurvivorSpanV5_PZ37ASH
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSphereCoordinatesV5_PZ37ADR
import Mathlib.Tactic

/-!
# P4-Q2-PZ37ASI — actual four-coordinate compression of the projected Taylor span
Use the first column of the original SU(2) matrix. Each of the eight actual
ARZ coordinates is a signed copy of a first-column coordinate. The original
ASA right factors become signed copies indexed by four-coordinate symmetric
multisets of the SAME degree. Transfer that exact equality through the original
Haar L2 map and actual ASH projection. The local sphere relation is established
separately; further quadratic normal-form compression is not asserted here.
No change to the normalized error gate, operator, Haar measure or pins.
-/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASI_two_pos : 0 < (2 : ℕ) := by decide

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Cfg" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceConfiguration
local notation "Mu" => periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
local notation "K" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonal
local notation "Phys" => PeriodicHypercubicEvenSpecialUnitaryTransferWordPhysicalHilbert
local notation "Emb" => periodicHypercubicEvenSpecialUnitaryPhysicalExcitationL2LinearIsometry
local notation "Step" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonalTransferOperator
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator
local notation "Raw" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2
local notation "Kernel" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel
local notation "L" => periodicHypercubicEvenSpatialSliceLinkList
local notation "NK" => p4Q2PZ37ARA_normalizedKernel
local notation "h2" => p4Q2PZ37ASI_two_pos

local instance p4Q2PZ37ASI_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASI_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASI_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASI_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASI_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASI_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASI_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASI_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASI_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASI_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00

local notation "Gauge" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
local notation "Pull" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugePullbackLinearIsometry
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Idx" => PZ37ARXLocalIndex
local notation "Vtx" => PeriodicHypercubicEvenSpatialSliceVertex
local notation "All" => fun H m : ℕ => Link H → Idx m
local notation "Surv" => p4Q2PZ37ASB_survivors
local notation "Err" => p4Q2PZ37ARW_normalizedError


local notation "J8" => ((Fin 2 × Fin 2) × Bool)
local notation "J4" => (Fin 2 × Bool)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "W" => periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight
local notation "Proj" => p4Q2PZ37ASH_rightProjected
local notation "V" => p4Q2PZ37ASH_survivorSpan

abbrev PZ37ASILocalIndex (m : ℕ) := Σ k : Fin (m+1), Sym J4 k.val

/-- ARZ uses the column index first, row index second. -/
def p4Q2PZ37ASI_liftCoord (q : J4) : J8 := ((0,q.1),q.2)

def p4Q2PZ37ASI_foldCoord (q : J8) : J4 :=
  (if q.1.1 = 0 then q.1.2 else if q.1.2 = 0 then 1 else 0,q.2)

def p4Q2PZ37ASI_coordSign (q : J8) : ℝ :=
  if q.1.1 = 1 ∧ ((q.1.2 = 0 ∧ q.2 = true) ∨
      (q.1.2 = 1 ∧ q.2 = false)) then -1 else 1

theorem p4Q2PZ37ASI_coord_eq (q : J8) (g : G) :
    p4Q2PZ37ARZ_coord q g =
      p4Q2PZ37ASI_coordSign q *
        p4Q2PZ37ARZ_coord (p4Q2PZ37ASI_liftCoord (p4Q2PZ37ASI_foldCoord q)) g := by
  obtain ⟨h11,h01⟩ := p4Q2PZ37ADR_originalSecondColumn_formula g
  rcases q with ⟨⟨col,row⟩,b⟩
  fin_cases col <;> fin_cases row <;> cases b <;>
    simp [p4Q2PZ37ARZ_coord,p4Q2PZ37ASI_coordSign,
      p4Q2PZ37ASI_liftCoord,p4Q2PZ37ASI_foldCoord,h11,h01]

theorem p4Q2PZ37ASI_sphere_relation (g : G) :
    (p4Q2PZ37ARZ_coord ((0,0),true) g)^2 +
    (p4Q2PZ37ARZ_coord ((0,0),false) g)^2 +
    ((p4Q2PZ37ARZ_coord ((0,1),true) g)^2 +
    (p4Q2PZ37ARZ_coord ((0,1),false) g)^2) = 1 := by
  simpa [p4Q2PZ37ARZ_coord, Complex.normSq_apply, pow_two] using
    p4Q2PZ37ADR_originalFirstColumn_normSq_one g

def p4Q2PZ37ASI_foldIndex {m : ℕ} (j : Idx m) : PZ37ASILocalIndex m :=
  ⟨j.1, j.2.map p4Q2PZ37ASI_foldCoord⟩

def p4Q2PZ37ASI_liftIndex {m : ℕ} (j : PZ37ASILocalIndex m) : Idx m :=
  ⟨j.1, j.2.map p4Q2PZ37ASI_liftCoord⟩

theorem p4Q2PZ37ASI_degree_preserved {m : ℕ} (j : Idx m) :
    (p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASI_foldIndex j)).1.val = j.1.val := rfl

theorem p4Q2PZ37ASI_local_card (m : ℕ) :
    Fintype.card (PZ37ASILocalIndex m) = (m+4).choose 4 := by
  calc
    _ = ∑ k : Fin (m+1), (4:ℕ).multichoose k.val := by
      have hJ : Fintype.card J4 = 4 := by decide
      change Fintype.card (Σ k : Fin (m+1), Sym J4 k.val) = _
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Sym.card_sym_eq_multichoose,hJ]
    _ = ∑ k ∈ Finset.range (m+1), (4:ℕ).multichoose k :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => (4:ℕ).multichoose k) (m+1)
    _ = _ := Nat.sum_range_multichoose m 4

private def p4Q2PZ37ASI_localSign {m : ℕ} (j : Idx m) : ℝ :=
  (j.2.val.map p4Q2PZ37ASI_coordSign).prod

private theorem p4Q2PZ37ASI_local_eq {m : ℕ} (j : Idx m) (g : G) :
    (j.2.val.map (fun q => p4Q2PZ37ARZ_coord q g)).prod =
      p4Q2PZ37ASI_localSign j *
      ((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASI_foldIndex j)).2.val.map
        (fun q => p4Q2PZ37ARZ_coord q g)).prod := by
  have he : (fun q : J8 => p4Q2PZ37ARZ_coord q g) =
      (fun q : J8 => p4Q2PZ37ASI_coordSign q *
        p4Q2PZ37ARZ_coord (p4Q2PZ37ASI_liftCoord (p4Q2PZ37ASI_foldCoord q)) g) :=
    funext (fun q => p4Q2PZ37ASI_coord_eq q g)
  conv_lhs => rw [he]
  rw [Multiset.prod_map_mul]
  change _ * _ = (j.2.val.map p4Q2PZ37ASI_coordSign).prod *
    (((j.2.val.map p4Q2PZ37ASI_foldCoord).map p4Q2PZ37ASI_liftCoord).map
      (fun q => p4Q2PZ37ARZ_coord q g)).prod
  simp only [Multiset.map_map,Function.comp_def]

def p4Q2PZ37ASI_scale (H m : ℕ) (j : All H m) : ℝ :=
  ∏ l : Link H, p4Q2PZ37ASI_localSign (j l)

def p4Q2PZ37ASI_canonical (H m : ℕ) (j : All H m) : All H m :=
  fun l => p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASI_foldIndex (j l))

theorem p4Q2PZ37ASI_vertexDegree_eq (H m : ℕ) (j : All H m) (v : Vtx H) :
    p4Q2PZ37ASA_vertexDegree H m v (p4Q2PZ37ASI_canonical H m j) =
      p4Q2PZ37ASA_vertexDegree H m v j := by
  rfl

theorem p4Q2PZ37ASI_weightedRight_eq
    (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m) (A : Cfg H 2) :
    p4Q2PZ37ASA_weightedRight H beta m j A =
      p4Q2PZ37ASI_scale H m j *
        p4Q2PZ37ASA_weightedRight H beta m (p4Q2PZ37ASI_canonical H m j) A := by
  classical
  let k := p4Q2PZ37ASI_canonical H m j
  have hp : (∏ l : Link H, ((j l).2.val.map (fun q => p4Q2PZ37ARZ_coord q (A l))).prod) =
      ∏ l : Link H, p4Q2PZ37ASI_localSign (j l) *
        ((k l).2.val.map (fun q => p4Q2PZ37ARZ_coord q (A l))).prod :=
    Finset.prod_congr rfl (fun l _ => p4Q2PZ37ASI_local_eq (j l) (A l))
  change W H 2 beta A * (∏ l : Link H,
    ((j l).2.val.map (fun q => p4Q2PZ37ARZ_coord q (A l))).prod) =
    p4Q2PZ37ASI_scale H m j * (W H 2 beta A * (∏ l : Link H,
      ((k l).2.val.map (fun q => p4Q2PZ37ARZ_coord q (A l))).prod))
  rw [hp,Finset.prod_mul_distrib]
  unfold p4Q2PZ37ASI_scale
  ring

theorem p4Q2PZ37ASI_rightLp_eq
    (H : ℕ) (beta : ℝ) (m : ℕ) (j : All H m) :
    p4Q2PZ37ASA_rightLp H beta m j =
      p4Q2PZ37ASI_scale H m j •
        p4Q2PZ37ASA_rightLp H beta m (p4Q2PZ37ASI_canonical H m j) := by
  let k := p4Q2PZ37ASI_canonical H m j
  let f : ContinuousMap (Cfg H 2) ℝ :=
    ⟨p4Q2PZ37ASA_weightedRight H beta m j,p4Q2PZ37ASA_weightedRight_cont H beta m j⟩
  let g : ContinuousMap (Cfg H 2) ℝ :=
    ⟨p4Q2PZ37ASA_weightedRight H beta m k,p4Q2PZ37ASA_weightedRight_cont H beta m k⟩
  have he : f = p4Q2PZ37ASI_scale H m j • g := by
    apply ContinuousMap.ext
    intro A
    change p4Q2PZ37ASA_weightedRight H beta m j A =
      p4Q2PZ37ASI_scale H m j * p4Q2PZ37ASA_weightedRight H beta m k A
    exact p4Q2PZ37ASI_weightedRight_eq H beta m j A
  change ContinuousMap.toLp 2 (Mu H 2) ℝ f =
    p4Q2PZ37ASI_scale H m j • ContinuousMap.toLp 2 (Mu H 2) ℝ g
  rw [he,map_smul]

theorem p4Q2PZ37ASI_projected_eq
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) (j : All H m) :
    Proj H beta hb m j = p4Q2PZ37ASI_scale H m j •
      Proj H beta hb m (p4Q2PZ37ASI_canonical H m j) := by
  have h := p4Q2PZ37ASI_rightLp_eq H beta m j
  simp only [p4Q2PZ37ASH_rightProjected,h,map_smul]

/-- The actual projected span is bounded by a literal four-coordinate cover. -/
theorem p4Q2PZ37ASI_span_le_four
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta) (m : ℕ) :
    Module.finrank ℝ (V H beta hb m) ≤
      ((m+4).choose 4)^(Nat.card (Link H)) := by
  classical
  let d := Fintype.card (Link H → PZ37ASILocalIndex m)
  let e : (Link H → PZ37ASILocalIndex m) ≃ Fin d := Fintype.equivFin _
  let c : Fin d → ↥(K H 2 h2 beta hb) :=
    fun k => Proj H beta hb m (fun l => p4Q2PZ37ASI_liftIndex (e.symm k l))
  have hc (j : All H m) (_hj : j ∈ Surv H m) :
      Proj H beta hb m j ∈ Submodule.span ℝ (Set.range c) := by
    rw [p4Q2PZ37ASI_projected_eq H beta hb m j]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨e (fun l => p4Q2PZ37ASI_foldIndex (j l)),?_⟩
    change Proj H beta hb m
      (fun l => p4Q2PZ37ASI_liftIndex
        (e.symm (e (fun l => p4Q2PZ37ASI_foldIndex (j l))) l)) =
      Proj H beta hb m
        (fun l => p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASI_foldIndex (j l)))
    exact congrArg
      (fun z : Link H → PZ37ASILocalIndex m =>
        Proj H beta hb m (fun l => p4Q2PZ37ASI_liftIndex (z l)))
      (e.symm_apply_apply (fun l => p4Q2PZ37ASI_foldIndex (j l)))
  have hd : d = ((m+4).choose 4)^(Nat.card (Link H)) := by
    dsimp [d]
    rw [Fintype.card_fun,p4Q2PZ37ASI_local_card,Fintype.card_eq_nat_card]
  rw [← hd]
  exact p4Q2PZ37ASH_span_le_of_cover H beta hb m d c hc

theorem p4Q2PZ37ASI_count_le_four
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (B : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (B k) = rho k • B k)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hclose : Err H beta hb m < r) :
    p4Q2PZ37ARL_spectralCount rho r ≤
      ((((m+4).choose 4)^(Nat.card (Link H)) : ℕ) : ℝ≥0∞) := by
  have hd := p4Q2PZ37ASI_span_le_four H beta hb m
  exact (p4Q2PZ37ASH_count_le_span H beta hb B rho he m r hr hclose).trans
    (by exact_mod_cast hd)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_liftCoord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_foldCoord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_coordSign
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_coord_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_sphere_relation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_foldIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_liftIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_degree_preserved
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_local_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_canonical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_vertexDegree_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_weightedRight_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_rightLp_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_projected_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_span_le_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASI_count_le_four
