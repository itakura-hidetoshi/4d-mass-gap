import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSphereNormalSurvivorSpanV5_PZ37ASK
import Mathlib.Tactic

/-!
# P4-Q2-PZ37ASL — exact parity weights of the actual sphere normal alphabet
Count the genuine ASJ sum-of-sigma normal index, retaining the actual ASK
survivors and ASB incidence map. The local degree weight is (k+1)^2.
The finite global count is exactly the weighted sum over the original
closed parity patterns. Its growth still obstructs a fixed exponential
bound on this particular count, not on the true projected dimension.
No uniform physical spectral budget or mass gap is asserted.
-/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASL_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASL_two_pos

local instance p4Q2PZ37ASL_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASL_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASL_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASL_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASL_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASL_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASL_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASL_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASL_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASL_nontrivial : Nontrivial G := by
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



local notation "NIdx" => PZ37ASJNormalIndex
local notation "Normal" => fun H m : ℕ => Link H → NIdx m


local notation "F" => ZMod 2
local notation "Pat" => fun H : ℕ => Link H → F
local notation "Lift" => p4Q2PZ37ASK_normalLift
local notation "NS" => p4Q2PZ37ASK_normalSurvivors
local notation "Closed" => p4Q2PZ37ASB_closedPatterns
local notation "Dim" => p4Q2PZ37ASC_cycleDim
local notation "Deg" => p4Q2PZ37ASJ_degree

def p4Q2PZ37ASL_pattern (H m : ℕ) (k : Normal H m) : Pat H :=
  fun l => (Deg (k l) : F)

local notation "NP" => p4Q2PZ37ASL_pattern

theorem p4Q2PZ37ASL_pattern_eq (H m : ℕ) (k : Normal H m) :
    NP H m k = p4Q2PZ37ASB_pattern H m (Lift H m k) := by
  funext l
  change (Deg (k l) : F) = ((Lift H m k l).1.val : F)
  rw [p4Q2PZ37ASK_lift_degree]

theorem p4Q2PZ37ASL_mem (H m : ℕ) (k : Normal H m) :
    k ∈ NS H m ↔ NP H m k ∈ Closed H := by
  rw [p4Q2PZ37ASK_mem_normalSurvivors,p4Q2PZ37ASL_pattern_eq]
  simp only [p4Q2PZ37ASB_survivors,Finset.mem_filter,Finset.mem_univ,true_and]

def p4Q2PZ37ASL_localMultiplicity (m : ℕ) (p : F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun k : NIdx m => (Deg k : F) = p)).card

local notation "Mlt" => p4Q2PZ37ASL_localMultiplicity

private theorem p4Q2PZ37ASL_three_step (n : ℕ) :
    (3:ℕ).multichoose (n+1) = (3:ℕ).multichoose n+(n+2) := by
  rw [show (3:ℕ).multichoose (n+1) =
      (2:ℕ).multichoose (n+1)+(3:ℕ).multichoose n from
      Nat.multichoose_succ_succ 2 n,Nat.multichoose_two]
  omega

/-- At positive degree, the two disjoint normal-form branches contribute
the sum of two three-coordinate multiset counts. -/
theorem p4Q2PZ37ASL_degreeWeight_succ (n : ℕ) :
    (3:ℕ).multichoose (n+1)+(3:ℕ).multichoose n = (n+2)^2 := by
  induction n with
  | zero =>
    change (3:ℕ).multichoose 1+(3:ℕ).multichoose 0 = 2^2
    rw [Nat.multichoose_one_right,Nat.multichoose_zero_right]; decide
  | succ n ih =>
    have h0 := p4Q2PZ37ASL_three_step n
    have h1 := p4Q2PZ37ASL_three_step (n+1)
    calc
      _ = ((3:ℕ).multichoose (n+1)+(3:ℕ).multichoose n)+(n+3)+(n+2) := by
        omega
      _ = _ := by rw [ih]; ring

private theorem p4Q2PZ37ASL_sigma_weight (n : ℕ) (f : ℕ → ℕ) :
    (∑ j : (Σ k : Fin n, Sym (Fin 3) k.val), f j.1.val) =
      ∑ k ∈ Finset.range n, (3:ℕ).multichoose k*f k := by
  classical
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ k : Fin n, (3:ℕ).multichoose k.val*f k.val := by
      apply Finset.sum_congr rfl
      intro k _
      change (∑ _ : Sym (Fin 3) k.val, f k.val) = (3:ℕ).multichoose k.val*f k.val
      rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,
        Sym.card_sym_eq_multichoose,Fintype.card_fin]
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (3:ℕ).multichoose k*f k) n

/-- Count the two actual disjoint components before regrouping by degree. -/
theorem p4Q2PZ37ASL_local_two_sums (m : ℕ) (p : F) :
    Mlt m p =
      (∑ k ∈ Finset.range (m+1),
        if (k : F) = p then (3:ℕ).multichoose k else 0) +
      (∑ k ∈ Finset.range m,
        if ((k+1 : ℕ) : F) = p then (3:ℕ).multichoose k else 0) := by
  classical
  let A := Σ k : Fin (m+1), Sym (Fin 3) k.val
  let B := Σ k : Fin m, Sym (Fin 3) k.val
  have hU : (Finset.univ : Finset (A ⊕ B)) =
      (Finset.univ : Finset A).disjSum (Finset.univ : Finset B) := by
    ext x
    cases x <;> simp
  have hcount : Mlt m p = ∑ j : NIdx m, if (Deg j : F) = p then (1:ℕ) else 0 := by
    unfold p4Q2PZ37ASL_localMultiplicity
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [hcount]
  change (∑ j : A ⊕ B, if (Deg j : F) = p then (1:ℕ) else 0) = _
  rw [hU,Finset.sum_disjSum]
  change (∑ j : A, if (j.1.val : F) = p then (1:ℕ) else 0) +
    (∑ j : B, if ((j.1.val+1 : ℕ) : F) = p then (1:ℕ) else 0) = _
  rw [p4Q2PZ37ASL_sigma_weight (m+1) (fun k => if (k : F) = p then 1 else 0),
    p4Q2PZ37ASL_sigma_weight m (fun k => if ((k+1 : ℕ) : F) = p then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero]

theorem p4Q2PZ37ASL_step (m : ℕ) (p : F) :
    Mlt (m+1) p = Mlt m p + if ((m+1 : ℕ) : F) = p then (m+2)^2 else 0 := by
  rw [p4Q2PZ37ASL_local_two_sums (m+1) p,p4Q2PZ37ASL_local_two_sums m p]
  rw [Finset.sum_range_succ
    (fun k : ℕ => if (k : F) = p then (3:ℕ).multichoose k else 0) (m+1),
    Finset.sum_range_succ
    (fun k : ℕ => if ((k+1 : ℕ) : F) = p then (3:ℕ).multichoose k else 0) m]
  by_cases hp : ((m+1 : ℕ) : F) = p
  · simp only [if_pos hp]
    rw [← p4Q2PZ37ASL_degreeWeight_succ m]
    ac_rfl
  · simp only [if_neg hp,add_zero]

theorem p4Q2PZ37ASL_range_formula (m : ℕ) (p : F) :
    Mlt m p = ∑ k ∈ Finset.range (m+1), if (k : F) = p then (k+1)^2 else 0 := by
  induction m with
  | zero =>
    rw [p4Q2PZ37ASL_local_two_sums]
    simp
  | succ m ih =>
    rw [p4Q2PZ37ASL_step,ih]
    exact (Finset.sum_range_succ
      (fun k : ℕ => if (k : F) = p then (k+1)^2 else 0) (m+1)).symm

private theorem p4Q2PZ37ASL_two_univ : (Finset.univ : Finset F) = {0,1} := by decide

theorem p4Q2PZ37ASL_local_total (m : ℕ) :
    Mlt m 0+Mlt m 1 = (m+3).choose 3+(m+2).choose 3 := by
  classical
  have h : (Finset.univ : Finset (NIdx m)).card =
      ∑ p : F, (Finset.univ.filter (fun k : NIdx m => (Deg k : F) = p)).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ,p4Q2PZ37ASJ_local_card] at h
  change (m+3).choose 3+(m+2).choose 3 = ∑ p : F, Mlt m p at h
  rw [p4Q2PZ37ASL_two_univ] at h
  have h01 : (0 : F) ∉ ({1} : Finset F) := by decide
  rw [Finset.sum_insert h01,Finset.sum_singleton] at h
  exact h.symm

theorem p4Q2PZ37ASL_pattern_fiber_card (H m : ℕ) (p : Pat H) :
    (Finset.univ.filter (fun j : Normal H m => NP H m j = p)).card =
      ∏ l : Link H, Mlt m (p l) := by
  classical
  have hs : Finset.univ.filter (fun j : Normal H m => NP H m j = p) =
      Fintype.piFinset (fun l : Link H =>
        Finset.univ.filter (fun j : NIdx m => (Deg j : F) = p l)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    change (NP H m j = p) ↔ ∀ l, NP H m j l = p l
    exact funext_iff
  rw [hs,Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro l _
  rfl

/-- Exact weighted count of ASK's actual surviving normal-form indices. -/
theorem p4Q2PZ37ASL_survivor_card (H m : ℕ) :
    (NS H m).card = ∑ p ∈ Closed H, ∏ l : Link H, Mlt m (p l) := by
  classical
  have he : NS H m = Finset.univ.filter (fun k : Normal H m => NP H m k ∈ Closed H) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact p4Q2PZ37ASL_mem H m k
  rw [he,← Finset.sum_card_fiberwise_eq_card_filter Finset.univ (Closed H) (NP H m)]
  apply Finset.sum_congr rfl
  intro p _
  exact p4Q2PZ37ASL_pattern_fiber_card H m p

theorem p4Q2PZ37ASL_local_ge_degree (m k : ℕ) (p : F)
    (hk : k ≤ m) (hp : (k : F) = p) :
    (k+1)^2 ≤ Mlt m p := by
  classical
  rw [p4Q2PZ37ASL_range_formula]
  have hk' : k ∈ Finset.range (m+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have h : (if (k : F) = p then (k+1)^2 else 0) ≤
      ∑ j ∈ Finset.range (m+1), if (j : F) = p then (j+1)^2 else 0 :=
    Finset.single_le_sum (f := fun j : ℕ => if (j : F) = p then (j+1)^2 else 0)
      (fun j _ => Nat.zero_le _) hk'
  simpa only [if_pos hp] using h

private theorem p4Q2PZ37ASL_parity_cases (p : F) : p = 0 ∨ p = 1 := by
  have hp : p ∈ (Finset.univ : Finset F) := Finset.mem_univ _
  rw [p4Q2PZ37ASL_two_univ] at hp
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hp

theorem p4Q2PZ37ASL_local_ge_one (m : ℕ) (hm : 1 ≤ m) (p : F) :
    1 ≤ Mlt m p := by
  rcases p4Q2PZ37ASL_parity_cases p with rfl | rfl
  · exact (show 1 ≤ (0+1:ℕ)^2 by decide).trans
      (p4Q2PZ37ASL_local_ge_degree m 0 0 (by omega) (by decide))
  · exact (show 1 ≤ (1+1:ℕ)^2 by decide).trans
      (p4Q2PZ37ASL_local_ge_degree m 1 1 hm (by decide))

theorem p4Q2PZ37ASL_survivors_ge_weight (H m b : ℕ)
    (hb : ∀ p : F, b ≤ Mlt m p) :
    2^(Dim H)*b^(Nat.card (Link H)) ≤ (NS H m).card := by
  classical
  rw [p4Q2PZ37ASL_survivor_card]
  calc
    _ = ∑ p ∈ Closed H, b^(Nat.card (Link H)) := by
      rw [Finset.sum_const,Nat.nsmul_eq_mul,p4Q2PZ37ASC_closed_card]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      calc
        b^(Nat.card (Link H)) = ∏ _l : Link H, b := by
          rw [Finset.prod_const,Finset.card_univ,Fintype.card_eq_nat_card]
        _ ≤ _ := by
          apply Finset.prod_le_prod
          · intro l _
            exact Nat.zero_le _
          · intro l _
            exact hb (p l)

theorem p4Q2PZ37ASL_survivors_ge_numeric (H m : ℕ) (hm : 1 ≤ m) :
    2^(16*(H+1)^3+1) ≤ (NS H m).card := by
  simpa only [one_pow,mul_one,p4Q2PZ37ASD_cycleDim_numeric] using
    p4Q2PZ37ASL_survivors_ge_weight H m 1 (p4Q2PZ37ASL_local_ge_one m hm)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_pattern
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_pattern_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_localMultiplicity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_degreeWeight_succ
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_local_two_sums
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_range_formula
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_local_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_pattern_fiber_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_survivor_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_local_ge_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_local_ge_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_survivors_ge_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASL_survivors_ge_numeric
