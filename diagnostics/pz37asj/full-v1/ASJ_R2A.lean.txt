import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalFourCoordinateSpanV5_PZ37ASI
import Mathlib.Tactic

/-!
# P4-Q2-PZ37ASJ — genuine sphere polynomial normal forms
Use the actual ASI first-column coordinates, with no change of group or
Haar measure. Reduce the fourth coordinate by the certified sphere
identity. A finite configuration-independent coefficient vector has
support only at degrees no larger than the input and of the same parity.
The finite local normal alphabet is counted exactly. The global weighted
product, Haar L2 and excitation projection transfer remain a separate
gate. No uniform spectral budget or mass gap is asserted.
-/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASJ_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASJ_two_pos

local instance p4Q2PZ37ASJ_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASJ_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASJ_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASJ_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASJ_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASJ_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASJ_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASJ_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASJ_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASJ_nontrivial : Nontrivial G := by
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


local notation "J3" => Fin 3
local notation "Dq" => ((1,false) : J4)

def p4Q2PZ37ASJ_smallCoord (q : J3) : J4 :=
  ![(0,true),(0,false),(1,true)] q

private def p4Q2PZ37ASJ_eval4 (q : J4) (g : G) : ℝ :=
  p4Q2PZ37ARZ_coord (p4Q2PZ37ASI_liftCoord q) g

private def p4Q2PZ37ASJ_x (q : J3) (g : G) : ℝ :=
  p4Q2PZ37ASJ_eval4 (p4Q2PZ37ASJ_smallCoord q) g

local notation "X" => p4Q2PZ37ASJ_x
local notation "D" => p4Q2PZ37ASJ_eval4 Dq

theorem p4Q2PZ37ASJ_square (g : G) :
    (D g)^2 = 1 - (X 0 g)^2 - (X 1 g)^2 - (X 2 g)^2 := by
  have hs := p4Q2PZ37ASI_sphere_relation g
  change (X 0 g)^2 + (X 1 g)^2 + ((X 2 g)^2 + (D g)^2) = 1 at hs
  linarith

/-- The second summand is empty at m=0. -/
abbrev PZ37ASJNormalIndex (m : ℕ) :=
  (Σ k : Fin (m+1), Sym J3 k.val) ⊕ (Σ k : Fin m, Sym J3 k.val)

local notation "NIdx" => PZ37ASJNormalIndex

def p4Q2PZ37ASJ_degree {m : ℕ} : NIdx m → ℕ
  | Sum.inl k => k.1.val
  | Sum.inr k => k.1.val+1

def p4Q2PZ37ASJ_lift {m : ℕ} : NIdx m → PZ37ASILocalIndex m
  | Sum.inl k => ⟨k.1,k.2.map p4Q2PZ37ASJ_smallCoord⟩
  | Sum.inr k =>
    ⟨⟨k.1.val+1, Nat.succ_lt_succ k.1.isLt⟩,
      Sym.cons Dq (k.2.map p4Q2PZ37ASJ_smallCoord)⟩

theorem p4Q2PZ37ASJ_lift_degree {m : ℕ} (k : NIdx m) :
    (p4Q2PZ37ASJ_lift k).1.val = p4Q2PZ37ASJ_degree k := by
  cases k <;> rfl

theorem p4Q2PZ37ASJ_degree_le {m : ℕ} (k : NIdx m) :
    p4Q2PZ37ASJ_degree k ≤ m := by
  rcases k with k | k
  · have h := k.1.isLt
    change k.1.val ≤ m
    omega
  · have h := k.1.isLt
    change k.1.val+1 ≤ m
    omega

private theorem p4Q2PZ37ASJ_three_card (m : ℕ) :
    Fintype.card (Σ k : Fin (m+1), Sym J3 k.val) = (m+3).choose 3 := by
  calc
    _ = ∑ k : Fin (m+1), (3:ℕ).multichoose k.val := by
      rw [Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro k _
      rw [Sym.card_sym_eq_multichoose,Fintype.card_fin]
    _ = ∑ k ∈ Finset.range (m+1), (3:ℕ).multichoose k :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => (3:ℕ).multichoose k) (m+1)
    _ = _ := Nat.sum_range_multichoose m 3

theorem p4Q2PZ37ASJ_local_card (m : ℕ) :
    Fintype.card (NIdx m) = (m+3).choose 3 + (m+2).choose 3 := by
  change Fintype.card ((Σ k : Fin (m+1), Sym J3 k.val) ⊕
    (Σ k : Fin m, Sym J3 k.val)) = _
  rw [Fintype.card_sum,p4Q2PZ37ASJ_three_card]
  cases m with
  | zero => simp
  | succ m => rw [p4Q2PZ37ASJ_three_card]

private def p4Q2PZ37ASJ_core (s : Multiset J3) (n : ℕ) (g : G) : ℝ :=
  (s.map (fun q => X q g)).prod * (D g)^n

private def p4Q2PZ37ASJ_normalVal {m : ℕ} (k : NIdx m) (g : G) : ℝ :=
  match k with
  | Sum.inl k => p4Q2PZ37ASJ_core k.2.val 0 g
  | Sum.inr k => p4Q2PZ37ASJ_core k.2.val 1 g

local notation "Core" => p4Q2PZ37ASJ_core
local notation "Val" => p4Q2PZ37ASJ_normalVal

private theorem p4Q2PZ37ASJ_local_liftVal {m : ℕ} (k : NIdx m) (g : G) :
    ((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift k)).2.val.map
      (fun q => p4Q2PZ37ARZ_coord q g)).prod = Val k g := by
  rcases k with ⟨n,s⟩ | ⟨n,s⟩
  · change (((s.val.map p4Q2PZ37ASJ_smallCoord).map
        p4Q2PZ37ASI_liftCoord).map (fun q => p4Q2PZ37ARZ_coord q g)).prod =
      (s.val.map (fun q => X q g)).prod * (D g)^0
    rw [pow_zero,mul_one]
    simp only [Multiset.map_map,Function.comp_def]; rfl
  · change ((((Dq ::ₘ s.val.map p4Q2PZ37ASJ_smallCoord).map
        p4Q2PZ37ASI_liftCoord)).map (fun q => p4Q2PZ37ARZ_coord q g)).prod =
      (s.val.map (fun q => X q g)).prod * (D g)^1
    simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.map_map,
      Function.comp_def,pow_one]
    exact mul_comm _ _

private theorem p4Q2PZ37ASJ_reduce (s : Multiset J3) (n : ℕ) (g : G) :
    Core s (n+2) g = Core s n g -
      Core (0 ::ₘ 0 ::ₘ s) n g -
      Core (1 ::ₘ 1 ::ₘ s) n g -
      Core (2 ::ₘ 2 ::ₘ s) n g := by
  unfold p4Q2PZ37ASJ_core
  simp only [Multiset.map_cons,Multiset.prod_cons,pow_add]
  rw [p4Q2PZ37ASJ_square]
  ring

/-- Every coefficient outside the original degree and parity is zero. -/
def p4Q2PZ37ASJ_expands (m : ℕ) (s : Multiset J3) (n : ℕ) : Prop :=
  ∃ u : NIdx m → ℝ,
    (∀ g : G, Core s n g = ∑ k : NIdx m, u k * Val k g) ∧
    (∀ k : NIdx m, s.card+n < p4Q2PZ37ASJ_degree k ∨
      p4Q2PZ37ASJ_degree k % 2 ≠ (s.card+n) % 2 → u k = 0)

private theorem p4Q2PZ37ASJ_single (m : ℕ) (s : Multiset J3) (n : ℕ)
    (hn : n ≤ 1) (hs : s.card+n ≤ m) :
    p4Q2PZ37ASJ_expands m s n := by
  classical
  have hk : ∃ k : NIdx m, p4Q2PZ37ASJ_degree k = s.card+n ∧
      ∀ g : G, Core s n g = Val k g := by
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact ⟨Sum.inl ⟨⟨s.card,by omega⟩,⟨s,rfl⟩⟩,rfl,fun _ => rfl⟩
    · exact ⟨Sum.inr ⟨⟨s.card,by omega⟩,⟨s,rfl⟩⟩,rfl,fun _ => rfl⟩
  obtain ⟨k,hdeg,hval⟩ := hk
  refine ⟨fun t => if t = k then 1 else 0,?_,?_⟩
  · intro g
    rw [hval]
    simp [ite_mul]
  · intro t ht
    have hne : t ≠ k := by
      intro he
      subst t
      rw [hdeg] at ht
      simp at ht
    exact if_neg hne

private theorem p4Q2PZ37ASJ_step (m n : ℕ) (s : Multiset J3)
    (hs : s.card+(n+2) ≤ m)
    (ih : ∀ t : Multiset J3, t.card+n ≤ m → p4Q2PZ37ASJ_expands m t n) :
    p4Q2PZ37ASJ_expands m s (n+2) := by
  obtain ⟨u0,h0,p0⟩ := ih s (by omega)
  obtain ⟨u1,h1,p1⟩ := ih (0 ::ₘ 0 ::ₘ s) (by simp only [Multiset.card_cons]; omega)
  obtain ⟨u2,h2',p2⟩ := ih (1 ::ₘ 1 ::ₘ s) (by simp only [Multiset.card_cons]; omega)
  obtain ⟨u3,h3,p3⟩ := ih (2 ::ₘ 2 ::ₘ s) (by simp only [Multiset.card_cons]; omega)
  refine ⟨fun k => u0 k-u1 k-u2 k-u3 k,?_,?_⟩
  · intro g
    rw [p4Q2PZ37ASJ_reduce,h0 g,h1 g,h2' g,h3 g]
    simp only [sub_mul,Finset.sum_sub_distrib]
  · intro k hk
    have hbase : s.card+n < p4Q2PZ37ASJ_degree k ∨
        p4Q2PZ37ASJ_degree k % 2 ≠ (s.card+n)%2 := by omega
    have hadd (q : J3) : (q ::ₘ q ::ₘ s).card+n < p4Q2PZ37ASJ_degree k ∨
        p4Q2PZ37ASJ_degree k % 2 ≠ ((q ::ₘ q ::ₘ s).card+n)%2 := by
      simp only [Multiset.card_cons]
      omega
    change u0 k-u1 k-u2 k-u3 k = 0
    rw [p0 k hbase,p1 k (hadd 0),p2 k (hadd 1),p3 k (hadd 2)]
    ring

/-- Ordinary paired induction; every recurrence lowers the distinguished
exponent by two. -/
theorem p4Q2PZ37ASJ_core_expansion (m n : ℕ) (s : Multiset J3)
    (hs : s.card+n ≤ m) : p4Q2PZ37ASJ_expands m s n := by
  have h : ∀ j : ℕ,
      (∀ t : Multiset J3, t.card+j ≤ m → p4Q2PZ37ASJ_expands m t j) ∧
      (∀ t : Multiset J3, t.card+(j+1) ≤ m → p4Q2PZ37ASJ_expands m t (j+1)) := by
    intro j
    induction j with
    | zero =>
      exact ⟨fun t ht => p4Q2PZ37ASJ_single m t 0 (by decide) ht,
        fun t ht => p4Q2PZ37ASJ_single m t 1 (by decide) ht⟩
    | succ j ih =>
      refine ⟨ih.2,?_⟩
      intro t ht
      exact p4Q2PZ37ASJ_step m j t ht ih.1
  exact (h n).1 s hs

private theorem p4Q2PZ37ASJ_coord_cases (q : J4) :
    q = Dq ∨ ∃ v : J3, p4Q2PZ37ASJ_smallCoord v = q := by
  revert q
  decide

private theorem p4Q2PZ37ASJ_split (s : Multiset J4) :
    ∃ t : Multiset J3, ∃ n : ℕ, s.card = t.card+n ∧
      ∀ g : G, (s.map (fun q => p4Q2PZ37ASJ_eval4 q g)).prod = Core t n g := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,rfl,by intro g; simp [p4Q2PZ37ASJ_core]⟩
  | cons q s ih =>
    obtain ⟨t,n,hcard,hval⟩ := ih
    rcases p4Q2PZ37ASJ_coord_cases q with hq | ⟨v,hv⟩
    · subst q
      refine ⟨t,n+1,?_,?_⟩
      · rw [Multiset.card_cons,hcard]; omega
      · intro g
        rw [Multiset.map_cons,Multiset.prod_cons,hval]
        unfold p4Q2PZ37ASJ_core
        rw [pow_succ]
        ring
    · refine ⟨v ::ₘ t,n,?_,?_⟩
      · simp only [Multiset.card_cons,hcard]
        omega
      · intro g
        rw [← hv,Multiset.map_cons,Multiset.prod_cons,hval]
        unfold p4Q2PZ37ASJ_core
        rw [Multiset.map_cons,Multiset.prod_cons]
        change X v g * ((t.map (fun q => X q g)).prod * (D g)^n) = _
        ring

/-- The actual lifted ASI monomial has a finite normal-form expansion.
No nonzero coefficient can increase degree or change parity. -/
theorem p4Q2PZ37ASJ_local_expansion (m : ℕ) (j : PZ37ASILocalIndex m) :
    ∃ u : NIdx m → ℝ,
      (∀ g : G, ((p4Q2PZ37ASI_liftIndex j).2.val.map
          (fun q => p4Q2PZ37ARZ_coord q g)).prod =
        ∑ k : NIdx m, u k *
          ((p4Q2PZ37ASI_liftIndex (p4Q2PZ37ASJ_lift k)).2.val.map
            (fun q => p4Q2PZ37ARZ_coord q g)).prod) ∧
      (∀ k : NIdx m, j.1.val < p4Q2PZ37ASJ_degree k ∨
        p4Q2PZ37ASJ_degree k % 2 ≠ j.1.val % 2 → u k = 0) := by
  obtain ⟨s,n,hcard,hval⟩ := p4Q2PZ37ASJ_split j.2.val
  have hj : j.2.val.card = j.1.val := j.2.property
  have hbound : s.card+n ≤ m := by
    have h := j.1.isLt
    omega
  obtain ⟨u,hu,hp⟩ := p4Q2PZ37ASJ_core_expansion m n s hbound
  refine ⟨u,?_,?_⟩
  · intro g
    have hl : ((p4Q2PZ37ASI_liftIndex j).2.val.map
          (fun q => p4Q2PZ37ARZ_coord q g)).prod =
        (j.2.val.map (fun q => p4Q2PZ37ASJ_eval4 q g)).prod := by
      change ((j.2.val.map p4Q2PZ37ASI_liftCoord).map
        (fun q => p4Q2PZ37ARZ_coord q g)).prod = _
      rw [Multiset.map_map]; rfl
    rw [hl,hval g,hu g]
    apply Finset.sum_congr rfl
    intro k _
    rw [p4Q2PZ37ASJ_local_liftVal]
  · intro k hk
    apply hp k
    rw [← hcard,hj]
    exact hk

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_smallCoord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_lift_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_degree_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_local_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_expands
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_core_expansion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASJ_local_expansion
