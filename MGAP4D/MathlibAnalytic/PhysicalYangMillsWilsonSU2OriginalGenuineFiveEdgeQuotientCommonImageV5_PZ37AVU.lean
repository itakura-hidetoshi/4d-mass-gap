import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineMiddlePairProjectorSewnQuotientV5_PZ37AVT
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRightTripleSewnQuotientV5_PZ37AVR
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRightPairProjectorSewnQuotientV5_PZ37AVP
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineSharedPairProjectorSewnQuotientV5_PZ37AVN
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineSharedChannelLocalEdgeIdentificationV5_PZ37AVL
import Mathlib.Tactic

/-! AVU: reconstruct the entire genuine Haar image from the dependent
finite family of actual synthesis-kernel quotients on each of the five
edges. All channels and coefficient kernels remain explicit. The
edge presentation changes are transported through the common image
and agree componentwise with the already certified local recouplings.
The global pentagon comparison is reserved for a subsequent leaf. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 3000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
local notation "J" => p4Q2PZ37AVH_project

section FiniteSum
variable {ρ E : Type} [Fintype ρ]

theorem p4Q2PZ37AVU_sum_mulVec (D : E → Matrix ρ ρ ℝ) (s : Finset E)
    (v : ρ → ℝ) : (∑ i ∈ s, D i).mulVec v=∑ i ∈ s, (D i).mulVec v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi,Matrix.add_mulVec,ih]

theorem p4Q2PZ37AVU_fin_orth {n : ℕ} (D : ℕ → Matrix ρ ρ ℝ)
    (h : ∀ i j : ℕ, D i*D j=if i=j then D j else 0) (i j : Fin n) :
    D i.val*D j.val=if i=j then D j.val else 0 := by
  by_cases hij : i=j
  · subst j
    simpa only [if_pos rfl] using h i.val i.val
  · have hv : i.val≠j.val := fun e => hij (Fin.ext e)
    simpa only [if_neg hij,if_neg hv] using h i.val j.val

end FiniteSum

section QuotientFamily
variable {ρ E : Type} [Fintype ρ] [Fintype E]
variable {I : E → Type} [∀ i, Fintype (I i)]

abbrev p4Q2PZ37AVU_family (W : (i : E) → Matrix ρ (I i) ℝ) :=
  ∀ i : E, (I i → ℝ) ⧸ LinearMap.ker (W i).mulVecLin
local notation "QF" => p4Q2PZ37AVU_family

def p4Q2PZ37AVU_sumSynthesis (W : (i : E) → Matrix ρ (I i) ℝ) : QF W →ₗ[ℝ] (ρ → ℝ) := by
  refine { toFun := fun x => ∑ i, QS (W i) (x i), map_add' := ?_, map_smul' := ?_ }
  · intro x y
    change (∑ i, QS (W i) (x i+y i))=(∑ i, QS (W i) (x i))+(∑ i, QS (W i) (y i))
    simp only [map_add,Finset.sum_add_distrib]
  · intro c x
    change (∑ i, QS (W i) (c • x i))=c • (∑ i, QS (W i) (x i))
    simp only [map_smul,Finset.smul_sum]
local notation "SS" => p4Q2PZ37AVU_sumSynthesis

theorem p4Q2PZ37AVU_sector_action (D : E → Matrix ρ ρ ℝ) (W : (i : E) → Matrix ρ (I i) ℝ)
    (hr : ∀ i, LinearMap.range (W i).mulVecLin=LinearMap.range (D i).mulVecLin)
    (ho : ∀ i j : E, D i*D j=if i=j then D j else 0)
    (x : QF W) (i : E) :
    (D i).mulVec (SS W x)=QS (W i) (x i) := by
  classical
  change (D i).mulVecLin (∑ j, QS (W j) (x j))=_
  rw [map_sum,Finset.sum_eq_single i]
  · exact p4Q2PZ37AVN_quot_fixed (W i) (D i) (hr i) (by rw [ho,if_pos rfl]) (x i)
  · intro j _ hj
    change (D i).mulVec (QS (W j) (x j))=0
    have hf := p4Q2PZ37AVN_quot_fixed (W j) (D j) (hr j) (by rw [ho,if_pos rfl]) (x j)
    calc
      _ = (D i).mulVec ((D j).mulVec (QS (W j) (x j))) :=
        congrArg (fun v => (D i).mulVec v) hf.symm
      _ = _ := by rw [Matrix.mulVec_mulVec,ho,if_neg (Ne.symm hj),Matrix.zero_mulVec]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem p4Q2PZ37AVU_sum_injective (D : E → Matrix ρ ρ ℝ) (W : (i : E) → Matrix ρ (I i) ℝ)
    (hr : ∀ i, LinearMap.range (W i).mulVecLin=LinearMap.range (D i).mulVecLin)
    (ho : ∀ i j : E, D i*D j=if i=j then D j else 0) :
    Function.Injective (SS W) := by
  intro x y h
  funext i
  apply p4Q2PZ37AVK_quotSynthesis_injective (W i)
  have e := congrArg (fun v => (D i).mulVec v) h
  change (D i).mulVec (SS W x) = (D i).mulVec (SS W y) at e
  rw [p4Q2PZ37AVU_sector_action D W hr ho x i,p4Q2PZ37AVU_sector_action D W hr ho y i] at e
  exact e

theorem p4Q2PZ37AVU_total_sector (D : E → Matrix ρ ρ ℝ) (T : Matrix ρ ρ ℝ)
    (hc : ∑ i, D i=T) (ho : ∀ i j : E, D i*D j=if i=j then D j else 0) (i : E) : T*D i=D i := by
  classical
  rw [← hc,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [ho,if_pos rfl]
  · intro j _ hj
    rw [ho,if_neg hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem p4Q2PZ37AVU_sum_fixed (D : E → Matrix ρ ρ ℝ) (T : Matrix ρ ρ ℝ) (W : (i : E) → Matrix ρ (I i) ℝ)
    (hr : ∀ i, LinearMap.range (W i).mulVecLin=LinearMap.range (D i).mulVecLin)
    (hc : ∑ i, D i=T) (ho : ∀ i j : E, D i*D j=if i=j then D j else 0)
    (x : QF W) : T.mulVec (SS W x)=SS W x := by
  classical
  change T.mulVecLin (∑ i, QS (W i) (x i))=∑ i, QS (W i) (x i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change T.mulVec (QS (W i) (x i))=_
  have hf := p4Q2PZ37AVN_quot_fixed (W i) (D i) (hr i) (by rw [ho,if_pos rfl]) (x i)
  calc
    _ = T.mulVec ((D i).mulVec (QS (W i) (x i))) := congrArg (fun v => T.mulVec v) hf.symm
    _ = _ := by rw [Matrix.mulVec_mulVec,p4Q2PZ37AVU_total_sector D T hc ho i,hf]

def p4Q2PZ37AVU_totalMap (D : E → Matrix ρ ρ ℝ) (T : Matrix ρ ρ ℝ) (W : (i : E) → Matrix ρ (I i) ℝ)
    (hr : ∀ i, LinearMap.range (W i).mulVecLin=LinearMap.range (D i).mulVecLin)
    (hc : ∑ i, D i=T) (ho : ∀ i j : E, D i*D j=if i=j then D j else 0) :
    QF W →ₗ[ℝ] LinearMap.range T.mulVecLin :=
  LinearMap.codRestrict (LinearMap.range T.mulVecLin) (SS W)
    (fun x => ⟨SS W x,p4Q2PZ37AVU_sum_fixed D T W hr hc ho x⟩)

theorem p4Q2PZ37AVU_totalMap_bijective (D : E → Matrix ρ ρ ℝ) (T : Matrix ρ ρ ℝ) (W : (i : E) → Matrix ρ (I i) ℝ)
    (hr : ∀ i, LinearMap.range (W i).mulVecLin=LinearMap.range (D i).mulVecLin)
    (hc : ∑ i, D i=T) (ho : ∀ i j : E, D i*D j=if i=j then D j else 0) :
    Function.Bijective (p4Q2PZ37AVU_totalMap D T W hr hc ho) := by
  classical
  constructor
  · intro x y h
    apply p4Q2PZ37AVU_sum_injective D W hr ho
    exact congrArg Subtype.val h
  · intro y
    obtain ⟨v,hv⟩ := y.property
    have hex : ∀ i : E, ∃ x : (I i → ℝ) ⧸ LinearMap.ker (W i).mulVecLin,
        QS (W i) x=(D i).mulVec v := by
      intro i
      have hm : (D i).mulVec v ∈ LinearMap.range (D i).mulVecLin := ⟨v,rfl⟩
      rw [← hr i] at hm
      obtain ⟨w,hw⟩ := hm
      refine ⟨(LinearMap.ker (W i).mulVecLin).mkQ w,?_⟩
      rw [p4Q2PZ37AVK_quotSynthesis_mk]
      exact hw
    choose x hx using hex
    refine ⟨x,Subtype.ext ?_⟩
    change (∑ i, QS (W i) (x i))=(y : ρ → ℝ)
    calc
      _ = ∑ i, (D i).mulVec v := Finset.sum_congr rfl (fun i _ => hx i)
      _ = (∑ i, D i).mulVec v := (p4Q2PZ37AVU_sum_mulVec D Finset.univ v).symm
      _ = _ := by rw [hc]; exact hv

def p4Q2PZ37AVU_totalEquiv (D : E → Matrix ρ ρ ℝ) (T : Matrix ρ ρ ℝ) (W : (i : E) → Matrix ρ (I i) ℝ)
    (hr : ∀ i, LinearMap.range (W i).mulVecLin=LinearMap.range (D i).mulVecLin)
    (hc : ∑ i, D i=T) (ho : ∀ i j : E, D i*D j=if i=j then D j else 0) :
    QF W ≃ₗ[ℝ] LinearMap.range T.mulVecLin :=
  LinearEquiv.ofBijective (p4Q2PZ37AVU_totalMap D T W hr hc ho)
    (p4Q2PZ37AVU_totalMap_bijective D T W hr hc ho)
end QuotientFamily

section Presentations
variable {V V' H : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [AddCommGroup H] [Module ℝ H]

def p4Q2PZ37AVU_changePresentation (L : V ≃ₗ[ℝ] H) (R : V' ≃ₗ[ℝ] H) : V' ≃ₗ[ℝ] V :=
  R.trans L.symm

theorem p4Q2PZ37AVU_presentation_image (L : V ≃ₗ[ℝ] H) (R : V' ≃ₗ[ℝ] H) (x : V') :
    L (p4Q2PZ37AVU_changePresentation L R x)=R x := by
  exact L.apply_symm_apply (R x)
end Presentations

section Genuine
variable (a b c d q j k l m s : ℕ)
local notation "n" => (a+b+c+d)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))
local notation "D15" => (p4Q2PZ37AVL_sectorProject a b c d q j k l m s)
local notation "Z15" => (p4Q2PZ37AVJ_sector a b c d j k l m)

theorem p4Q2PZ37AVU_left15_range (t : Fin (a+b+c+1)) :
    LinearMap.range (p4Q2PZ37AVK_leftSynthesis a b c d q j k l m t.val s).mulVecLin=
      LinearMap.range (D15 t.val).mulVecLin := by
  rw [p4Q2PZ37AVK_left_range]
  exact p4Q2PZ37AVR_supported_range n q s (Z15 t.val s)
    (p4Q2PZ37AVJ_sector_inter a b c d j k l m t.val s)
    (p4Q2PZ37AVJ_sector_idem a b c d j k l m t.val s)

theorem p4Q2PZ37AVU_right15_range (t : Fin (a+b+c+1)) :
    LinearMap.range (p4Q2PZ37AVK_rightSynthesis a b c d q j k l m t.val s).mulVecLin=
      LinearMap.range (D15 t.val).mulVecLin := by
  rw [p4Q2PZ37AVK_right_range]
  exact p4Q2PZ37AVR_supported_range n q s (Z15 t.val s)
    (p4Q2PZ37AVJ_sector_inter a b c d j k l m t.val s)
    (p4Q2PZ37AVJ_sector_idem a b c d j k l m t.val s)

def p4Q2PZ37AVU_left12 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (a+b+1) => (p4Q2PZ37AVM_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (a+b+1) => p4Q2PZ37AVN_leftSynthesis a b c d q j k l m s t)
    (fun t => p4Q2PZ37AVN_left_range a b c d q j k l m s t)
    (p4Q2PZ37AVM_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVM_sectorProject a b c d q j k l m s) (p4Q2PZ37AVM_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_right12 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (a+b+1) => (p4Q2PZ37AVM_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (a+b+1) => p4Q2PZ37AVN_rightSynthesis a b c d q j k l m s t)
    (fun t => p4Q2PZ37AVN_right_range a b c d q j k l m s t)
    (p4Q2PZ37AVM_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVM_sectorProject a b c d q j k l m s) (p4Q2PZ37AVM_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_edge12 :=
  p4Q2PZ37AVU_changePresentation (p4Q2PZ37AVU_left12 a b c d q j k l m s) (p4Q2PZ37AVU_right12 a b c d q j k l m s)

theorem p4Q2PZ37AVU_edge12_componentwise (x : _) :
    p4Q2PZ37AVU_edge12 a b c d q j k l m s x=
      fun t : Fin (a+b+1) => p4Q2PZ37AVN_quotient a b c d q j k l m s t (x t) := by
  apply (p4Q2PZ37AVU_left12 a b c d q j k l m s).injective
  unfold p4Q2PZ37AVU_edge12
  rw [p4Q2PZ37AVU_presentation_image]
  apply Subtype.ext
  change (∑ t : Fin (a+b+1), QS (p4Q2PZ37AVN_rightSynthesis a b c d q j k l m s t) (x t))=
    ∑ t : Fin (a+b+1), QS (p4Q2PZ37AVN_leftSynthesis a b c d q j k l m s t) (p4Q2PZ37AVN_quotient a b c d q j k l m s t (x t))
  apply Finset.sum_congr rfl
  intro t _
  unfold p4Q2PZ37AVN_quotient
  exact (p4Q2PZ37AVK_quotRecoupling_synthesis _ _ _ _ _ _ _).symm

def p4Q2PZ37AVU_left23 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (c+d+1) => (p4Q2PZ37AVO_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (c+d+1) => p4Q2PZ37AVP_leftSynthesis a b c d q j k l m s t)
    (fun t => p4Q2PZ37AVP_left_range a b c d q j k l m s t)
    (p4Q2PZ37AVO_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVO_sectorProject a b c d q j k l m s) (p4Q2PZ37AVO_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_right23 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (c+d+1) => (p4Q2PZ37AVO_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (c+d+1) => p4Q2PZ37AVP_rightSynthesis a b c d q j k l m s t)
    (fun t => p4Q2PZ37AVP_right_range a b c d q j k l m s t)
    (p4Q2PZ37AVO_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVO_sectorProject a b c d q j k l m s) (p4Q2PZ37AVO_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_edge23 :=
  p4Q2PZ37AVU_changePresentation (p4Q2PZ37AVU_left23 a b c d q j k l m s) (p4Q2PZ37AVU_right23 a b c d q j k l m s)

theorem p4Q2PZ37AVU_edge23_componentwise (x : _) :
    p4Q2PZ37AVU_edge23 a b c d q j k l m s x=
      fun t : Fin (c+d+1) => p4Q2PZ37AVP_quotient a b c d q j k l m s t (x t) := by
  apply (p4Q2PZ37AVU_left23 a b c d q j k l m s).injective
  unfold p4Q2PZ37AVU_edge23
  rw [p4Q2PZ37AVU_presentation_image]
  apply Subtype.ext
  change (∑ t : Fin (c+d+1), QS (p4Q2PZ37AVP_rightSynthesis a b c d q j k l m s t) (x t))=
    ∑ t : Fin (c+d+1), QS (p4Q2PZ37AVP_leftSynthesis a b c d q j k l m s t) (p4Q2PZ37AVP_quotient a b c d q j k l m s t (x t))
  apply Finset.sum_congr rfl
  intro t _
  unfold p4Q2PZ37AVP_quotient
  exact (p4Q2PZ37AVK_quotRecoupling_synthesis _ _ _ _ _ _ _).symm

def p4Q2PZ37AVU_left34 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (b+(c+d)+1) => (p4Q2PZ37AVQ_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (b+(c+d)+1) => p4Q2PZ37AVR_leftSynthesis a b c d q j k l m s t)
    (fun t => p4Q2PZ37AVR_left_range a b c d q j k l m s t)
    (p4Q2PZ37AVQ_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVQ_sectorProject a b c d q j k l m s) (p4Q2PZ37AVQ_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_right34 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (b+(c+d)+1) => (p4Q2PZ37AVQ_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (b+(c+d)+1) => p4Q2PZ37AVR_rightSynthesis a b c d q j k l m s t)
    (fun t => p4Q2PZ37AVR_right_range a b c d q j k l m s t)
    (p4Q2PZ37AVQ_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVQ_sectorProject a b c d q j k l m s) (p4Q2PZ37AVQ_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_edge34 :=
  p4Q2PZ37AVU_changePresentation (p4Q2PZ37AVU_left34 a b c d q j k l m s) (p4Q2PZ37AVU_right34 a b c d q j k l m s)

theorem p4Q2PZ37AVU_edge34_componentwise (x : _) :
    p4Q2PZ37AVU_edge34 a b c d q j k l m s x=
      fun t : Fin (b+(c+d)+1) => p4Q2PZ37AVR_quotient a b c d q j k l m s t (x t) := by
  apply (p4Q2PZ37AVU_left34 a b c d q j k l m s).injective
  unfold p4Q2PZ37AVU_edge34
  rw [p4Q2PZ37AVU_presentation_image]
  apply Subtype.ext
  change (∑ t : Fin (b+(c+d)+1), QS (p4Q2PZ37AVR_rightSynthesis a b c d q j k l m s t) (x t))=
    ∑ t : Fin (b+(c+d)+1), QS (p4Q2PZ37AVR_leftSynthesis a b c d q j k l m s t) (p4Q2PZ37AVR_quotient a b c d q j k l m s t (x t))
  apply Finset.sum_congr rfl
  intro t _
  unfold p4Q2PZ37AVR_quotient
  exact (p4Q2PZ37AVK_quotRecoupling_synthesis _ _ _ _ _ _ _).symm

def p4Q2PZ37AVU_left45 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (b+c+1) => (p4Q2PZ37AVS_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (b+c+1) => p4Q2PZ37AVT_leftSynthesis a b c d q j k l m s t)
    (fun t => p4Q2PZ37AVT_left_range a b c d q j k l m s t)
    (p4Q2PZ37AVS_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVS_sectorProject a b c d q j k l m s) (p4Q2PZ37AVS_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_right45 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (b+c+1) => (p4Q2PZ37AVS_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (b+c+1) => p4Q2PZ37AVT_rightSynthesis a b c d q j k l m s t)
    (fun t => p4Q2PZ37AVT_right_range a b c d q j k l m s t)
    (p4Q2PZ37AVS_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVS_sectorProject a b c d q j k l m s) (p4Q2PZ37AVS_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_edge45 :=
  p4Q2PZ37AVU_changePresentation (p4Q2PZ37AVU_left45 a b c d q j k l m s) (p4Q2PZ37AVU_right45 a b c d q j k l m s)

theorem p4Q2PZ37AVU_edge45_componentwise (x : _) :
    p4Q2PZ37AVU_edge45 a b c d q j k l m s x=
      fun t : Fin (b+c+1) => p4Q2PZ37AVT_quotient a b c d q j k l m s t (x t) := by
  apply (p4Q2PZ37AVU_left45 a b c d q j k l m s).injective
  unfold p4Q2PZ37AVU_edge45
  rw [p4Q2PZ37AVU_presentation_image]
  apply Subtype.ext
  change (∑ t : Fin (b+c+1), QS (p4Q2PZ37AVT_rightSynthesis a b c d q j k l m s t) (x t))=
    ∑ t : Fin (b+c+1), QS (p4Q2PZ37AVT_leftSynthesis a b c d q j k l m s t) (p4Q2PZ37AVT_quotient a b c d q j k l m s t (x t))
  apply Finset.sum_congr rfl
  intro t _
  unfold p4Q2PZ37AVT_quotient
  exact (p4Q2PZ37AVK_quotRecoupling_synthesis _ _ _ _ _ _ _).symm

def p4Q2PZ37AVU_left15 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (a+b+c+1) => (p4Q2PZ37AVL_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (a+b+c+1) => p4Q2PZ37AVK_leftSynthesis a b c d q j k l m t.val s)
    (fun t => p4Q2PZ37AVU_left15_range a b c d q j k l m s t)
    (p4Q2PZ37AVL_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVL_sectorProject a b c d q j k l m s) (p4Q2PZ37AVL_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_right15 :=
  p4Q2PZ37AVU_totalEquiv (fun t : Fin (a+b+c+1) => (p4Q2PZ37AVL_sectorProject a b c d q j k l m s) t.val) Tot
    (fun t : Fin (a+b+c+1) => p4Q2PZ37AVK_rightSynthesis a b c d q j k l m t.val s)
    (fun t => p4Q2PZ37AVU_right15_range a b c d q j k l m s t)
    (p4Q2PZ37AVL_sector_complete a b c d q j k l m s)
    (by
      intro avuI avuJ
      have hfin := p4Q2PZ37AVU_fin_orth (p4Q2PZ37AVL_sectorProject a b c d q j k l m s) (p4Q2PZ37AVL_sector_mul a b c d q j k l m s) avuI avuJ
      by_cases heq : avuI = avuJ
      · simpa only [if_pos heq] using hfin
      · simpa only [if_neg heq] using hfin)

def p4Q2PZ37AVU_edge15 :=
  p4Q2PZ37AVU_changePresentation (p4Q2PZ37AVU_left15 a b c d q j k l m s) (p4Q2PZ37AVU_right15 a b c d q j k l m s)

theorem p4Q2PZ37AVU_edge15_componentwise (x : _) :
    p4Q2PZ37AVU_edge15 a b c d q j k l m s x=
      fun t : Fin (a+b+c+1) => p4Q2PZ37AVK_genuine_quotient a b c d q j k l m t.val s (x t) := by
  apply (p4Q2PZ37AVU_left15 a b c d q j k l m s).injective
  unfold p4Q2PZ37AVU_edge15
  rw [p4Q2PZ37AVU_presentation_image]
  apply Subtype.ext
  change (∑ t : Fin (a+b+c+1), QS (p4Q2PZ37AVK_rightSynthesis a b c d q j k l m t.val s) (x t))=
    ∑ t : Fin (a+b+c+1), QS (p4Q2PZ37AVK_leftSynthesis a b c d q j k l m t.val s) (p4Q2PZ37AVK_genuine_quotient a b c d q j k l m t.val s (x t))
  apply Finset.sum_congr rfl
  intro t _
  unfold p4Q2PZ37AVK_genuine_quotient
  exact (p4Q2PZ37AVK_quotRecoupling_synthesis _ _ _ _ _ _ _).symm

end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_sum_mulVec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_fin_orth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_sumSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_sector_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_sum_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_total_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_sum_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_totalMap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_totalMap_bijective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_totalEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_changePresentation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_presentation_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_left15_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_right15_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_left12
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_right12
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge12
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge12_componentwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_left23
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_right23
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge23
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge23_componentwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_left34
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_right34
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge34
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge34_componentwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_left45
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_right45
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge45
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge45_componentwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_left15
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_right15
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge15
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVU_edge15_componentwise
