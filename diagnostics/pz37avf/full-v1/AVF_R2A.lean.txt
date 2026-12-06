import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineBinaryFusionTreeSewingV5_PZ37AVE
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

/-! AVF R2A: Gram, generated subspace, and orthogonal residual of
actual sewn trivalent intertwiners. The intermediate carrier is retained.
For the canonical carrier p=d+e, factorization through the genuine fusion
projector yields spanning, not independence of the products. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUS_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "K" => p4Q2PZ37AVB_kron
local notation "E" => p4Q2PZ37AVB_input
local notation "Q" => p4Q2PZ37AVB_fusionProject
local notation "Br" => p4Q2PZ37AVC_branchSpace
local notation "J" => p4Q2PZ37AVC_vertexProject
local notation "BA" => p4Q2PZ37AVD_branchBasis
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "Eu" => p4Q2PZ37AUK_toEuclidean
local notation "H" => p4Q2PZ37AVE_leftInput
local notation "LQ" => p4Q2PZ37AVE_leftProject
local notation "RK" => p4Q2PZ37AVE_rectKron
local notation "Sew" => p4Q2PZ37AVE_sew
private abbrev AVFMat (a b : ℕ) := Matrix (Word a) (Word b) ℝ

section Bilinear
variable (d e f p q : ℕ)

theorem p4Q2PZ37AVF_sew_add_left (A A' : AVFMat (d+e) p) (B : AVFMat (p+f) q) :
    Sew d e f p q (A+A') B = Sew d e f p q A B + Sew d e f p q A' B := by
  unfold p4Q2PZ37AVE_sew p4Q2PZ37AVE_rectKron
  rw [Matrix.add_kronecker]
  have h : ((A ⊗ₖ (1 : AVFMat f f)) + (A' ⊗ₖ (1 : AVFMat f f))).submatrix
      (p4Q2PZ37AVB_append (d+e) f).symm (p4Q2PZ37AVB_append p f).symm =
      (A ⊗ₖ (1 : AVFMat f f)).submatrix (p4Q2PZ37AVB_append (d+e) f).symm (p4Q2PZ37AVB_append p f).symm +
      (A' ⊗ₖ (1 : AVFMat f f)).submatrix (p4Q2PZ37AVB_append (d+e) f).symm (p4Q2PZ37AVB_append p f).symm := rfl
  rw [h,Matrix.add_mul]

theorem p4Q2PZ37AVF_sew_smul_left (r : ℝ) (A : AVFMat (d+e) p) (B : AVFMat (p+f) q) :
    Sew d e f p q (r • A) B = r • Sew d e f p q A B := by
  unfold p4Q2PZ37AVE_sew p4Q2PZ37AVE_rectKron
  rw [Matrix.smul_kronecker]
  have h : (r • (A ⊗ₖ (1 : AVFMat f f))).submatrix
      (p4Q2PZ37AVB_append (d+e) f).symm (p4Q2PZ37AVB_append p f).symm =
      r • (A ⊗ₖ (1 : AVFMat f f)).submatrix (p4Q2PZ37AVB_append (d+e) f).symm (p4Q2PZ37AVB_append p f).symm := rfl
  rw [h,Matrix.smul_mul]

theorem p4Q2PZ37AVF_sew_zero_left (B : AVFMat (p+f) q) :
    Sew d e f p q (0 : AVFMat (d+e) p) B = 0 := by
  unfold p4Q2PZ37AVE_sew p4Q2PZ37AVE_rectKron
  rw [Matrix.zero_kronecker]
  exact Matrix.zero_mul _

theorem p4Q2PZ37AVF_sew_add_right (A : AVFMat (d+e) p) (B B' : AVFMat (p+f) q) :
    Sew d e f p q A (B+B') = Sew d e f p q A B + Sew d e f p q A B' := by
  unfold p4Q2PZ37AVE_sew
  rw [Matrix.mul_add]

theorem p4Q2PZ37AVF_sew_smul_right (r : ℝ) (A : AVFMat (d+e) p) (B : AVFMat (p+f) q) :
    Sew d e f p q A (r • B) = r • Sew d e f p q A B := by
  unfold p4Q2PZ37AVE_sew
  rw [Matrix.mul_smul]

theorem p4Q2PZ37AVF_sew_zero_right (A : AVFMat (d+e) p) :
    Sew d e f p q A (0 : AVFMat (p+f) q) = 0 := by
  unfold p4Q2PZ37AVE_sew
  rw [Matrix.mul_zero]
end Bilinear

/-- The genuine AVD basis spans the supported rectangular intertwiner space. -/
theorem p4Q2PZ37AVF_branch_span (d e f j k l : ℕ) :
    Submodule.span ℝ (Set.range (BA d e f j k l)) = Br d e f j k l := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro A ⟨a,rfl⟩
    exact p4Q2PZ37AVD_branchBasis_mem d e f j k l a
  · intro A hA
    let z := p4Q2PZ37AVD_encode (J d e f j k l) (Flat (d+e) f A)
    have h := p4Q2PZ37AVD_branch_reconstruct d e f j k l A hA
    change p4Q2PZ37AVD_decode (J d e f j k l) z = Flat (d+e) f A at h
    have he : A = ∑ a : Idx (J d e f j k l), z a • BA d e f j k l a := by
      apply (Flat (d+e) f).injective
      rw [map_sum]
      simp only [map_smul,p4Q2PZ37AVD_branchBasis_flat]
      funext w
      have hw := congrFun h w
      change (∑ a : Idx (J d e f j k l),
        p4Q2PZ37AVD_basisVector (J d e f j k l) a w * z a) = Flat (d+e) f A w at hw
      rw [Finset.sum_apply]
      simpa only [Pi.smul_apply,smul_eq_mul,mul_comm] using hw.symm
    rw [he]
    exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨a,rfl⟩))

section PathSpaceSection
variable (d e f q j k m l s : ℕ)

/-- A path contains exactly the intertwiners supported on the genuine
intermediate and total output channels and the final source channel. -/
def p4Q2PZ37AVF_pathSpace : Submodule ℝ (AVFMat (d+e+f) q) where
  carrier := {C | LQ d e f j k m l s * C = C ∧ C * P q s = C ∧ IT (d+e+f) q C}
  zero_mem' := ⟨Matrix.mul_zero _,Matrix.zero_mul _,p4Q2PZ37AUM_inter_zero _ _⟩
  add_mem' := by
    intro A B hA hB
    rcases hA with ⟨hAL,hAP,hAI⟩
    rcases hB with ⟨hBL,hBP,hBI⟩
    refine ⟨?_,?_,?_⟩
    · rw [Matrix.mul_add,hAL,hBL]
    · rw [Matrix.add_mul,hAP,hBP]
    · intro g
      rw [Matrix.add_mul,Matrix.mul_add,hAI g,hBI g]
  smul_mem' := by
    intro r A hA
    rcases hA with ⟨hAL,hAP,hAI⟩
    refine ⟨?_,?_,?_⟩
    · rw [Matrix.mul_smul,hAL]
    · rw [Matrix.smul_mul,hAP]
    · intro g
      rw [Matrix.smul_mul,Matrix.mul_smul,hAI g]
local notation "Path" => p4Q2PZ37AVF_pathSpace

theorem p4Q2PZ37AVF_path_mem (C : AVFMat (d+e+f) q) :
    C ∈ Path d e f q j k m l s ↔
      LQ d e f j k m l s * C = C ∧ C * P q s = C ∧ IT (d+e+f) q C := Iff.rfl

theorem p4Q2PZ37AVF_sew_mem (p : ℕ) (A : AVFMat (d+e) p) (B : AVFMat (p+f) q)
    (hA : A ∈ Br d e p j k m) (hB : B ∈ Br p f q m l s) :
    Sew d e f p q A B ∈ Path d e f q j k m l s := by
  obtain ⟨_,hAI⟩ := (p4Q2PZ37AVC_branch_mem_iff d e p j k m A).mp hA
  obtain ⟨⟨_,hBP⟩,hBI⟩ := (p4Q2PZ37AVC_branch_mem_iff p f q m l s B).mp hB
  refine (p4Q2PZ37AVF_path_mem d e f q j k m l s _).mpr ⟨
    p4Q2PZ37AVE_sew_path_support d e f p q j k m l s A B hA hB, ?_,
    p4Q2PZ37AVE_sew_inter d e f p q A B hAI hBI⟩
  unfold p4Q2PZ37AVE_sew
  rw [Matrix.mul_assoc,hBP]
end PathSpaceSection

section Generation
variable (d e f p q j k m l s : ℕ)
local notation "Path" => p4Q2PZ37AVF_pathSpace
local notation "I" => (Idx (J d e p j k m) × Idx (J p f q m l s))

def p4Q2PZ37AVF_product (a : I) : AVFMat (d+e+f) q :=
  Sew d e f p q (BA d e p j k m a.1) (BA p f q m l s a.2)
local notation "T" => p4Q2PZ37AVF_product

def p4Q2PZ37AVF_generated : Submodule ℝ (AVFMat (d+e+f) q) :=
  Submodule.span ℝ (Set.range (T d e f p q j k m l s))
local notation "Gen" => p4Q2PZ37AVF_generated

theorem p4Q2PZ37AVF_generated_le_path :
    Gen d e f p q j k m l s ≤ Path d e f q j k m l s := by
  apply Submodule.span_le.mpr
  rintro C ⟨a,rfl⟩
  exact p4Q2PZ37AVF_sew_mem d e f q j k m l s p _ _
    (p4Q2PZ37AVD_branchBasis_mem d e p j k m a.1)
    (p4Q2PZ37AVD_branchBasis_mem p f q m l s a.2)

theorem p4Q2PZ37AVF_sew_in_generated (A : AVFMat (d+e) p) (B : AVFMat (p+f) q)
    (hA : A ∈ Br d e p j k m) (hB : B ∈ Br p f q m l s) :
    Sew d e f p q A B ∈ Gen d e f p q j k m l s := by
  rw [← p4Q2PZ37AVF_branch_span] at hA hB
  induction hA, hB using Submodule.span_induction₂ with
  | mem_mem A B hA hB =>
      obtain ⟨a,rfl⟩ := hA
      obtain ⟨b,rfl⟩ := hB
      exact Submodule.subset_span ⟨(a,b),rfl⟩
  | zero_left B hB =>
      rw [p4Q2PZ37AVF_sew_zero_left]
      exact Submodule.zero_mem _
  | zero_right A hA =>
      rw [p4Q2PZ37AVF_sew_zero_right]
      exact Submodule.zero_mem _
  | add_left A A' B hA hA' hB ih ih' =>
      rw [p4Q2PZ37AVF_sew_add_left]
      exact Submodule.add_mem _ ih ih'
  | add_right A B B' hA hB hB' ih ih' =>
      rw [p4Q2PZ37AVF_sew_add_right]
      exact Submodule.add_mem _ ih ih'
  | smul_left r A B hA hB ih =>
      rw [p4Q2PZ37AVF_sew_smul_left]
      exact Submodule.smul_mem _ r ih
  | smul_right r A B hA hB ih =>
      rw [p4Q2PZ37AVF_sew_smul_right]
      exact Submodule.smul_mem _ r ih

/-- Synthesis matrix of the actual products, with all multiplicities. -/
def p4Q2PZ37AVF_synthesis : Matrix (Word (d+e+f+q)) I ℝ :=
  fun w a => Flat (d+e+f) q (T d e f p q j k m l s a) w
local notation "W" => p4Q2PZ37AVF_synthesis

def p4Q2PZ37AVF_gram : Matrix I I ℝ :=
  (W d e f p q j k m l s).transpose * W d e f p q j k m l s
local notation "Gram" => p4Q2PZ37AVF_gram

theorem p4Q2PZ37AVF_gram_entry (a b : I) :
    Gram d e f p q j k m l s a b =
      ((T d e f p q j k m l s a).transpose * T d e f p q j k m l s b).trace := by
  simpa only [p4Q2PZ37AVF_gram,Matrix.mul_apply,Matrix.transpose_apply,
    p4Q2PZ37AVF_synthesis] using
    p4Q2PZ37AVD_flat_pairing (d+e+f) q
      (T d e f p q j k m l s a) (T d e f p q j k m l s b)

theorem p4Q2PZ37AVF_gram_symmetric :
    (Gram d e f p q j k m l s).transpose = Gram d e f p q j k m l s := by
  unfold p4Q2PZ37AVF_gram
  rw [Matrix.transpose_mul,Matrix.transpose_transpose]

theorem p4Q2PZ37AVF_gram_posSemidef : (Gram d e f p q j k m l s).PosSemidef := by
  unfold p4Q2PZ37AVF_gram
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (W d e f p q j k m l s)

theorem p4Q2PZ37AVF_gram_kernel :
    LinearMap.ker (Gram d e f p q j k m l s).mulVecLin =
      LinearMap.ker (W d e f p q j k m l s).mulVecLin :=
  Matrix.ker_mulVecLin_transpose_mul_self _

theorem p4Q2PZ37AVF_gram_rank :
    (Gram d e f p q j k m l s).rank = (W d e f p q j k m l s).rank :=
  Matrix.rank_transpose_mul_self _

theorem p4Q2PZ37AVF_gram_rank_bound :
    (Gram d e f p q j k m l s).rank ≤ Fintype.card I := by
  rw [p4Q2PZ37AVF_gram_rank]
  exact Matrix.rank_le_card_width _

/-- Euclidean realization of the span, without quotienting out the
linear dependencies in the synthesis coordinates. -/
def p4Q2PZ37AVF_euclideanGenerated : Submodule ℝ (EuclideanSpace ℝ (Word (d+e+f+q))) :=
  (Gen d e f p q j k m l s).map (((Flat (d+e+f) q).trans (Eu (d+e+f+q))).toLinearMap)
local notation "EG" => p4Q2PZ37AVF_euclideanGenerated

def p4Q2PZ37AVF_residual (C : AVFMat (d+e+f) q) :
    EuclideanSpace ℝ (Word (d+e+f+q)) :=
  Eu (d+e+f+q) (Flat (d+e+f) q C) -
    (EG d e f p q j k m l s).starProjection (Eu (d+e+f+q) (Flat (d+e+f) q C))
local notation "Res" => p4Q2PZ37AVF_residual

theorem p4Q2PZ37AVF_residual_orthogonal (C : AVFMat (d+e+f) q) :
    Res d e f p q j k m l s C ∈ (EG d e f p q j k m l s)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal _

theorem p4Q2PZ37AVF_residual_zero_iff (C : AVFMat (d+e+f) q) :
    Res d e f p q j k m l s C = 0 ↔ C ∈ Gen d e f p q j k m l s := by
  unfold p4Q2PZ37AVF_residual
  rw [sub_eq_zero,eq_comm,Submodule.starProjection_eq_self_iff]
  constructor
  · rintro ⟨D,hD,he⟩
    have h : D = C := ((Flat (d+e+f) q).trans (Eu (d+e+f+q))).injective he
    rwa [h] at hD
  · intro hC
    exact ⟨C,hC,rfl⟩

theorem p4Q2PZ37AVF_residual_complete_iff :
    (∀ C ∈ Path d e f q j k m l s, Res d e f p q j k m l s C = 0) ↔
      Gen d e f p q j k m l s = Path d e f q j k m l s := by
  constructor
  · intro h
    apply le_antisymm (p4Q2PZ37AVF_generated_le_path d e f p q j k m l s)
    intro C hC
    exact (p4Q2PZ37AVF_residual_zero_iff d e f p q j k m l s C).mp (h C hC)
  · intro h C hC
    apply (p4Q2PZ37AVF_residual_zero_iff d e f p q j k m l s C).mpr
    rwa [h]
end Generation

section CanonicalCarrier
variable (d e f q j k m l s : ℕ)
local notation "Path" => p4Q2PZ37AVF_pathSpace
local notation "Gen" => p4Q2PZ37AVF_generated

theorem p4Q2PZ37AVF_fusion_in_branch :
    Q d e j k m ∈ Br d e (d+e) j k m := by
  apply (p4Q2PZ37AVC_branch_mem_iff d e (d+e) j k m _).mpr
  refine ⟨⟨?_,?_⟩,p4Q2PZ37AVB_fusion_inter d e j k m⟩
  · unfold p4Q2PZ37AVB_fusionProject
    rw [← Matrix.mul_assoc,p4Q2PZ37AVB_input_idempotent]
  · unfold p4Q2PZ37AVB_fusionProject
    rw [Matrix.mul_assoc,p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AVF_path_factor (C : AVFMat (d+e+f) q)
    (hC : C ∈ Path d e f q j k m l s) :
    C ∈ Br (d+e) f q m l s ∧ Sew d e f (d+e) q (Q d e j k m) C = C := by
  obtain ⟨hL,hP,hI⟩ := (p4Q2PZ37AVF_path_mem d e f q j k m l s C).mp hC
  have hH : H d e f j k m l * C = C := by
    calc
      _ = H d e f j k m l * (LQ d e f j k m l s * C) := by rw [hL]
      _ = _ := by
        unfold p4Q2PZ37AVE_leftProject
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
          p4Q2PZ37AVE_leftInput_mul,if_pos rfl]
        exact hL
  have hEH : E (d+e) f m l * H d e f j k m l = H d e f j k m l := by
    unfold p4Q2PZ37AVB_input p4Q2PZ37AVE_leftInput
    rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AUU_channel_idempotent]
    have hQ : P (d+e) m * Q d e j k m = Q d e j k m := by
      unfold p4Q2PZ37AVB_fusionProject
      rw [← Matrix.mul_assoc,← p4Q2PZ37AVB_input_comm,Matrix.mul_assoc,
        p4Q2PZ37AUU_channel_idempotent]
    rw [hQ]
  have hE : E (d+e) f m l * C = C := by
    calc
      _ = E (d+e) f m l * (H d e f j k m l * C) := by rw [hH]
      _ = _ := by rw [← Matrix.mul_assoc,hEH,hH]
  refine ⟨(p4Q2PZ37AVC_branch_mem_iff (d+e) f q m l s C).mpr ⟨⟨hE,hP⟩,hI⟩,?_⟩
  unfold p4Q2PZ37AVE_sew
  rw [p4Q2PZ37AVE_rect_square]
  have hKH : K (d+e) f (Q d e j k m) 1 * H d e f j k m l = H d e f j k m l := by
    unfold p4Q2PZ37AVE_leftInput
    rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AVB_fusion_idempotent,one_mul]
  calc
    _ = K (d+e) f (Q d e j k m) 1 * (H d e f j k m l * C) := by rw [hH]
    _ = _ := by rw [← Matrix.mul_assoc,hKH,hH]

/-- The canonical internal carrier suffices to generate the entire
path space; no claim that the products are a basis is made. -/
theorem p4Q2PZ37AVF_canonical_complete :
    Gen d e f (d+e) q j k m l s = Path d e f q j k m l s := by
  apply le_antisymm (p4Q2PZ37AVF_generated_le_path d e f (d+e) q j k m l s)
  intro C hC
  obtain ⟨hB,hF⟩ := p4Q2PZ37AVF_path_factor d e f q j k m l s C hC
  have h := p4Q2PZ37AVF_sew_in_generated d e f (d+e) q j k m l s _ C
    (p4Q2PZ37AVF_fusion_in_branch d e j k m) hB
  rwa [hF] at h

theorem p4Q2PZ37AVF_canonical_residual_zero (C : AVFMat (d+e+f) q)
    (hC : C ∈ Path d e f q j k m l s) :
    p4Q2PZ37AVF_residual d e f (d+e) q j k m l s C = 0 :=
  (p4Q2PZ37AVF_residual_complete_iff d e f (d+e) q j k m l s).mpr
    (p4Q2PZ37AVF_canonical_complete d e f q j k m l s) C hC
end CanonicalCarrier

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_sew_add_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_sew_smul_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_sew_zero_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_sew_add_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_sew_smul_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_sew_zero_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_branch_span
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_pathSpace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_path_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_sew_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_generated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_generated_le_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_sew_in_generated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_gram_entry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_gram_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_gram_posSemidef
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_gram_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_gram_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_gram_rank_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_euclideanGenerated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_residual_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_residual_zero_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_residual_complete_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_fusion_in_branch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_path_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_canonical_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVF_canonical_residual_zero
