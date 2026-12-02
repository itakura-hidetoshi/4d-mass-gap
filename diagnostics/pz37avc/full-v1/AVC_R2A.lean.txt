import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineFusionProjectorRankV5_PZ37AVB
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic

/-! AVC R2A: genuine trivalent intertwiner spaces on the original
real tensor carriers. Explicit linear vectorization transports rectangular
matrices to the concatenated words. The invariant projection realizes
the supported intertwiner space and computes its real dimension. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "eta" => normalizedCompactHaar G
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUS_channel
local notation "W" => p4Q2PZ37AUS_weight
local notation "Avg" => p4Q2PZ37AUO_average
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "Fixed" => p4Q2PZ37AUJ_Fixed
local notation "T" => p4Q2PZ37AVA_projectedTrace
local notation "c" => p4Q2PZ37AVA_coefficient
local notation "ch" => p4Q2PZ37AUS_character
local notation "F" => p4Q2PZ37AUZ_fusion
local notation "S" => p4Q2PZ37AVB_append
local notation "K" => p4Q2PZ37AVB_kron
local notation "E" => p4Q2PZ37AVB_input
private abbrev AVCMat (n f : ℕ) := Matrix (Word n) (Word f) ℝ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

/-- Row-major vectorization using the exact word-concatenation equivalence.
The inverse is entrywise evaluation at the concatenated pair. -/
def p4Q2PZ37AVC_flat (n f : ℕ) : AVCMat n f ≃ₗ[ℝ] (Word (n+f) → ℝ) where
  toFun A := Matrix.vec A.transpose ∘ (S n f).symm
  invFun v := fun i j => v (S n f (i,j))
  left_inv A := by
    ext i j
    change A ((S n f).symm (S n f (i,j))).1 ((S n f).symm (S n f (i,j))).2 = A i j
    rw [Equiv.symm_apply_apply]
  right_inv v := by
    funext x
    change v (S n f ((S n f).symm x)) = v x
    rw [Equiv.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
local notation "Flat" => p4Q2PZ37AVC_flat

/-- Actual Kronecker action on matrix coordinates, with the dual leg
represented by transpose. -/
theorem p4Q2PZ37AVC_flat_mul (n f : ℕ) (A : AVCMat n n) (B : AVCMat n f) (C : AVCMat f f) :
    (K n f A C).mulVec (Flat n f B) = Flat n f (A*B*C.transpose) := by
  change ((A ⊗ₖ C).submatrix (S n f).symm (S n f).symm).mulVec
      (Matrix.vec B.transpose ∘ (S n f).symm) =
    Matrix.vec (A*B*C.transpose).transpose ∘ (S n f).symm
  rw [Matrix.submatrix_mulVec_equiv]
  have hcomp : (Matrix.vec B.transpose ∘ (S n f).symm) ∘ ((S n f).symm).symm =
      Matrix.vec B.transpose := by
    funext x
    simp only [Function.comp_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  rw [hcomp,Matrix.kronecker_mulVec_vec]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

theorem p4Q2PZ37AVC_flat_fixed_iff (n f : ℕ) (B : AVCMat n f) :
    Fixed (n+f) (Flat n f B) ↔ IT n f B := by
  constructor
  · intro h g
    have hv := h g
    rw [p4Q2PZ37AVB_tensor_append n f g,p4Q2PZ37AVC_flat_mul] at hv
    have hm := (Flat n f).injective hv
    have hi : (R f g).transpose * R f g = 1 := by
      rw [← p4Q2PZ37AUJ_tensor_inv_transpose,← p4Q2PZ37AUJ_tensor_mul,
        inv_mul_cancel,p4Q2PZ37AUJ_tensor_one]
    calc
      B * R f g = (R n g * B * (R f g).transpose) * R f g := by rw [hm]
      _ = R n g * B := by rw [Matrix.mul_assoc,hi,Matrix.mul_one]
  · intro h g
    rw [p4Q2PZ37AVB_tensor_append n f g,p4Q2PZ37AVC_flat_mul]
    apply congrArg (Flat n f)
    rw [← h g,Matrix.mul_assoc,p4Q2PZ37AUJ_tensor_orthogonal,Matrix.mul_one]

/-- The three input isotypic restrictions on the actual concatenated words. -/
def p4Q2PZ37AVC_input (d e f j k l : ℕ) : AVCMat (d+e+f) (d+e+f) :=
  K (d+e) f (E d e j k) (P f l)
local notation "B3" => p4Q2PZ37AVC_input

theorem p4Q2PZ37AVC_input_inter (d e f j k l : ℕ) :
    IT (d+e+f) (d+e+f) (B3 d e f j k l) := by
  intro g
  unfold p4Q2PZ37AVC_input
  rw [p4Q2PZ37AVB_tensor_append (d+e) f g,← p4Q2PZ37AVB_kron_mul,
    p4Q2PZ37AVB_input_inter d e j k g,p4Q2PZ37AUS_channel_inter f l g,
    p4Q2PZ37AVB_kron_mul]

theorem p4Q2PZ37AVC_input_symmetric (d e f j k l : ℕ) :
    (B3 d e f j k l).transpose = B3 d e f j k l := by
  unfold p4Q2PZ37AVC_input
  rw [p4Q2PZ37AVB_kron_transpose,p4Q2PZ37AVB_input_symmetric,p4Q2PZ37AUS_channel_symmetric]

theorem p4Q2PZ37AVC_input_idempotent (d e f j k l : ℕ) :
    B3 d e f j k l * B3 d e f j k l = B3 d e f j k l := by
  unfold p4Q2PZ37AVC_input
  rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AVB_input_idempotent,p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AVC_input_comm (d e f j k l : ℕ) :
    B3 d e f j k l * P (d+e+f) 0 = P (d+e+f) 0 * B3 d e f j k l :=
  p4Q2PZ37AUS_channel_natural (d+e+f) (d+e+f) 0 _ (p4Q2PZ37AVC_input_inter d e f j k l)

theorem p4Q2PZ37AVC_input_trace (d e f j k l : ℕ) (g : G) :
    (B3 d e f j k l * R (d+e+f) g).trace = T d j g*T e k g*T f l g := by
  unfold p4Q2PZ37AVC_input
  rw [p4Q2PZ37AVB_tensor_append (d+e) f g,← p4Q2PZ37AVB_kron_mul,
    p4Q2PZ37AVB_kron_trace,p4Q2PZ37AVB_input_trace]
  rfl

/-- The genuine invariant projection restricted by the three input channels. -/
def p4Q2PZ37AVC_vertexProject (d e f j k l : ℕ) : AVCMat (d+e+f) (d+e+f) :=
  B3 d e f j k l * P (d+e+f) 0
local notation "J" => p4Q2PZ37AVC_vertexProject

theorem p4Q2PZ37AVC_vertex_symmetric (d e f j k l : ℕ) :
    (J d e f j k l).transpose = J d e f j k l := by
  unfold p4Q2PZ37AVC_vertexProject
  rw [Matrix.transpose_mul,p4Q2PZ37AVC_input_symmetric,p4Q2PZ37AUS_channel_symmetric,
    ← p4Q2PZ37AVC_input_comm]

theorem p4Q2PZ37AVC_vertex_idempotent (d e f j k l : ℕ) :
    J d e f j k l * J d e f j k l = J d e f j k l := by
  unfold p4Q2PZ37AVC_vertexProject
  calc
    _ = B3 d e f j k l * (P (d+e+f) 0 * B3 d e f j k l) * P (d+e+f) 0 := by
      simp only [Matrix.mul_assoc]
    _ = (B3 d e f j k l * B3 d e f j k l) * (P (d+e+f) 0 * P (d+e+f) 0) := by
      rw [← p4Q2PZ37AVC_input_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [p4Q2PZ37AVC_input_idempotent,p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AVC_vertex_fixed_iff (d e f j k l : ℕ) (v : Word (d+e+f) → ℝ) :
    (J d e f j k l).mulVec v = v ↔
      (B3 d e f j k l).mulVec v = v ∧ (P (d+e+f) 0).mulVec v = v := by
  have hB : B3 d e f j k l * J d e f j k l = J d e f j k l := by
    unfold p4Q2PZ37AVC_vertexProject
    rw [← Matrix.mul_assoc,p4Q2PZ37AVC_input_idempotent]
  have hP : P (d+e+f) 0 * J d e f j k l = J d e f j k l := by
    unfold p4Q2PZ37AVC_vertexProject
    rw [← Matrix.mul_assoc,← p4Q2PZ37AVC_input_comm,Matrix.mul_assoc,p4Q2PZ37AUU_channel_idempotent]
  constructor
  · intro h
    constructor
    · calc
        _ = (B3 d e f j k l).mulVec ((J d e f j k l).mulVec v) := by rw [h]
        _ = v := by rw [Matrix.mulVec_mulVec,hB,h]
    · calc
        _ = (P (d+e+f) 0).mulVec ((J d e f j k l).mulVec v) := by rw [h]
        _ = v := by rw [Matrix.mulVec_mulVec,hP,h]
  · rintro ⟨hB',hP'⟩
    unfold p4Q2PZ37AVC_vertexProject
    rw [← Matrix.mulVec_mulVec,hP',hB']

theorem p4Q2PZ37AVC_vertex_matrix_iff (d e f j k l : ℕ) (A : AVCMat (d+e) f) :
    (J d e f j k l).mulVec (Flat (d+e) f A) = Flat (d+e) f A ↔
      E d e j k * A * P f l = A ∧ IT (d+e) f A := by
  rw [p4Q2PZ37AVC_vertex_fixed_iff,p4Q2PZ37AUS_channel_zero,
    p4Q2PZ37AUJ_project_fixed_iff,p4Q2PZ37AVC_flat_fixed_iff]
  unfold p4Q2PZ37AVC_input
  rw [p4Q2PZ37AVC_flat_mul,p4Q2PZ37AUS_channel_symmetric]
  constructor
  · rintro ⟨h,hI⟩
    exact ⟨(Flat (d+e) f).injective h,hI⟩
  · rintro ⟨h,hI⟩
    exact ⟨congrArg (Flat (d+e) f) h,hI⟩

/-- The two input support conditions can be recovered separately. -/
theorem p4Q2PZ37AVC_support_iff (d e f j k l : ℕ) (A : AVCMat (d+e) f) :
    E d e j k * A * P f l = A ↔ E d e j k * A = A ∧ A * P f l = A := by
  constructor
  · intro h
    constructor
    · calc
        E d e j k * A = E d e j k * (E d e j k * A * P f l) := by rw [h]
        _ = A := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,p4Q2PZ37AVB_input_idempotent,h]
    · calc
        A * P f l = (E d e j k * A * P f l) * P f l := by rw [h]
        _ = A := by rw [Matrix.mul_assoc (E d e j k * A),p4Q2PZ37AUU_channel_idempotent,h]
  · rintro ⟨hE,hP⟩
    rw [hE,hP]

private theorem avc_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37AVC_vertex_trace_integral (d e f j k l : ℕ) :
    (J d e f j k l).trace = ∫ g : G, T d j g*T e k g*T f l g ∂eta := by
  have hc (i : Word (d+e+f)) : Continuous (fun g : G => (B3 d e f j k l * R (d+e+f) g) i i) := by
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ (fun q _ => continuous_const.mul
      (p4Q2PZ37AUJ_tensor_cont (d+e+f) q i))
  change (B3 d e f j k l * Avg (d+e+f) (W 0)).trace = _
  rw [p4Q2PZ37AUO_average_left_mul (d+e+f) (d+e+f) _ _ (p4Q2PZ37AUS_weight_cont 0)]
  calc
    _ = ∫ g : G, ∑ i : Word (d+e+f), W 0 g*(B3 d e f j k l * R (d+e+f) g) i i ∂eta := by
      change (∑ i : Word (d+e+f), ∫ g : G, W 0 g*(B3 d e f j k l * R (d+e+f) g) i i ∂eta) = _
      exact (integral_finset_sum _ (fun i _ => avc_integrable
        ((p4Q2PZ37AUS_weight_cont 0).mul (hc i)))).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (∑ i : Word (d+e+f), W 0 g*(B3 d e f j k l * R (d+e+f) g) i i) =
        T d j g*T e k g*T f l g
      rw [← Finset.mul_sum]
      change W 0 g*(B3 d e f j k l * R (d+e+f) g).trace = _
      rw [p4Q2PZ37AVC_input_trace,p4Q2PZ37AUS_weight_zero,one_mul]

theorem p4Q2PZ37AVC_vertex_trace (d e f j k l : ℕ) :
    (J d e f j k l).trace = if F j k l then c d j*c e k*c f l else 0 := by
  rw [p4Q2PZ37AVC_vertex_trace_integral]
  calc
    _ = ∫ g : G, (c d j*c e k*c f l)*(ch j g*ch k g*ch l g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change T d j g*T e k g*T f l g =
        (c d j*c e k*c f l)*(ch j g*ch k g*ch l g)
      rw [p4Q2PZ37AVA_projectedTrace_character,p4Q2PZ37AVA_projectedTrace_character,
        p4Q2PZ37AVA_projectedTrace_character]
      ring
    _ = _ := by
      rw [integral_const_mul,p4Q2PZ37AUZ_triple_haar]
      split_ifs <;> ring

theorem p4Q2PZ37AVC_vertex_trace_rank (d e f j k l : ℕ) :
    (J d e f j k l).trace = ((J d e f j k l).rank : ℝ) := by
  let A := J d e f j k l
  let L := Matrix.toLin' A
  have hAA : A*A = A := p4Q2PZ37AVC_vertex_idempotent d e f j k l
  have hp : LinearMap.IsProj (LinearMap.range L) L := by
    refine ⟨?_, ?_⟩
    · intro x
      exact ⟨x,rfl⟩
    · intro x hx
      obtain ⟨y,hy⟩ := hx
      change A.mulVec y = x at hy
      change A.mulVec x = x
      rw [← hy,Matrix.mulVec_mulVec,hAA]
  calc
    _ = LinearMap.trace ℝ (Word (d+e+f) → ℝ) L := (Matrix.trace_toLin'_eq A).symm
    _ = (Module.finrank ℝ (LinearMap.range L) : ℝ) := hp.trace
    _ = _ := rfl

theorem p4Q2PZ37AVC_vertex_rank (d e f j k l : ℕ) :
    ((J d e f j k l).rank : ℝ) = if F j k l then c d j*c e k*c f l else 0 :=
  (p4Q2PZ37AVC_vertex_trace_rank d e f j k l).symm.trans
    (p4Q2PZ37AVC_vertex_trace d e f j k l)

theorem p4Q2PZ37AVC_vertex_zero_of_forbidden (d e f j k l : ℕ) (h : ¬ F j k l) :
    J d e f j k l = 0 := by
  apply p4Q2PZ37AUP_energy_zero (d+e+f)
  rw [p4Q2PZ37AVC_vertex_symmetric,p4Q2PZ37AVC_vertex_idempotent,
    p4Q2PZ37AVC_vertex_trace,if_neg h]

/-- Genuine supported rectangular intertwiner space, transported from
the actual vertex projector range, with no choice of abstract irreducibles. -/
def p4Q2PZ37AVC_branchSpace (d e f j k l : ℕ) : Submodule ℝ (AVCMat (d+e) f) :=
  (LinearMap.range (Matrix.toLin' (J d e f j k l))).map (Flat (d+e) f).symm.toLinearMap
local notation "Br" => p4Q2PZ37AVC_branchSpace

theorem p4Q2PZ37AVC_branch_mem_fixed (d e f j k l : ℕ) (A : AVCMat (d+e) f) :
    A ∈ Br d e f j k l ↔
      (J d e f j k l).mulVec (Flat (d+e) f A) = Flat (d+e) f A := by
  unfold p4Q2PZ37AVC_branchSpace
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨v,⟨y,hy⟩,hv⟩
    change (J d e f j k l).mulVec y = v at hy
    change (Flat (d+e) f).symm v = A at hv
    have hv' : v = Flat (d+e) f A := by
      rw [← hv,LinearEquiv.apply_symm_apply]
    rw [← hv',← hy,Matrix.mulVec_mulVec,p4Q2PZ37AVC_vertex_idempotent]
  · intro h
    refine ⟨Flat (d+e) f A,⟨Flat (d+e) f A,?_⟩,?_⟩
    · exact h
    · exact (Flat (d+e) f).symm_apply_apply A

theorem p4Q2PZ37AVC_branch_mem_iff (d e f j k l : ℕ) (A : AVCMat (d+e) f) :
    A ∈ Br d e f j k l ↔
      (E d e j k * A = A ∧ A * P f l = A) ∧ IT (d+e) f A := by
  rw [p4Q2PZ37AVC_branch_mem_fixed,p4Q2PZ37AVC_vertex_matrix_iff,p4Q2PZ37AVC_support_iff]

theorem p4Q2PZ37AVC_branch_finrank (d e f j k l : ℕ) :
    Module.finrank ℝ (Br d e f j k l) = (J d e f j k l).rank := by
  unfold p4Q2PZ37AVC_branchSpace
  rw [LinearEquiv.finrank_map_eq]
  rfl

theorem p4Q2PZ37AVC_branch_dimension (d e f j k l : ℕ) :
    (Module.finrank ℝ (Br d e f j k l) : ℝ) =
      if F j k l then c d j*c e k*c f l else 0 := by
  rw [p4Q2PZ37AVC_branch_finrank,p4Q2PZ37AVC_vertex_rank]

theorem p4Q2PZ37AVC_branch_dimension_triangle (d e f j k l : ℕ) :
    (Module.finrank ℝ (Br d e f j k l) : ℝ) =
      if j ≤ k+l ∧ k ≤ j+l ∧ l ≤ j+k ∧ Even (j+k+l)
      then c d j*c e k*c f l else 0 := by
  simp only [p4Q2PZ37AVC_branch_dimension,p4Q2PZ37AUZ_fusion_iff_triangle]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_flat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_flat_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_flat_fixed_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_input_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_input_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_input_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_input_comm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_input_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertexProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertex_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertex_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertex_fixed_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertex_matrix_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_support_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertex_trace_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertex_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertex_trace_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertex_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertex_zero_of_forbidden
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_branchSpace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_branch_mem_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_branch_mem_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_branch_finrank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_branch_dimension
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_branch_dimension_triangle
