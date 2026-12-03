import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineQuotientRecouplingV5_PZ37AVK
import Mathlib.Tactic

/-! AVL R8 R3 target specification: identify the actual AVI shared triple channel projectors
with the AVJ supported sectors and compare the AVK quotient recoupling
with orthogonal coordinates on that same carrier. Only edge 1--5 is
addressed; no claim of a five-edge local pentagon. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 2000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "P" => p4Q2PZ37AUS_channel
local notation "K" => p4Q2PZ37AVB_kron
local notation "J" => p4Q2PZ37AVH_project
local notation "TQ" => p4Q2PZ37AVE_totalProject
local notation "Z" => p4Q2PZ37AVJ_sector
local notation "AM" => p4Q2PZ37AVG_assocMatrix
local notation "O" => p4Q2PZ37AVH_overlap
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
local notation "QR" => p4Q2PZ37AVK_quotRecoupling
local notation "UF" => p4Q2PZ37AVI_frame
local notation "Idx" => p4Q2PZ37AVD_Index
private abbrev AVLMat (n : ℕ) := Matrix (Word n) (Word n) ℝ

theorem p4Q2PZ37AVL_assoc_channel (a b c t : ℕ) :
    AM a b c (P (a+(b+c)) t)=P (a+b+c) t := by
  ext i j
  change P (a+(b+c)) t (p4Q2PZ37AVG_assoc a b c i) (p4Q2PZ37AVG_assoc a b c j) =
    P (a+b+c) t i j
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUO_average
  apply integral_congr_ae
  apply ae_of_all
  intro g
  exact congrArg (fun z : ℝ => p4Q2PZ37AUS_weight t g * z)
    (congrArg (fun M : AVLMat (a+b+c) => M i j)
      (p4Q2PZ37AVG_assoc_rep a b c g))

section Sector
variable (a b c d q j k l m s : ℕ)
local notation "p" => (a+b+c)
local notation "n" => (a+b+c+d)

def p4Q2PZ37AVL_sectorProject (t : ℕ) : AVLMat (n+q) :=
  J n q s (Z a b c d j k l m t s)

local notation "D" => (p4Q2PZ37AVL_sectorProject a b c d q j k l m s)

theorem p4Q2PZ37AVL_triple_mul (t u : ℕ) :
    TQ a b c j k l t * TQ a b c j k l u =
      if t=u then TQ a b c j k l u else 0 := by
  change p4Q2PZ37AVI_cut p (p4Q2PZ37AVC_input a b c j k l) t *
    p4Q2PZ37AVI_cut p (p4Q2PZ37AVC_input a b c j k l) u = _
  rw [p4Q2PZ37AVI_cut_mul p _ _ t u (p4Q2PZ37AVC_input_inter a b c j k l),
    p4Q2PZ37AVC_input_idempotent]
  rfl

theorem p4Q2PZ37AVL_sector_mul (t u : ℕ) :
    D t * D u = if t=u then D u else 0 := by
  unfold p4Q2PZ37AVL_sectorProject
  rw [p4Q2PZ37AVH_project_mul n q s _ _ (p4Q2PZ37AVJ_sector_inter a b c d j k l m u s)]
  have h : Z a b c d j k l m t s * Z a b c d j k l m u s =
      if t=u then Z a b c d j k l m u s else 0 := by
    change p4Q2PZ37AVI_cut n (K p d (TQ a b c j k l t) (P d m)) s *
      p4Q2PZ37AVI_cut n (K p d (TQ a b c j k l u) (P d m)) s = _
    rw [p4Q2PZ37AVI_cut_mul n _ _ s s (p4Q2PZ37AVJ_input_inter a b c d j k l m u),
      if_pos rfl,← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AVL_triple_mul,
      p4Q2PZ37AUU_channel_idempotent]
    by_cases htu : t=u
    · simp only [if_pos htu]
      rfl
    · simp only [if_neg htu,p4Q2PZ37AVB_kron_zero_left,p4Q2PZ37AVI_cut,Matrix.zero_mul]
  rw [h]
  by_cases htu : t=u <;> simp only [htu,if_true,if_false,p4Q2PZ37AVH_project_zero]

theorem p4Q2PZ37AVL_sector_complete :
    (∑ t : Fin (p+1), D t.val) =
      J n q s (p4Q2PZ37AVI_total a b c d j k l m s) := by
  have h : (∑ t : Fin (p+1), TQ a b c j k l t.val) =
      p4Q2PZ37AVC_input a b c j k l :=
    p4Q2PZ37AVI_cut_complete p _
  unfold p4Q2PZ37AVL_sectorProject p4Q2PZ37AVH_project p4Q2PZ37AVJ_sector
  rw [← Matrix.sum_mul,← p4Q2PZ37AVI_kron_sum_left,
    ← Matrix.sum_mul,← p4Q2PZ37AVI_kron_sum_left,h]
  rfl

theorem p4Q2PZ37AVL_total_sector (t : Fin (p+1)) :
    J n q s (p4Q2PZ37AVI_total a b c d j k l m s) * D t.val = D t.val := by
  rw [← p4Q2PZ37AVL_sector_complete,Matrix.sum_mul]
  rw [Finset.sum_eq_single t]
  · rw [p4Q2PZ37AVL_sector_mul,if_pos rfl]
  · intro u _ hu
    have hn : u.val≠t.val := fun e => hu (Fin.ext e)
    rw [p4Q2PZ37AVL_sector_mul,if_neg hn]
  · intro hn
    exact (hn (Finset.mem_univ t)).elim

/-- The actual tree1 path projector at fixed ab and abc channels. -/
theorem p4Q2PZ37AVL_tree1_path (u : Fin (a+b+1)) (t : Fin (p+1)) :
    (p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree1 a b c d j k l m s) q s).F
      ((((((),()),u),()),t),()) =
    J n q s (p4Q2PZ37AVI_cut n
      (K p d (p4Q2PZ37AVE_leftProject a b c j k u.val l t.val) (P d m)) s) := rfl

/-- The actual tree5 path projector, including the canonical associator. -/
def p4Q2PZ37AVL_rightLabel (a b c : ℕ) (t : Fin (a+b+c+1)) :
    Fin (a+(b+c)+1) :=
  Fin.cast (congrArg (fun x : ℕ => x+1) (Nat.add_assoc a b c)) t

theorem p4Q2PZ37AVL_rightLabel_val (a b c : ℕ) (t : Fin (a+b+c+1)) :
    (p4Q2PZ37AVL_rightLabel a b c t).val=t.val := rfl

theorem p4Q2PZ37AVL_tree5_path (u : Fin (b+c+1)) (t : Fin (p+1)) :
    (p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree5 a b c d j k l m s) q s).F
      ((((),(((),()),u)),p4Q2PZ37AVL_rightLabel a b c t),()) =
    J n q s (p4Q2PZ37AVI_cut n
      (K p d (p4Q2PZ37AVG_rightProject a b c j k u.val l t.val) (P d m)) s) := by
  have h : AM a b c (K a (b+c) (P a j)
      (p4Q2PZ37AVB_fusionProject b c k l u.val) * P (a+(b+c)) t.val) =
      p4Q2PZ37AVG_rightProject a b c j k u.val l t.val := by
    rw [map_mul,p4Q2PZ37AVL_assoc_channel,p4Q2PZ37AVG_right_formula]
  exact congrArg (fun X : AVLMat p =>
    J n q s (p4Q2PZ37AVI_cut n (K p d X (P d m)) s)) h

theorem p4Q2PZ37AVL_tree1_sector (t : Fin (p+1)) :
    (∑ u : Fin (a+b+1),
      (p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree1 a b c d j k l m s) q s).F
        ((((((),()),u),()),t),())) = D t.val := by
  calc
    _ = ∑ u : Fin (a+b+1), J n q s (p4Q2PZ37AVI_cut n
        (K p d (p4Q2PZ37AVE_leftProject a b c j k u.val l t.val) (P d m)) s) :=
      Finset.sum_congr rfl (fun u _ => p4Q2PZ37AVL_tree1_path a b c d q j k l m s u t)
    _ = _ := by
      unfold p4Q2PZ37AVH_project p4Q2PZ37AVI_cut p4Q2PZ37AVL_sectorProject p4Q2PZ37AVJ_sector
      rw [← Matrix.sum_mul,← p4Q2PZ37AVI_kron_sum_left,← Matrix.sum_mul,
        ← p4Q2PZ37AVI_kron_sum_left]
      have hsum : (∑ u : Fin (a+b+1), p4Q2PZ37AVE_leftProject a b c j k u.val l t.val) =
          TQ a b c j k l t.val :=
        (Fin.sum_univ_eq_sum_range (fun u : ℕ => p4Q2PZ37AVE_leftProject a b c j k u l t.val)
          (a+b+1)).trans (p4Q2PZ37AVE_leftProject_complete a b c j k l t.val)
      exact congrArg (fun X : AVLMat p =>
        J n q s (K p d X (P d m) * P n s)) hsum

theorem p4Q2PZ37AVL_tree5_sector (t : Fin (p+1)) :
    (∑ u : Fin (b+c+1),
      (p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree5 a b c d j k l m s) q s).F
        ((((),(((),()),u)),p4Q2PZ37AVL_rightLabel a b c t),())) = D t.val := by
  calc
    _ = ∑ u : Fin (b+c+1), J n q s (p4Q2PZ37AVI_cut n
        (K p d (p4Q2PZ37AVG_rightProject a b c j k u.val l t.val) (P d m)) s) :=
      Finset.sum_congr rfl (fun u _ => p4Q2PZ37AVL_tree5_path a b c d q j k l m s u t)
    _ = _ := by
      unfold p4Q2PZ37AVH_project p4Q2PZ37AVI_cut p4Q2PZ37AVL_sectorProject p4Q2PZ37AVJ_sector
      rw [← Matrix.sum_mul,← p4Q2PZ37AVI_kron_sum_left,← Matrix.sum_mul,
        ← p4Q2PZ37AVI_kron_sum_left]
      have hsum : (∑ u : Fin (b+c+1), p4Q2PZ37AVG_rightProject a b c j k u.val l t.val) =
          TQ a b c j k l t.val :=
        (Fin.sum_univ_eq_sum_range (fun u : ℕ => p4Q2PZ37AVG_rightProject a b c j k u l t.val)
          (b+c+1)).trans (p4Q2PZ37AVG_right_complete a b c j k l t.val)
      exact congrArg (fun X : AVLMat p =>
        J n q s (K p d X (P d m) * P n s)) hsum
end Sector

section Coordinates
variable {ρ ι κ α β : Type} [Fintype ρ] [Fintype ι] [Fintype κ]
  [Fintype α] [Fintype β]

/-- Coordinate map on the exact synthesis quotient, not on a chosen representative. -/
def p4Q2PZ37AVL_coordinate (A : Matrix ρ ι ℝ) (U : Matrix ρ α ℝ) :
    ((ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) →ₗ[ℝ] (α → ℝ) :=
  U.transpose.mulVecLin.comp (QS A)

omit [Fintype κ] [Fintype β] in
theorem p4Q2PZ37AVL_coordinate_reconstruct (A : Matrix ρ ι ℝ) (U : Matrix ρ α ℝ)
    (x : _ ⧸ LinearMap.ker A.mulVecLin)
    (h : (U*U.transpose).mulVec (QS A x)=QS A x) :
    U.mulVec (p4Q2PZ37AVL_coordinate A U x)=QS A x := by
  change U.mulVec (U.transpose.mulVec (QS A x)) = _
  rw [Matrix.mulVec_mulVec,h]

omit [Fintype κ] [Fintype β] in
theorem p4Q2PZ37AVL_coordinate_injective (A : Matrix ρ ι ℝ) (U : Matrix ρ α ℝ)
    (h : ∀ x, (U*U.transpose).mulVec (QS A x)=QS A x) :
    Function.Injective (p4Q2PZ37AVL_coordinate A U) := by
  intro x y e
  apply p4Q2PZ37AVK_quotSynthesis_injective A
  rw [← p4Q2PZ37AVL_coordinate_reconstruct A U x (h x),
    ← p4Q2PZ37AVL_coordinate_reconstruct A U y (h y),e]

omit [Fintype α] in
theorem p4Q2PZ37AVL_coordinate_transport [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ)
    (U : Matrix ρ α ℝ) (V : Matrix ρ β ℝ)
    (h : A*F=B) (hL : F.transpose*F=1) (hR : F*F.transpose=1)
    (x : _ ⧸ LinearMap.ker B.mulVecLin)
    (hv : (V*V.transpose).mulVec (QS B x)=QS B x) :
    p4Q2PZ37AVL_coordinate A U (QR A B F h hL hR x) =
      (U.transpose*V).mulVec (p4Q2PZ37AVL_coordinate B V x) := by
  change U.transpose.mulVec (QS A (QR A B F h hL hR x)) =
    (U.transpose*V).mulVec (V.transpose.mulVec (QS B x))
  rw [p4Q2PZ37AVK_quotRecoupling_synthesis,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec,hv]
/-- Recover the actual coefficient type from a matrix, without duplicating
its dependent expression. -/
abbrev p4Q2PZ37AVL_columnIndex {r i : Type} (_ : Matrix r i ℝ) : Type := i

omit [Fintype κ] [Fintype α] [Fintype β] in
theorem p4Q2PZ37AVL_quot_fixed_of_range
    (A : Matrix ρ ι ℝ) (D : Matrix ρ ρ ℝ)
    (h : ∀ v ∈ LinearMap.range A.mulVecLin, D.mulVec v=v)
    (x : _ ⧸ LinearMap.ker A.mulVecLin) :
    D.mulVec (QS A x)=QS A x := by
  obtain ⟨v,rfl⟩ := (LinearMap.ker A.mulVecLin).mkQ_surjective x
  change D.mulVec (A.mulVec v)=A.mulVec v
  exact h _ ⟨v,rfl⟩

omit [Fintype κ] [Fintype β] in
theorem p4Q2PZ37AVL_coordinate_injective_of_project
    (A : Matrix ρ ι ℝ) (U : Matrix ρ α ℝ) (D : Matrix ρ ρ ℝ)
    (hU : U*U.transpose=D)
    (h : ∀ x, D.mulVec (QS A x)=QS A x) :
    Function.Injective (p4Q2PZ37AVL_coordinate A U) := by
  apply p4Q2PZ37AVL_coordinate_injective
  intro x
  rw [hU]
  exact h x

omit [Fintype α] in
theorem p4Q2PZ37AVL_coordinate_transport_of_project [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ)
    (U : Matrix ρ α ℝ) (V : Matrix ρ β ℝ) (D : Matrix ρ ρ ℝ)
    (h : A*F=B) (hL : F.transpose*F=1) (hR : F*F.transpose=1)
    (hV : V*V.transpose=D)
    (x : _ ⧸ LinearMap.ker B.mulVecLin)
    (hx : D.mulVec (QS B x)=QS B x) :
    p4Q2PZ37AVL_coordinate A U (QR A B F h hL hR x) =
      (U.transpose*V).mulVec (p4Q2PZ37AVL_coordinate B V x) := by
  apply p4Q2PZ37AVL_coordinate_transport
  rw [hV]
  exact hx
omit [Fintype κ] [Fintype α] [Fintype β] in
theorem p4Q2PZ37AVL_quot_fixed_of_support
    (A : Matrix ρ ι ℝ) (D : Matrix ρ ρ ℝ)
    (S : Submodule ℝ (ρ → ℝ))
    (hRange : LinearMap.range A.mulVecLin = S)
    (hFixed : ∀ v ∈ S, D.mulVec v=v)
    (x : _ ⧸ LinearMap.ker A.mulVecLin) :
    D.mulVec (QS A x)=QS A x := by
  apply p4Q2PZ37AVL_quot_fixed_of_range A D
  intro v hv
  exact hFixed v (hRange ▸ hv)
end Coordinates

/-- Spell out the exact AVK column index with explicitly instantiated
degrees, rather than asking elaboration to infer a dependent degree
through the entire synthesized matrix. -/
abbrev p4Q2PZ37AVL_localIndexL (a b c d q j k l m s : ℕ)
    (t : Fin (a+b+c+1)) : Type :=
  (Sigma (fun u : Fin (a+b+1) =>
    @p4Q2PZ37AVD_Index ((a+b+c)+(a+b+c))
      (p4Q2PZ37AVH_project (a+b+c) (a+b+c) t.val
        (p4Q2PZ37AVE_leftProject a b c j k u.val l t.val)))) ×
    @p4Q2PZ37AVD_Index (a+b+c+d+q)
      (p4Q2PZ37AVC_vertexProject (a+b+c) d q t.val m s)

abbrev p4Q2PZ37AVL_localIndexR (a b c d q j k l m s : ℕ)
    (t : Fin (a+b+c+1)) : Type :=
  (Sigma (fun u : Fin (b+c+1) =>
    @p4Q2PZ37AVD_Index ((a+b+c)+(a+b+c))
      (p4Q2PZ37AVH_project (a+b+c) (a+b+c) t.val
        (p4Q2PZ37AVG_rightProject a b c j k u.val l t.val)))) ×
    @p4Q2PZ37AVD_Index (a+b+c+d+q)
      (p4Q2PZ37AVC_vertexProject (a+b+c) d q t.val m s)

section Genuine
variable (a b c d q j k l m s : ℕ)
local notation "p" => (a+b+c)
local notation "n" => (a+b+c+d)
local notation "D" => (p4Q2PZ37AVL_sectorProject a b c d q j k l m s)
local notation "Tot" => (J n q s (p4Q2PZ37AVI_total a b c d j k l m s))
local notation "Path1" => (((((Unit × Unit) × Fin (a+b+1)) × Unit) × Fin (p+1)) × Unit)
local notation "Path5" => (((Unit × ((Unit × Unit) × Fin (b+c+1))) × Fin (a+(b+c)+1)) × Unit)

def p4Q2PZ37AVL_resolution1 :
    p4Q2PZ37AVI_Resolution (n+q) Path1 Tot :=
  p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree1 a b c d j k l m s) q s

def p4Q2PZ37AVL_resolution5 :
    p4Q2PZ37AVI_Resolution (n+q) Path5 Tot :=
  p4Q2PZ37AVI_haar (p4Q2PZ37AVI_tree5 a b c d j k l m s) q s

local notation "X1" => (p4Q2PZ37AVL_resolution1 a b c d q j k l m s)
local notation "X5" => (p4Q2PZ37AVL_resolution5 a b c d q j k l m s)
abbrev p4Q2PZ37AVL_index1 : Type :=
  Sigma (fun i : Path1 => Idx ((X1).F i))
abbrev p4Q2PZ37AVL_index5 : Type :=
  Sigma (fun i : Path5 => Idx ((X5).F i))
local notation "I1" => (p4Q2PZ37AVL_index1 a b c d q j k l m s)
local notation "I5" => (p4Q2PZ37AVL_index5 a b c d q j k l m s)

def p4Q2PZ37AVL_global1 : Matrix (Word (n+q)) I1 ℝ := UF X1
def p4Q2PZ37AVL_global5 : Matrix (Word (n+q)) I5 ℝ := UF X5

local notation "U1" => (p4Q2PZ37AVL_global1 a b c d q j k l m s)
local notation "U5" => (p4Q2PZ37AVL_global5 a b c d q j k l m s)

theorem p4Q2PZ37AVL_global1_project : U1*(U1).transpose=Tot :=
  p4Q2PZ37AVI_frame_project X1

theorem p4Q2PZ37AVL_global5_project : U5*(U5).transpose=Tot :=
  p4Q2PZ37AVI_frame_project X5

theorem p4Q2PZ37AVL_supported_fixed (t : ℕ) (v : Word (n+q) → ℝ)
    (hv : v ∈ (p4Q2PZ37AVG_supportedSpace n q s (Z a b c d j k l m t s)).map
      (p4Q2PZ37AVC_flat n q).toLinearMap) :
    (D t).mulVec v=v := by
  obtain ⟨C,hC,rfl⟩ := hv
  exact (p4Q2PZ37AVH_matrix_support n q s _
    (p4Q2PZ37AVJ_sector_inter a b c d j k l m t s)
    (p4Q2PZ37AVJ_sector_idem a b c d j k l m t s) C).mpr hC

theorem p4Q2PZ37AVL_total_fixed (t : Fin (p+1)) (v : Word (n+q) → ℝ)
    (h : (D t.val).mulVec v=v) : (Tot).mulVec v=v := by
  calc
    _ = (Tot).mulVec ((D t.val).mulVec v) := by rw [h]
    _ = v := by rw [Matrix.mulVec_mulVec,p4Q2PZ37AVL_total_sector,h]

variable (t : Fin (a+b+c+1))
local notation "IL" => (p4Q2PZ37AVL_localIndexL a b c d q j k l m s t)
local notation "IR" => (p4Q2PZ37AVL_localIndexR a b c d q j k l m s t)

/-- Exact aliases of certified AVK functions, including their full natural
channel domain. The local edge theorems below retain their finite channel. -/
abbrev p4Q2PZ37AVL_localMatrixL := @p4Q2PZ37AVK_leftSynthesis
abbrev p4Q2PZ37AVL_localMatrixR := @p4Q2PZ37AVK_rightSynthesis
abbrev p4Q2PZ37AVL_localMatrixF := @p4Q2PZ37AVK_liftedRecoupling
local notation "WL" => (p4Q2PZ37AVL_localMatrixL a b c d q j k l m (Fin.val t) s)
local notation "WR" => (p4Q2PZ37AVL_localMatrixR a b c d q j k l m (Fin.val t) s)
local notation "FL" => (p4Q2PZ37AVL_localMatrixF a b c d q j k l m (Fin.val t) s)
local notation "FQ" => (@p4Q2PZ37AVK_genuine_quotient a b c d q j k l m (Fin.val t) s)
/-- Construct coordinate terms from actual matrix types and imported instances. -/
def p4Q2PZ37AVL_leftCoordinate :=
  (fun (avlA avlB avlC avlD avlQ avlJ avlK avlL avlM avlS : Nat) (avlT : Fin (avlA + avlB + avlC + 1)) => (@MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_coordinate (Word (avlA + avlB + avlC + avlD + avlQ)) (((m : Fin (avlA + avlB + 1)) ×
        Idx
          ((fun m =>
              J (avlA + avlB + avlC) (avlA + avlB + avlC) (↑avlT)
                (MGAP4D.MathlibAnalytic.p4Q2PZ37AVE_leftProject avlA avlB avlC avlJ avlK m avlL ↑avlT))
            ↑m)) ×
      Idx (MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertexProject (avlA + avlB + avlC) avlD avlQ (↑avlT) avlM avlS)) (MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_index1 avlA avlB avlC avlD avlQ avlJ avlK avlL avlM avlS) (inferInstance) (inferInstance) (MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_leftSynthesis avlA avlB avlC avlD avlQ avlJ avlK avlL avlM (↑avlT) avlS) (MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_global1 avlA avlB avlC avlD avlQ avlJ avlK avlL avlM avlS)))
def p4Q2PZ37AVL_rightCoordinate :=
  (fun (avlA avlB avlC avlD avlQ avlJ avlK avlL avlM avlS : Nat) (avlT : Fin (avlA + avlB + avlC + 1)) => (@MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_coordinate (Word (avlA + avlB + avlC + avlD + avlQ)) (((m : Fin (avlB + avlC + 1)) ×
        Idx
          ((fun m =>
              J (avlA + avlB + avlC) (avlA + avlB + avlC) (↑avlT)
                (MGAP4D.MathlibAnalytic.p4Q2PZ37AVG_rightProject avlA avlB avlC avlJ avlK m avlL ↑avlT))
            ↑m)) ×
      Idx (MGAP4D.MathlibAnalytic.p4Q2PZ37AVC_vertexProject (avlA + avlB + avlC) avlD avlQ (↑avlT) avlM avlS)) (MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_index5 avlA avlB avlC avlD avlQ avlJ avlK avlL avlM avlS) (inferInstance) (inferInstance) (MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_rightSynthesis avlA avlB avlC avlD avlQ avlJ avlK avlL avlM (↑avlT) avlS) (MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_global5 avlA avlB avlC avlD avlQ avlJ avlK avlL avlM avlS)))
local notation "CL" => (p4Q2PZ37AVL_leftCoordinate a b c d q j k l m s t)
local notation "CR" => (p4Q2PZ37AVL_rightCoordinate a b c d q j k l m s t)

theorem p4Q2PZ37AVL_left_fixed (x : _ ⧸ LinearMap.ker (WL).mulVecLin) :
    (D t.val).mulVec (QS WL x)=QS WL x := by
  exact p4Q2PZ37AVL_quot_fixed_of_support (p4Q2PZ37AVL_localMatrixL a b c d q j k l m (↑t) s)
      (p4Q2PZ37AVL_sectorProject a b c d q j k l m s ↑t)
      (Submodule.map ((p4Q2PZ37AVC_flat (a + b + c + d) q).toLinearMap)
        (p4Q2PZ37AVG_supportedSpace (a + b + c + d) q s (Z a b c d j k l m (↑t) s)))
      (p4Q2PZ37AVK_left_range a b c d q j k l m (↑t) s) (p4Q2PZ37AVL_supported_fixed a b c d q j k l m s ↑t) x

theorem p4Q2PZ37AVL_right_fixed (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    (D t.val).mulVec (QS WR x)=QS WR x := by
  exact p4Q2PZ37AVL_quot_fixed_of_support (p4Q2PZ37AVL_localMatrixR a b c d q j k l m (↑t) s)
      (p4Q2PZ37AVL_sectorProject a b c d q j k l m s ↑t)
      (Submodule.map ((p4Q2PZ37AVC_flat (a + b + c + d) q).toLinearMap)
        (p4Q2PZ37AVG_supportedSpace (a + b + c + d) q s (Z a b c d j k l m (↑t) s)))
      (p4Q2PZ37AVK_right_range a b c d q j k l m (↑t) s)
      (fun v a_1 => p4Q2PZ37AVL_supported_fixed a b c d q j k l m s (↑t) v a_1) x

theorem p4Q2PZ37AVL_left_coordinate_injective :
    Function.Injective CL := by
  exact p4Q2PZ37AVL_coordinate_injective_of_project (p4Q2PZ37AVL_localMatrixL a b c d q j k l m (↑t) s)
      (p4Q2PZ37AVL_global1 a b c d q j k l m s) (J (a + b + c + d) q s (p4Q2PZ37AVI_total a b c d j k l m s))
      (p4Q2PZ37AVL_global1_project a b c d q j k l m s) fun avlX =>
      p4Q2PZ37AVL_total_fixed a b c d q j k l m s t ((QS (p4Q2PZ37AVL_localMatrixL a b c d q j k l m (↑t) s)) avlX)
        (p4Q2PZ37AVL_left_fixed a b c d q j k l m s t avlX)

theorem p4Q2PZ37AVL_right_coordinate_injective :
    Function.Injective CR := by
  exact p4Q2PZ37AVL_coordinate_injective_of_project (p4Q2PZ37AVL_localMatrixR a b c d q j k l m (↑t) s)
      (p4Q2PZ37AVL_global5 a b c d q j k l m s) (J (a + b + c + d) q s (p4Q2PZ37AVI_total a b c d j k l m s))
      (p4Q2PZ37AVL_global5_project a b c d q j k l m s) fun avlX =>
      p4Q2PZ37AVL_total_fixed a b c d q j k l m s t ((QS (p4Q2PZ37AVL_localMatrixR a b c d q j k l m (↑t) s)) avlX)
        (p4Q2PZ37AVL_right_fixed a b c d q j k l m s t avlX)

/-- Actual fixed-abc local quotient recoupling is intertwined by
the genuine AVI global overlap between tree1 and tree5. -/
theorem p4Q2PZ37AVL_genuine_edge15 (x : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    CL (FQ x) =
      (O U1 U5).mulVec (CR x) := by
  exact p4Q2PZ37AVL_coordinate_transport_of_project (p4Q2PZ37AVL_localMatrixL a b c d q j k l m (↑t) s)
      (p4Q2PZ37AVL_localMatrixR a b c d q j k l m (↑t) s) (p4Q2PZ37AVL_localMatrixF a b c d q j k l m (↑t) s)
      (p4Q2PZ37AVL_global1 a b c d q j k l m s) (p4Q2PZ37AVL_global5 a b c d q j k l m s)
      (J (a + b + c + d) q s (p4Q2PZ37AVI_total a b c d j k l m s)) (p4Q2PZ37AVK_genuine_transport a b c d q j k l m (↑t) s)
      (p4Q2PZ37AVK_genuine_left_inverse a b c d q j k l m (↑t) s)
      (p4Q2PZ37AVK_genuine_right_inverse a b c d q j k l m (↑t) s) (p4Q2PZ37AVL_global5_project a b c d q j k l m s) x
      (p4Q2PZ37AVL_total_fixed a b c d q j k l m s t ((QS (p4Q2PZ37AVL_localMatrixR a b c d q j k l m (↑t) s)) x)
        (p4Q2PZ37AVL_right_fixed a b c d q j k l m s t x))
end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_assoc_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_sectorProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_triple_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_sector_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_sector_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_total_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_tree1_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_rightLabel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_rightLabel_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_tree5_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_tree1_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_tree5_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_coordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_coordinate_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_coordinate_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_coordinate_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_columnIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_quot_fixed_of_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_coordinate_injective_of_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_coordinate_transport_of_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_quot_fixed_of_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_localIndexL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_localIndexR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_resolution1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_resolution5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_index1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_index5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_global1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_global5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_global1_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_global5_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_supported_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_total_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_localMatrixL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_localMatrixR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_localMatrixF
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_leftCoordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_rightCoordinate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_left_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_right_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_left_coordinate_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_right_coordinate_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVL_genuine_edge15
