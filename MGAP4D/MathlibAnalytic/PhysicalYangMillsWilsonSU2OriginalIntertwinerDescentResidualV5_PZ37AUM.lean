import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalInvariantResolutionGluingV5_PZ37AUL
import Mathlib.Tactic

/-! AUM R2A: intertwiners between the actual AUJ tensor-power
representations, descent through the actual AUL invariant frames,
and an explicit retained complementary obstruction. All compatibility
conditions concern the original representations, not just their ranks.
The invariant block is a split surjective image on intertwiner spaces,
not a faithful encoding of the entire representation. No claim of
irreducible decomposition, lattice worldsheet expansion or mass gap. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "Idx" => p4Q2PZ37AUL_Index
local notation "D" => p4Q2PZ37AUL_dim
private abbrev AUMMatW (m n : ℕ) := Matrix (Word m) (Word n) ℝ
private abbrev AUMMatI (m n : ℕ) := Matrix (Idx m) (Idx n) ℝ
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUJ_project
local notation "U" => p4Q2PZ37AUL_frame
local notation "BV" => p4Q2PZ37AUK_basisVector
local notation "Fixed" => p4Q2PZ37AUJ_Fixed
local notation "Center" => p4Q2PZ35D4_centralMinusOne

/-- An actual equivariant map from degree n to degree m. -/
def p4Q2PZ37AUM_intertwines (m n : ℕ) (A : AUMMatW m n) : Prop :=
  ∀ g : G, A * R n g = R m g * A
local notation "Inter" => p4Q2PZ37AUM_intertwines

theorem p4Q2PZ37AUM_inter_id (n : ℕ) : Inter n n (1 : AUMMatW n n) := by
  intro g
  rw [Matrix.one_mul,Matrix.mul_one]

theorem p4Q2PZ37AUM_inter_zero (m n : ℕ) : Inter m n (0 : AUMMatW m n) := by
  intro g
  rw [Matrix.zero_mul,Matrix.mul_zero]

theorem p4Q2PZ37AUM_inter_comp (k m n : ℕ) (B : AUMMatW k m) (A : AUMMatW m n)
    (hB : Inter k m B) (hA : Inter m n A) : Inter k n (B*A) := by
  intro g
  rw [Matrix.mul_assoc B A (R n g),hA g,
    ← Matrix.mul_assoc B (R m g) A,hB g,Matrix.mul_assoc]

theorem p4Q2PZ37AUM_inter_sub (m n : ℕ) (A B : AUMMatW m n)
    (hA : Inter m n A) (hB : Inter m n B) : Inter m n (A-B) := by
  intro g
  rw [Matrix.sub_mul,Matrix.mul_sub,hA g,hB g]

theorem p4Q2PZ37AUM_inter_transpose (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) : Inter n m A.transpose := by
  intro g
  have h := congrArg (fun B : AUMMatW m n => B.transpose) (hA g⁻¹)
  change (A*R n g⁻¹).transpose = (R m g⁻¹*A).transpose at h
  simp only [Matrix.transpose_mul,p4Q2PZ37AUJ_tensor_inv_transpose,
    Matrix.transpose_transpose] at h
  exact h.symm

theorem p4Q2PZ37AUM_fixed_map (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) (x : Word n → ℝ) (hx : Fixed n x) :
    Fixed m (A.mulVec x) := by
  intro g
  rw [Matrix.mulVec_mulVec,← hA g,← Matrix.mulVec_mulVec,hx g]

theorem p4Q2PZ37AUM_frame_map (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) : P m*(A*U n) = A*U n := by
  ext i a
  have h := p4Q2PZ37AUM_fixed_map m n A hA (BV n a)
    (p4Q2PZ37AUK_basis_fixed n a)
  exact congrFun (p4Q2PZ37AUJ_fixed_project m _ h) i

theorem p4Q2PZ37AUM_project_left (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) : P m*(A*P n) = A*P n := by
  rw [← p4Q2PZ37AUL_frame_project n,
    ← Matrix.mul_assoc A (U n) (U n).transpose,
    ← Matrix.mul_assoc (P m) (A*U n) (U n).transpose,
    p4Q2PZ37AUM_frame_map m n A hA]

/-- Orthogonality of the true group action gives compatibility on both
sides. This proves naturality for the very same Haar projectors. -/
theorem p4Q2PZ37AUM_project_natural (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) : A*P n = P m*A := by
  have h1 := p4Q2PZ37AUM_project_left m n A hA
  have h2 := p4Q2PZ37AUM_project_left n m A.transpose
    (p4Q2PZ37AUM_inter_transpose m n A hA)
  have ht := congrArg (fun C : AUMMatW n m => C.transpose) h2
  change (P n*(A.transpose*P m)).transpose = (A.transpose*P m).transpose at ht
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,
    p4Q2PZ37AUJ_project_symmetric] at ht
  rw [← Matrix.mul_assoc] at h1
  exact h1.symm.trans ht

def p4Q2PZ37AUM_descend (m n : ℕ) (A : AUMMatW m n) : AUMMatI m n :=
  (U m).transpose*A*U n
local notation "Down" => p4Q2PZ37AUM_descend

def p4Q2PZ37AUM_lift (m n : ℕ) (C : AUMMatI m n) : AUMMatW m n :=
  U m*C*(U n).transpose
local notation "Up" => p4Q2PZ37AUM_lift

theorem p4Q2PZ37AUM_descend_lift (m n : ℕ) (C : AUMMatI m n) :
    Down m n (Up m n C) = C := by
  calc
    _ = ((U m).transpose*U m)*C*((U n).transpose*U n) := by
      simp only [p4Q2PZ37AUM_descend,p4Q2PZ37AUM_lift,Matrix.mul_assoc]
    _ = _ := by
      rw [p4Q2PZ37AUL_frame_gram m,p4Q2PZ37AUL_frame_gram n,
        Matrix.one_mul,Matrix.mul_one]

theorem p4Q2PZ37AUM_lift_descend (m n : ℕ) (A : AUMMatW m n) :
    Up m n (Down m n A) = P m*A*P n := by
  rw [← p4Q2PZ37AUL_frame_project m,← p4Q2PZ37AUL_frame_project n]
  simp only [p4Q2PZ37AUM_descend,p4Q2PZ37AUM_lift,Matrix.mul_assoc]

/-- Every reduced matrix has an actual intertwiner lift, with no
assumption on that matrix. Only the invariant block is represented. -/
theorem p4Q2PZ37AUM_lift_inter (m n : ℕ) (C : AUMMatI m n) :
    Inter m n (Up m n C) := by
  intro g
  unfold p4Q2PZ37AUM_lift
  calc
    _ = U m*C*((U n).transpose*R n g) := Matrix.mul_assoc _ _ _
    _ = U m*C*(U n).transpose := by rw [p4Q2PZ37AUL_frame_dual_fixed]
    _ = _ := by
      symm
      rw [← Matrix.mul_assoc (R m g) (U m*C) (U n).transpose,
        ← Matrix.mul_assoc (R m g) (U m) C,p4Q2PZ37AUL_frame_fixed]

theorem p4Q2PZ37AUM_descend_id (n : ℕ) :
    Down n n (1 : AUMMatW n n) = 1 := by
  unfold p4Q2PZ37AUM_descend
  rw [Matrix.mul_one,p4Q2PZ37AUL_frame_gram]

theorem p4Q2PZ37AUM_descend_zero (m n : ℕ) :
    Down m n (0 : AUMMatW m n) = 0 := by
  unfold p4Q2PZ37AUM_descend
  rw [Matrix.mul_zero,Matrix.zero_mul]

theorem p4Q2PZ37AUM_descend_sub (m n : ℕ) (A B : AUMMatW m n) :
    Down m n (A-B) = Down m n A-Down m n B := by
  unfold p4Q2PZ37AUM_descend
  rw [Matrix.mul_sub,Matrix.sub_mul]

theorem p4Q2PZ37AUM_descend_transpose (m n : ℕ) (A : AUMMatW m n) :
    (Down m n A).transpose = Down n m A.transpose := by
  unfold p4Q2PZ37AUM_descend
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

/-- The precise compatibility needed to compose reduced matrices:
the map on the right preserves the invariant subspace. -/
theorem p4Q2PZ37AUM_descend_comp (k m n : ℕ) (B : AUMMatW k m) (A : AUMMatW m n)
    (hA : Inter m n A) : Down k n (B*A) = Down k m B*Down m n A := by
  symm
  calc
    _ = (U k).transpose*B*(P m*(A*U n)) := by
      rw [← p4Q2PZ37AUL_frame_project m]
      simp only [p4Q2PZ37AUM_descend,Matrix.mul_assoc]
    _ = Down k n (B*A) := by
      rw [p4Q2PZ37AUM_frame_map m n A hA]
      simp only [p4Q2PZ37AUM_descend,Matrix.mul_assoc]

theorem p4Q2PZ37AUM_lift_comp (k m n : ℕ) (B : AUMMatI k m) (A : AUMMatI m n) :
    Up k m B*Up m n A = Up k n (B*A) := by
  calc
    _ = U k*B*((U m).transpose*U m)*A*(U n).transpose := by
      simp only [p4Q2PZ37AUM_lift,Matrix.mul_assoc]
    _ = _ := by
      rw [p4Q2PZ37AUL_frame_gram m,Matrix.mul_one]
      simp only [p4Q2PZ37AUM_lift,Matrix.mul_assoc]

theorem p4Q2PZ37AUM_lift_invariant_left (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) : Up m n (Down m n A) = P m*A := by
  rw [p4Q2PZ37AUM_lift_descend,Matrix.mul_assoc,
    p4Q2PZ37AUM_project_left m n A hA,p4Q2PZ37AUM_project_natural m n A hA]

theorem p4Q2PZ37AUM_lift_invariant_right (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) : Up m n (Down m n A) = A*P n := by
  rw [p4Q2PZ37AUM_lift_invariant_left m n A hA,
    ← p4Q2PZ37AUM_project_natural m n A hA]

/-- Retain what is lost by restricting to the trivial representation. -/
def p4Q2PZ37AUM_residual (m n : ℕ) (A : AUMMatW m n) : AUMMatW m n :=
  A-Up m n (Down m n A)
local notation "Rem" => p4Q2PZ37AUM_residual

theorem p4Q2PZ37AUM_residual_inter (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) : Inter m n (Rem m n A) :=
  p4Q2PZ37AUM_inter_sub m n A _ hA (p4Q2PZ37AUM_lift_inter m n _)

theorem p4Q2PZ37AUM_residual_descend (m n : ℕ) (A : AUMMatW m n) :
    Down m n (Rem m n A) = 0 := by
  rw [p4Q2PZ37AUM_residual,p4Q2PZ37AUM_descend_sub,
    p4Q2PZ37AUM_descend_lift,sub_self]

theorem p4Q2PZ37AUM_residual_left (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) : P m*Rem m n A = 0 := by
  rw [p4Q2PZ37AUM_residual,Matrix.mul_sub,p4Q2PZ37AUM_lift_invariant_left m n A hA,
    ← Matrix.mul_assoc (P m) (P m) A,p4Q2PZ37AUJ_project_idempotent,sub_self]

theorem p4Q2PZ37AUM_residual_right (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) : Rem m n A*P n = 0 := by
  rw [p4Q2PZ37AUM_residual,Matrix.sub_mul,p4Q2PZ37AUM_lift_invariant_right m n A hA,
    Matrix.mul_assoc A (P n) (P n),p4Q2PZ37AUJ_project_idempotent,sub_self]

theorem p4Q2PZ37AUM_split (m n : ℕ) (A : AUMMatW m n) :
    A = Up m n (Down m n A)+Rem m n A := by
  unfold p4Q2PZ37AUM_residual
  abel

theorem p4Q2PZ37AUM_residual_complement (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) :
    Rem m n A = (1-P m)*A*(1-P n) := by
  have h := p4Q2PZ37AUM_project_left m n A hA
  unfold p4Q2PZ37AUM_residual
  rw [p4Q2PZ37AUM_lift_invariant_left m n A hA,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.mul_assoc (P m) A (P n),h,sub_self,sub_zero]

theorem p4Q2PZ37AUM_center_matrix (n : ℕ) :
    R n Center = ((-1:ℝ)^n) • (1 : AUMMatW n n) := by
  ext i j
  have h := p4Q2PZ37AUJ_tensor_center n (1:G) i j
  rw [mul_one,p4Q2PZ37AUJ_tensor_one] at h
  exact h

theorem p4Q2PZ37AUM_parity_obstruction (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) (hne : (-1:ℝ)^n ≠ (-1:ℝ)^m) : A = 0 := by
  have h := hA Center
  rw [p4Q2PZ37AUM_center_matrix n,p4Q2PZ37AUM_center_matrix m,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul] at h
  ext i j
  have he := congrArg (fun C : AUMMatW m n => C i j) h
  change (-1:ℝ)^n*A i j = (-1:ℝ)^m*A i j at he
  change A i j = 0
  apply (mul_eq_zero.mp (show ((-1:ℝ)^n-(-1:ℝ)^m)*A i j = 0 by
    rw [sub_mul,he,sub_self])).resolve_left
  exact sub_ne_zero.mpr hne

theorem p4Q2PZ37AUM_even_to_odd_zero (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) (hn : Even n) (hm : Odd m) : A = 0 := by
  apply p4Q2PZ37AUM_parity_obstruction m n A hA
  rw [hn.neg_one_pow,hm.neg_one_pow]
  norm_num

theorem p4Q2PZ37AUM_odd_to_even_zero (m n : ℕ) (A : AUMMatW m n)
    (hA : Inter m n A) (hn : Odd n) (hm : Even m) : A = 0 := by
  apply p4Q2PZ37AUM_parity_obstruction m n A hA
  rw [hn.neg_one_pow,hm.neg_one_pow]
  norm_num

/-- A concrete failure of faithfulness: the identity on a nontrivial
odd tensor space has zero reduced coordinates but a nonzero residual. -/
theorem p4Q2PZ37AUM_odd_identity_residual (n : ℕ) (hn : Odd n) :
    Rem n n (1 : AUMMatW n n) = 1 := by
  unfold p4Q2PZ37AUM_residual
  simp only [p4Q2PZ37AUM_lift_descend,p4Q2PZ37AUJ_project_odd n hn,
    Matrix.zero_mul,sub_zero]

theorem p4Q2PZ37AUM_one_degree_not_faithful :
    ∃ A : AUMMatW 1 1, Inter 1 1 A ∧ A ≠ 0 ∧ Down 1 1 A = 0 := by
  refine ⟨1,p4Q2PZ37AUM_inter_id 1,?_,?_⟩
  · intro h
    let i : Word 1 := fun _ => 0
    have he := congrArg (fun C : AUMMatW 1 1 => C i i) h
    have hh : (1:ℝ) = 0 := by
      simpa only [Matrix.one_apply,if_pos rfl,Matrix.zero_apply] using he
    exact one_ne_zero hh
  · have h := p4Q2PZ37AUM_odd_identity_residual 1 (by decide)
    rw [← h]
    exact p4Q2PZ37AUM_residual_descend 1 1 1

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_intertwines
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_inter_id
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_inter_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_inter_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_inter_sub
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_inter_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_fixed_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_frame_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_project_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_project_natural
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_descend_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_lift_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_lift_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_descend_id
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_descend_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_descend_sub
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_descend_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_descend_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_lift_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_lift_invariant_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_lift_invariant_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_residual_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_residual_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_residual_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_residual_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_residual_complement
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_center_matrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_parity_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_even_to_odd_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_odd_to_even_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_odd_identity_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUM_one_degree_not_faithful
