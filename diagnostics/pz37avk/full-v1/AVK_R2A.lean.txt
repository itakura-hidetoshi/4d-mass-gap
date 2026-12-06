import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineLocalToGlobalRecouplingV5_PZ37AVJ
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! AVK R2A: genuine quotient recoupling of all sewn generator coordinates
in a fixed shared triple channel. Retain all outer vertex basis indices.
The lifted local F matrix is orthogonal on coefficient coordinates and
descends through the synthesis kernel. The quotient pairing is defined
by the actual synthesized vectors, not by assuming generator independence.
The two quotient ranges equal the genuine supported sector. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 2000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "VJ" => p4Q2PZ37AVC_vertexProject
local notation "BA" => p4Q2PZ37AVD_branchBasis
local notation "Sp" => p4Q2PZ37AVG_supportedSpace
local notation "O" => p4Q2PZ37AVH_overlap

section Block

/-- Keep every exterior basis index in the recoupling matrix. -/
def p4Q2PZ37AVK_lift {ι κ : Type} (η : Type) [DecidableEq η]
    (F : Matrix ι κ ℝ) : Matrix (ι × η) (κ × η) ℝ :=
  F ⊗ₖ (1 : Matrix η η ℝ)

theorem p4Q2PZ37AVK_lift_transpose {ι κ : Type} (η : Type) [DecidableEq η]
    (F : Matrix ι κ ℝ) :
    (p4Q2PZ37AVK_lift η F).transpose=p4Q2PZ37AVK_lift η F.transpose := by
  unfold p4Q2PZ37AVK_lift
  rw [← Matrix.kroneckerMap_transpose,Matrix.transpose_one]

theorem p4Q2PZ37AVK_lift_left_inverse {ι κ : Type} [Fintype ι] [DecidableEq κ]
    (η : Type) [Fintype η] [DecidableEq η] (F : Matrix ι κ ℝ)
    (h : F.transpose*F=1) :
    (p4Q2PZ37AVK_lift η F).transpose*p4Q2PZ37AVK_lift η F=1 := by
  rw [p4Q2PZ37AVK_lift_transpose]
  unfold p4Q2PZ37AVK_lift
  rw [← Matrix.mul_kronecker_mul,h,Matrix.one_mul,Matrix.one_kronecker_one]

theorem p4Q2PZ37AVK_lift_right_inverse {ι κ : Type} [Fintype κ] [DecidableEq ι]
    (η : Type) [Fintype η] [DecidableEq η] (F : Matrix ι κ ℝ)
    (h : F*F.transpose=1) :
    p4Q2PZ37AVK_lift η F*(p4Q2PZ37AVK_lift η F).transpose=1 := by
  rw [p4Q2PZ37AVK_lift_transpose]
  unfold p4Q2PZ37AVK_lift
  rw [← Matrix.mul_kronecker_mul,h,Matrix.one_mul,Matrix.one_kronecker_one]

/-- The synthesis retains the pair of local and outer basis labels. -/
def p4Q2PZ37AVK_familyMatrix {n N : ℕ} {ι η : Type}
    (T : η → (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (L : Matrix (Word n) ι ℝ) : Matrix (Word N) (ι × η) ℝ :=
  fun w x => p4Q2PZ37AVJ_contextMatrix (T x.2) L w x.1

theorem p4Q2PZ37AVK_family_transport {n N : ℕ} {ι κ η : Type}
    [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (T : η → (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (L : Matrix (Word n) ι ℝ) (M : Matrix (Word n) κ ℝ)
    (hp : L*L.transpose=M*M.transpose) (hg : M.transpose*M=1) :
    p4Q2PZ37AVK_familyMatrix T L * p4Q2PZ37AVK_lift η (O L M) =
      p4Q2PZ37AVK_familyMatrix T M := by
  ext w x
  obtain ⟨j,v⟩ := x
  change (∑ x : ι × η, p4Q2PZ37AVJ_contextMatrix (T x.2) L w x.1 *
      (O L M ⊗ₖ (1 : Matrix η η ℝ)) x (j,v)) =
    p4Q2PZ37AVJ_contextMatrix (T v) M w j
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ i : ι, p4Q2PZ37AVJ_contextMatrix (T v) L w i * O L M i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single v]
      · simp only [Matrix.kronecker_apply,Matrix.one_apply,if_true,mul_one]
      · intro u _ hne
        simp only [Matrix.kronecker_apply,Matrix.one_apply,if_neg hne,mul_zero]
      · intro hn
        exact (hn (Finset.mem_univ v)).elim
    _ = _ := congrArg (fun X : Matrix (Word N) κ ℝ => X w j)
      (p4Q2PZ37AVJ_context_transport (T v) L M hp hg)
end Block

section Quotient

variable {ρ ι κ : Type} [Fintype ρ] [Fintype ι] [Fintype κ]

def p4Q2PZ37AVK_gram (A : Matrix ρ ι ℝ) : Matrix ι ι ℝ := A.transpose*A

theorem p4Q2PZ37AVK_gram_psd (A : Matrix ρ ι ℝ) :
    (p4Q2PZ37AVK_gram A).PosSemidef := by
  unfold p4Q2PZ37AVK_gram
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

theorem p4Q2PZ37AVK_gram_kernel (A : Matrix ρ ι ℝ) :
    LinearMap.ker (p4Q2PZ37AVK_gram A).mulVecLin=LinearMap.ker A.mulVecLin :=
  Matrix.ker_mulVecLin_transpose_mul_self A

theorem p4Q2PZ37AVK_gram_rank (A : Matrix ρ ι ℝ) :
    (p4Q2PZ37AVK_gram A).rank=A.rank :=
  Matrix.rank_transpose_mul_self A

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_synthesis_transport (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ)
    (F : Matrix ι κ ℝ) (h : A*F=B) (v : κ → ℝ) :
    A.mulVec (F.mulVec v)=B.mulVec v := by
  rw [Matrix.mulVec_mulVec,h]

omit [Fintype κ] in
theorem p4Q2PZ37AVK_gram_transport (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ)
    (F : Matrix ι κ ℝ) (h : A*F=B) :
    p4Q2PZ37AVK_gram B=F.transpose*p4Q2PZ37AVK_gram A*F := by
  unfold p4Q2PZ37AVK_gram
  rw [← h,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_reverse_transport [DecidableEq ι]
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ)
    (h : A*F=B) (hInv : F*F.transpose=1) : B*F.transpose=A := by
  rw [← h,Matrix.mul_assoc,hInv,Matrix.mul_one]

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_kernel_comap (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ)
    (F : Matrix ι κ ℝ) (h : A*F=B) :
    LinearMap.ker B.mulVecLin=(LinearMap.ker A.mulVecLin).comap F.mulVecLin := by
  ext v
  simp only [Submodule.mem_comap,LinearMap.mem_ker,Matrix.mulVecLin_apply,
    Matrix.mulVec_mulVec,h]

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_kernel_image [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ)
    (h : A*F=B) (hL : F.transpose*F=1) (hR : F*F.transpose=1) :
    LinearMap.ker B.mulVecLin=(LinearMap.ker A.mulVecLin).map F.transpose.mulVecLin := by
  ext x
  constructor
  · intro hx
    refine ⟨F.mulVec x,?_,?_⟩
    · have he := p4Q2PZ37AVK_synthesis_transport A B F h x
      rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at hx
      exact LinearMap.mem_ker.mpr (show A.mulVec (F.mulVec x)=0 by rw [he,hx])
    · change F.transpose.mulVec (F.mulVec x)=x
      rw [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
  · rintro ⟨y,hy,rfl⟩
    have he := p4Q2PZ37AVK_synthesis_transport B A F.transpose
      (p4Q2PZ37AVK_reverse_transport A B F h hR) y
    have hy0 : A.mulVec y=0 := LinearMap.mem_ker.mp (show y ∈ LinearMap.ker A.mulVecLin from hy)
    exact LinearMap.mem_ker.mpr (show B.mulVec (F.transpose.mulVec y)=0 by rw [he,hy0])

theorem p4Q2PZ37AVK_gram_kernel_image [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ)
    (h : A*F=B) (hL : F.transpose*F=1) (hR : F*F.transpose=1) :
    LinearMap.ker (p4Q2PZ37AVK_gram B).mulVecLin=
      (LinearMap.ker (p4Q2PZ37AVK_gram A).mulVecLin).map F.transpose.mulVecLin := by
  rw [p4Q2PZ37AVK_gram_kernel,p4Q2PZ37AVK_gram_kernel]
  exact p4Q2PZ37AVK_kernel_image A B F h hL hR

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_range_eq [DecidableEq ι] (A : Matrix ρ ι ℝ)
    (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ) (h : A*F=B) (hR : F*F.transpose=1) :
    LinearMap.range B.mulVecLin=LinearMap.range A.mulVecLin := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨F.mulVec x,p4Q2PZ37AVK_synthesis_transport A B F h x⟩
  · rintro ⟨x,rfl⟩
    exact ⟨F.transpose.mulVec x,p4Q2PZ37AVK_synthesis_transport B A F.transpose
      (p4Q2PZ37AVK_reverse_transport A B F h hR) x⟩

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_rank_eq [DecidableEq ι] (A : Matrix ρ ι ℝ)
    (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ) (h : A*F=B) (hR : F*F.transpose=1) :
    B.rank=A.rank := by
  unfold Matrix.rank
  rw [p4Q2PZ37AVK_range_eq A B F h hR]

/-- The actual synthesis map on the quotient by its exact kernel. -/
def p4Q2PZ37AVK_quotSynthesis (A : Matrix ρ ι ℝ) :
    ((ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) →ₗ[ℝ] (ρ → ℝ) :=
  (LinearMap.ker A.mulVecLin).liftQ A.mulVecLin le_rfl

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_quotSynthesis_mk (A : Matrix ρ ι ℝ) (x : ι → ℝ) :
    p4Q2PZ37AVK_quotSynthesis A ((LinearMap.ker A.mulVecLin).mkQ x)=A.mulVec x :=
  rfl

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_quotSynthesis_injective (A : Matrix ρ ι ℝ) :
    Function.Injective (p4Q2PZ37AVK_quotSynthesis A) := by
  apply LinearMap.ker_eq_bot.mp
  unfold p4Q2PZ37AVK_quotSynthesis
  exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl

/-- The matrix-induced pairing is well-defined on quotient classes. -/
def p4Q2PZ37AVK_quotPair (A : Matrix ρ ι ℝ)
    (x y : (ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) : ℝ :=
  dotProduct (p4Q2PZ37AVK_quotSynthesis A x) (p4Q2PZ37AVK_quotSynthesis A y)

theorem p4Q2PZ37AVK_quotPair_mk (A : Matrix ρ ι ℝ) (x y : ι → ℝ) :
    p4Q2PZ37AVK_quotPair A ((LinearMap.ker A.mulVecLin).mkQ x)
      ((LinearMap.ker A.mulVecLin).mkQ y) =
      dotProduct x ((p4Q2PZ37AVK_gram A).mulVec y) := by
  change dotProduct (A.mulVec x) (A.mulVec y)=dotProduct x ((A.transpose*A).mulVec y)
  calc
    _ = dotProduct (Matrix.vecMul x A.transpose) (A.mulVec y) := by
      rw [Matrix.vecMul_transpose]
    _ = dotProduct x (A.transpose.mulVec (A.mulVec y)) :=
      (Matrix.dotProduct_mulVec x A.transpose (A.mulVec y)).symm
    _ = _ := by rw [Matrix.mulVec_mulVec]

theorem p4Q2PZ37AVK_quotPair_symm (A : Matrix ρ ι ℝ)
    (x y : (ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) :
    p4Q2PZ37AVK_quotPair A x y=p4Q2PZ37AVK_quotPair A y x :=
  dotProduct_comm _ _

theorem p4Q2PZ37AVK_quotPair_add_right (A : Matrix ρ ι ℝ)
    (x y z : (ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) :
    p4Q2PZ37AVK_quotPair A x (y+z)=
      p4Q2PZ37AVK_quotPair A x y+p4Q2PZ37AVK_quotPair A x z := by
  unfold p4Q2PZ37AVK_quotPair
  rw [map_add,dotProduct_add]

theorem p4Q2PZ37AVK_quotPair_smul_right (A : Matrix ρ ι ℝ) (r : ℝ)
    (x y : (ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) :
    p4Q2PZ37AVK_quotPair A x (r • y)=r*p4Q2PZ37AVK_quotPair A x y := by
  unfold p4Q2PZ37AVK_quotPair
  rw [map_smul,dotProduct_smul,smul_eq_mul]

theorem p4Q2PZ37AVK_quotPair_nonneg (A : Matrix ρ ι ℝ)
    (x : (ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) :
    0 ≤ p4Q2PZ37AVK_quotPair A x x := by
  unfold p4Q2PZ37AVK_quotPair dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (p4Q2PZ37AVK_quotSynthesis A x i))

theorem p4Q2PZ37AVK_quotPair_zero_iff (A : Matrix ρ ι ℝ)
    (x : (ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) :
    p4Q2PZ37AVK_quotPair A x x=0 ↔ x=0 := by
  unfold p4Q2PZ37AVK_quotPair
  rw [dotProduct_self_eq_zero]
  constructor
  · intro h
    apply p4Q2PZ37AVK_quotSynthesis_injective A
    rw [h,map_zero]
  · intro h
    rw [h,map_zero]

/-- F, rather than an arbitrary equivalence of vector spaces, induces
the map on quotient representatives; the inverse is its transpose. -/
def p4Q2PZ37AVK_quotRecoupling [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ)
    (h : A*F=B) (hL : F.transpose*F=1) (hR : F*F.transpose=1) :
    ((κ → ℝ) ⧸ LinearMap.ker B.mulVecLin) ≃ₗ[ℝ]
      ((ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) :=
  { (LinearMap.ker B.mulVecLin).mapQ (LinearMap.ker A.mulVecLin) F.mulVecLin
      (le_of_eq (p4Q2PZ37AVK_kernel_comap A B F h)) with
    invFun := (LinearMap.ker A.mulVecLin).mapQ (LinearMap.ker B.mulVecLin) F.transpose.mulVecLin
      (le_of_eq (p4Q2PZ37AVK_kernel_comap B A F.transpose
        (p4Q2PZ37AVK_reverse_transport A B F h hR)))
    left_inv := by
      intro x
      obtain ⟨v,rfl⟩ := (LinearMap.ker B.mulVecLin).mkQ_surjective x
      change (LinearMap.ker B.mulVecLin).mkQ (F.transpose.mulVec (F.mulVec v)) =
        (LinearMap.ker B.mulVecLin).mkQ v
      rw [Matrix.mulVec_mulVec,hL,Matrix.one_mulVec]
    right_inv := by
      intro x
      obtain ⟨v,rfl⟩ := (LinearMap.ker A.mulVecLin).mkQ_surjective x
      change (LinearMap.ker A.mulVecLin).mkQ (F.mulVec (F.transpose.mulVec v)) =
        (LinearMap.ker A.mulVecLin).mkQ v
      rw [Matrix.mulVec_mulVec,hR,Matrix.one_mulVec] }

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_quotRecoupling_mk [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ)
    (h : A*F=B) (hL : F.transpose*F=1) (hR : F*F.transpose=1) (x : κ → ℝ) :
    p4Q2PZ37AVK_quotRecoupling A B F h hL hR ((LinearMap.ker B.mulVecLin).mkQ x)=
      (LinearMap.ker A.mulVecLin).mkQ (F.mulVec x) := rfl

omit [Fintype ρ] in
theorem p4Q2PZ37AVK_quotRecoupling_synthesis [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ)
    (h : A*F=B) (hL : F.transpose*F=1) (hR : F*F.transpose=1)
    (x : (κ → ℝ) ⧸ LinearMap.ker B.mulVecLin) :
    p4Q2PZ37AVK_quotSynthesis A (p4Q2PZ37AVK_quotRecoupling A B F h hL hR x)=
      p4Q2PZ37AVK_quotSynthesis B x := by
  obtain ⟨v,rfl⟩ := (LinearMap.ker B.mulVecLin).mkQ_surjective x
  change A.mulVec (F.mulVec v)=B.mulVec v
  exact p4Q2PZ37AVK_synthesis_transport A B F h v

theorem p4Q2PZ37AVK_quotRecoupling_pair [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ρ ι ℝ) (B : Matrix ρ κ ℝ) (F : Matrix ι κ ℝ)
    (h : A*F=B) (hL : F.transpose*F=1) (hR : F*F.transpose=1)
    (x y : (κ → ℝ) ⧸ LinearMap.ker B.mulVecLin) :
    p4Q2PZ37AVK_quotPair A (p4Q2PZ37AVK_quotRecoupling A B F h hL hR x)
      (p4Q2PZ37AVK_quotRecoupling A B F h hL hR y)=p4Q2PZ37AVK_quotPair B x y := by
  unfold p4Q2PZ37AVK_quotPair
  simp only [p4Q2PZ37AVK_quotRecoupling_synthesis]

/-- First isomorphism theorem identifies the quotient with its actual image. -/
def p4Q2PZ37AVK_quotRangeEquiv (A : Matrix ρ ι ℝ) :
    ((ι → ℝ) ⧸ LinearMap.ker A.mulVecLin) ≃ₗ[ℝ] LinearMap.range A.mulVecLin :=
  A.mulVecLin.quotKerEquivRange
end Quotient

section Genuine

def p4Q2PZ37AVK_outerContext (a b c d q m t s : ℕ)
    (v : Idx (VJ (a+b+c) d q t m s)) :
    (Word ((a+b+c)+(a+b+c)) → ℝ) →ₗ[ℝ] (Word (a+b+c+d+q) → ℝ) :=
  p4Q2PZ37AVJ_context a b c d q (BA (a+b+c) d q t m s v)

def p4Q2PZ37AVK_synthesis (a b c d q m t s : ℕ) {ι : Type}
    (frame : Matrix (Word ((a+b+c)+(a+b+c))) ι ℝ) :
    Matrix (Word (a+b+c+d+q)) (ι × Idx (VJ (a+b+c) d q t m s)) ℝ :=
  p4Q2PZ37AVK_familyMatrix (p4Q2PZ37AVK_outerContext a b c d q m t s) frame

theorem p4Q2PZ37AVK_synthesis_range (a b c d q m t s : ℕ) {ι : Type} [Fintype ι]
    (frame : Matrix (Word ((a+b+c)+(a+b+c))) ι ℝ) :
    LinearMap.range (p4Q2PZ37AVK_synthesis a b c d q m t s frame).mulVecLin =
      (p4Q2PZ37AVJ_generated a b c d q m t s frame).map (Flat (a+b+c+d) q).toLinearMap := by
  rw [Matrix.range_mulVecLin,p4Q2PZ37AVJ_generated,Submodule.map_span]
  apply congrArg (Submodule.span ℝ)
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩
  · rintro ⟨C,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

variable (a b c d q j k l m t s : ℕ)
local notation "p" => (a+b+c)
local notation "n" => (a+b+c+d)
local notation "L" => (p4Q2PZ37AVH_leftFrame a b c p j k l t)
local notation "M" => (p4Q2PZ37AVH_rightFrame a b c p j k l t)
local notation "F" => (p4Q2PZ37AVH_recoupling a b c p j k l t)
local notation "E" => (Idx (VJ p d q t m s))
local notation "Z" => (p4Q2PZ37AVJ_sector a b c d j k l m t s)

def p4Q2PZ37AVK_leftSynthesis := p4Q2PZ37AVK_synthesis a b c d q m t s L
def p4Q2PZ37AVK_rightSynthesis := p4Q2PZ37AVK_synthesis a b c d q m t s M
def p4Q2PZ37AVK_liftedRecoupling := p4Q2PZ37AVK_lift E F
local notation "WL" => (p4Q2PZ37AVK_leftSynthesis a b c d q j k l m t s)
local notation "WR" => (p4Q2PZ37AVK_rightSynthesis a b c d q j k l m t s)
local notation "FL" => (p4Q2PZ37AVK_liftedRecoupling a b c d q j k l m t s)

theorem p4Q2PZ37AVK_genuine_transport : WL*FL=WR :=
  p4Q2PZ37AVK_family_transport (p4Q2PZ37AVK_outerContext a b c d q m t s) L M
    (p4Q2PZ37AVH_left_right_project a b c p j k l t)
    (p4Q2PZ37AVH_right_gram a b c p j k l t)

theorem p4Q2PZ37AVK_genuine_left_inverse : (FL).transpose*FL=1 :=
  p4Q2PZ37AVK_lift_left_inverse E F (p4Q2PZ37AVH_recoupling_transpose_mul a b c p j k l t)

theorem p4Q2PZ37AVK_genuine_right_inverse : FL*(FL).transpose=1 :=
  p4Q2PZ37AVK_lift_right_inverse E F (p4Q2PZ37AVH_recoupling_mul_transpose a b c p j k l t)

theorem p4Q2PZ37AVK_left_range :
    LinearMap.range (WL).mulVecLin=(Sp n q s Z).map (Flat n q).toLinearMap := by
  unfold p4Q2PZ37AVK_leftSynthesis
  rw [p4Q2PZ37AVK_synthesis_range,p4Q2PZ37AVJ_left_complete]

theorem p4Q2PZ37AVK_right_range :
    LinearMap.range (WR).mulVecLin=(Sp n q s Z).map (Flat n q).toLinearMap := by
  unfold p4Q2PZ37AVK_rightSynthesis
  rw [p4Q2PZ37AVK_synthesis_range,p4Q2PZ37AVJ_right_complete]

theorem p4Q2PZ37AVK_genuine_gram_kernel :
    LinearMap.ker (p4Q2PZ37AVK_gram WR).mulVecLin=
      (LinearMap.ker (p4Q2PZ37AVK_gram WL).mulVecLin).map (FL).transpose.mulVecLin :=
  p4Q2PZ37AVK_gram_kernel_image WL WR FL
    (p4Q2PZ37AVK_genuine_transport a b c d q j k l m t s)
    (p4Q2PZ37AVK_genuine_left_inverse a b c d q j k l m t s)
    (p4Q2PZ37AVK_genuine_right_inverse a b c d q j k l m t s)

def p4Q2PZ37AVK_genuine_quotient :=
  p4Q2PZ37AVK_quotRecoupling WL WR FL
    (p4Q2PZ37AVK_genuine_transport a b c d q j k l m t s)
    (p4Q2PZ37AVK_genuine_left_inverse a b c d q j k l m t s)
    (p4Q2PZ37AVK_genuine_right_inverse a b c d q j k l m t s)

theorem p4Q2PZ37AVK_genuine_pair
    (x y : _ ⧸ LinearMap.ker (WR).mulVecLin) :
    p4Q2PZ37AVK_quotPair WL
      (p4Q2PZ37AVK_genuine_quotient a b c d q j k l m t s x)
      (p4Q2PZ37AVK_genuine_quotient a b c d q j k l m t s y)=
      p4Q2PZ37AVK_quotPair WR x y :=
  p4Q2PZ37AVK_quotRecoupling_pair WL WR FL
    (p4Q2PZ37AVK_genuine_transport a b c d q j k l m t s)
    (p4Q2PZ37AVK_genuine_left_inverse a b c d q j k l m t s)
    (p4Q2PZ37AVK_genuine_right_inverse a b c d q j k l m t s)
    x y
end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_lift_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_lift_left_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_lift_right_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_familyMatrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_family_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_gram_psd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_gram_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_gram_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_synthesis_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_gram_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_reverse_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_kernel_comap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_kernel_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_gram_kernel_image
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_range_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_rank_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotSynthesis_mk
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotSynthesis_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotPair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotPair_mk
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotPair_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotPair_add_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotPair_smul_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotPair_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotPair_zero_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotRecoupling
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotRecoupling_mk
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotRecoupling_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotRecoupling_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_quotRangeEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_outerContext
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_synthesis_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_leftSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_rightSynthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_liftedRecoupling
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_genuine_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_genuine_left_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_genuine_right_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_left_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_right_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_genuine_gram_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_genuine_quotient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVK_genuine_pair
