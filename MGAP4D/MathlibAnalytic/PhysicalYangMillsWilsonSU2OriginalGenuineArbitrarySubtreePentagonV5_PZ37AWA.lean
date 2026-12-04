import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineDisjointRecouplingInterchangeV5_PZ37AVZ
import Mathlib.Tactic

/-! Arbitrary subtree Haar pentagon on a common genuine word carrier.
All five resolutions retain the actual internal labels and multiplicities.
Common exterior families are evaluated through the AVX typed contexts,
and quotient maps retain their actual synthesis kernels. Equality of all
global overlap edges with individual lifted local rotations is separate. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "FT" => p4Q2PZ37AVW_Tree
local notation "Deg" => p4Q2PZ37AVW_degree
local notation "Inp" => p4Q2PZ37AVW_input
local notation "Rsl" => p4Q2PZ37AVW_resolution
local notation "K" => p4Q2PZ37AVB_kron
local notation "Ten" => p4Q2PZ37AVI_tensor
local notation "All" => p4Q2PZ37AVI_allCuts
local notation "Root" => p4Q2PZ37AVI_fixedCut
local notation "AL" => p4Q2PZ37AVI_assocLeft
local notation "AR" => p4Q2PZ37AVI_assocRight
local notation "Haar" => p4Q2PZ37AVI_haar
local notation "Res" => p4Q2PZ37AVI_Resolution
local notation "UF" => p4Q2PZ37AVI_frame
local notation "O" => p4Q2PZ37AVH_overlap
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "JH" => p4Q2PZ37AVH_project
local notation "Gen" => p4Q2PZ37AVY_generated
local notation "Cut" => p4Q2PZ37AVY_cut
local notation "Ctx" => p4Q2PZ37AVX_Context
local notation "FM" => p4Q2PZ37AVK_familyMatrix
local notation "Lift" => p4Q2PZ37AVK_lift
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
attribute [local instance 10] Classical.decEq
private abbrev AwaMat (n q : ℕ) := Matrix (Word n) (Word q) ℝ

def p4Q2PZ37AWA_leftTree (L M R Z : FT) : FT := .node (.node (.node L M) R) Z

def p4Q2PZ37AWA_pair (L M : FT) := All (Ten (Rsl L) (Rsl M))

def p4Q2PZ37AWA_tripleL (L M R : FT) := All (Ten (p4Q2PZ37AWA_pair L M) (Rsl R))

def p4Q2PZ37AWA_tripleR (L M R : FT) := All (Ten (Rsl L) (p4Q2PZ37AWA_pair M R))

section Five
variable (L M R Z : FT)
local notation "a" => (Deg L)
local notation "b" => (Deg M)
local notation "c" => (Deg R)
local notation "d" => (Deg Z)
local notation "A" => (Inp L)
local notation "B" => (Inp M)
local notation "C" => (Inp R)
local notation "D" => (Inp Z)
local notation "AB" => (K a b A B)
local notation "CD" => (K c d C D)
def p4Q2PZ37AWA_tree1 (s : ℕ) := Root (Ten (p4Q2PZ37AWA_tripleL L M R) (Rsl Z)) s

def p4Q2PZ37AWA_tree2 (s : ℕ) := Root (AL (a+b) c d AB C D
  (Ten (p4Q2PZ37AWA_pair L M) (p4Q2PZ37AWA_pair R Z))) s

def p4Q2PZ37AWA_tree3 (s : ℕ) := Root (AL (a+b) c d AB C D
  (AL a b (c+d) A B CD (Ten (Rsl L) (p4Q2PZ37AWA_tripleR M R Z)))) s

def p4Q2PZ37AWA_tree4 (s : ℕ) := Root (AL (a+b) c d AB C D
  (AL a b (c+d) A B CD (Ten (Rsl L)
    (AR b c d B C D (p4Q2PZ37AWA_tripleL M R Z))))) s

def p4Q2PZ37AWA_tree5 (s : ℕ) := Root (Ten
  (AL a b c A B C (p4Q2PZ37AWA_tripleR L M R)) (Rsl Z)) s

def p4Q2PZ37AWA_total (s : ℕ) : AwaMat (a+b+c+d) (a+b+c+d) :=
  p4Q2PZ37AVI_cut (a+b+c+d) (K (a+b+c) d (K (a+b) c AB C) D) s

def p4Q2PZ37AWA_vertex1 (q s : ℕ) := Haar (p4Q2PZ37AWA_tree1 L M R Z s) q s

def p4Q2PZ37AWA_vertex2 (q s : ℕ) := Haar (p4Q2PZ37AWA_tree2 L M R Z s) q s

def p4Q2PZ37AWA_vertex3 (q s : ℕ) := Haar (p4Q2PZ37AWA_tree3 L M R Z s) q s

def p4Q2PZ37AWA_vertex4 (q s : ℕ) := Haar (p4Q2PZ37AWA_tree4 L M R Z s) q s

def p4Q2PZ37AWA_vertex5 (q s : ℕ) := Haar (p4Q2PZ37AWA_tree5 L M R Z s) q s

theorem p4Q2PZ37AWA_total_eq_cut (s : ℕ) :
    p4Q2PZ37AWA_total L M R Z s = Cut (p4Q2PZ37AWA_leftTree L M R Z) s := by
  rfl

end Five

def p4Q2PZ37AWA_edge {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : AwaMat n n} (X : Res n ι A) (Y : Res n κ A) :=
  O (UF X) (UF Y)

local notation "Edge" => p4Q2PZ37AWA_edge

theorem p4Q2PZ37AWA_edge_isometry {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : AwaMat n n} (X : Res n ι A) (Y : Res n κ A) :
    (Edge X Y).transpose * Edge X Y = 1 := by
  exact p4Q2PZ37AVH_overlap_transpose_mul (UF X) (UF Y)
    ((p4Q2PZ37AVI_frame_project X).trans (p4Q2PZ37AVI_frame_project Y).symm)
    (p4Q2PZ37AVI_frame_gram Y)

theorem p4Q2PZ37AWA_edge_coisometry {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : AwaMat n n} (X : Res n ι A) (Y : Res n κ A) :
    Edge X Y * (Edge X Y).transpose = 1 := by
  exact p4Q2PZ37AVH_overlap_mul_transpose (UF X) (UF Y)
    (p4Q2PZ37AVI_frame_gram X)
    ((p4Q2PZ37AVI_frame_project X).trans (p4Q2PZ37AVI_frame_project Y).symm)

theorem p4Q2PZ37AWA_edge_reconstruct {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : AwaMat n n} (X : Res n ι A) (Y : Res n κ A) :
    UF X * Edge X Y = UF Y := by
  exact p4Q2PZ37AVH_overlap_reconstruct (UF X) (UF Y)
    ((p4Q2PZ37AVI_frame_project X).trans (p4Q2PZ37AVI_frame_project Y).symm)
    (p4Q2PZ37AVI_frame_gram Y)

theorem p4Q2PZ37AWA_edge_comp {n : ℕ} {ι κ μ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : AwaMat n n} (X : Res n ι A) (Y : Res n κ A) (Z : Res n μ A) :
    Edge X Y * Edge Y Z = Edge X Z := by
  exact p4Q2PZ37AVI_overlap_comp (UF X) (UF Y) (UF Z)
    ((p4Q2PZ37AVI_frame_project Y).trans (p4Q2PZ37AVI_frame_project Z).symm)
    (p4Q2PZ37AVI_frame_gram Z)

theorem p4Q2PZ37AWA_edge_pentagon {n : ℕ} {I1 I2 I3 I4 I5 : Type}
    [Fintype I1] [DecidableEq I1] [Fintype I2] [DecidableEq I2]
    [Fintype I3] [DecidableEq I3] [Fintype I4] [DecidableEq I4]
    [Fintype I5] [DecidableEq I5] {A : AwaMat n n}
    (X1 : Res n I1 A) (X2 : Res n I2 A) (X3 : Res n I3 A)
    (X4 : Res n I4 A) (X5 : Res n I5 A) :
    Edge X1 X2 * Edge X2 X3 = Edge X1 X5 * Edge X5 X4 * Edge X4 X3 := by
  rw [p4Q2PZ37AWA_edge_comp,p4Q2PZ37AWA_edge_comp,p4Q2PZ37AWA_edge_comp]


theorem p4Q2PZ37AWA_family_transport {n N : ℕ} {ι κ η : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] {A : AwaMat n n}
    (T : η → (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (X : Res n ι A) (Y : Res n κ A) :
    FM T (UF X) * Lift η (Edge X Y) = FM T (UF Y) := by
  exact p4Q2PZ37AVK_family_transport T (UF X) (UF Y)
    ((p4Q2PZ37AVI_frame_project X).trans (p4Q2PZ37AVI_frame_project Y).symm)
    (p4Q2PZ37AVI_frame_gram Y)

def p4Q2PZ37AWA_familyQuot {n N : ℕ} {ι κ η : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] {A : AwaMat n n}
    (T : η → (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (X : Res n ι A) (Y : Res n κ A) :=
  p4Q2PZ37AVK_quotRecoupling (FM T (UF X)) (FM T (UF Y)) (Lift η (Edge X Y))
    (p4Q2PZ37AWA_family_transport T X Y)
    (p4Q2PZ37AVK_lift_left_inverse η _ (p4Q2PZ37AWA_edge_isometry X Y))
    (p4Q2PZ37AVK_lift_right_inverse η _ (p4Q2PZ37AWA_edge_coisometry X Y))

local notation "FQ" => p4Q2PZ37AWA_familyQuot

theorem p4Q2PZ37AWA_family_quot_synthesis {n N : ℕ} {ι κ η : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] {A : AwaMat n n}
    (T : η → (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (X : Res n ι A) (Y : Res n κ A) (x : _) :
    QS (FM T (UF X)) (FQ T X Y x) = QS (FM T (UF Y)) x := by
  exact p4Q2PZ37AVK_quotRecoupling_synthesis (FM T (UF X)) (FM T (UF Y))
    (Lift η (Edge X Y)) _ _ _ x

theorem p4Q2PZ37AWA_family_quot_pair {n N : ℕ} {ι κ η : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] {A : AwaMat n n}
    (T : η → (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (X : Res n ι A) (Y : Res n κ A) (x y : _) :
    p4Q2PZ37AVK_quotPair (FM T (UF X)) (FQ T X Y x) (FQ T X Y y) =
      p4Q2PZ37AVK_quotPair (FM T (UF Y)) x y := by
  unfold p4Q2PZ37AVK_quotPair
  rw [p4Q2PZ37AWA_family_quot_synthesis,p4Q2PZ37AWA_family_quot_synthesis]

theorem p4Q2PZ37AWA_family_pentagon {n N : ℕ} {I1 I2 I3 I4 I5 η : Type}
    [Fintype I1] [DecidableEq I1] [Fintype I2] [DecidableEq I2]
    [Fintype I3] [DecidableEq I3] [Fintype I4] [DecidableEq I4]
    [Fintype I5] [DecidableEq I5] [Fintype η] [DecidableEq η] {A : AwaMat n n}
    (T : η → (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (X1 : Res n I1 A) (X2 : Res n I2 A) (X3 : Res n I3 A)
    (X4 : Res n I4 A) (X5 : Res n I5 A) (x : _) :
    FQ T X1 X2 (FQ T X2 X3 x) =
      FQ T X1 X5 (FQ T X5 X4 (FQ T X4 X3 x)) := by
  apply p4Q2PZ37AVK_quotSynthesis_injective (FM T (UF X1))
  simp only [p4Q2PZ37AWA_family_quot_synthesis]

theorem p4Q2PZ37AWA_family_pentagon_equiv {n N : ℕ} {I1 I2 I3 I4 I5 η : Type}
    [Fintype I1] [DecidableEq I1] [Fintype I2] [DecidableEq I2]
    [Fintype I3] [DecidableEq I3] [Fintype I4] [DecidableEq I4]
    [Fintype I5] [DecidableEq I5] [Fintype η] [DecidableEq η] {A : AwaMat n n}
    (T : η → (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (X1 : Res n I1 A) (X2 : Res n I2 A) (X3 : Res n I3 A)
    (X4 : Res n I4 A) (X5 : Res n I5 A) :
    LinearEquiv.trans (FQ T X2 X3) (FQ T X1 X2) =
      LinearEquiv.trans (LinearEquiv.trans (FQ T X4 X3) (FQ T X5 X4)) (FQ T X1 X5) := by
  apply LinearEquiv.ext
  intro x
  exact p4Q2PZ37AWA_family_pentagon T X1 X2 X3 X4 X5 x


section Sector
theorem p4Q2PZ37AWA_vertex_exhaustion (t : FT) (q s : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : Res (Deg t) ι (Cut t s)) (B : AwaMat (Deg t) q) :
    B ∈ Gen t q s ↔ ∃ c, (UF (Haar X q s)).mulVec c = Flat (Deg t) q B := by
  let U := UF (Haar X q s)
  have hp : U*U.transpose = JH (Deg t) q s (Cut t s) := p4Q2PZ37AVI_frame_project _
  have hg : U.transpose*U = 1 := p4Q2PZ37AVI_frame_gram _
  rw [p4Q2PZ37AVY_haar_fixed_iff]
  change _ ↔ ∃ c, U.mulVec c = Flat (Deg t) q B
  constructor
  · intro hx
    refine ⟨U.transpose.mulVec (Flat (Deg t) q B),?_⟩
    rw [Matrix.mulVec_mulVec,hp,hx]
  · rintro ⟨c,hc⟩
    rw [← hc]
    calc
      (JH (Deg t) q s (Cut t s)).mulVec (U.mulVec c) =
          (U*U.transpose).mulVec (U.mulVec c) :=
        congrArg (fun M : AwaMat (Deg t+q) (Deg t+q) =>
          M.mulVec (U.mulVec c)) hp.symm
      _ = U.mulVec c := by
        rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hg,Matrix.mul_one]

end Sector

section Genuine
theorem p4Q2PZ37AWA_genuine_pentagon (L M R Z : FT) (q s : ℕ) :
    let X1 := p4Q2PZ37AWA_vertex1 L M R Z q s
    let X2 := p4Q2PZ37AWA_vertex2 L M R Z q s
    let X3 := p4Q2PZ37AWA_vertex3 L M R Z q s
    let X4 := p4Q2PZ37AWA_vertex4 L M R Z q s
    let X5 := p4Q2PZ37AWA_vertex5 L M R Z q s
    Edge X1 X2 * Edge X2 X3 = Edge X1 X5 * Edge X5 X4 * Edge X4 X3 := by
  dsimp only
  exact p4Q2PZ37AWA_edge_pentagon _ _ _ _ _

theorem p4Q2PZ37AWA_genuine_edge12_root (L M R Z : FT) (q s : ℕ) :
    Edge (p4Q2PZ37AWA_vertex1 L M R Z q s) (p4Q2PZ37AWA_vertex2 L M R Z q s) =
      p4Q2PZ37AVW_rotation (.node L M) R Z q s := by
  rfl

theorem p4Q2PZ37AWA_vertex1_exhaustion (L M R Z : FT) (q s : ℕ)
    (B : AwaMat (Deg L+Deg M+Deg R+Deg Z) q) :
    B ∈ Gen (p4Q2PZ37AWA_leftTree L M R Z) q s ↔
      ∃ c, (UF (p4Q2PZ37AWA_vertex1 L M R Z q s)).mulVec c =
        Flat (Deg L+Deg M+Deg R+Deg Z) q B := by
  exact p4Q2PZ37AWA_vertex_exhaustion (p4Q2PZ37AWA_leftTree L M R Z) q s
    (p4Q2PZ37AWA_tree1 L M R Z s) B

theorem p4Q2PZ37AWA_vertex2_exhaustion (L M R Z : FT) (q s : ℕ)
    (B : AwaMat (Deg L+Deg M+Deg R+Deg Z) q) :
    B ∈ Gen (p4Q2PZ37AWA_leftTree L M R Z) q s ↔
      ∃ c, (UF (p4Q2PZ37AWA_vertex2 L M R Z q s)).mulVec c =
        Flat (Deg L+Deg M+Deg R+Deg Z) q B := by
  exact p4Q2PZ37AWA_vertex_exhaustion (p4Q2PZ37AWA_leftTree L M R Z) q s
    (p4Q2PZ37AWA_tree2 L M R Z s) B

theorem p4Q2PZ37AWA_vertex3_exhaustion (L M R Z : FT) (q s : ℕ)
    (B : AwaMat (Deg L+Deg M+Deg R+Deg Z) q) :
    B ∈ Gen (p4Q2PZ37AWA_leftTree L M R Z) q s ↔
      ∃ c, (UF (p4Q2PZ37AWA_vertex3 L M R Z q s)).mulVec c =
        Flat (Deg L+Deg M+Deg R+Deg Z) q B := by
  exact p4Q2PZ37AWA_vertex_exhaustion (p4Q2PZ37AWA_leftTree L M R Z) q s
    (p4Q2PZ37AWA_tree3 L M R Z s) B

theorem p4Q2PZ37AWA_vertex4_exhaustion (L M R Z : FT) (q s : ℕ)
    (B : AwaMat (Deg L+Deg M+Deg R+Deg Z) q) :
    B ∈ Gen (p4Q2PZ37AWA_leftTree L M R Z) q s ↔
      ∃ c, (UF (p4Q2PZ37AWA_vertex4 L M R Z q s)).mulVec c =
        Flat (Deg L+Deg M+Deg R+Deg Z) q B := by
  exact p4Q2PZ37AWA_vertex_exhaustion (p4Q2PZ37AWA_leftTree L M R Z) q s
    (p4Q2PZ37AWA_tree4 L M R Z s) B

theorem p4Q2PZ37AWA_vertex5_exhaustion (L M R Z : FT) (q s : ℕ)
    (B : AwaMat (Deg L+Deg M+Deg R+Deg Z) q) :
    B ∈ Gen (p4Q2PZ37AWA_leftTree L M R Z) q s ↔
      ∃ c, (UF (p4Q2PZ37AWA_vertex5 L M R Z q s)).mulVec c =
        Flat (Deg L+Deg M+Deg R+Deg Z) q B := by
  exact p4Q2PZ37AWA_vertex_exhaustion (p4Q2PZ37AWA_leftTree L M R Z) q s
    (p4Q2PZ37AWA_tree5 L M R Z s) B

theorem p4Q2PZ37AWA_genuine_context_pentagon (L M R Z : FT) (q s n p : ℕ) {η : Type}
    [Fintype η] [DecidableEq η]
    (C : η → Ctx (Deg L+Deg M+Deg R+Deg Z) q n p) :
    let T := fun e : η => p4Q2PZ37AVX_flatMap (C e)
    let X1 := p4Q2PZ37AWA_vertex1 L M R Z q s
    let X2 := p4Q2PZ37AWA_vertex2 L M R Z q s
    let X3 := p4Q2PZ37AWA_vertex3 L M R Z q s
    let X4 := p4Q2PZ37AWA_vertex4 L M R Z q s
    let X5 := p4Q2PZ37AWA_vertex5 L M R Z q s
    LinearEquiv.trans (FQ T X2 X3) (FQ T X1 X2) =
      LinearEquiv.trans (LinearEquiv.trans (FQ T X4 X3) (FQ T X5 X4)) (FQ T X1 X5) := by
  dsimp only
  exact p4Q2PZ37AWA_family_pentagon_equiv _ _ _ _ _ _

end Genuine

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_leftTree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_tripleL
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_tripleR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_tree1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_tree2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_tree3
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_tree4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_tree5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex3
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex4
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex5
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_total_eq_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_edge_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_edge_coisometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_edge_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_edge_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_edge_pentagon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_family_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_familyQuot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_family_quot_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_family_quot_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_family_pentagon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_family_pentagon_equiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex_exhaustion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_genuine_pentagon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_genuine_edge12_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex1_exhaustion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex2_exhaustion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex3_exhaustion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex4_exhaustion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_vertex5_exhaustion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWA_genuine_context_pentagon
