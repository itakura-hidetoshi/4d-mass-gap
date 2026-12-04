import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineGlobalSectorExhaustionV5_PZ37AVY
import Mathlib.Tactic

/-! Disjoint recoupling on the genuine rectangular coefficient carriers.
The two AVW root rotations act on separate tensor factors. The product
frame is on concatenated original words, and the two-hole sewing map is
linear on that carrier. Quotients retain the exact synthesis kernel.
This does not identify arbitrary global overlap edges with product edges. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4000
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "S" => p4Q2PZ37AVB_append
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "RK" => p4Q2PZ37AVE_rectKron
local notation "CM" => p4Q2PZ37AVJ_contextMatrix
local notation "UF" => p4Q2PZ37AVI_frame
local notation "FT" => p4Q2PZ37AVW_Tree
local notation "Deg" => p4Q2PZ37AVW_degree
local notation "Ix" => p4Q2PZ37AVW_Index
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "LH" => p4Q2PZ37AVW_leftHaar
local notation "RH" => p4Q2PZ37AVW_rightHaar
local notation "Rot" => p4Q2PZ37AVW_rotation
local notation "QS" => p4Q2PZ37AVK_quotSynthesis
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
attribute [local instance 10] Classical.decEq
private abbrev AvzMat (a b : ℕ) := Matrix (Word a) (Word b) ℝ

def p4Q2PZ37AVZ_leftEdge {ι κ : Type} (F : Matrix ι κ ℝ) (η : Type) [DecidableEq η] :
    Matrix (ι × η) (κ × η) ℝ :=
  F ⊗ₖ (1 : Matrix η η ℝ)

def p4Q2PZ37AVZ_rightEdge {η θ : Type} (ι : Type) [DecidableEq ι] (G : Matrix η θ ℝ) :
    Matrix (ι × η) (ι × θ) ℝ :=
  (1 : Matrix ι ι ℝ) ⊗ₖ G

local notation "LE" => p4Q2PZ37AVZ_leftEdge
local notation "RE" => p4Q2PZ37AVZ_rightEdge

theorem p4Q2PZ37AVZ_interchange {ι κ η θ : Type} [Fintype ι] [Fintype κ] [Fintype η] [Fintype θ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq η] [DecidableEq θ]
    (F : Matrix ι κ ℝ) (G : Matrix η θ ℝ) :
    LE F η * RE κ G = RE ι G * LE F θ := by
  unfold p4Q2PZ37AVZ_leftEdge p4Q2PZ37AVZ_rightEdge
  simp only [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

theorem p4Q2PZ37AVZ_product_isometry {ι κ η θ : Type} [Fintype ι] [Fintype η]
    [DecidableEq κ] [DecidableEq θ] (F : Matrix ι κ ℝ) (G : Matrix η θ ℝ)
    (hF : F.transpose*F=1) (hG : G.transpose*G=1) :
    (F ⊗ₖ G).transpose*(F ⊗ₖ G)=1 := by
  rw [← Matrix.kroneckerMap_transpose,← Matrix.mul_kronecker_mul,hF,hG,Matrix.one_kronecker_one]

theorem p4Q2PZ37AVZ_product_coisometry {ι κ η θ : Type} [Fintype κ] [Fintype θ]
    [DecidableEq ι] [DecidableEq η] (F : Matrix ι κ ℝ) (G : Matrix η θ ℝ)
    (hF : F*F.transpose=1) (hG : G*G.transpose=1) :
    (F ⊗ₖ G)*(F ⊗ₖ G).transpose=1 := by
  rw [← Matrix.kroneckerMap_transpose,← Matrix.mul_kronecker_mul,hF,hG,Matrix.one_kronecker_one]

theorem p4Q2PZ37AVZ_right_isometry {η θ : Type} [Fintype η] [DecidableEq θ] (ι : Type)
    [Fintype ι] [DecidableEq ι] (G : Matrix η θ ℝ) (hG : G.transpose*G=1) :
    (RE ι G).transpose*RE ι G=1 := by
  exact p4Q2PZ37AVZ_product_isometry (1 : Matrix ι ι ℝ) G
    (by rw [Matrix.transpose_one,Matrix.one_mul]) hG

theorem p4Q2PZ37AVZ_right_coisometry {η θ : Type} [Fintype θ] [DecidableEq η] (ι : Type)
    [Fintype ι] [DecidableEq ι] (G : Matrix η θ ℝ) (hG : G*G.transpose=1) :
    RE ι G*(RE ι G).transpose=1 := by
  exact p4Q2PZ37AVZ_product_coisometry (1 : Matrix ι ι ℝ) G
    (by rw [Matrix.transpose_one,Matrix.one_mul]) hG

def p4Q2PZ37AVZ_pairFrame (a b : ℕ) {ι η : Type}
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ) :
    Matrix (Word (a+b)) (ι × η) ℝ :=
  (U ⊗ₖ V).submatrix (S a b).symm id

local notation "PF" => p4Q2PZ37AVZ_pairFrame

theorem p4Q2PZ37AVZ_pair_apply (a b : ℕ) {ι η : Type}
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ)
    (x : Word a) (y : Word b) (i : ι) (j : η) :
    PF a b U V (S a b (x,y)) (i,j) = U x i * V y j := by
  change (U ⊗ₖ V) ((S a b).symm (S a b (x,y))) (i,j) = _
  rw [Equiv.symm_apply_apply,Matrix.kronecker_apply]

theorem p4Q2PZ37AVZ_pair_mul (a b : ℕ) {ι κ η θ : Type} [Fintype ι] [Fintype η]
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ)
    (F : Matrix ι κ ℝ) (G : Matrix η θ ℝ) :
    PF a b U V * (F ⊗ₖ G) = PF a b (U*F) (V*G) := by
  ext w z
  change ((U ⊗ₖ V)*(F ⊗ₖ G)) ((S a b).symm w) z =
    ((U*F) ⊗ₖ (V*G)) ((S a b).symm w) z
  rw [Matrix.mul_kronecker_mul]

theorem p4Q2PZ37AVZ_pair_left (a b : ℕ) {ι κ η : Type} [Fintype ι] [Fintype η] [DecidableEq η]
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ) (F : Matrix ι κ ℝ) :
    PF a b U V * LE F η = PF a b (U*F) V := by
  unfold p4Q2PZ37AVZ_leftEdge
  rw [p4Q2PZ37AVZ_pair_mul,Matrix.mul_one]

theorem p4Q2PZ37AVZ_pair_right (a b : ℕ) {ι η θ : Type} [Fintype ι] [DecidableEq ι] [Fintype η]
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ) (G : Matrix η θ ℝ) :
    PF a b U V * RE ι G = PF a b U (V*G) := by
  unfold p4Q2PZ37AVZ_rightEdge
  rw [p4Q2PZ37AVZ_pair_mul,Matrix.mul_one]

def p4Q2PZ37AVZ_sewLinear (a b q r v : ℕ) (B : AvzMat (q+r) v) :
    (Word ((a+q)+(b+r)) → ℝ) →ₗ[ℝ] (Word (a+b+v) → ℝ) where
  toFun x w :=
    let ij := (S (a+b) v).symm w
    let uv := (S a b).symm ij.1
    ∑ k : Word (q+r),
      let kl := (S q r).symm k
      x (S (a+q) (b+r) (S a q (uv.1,kl.1), S b r (uv.2,kl.2))) * B k ij.2
  map_add' := by
    intro x y
    funext w
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext w
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

theorem p4Q2PZ37AVZ_flat_append (a q : ℕ) (A : AvzMat a q) (i : Word a) (j : Word q) :
    Flat a q A (S a q (i,j)) = A i j := by
  change A ((S a q).symm (S a q (i,j))).1 ((S a q).symm (S a q (i,j))).2 = A i j
  rw [Equiv.symm_apply_apply]

theorem p4Q2PZ37AVZ_sew_column (a b q r v : ℕ) {ι η : Type}
    (U : Matrix (Word (a+q)) ι ℝ) (V : Matrix (Word (b+r)) η ℝ)
    (B : AvzMat (q+r) v) (i : ι) (j : η) :
    p4Q2PZ37AVZ_sewLinear a b q r v B (fun w => PF (a+q) (b+r) U V w (i,j)) =
      Flat (a+b) v (RK a q b r ((Flat a q).symm (fun w => U w i))
        ((Flat b r).symm (fun w => V w j)) * B) := by
  funext w
  obtain ⟨⟨z,t⟩,rfl⟩ := (S (a+b) v).surjective w
  obtain ⟨⟨x,y⟩,rfl⟩ := (S a b).surjective z
  rw [p4Q2PZ37AVZ_flat_append]
  change (let ij := (S (a+b) v).symm (S (a+b) v (S a b (x,y),t))
          let uv := (S a b).symm ij.1
          ∑ k : Word (q+r),
            let kl := (S q r).symm k
            PF (a+q) (b+r) U V
              (S (a+q) (b+r) (S a q (uv.1,kl.1), S b r (uv.2,kl.2))) (i,j) * B k ij.2) = _
  simp only [Equiv.symm_apply_apply]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [p4Q2PZ37AVZ_pair_apply]
  change _ = (((Flat a q).symm (fun w => U w i)) ⊗ₖ
    ((Flat b r).symm (fun w => V w j)))
      ((S a b).symm (S a b (x,y))) ((S q r).symm k) * B k t
  have hU : (Flat a q).symm (fun w => U w i) x ((S q r).symm k).1 =
      U (S a q (x,((S q r).symm k).1)) i := by
    calc
      _ = Flat a q ((Flat a q).symm (fun w => U w i))
          (S a q (x,((S q r).symm k).1)) :=
        (p4Q2PZ37AVZ_flat_append a q _ x ((S q r).symm k).1).symm
      _ = _ := by rw [LinearEquiv.apply_symm_apply]
  have hV : (Flat b r).symm (fun w => V w j) y ((S q r).symm k).2 =
      V (S b r (y,((S q r).symm k).2)) j := by
    calc
      _ = Flat b r ((Flat b r).symm (fun w => V w j))
          (S b r (y,((S q r).symm k).2)) :=
        (p4Q2PZ37AVZ_flat_append b r _ y ((S q r).symm k).2).symm
      _ = _ := by rw [LinearEquiv.apply_symm_apply]
  rw [Equiv.symm_apply_apply,Matrix.kroneckerMap_apply]
  rw [hU,hV]

theorem p4Q2PZ37AVZ_context_transport {n N : ℕ} {ι κ : Type} [Fintype ι]
    (T : (Word n → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (U : Matrix (Word n) ι ℝ) (V : Matrix (Word n) κ ℝ)
    (F : Matrix ι κ ℝ) (h : U*F=V) :
    CM T U * F = CM T V := by
  ext w j
  have hc : (fun x => V x j) = ∑ i : ι, F i j • (fun x => U x i) := by
    funext x
    have he := congrArg (fun A : Matrix (Word n) κ ℝ => A x j) h
    simpa only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using he.symm
  change (∑ i : ι,T (fun x => U x i) w * F i j) = T (fun x => V x j) w
  rw [hc,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]

def p4Q2PZ37AVZ_synthesis (a b N : ℕ) {ι η : Type}
    (T : (Word (a+b) → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ) :
    Matrix (Word N) (ι × η) ℝ :=
  CM T (PF a b U V)

local notation "Syn" => p4Q2PZ37AVZ_synthesis

theorem p4Q2PZ37AVZ_synthesis_left (a b N : ℕ) {ι κ η : Type} [Fintype ι] [Fintype η] [DecidableEq η]
    (T : (Word (a+b) → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ) (F : Matrix ι κ ℝ) :
    Syn a b N T U V * LE F η = Syn a b N T (U*F) V := by
  exact p4Q2PZ37AVZ_context_transport T _ _ _
    (p4Q2PZ37AVZ_pair_left a b U V F)

theorem p4Q2PZ37AVZ_synthesis_right (a b N : ℕ) {ι η θ : Type} [Fintype ι] [DecidableEq ι] [Fintype η]
    (T : (Word (a+b) → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ) (G : Matrix η θ ℝ) :
    Syn a b N T U V * RE ι G = Syn a b N T U (V*G) := by
  exact p4Q2PZ37AVZ_context_transport T _ _ _
    (p4Q2PZ37AVZ_pair_right a b U V G)

def p4Q2PZ37AVZ_leftQuot (a b N : ℕ) {ι κ η : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (T : (Word (a+b) → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ) (F : Matrix ι κ ℝ)
    (hL : F.transpose*F=1) (hR : F*F.transpose=1) :=
  p4Q2PZ37AVK_quotRecoupling (Syn a b N T U V) (Syn a b N T (U*F) V)
    (LE F η) (p4Q2PZ37AVZ_synthesis_left a b N T U V F)
    (p4Q2PZ37AVK_lift_left_inverse η F hL) (p4Q2PZ37AVK_lift_right_inverse η F hR)

def p4Q2PZ37AVZ_rightQuot (a b N : ℕ) {ι η θ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η] [Fintype θ] [DecidableEq θ]
    (T : (Word (a+b) → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ) (G : Matrix η θ ℝ)
    (hL : G.transpose*G=1) (hR : G*G.transpose=1) :=
  p4Q2PZ37AVK_quotRecoupling (Syn a b N T U V) (Syn a b N T U (V*G))
    (RE ι G) (p4Q2PZ37AVZ_synthesis_right a b N T U V G)
    (p4Q2PZ37AVZ_right_isometry ι G hL) (p4Q2PZ37AVZ_right_coisometry ι G hR)

theorem p4Q2PZ37AVZ_quotient_interchange (a b N : ℕ) {ι κ η θ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] [Fintype θ] [DecidableEq θ]
    (T : (Word (a+b) → ℝ) →ₗ[ℝ] (Word N → ℝ))
    (U : Matrix (Word a) ι ℝ) (V : Matrix (Word b) η ℝ)
    (F : Matrix ι κ ℝ) (G : Matrix η θ ℝ)
    (hFL : F.transpose*F=1) (hFR : F*F.transpose=1)
    (hGL : G.transpose*G=1) (hGR : G*G.transpose=1)
    (x : ((κ × θ → ℝ) ⧸ LinearMap.ker (Syn a b N T (U*F) (V*G)).mulVecLin)) :
    p4Q2PZ37AVZ_leftQuot a b N T U V F hFL hFR
      (p4Q2PZ37AVZ_rightQuot a b N T (U*F) V G hGL hGR x) =
    p4Q2PZ37AVZ_rightQuot a b N T U V G hGL hGR
      (p4Q2PZ37AVZ_leftQuot a b N T U (V*G) F hFL hFR x) := by
  apply p4Q2PZ37AVK_quotSynthesis_injective (Syn a b N T U V)
  unfold p4Q2PZ37AVZ_leftQuot p4Q2PZ37AVZ_rightQuot
  simp only [p4Q2PZ37AVK_quotRecoupling_synthesis]

abbrev p4Q2PZ37AVZ_LeftIndex (L M R : FT) (q s : ℕ) :=
  Sigma (fun i : ((Ix L × Ix M) × Fin (Deg L+Deg M+1)) × Ix R =>
    Idx (p4Q2PZ37AVI_Resolution.F (LH L M R q s) i))

abbrev p4Q2PZ37AVZ_RightIndex (L M R : FT) (q s : ℕ) :=
  Sigma (fun i : Ix L × ((Ix M × Ix R) × Fin (Deg M+Deg R+1)) =>
    Idx (p4Q2PZ37AVI_Resolution.F (RH L M R q s) i))

local notation "LI" => p4Q2PZ37AVZ_LeftIndex
local notation "RI" => p4Q2PZ37AVZ_RightIndex

theorem p4Q2PZ37AVZ_genuine_interchange (L M R A B C : FT) (q s r t : ℕ) :
    LE (Rot L M R q s) (LI A B C r t) * RE (RI L M R q s) (Rot A B C r t) =
      RE (LI L M R q s) (Rot A B C r t) * LE (Rot L M R q s) (RI A B C r t) := by
  exact p4Q2PZ37AVZ_interchange (Rot L M R q s) (Rot A B C r t)

theorem p4Q2PZ37AVZ_genuine_synthesis_square (L M R A B C : FT) (q s r t N : ℕ)
    (T : (Word ((Deg L+Deg M+Deg R+q)+(Deg A+Deg B+Deg C+r)) → ℝ) →ₗ[ℝ] (Word N → ℝ)) :
    let a := Deg L+Deg M+Deg R+q
    let b := Deg A+Deg B+Deg C+r
    let U := UF (LH L M R q s)
    let V := UF (LH A B C r t)
    let U' := UF (RH L M R q s)
    let V' := UF (RH A B C r t)
    let F := Rot L M R q s
    let G := Rot A B C r t
    Syn a b N T U V * LE F (LI A B C r t) * RE (RI L M R q s) G =
      Syn a b N T U' V' ∧
    Syn a b N T U V * RE (LI L M R q s) G * LE F (RI A B C r t) =
      Syn a b N T U' V' := by
  dsimp only
  constructor
  · rw [p4Q2PZ37AVZ_synthesis_left,p4Q2PZ37AVW_rotation_reconstruct,
        p4Q2PZ37AVZ_synthesis_right,p4Q2PZ37AVW_rotation_reconstruct]
  · rw [p4Q2PZ37AVZ_synthesis_right,p4Q2PZ37AVW_rotation_reconstruct,
        p4Q2PZ37AVZ_synthesis_left,p4Q2PZ37AVW_rotation_reconstruct]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_leftEdge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_rightEdge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_interchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_product_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_product_coisometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_right_isometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_right_coisometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_pairFrame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_pair_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_pair_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_pair_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_pair_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_sewLinear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_flat_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_sew_column
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_context_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_synthesis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_synthesis_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_synthesis_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_leftQuot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_rightQuot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_quotient_interchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_LeftIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_RightIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_genuine_interchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVZ_genuine_synthesis_square
