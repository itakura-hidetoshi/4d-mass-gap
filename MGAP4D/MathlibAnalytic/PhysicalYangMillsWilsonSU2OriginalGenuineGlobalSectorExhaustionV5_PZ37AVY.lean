import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineRecursiveContextTransportV5_PZ37AVX
import Mathlib.Tactic

/-! Genuine recursive global sector exhaustion on the original word carriers.
Each internal edge uses the full corresponding subtree word carrier and its
genuine channel projection. The recursive linear closure is compared with
the independently defined supported intertwiner space. This is not
exhaustion by an arbitrary preassigned finite exterior-context family. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 4000
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "P" => p4Q2PZ37AUS_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "K" => p4Q2PZ37AVB_kron
local notation "E" => p4Q2PZ37AVB_input
local notation "Br" => p4Q2PZ37AVC_branchSpace
local notation "Sp" => p4Q2PZ37AVG_supportedSpace
local notation "FT" => p4Q2PZ37AVW_Tree
local notation "Deg" => p4Q2PZ37AVW_degree
local notation "Inp" => p4Q2PZ37AVW_input
local notation "Rsl" => p4Q2PZ37AVW_resolution
local notation "Flat" => p4Q2PZ37AVC_flat
local notation "JH" => p4Q2PZ37AVH_project
local notation "UF" => p4Q2PZ37AVI_frame
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
private abbrev AvyMat (n q : ℕ) := Matrix (Word n) (Word q) ℝ

def p4Q2PZ37AVY_generated : (t : FT) → (q s : ℕ) → Submodule ℝ (AvyMat (Deg t) q)
  | .leaf n j, q, s => Sp n q s (P n j)
  | .node L R, q, s =>
      Submodule.span ℝ { X | ∃ (j k : ℕ)
        (D : AvyMat (Deg L) (Deg L)) (H : AvyMat (Deg R) (Deg R))
        (B : AvyMat (Deg L+Deg R) q),
        D ∈ p4Q2PZ37AVY_generated L (Deg L) j ∧
        H ∈ p4Q2PZ37AVY_generated R (Deg R) k ∧
        B ∈ Br (Deg L) (Deg R) q j k s ∧
        X = K (Deg L) (Deg R) D H * B }

local notation "Gen" => p4Q2PZ37AVY_generated

def p4Q2PZ37AVY_cut (t : FT) (j : ℕ) : AvyMat (Deg t) (Deg t) :=
  Inp t * P (Deg t) j

local notation "Cut" => p4Q2PZ37AVY_cut

theorem p4Q2PZ37AVY_input_inter (t : FT) : IT (Deg t) (Deg t) (Inp t) := by
  exact p4Q2PZ37AVX_resolution_inter (Rsl t)

theorem p4Q2PZ37AVY_input_idem (t : FT) : Inp t * Inp t = Inp t := by
  exact p4Q2PZ37AVX_resolution_idem (Rsl t)

theorem p4Q2PZ37AVY_cut_inter (t : FT) (j : ℕ) : IT (Deg t) (Deg t) (Cut t j) := by
  exact p4Q2PZ37AUM_inter_comp _ _ _ _ _
    (p4Q2PZ37AVY_input_inter t) (p4Q2PZ37AUS_channel_inter _ j)

theorem p4Q2PZ37AVY_cut_right (t : FT) (j : ℕ) : Cut t j * P (Deg t) j = Cut t j := by
  unfold p4Q2PZ37AVY_cut
  rw [Matrix.mul_assoc,p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AVY_cut_left (t : FT) (j : ℕ) : Inp t * Cut t j = Cut t j := by
  unfold p4Q2PZ37AVY_cut
  rw [← Matrix.mul_assoc,p4Q2PZ37AVY_input_idem]

theorem p4Q2PZ37AVY_cut_idem (t : FT) (j : ℕ) : Cut t j * Cut t j = Cut t j := by
  exact p4Q2PZ37AVX_resolution_idem (p4Q2PZ37AVI_fixedCut (Rsl t) j)

theorem p4Q2PZ37AVY_cut_supported (t : FT) (j : ℕ) :
    Cut t j ∈ Sp (Deg t) (Deg t) j (Inp t) := by
  exact (p4Q2PZ37AVG_supported_mem _ _ _ _ _).mpr
    ⟨p4Q2PZ37AVY_cut_left t j,p4Q2PZ37AVY_cut_right t j,
      p4Q2PZ37AVY_cut_inter t j⟩

theorem p4Q2PZ37AVY_cut_complete (t : FT) :
    (∑ j ∈ Finset.range (Deg t+1), Cut t j) = Inp t := by
  have h := p4Q2PZ37AUV_complete (Deg t)
  change (∑ j ∈ Finset.range (Deg t+1), P (Deg t) j) = 1 at h
  unfold p4Q2PZ37AVY_cut
  rw [← Matrix.mul_sum,h,Matrix.mul_one]

theorem p4Q2PZ37AVY_sew_mem (L R : FT) (q s j k : ℕ)
    (D : AvyMat (Deg L) (Deg L)) (H : AvyMat (Deg R) (Deg R))
    (B : AvyMat (Deg L+Deg R) q)
    (hD : D ∈ Gen L (Deg L) j) (hH : H ∈ Gen R (Deg R) k)
    (hB : B ∈ Br (Deg L) (Deg R) q j k s) :
    K (Deg L) (Deg R) D H * B ∈ Gen (.node L R) q s := by
  rw [p4Q2PZ37AVY_generated]
  exact Submodule.subset_span ⟨j,k,D,H,B,hD,hH,hB,rfl⟩

theorem p4Q2PZ37AVY_generated_le (t : FT) : ∀ q s : ℕ, Gen t q s ≤ Sp (Deg t) q s (Inp t) := by
  induction t with
  | leaf n j =>
    intro q s
    exact le_rfl
  | node L R ihL ihR =>
    intro q s
    rw [p4Q2PZ37AVY_generated]
    apply Submodule.span_le.mpr
    rintro X ⟨j,k,D,H,B,hD,hH,hB,rfl⟩
    obtain ⟨hDL,_,hDI⟩ := (p4Q2PZ37AVG_supported_mem _ _ _ _ _).mp (ihL _ _ hD)
    obtain ⟨hHL,_,hHI⟩ := (p4Q2PZ37AVG_supported_mem _ _ _ _ _).mp (ihR _ _ hH)
    obtain ⟨⟨_,hBP⟩,hBI⟩ := (p4Q2PZ37AVC_branch_mem_iff _ _ _ _ _ _ _).mp hB
    apply (p4Q2PZ37AVG_supported_mem _ _ _ _ _).mpr
    refine ⟨?_,?_,?_⟩
    · change K (Deg L) (Deg R) (Inp L) (Inp R) *
        (K (Deg L) (Deg R) D H * B) = K (Deg L) (Deg R) D H * B
      rw [← Matrix.mul_assoc,← p4Q2PZ37AVB_kron_mul,hDL,hHL]
    · change (K (Deg L) (Deg R) D H * B) * P q s = K (Deg L) (Deg R) D H * B
      rw [Matrix.mul_assoc,hBP]
    · exact p4Q2PZ37AUM_inter_comp _ _ _ _ _
        (p4Q2PZ37AVI_kron_inter _ _ _ _ hDI hHI) hBI

theorem p4Q2PZ37AVY_branch_piece (d e q s j k : ℕ) (X : AvyMat (d+e) q)
    (hR : X * P q s = X) (hI : IT (d+e) q X) :
    E d e j k * X ∈ Br d e q j k s := by
  apply (p4Q2PZ37AVC_branch_mem_iff d e q j k s _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← Matrix.mul_assoc,p4Q2PZ37AVB_input_idempotent]
  · rw [Matrix.mul_assoc,hR]
  · exact p4Q2PZ37AUM_inter_comp _ _ _ _ _
      (p4Q2PZ37AVB_input_inter d e j k) hI

theorem p4Q2PZ37AVY_piece_eq (L R : FT) (q j k : ℕ) (X : AvyMat (Deg L+Deg R) q) :
    K (Deg L) (Deg R) (Cut L j) (Cut R k) *
        (E (Deg L) (Deg R) j k * X) =
      K (Deg L) (Deg R) (Cut L j) (Cut R k) * X := by
  unfold p4Q2PZ37AVB_input
  rw [← Matrix.mul_assoc,← p4Q2PZ37AVB_kron_mul]
  simp only [p4Q2PZ37AVY_cut_right]

theorem p4Q2PZ37AVY_sum_sewn (L R : FT) (q : ℕ) (X : AvyMat (Deg L+Deg R) q) :
    (∑ j ∈ Finset.range (Deg L+1), ∑ k ∈ Finset.range (Deg R+1),
      K (Deg L) (Deg R) (Cut L j) (Cut R k) * X) = K (Deg L) (Deg R) (Inp L) (Inp R) * X := by
  calc
    _ = (∑ j ∈ Finset.range (Deg L+1), ∑ k ∈ Finset.range (Deg R+1),
        K (Deg L) (Deg R) (Cut L j) (Cut R k))*X := by
      simp only [Matrix.sum_mul]
    _ = K (Deg L) (Deg R) (Inp L) (Inp R)*X := by
      simp_rw [← p4Q2PZ37AVB_kron_sum_right]
      rw [← p4Q2PZ37AVB_kron_sum_left]
      simp only [p4Q2PZ37AVY_cut_complete]

theorem p4Q2PZ37AVY_supported_le (t : FT) : ∀ q s : ℕ, Sp (Deg t) q s (Inp t) ≤ Gen t q s := by
  induction t with
  | leaf n j =>
    intro q s
    exact le_rfl
  | node L R ihL ihR =>
    intro q s
    change Sp (Deg L+Deg R) q s (K (Deg L) (Deg R) (Inp L) (Inp R)) ≤
      (Gen (.node L R) q s : Submodule ℝ (AvyMat (Deg L+Deg R) q))
    intro X hX
    obtain ⟨hL,hR,hI⟩ := (p4Q2PZ37AVG_supported_mem (Deg L+Deg R) q s
      (K (Deg L) (Deg R) (Inp L) (Inp R)) X).mp hX
    have hpiece (j k : ℕ) :
        K (Deg L) (Deg R) (Cut L j) (Cut R k) * X ∈ Gen (.node L R) q s := by
      rw [← p4Q2PZ37AVY_piece_eq L R q j k X]
      exact p4Q2PZ37AVY_sew_mem L R q s j k _ _ _
        (ihL _ _ (p4Q2PZ37AVY_cut_supported L j))
        (ihR _ _ (p4Q2PZ37AVY_cut_supported R k))
        (p4Q2PZ37AVY_branch_piece (Deg L) (Deg R) q s j k X hR hI)
    have hs : (∑ j ∈ Finset.range (Deg L+1), ∑ k ∈ Finset.range (Deg R+1),
        K (Deg L) (Deg R) (Cut L j) (Cut R k) * X) ∈ Gen (.node L R) q s :=
      Submodule.sum_mem _ (fun j _ => Submodule.sum_mem _ (fun k _ => hpiece j k))
    rw [p4Q2PZ37AVY_sum_sewn L R q X,hL] at hs
    exact hs

theorem p4Q2PZ37AVY_generated_eq_supported (t : FT) (q s : ℕ) :
    Gen t q s = Sp (Deg t) q s (Inp t) := by
  exact le_antisymm (p4Q2PZ37AVY_generated_le t q s) (p4Q2PZ37AVY_supported_le t q s)

theorem p4Q2PZ37AVY_cut_space_iff (t : FT) (q s : ℕ) (X : AvyMat (Deg t) q) :
    X ∈ Sp (Deg t) q s (Cut t s) ↔ X ∈ Sp (Deg t) q s (Inp t) := by
  simp only [p4Q2PZ37AVG_supported_mem]
  constructor
  · rintro ⟨hC,hR,hI⟩
    refine ⟨?_,hR,hI⟩
    calc
      Inp t*X = Inp t*(Cut t s*X) := by rw [hC]
      _ = X := by rw [← Matrix.mul_assoc,p4Q2PZ37AVY_cut_left,hC]
  · rintro ⟨hL,hR,hI⟩
    refine ⟨?_,hR,hI⟩
    have hn := p4Q2PZ37AUS_channel_natural (Deg t) q s X hI
    unfold p4Q2PZ37AVY_cut
    rw [Matrix.mul_assoc,← hn,hR,hL]

theorem p4Q2PZ37AVY_haar_fixed_iff (t : FT) (q s : ℕ) (X : AvyMat (Deg t) q) :
    X ∈ Gen t q s ↔
      (JH (Deg t) q s (Cut t s)).mulVec (Flat (Deg t) q X) = Flat (Deg t) q X := by
  rw [p4Q2PZ37AVY_generated_eq_supported]
  exact (p4Q2PZ37AVY_cut_space_iff t q s X).symm.trans
    (p4Q2PZ37AVH_matrix_support (Deg t) q s (Cut t s)
      (p4Q2PZ37AVY_cut_inter t s) (p4Q2PZ37AVY_cut_idem t s) X).symm

def p4Q2PZ37AVY_frame (t : FT) (q s : ℕ) :=
  UF (p4Q2PZ37AVW_haar t q s)

theorem p4Q2PZ37AVY_frame_gram (t : FT) (q s : ℕ) :
    (p4Q2PZ37AVY_frame t q s).transpose * p4Q2PZ37AVY_frame t q s = 1 := by
  exact p4Q2PZ37AVW_haar_gram t q s

theorem p4Q2PZ37AVY_frame_project (t : FT) (q s : ℕ) :
    p4Q2PZ37AVY_frame t q s * (p4Q2PZ37AVY_frame t q s).transpose =
      JH (Deg t) q s (Cut t s) := by
  exact p4Q2PZ37AVW_haar_project t q s

theorem p4Q2PZ37AVY_frame_range_iff (t : FT) (q s : ℕ) (X : AvyMat (Deg t) q) :
    X ∈ Gen t q s ↔ ∃ c, (p4Q2PZ37AVY_frame t q s).mulVec c = Flat (Deg t) q X := by
  let U := p4Q2PZ37AVY_frame t q s
  have hp : U*U.transpose = JH (Deg t) q s (Cut t s) := p4Q2PZ37AVY_frame_project t q s
  have hg : U.transpose*U = 1 := p4Q2PZ37AVY_frame_gram t q s
  rw [p4Q2PZ37AVY_haar_fixed_iff]
  change _ ↔ ∃ c, U.mulVec c = Flat (Deg t) q X
  constructor
  · intro hx
    refine ⟨U.transpose.mulVec (Flat (Deg t) q X),?_⟩
    rw [Matrix.mulVec_mulVec,hp,hx]
  · rintro ⟨c,hc⟩
    rw [← hc,← hp,Matrix.mulVec_mulVec,Matrix.mul_assoc,hg,Matrix.mul_one]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_generated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_input_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_input_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_cut_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_cut_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_cut_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_cut_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_cut_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_cut_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_sew_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_generated_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_branch_piece
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_piece_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_sum_sewn
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_supported_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_generated_eq_supported
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_cut_space_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_haar_fixed_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_frame_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_frame_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVY_frame_range_iff
