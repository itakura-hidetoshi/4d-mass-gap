import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineExteriorChannelBlocksV5_PZ37AWD
import Mathlib.Tactic

/-! Channel-resolved contraction of a shared internal leg in a finite weighted
tensor network. Spectator assignments and vertex weights are arbitrary finite
data; the distinguished leg is the actual AWC/AWD Haar frame. The channel
kernel is also computed directly as a sum of the genuine resolution
projectors, not merely as an abstract matrix isometry. This is a local
contraction rule with arbitrary finite environment, not yet a construction
of the full lattice Wilson integral or its continuum limit. -/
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
local notation "Res" => p4Q2PZ37AVI_Resolution
local notation "UF" => p4Q2PZ37AVI_frame
local notation "U" => p4Q2PZ37AVD_frame
local notation "Idx" => p4Q2PZ37AVD_Index
local notation "FI" => p4Q2PZ37AWD_frameIndex
local notation "Mask" => p4Q2PZ37AWD_mask
local notation "HC" => p4Q2PZ37AWC_Context
local notation "Fill" => p4Q2PZ37AWC_fill
local notation "CI" => p4Q2PZ37AWC_chartIndex
local notation "JH" => p4Q2PZ37AVH_project
local notation "Cut" => p4Q2PZ37AVY_cut
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
attribute [local instance] p4Q2PZ37AWC_finite p4Q2PZ37AWC_dec
private abbrev AweMat (n : ℕ) := Matrix (Word n) (Word n) ℝ

theorem p4Q2PZ37AWE_mask_right_apply {ρ ι χ : Type}
    [Fintype ι] [DecidableEq ι] [DecidableEq χ]
    (f : ι → χ) (e : χ) (A : Matrix ρ ι ℝ) (w : ρ) (j : ι) :
    (A * Mask f e) w j = if f j=e then A w j else 0 := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp only [p4Q2PZ37AWD_mask,Matrix.diagonal_apply]
    by_cases h : f j=e
    · simp [h]
    · simp [h]
  · intro i _ hi
    simp [p4Q2PZ37AWD_mask,hi]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem p4Q2PZ37AWE_mask_symm {ι χ : Type} [DecidableEq ι] [DecidableEq χ]
    (f : ι → χ) (e : χ) :
    (Mask f e).transpose = Mask f e := by
  ext i j
  by_cases h : i=j
  · subst j
    rfl
  · have hn : j≠i := Ne.symm h
    simp only [Matrix.transpose_apply,p4Q2PZ37AWD_mask,Matrix.diagonal_apply,if_neg h,if_neg hn]

theorem p4Q2PZ37AWE_mask_idem {ι χ : Type}
    [Fintype ι] [DecidableEq ι] [DecidableEq χ] (f : ι → χ) (e : χ) :
    Mask f e * Mask f e = Mask f e := by
  ext i j
  rw [p4Q2PZ37AWE_mask_right_apply f e (Mask f e) i j]
  by_cases h : f j=e
  · rw [if_pos h]
  · rw [if_neg h]
    by_cases he : i=j
    · subst i
      simp only [p4Q2PZ37AWD_mask,Matrix.diagonal_apply,if_neg h,if_true]
    · simp only [p4Q2PZ37AWD_mask,Matrix.diagonal_apply,if_neg he]

theorem p4Q2PZ37AWE_mask_sum {ι χ : Type} [DecidableEq ι]
    [Fintype χ] [DecidableEq χ] (f : ι → χ) :
    (∑ e : χ, Mask f e) = 1 := by
  ext i j
  rw [Matrix.sum_apply,Matrix.one_apply]
  by_cases h : i=j
  · subst j
    simp only [p4Q2PZ37AWD_mask,Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (f i)]
    · rw [if_pos rfl]
    · intro e _ he
      simp only [if_neg (Ne.symm he),if_true]
    · intro he
      exact False.elim (he (Finset.mem_univ _))
  · simp only [p4Q2PZ37AWD_mask,Matrix.diagonal_apply,if_neg h,Finset.sum_const_zero]

def p4Q2PZ37AWE_channelProjector {n : ℕ} {ι χ : Type}
    [Fintype ι] [DecidableEq ι] [DecidableEq χ]
    {A : AweMat n} (X : Res n ι A) (f : ι → χ) (e : χ) : AweMat n :=
  ∑ i : ι, if f i=e then X.F i else 0

local notation "CP" => p4Q2PZ37AWE_channelProjector

theorem p4Q2PZ37AWE_channel_frame_project {n : ℕ} {ι χ : Type}
    [Fintype ι] [DecidableEq ι] [DecidableEq χ]
    {A : AweMat n} (X : Res n ι A) (f : ι → χ) (e : χ) :
    UF X * Mask (fun i : FI X => f i.1) e * (UF X).transpose = CP X f e := by
  ext w v
  rw [Matrix.mul_apply]
  simp only [p4Q2PZ37AWE_mask_right_apply,Matrix.transpose_apply]
  change (∑ i : Sigma (fun k : ι => Idx (X.F k)),
    (if f i.1=e then U (X.F i.1) w i.2 else 0) * U (X.F i.1) v i.2) = _
  rw [Fintype.sum_sigma]
  unfold p4Q2PZ37AWE_channelProjector
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i=e
  · simp only [if_pos h]
    have hi : X.F i * X.F i = X.F i := (X.mul i i).trans (if_pos rfl)
    exact (p4Q2PZ37AVD_entry_resolution (X.F i) (X.symm i) hi w v).symm
  · simp only [if_neg h,zero_mul,Matrix.zero_apply,Finset.sum_const_zero]

theorem p4Q2PZ37AWE_channel_projector_sum {n : ℕ} {ι χ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype χ] [DecidableEq χ]
    {A : AweMat n} (X : Res n ι A) (f : ι → χ) :
    (∑ e : χ, CP X f e) = A := by
  simp only [← p4Q2PZ37AWE_channel_frame_project]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,p4Q2PZ37AWE_mask_sum,Matrix.mul_one]
  exact p4Q2PZ37AVI_frame_project X

section FiniteEnvironment

def p4Q2PZ37AWE_network {σ V ρ τ : Type} [Fintype σ]
    (sites : Finset V) (weight : V → σ → ℝ) (M : σ → Matrix ρ τ ℝ) : Matrix ρ τ ℝ :=
  fun i j => ∑ z : σ, (∏ v ∈ sites, weight v z) * M z i j

local notation "Net" => p4Q2PZ37AWE_network

theorem p4Q2PZ37AWE_network_sum {σ V ρ τ χ : Type} [Fintype σ] [Fintype χ]
    (sites : Finset V) (weight : V → σ → ℝ) (M : χ → σ → Matrix ρ τ ℝ) :
    (∑ e : χ, Net sites weight (M e)) = Net sites weight (fun z => ∑ e : χ, M e z) := by
  ext i j
  simp only [Matrix.sum_apply,p4Q2PZ37AWE_network,Finset.mul_sum]
  rw [Finset.sum_comm]

def p4Q2PZ37AWE_insert {σ V ρ ι κ τ : Type} [Fintype σ] [Fintype ι] [Fintype κ]
    (sites : Finset V) (weight : V → σ → ℝ)
    (A : σ → Matrix ρ ι ℝ) (K : Matrix ι κ ℝ) (B : σ → Matrix κ τ ℝ) :
    Matrix ρ τ ℝ :=
  Net sites weight (fun z => A z * K * B z)

local notation "Ins" => p4Q2PZ37AWE_insert

theorem p4Q2PZ37AWE_insert_sum {σ V ρ ι κ τ χ : Type}
    [Fintype σ] [Fintype ι] [Fintype κ] [Fintype χ]
    (sites : Finset V) (weight : V → σ → ℝ)
    (A : σ → Matrix ρ ι ℝ) (K : χ → Matrix ι κ ℝ) (B : σ → Matrix κ τ ℝ) :
    (∑ e : χ, Ins sites weight A (K e) B) =
      Ins sites weight A (∑ e : χ, K e) B := by
  unfold p4Q2PZ37AWE_insert
  rw [p4Q2PZ37AWE_network_sum]
  congr 1
  funext z
  rw [← Matrix.sum_mul,← Matrix.mul_sum]

theorem p4Q2PZ37AWE_insert_factor {σ V ρ ι κ τ : Type}
    [Fintype σ] [Fintype ι] [Fintype κ]
    (sites : Finset V) (weight : V → σ → ℝ) (A : σ → Matrix ρ ι ℝ)
    (F : Matrix ι κ ℝ) (B : σ → Matrix ι τ ℝ) :
    Net sites weight (fun z => (A z * F) * (F.transpose * B z)) =
      Ins sites weight A (F * F.transpose) B := by
  unfold p4Q2PZ37AWE_insert
  congr 1
  funext z
  simp only [Matrix.mul_assoc]

theorem p4Q2PZ37AWE_network_block_contract {σ V ρ ι κ τ χ : Type}
    [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq χ]
    (sites : Finset V) (weight : V → σ → ℝ) (A : σ → Matrix ρ ι ℝ)
    (B : σ → Matrix ι τ ℝ) (f : ι → χ) (g : κ → χ)
    (F : Matrix ι κ ℝ) (e : χ)
    (hz : ∀ i j, f i≠g j → F i j=0) (hF : F*F.transpose=1) :
    Net sites weight (fun z =>
      (A z * p4Q2PZ37AWD_block f g e F) *
      ((p4Q2PZ37AWD_block f g e F).transpose * B z)) =
      Ins sites weight A (Mask f e) B := by
  rw [p4Q2PZ37AWE_insert_factor,p4Q2PZ37AWD_block_cogram f g e F hz hF]

end FiniteEnvironment

section Genuine
variable (C : HC) (L M R : FT) (q s : ℕ)
local notation "T" => (p4Q2PZ37AWC_leftTree L M R)
local notation "n" => (Deg (Fill C T)+q)
local notation "XL" => (p4Q2PZ37AWC_leftChart C L M R q s)
local notation "XR" => (p4Q2PZ37AWC_rightChart C L M R q s)
local notation "UL" => (UF XL)
local notation "UR" => (UF XR)
local notation "LabTy" => (CI C T Unit)
local notation "fl" => (p4Q2PZ37AWD_leftLabel C L M R q s)
local notation "fr" => (p4Q2PZ37AWD_rightLabel C L M R q s)
local notation "GB" => (p4Q2PZ37AWD_genuineBlock C L M R q s)

def p4Q2PZ37AWE_leftKernel (e : LabTy) : AweMat n :=
  UL * Mask fl e * Matrix.transpose UL

def p4Q2PZ37AWE_rightKernel (e : LabTy) : AweMat n :=
  UR * Mask fr e * Matrix.transpose UR

local notation "KL" => (p4Q2PZ37AWE_leftKernel C L M R q s)
local notation "KR" => (p4Q2PZ37AWE_rightKernel C L M R q s)

theorem p4Q2PZ37AWE_genuine_mask_reconstruct (e : LabTy) :
    UL * GB e = UR * Mask fr e := by
  ext w j
  rw [p4Q2PZ37AWE_mask_right_apply fr e UR w j]
  exact p4Q2PZ37AWD_genuine_reconstruct C L M R q s e w j

theorem p4Q2PZ37AWE_genuine_kernel_eq (e : LabTy) :
    KL e = KR e := by
  calc
    _ = (UL * GB e) * (UL * GB e).transpose := by
      unfold p4Q2PZ37AWE_leftKernel
      rw [Matrix.transpose_mul]
      have h := p4Q2PZ37AWD_genuine_cogram C L M R q s e
      rw [← h]
      simp only [Matrix.mul_assoc]
    _ = (UR * Mask fr e) * (UR * Mask fr e).transpose := by
      rw [p4Q2PZ37AWE_genuine_mask_reconstruct C L M R q s e]
    _ = _ := by
      unfold p4Q2PZ37AWE_rightKernel
      rw [Matrix.transpose_mul,p4Q2PZ37AWE_mask_symm]
      calc
        _ = UR * (Mask fr e * Mask fr e) * Matrix.transpose UR := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [p4Q2PZ37AWE_mask_idem]

theorem p4Q2PZ37AWE_left_kernel_projectors (e : LabTy) :
    KL e = CP XL
      (fun i => p4Q2PZ37AWD_label T
        (((p4Q2PZ37AVW_Index L × p4Q2PZ37AVW_Index M) × Fin (Deg L+Deg M+1)) × p4Q2PZ37AVW_Index R) C i) e := by
  exact p4Q2PZ37AWE_channel_frame_project XL _ e

theorem p4Q2PZ37AWE_right_kernel_projectors (e : LabTy) :
    KR e = CP XR
      (fun i => p4Q2PZ37AWD_label T
        (p4Q2PZ37AVW_Index L × ((p4Q2PZ37AVW_Index M × p4Q2PZ37AVW_Index R) × Fin (Deg M+Deg R+1))) C i) e := by
  exact p4Q2PZ37AWE_channel_frame_project XR _ e

theorem p4Q2PZ37AWE_genuine_kernel_sum :
    (∑ e : LabTy, KL e) = JH (Deg (Fill C T)) q s (Cut (Fill C T) s) := by
  simp only [p4Q2PZ37AWE_leftKernel]
  rw [← Matrix.sum_mul,← Matrix.mul_sum,p4Q2PZ37AWE_mask_sum,Matrix.mul_one]
  exact p4Q2PZ37AWC_left_project C L M R q s

theorem p4Q2PZ37AWE_genuine_right_kernel_sum :
    (∑ e : LabTy, KR e) = JH (Deg (Fill C T)) q s (Cut (Fill C T) s) := by
  simp only [← p4Q2PZ37AWE_genuine_kernel_eq C L M R q s]
  exact p4Q2PZ37AWE_genuine_kernel_sum C L M R q s

theorem p4Q2PZ37AWE_genuine_network_channel {σ V ρ τ : Type} [Fintype σ]
    (sites : Finset V) (weight : V → σ → ℝ)
    (A : σ → Matrix ρ (Word n) ℝ) (B : σ → Matrix (Word n) τ ℝ)
    (e : LabTy) :
    p4Q2PZ37AWE_insert sites weight A (KL e) B =
      p4Q2PZ37AWE_insert sites weight A (KR e) B := by
  rw [p4Q2PZ37AWE_genuine_kernel_eq C L M R q s e]

theorem p4Q2PZ37AWE_genuine_network_sum {σ V ρ τ : Type} [Fintype σ]
    (sites : Finset V) (weight : V → σ → ℝ)
    (A : σ → Matrix ρ (Word n) ℝ) (B : σ → Matrix (Word n) τ ℝ) :
    (∑ e : LabTy, p4Q2PZ37AWE_insert sites weight A (KL e) B) =
      p4Q2PZ37AWE_insert sites weight A
        (JH (Deg (Fill C T)) q s (Cut (Fill C T) s)) B := by
  rw [p4Q2PZ37AWE_insert_sum,p4Q2PZ37AWE_genuine_kernel_sum C L M R q s]

theorem p4Q2PZ37AWE_genuine_network_factor {σ V ρ τ : Type} [Fintype σ]
    (sites : Finset V) (weight : V → σ → ℝ)
    (A : σ → Matrix ρ (Word n) ℝ) (B : σ → Matrix (Word n) τ ℝ)
    (e : LabTy) :
    p4Q2PZ37AWE_network sites weight (fun z =>
      ((A z * UL) * GB e) * ((GB e).transpose * (Matrix.transpose UL * B z))) =
      p4Q2PZ37AWE_insert sites weight A (KR e) B := by
  rw [← p4Q2PZ37AWE_genuine_network_channel C L M R q s sites weight A B e]
  unfold p4Q2PZ37AWE_insert p4Q2PZ37AWE_leftKernel
  congr 1
  funext z
  calc
    _ = A z * (UL * (GB e * (GB e).transpose) * Matrix.transpose UL) * B z := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [p4Q2PZ37AWD_genuine_cogram C L M R q s e]

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_mask_right_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_mask_symm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_mask_idem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_mask_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_channelProjector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_channel_frame_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_channel_projector_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_network
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_network_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_insert
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_insert_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_insert_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_network_block_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_leftKernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_rightKernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_genuine_mask_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_genuine_kernel_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_left_kernel_projectors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_right_kernel_projectors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_genuine_kernel_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_genuine_right_kernel_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_genuine_network_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_genuine_network_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWE_genuine_network_factor
