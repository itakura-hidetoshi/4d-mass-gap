import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalAllDegreeIntertwinerChannelDecompositionV5_PZ37AUW
import Mathlib.Tactic

/-! AUX candidate: typed finite serial intertwiner networks on the original
real tensor words. All vertices carry genuine intertwining proofs, and
composition requires the identical middle boundary type. The channel
semantics preserves identity, composition, reversal and closed traces.
A degree bottleneck bounds the exact finite channel sum. A zero-channel
insertion is the actual AUJ Haar projector, not the full identity.
Branching tensor products, arbitrary lattice contractions, and Wilson
worldsheet equality are separate obligations. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "P" => p4Q2PZ37AUS_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "D" => p4Q2PZ37AUW_block
private abbrev AUXMat (m n : ℕ) := Matrix (Word m) (Word n) ℝ

/-- A finite typed serial network. Composition cannot mismatch boundaries. -/
inductive p4Q2PZ37AUX_Path : ℕ → ℕ → Type
  | identity (d : ℕ) : p4Q2PZ37AUX_Path d d
  | step (m n : ℕ) (A : AUXMat m n) (hA : IT m n A) : p4Q2PZ37AUX_Path m n
  | compose (k m n : ℕ) (B : p4Q2PZ37AUX_Path k m)
      (A : p4Q2PZ37AUX_Path m n) : p4Q2PZ37AUX_Path k n
local notation "Path" => p4Q2PZ37AUX_Path

def p4Q2PZ37AUX_eval {m n : ℕ} : Path m n → AUXMat m n
  | .identity _ => 1
  | .step _ _ A _ => A
  | .compose _ _ _ B A => p4Q2PZ37AUX_eval B * p4Q2PZ37AUX_eval A
local notation "Eval" => p4Q2PZ37AUX_eval

def p4Q2PZ37AUX_channel (j : ℕ) {m n : ℕ} : Path m n → AUXMat m n
  | .identity d => P d j
  | .step m n A _ => D m n j A
  | .compose _ _ _ B A => p4Q2PZ37AUX_channel j B * p4Q2PZ37AUX_channel j A
local notation "Ch" => p4Q2PZ37AUX_channel

theorem p4Q2PZ37AUX_eval_inter {m n : ℕ} (c : Path m n) : IT m n (Eval c) := by
  induction c with
  | identity d => exact p4Q2PZ37AUM_inter_id d
  | step a b A hA => exact hA
  | compose k e d B A ihB ihA =>
    exact p4Q2PZ37AUM_inter_comp k e d (Eval B) (Eval A) ihB ihA

/-- Local block evaluation agrees exactly with the block of the full path. -/
theorem p4Q2PZ37AUX_channel_eq_block (j : ℕ) {m n : ℕ} (c : Path m n) :
    Ch j c = D m n j (Eval c) := by
  induction c with
  | identity d =>
    exact (p4Q2PZ37AUW_block_id d j).symm
  | step a b A hA => rfl
  | compose k e d B A ihB ihA =>
    change Ch j B * Ch j A = D k d j (Eval B * Eval A)
    rw [ihB,ihA]
    exact p4Q2PZ37AUW_block_comp k e d j (Eval B) (Eval A)
      (p4Q2PZ37AUX_eval_inter B) (p4Q2PZ37AUX_eval_inter A)

theorem p4Q2PZ37AUX_channel_inter (j : ℕ) {m n : ℕ} (c : Path m n) :
    IT m n (Ch j c) := by
  rw [p4Q2PZ37AUX_channel_eq_block j c]
  exact p4Q2PZ37AUW_block_inter m n j (Eval c) (p4Q2PZ37AUX_eval_inter c)

/-- Every cut bounds the allowed label; take the smallest cut recursively. -/
def p4Q2PZ37AUX_bound {m n : ℕ} : Path m n → ℕ
  | .identity d => d
  | .step m n _ _ => min m n
  | .compose _ _ _ B A => min (p4Q2PZ37AUX_bound B) (p4Q2PZ37AUX_bound A)
local notation "Bd" => p4Q2PZ37AUX_bound

theorem p4Q2PZ37AUX_bound_source {m n : ℕ} (c : Path m n) : Bd c ≤ n := by
  induction c with
  | identity d => exact le_rfl
  | step a b A hA => exact Nat.min_le_right a b
  | compose k e d B A ihB ihA =>
    exact (Nat.min_le_right (Bd B) (Bd A)).trans ihA

theorem p4Q2PZ37AUX_bound_target {m n : ℕ} (c : Path m n) : Bd c ≤ m := by
  induction c with
  | identity d => exact le_rfl
  | step a b A hA => exact Nat.min_le_left a b
  | compose k e d B A ihB ihA =>
    exact (Nat.min_le_left (Bd B) (Bd A)).trans ihB

theorem p4Q2PZ37AUX_channel_above (j : ℕ) {m n : ℕ} (c : Path m n)
    (h : Bd c < j) : Ch j c = 0 := by
  induction c with
  | identity d =>
    exact p4Q2PZ37AUV_above_zero d j h
  | step a b A hA =>
    change min a b < j at h
    change D a b j A = 0
    by_cases he : a ≤ b
    · rw [Nat.min_eq_left he] at h
      exact p4Q2PZ37AUW_block_above_target a b j A h
    · have hh : b ≤ a := by omega
      rw [Nat.min_eq_right hh] at h
      exact p4Q2PZ37AUW_block_above_source a b j A h
  | compose k e d B A ihB ihA =>
    change min (Bd B) (Bd A) < j at h
    change Ch j B * Ch j A = 0
    by_cases he : Bd B ≤ Bd A
    · rw [Nat.min_eq_left he] at h
      rw [ihB h,Matrix.zero_mul]
    · have hh : Bd A ≤ Bd B := by omega
      rw [Nat.min_eq_right hh] at h
      rw [ihA h,Matrix.mul_zero]

theorem p4Q2PZ37AUX_reconstruct_source {m n : ℕ} (c : Path m n) :
    Eval c = ∑ j ∈ Finset.range (n+1), Ch j c := by
  calc
    _ = ∑ j ∈ Finset.range (n+1), D m n j (Eval c) :=
      p4Q2PZ37AUW_reconstruct_source m n (Eval c) (p4Q2PZ37AUX_eval_inter c)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (p4Q2PZ37AUX_channel_eq_block j c).symm

/-- Exact channel sum over the narrowest boundary, including internal cuts. -/
theorem p4Q2PZ37AUX_reconstruct {m n : ℕ} (c : Path m n) :
    Eval c = ∑ j ∈ Finset.range (Bd c+1), Ch j c := by
  have hsub : Finset.range (Bd c+1) ⊆ Finset.range (n+1) :=
    Finset.range_mono (Nat.succ_le_succ (p4Q2PZ37AUX_bound_source c))
  have hz : ∀ j ∈ Finset.range (n+1), j ∉ Finset.range (Bd c+1) → Ch j c = 0 := by
    intro j _hj hnot
    have h : Bd c < j := by
      have h' : ¬ j < Bd c+1 := fun hj => hnot (Finset.mem_range.mpr hj)
      omega
    exact p4Q2PZ37AUX_channel_above j c h
  exact (p4Q2PZ37AUX_reconstruct_source c).trans (Finset.sum_subset hsub hz).symm

theorem p4Q2PZ37AUX_glue_cross {k m n : ℕ} (B : Path k m) (A : Path m n)
    (j l : ℕ) (h : j ≠ l) : Ch j B * Ch l A = 0 := by
  rw [p4Q2PZ37AUX_channel_eq_block j B,p4Q2PZ37AUX_channel_eq_block l A]
  exact p4Q2PZ37AUW_comp_cross_zero k m n j l (Eval B) (Eval A) h

theorem p4Q2PZ37AUX_glue_middle {k m n : ℕ} (B : Path k m) (A : Path m n) :
    Eval B * Eval A = ∑ j ∈ Finset.range (m+1), Ch j B * Ch j A := by
  calc
    _ = ∑ j ∈ Finset.range (m+1), D k m j (Eval B) * D m n j (Eval A) :=
      p4Q2PZ37AUW_comp_reconstruct_middle k m n (Eval B) (Eval A)
        (p4Q2PZ37AUX_eval_inter B) (p4Q2PZ37AUX_eval_inter A)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [p4Q2PZ37AUX_channel_eq_block j B,p4Q2PZ37AUX_channel_eq_block j A]

theorem p4Q2PZ37AUX_glue_bottleneck {k m n : ℕ} (B : Path k m) (A : Path m n) :
    Eval B * Eval A = ∑ j ∈ Finset.range (min (Bd B) (Bd A)+1), Ch j B * Ch j A :=
  p4Q2PZ37AUX_reconstruct (p4Q2PZ37AUX_Path.compose k m n B A)

theorem p4Q2PZ37AUX_eval_assoc {l k m n : ℕ}
    (C : Path l k) (B : Path k m) (A : Path m n) :
    Eval (p4Q2PZ37AUX_Path.compose l m n (p4Q2PZ37AUX_Path.compose l k m C B) A) =
      Eval (p4Q2PZ37AUX_Path.compose l k n C (p4Q2PZ37AUX_Path.compose k m n B A)) :=
  Matrix.mul_assoc (Eval C) (Eval B) (Eval A)

theorem p4Q2PZ37AUX_channel_assoc (j : ℕ) {l k m n : ℕ}
    (C : Path l k) (B : Path k m) (A : Path m n) :
    Ch j (p4Q2PZ37AUX_Path.compose l m n (p4Q2PZ37AUX_Path.compose l k m C B) A) =
      Ch j (p4Q2PZ37AUX_Path.compose l k n C (p4Q2PZ37AUX_Path.compose k m n B A)) :=
  Matrix.mul_assoc (Ch j C) (Ch j B) (Ch j A)

/-- Reverse orientation and transpose every genuine intertwiner. -/
def p4Q2PZ37AUX_reverse {m n : ℕ} : Path m n → Path n m
  | .identity d => .identity d
  | .step m n A hA => .step n m A.transpose (p4Q2PZ37AUM_inter_transpose m n A hA)
  | .compose k m n B A => .compose n m k (p4Q2PZ37AUX_reverse A) (p4Q2PZ37AUX_reverse B)
local notation "Rev" => p4Q2PZ37AUX_reverse

theorem p4Q2PZ37AUX_eval_reverse {m n : ℕ} (c : Path m n) :
    Eval (Rev c) = (Eval c).transpose := by
  induction c with
  | identity d => exact (Matrix.transpose_one : (1 : AUXMat d d).transpose = 1).symm
  | step a b A hA => rfl
  | compose k e d B A ihB ihA =>
    change Eval (Rev A) * Eval (Rev B) = (Eval B * Eval A).transpose
    rw [ihA,ihB,Matrix.transpose_mul]

theorem p4Q2PZ37AUX_channel_reverse (j : ℕ) {m n : ℕ} (c : Path m n) :
    Ch j (Rev c) = (Ch j c).transpose := by
  rw [p4Q2PZ37AUX_channel_eq_block j (Rev c),p4Q2PZ37AUX_eval_reverse,
    p4Q2PZ37AUX_channel_eq_block j c,p4Q2PZ37AUW_block_transpose]

theorem p4Q2PZ37AUX_closed_trace {n : ℕ} (c : Path n n) :
    (Eval c).trace = ∑ j ∈ Finset.range (Bd c+1), (Ch j c).trace := by
  calc
    _ = (∑ j ∈ Finset.range (Bd c+1), Ch j c).trace :=
      congrArg Matrix.trace (p4Q2PZ37AUX_reconstruct c)
    _ = _ := Matrix.trace_sum _ _

theorem p4Q2PZ37AUX_closed_glue_trace {m n : ℕ} (B : Path n m) (A : Path m n) :
    (Eval B * Eval A).trace =
      ∑ j ∈ Finset.range (min (Bd B) (Bd A)+1), (Ch j B * Ch j A).trace := by
  calc
    _ = (∑ j ∈ Finset.range (min (Bd B) (Bd A)+1), Ch j B * Ch j A).trace :=
      congrArg Matrix.trace (p4Q2PZ37AUX_glue_bottleneck B A)
    _ = _ := Matrix.trace_sum _ _

theorem p4Q2PZ37AUX_closed_cyclic {m n : ℕ} (B : Path n m) (A : Path m n) :
    (Eval B * Eval A).trace = (Eval A * Eval B).trace :=
  Matrix.trace_mul_comm _ _

theorem p4Q2PZ37AUX_channel_cyclic (j : ℕ) {m n : ℕ} (B : Path n m) (A : Path m n) :
    (Ch j B * Ch j A).trace = (Ch j A * Ch j B).trace :=
  Matrix.trace_mul_comm _ _

/-- Inserting the actual Haar invariant projector retains only channel zero.
This is distinct from the resolution-of-identity gluing theorem above. -/
theorem p4Q2PZ37AUX_haar_projector_glue {k m n : ℕ} (B : Path k m) (A : Path m n) :
    Eval B * p4Q2PZ37AUJ_project m * Eval A = Ch 0 B * Ch 0 A := by
  calc
    _ = (Eval B * P m 0) * Eval A := by rw [p4Q2PZ37AUS_channel_zero]
    _ = Eval B * ((P m 0 * P m 0) * Eval A) := by
      rw [p4Q2PZ37AUU_channel_idempotent,Matrix.mul_assoc]
    _ = (Eval B * P m 0) * (P m 0 * Eval A) := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [p4Q2PZ37AUX_channel_eq_block 0 B,p4Q2PZ37AUX_channel_eq_block 0 A,
        p4Q2PZ37AUW_block_right k m 0 (Eval B) (p4Q2PZ37AUX_eval_inter B),
        p4Q2PZ37AUW_block_left m n 0 (Eval A) (p4Q2PZ37AUX_eval_inter A)]

theorem p4Q2PZ37AUX_haar_projector_closed {m n : ℕ} (B : Path n m) (A : Path m n) :
    (Eval B * p4Q2PZ37AUJ_project m * Eval A).trace = (Ch 0 B * Ch 0 A).trace :=
  congrArg Matrix.trace (p4Q2PZ37AUX_haar_projector_glue B A)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_Path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_eval_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_channel_eq_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_channel_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_bound_source
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_bound_target
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_channel_above
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_reconstruct_source
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_glue_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_glue_middle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_glue_bottleneck
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_eval_assoc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_channel_assoc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_reverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_eval_reverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_channel_reverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_closed_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_closed_glue_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_closed_cyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_channel_cyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_haar_projector_glue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUX_haar_projector_closed
