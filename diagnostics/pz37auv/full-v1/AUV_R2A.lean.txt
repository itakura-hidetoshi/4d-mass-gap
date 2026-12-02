import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalAllDegreeCharacterConvolutionV5_PZ37AUU
import Mathlib.Tactic

/-! AUV candidate: finite all-degree Haar channel completeness on the
original real tensor words. The trace budget is obtained by evaluating
the certified radial polynomial expansion at the identity. No
irreducible classification or physical transfer gap is assumed. -/
namespace MGAP4D.MathlibAnalytic
open Polynomial
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "L" => p4Q2PZ37AUS_channel
local notation "U" => p4Q2PZ37AUS_poly
local notation "H" => p4Q2PZ37AUS_haarPoly
private abbrev AUVMat (d e : ℕ) := Matrix (Word d) (Word e) ℝ

def p4Q2PZ37AUV_tracePoly (d : ℕ) : Polynomial ℝ := (C (4:ℝ)*X)^d
local notation "F" => p4Q2PZ37AUV_tracePoly

theorem p4Q2PZ37AUV_tracePoly_degree (d : ℕ) : (F d).natDegree ≤ d := by
  unfold p4Q2PZ37AUV_tracePoly
  have h : (C (4:ℝ)*X : Polynomial ℝ).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul (by norm_num),Polynomial.natDegree_X]
  rw [Polynomial.natDegree_pow,h,mul_one]

theorem p4Q2PZ37AUV_channel_trace (d j : ℕ) :
    (L d j).trace = ((j:ℝ)+1)*H (F d*U j) := by
  rw [p4Q2PZ37AUS_channel_trace]
  change H (C ((j:ℝ)+1)*U j*F d) = _
  rw [mul_assoc,mul_comm (U j),p4Q2PZ37AUS_haar_C_mul]

theorem p4Q2PZ37AUV_poly_eval_one (j : ℕ) : (U j).eval 1 = (j:ℝ)+1 := by
  unfold p4Q2PZ37AUS_poly
  rw [Polynomial.Chebyshev.U_eval_one,Int.cast_natCast]

theorem p4Q2PZ37AUV_trace_budget (d : ℕ) :
    (∑ j ∈ Finset.range (d+1), (L d j).trace) = (4:ℝ)^d := by
  have he := congrArg (fun p : Polynomial ℝ => p.eval 1)
    (p4Q2PZ37AUU_expansion d (F d) (p4Q2PZ37AUV_tracePoly_degree d))
  change (F d).eval 1 = (∑ j ∈ Finset.range (d+1), C (H (F d*U j))*U j).eval 1 at he
  rw [Polynomial.eval_finset_sum] at he
  simp only [Polynomial.eval_mul,Polynomial.eval_C,p4Q2PZ37AUV_poly_eval_one] at he
  have hf : (F d).eval 1 = (4:ℝ)^d := by
    simp [p4Q2PZ37AUV_tracePoly]
  rw [hf] at he
  calc
    _ = ∑ j ∈ Finset.range (d+1), H (F d*U j)*((j:ℝ)+1) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [p4Q2PZ37AUV_channel_trace,mul_comm]
    _ = _ := he.symm

theorem p4Q2PZ37AUV_above_trace_zero (d j : ℕ) (hj : d<j) : (L d j).trace = 0 := by
  rw [p4Q2PZ37AUV_channel_trace,
    p4Q2PZ37AUU_orthogonal_above d j (F d) (p4Q2PZ37AUV_tracePoly_degree d) hj,mul_zero]

theorem p4Q2PZ37AUV_above_zero (d j : ℕ) (hj : d<j) : L d j = 0 := by
  apply p4Q2PZ37AUP_energy_zero d
  rw [p4Q2PZ37AUS_channel_symmetric,p4Q2PZ37AUU_channel_idempotent,
    p4Q2PZ37AUV_above_trace_zero d j hj]

def p4Q2PZ37AUV_sum (d : ℕ) (s : Finset ℕ) : AUVMat d d := ∑ j ∈ s, L d j
local notation "S" => p4Q2PZ37AUV_sum

theorem p4Q2PZ37AUV_sum_left (d j : ℕ) (s : Finset ℕ) :
    L d j*S d s = if j∈s then L d j else 0 := by
  unfold p4Q2PZ37AUV_sum
  rw [Finset.mul_sum]
  simp_rw [p4Q2PZ37AUU_channel_mul]
  by_cases hj : j∈s
  · rw [if_pos hj,Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro i hi hne
      rw [if_neg (Ne.symm hne)]
    · intro h
      exact (h hj).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j≠i := by
      intro h
      subst i
      exact hj hi
    rw [if_neg hne]

theorem p4Q2PZ37AUV_sum_idempotent (d : ℕ) (s : Finset ℕ) : S d s*S d s = S d s := by
  change (∑ j ∈ s, L d j)*S d s = ∑ j ∈ s, L d j
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [p4Q2PZ37AUV_sum_left,if_pos hj]

theorem p4Q2PZ37AUV_sum_symmetric (d : ℕ) (s : Finset ℕ) : (S d s).transpose = S d s := by
  unfold p4Q2PZ37AUV_sum
  rw [Matrix.transpose_sum]
  simp_rw [p4Q2PZ37AUS_channel_symmetric]

def p4Q2PZ37AUV_remainder (d : ℕ) : AUVMat d d := 1-S d (Finset.range (d+1))
local notation "R" => p4Q2PZ37AUV_remainder

theorem p4Q2PZ37AUV_remainder_idempotent (d : ℕ) : R d*R d = R d := by
  unfold p4Q2PZ37AUV_remainder
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    p4Q2PZ37AUV_sum_idempotent,sub_self,sub_zero]

theorem p4Q2PZ37AUV_remainder_symmetric (d : ℕ) : (R d).transpose = R d := by
  unfold p4Q2PZ37AUV_remainder
  rw [Matrix.transpose_sub,Matrix.transpose_one,p4Q2PZ37AUV_sum_symmetric]

theorem p4Q2PZ37AUV_remainder_trace (d : ℕ) : (R d).trace = 0 := by
  unfold p4Q2PZ37AUV_remainder p4Q2PZ37AUV_sum
  rw [Matrix.trace_sub,Matrix.trace_one,Matrix.trace_sum,p4Q2PZ37AUV_trace_budget,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  ring

theorem p4Q2PZ37AUV_remainder_zero (d : ℕ) : R d = 0 := by
  apply p4Q2PZ37AUP_energy_zero d
  rw [p4Q2PZ37AUV_remainder_symmetric,p4Q2PZ37AUV_remainder_idempotent,
    p4Q2PZ37AUV_remainder_trace]

theorem p4Q2PZ37AUV_complete (d : ℕ) : S d (Finset.range (d+1)) = 1 := by
  have h := p4Q2PZ37AUV_remainder_zero d
  change (1:AUVMat d d)-S d (Finset.range (d+1)) = 0 at h
  exact (sub_eq_zero.mp h).symm

theorem p4Q2PZ37AUV_decomposition (d : ℕ) (v : Word d → ℝ) :
    (∑ j ∈ Finset.range (d+1), (L d j).mulVec v) = v := by
  rw [← Matrix.sum_mulVec]
  change (S d (Finset.range (d+1))).mulVec v = v
  rw [p4Q2PZ37AUV_complete,Matrix.one_mulVec]

theorem p4Q2PZ37AUV_channel_on_component (d j k : ℕ) (v : Word d → ℝ) :
    (L d j).mulVec ((L d k).mulVec v) = if j=k then (L d k).mulVec v else 0 := by
  rw [Matrix.mulVec_mulVec,p4Q2PZ37AUU_channel_mul]
  split_ifs <;> simp

def p4Q2PZ37AUV_linear (d j : ℕ) : (Word d → ℝ) →ₗ[ℝ] (Word d → ℝ) :=
  Matrix.toLin' (L d j)
local notation "T" => p4Q2PZ37AUV_linear

def p4Q2PZ37AUV_range (d j : ℕ) : Submodule ℝ (Word d → ℝ) := LinearMap.range (T d j)
local notation "Ch" => p4Q2PZ37AUV_range

theorem p4Q2PZ37AUV_isProj (d j : ℕ) : LinearMap.IsProj (Ch d j) (T d j) where
  map_mem := fun x => ⟨x,rfl⟩
  map_id := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    change (L d j).mulVec y = x at hy
    change (L d j).mulVec x = x
    rw [← hy,Matrix.mulVec_mulVec,p4Q2PZ37AUU_channel_idempotent]

theorem p4Q2PZ37AUV_trace_rank (d j : ℕ) : (L d j).trace = ((L d j).rank : ℝ) := by
  calc
    _ = LinearMap.trace ℝ (Word d → ℝ) (T d j) := (Matrix.trace_toLin'_eq (L d j)).symm
    _ = (Module.finrank ℝ (Ch d j) : ℝ) := (p4Q2PZ37AUV_isProj d j).trace
    _ = _ := rfl

theorem p4Q2PZ37AUV_rank_budget (d : ℕ) :
    (∑ j ∈ Finset.range (d+1), (L d j).rank) = 4^d := by
  have h := p4Q2PZ37AUV_trace_budget d
  simp_rw [p4Q2PZ37AUV_trace_rank] at h
  exact_mod_cast h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_tracePoly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_tracePoly_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_channel_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_poly_eval_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_trace_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_above_trace_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_above_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_sum_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_sum_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_sum_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_remainder_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_remainder_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_remainder_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_remainder_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_decomposition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_channel_on_component
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_isProj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_trace_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUV_rank_budget
