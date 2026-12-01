import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalTensorHaarInvariantProjectorV5_PZ37AUJ
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.Enumerative.Catalan
import Mathlib.Tactic

/-! AUK R1A: exact rank/trace and fixed-space dimension of the actual
AUJ coordinate tensor-power Haar projector. Reuse AUG's factorial identity
and AUE's normalized moment, rather than postulating a representation count.
Transport the actual invariant range into the genuine Euclidean norm,
construct an orthonormal basis of that subspace, and record the original
projector columns as a spanning Gram family. No assertion that every
pairing is independent, no irreducible decomposition or worldsheet duality,
no uniform spectral or continuum mass gap. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "MatN" n => Matrix (Word n) (Word n) ℝ
local notation "P" => p4Q2PZ37AUJ_project
local notation "Fixed" => p4Q2PZ37AUJ_Fixed
local notation "PC" => p4Q2PZ37AUA_pairCount
local notation "NC" => p4Q2PZ37AUE_normalizedCount

def p4Q2PZ37AUK_linear (n : ℕ) : (Word n → ℝ) →ₗ[ℝ] (Word n → ℝ) :=
  Matrix.toLin' (P n)
local notation "T" => p4Q2PZ37AUK_linear

def p4Q2PZ37AUK_invariant (n : ℕ) : Submodule ℝ (Word n → ℝ) :=
  LinearMap.range (T n)
local notation "Inv" => p4Q2PZ37AUK_invariant

theorem p4Q2PZ37AUK_mem_invariant (n : ℕ) (x : Word n → ℝ) :
    x ∈ Inv n ↔ Fixed n x := by
  change (∃ y : Word n → ℝ, (P n).mulVec y = x) ↔ Fixed n x
  constructor
  · rintro ⟨y,rfl⟩
    exact p4Q2PZ37AUJ_project_image_fixed n y
  · intro hx
    exact ⟨x,p4Q2PZ37AUJ_fixed_project n x hx⟩

theorem p4Q2PZ37AUK_isProj (n : ℕ) : LinearMap.IsProj (Inv n) (T n) where
  map_mem := fun x => ⟨x,rfl⟩
  map_id := fun x hx =>
    p4Q2PZ37AUJ_fixed_project n x ((p4Q2PZ37AUK_mem_invariant n x).mp hx)

theorem p4Q2PZ37AUK_rank_finrank (n : ℕ) :
    (P n).rank = Module.finrank ℝ (Inv n) := rfl

theorem p4Q2PZ37AUK_trace_finrank (n : ℕ) :
    (P n).trace = (Module.finrank ℝ (Inv n) : ℝ) := by
  calc
    _ = LinearMap.trace ℝ (Word n → ℝ) (T n) :=
      (Matrix.trace_toLin'_eq (P n)).symm
    _ = _ := (p4Q2PZ37AUK_isProj n).trace

theorem p4Q2PZ37AUK_trace_rank (n : ℕ) :
    (P n).trace = ((P n).rank : ℝ) := by
  rw [p4Q2PZ37AUK_rank_finrank,p4Q2PZ37AUK_trace_finrank]

/-- The recursive pairing count is related to the actual Catalan number,
without introducing division in natural numbers. -/
theorem p4Q2PZ37AUK_pairCount_catalan (m : ℕ) :
    PC m * 2^m = catalan m * Nat.factorial (m+1) := by
  have hc := succ_mul_catalan_eq_centralBinom m
  change (m+1)*catalan m = (2*m).choose m at hc
  rw [two_mul] at hc
  have hf := Nat.add_choose_mul_factorial_mul_factorial m m
  rw [← hc] at hf
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m)
  calc
    _ = PC m*(2^m*Nat.factorial m) := by ring
    _ = Nat.factorial (m+m) := p4Q2PZ37AUG_pairCount_factorial m
    _ = ((m+1)*catalan m)*Nat.factorial m*Nat.factorial m := hf.symm
    _ = _ := by rw [Nat.factorial_succ m]; ring

theorem p4Q2PZ37AUK_normalized_catalan (m : ℕ) :
    NC m * (4:ℝ)^m = (catalan m : ℝ) := by
  have hc : (PC m : ℝ)*(2:ℝ)^m =
      (catalan m : ℝ)*(Nat.factorial (m+1) : ℝ) := by
    exact_mod_cast p4Q2PZ37AUK_pairCount_catalan m
  have h2 : (2:ℝ)^m ≠ 0 := by positivity
  have hf : (Nat.factorial (m+1) : ℝ) ≠ 0 := by positivity
  unfold p4Q2PZ37AUE_normalizedCount
  rw [div_mul_eq_mul_div]
  apply (div_eq_iff (mul_ne_zero h2 hf)).2
  calc
    _ = ((PC m : ℝ)*(2:ℝ)^m)*(2:ℝ)^m := by
      rw [show (4:ℝ)^m = (2:ℝ)^m*(2:ℝ)^m by rw [← mul_pow]; norm_num]
      ring
    _ = _ := by rw [hc]; ring

theorem p4Q2PZ37AUK_even_trace_catalan (m : ℕ) :
    (P (2*m)).trace = (4^m*catalan m : ℕ) := by
  rw [p4Q2PZ37AUJ_project_even_trace,two_mul,pow_add]
  calc
    _ = (4:ℝ)^m*(NC m*(4:ℝ)^m) := by ring
    _ = _ := by rw [p4Q2PZ37AUK_normalized_catalan]; norm_cast

theorem p4Q2PZ37AUK_even_rank (m : ℕ) :
    (P (2*m)).rank = 4^m*catalan m := by
  have h := p4Q2PZ37AUK_even_trace_catalan m
  rw [p4Q2PZ37AUK_trace_rank] at h
  exact_mod_cast h

theorem p4Q2PZ37AUK_even_dim (m : ℕ) :
    Module.finrank ℝ (Inv (2*m)) = 4^m*catalan m := by
  rw [← p4Q2PZ37AUK_rank_finrank,p4Q2PZ37AUK_even_rank]

theorem p4Q2PZ37AUK_odd_dim (n : ℕ) (hn : Odd n) :
    Module.finrank ℝ (Inv n) = 0 := by
  rw [← p4Q2PZ37AUK_rank_finrank,p4Q2PZ37AUJ_project_odd n hn,Matrix.rank_zero]

theorem p4Q2PZ37AUK_ambient_dim (n : ℕ) :
    Module.finrank ℝ (Word n → ℝ) = 4^n := by
  rw [Module.finrank_pi,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

theorem p4Q2PZ37AUK_even_fraction (m : ℕ) :
    (Module.finrank ℝ (Inv (2*m)) : ℝ) / (4:ℝ)^(2*m) = NC m := by
  rw [← p4Q2PZ37AUK_trace_finrank,p4Q2PZ37AUJ_project_even_trace]
  have h : (4:ℝ)^(2*m) ≠ 0 := by positivity
  exact (div_eq_iff h).2 (mul_comm _ _)

/-- The exact columns span the same fixed subspace, rather than an
unrelated space with equal cardinality. -/
theorem p4Q2PZ37AUK_column_span (n : ℕ) :
    Submodule.span ℝ (Set.range (P n).col) = Inv n :=
  (Matrix.range_mulVecLin (P n)).symm

theorem p4Q2PZ37AUK_column_fixed (n : ℕ) (j : Word n) :
    Fixed n ((P n).col j) := by
  apply (p4Q2PZ37AUK_mem_invariant n _).mp
  rw [← p4Q2PZ37AUK_column_span]
  exact Submodule.subset_span ⟨j,rfl⟩

theorem p4Q2PZ37AUK_column_gram (n : ℕ) (i j : Word n) :
    (∑ k : Word n, P n k i * P n k j) = P n i j := by
  have h : (P n).transpose * P n = P n := by
    rw [p4Q2PZ37AUJ_project_symmetric,p4Q2PZ37AUJ_project_idempotent]
  exact congrArg (fun A : MatN n => A i j) h

theorem p4Q2PZ37AUK_diagonal_nonneg (n : ℕ) (i : Word n) :
    0 ≤ P n i i := by
  rw [← p4Q2PZ37AUK_column_gram n i i]
  exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)

theorem p4Q2PZ37AUK_column_square_sum (n : ℕ) (i : Word n) :
    (∑ k : Word n, (P n k i)^2) = P n i i := by
  simpa only [pow_two] using p4Q2PZ37AUK_column_gram n i i

theorem p4Q2PZ37AUK_all_column_square_sum (n : ℕ) :
    (∑ i : Word n, ∑ k : Word n, (P n k i)^2) =
      (Module.finrank ℝ (Inv n) : ℝ) := by
  simp_rw [p4Q2PZ37AUK_column_square_sum]
  exact p4Q2PZ37AUK_trace_finrank n

/-- Equip the same invariant coordinate subspace with the actual L2
Euclidean inner product, not the supremum norm on the function type. -/
def p4Q2PZ37AUK_toEuclidean (n : ℕ) :
    (Word n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Word n) :=
  (WithLp.linearEquiv 2 ℝ (Word n → ℝ)).symm
local notation "E" => p4Q2PZ37AUK_toEuclidean

def p4Q2PZ37AUK_euclideanInvariant (n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Word n)) :=
  (Inv n).map (E n).toLinearMap
local notation "EInv" => p4Q2PZ37AUK_euclideanInvariant

theorem p4Q2PZ37AUK_euclidean_dim (n : ℕ) :
    Module.finrank ℝ (EInv n) = Module.finrank ℝ (Inv n) :=
  (E n).finrank_map_eq (Inv n)

theorem p4Q2PZ37AUK_euclidean_even_dim (m : ℕ) :
    Module.finrank ℝ (EInv (2*m)) = 4^m*catalan m := by
  rw [p4Q2PZ37AUK_euclidean_dim,p4Q2PZ37AUK_even_dim]

theorem p4Q2PZ37AUK_euclidean_mem (n : ℕ) (x : EuclideanSpace ℝ (Word n)) :
    x ∈ EInv n ↔ Fixed n ((E n).symm x) := by
  constructor
  · rintro ⟨y,hy,he⟩
    change E n y = x at he
    rw [← he,LinearEquiv.symm_apply_apply]
    exact (p4Q2PZ37AUK_mem_invariant n y).mp hy
  · intro hx
    exact ⟨(E n).symm x,(p4Q2PZ37AUK_mem_invariant n _).mpr hx,
      (E n).apply_symm_apply x⟩

/-- An actual orthonormal basis of the same invariant subspace.
It is noncomputably selected, not an explicit pairing/irrep basis. -/
def p4Q2PZ37AUK_orthonormalBasis (n : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (EInv n))) ℝ (EInv n) :=
  stdOrthonormalBasis ℝ (EInv n)
local notation "B" => p4Q2PZ37AUK_orthonormalBasis

def p4Q2PZ37AUK_basisVector (n : ℕ) (a : Fin (Module.finrank ℝ (EInv n))) :
    Word n → ℝ :=
  (E n).symm ((B n a : EInv n) : EuclideanSpace ℝ (Word n))
local notation "BV" => p4Q2PZ37AUK_basisVector

theorem p4Q2PZ37AUK_basis_fixed (n : ℕ) (a : Fin (Module.finrank ℝ (EInv n))) :
    Fixed n (BV n a) :=
  (p4Q2PZ37AUK_euclidean_mem n _).mp (B n a).property

theorem p4Q2PZ37AUK_basis_gram (n : ℕ)
    (a b : Fin (Module.finrank ℝ (EInv n))) :
    (∑ k : Word n, BV n a k * BV n b k) = if a = b then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (B n).orthonormal) a b
  change inner ℝ ((B n a : EInv n) : EuclideanSpace ℝ (Word n))
    ((B n b : EInv n) : EuclideanSpace ℝ (Word n)) = _ at h
  rw [PiLp.inner_apply] at h
  simpa only [realScalarInner_eq_mul,p4Q2PZ37AUK_basisVector,
    p4Q2PZ37AUK_toEuclidean,LinearEquiv.symm_symm,WithLp.coe_linearEquiv] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_mem_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_isProj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_rank_finrank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_trace_finrank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_trace_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_pairCount_catalan
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_normalized_catalan
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_even_trace_catalan
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_even_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_even_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_odd_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_ambient_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_even_fraction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_column_span
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_column_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_column_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_diagonal_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_column_square_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_all_column_square_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_toEuclidean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_euclideanInvariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_euclidean_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_euclidean_even_dim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_euclidean_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_orthonormalBasis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_basisVector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_basis_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUK_basis_gram
