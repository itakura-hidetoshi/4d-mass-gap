import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalAllDegreeTensorProjectionCompletenessV5_PZ37AUV
import Mathlib.Tactic

/-! AUZ R1A candidate: genuine normalized Haar triple-character selection.
The product formula follows from the certified Chebyshev recurrence; no
irreducible classification, Clebsch--Gordan isomorphism, or real/complex
multiplicity identification is assumed. The resulting integer labels are
twice-spin labels, not dimensions of real irreducible summands. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Polynomial
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "eta" => normalizedCompactHaar G
local notation "U" => p4Q2PZ37AUS_poly
local notation "H" => p4Q2PZ37AUS_haarPoly
local notation "ch" => p4Q2PZ37AUS_character
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

/-- Transfer the recurrence across the two polynomial factors. -/
theorem p4Q2PZ37AUZ_product_difference (m n : ℕ) :
    U (m+1)*U (n+1)-U m*U n = U (m+n+2) := by
  induction m generalizing n with
  | zero =>
    simp only [Nat.zero_add,p4Q2PZ37AUS_poly_one,p4Q2PZ37AUS_poly_zero,one_mul]
    exact (p4Q2PZ37AUS_poly_recurrence n).symm
  | succ m ih =>
    change U (m+2)*U (n+1)-U (m+1)*U n = U (m+1+n+2)
    calc
      _ = U (m+1)*U (n+2)-U m*U (n+1) := by
        rw [p4Q2PZ37AUS_poly_recurrence m,p4Q2PZ37AUS_poly_recurrence n]
        ring
      _ = _ := by
        have h := ih (n+1)
        rw [show m+(n+1)+2 = m+1+n+2 by omega] at h
        exact h

/-- Telescope without truncated subtraction in the summation index. -/
theorem p4Q2PZ37AUZ_product_offset (m d : ℕ) :
    U m*U (m+d) = ∑ r ∈ Finset.range (m+1), U (d+2*r) := by
  induction m with
  | zero => simp [p4Q2PZ37AUS_poly_zero]
  | succ m ih =>
    change U (m+1)*U (m+1+d) = ∑ r ∈ Finset.range (m+1+1), U (d+2*r)
    rw [show m+1+d = m+d+1 by omega,Finset.sum_range_succ,← ih]
    have h := p4Q2PZ37AUZ_product_difference m (m+d)
    rw [show m+(m+d)+2 = d+2*(m+1) by omega] at h
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- The ascending labels are |m-n|, |m-n|+2, ..., m+n. -/
theorem p4Q2PZ37AUZ_product (m n : ℕ) :
    U m*U n = ∑ r ∈ Finset.range (min m n+1), U (max m n-min m n+2*r) := by
  by_cases h : m ≤ n
  · rw [Nat.min_eq_left h,Nat.max_eq_right h]
    have e : m+(n-m) = n := by omega
    simpa only [e] using p4Q2PZ37AUZ_product_offset m (n-m)
  · have h' : n ≤ m := by omega
    rw [Nat.min_eq_right h',Nat.max_eq_left h',mul_comm (U m) (U n)]
    have e : n+(m-n) = m := by omega
    simpa only [e] using p4Q2PZ37AUZ_product_offset n (m-n)

def p4Q2PZ37AUZ_fusion (m n l : ℕ) : Prop :=
  ∃ r : ℕ, r ≤ min m n ∧ l = max m n-min m n+2*r
local notation "F" => p4Q2PZ37AUZ_fusion

theorem p4Q2PZ37AUZ_fusion_comm (m n l : ℕ) : F m n l ↔ F n m l := by
  unfold p4Q2PZ37AUZ_fusion
  rw [min_comm m n,max_comm m n]

private theorem auz_ordered_iff (m n l : ℕ) (h : m ≤ n) :
    (∃ r : ℕ, r ≤ m ∧ l = n-m+2*r) ↔
      m ≤ n+l ∧ n ≤ m+l ∧ l ≤ m+n ∧ Even (m+n+l) := by
  constructor
  · rintro ⟨r,hr,hl⟩
    refine ⟨by omega,by omega,by omega,?_⟩
    exact ⟨n+r,by omega⟩
  · rintro ⟨ha,hb,hc,⟨q,hq⟩⟩
    refine ⟨q-n,?_,?_⟩ <;> omega

theorem p4Q2PZ37AUZ_fusion_iff_triangle (m n l : ℕ) : F m n l ↔
    m ≤ n+l ∧ n ≤ m+l ∧ l ≤ m+n ∧ Even (m+n+l) := by
  unfold p4Q2PZ37AUZ_fusion
  by_cases h : m ≤ n
  · rw [Nat.min_eq_left h,Nat.max_eq_right h]
    exact auz_ordered_iff m n l h
  · have h' : n ≤ m := by omega
    rw [Nat.min_eq_right h',Nat.max_eq_left h']
    have hs := auz_ordered_iff n m l h'
    constructor
    · intro hf
      obtain ⟨ha,hb,hc,hd⟩ := hs.mp hf
      refine ⟨hb,ha,by omega,?_⟩
      simpa only [Nat.add_comm n m] using hd
    · rintro ⟨ha,hb,hc,hd⟩
      apply hs.mpr
      refine ⟨hb,ha,by omega,?_⟩
      simpa only [Nat.add_comm m n] using hd

private theorem auz_haar_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    H (∑ i ∈ s, f i) = ∑ i ∈ s, H (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p4Q2PZ37AUS_haar_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,p4Q2PZ37AUS_haar_add,ih,Finset.sum_insert hi]

/-- Haar triple selection is derived from polynomial multiplication and
certified Haar orthonormality, not from a presumed representation split. -/
theorem p4Q2PZ37AUZ_triple_poly (m n l : ℕ) :
    H (U m*U n*U l) = if F m n l then 1 else 0 := by
  rw [p4Q2PZ37AUZ_product m n,Finset.sum_mul,auz_haar_sum]
  simp_rw [p4Q2PZ37AUS_poly_orthonormal]
  by_cases h : F m n l
  · rw [if_pos h]
    obtain ⟨r,hr,hl⟩ := h
    have hm : r ∈ Finset.range (min m n+1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single r]
    · rw [← hl,if_pos rfl]
    · intro i _hi hne
      have hdiff : max m n-min m n+2*i ≠ l := by omega
      rw [if_neg hdiff]
    · intro hnot
      exact (hnot hm).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro r hr
    have hr' := Finset.mem_range.mp hr
    have hdiff : max m n-min m n+2*r ≠ l := by
      intro he
      exact h ⟨r,by omega,he.symm⟩
    rw [if_neg hdiff]

theorem p4Q2PZ37AUZ_triple_haar (m n l : ℕ) :
    (∫ g : G, ch m g*ch n g*ch l g ∂eta) = if F m n l then 1 else 0 := by
  have h := p4Q2PZ37AUZ_triple_poly m n l
  unfold p4Q2PZ37AUS_haarPoly at h
  simp only [Polynomial.eval_mul] at h
  exact h

theorem p4Q2PZ37AUZ_triple_haar_triangle (m n l : ℕ) :
    (∫ g : G, ch m g*ch n g*ch l g ∂eta) =
      if m ≤ n+l ∧ n ≤ m+l ∧ l ≤ m+n ∧ Even (m+n+l) then 1 else 0 := by
  simp only [p4Q2PZ37AUZ_triple_haar,p4Q2PZ37AUZ_fusion_iff_triangle]

/-- Dimension identity for complex character labels; it is not a claim
that the original real isotypic blocks have dimension j+1. -/
theorem p4Q2PZ37AUZ_dimension_budget (m n : ℕ) :
    (∑ r ∈ Finset.range (min m n+1), (max m n-min m n+2*r+1)) = (m+1)*(n+1) := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval 1) (p4Q2PZ37AUZ_product m n)
  simp only [Polynomial.eval_mul,Polynomial.eval_finset_sum,p4Q2PZ37AUV_poly_eval_one] at h
  exact_mod_cast h.symm

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_product_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_product_offset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_fusion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_fusion_comm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_fusion_iff_triangle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_triple_poly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_triple_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_triple_haar_triangle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUZ_dimension_budget
