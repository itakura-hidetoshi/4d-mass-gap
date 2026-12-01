import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGeneralHaarPolynomialConvolutionV5_PZ37AUT
import Mathlib.Tactic

/-! UNTESTED AUU candidate. Orthogonal completeness of the finite radial
polynomial filtration and full translated Haar character convolution.
The construction uses the original SU(2) measure and exact AUT kernel;
no Peter--Weyl completeness on noncentral functions is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Polynomial
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "eta" => normalizedCompactHaar G
local notation "ip" => inner ℝ
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "H" => p4Q2PZ37AUS_haarPoly
local notation "U" => p4Q2PZ37AUS_poly
local notation "K" => p4Q2PZ37AUT_convolutionPoly
local notation "ch" => p4Q2PZ37AUS_character
local notation "w" => p4Q2PZ37AUS_weight
local notation "L" => p4Q2PZ37AUS_channel
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

theorem p4Q2PZ37AUU_topCoeff (n : ℕ) : (U n).coeff n = (2:ℝ)^n := by
  calc
    _ = (U n).coeff (U n).natDegree := by rw [p4Q2PZ37AUT_chebyshev_degree]
    _ = (U n).leadingCoeff := rfl
    _ = _ := p4Q2PZ37AUT_chebyshev_leading n

theorem p4Q2PZ37AUU_peel (p : Polynomial ℝ) (n : ℕ) (hp : p.natDegree ≤ n+1) :
    (p-C (p.coeff (n+1)/(2:ℝ)^(n+1))*U (n+1)).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
  by_cases he : k=n+1
  · subst k
    rw [p4Q2PZ37AUU_topCoeff,div_mul_cancel₀ _ (by positivity : (2:ℝ)^(n+1) ≠ 0),sub_self]
  · have hlt : n+1<k := by omega
    have hu : (U (n+1)).natDegree < k := by
      rw [p4Q2PZ37AUT_chebyshev_degree]
      exact hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hu,mul_zero,sub_zero]

theorem p4Q2PZ37AUU_span (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ n) :
    ∃ b : ℕ → ℝ, p = ∑ j ∈ Finset.range (n+1), C (b j)*U j := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0, ?_⟩
    simpa [p4Q2PZ37AUS_poly_zero] using Polynomial.eq_C_of_natDegree_le_zero hp
  | succ n ih =>
    let c : ℝ := p.coeff (n+1)/(2:ℝ)^(n+1)
    let q : Polynomial ℝ := p-C c*U (n+1)
    have hq : q.natDegree ≤ n := p4Q2PZ37AUU_peel p n hp
    obtain ⟨b,hb⟩ := ih q hq
    have hsplit : p = q+C c*U (n+1) := by
      dsimp only [q]
      ring
    refine ⟨fun j => if j=n+1 then c else b j, ?_⟩
    rw [Finset.sum_range_succ]
    have hs : (∑ j ∈ Finset.range (n+1), C (if j=n+1 then c else b j)*U j) =
        ∑ j ∈ Finset.range (n+1), C (b j)*U j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hne : j ≠ n+1 := by omega
      rw [if_neg hne]
    change p = (∑ j ∈ Finset.range (n+1), C (if j=n+1 then c else b j)*U j) +
      C (if n+1=n+1 then c else b (n+1))*U (n+1)
    rw [hs,if_pos rfl,← hb]
    exact hsplit

private theorem auu_haar_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    H (∑ i ∈ s, f i) = ∑ i ∈ s, H (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [p4Q2PZ37AUS_haar_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,p4Q2PZ37AUS_haar_add,ih,Finset.sum_insert hi]

theorem p4Q2PZ37AUU_basisPair (n j : ℕ) (c : ℝ) :
    H ((C c*U n)*U j) = if n=j then c else 0 := by
  rw [mul_assoc,p4Q2PZ37AUS_haar_C_mul,p4Q2PZ37AUS_poly_orthonormal]
  split_ifs <;> simp

theorem p4Q2PZ37AUU_pairing_expansion (s : Finset ℕ) (b : ℕ → ℝ) (j : ℕ) :
    H ((∑ i ∈ s, C (b i)*U i)*U j) = if j∈s then b j else 0 := by
  rw [Finset.sum_mul,auu_haar_sum]
  simp_rw [p4Q2PZ37AUU_basisPair]
  by_cases hj : j∈s
  · rw [if_pos hj,Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro i _hi hne
      rw [if_neg hne]
    · intro h
      exact (h hj).elim
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ j := by
      intro h
      subst i
      exact hj hi
    rw [if_neg hne]

/-- Exact orthogonal expansion, not a density or asymptotic claim. -/
theorem p4Q2PZ37AUU_expansion (n : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ n) :
    p = ∑ j ∈ Finset.range (n+1), C (H (p*U j))*U j := by
  obtain ⟨b,hb⟩ := p4Q2PZ37AUU_span n p hp
  calc
    p = ∑ j ∈ Finset.range (n+1), C (b j)*U j := hb
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have he : H (p*U j) = b j := by
        rw [hb,p4Q2PZ37AUU_pairing_expansion,if_pos hj]
      rw [he]

theorem p4Q2PZ37AUU_orthogonal_above (n j : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ n) (hj : n<j) : H (p*U j) = 0 := by
  obtain ⟨b,hb⟩ := p4Q2PZ37AUU_span n p hp
  have hnot : j∉Finset.range (n+1) := by
    intro hm
    have hh := Finset.mem_range.mp hm
    omega
  rw [hb,p4Q2PZ37AUU_pairing_expansion,if_neg hnot]

theorem p4Q2PZ37AUU_convolution_comm_eval (p q : Polynomial ℝ) (t : G) :
    (K p q).eval (chi t) = (K q p).eval (chi t) := by
  have ht : chi t = ip (V 1) (V t) := by
    simpa only [inv_one,one_mul] using p4Q2PZ37ATU_relative_inner (1:G) t
  have ht' : chi t = ip (V t) (V 1) := by rw [ht,real_inner_comm]
  calc
    _ = ∫ g : G, p.eval (ip (V 1) (V g))*q.eval (ip (V t) (V g)) ∂eta := by
      rw [ht,p4Q2PZ37AUT_convolution_pair_eval p q (V 1) (V t)
        (p4Q2PZ37AUT_unit_inner 1) (p4Q2PZ37AUT_unit_inner t)]
    _ = ∫ g : G, q.eval (ip (V t) (V g))*p.eval (ip (V 1) (V g)) ∂eta := by
      apply integral_congr_ae
      exact ae_of_all _ (fun g => mul_comm _ _)
    _ = _ := by
      rw [ht',p4Q2PZ37AUT_convolution_pair_eval q p (V t) (V 1)
        (p4Q2PZ37AUT_unit_inner t) (p4Q2PZ37AUT_unit_inner 1)]

/-- The fixed FIRST argument is the kernel, so AUT's bound on the
SECOND argument preserves the input degree filtration. -/
theorem p4Q2PZ37AUU_pairing_fixed_kernel (p q r : Polynomial ℝ) :
    H (K q p*r) = H (p*K q r) := by
  calc
    _ = H (K p q*r) := by
      unfold p4Q2PZ37AUS_haarPoly
      simp only [Polynomial.eval_mul,p4Q2PZ37AUU_convolution_comm_eval q p]
    _ = H (p*K r q) := p4Q2PZ37AUT_convolution_pairing_symmetric p q r
    _ = _ := by
      unfold p4Q2PZ37AUS_haarPoly
      simp only [Polynomial.eval_mul,p4Q2PZ37AUU_convolution_comm_eval r q]

theorem p4Q2PZ37AUU_convolution_diagonal (m n : ℕ) :
    K (U m) (U n) = C (H (K (U m) (U n)*U n))*U n := by
  have hd : (K (U m) (U n)).natDegree ≤ n :=
    p4Q2PZ37AUT_character_convolution_degree m n
  calc
    _ = ∑ j ∈ Finset.range (n+1), C (H (K (U m) (U n)*U j))*U j :=
      p4Q2PZ37AUU_expansion n _ hd
    _ = _ := by
      rw [Finset.sum_eq_single n]
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        have hlt : j<n := by omega
        have hz : H (K (U m) (U n)*U j) = 0 := by
          rw [p4Q2PZ37AUU_pairing_fixed_kernel (U n) (U m) (U j),mul_comm (U n)]
          exact p4Q2PZ37AUU_orthogonal_above j n _
            (p4Q2PZ37AUT_character_convolution_degree m j) hlt
        rw [hz,Polynomial.C_0,zero_mul]
      · intro h
        exact (h (Finset.mem_range.mpr (by omega))).elim

theorem p4Q2PZ37AUU_character_convolution (m n : ℕ) (t : G) :
    (∫ g : G, ch m g*ch n (g⁻¹*t) ∂eta) =
      if m=n then ch n t/((n:ℝ)+1) else 0 := by
  let c : ℝ := H (K (U m) (U n)*U n)
  have hd : K (U m) (U n) = C c*U n := p4Q2PZ37AUU_convolution_diagonal m n
  have he : c*((n:ℝ)+1) = if m=n then 1 else 0 := by
    calc
      _ = (K (U m) (U n)).eval (chi 1) := by
        rw [hd,Polynomial.eval_mul,Polynomial.eval_C]
        change c*((n:ℝ)+1) = c*ch n 1
        rw [p4Q2PZ37AUS_character_at_one]
      _ = _ := by
        rw [p4Q2PZ37AUT_convolution_eval]
        change (∫ g : G, ch m g*ch n (g⁻¹*1) ∂eta) = _
        simp only [mul_one,p4Q2PZ37AUS_character_inv,p4Q2PZ37AUS_character_orthonormal]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  have hc : c = (if m=n then (1:ℝ) else 0)/((n:ℝ)+1) := (eq_div_iff hn).2 he
  calc
    _ = (K (U m) (U n)).eval (chi t) :=
      (p4Q2PZ37AUT_convolution_eval (U m) (U n) t).symm
    _ = c*ch n t := by
      rw [hd,Polynomial.eval_mul,Polynomial.eval_C]
      rfl
    _ = _ := by
      rw [hc]
      split_ifs <;> ring

theorem p4Q2PZ37AUU_weight_convolution (m n : ℕ) (t : G) :
    (∫ g : G, w m g*w n (g⁻¹*t) ∂eta) = if m=n then w n t else 0 := by
  calc
    _ = (((m:ℝ)+1)*((n:ℝ)+1))*(∫ g : G, ch m g*ch n (g⁻¹*t) ∂eta) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change ((m:ℝ)+1)*ch m g*(((n:ℝ)+1)*ch n (g⁻¹*t)) = _
      ring
    _ = _ := by
      rw [p4Q2PZ37AUU_character_convolution]
      split_ifs with h
      · subst m
        unfold p4Q2PZ37AUS_weight
        have hn : (n:ℝ)+1 ≠ 0 := by positivity
        field_simp [hn]
      · ring

theorem p4Q2PZ37AUU_channel_mul (d m n : ℕ) :
    L d m*L d n = if m=n then L d n else 0 :=
  p4Q2PZ37AUS_channel_mul_of_convolution d m n (p4Q2PZ37AUU_weight_convolution m n)

theorem p4Q2PZ37AUU_channel_idempotent (d n : ℕ) : L d n*L d n = L d n := by
  rw [p4Q2PZ37AUU_channel_mul,if_pos rfl]

theorem p4Q2PZ37AUU_channel_orthogonal (d m n : ℕ) (h : m≠n) : L d m*L d n = 0 := by
  rw [p4Q2PZ37AUU_channel_mul,if_neg h]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_topCoeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_peel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_span
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_basisPair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_pairing_expansion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_expansion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_orthogonal_above
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_convolution_comm_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_pairing_fixed_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_convolution_diagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_character_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_weight_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_channel_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_channel_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUU_channel_orthogonal
