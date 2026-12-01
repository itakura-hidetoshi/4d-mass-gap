import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalAllDegreeHaarCharacterV5_PZ37AUS
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

/-! AUT: exact all-degree translated radial polynomial convolution on
the original SU(2) Haar root. Compare coefficients of the genuine
mixed moment polynomial in AUE against a quadratic Gram polynomial
over the polynomial ring. Prove preservation of the degree filtration
and symmetry of the genuine integral pairing. No replacement measure,
unproved representation classification or physical mass gap. -/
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
local notation "M" => p4Q2PZ37AUD_moment
local notation "MP" => p4Q2PZ37AUE_momentPoly
local notation "Cm" => p4Q2PZ37AUE_unitMoment
local notation "H" => p4Q2PZ37AUS_haarPoly
local notation "U" => p4Q2PZ37AUS_poly
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private theorem aut_linear_cont (a : E4) :
    Continuous (fun g : G => ip a (V g)) :=
  continuous_const.inner
    (continuous_subtype_val.comp p4Q2PZ37ADU_originalSU2ToSphere_continuous)
private theorem aut_chi_cont : Continuous chi :=
  continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)
private theorem aut_eval_cont (p : Polynomial ℝ) : Continuous (fun g : G => p.eval (chi g)) :=
  p.continuous.comp aut_chi_cont
private theorem aut_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37AUT_unit_inner (g : G) : ip (V g) (V g) = 1 := by
  rw [real_inner_self_eq_norm_sq,p4Q2PZ37ADR_originalFourCoordinates_norm_sq_one]

theorem p4Q2PZ37AUT_unit_pair_norm_sq (a b : E4)
    (ha : ip a a = 1) (hb : ip b b = 1) (t : ℝ) :
    ‖a+t • b‖^2 = 1+2*ip a b*t+t^2 := by
  have hba : ip b a = ip a b := by rw [real_inner_comm a b]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,ha,hb,hba]
  ring

theorem p4Q2PZ37AUT_even_moment_poly (m : ℕ) (a b : E4)
    (ha : ip a a = 1) (hb : ip b b = 1) :
    MP (2*m) a b = C (Cm m)*(1+C (2*ip a b)*X+X^2)^m := by
  apply Polynomial.funext
  intro t
  rw [p4Q2PZ37AUE_momentPoly_eval,p4Q2PZ37AUD_moment_radial,pow_mul,
    p4Q2PZ37AUT_unit_pair_norm_sq a b ha hb t]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_X]
  change (1+2*ip a b*t+t^2)^m*Cm m = Cm m*(1+2*ip a b*t+t^2)^m
  exact mul_comm _ _

theorem p4Q2PZ37AUT_odd_moment_poly (n : ℕ) (a b : E4) (hn : Odd n) :
    MP n a b = 0 := by
  have h (g : G) : chi g = ip (V 1) (V g) := by
    simpa only [inv_one,one_mul] using p4Q2PZ37ATU_relative_inner (1:G) g
  have hz : M n (V 1) = 0 := by
    unfold p4Q2PZ37AUD_moment
    simp_rw [← h]
    exact p4Q2PZ37AUS_moment_odd n hn
  apply Polynomial.funext
  intro t
  rw [p4Q2PZ37AUE_momentPoly_eval,p4Q2PZ37AUD_moment_radial,hz,mul_zero,Polynomial.eval_zero]

/-- The outer indeterminate is the polarization variable, the inner
one is the Gram coordinate. Its outer k-th coefficient has degree <= k. -/
def p4Q2PZ37AUT_gramPower (m : ℕ) : Polynomial (Polynomial ℝ) :=
  (1+C (C (2:ℝ)*X)*X+X^2)^m
local notation "Q" => p4Q2PZ37AUT_gramPower

theorem p4Q2PZ37AUT_gram_coeff_eval (m k : ℕ) (x : ℝ) :
    ((Q m).coeff k).eval x = ((1+C (2*x)*X+X^2 : Polynomial ℝ)^m).coeff k := by
  have hm : (Q m).map (Polynomial.evalRingHom x) =
      (1+C (2*x)*X+X^2 : Polynomial ℝ)^m := by
    unfold p4Q2PZ37AUT_gramPower
    simp [Polynomial.coe_evalRingHom]
  change Polynomial.evalRingHom x ((Q m).coeff k) = _
  rw [← Polynomial.coeff_map,hm]

theorem p4Q2PZ37AUT_gram_coeff_degree (m k : ℕ) :
    ((Q m).coeff k).natDegree ≤ k := by
  induction m generalizing k with
  | zero =>
    unfold p4Q2PZ37AUT_gramPower
    rw [pow_zero,Polynomial.coeff_one]
    split_ifs <;> simp
  | succ m ih =>
    have he : Q (m+1) = Q m+(Q m*C (C (2:ℝ)*X))*X^1+Q m*X^2 := by
      unfold p4Q2PZ37AUT_gramPower
      rw [pow_succ]
      ring
    rw [he,Polynomial.coeff_add,Polynomial.coeff_add,
      Polynomial.coeff_mul_X_pow',Polynomial.coeff_mul_X_pow']
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le (ih k)
      split_ifs with hk
      · rw [Polynomial.coeff_mul_C]
        have hc : (C (2:ℝ)*X : Polynomial ℝ).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        exact Polynomial.natDegree_mul_le.trans (by have h := ih (k-1); omega)
      · simp
    · split_ifs with hk
      · exact (ih (k-2)).trans (Nat.sub_le _ _)
      · simp

/-- Genuine two-power mixed moment, as a polynomial in the unit
vectors' inner product. Only an even total degree contributes. -/
def p4Q2PZ37AUT_mixedPower (r s : ℕ) : Polynomial ℝ :=
  if Even (r+s) then
    C (Cm ((r+s)/2)/((r+s).choose s : ℝ))*((Q ((r+s)/2)).coeff s)
  else 0
local notation "B" => p4Q2PZ37AUT_mixedPower

theorem p4Q2PZ37AUT_mixedPower_degree (r s : ℕ) : (B r s).natDegree ≤ s := by
  unfold p4Q2PZ37AUT_mixedPower
  split_ifs
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      (p4Q2PZ37AUT_gram_coeff_degree _ _)
  · simp

theorem p4Q2PZ37AUT_mixedPower_eval (r s : ℕ) (a b : E4)
    (ha : ip a a = 1) (hb : ip b b = 1) :
    (B r s).eval (ip a b) =
      ∫ g : G, (ip a (V g))^r*(ip b (V g))^s ∂eta := by
  have hks : s ≤ r+s := by omega
  have hnz : ((r+s).choose s : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos hks))
  have hsub : r+s-s = r := by omega
  by_cases he : Even (r+s)
  · unfold p4Q2PZ37AUT_mixedPower
    rw [if_pos he]
    obtain ⟨m,hm⟩ := he
    have hn : r+s = 2*m := by omega
    have hd : (r+s)/2 = m := by omega
    rw [hd,Polynomial.eval_mul,Polynomial.eval_C,p4Q2PZ37AUT_gram_coeff_eval]
    have h := congrArg (fun p : Polynomial ℝ => p.coeff s)
      (p4Q2PZ37AUT_even_moment_poly m a b ha hb)
    change (MP (2*m) a b).coeff s =
      (C (Cm m)*(1+C (2*ip a b)*X+X^2)^m).coeff s at h
    rw [Polynomial.coeff_C_mul,← hn,p4Q2PZ37AUE_momentPoly_coeff _ _ _ _ hks,
      p4Q2PZ37AUE_mixed,hsub] at h
    field_simp [hnz]
    nlinarith only [h]
  · have ho : Odd (r+s) := (Nat.even_or_odd (r+s)).resolve_left he
    have h := congrArg (fun p : Polynomial ℝ => p.coeff s)
      (p4Q2PZ37AUT_odd_moment_poly (r+s) a b ho)
    change (MP (r+s) a b).coeff s = (0:Polynomial ℝ).coeff s at h
    rw [Polynomial.coeff_zero,p4Q2PZ37AUE_momentPoly_coeff _ _ _ _ hks,
      p4Q2PZ37AUE_mixed,hsub] at h
    unfold p4Q2PZ37AUT_mixedPower
    rw [if_neg he,Polynomial.eval_zero]
    exact ((mul_eq_zero.mp h).resolve_left hnz).symm

/-- Convolution on the radial polynomial ring. Each monomial
uses the exact original mixed Haar integral, not a truncation. -/
def p4Q2PZ37AUT_convolutionPoly (p q : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ p.support, ∑ j ∈ q.support, C (p.coeff i*q.coeff j)*B i j
local notation "K" => p4Q2PZ37AUT_convolutionPoly

theorem p4Q2PZ37AUT_convolution_degree (p q : Polynomial ℝ) :
    (K p q).natDegree ≤ q.natDegree := by
  unfold p4Q2PZ37AUT_convolutionPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((p4Q2PZ37AUT_mixedPower_degree i j).trans (Polynomial.le_natDegree_of_mem_supp j hj))

theorem p4Q2PZ37AUT_convolution_pair_eval (p q : Polynomial ℝ) (a b : E4)
    (ha : ip a a = 1) (hb : ip b b = 1) :
    (K p q).eval (ip a b) =
      ∫ g : G, p.eval (ip a (V g))*q.eval (ip b (V g)) ∂eta := by
  let F (i j : ℕ) (g : G) : ℝ :=
    (p.coeff i*q.coeff j)*((ip a (V g))^i*(ip b (V g))^j)
  have hF (i j : ℕ) : Integrable (F i j) eta :=
    aut_integrable (continuous_const.mul (((aut_linear_cont a).pow i).mul
      ((aut_linear_cont b).pow j)))
  have hI (i : ℕ) : Integrable (fun g : G => ∑ j ∈ q.support, F i j g) eta :=
    integrable_finset_sum _ (fun j _ => hF i j)
  calc
    _ = ∑ i ∈ p.support, ∑ j ∈ q.support, ∫ g : G, F i j g ∂eta := by
      unfold p4Q2PZ37AUT_convolutionPoly
      simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [p4Q2PZ37AUT_mixedPower_eval i j a b ha hb]
      simp only [F,integral_const_mul]
    _ = ∑ i ∈ p.support, ∫ g : G, ∑ j ∈ q.support, F i j g ∂eta := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (integral_finset_sum _ (fun j _ => hF i j)).symm
    _ = ∫ g : G, ∑ i ∈ p.support, ∑ j ∈ q.support, F i j g ∂eta :=
      (integral_finset_sum _ (fun i _ => hI i)).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      have hp : p.eval (ip a (V g)) =
          ∑ i ∈ p.support, p.coeff i*(ip a (V g))^i := by
        rw [Polynomial.eval_eq_sum]
        rfl
      have hq : q.eval (ip b (V g)) =
          ∑ j ∈ q.support, q.coeff j*(ip b (V g))^j := by
        rw [Polynomial.eval_eq_sum]
        rfl
      change (∑ i ∈ p.support, ∑ j ∈ q.support, F i j g) =
        p.eval (ip a (V g))*q.eval (ip b (V g))
      rw [hp,hq,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [F]
      ring

theorem p4Q2PZ37AUT_convolution_eval (p q : Polynomial ℝ) (t : G) :
    (K p q).eval (chi t) =
      ∫ g : G, p.eval (chi g)*q.eval (chi (g⁻¹*t)) ∂eta := by
  have h1 (g : G) : chi g = ip (V 1) (V g) := by
    simpa only [inv_one,one_mul] using p4Q2PZ37ATU_relative_inner (1:G) g
  have h2 (g : G) : ip (V t) (V g) = chi (g⁻¹*t) := by
    rw [p4Q2PZ37ATU_relative_inner]
    exact real_inner_comm _ _
  rw [h1 t,p4Q2PZ37AUT_convolution_pair_eval p q (V 1) (V t)
    (p4Q2PZ37AUT_unit_inner 1) (p4Q2PZ37AUT_unit_inner t)]
  simp_rw [← h1,h2]

/-- Self-adjointness of the convolution with a fixed radial kernel
in the genuine normalized Haar pairing. Fubini is justified by
compactness and continuity, not a formal exchange of sums. -/
theorem p4Q2PZ37AUT_convolution_pairing_symmetric (p q r : Polynomial ℝ) :
    H (K p q*r) = H (p*K r q) := by
  unfold p4Q2PZ37AUS_haarPoly
  simp only [Polynomial.eval_mul,p4Q2PZ37AUT_convolution_eval]
  let F : G×G → ℝ := fun z => p.eval (chi z.1)*q.eval (chi (z.1⁻¹*z.2))*r.eval (chi z.2)
  have hcont : Continuous F :=
    ((aut_eval_cont p).comp continuous_fst).mul
      ((aut_eval_cont q).comp (continuous_fst.inv.mul continuous_snd)) |>.mul
        ((aut_eval_cont r).comp continuous_snd)
  have hInt : Integrable F (Measure.prod eta eta) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ t : G, ∫ g : G, F (g,t) ∂eta ∂eta := by
      simp only [F,integral_mul_const]
    _ = ∫ g : G, ∫ t : G, F (g,t) ∂eta ∂eta :=
      (integral_integral_swap hInt).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (∫ t : G, F (g,t) ∂eta) =
        p.eval (chi g)*(∫ t : G, r.eval (chi t)*q.eval (chi (t⁻¹*g)) ∂eta)
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro t
      have hc : chi (g⁻¹*t) = chi (t⁻¹*g) := by
        rw [← p4Q2PZ35D5_originalCharacter_inv (g⁻¹*t),mul_inv_rev,inv_inv]
      dsimp only [F]
      rw [hc]
      ring

theorem p4Q2PZ37AUT_chebyshev_degree (n : ℕ) : (U n).natDegree = n :=
  Polynomial.Chebyshev.natDegree_U_natCast ℝ n

theorem p4Q2PZ37AUT_chebyshev_leading (n : ℕ) : (U n).leadingCoeff = 2^n :=
  Polynomial.Chebyshev.leadingCoeff_U_natCast ℝ n

/-- In particular, translated all-degree characters preserve the
finite Chebyshev polynomial filtration. -/
theorem p4Q2PZ37AUT_character_convolution_degree (n m : ℕ) :
    (K (U n) (U m)).natDegree ≤ m :=
  (p4Q2PZ37AUT_convolution_degree _ _).trans_eq (p4Q2PZ37AUT_chebyshev_degree m)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_unit_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_unit_pair_norm_sq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_even_moment_poly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_odd_moment_poly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_gramPower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_gram_coeff_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_gram_coeff_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_mixedPower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_mixedPower_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_mixedPower_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_convolutionPoly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_convolution_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_convolution_pair_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_convolution_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_convolution_pairing_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_chebyshev_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_chebyshev_leading
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUT_character_convolution_degree
