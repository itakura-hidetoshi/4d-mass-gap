import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGeneralPairingsRadialHaarV5_PZ37AUD
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! AUE R2A: determine every even diagonal moment of the genuine
normalized SU(2) Haar measure. AUD radial reduction is converted into
an exact univariate polynomial identity. Comparison of coefficient two,
and the genuine four-coordinate unit sphere identity, give the recurrence.
No interchange of differentiation and integration, replacement measure,
or assertion of arbitrary mixed polarization or a mass gap. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "eta" => normalizedCompactHaar G
local notation "ip" => inner ℝ
local notation "M" => p4Q2PZ37AUD_moment
local notation "PC" => p4Q2PZ37AUA_pairCount

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private theorem p4Q2PZ37AUE_linear_cont (a : E4) :
    Continuous (fun g : G => ip a (V g)) :=
  continuous_const.inner
    (continuous_subtype_val.comp p4Q2PZ37ADU_originalSU2ToSphere_continuous)

private theorem p4Q2PZ37AUE_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def p4Q2PZ37AUE_unitMoment (m : ℕ) : ℝ := M (2*m) (V 1)
local notation "Cmom" => p4Q2PZ37AUE_unitMoment

def p4Q2PZ37AUE_mixed (n k : ℕ) (a b : E4) : ℝ :=
  ∫ g : G, (ip a (V g))^(n-k)*(ip b (V g))^k ∂eta
local notation "Mix" => p4Q2PZ37AUE_mixed

def p4Q2PZ37AUE_momentPoly (n : ℕ) (a b : E4) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (n+1), Polynomial.monomial k ((n.choose k : ℝ)*Mix n k a b)
local notation "MP" => p4Q2PZ37AUE_momentPoly

/-- The polynomial is exactly the original Haar moment, not a formal
asymptotic expansion. -/
theorem p4Q2PZ37AUE_momentPoly_eval (n : ℕ) (a b : E4) (t : ℝ) :
    (MP n a b).eval t = M n (a+t • b) := by
  let F (k : ℕ) (g : G) : ℝ :=
    ((n.choose k : ℝ)*t^k)*((ip a (V g))^(n-k)*(ip b (V g))^k)
  have hF (k : ℕ) : Integrable (F k) eta :=
    p4Q2PZ37AUE_integrable
      (continuous_const.mul (((p4Q2PZ37AUE_linear_cont a).pow (n-k)).mul
        ((p4Q2PZ37AUE_linear_cont b).pow k)))
  have hp (g : G) : (ip (a+t • b) (V g))^n =
      ∑ k ∈ Finset.range (n+1), F k g := by
    rw [inner_add_left,real_inner_smul_left,
      add_comm (ip a (V g)) (t*ip b (V g)),add_pow]
    apply Finset.sum_congr rfl
    intro k _hk
    dsimp only [F]
    rw [mul_pow]
    ring
  calc
    (MP n a b).eval t = ∑ k ∈ Finset.range (n+1), ∫ g : G, F k g ∂eta := by
      unfold p4Q2PZ37AUE_momentPoly
      rw [Polynomial.eval_finset_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [Polynomial.eval_monomial]
      change ((n.choose k : ℝ)*Mix n k a b)*t^k =
        ∫ g : G, ((n.choose k : ℝ)*t^k)*((ip a (V g))^(n-k)*(ip b (V g))^k) ∂eta
      rw [integral_const_mul]
      change ((n.choose k : ℝ)*Mix n k a b)*t^k =
        ((n.choose k : ℝ)*t^k)*Mix n k a b
      ring
    _ = ∫ g : G, ∑ k ∈ Finset.range (n+1), F k g ∂eta :=
      (integral_finset_sum _ (fun k _hk => hF k)).symm
    _ = M n (a+t • b) := by
      unfold p4Q2PZ37AUD_moment
      apply integral_congr_ae
      exact ae_of_all _ (fun g => (hp g).symm)

theorem p4Q2PZ37AUE_momentPoly_coeff (n k : ℕ) (a b : E4) (hk : k ≤ n) :
    (MP n a b).coeff k = (n.choose k : ℝ)*Mix n k a b := by
  unfold p4Q2PZ37AUE_momentPoly
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single k]
  · rw [if_pos rfl]
  · intro j _hj hne
    rw [if_neg hne]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

theorem p4Q2PZ37AUE_unit_even (m : ℕ) (a : E4) (ha : ip a a = 1) :
    M (2*m) a = Cmom m := by
  calc
    M (2*m) a = ‖a‖^(2*m)*Cmom m := p4Q2PZ37AUD_moment_radial _ _
    _ = _ := by rw [pow_mul,← real_inner_self_eq_norm_sq,ha,one_pow,one_mul]

theorem p4Q2PZ37AUE_orthogonal_norm_sq (a b : E4)
    (ha : ip a a = 1) (hb : ip b b = 1) (hab : ip a b = 0) (t : ℝ) :
    ‖a+t • b‖^2 = 1+t^2 := by
  have hba : ip b a = 0 := by
    rw [real_inner_comm a b,hab]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    ha,hb,hab,hba]
  ring

theorem p4Q2PZ37AUE_momentPoly_radial (m : ℕ) (a b : E4)
    (ha : ip a a = 1) (hb : ip b b = 1) (hab : ip a b = 0) :
    MP (2*m) a b = Polynomial.C (Cmom m)*(1+Polynomial.X^2)^m := by
  apply Polynomial.funext
  intro t
  rw [p4Q2PZ37AUE_momentPoly_eval,p4Q2PZ37AUD_moment_radial,pow_mul,
    p4Q2PZ37AUE_orthogonal_norm_sq a b ha hb hab t]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_X]
  change (1+t^2)^m*Cmom m = Cmom m*(1+t^2)^m
  exact mul_comm _ _

theorem p4Q2PZ37AUE_radial_coeff_zero (m : ℕ) :
    ((1+Polynomial.X^2 : Polynomial ℝ)^m).coeff 0 = 1 := by
  induction m with
  | zero => rw [pow_zero,Polynomial.coeff_one_zero]
  | succ m ih =>
    rw [pow_succ,Polynomial.mul_coeff_zero,ih,Polynomial.coeff_add,
      Polynomial.coeff_one_zero,Polynomial.coeff_X_pow]
    norm_num

theorem p4Q2PZ37AUE_radial_coeff_two (m : ℕ) :
    ((1+Polynomial.X^2 : Polynomial ℝ)^m).coeff 2 = (m : ℝ) := by
  induction m with
  | zero => rw [pow_zero,Polynomial.coeff_one]; norm_num
  | succ m ih =>
    rw [pow_succ,mul_add,mul_one,Polynomial.coeff_add]
    have h : (((1+Polynomial.X^2 : Polynomial ℝ)^m)*Polynomial.X^2).coeff 2 =
        ((1+Polynomial.X^2 : Polynomial ℝ)^m).coeff 0 :=
      Polynomial.coeff_mul_X_pow _ 2 0
    rw [h,ih,p4Q2PZ37AUE_radial_coeff_zero,Nat.cast_succ]

theorem p4Q2PZ37AUE_choose_two (m : ℕ) :
    ((2*(m+1)).choose 2 : ℝ) = ((m : ℝ)+1)*(2*(m : ℝ)+1) := by
  have h := Nat.add_one_mul_choose_eq (2*m+1) 1
  rw [Nat.choose_one_right] at h
  have hn : 2*m+1+1 = 2*(m+1) := by omega
  have h' : (2*(m+1))*(2*m+1) = (2*(m+1)).choose 2*2 := by
    simpa only [hn] using h
  have hr : ((2*(m+1):ℕ):ℝ)*((2*m+1:ℕ):ℝ) =
      ((2*(m+1)).choose 2 : ℝ)*2 := by exact_mod_cast h'
  push_cast at hr
  nlinarith only [hr]

/-- Coefficient two yields the mixed two-leg insertion relation. -/
theorem p4Q2PZ37AUE_orthogonal_mixed (m : ℕ) (a b : E4)
    (ha : ip a a = 1) (hb : ip b b = 1) (hab : ip a b = 0) :
    (2*(m : ℝ)+1)*Mix (2*(m+1)) 2 a b = Cmom (m+1) := by
  have h := congrArg (fun p : Polynomial ℝ => p.coeff 2)
    (p4Q2PZ37AUE_momentPoly_radial (m+1) a b ha hb hab)
  change (MP (2*(m+1)) a b).coeff 2 =
    (Polynomial.C (Cmom (m+1))*(1+Polynomial.X^2)^(m+1)).coeff 2 at h
  rw [p4Q2PZ37AUE_momentPoly_coeff _ _ a b (by omega),Polynomial.coeff_C_mul,
    p4Q2PZ37AUE_radial_coeff_two,p4Q2PZ37AUE_choose_two,Nat.cast_succ] at h
  have hmul : ((m : ℝ)+1)*((2*(m : ℝ)+1)*Mix (2*(m+1)) 2 a b) =
      ((m : ℝ)+1)*Cmom (m+1) := by
    calc
      _ = (((m : ℝ)+1)*(2*(m : ℝ)+1))*Mix (2*(m+1)) 2 a b := by ring
      _ = Cmom (m+1)*((m : ℝ)+1) := h
      _ = _ := mul_comm _ _
  exact mul_left_cancel₀ (by positivity : (m : ℝ)+1 ≠ 0) hmul

def p4Q2PZ37AUE_basis (i : Fin 4) : E4 := PiLp.single 2 i (1:ℝ)
local notation "B" => p4Q2PZ37AUE_basis

theorem p4Q2PZ37AUE_basis_eval (i : Fin 4) (x : E4) : ip (B i) x = x i := by
  simpa using (EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1:ℝ) x)

theorem p4Q2PZ37AUE_basis_inner (i j : Fin 4) :
    ip (B i) (B j) = if i = j then (1:ℝ) else 0 := by
  rw [p4Q2PZ37AUE_basis_eval]
  simp [p4Q2PZ37AUE_basis,PiLp.single_apply]

theorem p4Q2PZ37AUE_coordinate_square_sum (g : G) :
    (∑ i : Fin 4, (ip (B i) (V g))^2) = 1 := by
  simp only [p4Q2PZ37AUE_basis_eval]
  rw [← EuclideanSpace.real_norm_sq_eq,p4Q2PZ37ADR_originalFourCoordinates_norm_sq_one]

def p4Q2PZ37AUE_cross (m : ℕ) (a b : E4) : ℝ :=
  ∫ g : G, (ip a (V g))^(2*m)*(ip b (V g))^2 ∂eta
local notation "Cross" => p4Q2PZ37AUE_cross

theorem p4Q2PZ37AUE_cross_orthogonal (m : ℕ) (a b : E4)
    (ha : ip a a = 1) (hb : ip b b = 1) (hab : ip a b = 0) :
    (2*(m : ℝ)+1)*Cross m a b = Cmom (m+1) := by
  have h := p4Q2PZ37AUE_orthogonal_mixed m a b ha hb hab
  unfold p4Q2PZ37AUE_mixed at h
  rw [show 2*(m+1)-2 = 2*m by omega] at h
  exact h

theorem p4Q2PZ37AUE_cross_self (m : ℕ) (a : E4) (ha : ip a a = 1) :
    Cross m a a = Cmom (m+1) := by
  calc
    Cross m a a = M (2*(m+1)) a := by
      unfold p4Q2PZ37AUE_cross p4Q2PZ37AUD_moment
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (ip a (V g))^(2*m)*(ip a (V g))^2 = (ip a (V g))^(2*(m+1))
      rw [← pow_add,show 2*m+2 = 2*(m+1) by omega]
    _ = _ := p4Q2PZ37AUE_unit_even (m+1) a ha

theorem p4Q2PZ37AUE_cross_sum (m : ℕ) (a : E4) (ha : ip a a = 1) :
    Cmom m = ∑ i : Fin 4, Cross m a (B i) := by
  have hF (i : Fin 4) : Integrable
      (fun g : G => (ip a (V g))^(2*m)*(ip (B i) (V g))^2) eta :=
    p4Q2PZ37AUE_integrable
      (((p4Q2PZ37AUE_linear_cont a).pow (2*m)).mul ((p4Q2PZ37AUE_linear_cont (B i)).pow 2))
  calc
    Cmom m = M (2*m) a := (p4Q2PZ37AUE_unit_even m a ha).symm
    _ = ∫ g : G, ∑ i : Fin 4, (ip a (V g))^(2*m)*(ip (B i) (V g))^2 ∂eta := by
      unfold p4Q2PZ37AUD_moment
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (ip a (V g))^(2*m) =
        ∑ i : Fin 4, (ip a (V g))^(2*m)*(ip (B i) (V g))^2
      rw [← Finset.mul_sum,p4Q2PZ37AUE_coordinate_square_sum,mul_one]
    _ = _ := integral_finset_sum _ (fun i _hi => hF i)

/-- The genuine four-dimensional spherical moment recurrence. -/
theorem p4Q2PZ37AUE_recurrence (m : ℕ) :
    (2*(m : ℝ)+4)*Cmom (m+1) = (2*(m : ℝ)+1)*Cmom m := by
  have hb (i : Fin 4) : ip (B i) (B i) = 1 := by
    rw [p4Q2PZ37AUE_basis_inner,if_pos rfl]
  have horth (i : Fin 4) (hi : (0 : Fin 4) ≠ i) :
      (2*(m : ℝ)+1)*Cross m (B 0) (B i) = Cmom (m+1) :=
    p4Q2PZ37AUE_cross_orthogonal m (B 0) (B i) (hb 0) (hb i)
      (by rw [p4Q2PZ37AUE_basis_inner,if_neg hi])
  have hsum := p4Q2PZ37AUE_cross_sum m (B 0) (hb 0)
  rw [Fin.sum_univ_four,p4Q2PZ37AUE_cross_self m (B 0) (hb 0)] at hsum
  have h1 := horth 1 (by decide)
  have h2 := horth 2 (by decide)
  have h3 := horth 3 (by decide)
  symm
  calc
    (2*(m : ℝ)+1)*Cmom m =
        (2*(m : ℝ)+1)*Cmom (m+1) +
        (2*(m : ℝ)+1)*Cross m (B 0) (B 1) +
        (2*(m : ℝ)+1)*Cross m (B 0) (B 2) +
        (2*(m : ℝ)+1)*Cross m (B 0) (B 3) := by rw [hsum]; ring
    _ = _ := by rw [h1,h2,h3]; ring

/-- Use the already certified recursion for the number of pairings.
This normalization will also be the coefficient of mixed pairings. -/
def p4Q2PZ37AUE_normalizedCount (m : ℕ) : ℝ :=
  (PC m : ℝ)/(2^m*(Nat.factorial (m+1) : ℝ))
local notation "NC" => p4Q2PZ37AUE_normalizedCount

theorem p4Q2PZ37AUE_normalizedCount_zero : NC 0 = 1 := by
  norm_num [p4Q2PZ37AUE_normalizedCount,p4Q2PZ37AUA_pairCount,Nat.factorial]

theorem p4Q2PZ37AUE_normalizedCount_recurrence (m : ℕ) :
    (2*(m : ℝ)+4)*NC (m+1) = (2*(m : ℝ)+1)*NC m := by
  unfold p4Q2PZ37AUE_normalizedCount
  rw [p4Q2PZ37AUA_pairCount,pow_succ,Nat.factorial_succ (m+1)]
  push_cast
  have h₁ : (2:ℝ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h₂ : (Nat.factorial (m+1) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (m+1)
  have h₃ : (m : ℝ)+1+1 ≠ 0 := by positivity
  field_simp [h₁,h₂,h₃]
  all_goals ring

theorem p4Q2PZ37AUE_unitMoment_eq_count (m : ℕ) : Cmom m = NC m := by
  induction m with
  | zero =>
    change M 0 (V 1) = NC 0
    rw [p4Q2PZ37AUD_moment_zero,p4Q2PZ37AUE_normalizedCount_zero]
  | succ m ih =>
    have h := p4Q2PZ37AUE_recurrence m
    have h' := p4Q2PZ37AUE_normalizedCount_recurrence m
    rw [ih,← h'] at h
    exact mul_left_cancel₀ (by positivity : 2*(m : ℝ)+4 ≠ 0) h

theorem p4Q2PZ37AUE_all_even (m : ℕ) (a : E4) :
    M (2*m) a = (ip a a)^m * NC m := by
  rw [p4Q2PZ37AUD_moment_radial,pow_mul,← real_inner_self_eq_norm_sq]
  change (ip a a)^m*Cmom m = _
  rw [p4Q2PZ37AUE_unitMoment_eq_count]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_unitMoment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_momentPoly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_momentPoly_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_momentPoly_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_unit_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_orthogonal_norm_sq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_momentPoly_radial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_radial_coeff_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_radial_coeff_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_choose_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_orthogonal_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_basis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_basis_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_basis_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_coordinate_square_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_cross_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_cross_self
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_cross_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_recurrence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_normalizedCount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_normalizedCount_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_normalizedCount_recurrence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_unitMoment_eq_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUE_all_even
