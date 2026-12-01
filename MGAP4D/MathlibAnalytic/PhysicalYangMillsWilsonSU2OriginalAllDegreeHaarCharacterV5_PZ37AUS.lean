import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSpinTwoHaarChannelV5_PZ37AUR
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-! AUS: all-degree genuine Haar character orthogonality through the
radial moment recurrence, a polynomial integration-by-parts identity,
and the Chebyshev differential equation. No general convolution
idempotence or full isotypic classification is assumed or claimed. -/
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
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "Center" => p4Q2PZ35D4_centralMinusOne
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "Rep" => p4Q2PZ37AUJ_tensor
local notation "Avg" => p4Q2PZ37AUO_average
local notation "IT" => p4Q2PZ37AUM_intertwines
private abbrev AUSMat (m n : ℕ) := Matrix (Word m) (Word n) ℝ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private theorem aus_chi_cont : Continuous chi :=
  continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)
private theorem aus_eval_cont (p : Polynomial ℝ) : Continuous (fun g : G => p.eval (chi g)) :=
  p.continuous.comp aus_chi_cont
private theorem aus_eval_integrable (p : Polynomial ℝ) :
    Integrable (fun g : G => p.eval (chi g)) eta :=
  (aus_eval_cont p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def p4Q2PZ37AUS_haarPoly (p : Polynomial ℝ) : ℝ :=
  ∫ g : G, p.eval (chi g) ∂eta
local notation "H" => p4Q2PZ37AUS_haarPoly

theorem p4Q2PZ37AUS_haar_zero : H 0 = 0 := by
  simp [p4Q2PZ37AUS_haarPoly]
theorem p4Q2PZ37AUS_haar_one : H 1 = 1 := by
  simp [p4Q2PZ37AUS_haarPoly,integral_const]
theorem p4Q2PZ37AUS_haar_add (p q : Polynomial ℝ) : H (p+q) = H p+H q := by
  unfold p4Q2PZ37AUS_haarPoly
  simp only [Polynomial.eval_add]
  exact integral_add (aus_eval_integrable p) (aus_eval_integrable q)
theorem p4Q2PZ37AUS_haar_sub (p q : Polynomial ℝ) : H (p-q) = H p-H q := by
  unfold p4Q2PZ37AUS_haarPoly
  simp only [Polynomial.eval_sub]
  exact integral_sub (aus_eval_integrable p) (aus_eval_integrable q)
theorem p4Q2PZ37AUS_haar_C_mul (a : ℝ) (p : Polynomial ℝ) : H (C a*p) = a*H p := by
  unfold p4Q2PZ37AUS_haarPoly
  simp only [Polynomial.eval_mul,Polynomial.eval_C,integral_const_mul]

def p4Q2PZ37AUS_moment (k : ℕ) : ℝ := ∫ g : G, chi g^k ∂eta
local notation "M" => p4Q2PZ37AUS_moment
theorem p4Q2PZ37AUS_haar_X_pow (k : ℕ) : H (X^k) = M k := by
  simp only [p4Q2PZ37AUS_haarPoly,p4Q2PZ37AUS_moment,Polynomial.eval_pow,Polynomial.eval_X]
theorem p4Q2PZ37AUS_moment_even (m : ℕ) : M (2*m) = p4Q2PZ37AUE_unitMoment m := by
  have h (g : G) : chi g = inner ℝ (V 1) (V g) := by
    simpa only [inv_one,one_mul] using p4Q2PZ37ATU_relative_inner (1:G) g
  unfold p4Q2PZ37AUS_moment
  simp_rw [h]
  rfl
theorem p4Q2PZ37AUS_moment_odd (k : ℕ) (hk : Odd k) : M k = 0 := by
  have h := p4Q2PZ37AUJ_left_integral (fun g => chi g^k) (aus_chi_cont.pow k) Center
  have he (g : G) : chi (Center*g)^k = -(chi g^k) := by
    rw [p4Q2PZ35D4_originalCharacter_centralFlip,show -chi g = (-1:ℝ)*chi g by ring,
      mul_pow,hk.neg_one_pow,neg_one_mul]
  simp_rw [he,integral_neg] at h
  unfold p4Q2PZ37AUS_moment
  linarith only [h]
theorem p4Q2PZ37AUS_moment_recurrence (k : ℕ) :
    ((k:ℝ)+4)*M (k+2) = ((k:ℝ)+1)*M k := by
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨m,hm⟩ := hk
    have he : k = 2*m := by omega
    rw [he,show 2*m+2 = 2*(m+1) by omega,p4Q2PZ37AUS_moment_even,p4Q2PZ37AUS_moment_even]
    push_cast
    exact p4Q2PZ37AUE_recurrence m
  · have ho : Odd (k+2) := by
      obtain ⟨m,hm⟩ := hk
      exact ⟨m+1,by omega⟩
    rw [p4Q2PZ37AUS_moment_odd k hk,p4Q2PZ37AUS_moment_odd (k+2) ho,mul_zero,mul_zero]

private theorem aus_ibp_pow (k : ℕ) :
    H ((1-X^2)*(X^k : Polynomial ℝ).derivative) =
      H (C (3:ℝ)*X*X^k) := by
  cases k with
  | zero =>
    have he : C (3:ℝ)*X = C (3:ℝ)*X^1 := by rw [pow_one]
    rw [pow_zero,Polynomial.derivative_one,mul_zero,mul_one,p4Q2PZ37AUS_haar_zero,
      he,p4Q2PZ37AUS_haar_C_mul,p4Q2PZ37AUS_haar_X_pow,p4Q2PZ37AUS_moment_odd 1 (by decide),mul_zero]
  | succ k =>
    rw [Polynomial.derivative_X_pow_succ]
    have hl : (1-X^2 : Polynomial ℝ)*(C ((k:ℝ)+1)*X^k) =
        C ((k:ℝ)+1)*X^k-C ((k:ℝ)+1)*X^(k+2) := by
      rw [pow_add]
      ring
    have hr : C (3:ℝ)*X*X^(k+1) = C (3:ℝ)*X^(k+2) := by
      rw [pow_succ,pow_add]
      ring
    rw [hl,hr]
    simp only [p4Q2PZ37AUS_haar_sub,p4Q2PZ37AUS_haar_C_mul,p4Q2PZ37AUS_haar_X_pow]
    linarith only [p4Q2PZ37AUS_moment_recurrence k]

theorem p4Q2PZ37AUS_integration_by_parts (p : Polynomial ℝ) :
    H ((1-X^2)*p.derivative) = H (C (3:ℝ)*X*p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.derivative_add,mul_add,p4Q2PZ37AUS_haar_add,hp,hq]
  | monomial k a =>
    have hl : (1-X^2)*(Polynomial.monomial k a).derivative =
        C a*((1-X^2)*(X^k : Polynomial ℝ).derivative) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul]
      ring
    have hr : C (3:ℝ)*X*Polynomial.monomial k a = C a*(C (3:ℝ)*X*X^k) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      ring
    rw [hl,hr,p4Q2PZ37AUS_haar_C_mul,p4Q2PZ37AUS_haar_C_mul,aus_ibp_pow]

def p4Q2PZ37AUS_radialOperator (p : Polynomial ℝ) : Polynomial ℝ :=
  (1-X^2)*p.derivative.derivative-C (3:ℝ)*X*p.derivative
local notation "D" => p4Q2PZ37AUS_radialOperator
theorem p4Q2PZ37AUS_radial_symmetric (p q : Polynomial ℝ) : H (D p*q) = H (p*D q) := by
  let f := p.derivative*q-p*q.derivative
  have h := p4Q2PZ37AUS_integration_by_parts f
  have hz : H ((1-X^2)*f.derivative-C (3:ℝ)*X*f) = 0 := by
    rw [p4Q2PZ37AUS_haar_sub,h,sub_self]
  have he : (1-X^2)*f.derivative-C (3:ℝ)*X*f = D p*q-p*D q := by
    unfold f p4Q2PZ37AUS_radialOperator
    rw [Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_mul]
    ring
  rw [he,p4Q2PZ37AUS_haar_sub] at hz
  exact sub_eq_zero.mp hz

def p4Q2PZ37AUS_poly (n : ℕ) : Polynomial ℝ := Polynomial.Chebyshev.U ℝ (n:ℤ)
local notation "U" => p4Q2PZ37AUS_poly
theorem p4Q2PZ37AUS_poly_zero : U 0 = 1 := Polynomial.Chebyshev.U_zero ℝ
theorem p4Q2PZ37AUS_poly_one : U 1 = 2*X := Polynomial.Chebyshev.U_one ℝ
theorem p4Q2PZ37AUS_poly_recurrence (n : ℕ) :
    U (n+2) = 2*X*U (n+1)-U n := by
  unfold p4Q2PZ37AUS_poly
  push_cast
  exact Polynomial.Chebyshev.U_add_two ℝ (n:ℤ)
theorem p4Q2PZ37AUS_poly_eigen (n : ℕ) :
    D (U n) = C (-(n:ℝ)*((n:ℝ)+2))*U n := by
  have h := Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U
    (R := ℝ) (n:ℤ)
  rw [Function.iterate_succ,Function.iterate_one,Function.comp_apply] at h
  have he : (1-X^2)*(U n).derivative.derivative =
      3*X*(U n).derivative-((n:Polynomial ℝ)+2)*(n:Polynomial ℝ)*U n := by
    simpa [p4Q2PZ37AUS_poly] using h
  have h3 : C (3:ℝ) = (3:Polynomial ℝ) := Polynomial.C_eq_natCast 3
  have h2 : C (2:ℝ) = (2:Polynomial ℝ) := Polynomial.C_eq_natCast 2
  have hn : C (n:ℝ) = (n:Polynomial ℝ) := Polynomial.C_eq_natCast n
  unfold p4Q2PZ37AUS_radialOperator
  rw [he,h3,map_mul,map_neg,map_add,hn,h2]
  ring

theorem p4Q2PZ37AUS_poly_offdiag (n m : ℕ) (hne : n ≠ m) :
    H (U n*U m) = 0 := by
  have h := p4Q2PZ37AUS_radial_symmetric (U n) (U m)
  rw [p4Q2PZ37AUS_poly_eigen,p4Q2PZ37AUS_poly_eigen] at h
  have he : U n*(C (-(m:ℝ)*((m:ℝ)+2))*U m) =
      C (-(m:ℝ)*((m:ℝ)+2))*(U n*U m) := by ring
  rw [mul_assoc,he,p4Q2PZ37AUS_haar_C_mul,p4Q2PZ37AUS_haar_C_mul] at h
  have hnm : (n:ℝ) ≠ (m:ℝ) := by exact_mod_cast hne
  have hpos : (n:ℝ)+(m:ℝ)+2 ≠ 0 := by positivity
  have hd : -(n:ℝ)*((n:ℝ)+2) - (-(m:ℝ)*((m:ℝ)+2)) ≠ 0 := by
    intro hz
    have hprod : ((n:ℝ)-(m:ℝ))*((n:ℝ)+(m:ℝ)+2) = 0 := by nlinarith only [hz]
    exact (mul_eq_zero.mp hprod).elim (sub_ne_zero.mpr hnm) hpos
  have hz : (-(n:ℝ)*((n:ℝ)+2) - (-(m:ℝ)*((m:ℝ)+2)))*H (U n*U m) = 0 := by
    rw [sub_mul,h,sub_self]
  exact (mul_eq_zero.mp hz).resolve_left hd

theorem p4Q2PZ37AUS_poly_norm_zero : H (U 0*U 0) = 1 := by
  rw [p4Q2PZ37AUS_poly_zero,one_mul,p4Q2PZ37AUS_haar_one]
theorem p4Q2PZ37AUS_poly_norm_one : H (U 1*U 1) = 1 := by
  rw [p4Q2PZ37AUS_poly_one]
  have he : (2*X : Polynomial ℝ)*(2*X) = C (4:ℝ)*X^2 := by
    have h4 : C (4:ℝ) = (4:Polynomial ℝ) := Polynomial.C_eq_natCast 4
    rw [h4]
    ring
  rw [he,p4Q2PZ37AUS_haar_C_mul,p4Q2PZ37AUS_haar_X_pow]
  change 4*(∫ g : G, chi g^2 ∂eta) = 1
  rw [p4Q2PZ37AUP_chi_square]
  norm_num
theorem p4Q2PZ37AUS_poly_norm_step (n : ℕ) :
    H (U (n+2)*U (n+2)) = H (U (n+1)*U (n+1)) := by
  have h1 : U (n+2)+U n = 2*X*U (n+1) := by
    rw [p4Q2PZ37AUS_poly_recurrence]
    ring
  have h2 : U (n+3)+U (n+1) = 2*X*U (n+2) := by
    have h := p4Q2PZ37AUS_poly_recurrence (n+1)
    change U (n+3) = 2*X*U (n+2)-U (n+1) at h
    rw [h]
    ring
  have he : (U (n+2)+U n)*U (n+2) = U (n+1)*(U (n+3)+U (n+1)) := by
    rw [h1,h2]
    ring
  have h := congrArg H he
  rw [add_mul,mul_add,p4Q2PZ37AUS_haar_add,p4Q2PZ37AUS_haar_add,
    p4Q2PZ37AUS_poly_offdiag n (n+2) (by omega),
    p4Q2PZ37AUS_poly_offdiag (n+1) (n+3) (by omega),add_zero,zero_add] at h
  exact h
theorem p4Q2PZ37AUS_poly_norm (n : ℕ) : H (U n*U n) = 1 := by
  induction n with
  | zero => exact p4Q2PZ37AUS_poly_norm_zero
  | succ n ih =>
    cases n with
    | zero => exact p4Q2PZ37AUS_poly_norm_one
    | succ k => exact (p4Q2PZ37AUS_poly_norm_step k).trans ih
theorem p4Q2PZ37AUS_poly_orthonormal (n m : ℕ) :
    H (U n*U m) = if n = m then 1 else 0 := by
  by_cases h : n=m
  · subst m
    rw [if_pos rfl,p4Q2PZ37AUS_poly_norm]
  · rw [if_neg h,p4Q2PZ37AUS_poly_offdiag n m h]

def p4Q2PZ37AUS_character (n : ℕ) (g : G) : ℝ := (U n).eval (chi g)
local notation "ch" => p4Q2PZ37AUS_character
theorem p4Q2PZ37AUS_character_cont (n : ℕ) : Continuous (ch n) := aus_eval_cont (U n)
theorem p4Q2PZ37AUS_character_orthonormal (n m : ℕ) :
    (∫ g : G, ch n g*ch m g ∂eta) = if n=m then 1 else 0 := by
  have h := p4Q2PZ37AUS_poly_orthonormal n m
  unfold p4Q2PZ37AUS_haarPoly at h
  simp only [Polynomial.eval_mul] at h
  exact h
theorem p4Q2PZ37AUS_character_at_one (n : ℕ) : ch n 1 = (n:ℝ)+1 := by
  unfold p4Q2PZ37AUS_character p4Q2PZ37AUS_poly
  rw [p4Q2PZ37AUP_chi_one,Polynomial.Chebyshev.U_eval_one,Int.cast_natCast]
theorem p4Q2PZ37AUS_character_inv (n : ℕ) (g : G) : ch n g⁻¹ = ch n g := by
  unfold p4Q2PZ37AUS_character
  rw [p4Q2PZ35D5_originalCharacter_inv]
theorem p4Q2PZ37AUS_character_cyclic (n : ℕ) (a b : G) : ch n (a*b) = ch n (b*a) := by
  unfold p4Q2PZ37AUS_character
  rw [p4Q2PZ35D5_originalCharacter_mul_comm]
theorem p4Q2PZ37AUS_character_recurrence (n : ℕ) (g : G) :
    ch (n+2) g = 2*chi g*ch (n+1) g-ch n g := by
  unfold p4Q2PZ37AUS_character
  rw [p4Q2PZ37AUS_poly_recurrence]
  simp
theorem p4Q2PZ37AUS_character_zero (g : G) : ch 0 g = 1 := by
  unfold p4Q2PZ37AUS_character
  rw [p4Q2PZ37AUS_poly_zero,Polynomial.eval_one]
theorem p4Q2PZ37AUS_character_one (g : G) : ch 1 g = 2*chi g := by
  unfold p4Q2PZ37AUS_character
  rw [p4Q2PZ37AUS_poly_one]
  simp

def p4Q2PZ37AUS_weight (n : ℕ) (g : G) : ℝ := ((n:ℝ)+1)*ch n g
local notation "w" => p4Q2PZ37AUS_weight
theorem p4Q2PZ37AUS_weight_cont (n : ℕ) : Continuous (w n) :=
  continuous_const.mul (p4Q2PZ37AUS_character_cont n)
theorem p4Q2PZ37AUS_weight_inv (n : ℕ) (g : G) : w n g⁻¹ = w n g := by
  unfold p4Q2PZ37AUS_weight
  rw [p4Q2PZ37AUS_character_inv]
theorem p4Q2PZ37AUS_weight_cyclic (n : ℕ) (a b : G) : w n (a*b) = w n (b*a) := by
  unfold p4Q2PZ37AUS_weight
  rw [p4Q2PZ37AUS_character_cyclic]
theorem p4Q2PZ37AUS_weight_at_one (n : ℕ) : w n 1 = ((n:ℝ)+1)^2 := by
  unfold p4Q2PZ37AUS_weight
  rw [p4Q2PZ37AUS_character_at_one,pow_two]
theorem p4Q2PZ37AUS_weight_mean (n : ℕ) :
    (∫ g : G, w n g ∂eta) = if n=0 then 1 else 0 := by
  have h := p4Q2PZ37AUS_character_orthonormal n 0
  simp_rw [p4Q2PZ37AUS_character_zero,mul_one] at h
  unfold p4Q2PZ37AUS_weight
  rw [integral_const_mul,h]
  split_ifs with hn
  · subst n
    norm_num
  · ring
theorem p4Q2PZ37AUS_weight_convolution_at_one (n m : ℕ) :
    (∫ g : G, w n g*w m (g⁻¹*1) ∂eta) =
      if n=m then ((n:ℝ)+1)^2 else 0 := by
  simp only [mul_one,p4Q2PZ37AUS_weight_inv]
  calc
    _ = ∫ g : G, (((n:ℝ)+1)*((m:ℝ)+1))*(ch n g*ch m g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      unfold p4Q2PZ37AUS_weight
      ring
    _ = _ := by
      rw [integral_const_mul,p4Q2PZ37AUS_character_orthonormal]
      split_ifs with h
      · subst m
        ring
      · ring

theorem p4Q2PZ37AUS_weight_zero : w 0 = fun _ => 1 := by
  funext g
  simp [p4Q2PZ37AUS_weight,p4Q2PZ37AUS_character_zero]
theorem p4Q2PZ37AUS_weight_one : w 1 = p4Q2PZ37AUO_weight := by
  funext g
  unfold p4Q2PZ37AUS_weight p4Q2PZ37AUO_weight
  rw [p4Q2PZ37AUS_character_one]
  norm_num
  ring
theorem p4Q2PZ37AUS_weight_two : w 2 = p4Q2PZ37AUP_weight := by
  funext g
  unfold p4Q2PZ37AUS_weight p4Q2PZ37AUP_weight
  rw [p4Q2PZ37AUS_character_recurrence 0,p4Q2PZ37AUS_character_zero,p4Q2PZ37AUS_character_one]
  norm_num
  ring
theorem p4Q2PZ37AUS_weight_three : w 3 = p4Q2PZ37AUQ_weight := by
  funext g
  unfold p4Q2PZ37AUS_weight p4Q2PZ37AUQ_weight
  rw [p4Q2PZ37AUS_character_recurrence 1,p4Q2PZ37AUS_character_recurrence 0,p4Q2PZ37AUS_character_zero,p4Q2PZ37AUS_character_one]
  norm_num
  ring
theorem p4Q2PZ37AUS_weight_four : w 4 = p4Q2PZ37AUR_weight := by
  funext g
  unfold p4Q2PZ37AUS_weight p4Q2PZ37AUR_weight
  rw [p4Q2PZ37AUS_character_recurrence 2,p4Q2PZ37AUS_character_recurrence 1,p4Q2PZ37AUS_character_recurrence 0,
    p4Q2PZ37AUS_character_zero,p4Q2PZ37AUS_character_one]
  norm_num
  ring

def p4Q2PZ37AUS_channel (n l : ℕ) : AUSMat n n := Avg n (w l)
local notation "L" => p4Q2PZ37AUS_channel
theorem p4Q2PZ37AUS_channel_inter (n l : ℕ) : IT n n (L n l) :=
  p4Q2PZ37AUO_average_inter n (w l) (p4Q2PZ37AUS_weight_cont l) (p4Q2PZ37AUS_weight_cyclic l)
theorem p4Q2PZ37AUS_channel_natural (m n l : ℕ) (A : AUSMat m n)
    (hA : IT m n A) : A*L n l = L m l*A :=
  p4Q2PZ37AUO_average_natural m n A hA (w l) (p4Q2PZ37AUS_weight_cont l)
theorem p4Q2PZ37AUS_channel_symmetric (n l : ℕ) : (L n l).transpose = L n l :=
  p4Q2PZ37AUO_average_transpose n (w l) (p4Q2PZ37AUS_weight_cont l) (p4Q2PZ37AUS_weight_inv l)
theorem p4Q2PZ37AUS_channel_trace (n l : ℕ) :
    (L n l).trace = H (C ((l:ℝ)+1)*U l*(C (4:ℝ)*X)^n) := by
  change Matrix.trace (Avg n (w l)) = _
  rw [p4Q2PZ37AUP_average_trace n (w l) (p4Q2PZ37AUS_weight_cont l)]
  unfold p4Q2PZ37AUS_haarPoly p4Q2PZ37AUS_weight p4Q2PZ37AUS_character
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change ((l:ℝ)+1)*(U l).eval (chi g)*(Rep n g).trace =
      (C ((l:ℝ)+1)*U l*(C (4:ℝ)*X)^n).eval (chi g)
  simp only [p4Q2PZ37AUJ_tensor_trace,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
theorem p4Q2PZ37AUS_channel_zero (n : ℕ) : L n 0 = p4Q2PZ37AUJ_project n := by
  unfold p4Q2PZ37AUS_channel
  rw [p4Q2PZ37AUS_weight_zero,p4Q2PZ37AUO_average_one]
theorem p4Q2PZ37AUS_channel_one (n : ℕ) : L n 1 = p4Q2PZ37AUO_channel n := by
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUO_channel
  rw [p4Q2PZ37AUS_weight_one]
theorem p4Q2PZ37AUS_channel_two (n : ℕ) : L n 2 = p4Q2PZ37AUP_channel n := by
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUP_channel
  rw [p4Q2PZ37AUS_weight_two]
theorem p4Q2PZ37AUS_channel_three (n : ℕ) : L n 3 = p4Q2PZ37AUQ_channel n := by
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUQ_channel
  rw [p4Q2PZ37AUS_weight_three]
theorem p4Q2PZ37AUS_channel_four (n : ℕ) : L n 4 = p4Q2PZ37AUR_channel n := by
  unfold p4Q2PZ37AUS_channel p4Q2PZ37AUR_channel
  rw [p4Q2PZ37AUS_weight_four]

/-- Explicit remaining analytic obligation. The conclusion is conditional
on the full translated convolution, not on scalar orthogonality alone. -/
theorem p4Q2PZ37AUS_channel_mul_of_convolution (n l k : ℕ)
    (h : ∀ t : G, (∫ g : G, w l g*w k (g⁻¹*t) ∂eta) =
      if l=k then w k t else 0) :
    L n l*L n k = if l=k then L n k else 0 := by
  by_cases he : l=k
  · subst l
    rw [if_pos rfl]
    exact p4Q2PZ37AUO_average_convolution n (w k) (w k) (w k)
      (p4Q2PZ37AUS_weight_cont k) (p4Q2PZ37AUS_weight_cont k) (fun t => by simpa using h t)
  · rw [if_neg he]
    calc
      _ = Avg n (fun _ => 0) :=
        p4Q2PZ37AUO_average_convolution n (w l) (w k) (fun _ => 0)
          (p4Q2PZ37AUS_weight_cont l) (p4Q2PZ37AUS_weight_cont k) (fun t => by simpa only [if_neg he] using h t)
      _ = _ := p4Q2PZ37AUP_average_zero n

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_haarPoly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_haar_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_haar_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_haar_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_haar_sub
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_haar_C_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_haar_X_pow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_moment_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_moment_odd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_moment_recurrence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_integration_by_parts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_radialOperator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_radial_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_recurrence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_eigen
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_offdiag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_norm_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_norm_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_norm_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_poly_orthonormal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_character
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_character_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_character_orthonormal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_character_at_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_character_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_character_cyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_character_recurrence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_character_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_character_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_cyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_at_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_convolution_at_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_three
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_weight_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_natural
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_three
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUS_channel_mul_of_convolution
