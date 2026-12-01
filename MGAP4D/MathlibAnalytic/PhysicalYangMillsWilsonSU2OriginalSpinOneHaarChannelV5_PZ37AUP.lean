import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalFundamentalHaarChannelV5_PZ37AUO
import Mathlib.Tactic

/-! AUP R2A: the second character-weighted Haar channel on the
original real tensor powers. Use the actual four-point Haar contraction
for the convolution projector, and the existing AUO averaging algebra.
The label spin one denotes the character polynomial used here; full
identification of all irreducible summands and physical transfer
estimates are separate tasks. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "eta" => normalizedCompactHaar G
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUJ_project
local notation "Q" => p4Q2PZ37AUO_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "Avg" => p4Q2PZ37AUO_average
local notation "w" => p4Q2PZ37AUO_weight
local notation "Center" => p4Q2PZ35D4_centralMinusOne
private abbrev AUPMat (m n : ℕ) := Matrix (Word m) (Word n) ℝ

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private theorem aup_integrable {f : G → ℝ} (hf : Continuous f) :
    Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem aup_chi_cont : Continuous chi :=
  continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)

theorem p4Q2PZ37AUP_chi_one : chi (1:G) = 1 := by
  have h := p4Q2PZ37AUJ_coeff_diag (1:G) (0 : Fin 4)
  rw [p4Q2PZ37AUJ_coeff_one,if_pos rfl] at h
  exact h.symm

theorem p4Q2PZ37AUP_relative_sym (g t : G) :
    chi (g⁻¹*t) = chi (t⁻¹*g) := by
  calc
    _ = chi ((g⁻¹*t)⁻¹) := (p4Q2PZ35D5_originalCharacter_inv _).symm
    _ = _ := by rw [mul_inv_rev,inv_inv]

theorem p4Q2PZ37AUP_relative_center (g t : G) :
    chi ((Center*g)⁻¹*t) = -chi (g⁻¹*t) := by
  calc
    _ = chi (t⁻¹*(Center*g)) := p4Q2PZ37AUP_relative_sym (Center*g) t
    _ = chi (Center*(t⁻¹*g)) := by
      rw [← mul_assoc,← p4Q2PZ37ATG_center_comm (t⁻¹),mul_assoc]
    _ = -chi (t⁻¹*g) := p4Q2PZ35D4_originalCharacter_centralFlip _
    _ = _ := by rw [p4Q2PZ37AUP_relative_sym t g]

theorem p4Q2PZ37AUP_chi_square : (∫ g : G, chi g^2 ∂eta) = (1/4:ℝ) := by
  have h := p4Q2PZ35D4_originalOneLinkHaar_characterQuarter (1:G)
  simpa only [mul_one,p4Q2PZ35D5_originalCharacter_inv,← pow_two,
    p4Q2PZ37AUP_chi_one] using h

theorem p4Q2PZ37AUP_chi_shift_square (t : G) :
    (∫ g : G, chi (g⁻¹*t)^2 ∂eta) = (1/4:ℝ) := by
  calc
    _ = ∫ g : G, chi (t⁻¹*g)^2 ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change chi (g⁻¹*t)^2 = chi (t⁻¹*g)^2
      rw [p4Q2PZ37AUP_relative_sym g t]
    _ = _ := (p4Q2PZ37AUJ_left_integral (fun g => chi g^2)
      (aup_chi_cont.pow 2) t⁻¹).trans p4Q2PZ37AUP_chi_square

theorem p4Q2PZ37AUP_chi_square_pair (t : G) :
    (∫ g : G, chi g^2*chi (g⁻¹*t)^2 ∂eta) = (1+2*chi t^2)/24 := by
  have h := p4Q2PZ37ATU_relative_four (1:G) 1 t t
  simp only [inv_one,one_mul,inv_mul_cancel,p4Q2PZ37AUP_chi_one] at h
  calc
    _ = ∫ g : G, chi g*chi g*chi (t⁻¹*g)*chi (t⁻¹*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change chi g^2*chi (g⁻¹*t)^2 = chi g*chi g*chi (t⁻¹*g)*chi (t⁻¹*g)
      rw [p4Q2PZ37AUP_relative_sym g t]
      ring
    _ = _ := h.trans (by ring)

def p4Q2PZ37AUP_weight (g : G) : ℝ := 12*chi g^2-3
local notation "v" => p4Q2PZ37AUP_weight

theorem p4Q2PZ37AUP_weight_cont : Continuous v :=
  (continuous_const.mul (aup_chi_cont.pow 2)).sub continuous_const

theorem p4Q2PZ37AUP_weight_cyclic (a b : G) : v (a*b) = v (b*a) := by
  unfold p4Q2PZ37AUP_weight
  rw [p4Q2PZ35D5_originalCharacter_mul_comm]

theorem p4Q2PZ37AUP_weight_inv (g : G) : v g⁻¹ = v g := by
  unfold p4Q2PZ37AUP_weight
  rw [p4Q2PZ35D5_originalCharacter_inv]

theorem p4Q2PZ37AUP_weight_center (g : G) : v (Center*g) = v g := by
  unfold p4Q2PZ37AUP_weight
  rw [p4Q2PZ35D4_originalCharacter_centralFlip]
  ring

theorem p4Q2PZ37AUP_weight_shift_center (g t : G) :
    v ((Center*g)⁻¹*t) = v (g⁻¹*t) := by
  unfold p4Q2PZ37AUP_weight
  rw [p4Q2PZ37AUP_relative_center]
  ring

theorem p4Q2PZ37AUP_weight_mean_zero : (∫ g : G, v g ∂eta) = 0 := by
  unfold p4Q2PZ37AUP_weight
  have hf : Integrable (fun g : G => (12:ℝ)*chi g^2) eta :=
    aup_integrable (continuous_const.mul (aup_chi_cont.pow 2))
  rw [integral_sub hf (integrable_const (3:ℝ)),integral_const_mul,
    p4Q2PZ37AUP_chi_square]
  norm_num [integral_const]

theorem p4Q2PZ37AUP_weight_shift_mean_zero (t : G) :
    (∫ g : G, v (g⁻¹*t) ∂eta) = 0 := by
  calc
    _ = ∫ g : G, v (t⁻¹*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change v (g⁻¹*t) = v (t⁻¹*g)
      unfold p4Q2PZ37AUP_weight
      rw [p4Q2PZ37AUP_relative_sym g t]
    _ = _ := (p4Q2PZ37AUJ_left_integral v p4Q2PZ37AUP_weight_cont t⁻¹).trans
      p4Q2PZ37AUP_weight_mean_zero

theorem p4Q2PZ37AUP_weight_convolution (t : G) :
    (∫ g : G, v g*v (g⁻¹*t) ∂eta) = v t := by
  let x : G → ℝ := fun g => chi g^2
  let y : G → ℝ := fun g => chi (g⁻¹*t)^2
  have hx : Continuous x := aup_chi_cont.pow 2
  have hy : Continuous y := (aup_chi_cont.comp (continuous_id.inv.mul continuous_const)).pow 2
  have h1 : Integrable (fun g => (144:ℝ)*(x g*y g)) eta :=
    aup_integrable (continuous_const.mul (hx.mul hy))
  have h2 : Integrable (fun g => (36:ℝ)*x g) eta := aup_integrable (continuous_const.mul hx)
  have h3 : Integrable (fun g => (36:ℝ)*y g) eta := aup_integrable (continuous_const.mul hy)
  have h12 : Integrable (fun g : G => (144:ℝ)*(x g*y g)-36*x g) eta :=
    h1.sub h2
  have h123 : Integrable (fun g : G => (144:ℝ)*(x g*y g)-36*x g-36*y g) eta :=
    h12.sub h3
  calc
    _ = ∫ g : G, 144*(x g*y g)-36*x g-36*y g+9 ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (12*chi g^2-3)*(12*chi (g⁻¹*t)^2-3) =
        144*(chi g^2*chi (g⁻¹*t)^2)-36*chi g^2-36*chi (g⁻¹*t)^2+9
      ring
    _ = 144*(∫ g : G, x g*y g ∂eta)-36*(∫ g : G, x g ∂eta)-
        36*(∫ g : G, y g ∂eta)+9 := by
      rw [integral_add h123 (integrable_const (9:ℝ)),
        integral_sub h12 h3,integral_sub h1 h2]
      simp [integral_const_mul]
    _ = _ := by
      change 144*(∫ g : G, chi g^2*chi (g⁻¹*t)^2 ∂eta)-
        36*(∫ g : G, chi g^2 ∂eta)-36*(∫ g : G, chi (g⁻¹*t)^2 ∂eta)+9 =
        12*chi t^2-3
      rw [p4Q2PZ37AUP_chi_square_pair,p4Q2PZ37AUP_chi_square,p4Q2PZ37AUP_chi_shift_square]
      ring

theorem p4Q2PZ37AUP_first_second_convolution_zero (t : G) :
    (∫ g : G, w g*v (g⁻¹*t) ∂eta) = 0 := by
  have hf : Continuous (fun g : G => w g*v (g⁻¹*t)) :=
    p4Q2PZ37AUO_weight_cont.mul
      (p4Q2PZ37AUP_weight_cont.comp (continuous_id.inv.mul continuous_const))
  have h := p4Q2PZ37AUJ_left_integral _ hf Center
  have hp (g : G) : w (Center*g)*v ((Center*g)⁻¹*t) = -(w g*v (g⁻¹*t)) := by
    rw [p4Q2PZ37AUO_weight_center,p4Q2PZ37AUP_weight_shift_center]
    ring
  simp_rw [hp,integral_neg] at h
  linarith only [h]

theorem p4Q2PZ37AUP_second_first_convolution_zero (t : G) :
    (∫ g : G, v g*w (g⁻¹*t) ∂eta) = 0 := by
  have hf : Continuous (fun g : G => v g*w (g⁻¹*t)) :=
    p4Q2PZ37AUP_weight_cont.mul
      (p4Q2PZ37AUO_weight_cont.comp (continuous_id.inv.mul continuous_const))
  have h := p4Q2PZ37AUJ_left_integral _ hf Center
  have hp (g : G) : v (Center*g)*w ((Center*g)⁻¹*t) = -(v g*w (g⁻¹*t)) := by
    rw [p4Q2PZ37AUP_weight_center]
    unfold p4Q2PZ37AUO_weight
    rw [p4Q2PZ37AUP_relative_center]
    ring
  simp_rw [hp,integral_neg] at h
  linarith only [h]

theorem p4Q2PZ37AUP_average_zero (n : ℕ) : Avg n (fun _ => 0) = 0 := by
  ext i j
  change (∫ g : G, (0:ℝ)*R n g i j ∂eta) = 0
  simp

def p4Q2PZ37AUP_channel (n : ℕ) : AUPMat n n := Avg n v
local notation "S" => p4Q2PZ37AUP_channel

theorem p4Q2PZ37AUP_channel_inter (n : ℕ) : IT n n (S n) :=
  p4Q2PZ37AUO_average_inter n v p4Q2PZ37AUP_weight_cont p4Q2PZ37AUP_weight_cyclic

theorem p4Q2PZ37AUP_channel_natural (m n : ℕ) (A : AUPMat m n)
    (hA : IT m n A) : A*S n = S m*A :=
  p4Q2PZ37AUO_average_natural m n A hA v p4Q2PZ37AUP_weight_cont

theorem p4Q2PZ37AUP_channel_symmetric (n : ℕ) : (S n).transpose = S n :=
  p4Q2PZ37AUO_average_transpose n v p4Q2PZ37AUP_weight_cont p4Q2PZ37AUP_weight_inv

theorem p4Q2PZ37AUP_channel_idempotent (n : ℕ) : S n*S n = S n :=
  p4Q2PZ37AUO_average_convolution n v v v p4Q2PZ37AUP_weight_cont
    p4Q2PZ37AUP_weight_cont p4Q2PZ37AUP_weight_convolution

theorem p4Q2PZ37AUP_project_channel_zero (n : ℕ) : P n*S n = 0 := by
  calc
    _ = Avg n (fun _ => 1)*Avg n v := by rw [p4Q2PZ37AUO_average_one]; rfl
    _ = Avg n (fun _ => 0) :=
      p4Q2PZ37AUO_average_convolution n (fun _ => 1) v (fun _ => 0)
        continuous_const p4Q2PZ37AUP_weight_cont (fun t => by
          simpa only [one_mul] using p4Q2PZ37AUP_weight_shift_mean_zero t)
    _ = _ := p4Q2PZ37AUP_average_zero n

theorem p4Q2PZ37AUP_channel_project_zero (n : ℕ) : S n*P n = 0 := by
  calc
    _ = Avg n v*Avg n (fun _ => 1) := by rw [p4Q2PZ37AUO_average_one]; rfl
    _ = Avg n (fun _ => 0) :=
      p4Q2PZ37AUO_average_convolution n v (fun _ => 1) (fun _ => 0)
        p4Q2PZ37AUP_weight_cont continuous_const (fun _ => by
          simpa only [mul_one] using p4Q2PZ37AUP_weight_mean_zero)
    _ = _ := p4Q2PZ37AUP_average_zero n

theorem p4Q2PZ37AUP_first_second_zero (n : ℕ) : Q n*S n = 0 := by
  change Avg n w*Avg n v = 0
  rw [p4Q2PZ37AUO_average_convolution n w v (fun _ => 0)
    p4Q2PZ37AUO_weight_cont p4Q2PZ37AUP_weight_cont p4Q2PZ37AUP_first_second_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUP_second_first_zero (n : ℕ) : S n*Q n = 0 := by
  change Avg n v*Avg n w = 0
  rw [p4Q2PZ37AUO_average_convolution n v w (fun _ => 0)
    p4Q2PZ37AUP_weight_cont p4Q2PZ37AUO_weight_cont p4Q2PZ37AUP_second_first_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUP_channel_odd_zero (n : ℕ) (hn : Odd n) : S n = 0 := by
  ext i j
  change (∫ g : G, v g*R n g i j ∂eta) = 0
  have h := p4Q2PZ37AUJ_left_integral (fun g => v g*R n g i j)
    (p4Q2PZ37AUP_weight_cont.mul (p4Q2PZ37AUJ_tensor_cont n i j)) Center
  have hp (g : G) : v (Center*g)*R n (Center*g) i j = -(v g*R n g i j) := by
    rw [p4Q2PZ37AUP_weight_center,p4Q2PZ37AUJ_tensor_center,hn.neg_one_pow]
    ring
  simp_rw [hp,integral_neg] at h
  linarith only [h]

theorem p4Q2PZ37AUP_channel_residual (n : ℕ) :
    p4Q2PZ37AUM_residual n n (S n) = S n := by
  rw [p4Q2PZ37AUM_residual,
    p4Q2PZ37AUM_lift_invariant_right n n (S n) (p4Q2PZ37AUP_channel_inter n),
    p4Q2PZ37AUP_channel_project_zero,sub_zero]

theorem p4Q2PZ37AUP_average_trace (n : ℕ) (f : G → ℝ) (hf : Continuous f) :
    Matrix.trace (Avg n f) = ∫ g : G, f g*Matrix.trace (R n g) ∂eta := by
  calc
    _ = ∫ g : G, ∑ i : Word n, f g*R n g i i ∂eta := by
      change (∑ i : Word n, ∫ g : G, f g*R n g i i ∂eta) = _
      exact (integral_finset_sum _ (fun i _ => aup_integrable
        (hf.mul (p4Q2PZ37AUJ_tensor_cont n i i)))).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (∑ i : Word n, f g*R n g i i) = f g*Matrix.trace (R n g)
      rw [← Finset.mul_sum]
      rfl

private theorem aup_trace_cont (n : ℕ) : Continuous (fun g : G => Matrix.trace (R n g)) := by
  simp_rw [p4Q2PZ37AUJ_tensor_trace]
  exact (continuous_const.mul aup_chi_cont).pow n

theorem p4Q2PZ37AUP_channel_trace (n : ℕ) :
    Matrix.trace (S n) = (3/4:ℝ)*Matrix.trace (P (n+2))-3*Matrix.trace (P n) := by
  change Matrix.trace (Avg n v) = _
  rw [p4Q2PZ37AUP_average_trace n v p4Q2PZ37AUP_weight_cont]
  calc
    _ = ∫ g : G, (3/4:ℝ)*Matrix.trace (R (n+2) g)-3*Matrix.trace (R n g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change v g*Matrix.trace (R n g) =
        (3/4:ℝ)*Matrix.trace (R (n+2) g)-3*Matrix.trace (R n g)
      rw [p4Q2PZ37AUJ_tensor_trace,p4Q2PZ37AUJ_tensor_trace,p4Q2PZ37AUP_weight,pow_add]
      ring
    _ = _ := by
      have hf : Integrable (fun g : G => (3/4:ℝ)*Matrix.trace (R (n+2) g)) eta :=
        aup_integrable (continuous_const.mul (aup_trace_cont (n+2)))
      have hh : Integrable (fun g : G => (3:ℝ)*Matrix.trace (R n g)) eta :=
        aup_integrable (continuous_const.mul (aup_trace_cont n))
      rw [integral_sub hf hh,integral_const_mul,integral_const_mul,
        ← p4Q2PZ37AUJ_project_trace,← p4Q2PZ37AUJ_project_trace]

theorem p4Q2PZ37AUP_even_trace (m : ℕ) :
    (S (2*m)).trace = (3:ℝ)*(4:ℝ)^m*((catalan (m+1):ℝ)-(catalan m:ℝ)) := by
  have h : Matrix.trace (P (2*m+2)) = Matrix.trace (P (2*(m+1))) :=
    congrArg (fun k : ℕ => Matrix.trace (P k)) (by omega)
  rw [p4Q2PZ37AUP_channel_trace,h,p4Q2PZ37AUK_even_trace_catalan,
    p4Q2PZ37AUK_even_trace_catalan]
  push_cast
  rw [pow_succ]
  ring

def p4Q2PZ37AUP_linear (n : ℕ) : (Word n → ℝ) →ₗ[ℝ] (Word n → ℝ) :=
  Matrix.toLin' (S n)
local notation "T" => p4Q2PZ37AUP_linear

def p4Q2PZ37AUP_range (n : ℕ) : Submodule ℝ (Word n → ℝ) :=
  LinearMap.range (T n)
local notation "Ch" => p4Q2PZ37AUP_range

theorem p4Q2PZ37AUP_isProj (n : ℕ) : LinearMap.IsProj (Ch n) (T n) where
  map_mem := fun x => ⟨x,rfl⟩
  map_id := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    change (S n).mulVec y = x at hy
    change (S n).mulVec x = x
    rw [← hy,Matrix.mulVec_mulVec,p4Q2PZ37AUP_channel_idempotent]

theorem p4Q2PZ37AUP_trace_rank (n : ℕ) :
    (S n).trace = ((S n).rank : ℝ) := by
  calc
    _ = LinearMap.trace ℝ (Word n → ℝ) (T n) :=
      (Matrix.trace_toLin'_eq (S n)).symm
    _ = (Module.finrank ℝ (Ch n) : ℝ) := (p4Q2PZ37AUP_isProj n).trace
    _ = _ := rfl

theorem p4Q2PZ37AUP_even_rank_balance (m : ℕ) :
    (S (2*m)).rank+3*4^m*catalan m = 3*4^m*catalan (m+1) := by
  have h := p4Q2PZ37AUP_even_trace m
  rw [p4Q2PZ37AUP_trace_rank] at h
  have he : ((S (2*m)).rank : ℝ)+3*4^m*(catalan m:ℝ) =
      3*4^m*(catalan (m+1):ℝ) := by rw [h]; ring
  exact_mod_cast he

def p4Q2PZ37AUP_remainder (n : ℕ) : AUPMat n n := 1-(P n+S n)
local notation "K" => p4Q2PZ37AUP_remainder

theorem p4Q2PZ37AUP_sum_idempotent (n : ℕ) :
    (P n+S n)*(P n+S n) = P n+S n := by
  simp only [Matrix.add_mul,Matrix.mul_add,p4Q2PZ37AUJ_project_idempotent,
    p4Q2PZ37AUP_channel_idempotent,p4Q2PZ37AUP_project_channel_zero,
    p4Q2PZ37AUP_channel_project_zero,add_zero,zero_add]

theorem p4Q2PZ37AUP_remainder_idempotent (n : ℕ) : K n*K n = K n := by
  unfold p4Q2PZ37AUP_remainder
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    p4Q2PZ37AUP_sum_idempotent,sub_self,sub_zero]

theorem p4Q2PZ37AUP_remainder_symmetric (n : ℕ) : (K n).transpose = K n := by
  unfold p4Q2PZ37AUP_remainder
  rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_add,
    p4Q2PZ37AUJ_project_symmetric,p4Q2PZ37AUP_channel_symmetric]

theorem p4Q2PZ37AUP_remainder_trace (n : ℕ) :
    (K n).trace = (4:ℝ)^n-(P n).trace-(S n).trace := by
  unfold p4Q2PZ37AUP_remainder
  rw [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_one,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  ring

theorem p4Q2PZ37AUP_energy_zero (n : ℕ) (A : AUPMat n n)
    (h : Matrix.trace (A.transpose*A) = 0) : A = 0 := by
  change (∑ j : Word n, ∑ i : Word n, A i j*A i j) = 0 at h
  ext i j
  change A i j = 0
  have h1 : A i j*A i j ≤ ∑ k : Word n, A k j*A k j :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (A k j)) (Finset.mem_univ i)
  have h2 : (∑ k : Word n, A k j*A k j) ≤ ∑ a : Word n, ∑ k : Word n, A k a*A k a :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun k _ => mul_self_nonneg (A k a)))
      (Finset.mem_univ j)
  have hle := h1.trans h2
  rw [h] at hle
  have hz : A i j*A i j = 0 := le_antisymm hle (mul_self_nonneg (A i j))
  exact (mul_eq_zero.mp hz).elim id id

theorem p4Q2PZ37AUP_two_trace : (S 2).trace = 12 := by
  have h := p4Q2PZ37AUP_even_trace 1
  change (S 2).trace = (3:ℝ)*4^1*((catalan 2:ℝ)-(catalan 1:ℝ)) at h
  norm_num [catalan_two,catalan_one] at h
  exact h

theorem p4Q2PZ37AUP_two_complete : P 2+S 2 = 1 := by
  have hp : (P 2).trace = 4 := by
    have h := p4Q2PZ37AUK_even_trace_catalan 1
    change (P 2).trace = ((4^1*catalan 1:ℕ):ℝ) at h
    norm_num [catalan_one] at h
    exact h
  have ht : (K 2).trace = 0 := by
    rw [p4Q2PZ37AUP_remainder_trace,hp,p4Q2PZ37AUP_two_trace]
    norm_num
  have he : Matrix.trace ((K 2).transpose*K 2) = 0 := by
    rw [p4Q2PZ37AUP_remainder_symmetric,p4Q2PZ37AUP_remainder_idempotent,ht]
  have hz := p4Q2PZ37AUP_energy_zero 2 (K 2) he
  change (1:AUPMat 2 2)-(P 2+S 2) = 0 at hz
  exact (sub_eq_zero.mp hz).symm

theorem p4Q2PZ37AUP_four_remainder_trace : (K 4).trace = 80 := by
  have hp := p4Q2PZ37AUK_even_trace_catalan 2
  change (P 4).trace = ((4^2*catalan 2:ℕ):ℝ) at hp
  have hs := p4Q2PZ37AUP_even_trace 2
  change (S 4).trace = (3:ℝ)*4^2*((catalan 3:ℝ)-(catalan 2:ℝ)) at hs
  rw [p4Q2PZ37AUP_remainder_trace,hp,hs]
  norm_num [catalan_two,catalan_three]

theorem p4Q2PZ37AUP_four_remainder_nonzero : K 4 ≠ 0 := by
  intro h
  have ht : (K 4).trace = 0 := by rw [h,Matrix.trace_zero]
  rw [p4Q2PZ37AUP_four_remainder_trace] at ht
  norm_num at ht

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_chi_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_relative_sym
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_relative_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_chi_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_chi_shift_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_chi_square_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_weight_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_weight_cyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_weight_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_weight_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_weight_shift_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_weight_mean_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_weight_shift_mean_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_weight_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_first_second_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_second_first_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_average_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_channel_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_channel_natural
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_channel_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_channel_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_project_channel_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_channel_project_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_first_second_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_second_first_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_channel_odd_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_channel_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_average_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_channel_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_even_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_isProj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_trace_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_even_rank_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_sum_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_remainder_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_remainder_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_remainder_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_energy_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_two_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_two_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_four_remainder_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUP_four_remainder_nonzero
