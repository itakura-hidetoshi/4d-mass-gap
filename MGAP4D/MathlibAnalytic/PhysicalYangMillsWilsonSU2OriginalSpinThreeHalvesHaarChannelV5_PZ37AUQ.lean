import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSpinOneHaarChannelV5_PZ37AUP
import Mathlib.Tactic

/-! AUQ R2A: third character-weighted Haar channel on the genuine
real tensor powers. Reuse the actual fourth and sixth relative Haar
moments and the AUO/AUP averaging algebra. Orthogonal channel
resolution at degree three is proved without assuming a complete
irreducible classification. Higher degrees, lattice boundary
identification and transfer-spectrum estimates remain separate. -/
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
local notation "S" => p4Q2PZ37AUP_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "Avg" => p4Q2PZ37AUO_average
local notation "w" => p4Q2PZ37AUO_weight
local notation "v" => p4Q2PZ37AUP_weight
local notation "Center" => p4Q2PZ35D4_centralMinusOne
private abbrev AUQMat (m n : ℕ) := Matrix (Word m) (Word n) ℝ

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private theorem auq_integrable {f : G → ℝ} (hf : Continuous f) :
    Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem auq_chi_cont : Continuous chi :=
  continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)

private theorem auq_shift_cont (t : G) : Continuous (fun g : G => chi (g⁻¹*t)) :=
  auq_chi_cont.comp (continuous_id.inv.mul continuous_const)

private theorem auq_odd_integral (f : G → ℝ) (hf : Continuous f)
    (hp : ∀ g : G, f (Center*g) = -f g) : (∫ g : G, f g ∂eta) = 0 := by
  have h := p4Q2PZ37AUJ_left_integral f hf Center
  simp_rw [hp,integral_neg] at h
  linarith only [h]

theorem p4Q2PZ37AUQ_chi_cube_linear (t : G) :
    (∫ g : G, chi g^3*chi (g⁻¹*t) ∂eta) = chi t/8 := by
  have h := p4Q2PZ37ATU_relative_four (1:G) 1 1 t
  simp only [inv_one,one_mul,p4Q2PZ37AUP_chi_one] at h
  calc
    _ = ∫ g : G, chi g*chi g*chi g*chi (t⁻¹*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change chi g^3*chi (g⁻¹*t) = chi g*chi g*chi g*chi (t⁻¹*g)
      rw [p4Q2PZ37AUP_relative_sym g t]
      ring
    _ = _ := h.trans (by ring)

theorem p4Q2PZ37AUQ_chi_linear_cube (t : G) :
    (∫ g : G, chi g*chi (g⁻¹*t)^3 ∂eta) = chi t/8 := by
  have h := p4Q2PZ37ATU_relative_four (1:G) t t t
  simp only [inv_one,one_mul,inv_mul_cancel,p4Q2PZ37AUP_chi_one] at h
  calc
    _ = ∫ g : G, chi g*chi (t⁻¹*g)*chi (t⁻¹*g)*chi (t⁻¹*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change chi g*chi (g⁻¹*t)^3 = chi g*chi (t⁻¹*g)*chi (t⁻¹*g)*chi (t⁻¹*g)
      rw [p4Q2PZ37AUP_relative_sym g t]
      ring
    _ = _ := h.trans (by ring)

/-- Nine single-cross and six triple-cross pairings of the genuine
sixth tensor. -/
theorem p4Q2PZ37AUQ_chi_cube_pair (t : G) :
    (∫ g : G, chi g^3*chi (g⁻¹*t)^3 ∂eta) = (9*chi t+6*chi t^3)/192 := by
  have h := p4Q2PZ37AUB_relative_sixth (1:G) 1 1 t t t
  simp only [p4Q2PZ37AUB_pairSix,inv_one,one_mul,inv_mul_cancel,p4Q2PZ37AUP_chi_one] at h
  calc
    _ = ∫ g : G, chi g*chi g*chi g*chi (t⁻¹*g)*chi (t⁻¹*g)*chi (t⁻¹*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change chi g^3*chi (g⁻¹*t)^3 =
        chi g*chi g*chi g*chi (t⁻¹*g)*chi (t⁻¹*g)*chi (t⁻¹*g)
      rw [p4Q2PZ37AUP_relative_sym g t]
      ring
    _ = _ := h.trans (by ring)

def p4Q2PZ37AUQ_weight (g : G) : ℝ := 32*chi g^3-16*chi g
local notation "z" => p4Q2PZ37AUQ_weight

theorem p4Q2PZ37AUQ_weight_cont : Continuous z :=
  (continuous_const.mul (auq_chi_cont.pow 3)).sub (continuous_const.mul auq_chi_cont)

theorem p4Q2PZ37AUQ_weight_cyclic (a b : G) : z (a*b) = z (b*a) := by
  unfold p4Q2PZ37AUQ_weight
  rw [p4Q2PZ35D5_originalCharacter_mul_comm]

theorem p4Q2PZ37AUQ_weight_inv (g : G) : z g⁻¹ = z g := by
  unfold p4Q2PZ37AUQ_weight
  rw [p4Q2PZ35D5_originalCharacter_inv]

theorem p4Q2PZ37AUQ_weight_center (g : G) : z (Center*g) = -z g := by
  unfold p4Q2PZ37AUQ_weight
  rw [p4Q2PZ35D4_originalCharacter_centralFlip]
  ring

theorem p4Q2PZ37AUQ_weight_shift_center (g t : G) :
    z ((Center*g)⁻¹*t) = -z (g⁻¹*t) := by
  unfold p4Q2PZ37AUQ_weight
  rw [p4Q2PZ37AUP_relative_center]
  ring

theorem p4Q2PZ37AUQ_weight_mean_zero : (∫ g : G, z g ∂eta) = 0 :=
  auq_odd_integral z p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUQ_weight_center

theorem p4Q2PZ37AUQ_weight_shift_mean_zero (t : G) :
    (∫ g : G, z (g⁻¹*t) ∂eta) = 0 :=
  auq_odd_integral (fun g => z (g⁻¹*t))
    (p4Q2PZ37AUQ_weight_cont.comp (continuous_id.inv.mul continuous_const))
    (fun g => p4Q2PZ37AUQ_weight_shift_center g t)

theorem p4Q2PZ37AUQ_weight_convolution (t : G) :
    (∫ g : G, z g*z (g⁻¹*t) ∂eta) = z t := by
  let x : G → ℝ := chi
  let y : G → ℝ := fun g => chi (g⁻¹*t)
  have hx : Continuous x := auq_chi_cont
  have hy : Continuous y := auq_shift_cont t
  have ha : Integrable (fun g : G => (1024:ℝ)*(x g^3*y g^3)) eta :=
    auq_integrable (continuous_const.mul ((hx.pow 3).mul (hy.pow 3)))
  have hb : Integrable (fun g : G => (512:ℝ)*(x g^3*y g)) eta :=
    auq_integrable (continuous_const.mul ((hx.pow 3).mul hy))
  have hc : Integrable (fun g : G => (512:ℝ)*(x g*y g^3)) eta :=
    auq_integrable (continuous_const.mul (hx.mul (hy.pow 3)))
  have hd : Integrable (fun g : G => (256:ℝ)*(x g*y g)) eta :=
    auq_integrable (continuous_const.mul (hx.mul hy))
  have hab : Integrable (fun g : G => (1024:ℝ)*(x g^3*y g^3)-512*(x g^3*y g)) eta :=
    ha.sub hb
  have habc : Integrable (fun g : G =>
      (1024:ℝ)*(x g^3*y g^3)-512*(x g^3*y g)-512*(x g*y g^3)) eta :=
    hab.sub hc
  calc
    _ = ∫ g : G, 1024*(x g^3*y g^3)-512*(x g^3*y g)-512*(x g*y g^3)+256*(x g*y g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (32*chi g^3-16*chi g)*(32*chi (g⁻¹*t)^3-16*chi (g⁻¹*t)) =
        1024*(chi g^3*chi (g⁻¹*t)^3)-512*(chi g^3*chi (g⁻¹*t))-
          512*(chi g*chi (g⁻¹*t)^3)+256*(chi g*chi (g⁻¹*t))
      ring
    _ = 1024*(∫ g : G, x g^3*y g^3 ∂eta)-512*(∫ g : G, x g^3*y g ∂eta)-
        512*(∫ g : G, x g*y g^3 ∂eta)+256*(∫ g : G, x g*y g ∂eta) := by
      rw [integral_add habc hd,integral_sub hab hc,integral_sub ha hb]
      simp only [integral_const_mul]
    _ = _ := by
      change 1024*(∫ g : G, chi g^3*chi (g⁻¹*t)^3 ∂eta)-
        512*(∫ g : G, chi g^3*chi (g⁻¹*t) ∂eta)-
        512*(∫ g : G, chi g*chi (g⁻¹*t)^3 ∂eta)+
        256*(∫ g : G, chi g*chi (g⁻¹*t) ∂eta) = 32*chi t^3-16*chi t
      rw [p4Q2PZ37AUQ_chi_cube_pair,p4Q2PZ37AUQ_chi_cube_linear,
        p4Q2PZ37AUQ_chi_linear_cube,p4Q2PZ35D4_originalOneLinkHaar_characterQuarter]
      ring

theorem p4Q2PZ37AUQ_first_third_convolution_zero (t : G) :
    (∫ g : G, w g*z (g⁻¹*t) ∂eta) = 0 := by
  have hf : Integrable (fun g : G => (128:ℝ)*(chi g*chi (g⁻¹*t)^3)) eta :=
    auq_integrable (continuous_const.mul (auq_chi_cont.mul ((auq_shift_cont t).pow 3)))
  have hh : Integrable (fun g : G => (64:ℝ)*(chi g*chi (g⁻¹*t))) eta :=
    auq_integrable (continuous_const.mul (auq_chi_cont.mul (auq_shift_cont t)))
  calc
    _ = ∫ g : G, 128*(chi g*chi (g⁻¹*t)^3)-64*(chi g*chi (g⁻¹*t)) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (4*chi g)*(32*chi (g⁻¹*t)^3-16*chi (g⁻¹*t)) =
        128*(chi g*chi (g⁻¹*t)^3)-64*(chi g*chi (g⁻¹*t))
      ring
    _ = _ := by
      rw [integral_sub hf hh,integral_const_mul,integral_const_mul,
        p4Q2PZ37AUQ_chi_linear_cube,p4Q2PZ35D4_originalOneLinkHaar_characterQuarter]
      ring

theorem p4Q2PZ37AUQ_third_first_convolution_zero (t : G) :
    (∫ g : G, z g*w (g⁻¹*t) ∂eta) = 0 := by
  have hf : Integrable (fun g : G => (128:ℝ)*(chi g^3*chi (g⁻¹*t))) eta :=
    auq_integrable (continuous_const.mul ((auq_chi_cont.pow 3).mul (auq_shift_cont t)))
  have hh : Integrable (fun g : G => (64:ℝ)*(chi g*chi (g⁻¹*t))) eta :=
    auq_integrable (continuous_const.mul (auq_chi_cont.mul (auq_shift_cont t)))
  calc
    _ = ∫ g : G, 128*(chi g^3*chi (g⁻¹*t))-64*(chi g*chi (g⁻¹*t)) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (32*chi g^3-16*chi g)*(4*chi (g⁻¹*t)) =
        128*(chi g^3*chi (g⁻¹*t))-64*(chi g*chi (g⁻¹*t))
      ring
    _ = _ := by
      rw [integral_sub hf hh,integral_const_mul,integral_const_mul,
        p4Q2PZ37AUQ_chi_cube_linear,p4Q2PZ35D4_originalOneLinkHaar_characterQuarter]
      ring

theorem p4Q2PZ37AUQ_second_third_convolution_zero (t : G) :
    (∫ g : G, v g*z (g⁻¹*t) ∂eta) = 0 := by
  apply auq_odd_integral (fun g => v g*z (g⁻¹*t))
    (p4Q2PZ37AUP_weight_cont.mul
      (p4Q2PZ37AUQ_weight_cont.comp (continuous_id.inv.mul continuous_const)))
  intro g
  rw [p4Q2PZ37AUP_weight_center,p4Q2PZ37AUQ_weight_shift_center]
  ring

theorem p4Q2PZ37AUQ_third_second_convolution_zero (t : G) :
    (∫ g : G, z g*v (g⁻¹*t) ∂eta) = 0 := by
  apply auq_odd_integral (fun g => z g*v (g⁻¹*t))
    (p4Q2PZ37AUQ_weight_cont.mul
      (p4Q2PZ37AUP_weight_cont.comp (continuous_id.inv.mul continuous_const)))
  intro g
  rw [p4Q2PZ37AUQ_weight_center,p4Q2PZ37AUP_weight_shift_center]
  ring

def p4Q2PZ37AUQ_channel (n : ℕ) : AUQMat n n := Avg n z
local notation "J" => p4Q2PZ37AUQ_channel

theorem p4Q2PZ37AUQ_channel_inter (n : ℕ) : IT n n (J n) :=
  p4Q2PZ37AUO_average_inter n z p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUQ_weight_cyclic

theorem p4Q2PZ37AUQ_channel_natural (m n : ℕ) (A : AUQMat m n)
    (hA : IT m n A) : A*J n = J m*A :=
  p4Q2PZ37AUO_average_natural m n A hA z p4Q2PZ37AUQ_weight_cont

theorem p4Q2PZ37AUQ_channel_symmetric (n : ℕ) : (J n).transpose = J n :=
  p4Q2PZ37AUO_average_transpose n z p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUQ_weight_inv

theorem p4Q2PZ37AUQ_channel_idempotent (n : ℕ) : J n*J n = J n :=
  p4Q2PZ37AUO_average_convolution n z z z p4Q2PZ37AUQ_weight_cont
    p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUQ_weight_convolution

theorem p4Q2PZ37AUQ_project_channel_zero (n : ℕ) : P n*J n = 0 := by
  calc
    _ = Avg n (fun _ => 1)*Avg n z := by rw [p4Q2PZ37AUO_average_one]; rfl
    _ = Avg n (fun _ => 0) :=
      p4Q2PZ37AUO_average_convolution n (fun _ => 1) z (fun _ => 0)
        continuous_const p4Q2PZ37AUQ_weight_cont (fun t => by
          simpa only [one_mul] using p4Q2PZ37AUQ_weight_shift_mean_zero t)
    _ = _ := p4Q2PZ37AUP_average_zero n

theorem p4Q2PZ37AUQ_channel_project_zero (n : ℕ) : J n*P n = 0 := by
  calc
    _ = Avg n z*Avg n (fun _ => 1) := by rw [p4Q2PZ37AUO_average_one]; rfl
    _ = Avg n (fun _ => 0) :=
      p4Q2PZ37AUO_average_convolution n z (fun _ => 1) (fun _ => 0)
        p4Q2PZ37AUQ_weight_cont continuous_const (fun _ => by
          simpa only [mul_one] using p4Q2PZ37AUQ_weight_mean_zero)
    _ = _ := p4Q2PZ37AUP_average_zero n

theorem p4Q2PZ37AUQ_first_third_zero (n : ℕ) : Q n*J n = 0 := by
  change Avg n w*Avg n z = 0
  rw [p4Q2PZ37AUO_average_convolution n w z (fun _ => 0)
    p4Q2PZ37AUO_weight_cont p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUQ_first_third_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUQ_third_first_zero (n : ℕ) : J n*Q n = 0 := by
  change Avg n z*Avg n w = 0
  rw [p4Q2PZ37AUO_average_convolution n z w (fun _ => 0)
    p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUO_weight_cont p4Q2PZ37AUQ_third_first_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUQ_second_third_zero (n : ℕ) : S n*J n = 0 := by
  change Avg n v*Avg n z = 0
  rw [p4Q2PZ37AUO_average_convolution n v z (fun _ => 0)
    p4Q2PZ37AUP_weight_cont p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUQ_second_third_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUQ_third_second_zero (n : ℕ) : J n*S n = 0 := by
  change Avg n z*Avg n v = 0
  rw [p4Q2PZ37AUO_average_convolution n z v (fun _ => 0)
    p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUP_weight_cont p4Q2PZ37AUQ_third_second_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUQ_channel_even_zero (n : ℕ) (hn : Even n) : J n = 0 := by
  ext i j
  change (∫ g : G, z g*R n g i j ∂eta) = 0
  apply auq_odd_integral (fun g => z g*R n g i j)
    (p4Q2PZ37AUQ_weight_cont.mul (p4Q2PZ37AUJ_tensor_cont n i j))
  intro g
  rw [p4Q2PZ37AUQ_weight_center,p4Q2PZ37AUJ_tensor_center,hn.neg_one_pow,one_mul]
  ring

theorem p4Q2PZ37AUQ_channel_residual (n : ℕ) :
    p4Q2PZ37AUM_residual n n (J n) = J n := by
  rw [p4Q2PZ37AUM_residual,
    p4Q2PZ37AUM_lift_invariant_right n n (J n) (p4Q2PZ37AUQ_channel_inter n),
    p4Q2PZ37AUQ_channel_project_zero,sub_zero]

private theorem auq_trace_cont (n : ℕ) : Continuous (fun g : G => Matrix.trace (R n g)) := by
  simp_rw [p4Q2PZ37AUJ_tensor_trace]
  exact (continuous_const.mul auq_chi_cont).pow n

theorem p4Q2PZ37AUQ_channel_trace (n : ℕ) :
    (J n).trace = (1/2:ℝ)*(P (n+3)).trace-4*(P (n+1)).trace := by
  change Matrix.trace (Avg n z) = _
  rw [p4Q2PZ37AUP_average_trace n z p4Q2PZ37AUQ_weight_cont]
  calc
    _ = ∫ g : G, (1/2:ℝ)*(R (n+3) g).trace-4*(R (n+1) g).trace ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change z g*(R n g).trace = (1/2:ℝ)*(R (n+3) g).trace-4*(R (n+1) g).trace
      simp only [p4Q2PZ37AUJ_tensor_trace,p4Q2PZ37AUQ_weight,pow_add]
      ring
    _ = _ := by
      have hf : Integrable (fun g : G => (1/2:ℝ)*(R (n+3) g).trace) eta :=
        auq_integrable (continuous_const.mul (auq_trace_cont (n+3)))
      have hh : Integrable (fun g : G => (4:ℝ)*(R (n+1) g).trace) eta :=
        auq_integrable (continuous_const.mul (auq_trace_cont (n+1)))
      rw [integral_sub hf hh,integral_const_mul,integral_const_mul,
        ← p4Q2PZ37AUJ_project_trace,← p4Q2PZ37AUJ_project_trace]

theorem p4Q2PZ37AUQ_odd_trace (m : ℕ) :
    (J (2*m+1)).trace = (8:ℝ)*4^m*((catalan (m+2):ℝ)-2*(catalan (m+1):ℝ)) := by
  have h3 : (P (2*m+1+3)).trace = (P (2*(m+2))).trace :=
    congrArg (fun k : ℕ => Matrix.trace (P k)) (by omega)
  have h1 : (P (2*m+1+1)).trace = (P (2*(m+1))).trace :=
    congrArg (fun k : ℕ => Matrix.trace (P k)) (by omega)
  rw [p4Q2PZ37AUQ_channel_trace,h3,h1,p4Q2PZ37AUK_even_trace_catalan,
    p4Q2PZ37AUK_even_trace_catalan]
  push_cast
  simp only [pow_add]
  ring

def p4Q2PZ37AUQ_linear (n : ℕ) : (Word n → ℝ) →ₗ[ℝ] (Word n → ℝ) :=
  Matrix.toLin' (J n)
local notation "T" => p4Q2PZ37AUQ_linear

def p4Q2PZ37AUQ_range (n : ℕ) : Submodule ℝ (Word n → ℝ) :=
  LinearMap.range (T n)
local notation "Ch" => p4Q2PZ37AUQ_range

theorem p4Q2PZ37AUQ_isProj (n : ℕ) : LinearMap.IsProj (Ch n) (T n) where
  map_mem := fun x => ⟨x,rfl⟩
  map_id := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    change (J n).mulVec y = x at hy
    change (J n).mulVec x = x
    rw [← hy,Matrix.mulVec_mulVec,p4Q2PZ37AUQ_channel_idempotent]

theorem p4Q2PZ37AUQ_trace_rank (n : ℕ) :
    (J n).trace = ((J n).rank : ℝ) := by
  calc
    _ = LinearMap.trace ℝ (Word n → ℝ) (T n) :=
      (Matrix.trace_toLin'_eq (J n)).symm
    _ = (Module.finrank ℝ (Ch n) : ℝ) := (p4Q2PZ37AUQ_isProj n).trace
    _ = _ := rfl

theorem p4Q2PZ37AUQ_odd_rank_balance (m : ℕ) :
    (J (2*m+1)).rank+16*4^m*catalan (m+1) = 8*4^m*catalan (m+2) := by
  have h := p4Q2PZ37AUQ_odd_trace m
  rw [p4Q2PZ37AUQ_trace_rank] at h
  have he : ((J (2*m+1)).rank : ℝ)+16*4^m*(catalan (m+1):ℝ) =
      8*4^m*(catalan (m+2):ℝ) := by rw [h]; ring
  exact_mod_cast he

def p4Q2PZ37AUQ_remainder (n : ℕ) : AUQMat n n := 1-(Q n+J n)
local notation "K" => p4Q2PZ37AUQ_remainder

theorem p4Q2PZ37AUQ_sum_idempotent (n : ℕ) :
    (Q n+J n)*(Q n+J n) = Q n+J n := by
  simp only [Matrix.add_mul,Matrix.mul_add,p4Q2PZ37AUO_channel_idempotent,
    p4Q2PZ37AUQ_channel_idempotent,p4Q2PZ37AUQ_first_third_zero,
    p4Q2PZ37AUQ_third_first_zero,add_zero,zero_add]

theorem p4Q2PZ37AUQ_remainder_idempotent (n : ℕ) : K n*K n = K n := by
  unfold p4Q2PZ37AUQ_remainder
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    p4Q2PZ37AUQ_sum_idempotent,sub_self,sub_zero]

theorem p4Q2PZ37AUQ_remainder_symmetric (n : ℕ) : (K n).transpose = K n := by
  unfold p4Q2PZ37AUQ_remainder
  rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_add,
    p4Q2PZ37AUO_channel_symmetric,p4Q2PZ37AUQ_channel_symmetric]

theorem p4Q2PZ37AUQ_remainder_trace (n : ℕ) :
    (K n).trace = (4:ℝ)^n-(Q n).trace-(J n).trace := by
  unfold p4Q2PZ37AUQ_remainder
  rw [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_one,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  ring

theorem p4Q2PZ37AUQ_three_trace : (J 3).trace = 32 := by
  have h := p4Q2PZ37AUQ_odd_trace 1
  change (J 3).trace = (8:ℝ)*4^1*((catalan 3:ℝ)-2*(catalan 2:ℝ)) at h
  norm_num [catalan_two,catalan_three] at h
  exact h

theorem p4Q2PZ37AUQ_three_complete : Q 3+J 3 = 1 := by
  have ht : (K 3).trace = 0 := by
    rw [p4Q2PZ37AUQ_remainder_trace,p4Q2PZ37AUO_three_trace,p4Q2PZ37AUQ_three_trace]
    norm_num
  have he : Matrix.trace ((K 3).transpose*K 3) = 0 := by
    rw [p4Q2PZ37AUQ_remainder_symmetric,p4Q2PZ37AUQ_remainder_idempotent,ht]
  have hz := p4Q2PZ37AUP_energy_zero 3 (K 3) he
  change (1:AUQMat 3 3)-(Q 3+J 3) = 0 at hz
  exact (sub_eq_zero.mp hz).symm

theorem p4Q2PZ37AUQ_three_complement :
    J 3 = (1:AUQMat 3 3)-Q 3 := by
  have h := p4Q2PZ37AUQ_three_complete
  rw [← h]
  abel

theorem p4Q2PZ37AUQ_one_complete : Q 1 = 1 := by
  have hq := p4Q2PZ37AUO_channel_odd_trace 0
  change (Q 1).trace = ((4^1*catalan 1:ℕ):ℝ) at hq
  have hj := p4Q2PZ37AUQ_odd_trace 0
  change (J 1).trace = (8:ℝ)*4^0*((catalan 2:ℝ)-2*(catalan 1:ℝ)) at hj
  norm_num [catalan_two,catalan_one] at hq hj
  have he : Matrix.trace ((J 1).transpose*J 1) = 0 := by
    rw [p4Q2PZ37AUQ_channel_symmetric,p4Q2PZ37AUQ_channel_idempotent,hj]
  have hj0 := p4Q2PZ37AUP_energy_zero 1 (J 1) he
  have ht : (K 1).trace = 0 := by
    rw [p4Q2PZ37AUQ_remainder_trace,hq,hj]
    norm_num
  have heK : Matrix.trace ((K 1).transpose*K 1) = 0 := by
    rw [p4Q2PZ37AUQ_remainder_symmetric,p4Q2PZ37AUQ_remainder_idempotent,ht]
  have hz := p4Q2PZ37AUP_energy_zero 1 (K 1) heK
  change (1:AUQMat 1 1)-(Q 1+J 1) = 0 at hz
  rw [hj0,add_zero] at hz
  exact (sub_eq_zero.mp hz).symm

theorem p4Q2PZ37AUQ_five_remainder_trace : (K 5).trace = 192 := by
  have hc4 : catalan 4 = 14 := by
    rw [catalan_eq_centralBinom_div]
    norm_num [Nat.centralBinom,Nat.choose]
  have hq := p4Q2PZ37AUO_channel_odd_trace 2
  change (Q 5).trace = ((4^3*catalan 3:ℕ):ℝ) at hq
  have hj := p4Q2PZ37AUQ_odd_trace 2
  change (J 5).trace = (8:ℝ)*4^2*((catalan 4:ℝ)-2*(catalan 3:ℝ)) at hj
  rw [p4Q2PZ37AUQ_remainder_trace,hq,hj]
  norm_num [catalan_three,hc4]

theorem p4Q2PZ37AUQ_five_remainder_nonzero : K 5 ≠ 0 := by
  intro h
  have ht : (K 5).trace = 0 := by rw [h,Matrix.trace_zero]
  rw [p4Q2PZ37AUQ_five_remainder_trace] at ht
  norm_num at ht

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_chi_cube_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_chi_linear_cube
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_chi_cube_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_weight_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_weight_cyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_weight_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_weight_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_weight_shift_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_weight_mean_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_weight_shift_mean_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_weight_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_first_third_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_third_first_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_second_third_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_third_second_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_channel_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_channel_natural
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_channel_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_channel_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_project_channel_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_channel_project_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_first_third_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_third_first_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_second_third_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_third_second_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_channel_even_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_channel_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_channel_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_odd_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_isProj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_trace_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_odd_rank_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_sum_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_remainder_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_remainder_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_remainder_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_three_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_three_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_three_complement
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_one_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_five_remainder_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUQ_five_remainder_nonzero
