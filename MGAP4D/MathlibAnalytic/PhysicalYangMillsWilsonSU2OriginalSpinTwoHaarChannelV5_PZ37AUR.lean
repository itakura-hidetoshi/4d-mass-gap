import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSpinThreeHalvesHaarChannelV5_PZ37AUQ
import Mathlib.Tactic

/-! AUR R3A: fourth character-weighted Haar channel. Count canonical
pairing rows by crossing number, not by 8! permutations. Reuse the
actual AUH mixed tensor, AUO averaging algebra, and AUP/AUQ channels.
This proves the finite fourth-channel target, not a transfer gap. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "eta" => normalizedCompactHaar G
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUJ_project
local notation "Q" => p4Q2PZ37AUO_channel
local notation "S" => p4Q2PZ37AUP_channel
local notation "J" => p4Q2PZ37AUQ_channel
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "Avg" => p4Q2PZ37AUO_average
local notation "w" => p4Q2PZ37AUO_weight
local notation "v" => p4Q2PZ37AUP_weight
local notation "z" => p4Q2PZ37AUQ_weight
local notation "Center" => p4Q2PZ35D4_centralMinusOne
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "ip" => inner ℝ
local notation "Idx" => p4Q2PZ37AUG_Slots
local notation "SE" => p4Q2PZ37AUG_slotEquiv
local notation "Rows" => p4Q2PZ37AUH_rows
private abbrev AURMat (m n : ℕ) := Matrix (Word m) (Word n) ℝ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private theorem aur_integrable {f : G → ℝ} (hf : Continuous f) :
    Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem aur_add_integrable {f h : G → ℝ} (hf : Integrable f eta)
    (hh : Integrable h eta) : Integrable (fun g => f g+h g) eta := hf.add hh
private theorem aur_sub_integrable {f h : G → ℝ} (hf : Integrable f eta)
    (hh : Integrable h eta) : Integrable (fun g => f g-h g) eta := hf.sub hh
private theorem aur_chi_cont : Continuous chi :=
  continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)
private theorem aur_shift_cont (t : G) : Continuous (fun g : G => chi (g⁻¹*t)) :=
  aur_chi_cont.comp (continuous_id.inv.mul continuous_const)
private theorem aur_odd_integral (f : G → ℝ) (hf : Continuous f)
    (hp : ∀ g : G, f (Center*g) = -f g) : (∫ g : G, f g ∂eta) = 0 := by
  have h := p4Q2PZ37AUJ_left_integral f hf Center
  simp_rw [hp,integral_neg] at h
  linarith only [h]

def p4Q2PZ37AUR_cross {m : ℕ} (p : Idx m × Idx m) : Bool :=
  if p.1.2 = p.2.2 then false else true

theorem p4Q2PZ37AUR_product_cross (m : ℕ) (c : ℝ) (ps : List (Idx m × Idx m)) :
    (ps.map (fun p => if p.1.2 = p.2.2 then (1:ℝ) else c)).prod =
      c^(ps.filter p4Q2PZ37AUR_cross).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨x,y⟩
    by_cases h : x.2 = y.2
    · simp [h,p4Q2PZ37AUR_cross,ih]
    · simp [h,p4Q2PZ37AUR_cross,ih,pow_succ,mul_comm]

theorem p4Q2PZ37AUR_eight_cross_counts :
    (Rows 4).map (fun r => (r.filter p4Q2PZ37AUR_cross).length) =
      [0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,0,0,0,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,4,4,2,4,4,2,4,4,2,2,2,2,2,2,2,4,4,2,4,4,2,4,4,2,2,2,2,2,2,2,4,4,2,4,4,2,4,4,2,2,2,2,2,2,2,4,4,2,4,4,2,4,4] := by
  rfl

theorem p4Q2PZ37AUR_eight_cross_polynomial (c : ℝ) :
    ((Rows 4).map (fun r =>
      (r.map (fun p => if p.1.2 = p.2.2 then (1:ℝ) else c)).prod)).sum =
      9+72*c^2+24*c^4 := by
  calc
    _ = (((Rows 4).map (fun r => (r.filter p4Q2PZ37AUR_cross).length)).map
        (fun k => c^k)).sum := by
      simp only [p4Q2PZ37AUR_product_cross,List.map_map,Function.comp_def]
    _ = _ := by
      rw [p4Q2PZ37AUR_eight_cross_counts]
      norm_num [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; ring

theorem p4Q2PZ37AUR_chi_four_pair (t : G) :
    (∫ g : G, chi g^4*chi (g⁻¹*t)^4 ∂eta) =
      (9+72*chi t^2+24*chi t^4)/1920 := by
  let a : Fin (4+4) → G := fun i => if i.val < 4 then 1 else t
  have ha (x : Idx 4) : a (SE 4 x) = if x.2 then t else 1 := by
    rcases x with ⟨i,b⟩
    cases b <;> fin_cases i <;> rfl
  have hp (x y : Idx 4) :
      ip (V (a (SE 4 x))) (V (a (SE 4 y))) =
        if x.2 = y.2 then (1:ℝ) else chi t := by
    rw [ha x,ha y,← p4Q2PZ37ATU_relative_inner]
    rcases x with ⟨i,b⟩
    rcases y with ⟨j,d⟩
    cases b <;> cases d
    · simp [p4Q2PZ37AUP_chi_one]
    · simp
    · simp [p4Q2PZ35D5_originalCharacter_inv]
    · simp [p4Q2PZ37AUP_chi_one]
  have h := p4Q2PZ37AUH_all_even_recursive_tensor 4 (fun i => V (a i))
  have hw : p4Q2PZ37AUH_listWeight 4 (fun x => V (a (SE 4 x))) =
      (fun r : List (Idx 4 × Idx 4) =>
        (r.map (fun p => if p.1.2 = p.2.2 then (1:ℝ) else chi t)).prod) := by
    funext r
    unfold p4Q2PZ37AUH_listWeight
    apply congrArg List.prod
    apply congrArg (fun f : Idx 4 × Idx 4 → ℝ => r.map f)
    funext p
    exact hp p.1 p.2
  rw [hw] at h
  rw [p4Q2PZ37AUR_eight_cross_polynomial] at h
  calc
    _ = ∫ g : G, ∏ i : Fin (4+4), ip (V (a i)) (V g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change chi g^4*chi (g⁻¹*t)^4 = ∏ i : Fin (4+4), ip (V (a i)) (V g)
      simp only [← p4Q2PZ37ATU_relative_inner]
      norm_num [Fin.prod_univ_succ,a,p4Q2PZ37AUP_relative_sym g t]; ring
    _ = _ := h.trans (by norm_num [Nat.factorial]; ring)

theorem p4Q2PZ37AUR_chi_four_two (t : G) :
    (∫ g : G, chi g^4*chi (g⁻¹*t)^2 ∂eta) = (3+12*chi t^2)/192 := by
  have h := p4Q2PZ37AUB_relative_sixth (1:G) 1 1 1 t t
  simp only [p4Q2PZ37AUB_pairSix,inv_one,one_mul,inv_mul_cancel,p4Q2PZ37AUP_chi_one] at h
  calc
    _ = ∫ g : G, chi g*chi g*chi g*chi g*chi (t⁻¹*g)*chi (t⁻¹*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change chi g^4*chi (g⁻¹*t)^2 = chi g*chi g*chi g*chi g*chi (t⁻¹*g)*chi (t⁻¹*g)
      rw [p4Q2PZ37AUP_relative_sym g t]
      ring
    _ = _ := h.trans (by ring)

theorem p4Q2PZ37AUR_chi_two_four (t : G) :
    (∫ g : G, chi g^2*chi (g⁻¹*t)^4 ∂eta) = (3+12*chi t^2)/192 := by
  have h := p4Q2PZ37AUB_relative_sixth (1:G) 1 t t t t
  simp only [p4Q2PZ37AUB_pairSix,inv_one,one_mul,inv_mul_cancel,p4Q2PZ37AUP_chi_one] at h
  calc
    _ = ∫ g : G, chi g*chi g*chi (t⁻¹*g)*chi (t⁻¹*g)*chi (t⁻¹*g)*chi (t⁻¹*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change chi g^2*chi (g⁻¹*t)^4 = chi g*chi g*chi (t⁻¹*g)*chi (t⁻¹*g)*chi (t⁻¹*g)*chi (t⁻¹*g)
      rw [p4Q2PZ37AUP_relative_sym g t]
      ring
    _ = _ := h.trans (by ring)

theorem p4Q2PZ37AUR_chi_four : (∫ g : G, chi g^4 ∂eta) = (1/8:ℝ) := by
  have h := p4Q2PZ37AUP_chi_square_pair (1:G)
  simp only [mul_one,p4Q2PZ35D5_originalCharacter_inv,← pow_add,p4Q2PZ37AUP_chi_one] at h
  norm_num at h
  exact h

theorem p4Q2PZ37AUR_chi_shift_four (t : G) :
    (∫ g : G, chi (g⁻¹*t)^4 ∂eta) = (1/8:ℝ) := by
  calc
    _ = ∫ g : G, chi (t⁻¹*g)^4 ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      exact congrArg (fun x : ℝ => x^4) (p4Q2PZ37AUP_relative_sym g t)
    _ = _ := (p4Q2PZ37AUJ_left_integral (fun g => chi g^4)
      (aur_chi_cont.pow 4) t⁻¹).trans p4Q2PZ37AUR_chi_four

def p4Q2PZ37AUR_weight (g : G) : ℝ := 80*chi g^4-60*chi g^2+5
local notation "u" => p4Q2PZ37AUR_weight
theorem p4Q2PZ37AUR_weight_cont : Continuous u :=
  ((continuous_const.mul (aur_chi_cont.pow 4)).sub
    (continuous_const.mul (aur_chi_cont.pow 2))).add continuous_const
theorem p4Q2PZ37AUR_weight_cyclic (a b : G) : u (a*b) = u (b*a) := by
  unfold p4Q2PZ37AUR_weight
  rw [p4Q2PZ35D5_originalCharacter_mul_comm]
theorem p4Q2PZ37AUR_weight_inv (g : G) : u g⁻¹ = u g := by
  unfold p4Q2PZ37AUR_weight
  rw [p4Q2PZ35D5_originalCharacter_inv]
theorem p4Q2PZ37AUR_weight_center (g : G) : u (Center*g) = u g := by
  unfold p4Q2PZ37AUR_weight
  rw [p4Q2PZ35D4_originalCharacter_centralFlip]
  ring
theorem p4Q2PZ37AUR_weight_shift_center (g t : G) : u ((Center*g)⁻¹*t) = u (g⁻¹*t) := by
  unfold p4Q2PZ37AUR_weight
  rw [p4Q2PZ37AUP_relative_center]
  ring
theorem p4Q2PZ37AUR_weight_mean_zero : (∫ g : G, u g ∂eta) = 0 := by
  unfold p4Q2PZ37AUR_weight
  have hf : Integrable (fun g : G => (80:ℝ)*chi g^4) eta :=
    aur_integrable (continuous_const.mul (aur_chi_cont.pow 4))
  have hh : Integrable (fun g : G => (60:ℝ)*chi g^2) eta :=
    aur_integrable (continuous_const.mul (aur_chi_cont.pow 2))
  rw [integral_add (aur_sub_integrable hf hh) (integrable_const (5:ℝ)),integral_sub hf hh,
    integral_const_mul,integral_const_mul,p4Q2PZ37AUR_chi_four,p4Q2PZ37AUP_chi_square]
  norm_num [integral_const]
theorem p4Q2PZ37AUR_weight_shift_mean_zero (t : G) :
    (∫ g : G, u (g⁻¹*t) ∂eta) = 0 := by
  calc
    _ = ∫ g : G, u (t⁻¹*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change u (g⁻¹*t) = u (t⁻¹*g)
      unfold p4Q2PZ37AUR_weight
      rw [p4Q2PZ37AUP_relative_sym g t]
    _ = _ := (p4Q2PZ37AUJ_left_integral u p4Q2PZ37AUR_weight_cont t⁻¹).trans
      p4Q2PZ37AUR_weight_mean_zero

private theorem aur_monomial_integrable (t : G) (a b : ℕ) (k : ℝ) :
    Integrable (fun g : G => k*(chi g^a*chi (g⁻¹*t)^b)) eta :=
  aur_integrable (continuous_const.mul ((aur_chi_cont.pow a).mul ((aur_shift_cont t).pow b)))

theorem p4Q2PZ37AUR_weight_convolution (t : G) :
    (∫ g : G, u g*u (g⁻¹*t) ∂eta) = u t := by
  have h0 := aur_monomial_integrable t 4 4 (6400:ℝ)
  have h1 := aur_monomial_integrable t 4 2 (-4800:ℝ)
  have h2 := aur_monomial_integrable t 4 0 (400:ℝ)
  have h3 := aur_monomial_integrable t 2 4 (-4800:ℝ)
  have h4 := aur_monomial_integrable t 2 2 (3600:ℝ)
  have h5 := aur_monomial_integrable t 2 0 (-300:ℝ)
  have h6 := aur_monomial_integrable t 0 4 (400:ℝ)
  have h7 := aur_monomial_integrable t 0 2 (-300:ℝ)
  have h8 := aur_monomial_integrable t 0 0 (25:ℝ)
  have s1 := aur_add_integrable h0 h1
  have s2 := aur_add_integrable s1 h2
  have s3 := aur_add_integrable s2 h3
  have s4 := aur_add_integrable s3 h4
  have s5 := aur_add_integrable s4 h5
  have s6 := aur_add_integrable s5 h6
  have s7 := aur_add_integrable s6 h7
  calc
    _ = ∫ g : G, (6400:ℝ)*(chi g^4*chi (g⁻¹*t)^4)+
        (-4800:ℝ)*(chi g^4*chi (g⁻¹*t)^2)+
        (400:ℝ)*(chi g^4*chi (g⁻¹*t)^0)+
        (-4800:ℝ)*(chi g^2*chi (g⁻¹*t)^4)+
        (3600:ℝ)*(chi g^2*chi (g⁻¹*t)^2)+
        (-300:ℝ)*(chi g^2*chi (g⁻¹*t)^0)+
        (400:ℝ)*(chi g^0*chi (g⁻¹*t)^4)+
        (-300:ℝ)*(chi g^0*chi (g⁻¹*t)^2)+
        (25:ℝ)*(chi g^0*chi (g⁻¹*t)^0) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      unfold p4Q2PZ37AUR_weight
      ring
    _ = (6400:ℝ)*(∫ g : G, chi g^4*chi (g⁻¹*t)^4 ∂eta)+
        (-4800:ℝ)*(∫ g : G, chi g^4*chi (g⁻¹*t)^2 ∂eta)+
        (400:ℝ)*(∫ g : G, chi g^4*chi (g⁻¹*t)^0 ∂eta)+
        (-4800:ℝ)*(∫ g : G, chi g^2*chi (g⁻¹*t)^4 ∂eta)+
        (3600:ℝ)*(∫ g : G, chi g^2*chi (g⁻¹*t)^2 ∂eta)+
        (-300:ℝ)*(∫ g : G, chi g^2*chi (g⁻¹*t)^0 ∂eta)+
        (400:ℝ)*(∫ g : G, chi g^0*chi (g⁻¹*t)^4 ∂eta)+
        (-300:ℝ)*(∫ g : G, chi g^0*chi (g⁻¹*t)^2 ∂eta)+
        (25:ℝ)*(∫ g : G, chi g^0*chi (g⁻¹*t)^0 ∂eta) := by
      rw [integral_add s7 h8,
        integral_add s6 h7,
        integral_add s5 h6,
        integral_add s4 h5,
        integral_add s3 h4,
        integral_add s2 h3,
        integral_add s1 h2,
        integral_add h0 h1]
      simp only [integral_const_mul]
    _ = _ := by
      simp only [pow_zero,one_mul,mul_one,p4Q2PZ37AUR_chi_four_pair,
        p4Q2PZ37AUR_chi_four_two,
        p4Q2PZ37AUR_chi_four,
        p4Q2PZ37AUR_chi_two_four,
        p4Q2PZ37AUP_chi_square_pair,
        p4Q2PZ37AUP_chi_square,
        p4Q2PZ37AUR_chi_shift_four,
        p4Q2PZ37AUP_chi_shift_square]
      unfold p4Q2PZ37AUR_weight
      norm_num [integral_const]; ring

theorem p4Q2PZ37AUR_second_fourth_convolution_zero (t : G) :
    (∫ g : G, v g*u (g⁻¹*t) ∂eta) = 0 := by
  have h0 := aur_monomial_integrable t 2 4 (960:ℝ)
  have h1 := aur_monomial_integrable t 2 2 (-720:ℝ)
  have h2 := aur_monomial_integrable t 2 0 (60:ℝ)
  have h3 := aur_monomial_integrable t 0 4 (-240:ℝ)
  have h4 := aur_monomial_integrable t 0 2 (180:ℝ)
  have h5 := aur_monomial_integrable t 0 0 (-15:ℝ)
  have s1 := aur_add_integrable h0 h1
  have s2 := aur_add_integrable s1 h2
  have s3 := aur_add_integrable s2 h3
  have s4 := aur_add_integrable s3 h4
  calc
    _ = ∫ g : G, (960:ℝ)*(chi g^2*chi (g⁻¹*t)^4)+
        (-720:ℝ)*(chi g^2*chi (g⁻¹*t)^2)+
        (60:ℝ)*(chi g^2*chi (g⁻¹*t)^0)+
        (-240:ℝ)*(chi g^0*chi (g⁻¹*t)^4)+
        (180:ℝ)*(chi g^0*chi (g⁻¹*t)^2)+
        (-15:ℝ)*(chi g^0*chi (g⁻¹*t)^0) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      unfold p4Q2PZ37AUR_weight p4Q2PZ37AUP_weight
      ring
    _ = (960:ℝ)*(∫ g : G, chi g^2*chi (g⁻¹*t)^4 ∂eta)+
        (-720:ℝ)*(∫ g : G, chi g^2*chi (g⁻¹*t)^2 ∂eta)+
        (60:ℝ)*(∫ g : G, chi g^2*chi (g⁻¹*t)^0 ∂eta)+
        (-240:ℝ)*(∫ g : G, chi g^0*chi (g⁻¹*t)^4 ∂eta)+
        (180:ℝ)*(∫ g : G, chi g^0*chi (g⁻¹*t)^2 ∂eta)+
        (-15:ℝ)*(∫ g : G, chi g^0*chi (g⁻¹*t)^0 ∂eta) := by
      rw [integral_add s4 h5,
        integral_add s3 h4,
        integral_add s2 h3,
        integral_add s1 h2,
        integral_add h0 h1]
      simp only [integral_const_mul]
    _ = _ := by
      simp only [pow_zero,one_mul,mul_one,p4Q2PZ37AUR_chi_two_four,
        p4Q2PZ37AUP_chi_square_pair,
        p4Q2PZ37AUP_chi_square,
        p4Q2PZ37AUR_chi_shift_four,
        p4Q2PZ37AUP_chi_shift_square]
      norm_num [integral_const]; ring

theorem p4Q2PZ37AUR_fourth_second_convolution_zero (t : G) :
    (∫ g : G, u g*v (g⁻¹*t) ∂eta) = 0 := by
  have h0 := aur_monomial_integrable t 4 2 (960:ℝ)
  have h1 := aur_monomial_integrable t 4 0 (-240:ℝ)
  have h2 := aur_monomial_integrable t 2 2 (-720:ℝ)
  have h3 := aur_monomial_integrable t 2 0 (180:ℝ)
  have h4 := aur_monomial_integrable t 0 2 (60:ℝ)
  have h5 := aur_monomial_integrable t 0 0 (-15:ℝ)
  have s1 := aur_add_integrable h0 h1
  have s2 := aur_add_integrable s1 h2
  have s3 := aur_add_integrable s2 h3
  have s4 := aur_add_integrable s3 h4
  calc
    _ = ∫ g : G, (960:ℝ)*(chi g^4*chi (g⁻¹*t)^2)+
        (-240:ℝ)*(chi g^4*chi (g⁻¹*t)^0)+
        (-720:ℝ)*(chi g^2*chi (g⁻¹*t)^2)+
        (180:ℝ)*(chi g^2*chi (g⁻¹*t)^0)+
        (60:ℝ)*(chi g^0*chi (g⁻¹*t)^2)+
        (-15:ℝ)*(chi g^0*chi (g⁻¹*t)^0) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      unfold p4Q2PZ37AUR_weight p4Q2PZ37AUP_weight
      ring
    _ = (960:ℝ)*(∫ g : G, chi g^4*chi (g⁻¹*t)^2 ∂eta)+
        (-240:ℝ)*(∫ g : G, chi g^4*chi (g⁻¹*t)^0 ∂eta)+
        (-720:ℝ)*(∫ g : G, chi g^2*chi (g⁻¹*t)^2 ∂eta)+
        (180:ℝ)*(∫ g : G, chi g^2*chi (g⁻¹*t)^0 ∂eta)+
        (60:ℝ)*(∫ g : G, chi g^0*chi (g⁻¹*t)^2 ∂eta)+
        (-15:ℝ)*(∫ g : G, chi g^0*chi (g⁻¹*t)^0 ∂eta) := by
      rw [integral_add s4 h5,
        integral_add s3 h4,
        integral_add s2 h3,
        integral_add s1 h2,
        integral_add h0 h1]
      simp only [integral_const_mul]
    _ = _ := by
      simp only [pow_zero,one_mul,mul_one,p4Q2PZ37AUR_chi_four_two,
        p4Q2PZ37AUR_chi_four,
        p4Q2PZ37AUP_chi_square_pair,
        p4Q2PZ37AUP_chi_square,
        p4Q2PZ37AUP_chi_shift_square]
      norm_num [integral_const]; ring

theorem p4Q2PZ37AUR_first_fourth_convolution_zero (t : G) :
    (∫ g : G, w g*u (g⁻¹*t) ∂eta) = 0 := by
  apply aur_odd_integral (fun g => w g*u (g⁻¹*t))
    (p4Q2PZ37AUO_weight_cont.mul
      (p4Q2PZ37AUR_weight_cont.comp (continuous_id.inv.mul continuous_const)))
  intro g
  rw [p4Q2PZ37AUO_weight_center,p4Q2PZ37AUR_weight_shift_center]
  ring

theorem p4Q2PZ37AUR_fourth_first_convolution_zero (t : G) :
    (∫ g : G, u g*w (g⁻¹*t) ∂eta) = 0 := by
  apply aur_odd_integral (fun g => u g*w (g⁻¹*t))
    (p4Q2PZ37AUR_weight_cont.mul
      (p4Q2PZ37AUO_weight_cont.comp (continuous_id.inv.mul continuous_const)))
  intro g
  rw [p4Q2PZ37AUR_weight_center]
  unfold p4Q2PZ37AUO_weight
  rw [p4Q2PZ37AUP_relative_center]
  ring

theorem p4Q2PZ37AUR_third_fourth_convolution_zero (t : G) :
    (∫ g : G, z g*u (g⁻¹*t) ∂eta) = 0 := by
  apply aur_odd_integral (fun g => z g*u (g⁻¹*t))
    (p4Q2PZ37AUQ_weight_cont.mul
      (p4Q2PZ37AUR_weight_cont.comp (continuous_id.inv.mul continuous_const)))
  intro g
  rw [p4Q2PZ37AUQ_weight_center,p4Q2PZ37AUR_weight_shift_center]
  ring

theorem p4Q2PZ37AUR_fourth_third_convolution_zero (t : G) :
    (∫ g : G, u g*z (g⁻¹*t) ∂eta) = 0 := by
  apply aur_odd_integral (fun g => u g*z (g⁻¹*t))
    (p4Q2PZ37AUR_weight_cont.mul
      (p4Q2PZ37AUQ_weight_cont.comp (continuous_id.inv.mul continuous_const)))
  intro g
  rw [p4Q2PZ37AUR_weight_center,p4Q2PZ37AUQ_weight_shift_center]
  ring

def p4Q2PZ37AUR_channel (n : ℕ) : AURMat n n := Avg n u
local notation "L" => p4Q2PZ37AUR_channel

theorem p4Q2PZ37AUR_channel_inter (n : ℕ) : IT n n (L n) :=
  p4Q2PZ37AUO_average_inter n u p4Q2PZ37AUR_weight_cont p4Q2PZ37AUR_weight_cyclic
theorem p4Q2PZ37AUR_channel_natural (m n : ℕ) (A : AURMat m n)
    (hA : IT m n A) : A*L n = L m*A :=
  p4Q2PZ37AUO_average_natural m n A hA u p4Q2PZ37AUR_weight_cont
theorem p4Q2PZ37AUR_channel_symmetric (n : ℕ) : (L n).transpose = L n :=
  p4Q2PZ37AUO_average_transpose n u p4Q2PZ37AUR_weight_cont p4Q2PZ37AUR_weight_inv
theorem p4Q2PZ37AUR_channel_idempotent (n : ℕ) : L n*L n = L n :=
  p4Q2PZ37AUO_average_convolution n u u u p4Q2PZ37AUR_weight_cont
    p4Q2PZ37AUR_weight_cont p4Q2PZ37AUR_weight_convolution
theorem p4Q2PZ37AUR_project_channel_zero (n : ℕ) : P n*L n = 0 := by
  calc
    _ = Avg n (fun _ => 1)*Avg n u := by rw [p4Q2PZ37AUO_average_one]; rfl
    _ = Avg n (fun _ => 0) :=
      p4Q2PZ37AUO_average_convolution n (fun _ => 1) u (fun _ => 0)
        continuous_const p4Q2PZ37AUR_weight_cont (fun t => by
          simpa only [one_mul] using p4Q2PZ37AUR_weight_shift_mean_zero t)
    _ = _ := p4Q2PZ37AUP_average_zero n
theorem p4Q2PZ37AUR_channel_project_zero (n : ℕ) : L n*P n = 0 := by
  calc
    _ = Avg n u*Avg n (fun _ => 1) := by rw [p4Q2PZ37AUO_average_one]; rfl
    _ = Avg n (fun _ => 0) :=
      p4Q2PZ37AUO_average_convolution n u (fun _ => 1) (fun _ => 0)
        p4Q2PZ37AUR_weight_cont continuous_const (fun _ => by
          simpa only [mul_one] using p4Q2PZ37AUR_weight_mean_zero)
    _ = _ := p4Q2PZ37AUP_average_zero n

theorem p4Q2PZ37AUR_first_fourth_zero (n : ℕ) : Q n*L n = 0 := by
  change Avg n w*Avg n u = 0
  rw [p4Q2PZ37AUO_average_convolution n w u (fun _ => 0)
    p4Q2PZ37AUO_weight_cont p4Q2PZ37AUR_weight_cont p4Q2PZ37AUR_first_fourth_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUR_fourth_first_zero (n : ℕ) : L n*Q n = 0 := by
  change Avg n u*Avg n w = 0
  rw [p4Q2PZ37AUO_average_convolution n u w (fun _ => 0)
    p4Q2PZ37AUR_weight_cont p4Q2PZ37AUO_weight_cont p4Q2PZ37AUR_fourth_first_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUR_second_fourth_zero (n : ℕ) : S n*L n = 0 := by
  change Avg n v*Avg n u = 0
  rw [p4Q2PZ37AUO_average_convolution n v u (fun _ => 0)
    p4Q2PZ37AUP_weight_cont p4Q2PZ37AUR_weight_cont p4Q2PZ37AUR_second_fourth_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUR_fourth_second_zero (n : ℕ) : L n*S n = 0 := by
  change Avg n u*Avg n v = 0
  rw [p4Q2PZ37AUO_average_convolution n u v (fun _ => 0)
    p4Q2PZ37AUR_weight_cont p4Q2PZ37AUP_weight_cont p4Q2PZ37AUR_fourth_second_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUR_third_fourth_zero (n : ℕ) : J n*L n = 0 := by
  change Avg n z*Avg n u = 0
  rw [p4Q2PZ37AUO_average_convolution n z u (fun _ => 0)
    p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUR_weight_cont p4Q2PZ37AUR_third_fourth_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUR_fourth_third_zero (n : ℕ) : L n*J n = 0 := by
  change Avg n u*Avg n z = 0
  rw [p4Q2PZ37AUO_average_convolution n u z (fun _ => 0)
    p4Q2PZ37AUR_weight_cont p4Q2PZ37AUQ_weight_cont p4Q2PZ37AUR_fourth_third_convolution_zero,
    p4Q2PZ37AUP_average_zero]

theorem p4Q2PZ37AUR_channel_odd_zero (n : ℕ) (hn : Odd n) : L n = 0 := by
  ext i j
  change (∫ g : G, u g*R n g i j ∂eta) = 0
  apply aur_odd_integral (fun g => u g*R n g i j)
    (p4Q2PZ37AUR_weight_cont.mul (p4Q2PZ37AUJ_tensor_cont n i j))
  intro g
  rw [p4Q2PZ37AUR_weight_center,p4Q2PZ37AUJ_tensor_center,hn.neg_one_pow]
  ring
theorem p4Q2PZ37AUR_channel_residual (n : ℕ) :
    p4Q2PZ37AUM_residual n n (L n) = L n := by
  rw [p4Q2PZ37AUM_residual,
    p4Q2PZ37AUM_lift_invariant_right n n (L n) (p4Q2PZ37AUR_channel_inter n),
    p4Q2PZ37AUR_channel_project_zero,sub_zero]

private theorem aur_trace_cont (n : ℕ) : Continuous (fun g : G => Matrix.trace (R n g)) := by
  simp_rw [p4Q2PZ37AUJ_tensor_trace]
  exact (continuous_const.mul aur_chi_cont).pow n
theorem p4Q2PZ37AUR_channel_trace (n : ℕ) :
    (L n).trace = (5/16:ℝ)*(P (n+4)).trace-(15/4:ℝ)*(P (n+2)).trace+5*(P n).trace := by
  change Matrix.trace (Avg n u) = _
  rw [p4Q2PZ37AUP_average_trace n u p4Q2PZ37AUR_weight_cont]
  calc
    _ = ∫ g : G, (5/16:ℝ)*(R (n+4) g).trace-
        (15/4:ℝ)*(R (n+2) g).trace+5*(R n g).trace ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      simp only [p4Q2PZ37AUJ_tensor_trace,p4Q2PZ37AUR_weight,pow_add]
      ring
    _ = _ := by
      have hf : Integrable (fun g : G => (5/16:ℝ)*(R (n+4) g).trace) eta :=
        aur_integrable (continuous_const.mul (aur_trace_cont (n+4)))
      have hh : Integrable (fun g : G => (15/4:ℝ)*(R (n+2) g).trace) eta :=
        aur_integrable (continuous_const.mul (aur_trace_cont (n+2)))
      have hk : Integrable (fun g : G => (5:ℝ)*(R n g).trace) eta :=
        aur_integrable (continuous_const.mul (aur_trace_cont n))
      rw [integral_add (aur_sub_integrable hf hh) hk,integral_sub hf hh,
        integral_const_mul,integral_const_mul,integral_const_mul,
        ← p4Q2PZ37AUJ_project_trace,← p4Q2PZ37AUJ_project_trace,← p4Q2PZ37AUJ_project_trace]

theorem p4Q2PZ37AUR_even_trace (m : ℕ) :
    (L (2*m)).trace = (5:ℝ)*4^m*((catalan (m+2):ℝ)-3*(catalan (m+1):ℝ)+(catalan m:ℝ)) := by
  have h4 : (P (2*m+4)).trace = (P (2*(m+2))).trace :=
    congrArg (fun k : ℕ => Matrix.trace (P k)) (by omega)
  have h2 : (P (2*m+2)).trace = (P (2*(m+1))).trace :=
    congrArg (fun k : ℕ => Matrix.trace (P k)) (by omega)
  rw [p4Q2PZ37AUR_channel_trace,h4,h2,p4Q2PZ37AUK_even_trace_catalan,
    p4Q2PZ37AUK_even_trace_catalan,p4Q2PZ37AUK_even_trace_catalan]
  push_cast
  simp only [pow_add]
  ring

def p4Q2PZ37AUR_linear (n : ℕ) : (Word n → ℝ) →ₗ[ℝ] (Word n → ℝ) :=
  Matrix.toLin' (L n)
local notation "T" => p4Q2PZ37AUR_linear
def p4Q2PZ37AUR_range (n : ℕ) : Submodule ℝ (Word n → ℝ) :=
  LinearMap.range (T n)
local notation "Ch" => p4Q2PZ37AUR_range
theorem p4Q2PZ37AUR_isProj (n : ℕ) : LinearMap.IsProj (Ch n) (T n) where
  map_mem := fun x => ⟨x,rfl⟩
  map_id := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    change (L n).mulVec y = x at hy
    change (L n).mulVec x = x
    rw [← hy,Matrix.mulVec_mulVec,p4Q2PZ37AUR_channel_idempotent]
theorem p4Q2PZ37AUR_trace_rank (n : ℕ) :
    (L n).trace = ((L n).rank : ℝ) := by
  calc
    _ = LinearMap.trace ℝ (Word n → ℝ) (T n) :=
      (Matrix.trace_toLin'_eq (L n)).symm
    _ = (Module.finrank ℝ (Ch n) : ℝ) := (p4Q2PZ37AUR_isProj n).trace
    _ = _ := rfl

theorem p4Q2PZ37AUR_even_rank_balance (m : ℕ) :
    (L (2*m)).rank+15*4^m*catalan (m+1) =
      5*4^m*catalan (m+2)+5*4^m*catalan m := by
  have h := p4Q2PZ37AUR_even_trace m
  rw [p4Q2PZ37AUR_trace_rank] at h
  have he : ((L (2*m)).rank : ℝ)+15*4^m*(catalan (m+1):ℝ) =
      5*4^m*(catalan (m+2):ℝ)+5*4^m*(catalan m:ℝ) := by rw [h]; ring
  exact_mod_cast he

def p4Q2PZ37AUR_remainder (n : ℕ) : AURMat n n := 1-(P n+S n+L n)
local notation "K" => p4Q2PZ37AUR_remainder
theorem p4Q2PZ37AUR_sum_idempotent (n : ℕ) :
    (P n+S n+L n)*(P n+S n+L n) = P n+S n+L n := by
  simp only [Matrix.add_mul,Matrix.mul_add,p4Q2PZ37AUJ_project_idempotent,
    p4Q2PZ37AUP_channel_idempotent,p4Q2PZ37AUR_channel_idempotent,
    p4Q2PZ37AUP_project_channel_zero,p4Q2PZ37AUP_channel_project_zero,
    p4Q2PZ37AUR_project_channel_zero,p4Q2PZ37AUR_channel_project_zero,
    p4Q2PZ37AUR_second_fourth_zero,p4Q2PZ37AUR_fourth_second_zero,add_zero,zero_add]
theorem p4Q2PZ37AUR_remainder_idempotent (n : ℕ) : K n*K n = K n := by
  unfold p4Q2PZ37AUR_remainder
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
    p4Q2PZ37AUR_sum_idempotent,sub_self,sub_zero]
theorem p4Q2PZ37AUR_remainder_symmetric (n : ℕ) : (K n).transpose = K n := by
  unfold p4Q2PZ37AUR_remainder
  rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_add,Matrix.transpose_add,
    p4Q2PZ37AUJ_project_symmetric,p4Q2PZ37AUP_channel_symmetric,p4Q2PZ37AUR_channel_symmetric]
theorem p4Q2PZ37AUR_remainder_trace (n : ℕ) :
    (K n).trace = (4:ℝ)^n-(P n).trace-(S n).trace-(L n).trace := by
  unfold p4Q2PZ37AUR_remainder
  rw [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_add,Matrix.trace_one,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  ring
theorem p4Q2PZ37AUR_four_trace : (L 4).trace = 80 := by
  have hc4 : catalan 4 = 14 := by
    rw [catalan_eq_centralBinom_div]
    norm_num [Nat.centralBinom,Nat.choose]
  have h := p4Q2PZ37AUR_even_trace 2
  change (L 4).trace = (5:ℝ)*4^2*((catalan 4:ℝ)-3*(catalan 3:ℝ)+(catalan 2:ℝ)) at h
  norm_num [hc4,catalan_three,catalan_two] at h
  exact h
theorem p4Q2PZ37AUR_four_complete : P 4+S 4+L 4 = 1 := by
  have hp := p4Q2PZ37AUK_even_trace_catalan 2
  change (P 4).trace = ((4^2*catalan 2:ℕ):ℝ) at hp
  have hs := p4Q2PZ37AUP_even_trace 2
  change (S 4).trace = (3:ℝ)*4^2*((catalan 3:ℝ)-(catalan 2:ℝ)) at hs
  have ht : (K 4).trace = 0 := by
    rw [p4Q2PZ37AUR_remainder_trace,hp,hs,p4Q2PZ37AUR_four_trace]
    norm_num [catalan_two,catalan_three]
  have he : Matrix.trace ((K 4).transpose*K 4) = 0 := by
    rw [p4Q2PZ37AUR_remainder_symmetric,p4Q2PZ37AUR_remainder_idempotent,ht]
  have hz := p4Q2PZ37AUP_energy_zero 4 (K 4) he
  change (1:AURMat 4 4)-(P 4+S 4+L 4) = 0 at hz
  exact (sub_eq_zero.mp hz).symm

theorem p4Q2PZ37AUR_four_rank : (L 4).rank = 80 := by
  have h := p4Q2PZ37AUR_four_trace
  rw [p4Q2PZ37AUR_trace_rank] at h
  exact_mod_cast h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_product_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_eight_cross_counts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_eight_cross_polynomial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_chi_four_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_chi_four_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_chi_two_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_chi_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_chi_shift_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_weight_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_weight_cyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_weight_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_weight_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_weight_shift_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_weight_mean_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_weight_shift_mean_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_weight_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_second_fourth_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_fourth_second_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_first_fourth_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_fourth_first_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_third_fourth_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_fourth_third_convolution_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_channel_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_channel_natural
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_channel_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_channel_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_project_channel_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_channel_project_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_first_fourth_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_fourth_first_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_second_fourth_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_fourth_second_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_third_fourth_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_fourth_third_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_channel_odd_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_channel_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_channel_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_even_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_isProj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_trace_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_even_rank_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_sum_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_remainder_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_remainder_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_remainder_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_four_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_four_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUR_four_rank
