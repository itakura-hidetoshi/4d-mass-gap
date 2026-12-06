import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalBoundaryReconstructionResidualCompositionV5_PZ37AUN
import MGAP4D.MathlibAnalytic.NormalizedCompactHaarInversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! AUO R2A: the actual fundamental character weighted Haar projector
on the original real tensor words. The convolution law is derived from
the existing genuine one-link character contraction. Exact naturality,
symmetry, idempotence, orthogonality to the invariant projector and the
rank are proved for this channel. Full irreducible completeness and
a lattice transfer-spectrum estimate remain separate obligations. -/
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
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "Center" => p4Q2PZ35D4_centralMinusOne
private abbrev AUOMat (m n : ℕ) := Matrix (Word m) (Word n) ℝ

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private theorem auo_integrable {f : G → ℝ} (hf : Continuous f) :
    Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- General character-weighted integral on the same tensor representation. -/
def p4Q2PZ37AUO_average (n : ℕ) (f : G → ℝ) : AUOMat n n :=
  fun i j => ∫ g : G, f g * R n g i j ∂eta
local notation "Avg" => p4Q2PZ37AUO_average

theorem p4Q2PZ37AUO_average_one (n : ℕ) : Avg n (fun _ => 1) = P n := by
  ext i j
  change (∫ g : G, (1:ℝ)*R n g i j ∂eta) = ∫ g : G, R n g i j ∂eta
  simp only [one_mul]

theorem p4Q2PZ37AUO_average_left_mul (m n : ℕ) (A : AUOMat m n)
    (f : G → ℝ) (hf : Continuous f) :
    A*Avg n f = (fun i j => ∫ g : G, f g*(A*R n g) i j ∂eta) := by
  ext i j
  change (∑ k : Word n, A i k*(∫ g : G, f g*R n g k j ∂eta)) = _
  calc
    _ = ∑ k : Word n, ∫ g : G, A i k*(f g*R n g k j) ∂eta := by
      simp_rw [integral_const_mul]
    _ = ∫ g : G, ∑ k : Word n, A i k*(f g*R n g k j) ∂eta :=
      (integral_finset_sum _ (fun k _ => auo_integrable
        (continuous_const.mul (hf.mul (p4Q2PZ37AUJ_tensor_cont n k j))))).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (∑ k : Word n, A i k*(f g*R n g k j)) = f g*(A*R n g) i j
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem p4Q2PZ37AUO_average_right_mul (m n : ℕ) (A : AUOMat m n)
    (f : G → ℝ) (hf : Continuous f) :
    Avg m f*A = (fun i j => ∫ g : G, f g*(R m g*A) i j ∂eta) := by
  ext i j
  change (∑ k : Word m, (∫ g : G, f g*R m g i k ∂eta)*A k j) = _
  calc
    _ = ∑ k : Word m, ∫ g : G, (f g*R m g i k)*A k j ∂eta := by
      simp_rw [integral_mul_const]
    _ = ∫ g : G, ∑ k : Word m, (f g*R m g i k)*A k j ∂eta :=
      (integral_finset_sum _ (fun k _ => auo_integrable
        ((hf.mul (p4Q2PZ37AUJ_tensor_cont m i k)).mul continuous_const))).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (∑ k : Word m, (f g*R m g i k)*A k j) = f g*(R m g*A) i j
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem p4Q2PZ37AUO_average_natural (m n : ℕ) (A : AUOMat m n)
    (hA : IT m n A) (f : G → ℝ) (hf : Continuous f) :
    A*Avg n f = Avg m f*A := by
  rw [p4Q2PZ37AUO_average_left_mul m n A f hf,
    p4Q2PZ37AUO_average_right_mul m n A f hf]
  ext i j
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change f g*(A*R n g) i j = f g*(R m g*A) i j
  rw [hA g]

theorem p4Q2PZ37AUO_average_left_translate (n : ℕ) (b : G)
    (f : G → ℝ) (hf : Continuous f) :
    R n b*Avg n f = Avg n (fun h => f (b⁻¹*h)) := by
  rw [p4Q2PZ37AUO_average_left_mul n n (R n b) f hf]
  ext i j
  change (∫ g : G, f g*(R n b*R n g) i j ∂eta) =
    ∫ h : G, f (b⁻¹*h)*R n h i j ∂eta
  let F : G → ℝ := fun h => f (b⁻¹*h)*R n h i j
  have hF : Continuous F :=
    (hf.comp (continuous_const.mul continuous_id)).mul (p4Q2PZ37AUJ_tensor_cont n i j)
  calc
    _ = ∫ g : G, F (b*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change f g*(R n b*R n g) i j = f (b⁻¹*(b*g))*R n (b*g) i j
      rw [inv_mul_cancel_left,p4Q2PZ37AUJ_tensor_mul]
    _ = _ := p4Q2PZ37AUJ_left_integral F hF b

theorem p4Q2PZ37AUO_average_right_translate (n : ℕ) (b : G)
    (f : G → ℝ) (hf : Continuous f) :
    Avg n f*R n b = Avg n (fun h => f (h*b⁻¹)) := by
  rw [p4Q2PZ37AUO_average_right_mul n n (R n b) f hf]
  ext i j
  change (∫ g : G, f g*(R n g*R n b) i j ∂eta) =
    ∫ h : G, f (h*b⁻¹)*R n h i j ∂eta
  let F : G → ℝ := fun h => f (h*b⁻¹)*R n h i j
  have hF : Continuous F :=
    (hf.comp (continuous_id.mul continuous_const)).mul (p4Q2PZ37AUJ_tensor_cont n i j)
  calc
    _ = ∫ g : G, F (g*b) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change f g*(R n g*R n b) i j = f ((g*b)*b⁻¹)*R n (g*b) i j
      rw [mul_inv_cancel_right,p4Q2PZ37AUJ_tensor_mul]
    _ = _ := p4Q2PZ35D5_originalSU2Haar_integral_right_translate F hF b

theorem p4Q2PZ37AUO_average_inter (n : ℕ) (f : G → ℝ) (hf : Continuous f)
    (hc : ∀ a b : G, f (a*b) = f (b*a)) : IT n n (Avg n f) := by
  intro b
  rw [p4Q2PZ37AUO_average_right_translate n b f hf,
    p4Q2PZ37AUO_average_left_translate n b f hf]
  exact congrArg (Avg n) (funext (fun g => hc g b⁻¹))

theorem p4Q2PZ37AUO_average_transpose (n : ℕ) (f : G → ℝ)
    (hf : Continuous f) (hi : ∀ g : G, f g⁻¹ = f g) :
    (Avg n f).transpose = Avg n f := by
  ext i j
  change (∫ g : G, f g*R n g j i ∂eta) = ∫ g : G, f g*R n g i j ∂eta
  let F : G → ℝ := fun g => f g*R n g i j
  have hp := normalizedCompactHaar_measurePreserving_inv G
  have hF : Continuous F := hf.mul (p4Q2PZ37AUJ_tensor_cont n i j)
  calc
    _ = ∫ g : G, F g⁻¹ ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change f g*R n g j i = f g⁻¹*R n g⁻¹ i j
      rw [hi,p4Q2PZ37AUJ_tensor_inv_transpose]
      rfl
    _ = ∫ g : G, F g ∂Measure.map Inv.inv eta :=
      (integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hF.measurable.aestronglyMeasurable)).symm
    _ = _ := by rw [hp.map_eq]

/-- Multiplication of averaged operators is genuine Haar convolution. -/
theorem p4Q2PZ37AUO_average_convolution (n : ℕ) (f h c : G → ℝ)
    (hf : Continuous f) (hh : Continuous h)
    (hc : ∀ t : G, (∫ g : G, f g*h (g⁻¹*t) ∂eta) = c t) :
    Avg n f*Avg n h = Avg n c := by
  ext i j
  have hprod := p4Q2PZ37AUO_average_right_mul n n (Avg n h) f hf
  have hcont : Continuous (fun z : G × G =>
      f z.1*(h (z.1⁻¹*z.2)*R n z.2 i j)) :=
    (hf.comp continuous_fst).mul
      ((hh.comp (continuous_fst.inv.mul continuous_snd)).mul
        ((p4Q2PZ37AUJ_tensor_cont n i j).comp continuous_snd))
  have hInt : Integrable (fun z : G × G =>
      f z.1*(h (z.1⁻¹*z.2)*R n z.2 i j)) (Measure.prod eta eta) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ g : G, f g*(R n g*Avg n h) i j ∂eta :=
      congrArg (fun A : AUOMat n n => A i j) hprod
    _ = ∫ g : G, f g*(∫ t : G, h (g⁻¹*t)*R n t i j ∂eta) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change f g*(R n g*Avg n h) i j = f g*(∫ t : G, h (g⁻¹*t)*R n t i j ∂eta)
      rw [p4Q2PZ37AUO_average_left_translate n g h hh]
      rfl
    _ = ∫ g : G, ∫ t : G, f g*(h (g⁻¹*t)*R n t i j) ∂eta ∂eta := by
      simp_rw [integral_const_mul]
    _ = ∫ t : G, ∫ g : G, f g*(h (g⁻¹*t)*R n t i j) ∂eta ∂eta :=
      integral_integral_swap hInt
    _ = ∫ t : G, c t*R n t i j ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro t
      simp_rw [← mul_assoc,integral_mul_const,hc]
    _ = _ := rfl

/-- The original Wilson character is half the complex fundamental trace;
the coefficient four is the convolution idempotent normalization. -/
def p4Q2PZ37AUO_weight (g : G) : ℝ := 4*chi g
local notation "w" => p4Q2PZ37AUO_weight

theorem p4Q2PZ37AUO_weight_cont : Continuous w :=
  continuous_const.mul (continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2))

theorem p4Q2PZ37AUO_weight_cyclic (a b : G) : w (a*b) = w (b*a) := by
  unfold p4Q2PZ37AUO_weight
  rw [p4Q2PZ35D5_originalCharacter_mul_comm]

theorem p4Q2PZ37AUO_weight_inv (g : G) : w g⁻¹ = w g := by
  unfold p4Q2PZ37AUO_weight
  rw [p4Q2PZ35D5_originalCharacter_inv]

theorem p4Q2PZ37AUO_weight_center (g : G) : w (Center*g) = -w g := by
  unfold p4Q2PZ37AUO_weight
  rw [p4Q2PZ35D4_originalCharacter_centralFlip]
  ring

theorem p4Q2PZ37AUO_weight_mean_zero : (∫ g : G, w g ∂eta) = 0 := by
  unfold p4Q2PZ37AUO_weight
  rw [integral_const_mul,p4Q2PZ35D4_originalOneLinkHaar_characterZero,mul_zero]

theorem p4Q2PZ37AUO_weight_convolution (t : G) :
    (∫ g : G, w g*w (g⁻¹*t) ∂eta) = w t := by
  calc
    _ = ∫ g : G, (16:ℝ)*(chi g*chi (g⁻¹*t)) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      unfold p4Q2PZ37AUO_weight
      ring
    _ = _ := by
      rw [integral_const_mul,p4Q2PZ35D4_originalOneLinkHaar_characterQuarter]
      unfold p4Q2PZ37AUO_weight
      ring

def p4Q2PZ37AUO_channel (n : ℕ) : AUOMat n n := Avg n w
local notation "Q" => p4Q2PZ37AUO_channel

theorem p4Q2PZ37AUO_channel_inter (n : ℕ) : IT n n (Q n) :=
  p4Q2PZ37AUO_average_inter n w p4Q2PZ37AUO_weight_cont p4Q2PZ37AUO_weight_cyclic

theorem p4Q2PZ37AUO_channel_natural (m n : ℕ) (A : AUOMat m n)
    (hA : IT m n A) : A*Q n = Q m*A :=
  p4Q2PZ37AUO_average_natural m n A hA w p4Q2PZ37AUO_weight_cont

theorem p4Q2PZ37AUO_channel_symmetric (n : ℕ) : (Q n).transpose = Q n :=
  p4Q2PZ37AUO_average_transpose n w p4Q2PZ37AUO_weight_cont p4Q2PZ37AUO_weight_inv

theorem p4Q2PZ37AUO_channel_idempotent (n : ℕ) : Q n*Q n = Q n :=
  p4Q2PZ37AUO_average_convolution n w w w p4Q2PZ37AUO_weight_cont
    p4Q2PZ37AUO_weight_cont p4Q2PZ37AUO_weight_convolution

theorem p4Q2PZ37AUO_channel_project_zero (n : ℕ) : Q n*P n = 0 := by
  unfold p4Q2PZ37AUO_channel
  rw [p4Q2PZ37AUO_average_right_mul n n (P n) w p4Q2PZ37AUO_weight_cont]
  ext i j
  change (∫ g : G, w g*(R n g*P n) i j ∂eta) = 0
  simp_rw [p4Q2PZ37AUJ_project_left,integral_mul_const,
    p4Q2PZ37AUO_weight_mean_zero,zero_mul]

theorem p4Q2PZ37AUO_project_channel_zero (n : ℕ) : P n*Q n = 0 := by
  rw [← p4Q2PZ37AUM_project_natural n n (Q n) (p4Q2PZ37AUO_channel_inter n),
    p4Q2PZ37AUO_channel_project_zero]

theorem p4Q2PZ37AUO_channel_residual (n : ℕ) :
    p4Q2PZ37AUM_residual n n (Q n) = Q n := by
  rw [p4Q2PZ37AUM_residual,
    p4Q2PZ37AUM_lift_invariant_right n n (Q n) (p4Q2PZ37AUO_channel_inter n),
    p4Q2PZ37AUO_channel_project_zero,sub_zero]

theorem p4Q2PZ37AUO_channel_even_zero (n : ℕ) (hn : Even n) : Q n = 0 := by
  ext i j
  change (∫ g : G, w g*R n g i j ∂eta) = 0
  have h := p4Q2PZ37AUJ_left_integral (fun g => w g*R n g i j)
    (p4Q2PZ37AUO_weight_cont.mul (p4Q2PZ37AUJ_tensor_cont n i j)) Center
  have hf (g : G) : w (Center*g)*R n (Center*g) i j = -(w g*R n g i j) := by
    rw [p4Q2PZ37AUO_weight_center,p4Q2PZ37AUJ_tensor_center,hn.neg_one_pow,one_mul]
    ring
  simp_rw [hf,integral_neg] at h
  linarith only [h]

theorem p4Q2PZ37AUO_channel_trace (n : ℕ) :
    Matrix.trace (Q n) = Matrix.trace (P (n+1)) := by
  calc
    _ = ∫ g : G, ∑ i : Word n, w g*R n g i i ∂eta := by
      change (∑ i : Word n, ∫ g : G, w g*R n g i i ∂eta) = _
      exact (integral_finset_sum _ (fun i _ => auo_integrable
        (p4Q2PZ37AUO_weight_cont.mul (p4Q2PZ37AUJ_tensor_cont n i i)))).symm
    _ = ∫ g : G, Matrix.trace (R (n+1) g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (∑ i : Word n, w g*R n g i i) = Matrix.trace (R (n+1) g)
      rw [← Finset.mul_sum]
      change w g*Matrix.trace (R n g) = Matrix.trace (R (n+1) g)
      rw [p4Q2PZ37AUJ_tensor_trace,p4Q2PZ37AUJ_tensor_trace,p4Q2PZ37AUO_weight,pow_succ]
      ring
    _ = _ := (p4Q2PZ37AUJ_project_trace (n+1)).symm

theorem p4Q2PZ37AUO_channel_odd_trace (m : ℕ) :
    Matrix.trace (Q (2*m+1)) = (4^(m+1)*catalan (m+1) : ℕ) := by
  calc
    _ = Matrix.trace (P (2*m+1+1)) := p4Q2PZ37AUO_channel_trace (2*m+1)
    _ = Matrix.trace (P (2*(m+1))) :=
      congrArg (fun k : ℕ => Matrix.trace (P k)) (by omega)
    _ = _ := p4Q2PZ37AUK_even_trace_catalan (m+1)

def p4Q2PZ37AUO_linear (n : ℕ) : (Word n → ℝ) →ₗ[ℝ] (Word n → ℝ) :=
  Matrix.toLin' (Q n)
local notation "T" => p4Q2PZ37AUO_linear

def p4Q2PZ37AUO_range (n : ℕ) : Submodule ℝ (Word n → ℝ) :=
  LinearMap.range (T n)
local notation "Ch" => p4Q2PZ37AUO_range

theorem p4Q2PZ37AUO_isProj (n : ℕ) : LinearMap.IsProj (Ch n) (T n) where
  map_mem := fun x => ⟨x,rfl⟩
  map_id := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    change (Q n).mulVec y = x at hy
    change (Q n).mulVec x = x
    rw [← hy,Matrix.mulVec_mulVec,p4Q2PZ37AUO_channel_idempotent]

theorem p4Q2PZ37AUO_trace_rank (n : ℕ) :
    (Q n).trace = ((Q n).rank : ℝ) := by
  calc
    _ = LinearMap.trace ℝ (Word n → ℝ) (T n) :=
      (Matrix.trace_toLin'_eq (Q n)).symm
    _ = (Module.finrank ℝ (Ch n) : ℝ) := (p4Q2PZ37AUO_isProj n).trace
    _ = _ := rfl

theorem p4Q2PZ37AUO_odd_rank (m : ℕ) :
    (Q (2*m+1)).rank = 4^(m+1)*catalan (m+1) := by
  have h := p4Q2PZ37AUO_channel_odd_trace m
  rw [p4Q2PZ37AUO_trace_rank] at h
  exact_mod_cast h

theorem p4Q2PZ37AUO_three_trace : (Q 3).trace = 32 := by
  have h := p4Q2PZ37AUO_channel_odd_trace 1
  change (Q 3).trace = ((4^2*catalan 2 : ℕ) : ℝ) at h
  rw [catalan_two] at h
  norm_num at h
  exact h

theorem p4Q2PZ37AUO_three_nonzero : Q 3 ≠ 0 := by
  intro h
  have he : (Q 3).trace = 0 := by rw [h,Matrix.trace_zero]
  rw [p4Q2PZ37AUO_three_trace] at he
  norm_num at he

theorem p4Q2PZ37AUO_three_not_one : Q 3 ≠ 1 := by
  intro h
  have he : (Q 3).trace = (Fintype.card (Word 3) : ℝ) := by
    rw [h,Matrix.trace_one]
  rw [p4Q2PZ37AUO_three_trace,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at he
  norm_num at he

/-- The odd degree-three residual contains a proper nonzero channel. -/
theorem p4Q2PZ37AUO_three_proper_residual :
    P 3 = 0 ∧ Q 3 ≠ 0 ∧ Q 3 ≠ 1 ∧
      p4Q2PZ37AUM_residual 3 3 (Q 3) = Q 3 :=
  ⟨p4Q2PZ37AUJ_project_odd 3 (by decide),
    p4Q2PZ37AUO_three_nonzero,p4Q2PZ37AUO_three_not_one,
    p4Q2PZ37AUO_channel_residual 3⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average_left_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average_right_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average_natural
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average_left_translate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average_right_translate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_average_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_weight_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_weight_cyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_weight_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_weight_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_weight_mean_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_weight_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel_natural
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel_project_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_project_channel_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel_even_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_channel_odd_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_isProj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_trace_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_odd_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_three_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_three_nonzero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_three_not_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUO_three_proper_residual
