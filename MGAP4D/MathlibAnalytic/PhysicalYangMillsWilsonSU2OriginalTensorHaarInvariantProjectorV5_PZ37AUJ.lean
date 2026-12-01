import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGeneralEvenNetworkContractionV5_PZ37AUI
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! AUJ R3A: the actual ADX left orthogonal SU(2) action in real-four
coordinates, and its finite tensor-power matrices. The entries are
actual relative characters, hence AUH computes their Haar averages.
Derive the invariant projector by integration, not by assuming a
projection or identifying unrelated tensor carriers. The word-indexed
matrices are the explicit coordinate tensor-power representation;
irreducible decomposition, rank/trace identification and network
intertwiner completeness remain separate tasks. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "L" => p4Q2PZ37ADX_originalAmbientLinearIsometry
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "ip" => inner ℝ
local notation "eta" => normalizedCompactHaar G
local notation "Center" => p4Q2PZ35D4_centralMinusOne
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

local notation "Axis" => p4Q2PZ37AFQ_axisVector

def p4Q2PZ37AUJ_basisGroup (i : Fin 4) : G :=
  p4Q2PZ37ADS_originalSphereToSU2 (p4Q2PZ37AFQ_axisSphere i false)
local notation "B" => p4Q2PZ37AUJ_basisGroup

theorem p4Q2PZ37AUJ_basis_coords (i : Fin 4) : V (B i) = Axis i false :=
  congrArg Subtype.val (p4Q2PZ37ADS_sphere_roundtrip (p4Q2PZ37AFQ_axisSphere i false))

def p4Q2PZ37AUJ_coeff (g : G) (i j : Fin 4) : ℝ :=
  ip (Axis i false) (V (g*B j))
local notation "M" => p4Q2PZ37AUJ_coeff

theorem p4Q2PZ37AUJ_coeff_ambient (g : G) (i j : Fin 4) :
    M g i j = ip (Axis i false) (L g (Axis j false)) := by
  rw [p4Q2PZ37AUJ_coeff,← p4Q2PZ37AUJ_basis_coords j,
    p4Q2PZ37ADX_ambient_mul_coordinates]

theorem p4Q2PZ37AUJ_coeff_col (g : G) (i j : Fin 4) :
    M g i j = V (g*B j) i := by
  unfold p4Q2PZ37AUJ_coeff
  rw [real_inner_comm (V (g*B j)) (Axis i false)]
  simpa using p4Q2PZ37AFQ_inner_axis (V (g*B j)) i false

theorem p4Q2PZ37AUJ_coeff_row (g : G) (i j : Fin 4) :
    M g i j = ((L g).symm (Axis i false)) j := by
  have h := (L g).inner_map_map ((L g).symm (Axis i false)) (Axis j false)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  calc
    _ = ip (Axis i false) (L g (Axis j false)) :=
      p4Q2PZ37AUJ_coeff_ambient g i j
    _ = ip ((L g).symm (Axis i false)) (Axis j false) := h
    _ = _ := by simpa using
      p4Q2PZ37AFQ_inner_axis ((L g).symm (Axis i false)) j false

theorem p4Q2PZ37AUJ_coeff_char (g : G) (i j : Fin 4) :
    M g i j = chi ((B i)⁻¹*(g*B j)) := by
  rw [p4Q2PZ37AUJ_coeff,← p4Q2PZ37AUJ_basis_coords i,
    p4Q2PZ37ATU_relative_inner]

def p4Q2PZ37AUJ_probe (i j : Fin 4) : E4 := V (B i*(B j)⁻¹)
local notation "Probe" => p4Q2PZ37AUJ_probe

theorem p4Q2PZ37AUJ_coeff_probe (g : G) (i j : Fin 4) :
    M g i j = ip (Probe i j) (V g) := by
  calc
    _ = chi ((B i)⁻¹*(g*B j)) := p4Q2PZ37AUJ_coeff_char g i j
    _ = chi (((B i)⁻¹*g)*B j) := by rw [mul_assoc]
    _ = chi (B j*((B i)⁻¹*g)) := p4Q2PZ37ATR_chi_cyclic _ _
    _ = _ := by
      rw [p4Q2PZ37AUJ_probe,← p4Q2PZ37ATU_relative_inner]
      congr 1
      group

theorem p4Q2PZ37AUJ_coeff_one (i j : Fin 4) :
    M 1 i j = if i = j then 1 else 0 := by
  rw [p4Q2PZ37AUJ_coeff,one_mul,p4Q2PZ37AUJ_basis_coords]
  simpa [p4Q2PZ37AFQ_axisVector,eq_comm] using
    p4Q2PZ37AFQ_inner_axis (Axis i false) j false

theorem p4Q2PZ37AUJ_coeff_mul (g h : G) (i j : Fin 4) :
    M (g*h) i j = ∑ k : Fin 4, M g i k * M h k j := by
  calc
    _ = ip (Axis i false) (L g (V (h*B j))) := by
      rw [p4Q2PZ37AUJ_coeff,p4Q2PZ37ADX_ambient_mul_coordinates,mul_assoc]
    _ = ip ((L g).symm (Axis i false)) (V (h*B j)) := by
      have hh := (L g).inner_map_map ((L g).symm (Axis i false)) (V (h*B j))
      rw [LinearIsometryEquiv.apply_symm_apply] at hh
      exact hh
    _ = _ := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro k _hk
      rw [p4Q2PZ37AUJ_coeff_row g i k,p4Q2PZ37AUJ_coeff_col h k j,
        realScalarInner_eq_mul]

theorem p4Q2PZ37AUJ_coeff_inv (g : G) (i j : Fin 4) :
    M g⁻¹ i j = M g j i := by
  calc
    _ = chi ((B i)⁻¹*(g⁻¹*B j)) := p4Q2PZ37AUJ_coeff_char _ _ _
    _ = chi (((B j)⁻¹*(g*B i))⁻¹) := by congr 1; group
    _ = _ := by rw [p4Q2PZ35D5_originalCharacter_inv,p4Q2PZ37AUJ_coeff_char]

theorem p4Q2PZ37AUJ_coeff_diag (g : G) (i : Fin 4) : M g i i = chi g := by
  rw [p4Q2PZ37AUJ_coeff_probe,p4Q2PZ37AUJ_probe,mul_inv_cancel,
    ← p4Q2PZ37ATU_relative_inner,inv_one,one_mul]

theorem p4Q2PZ37AUJ_coeff_center (g : G) (i j : Fin 4) :
    M (Center*g) i j = -M g i j := by
  rw [p4Q2PZ37AUJ_coeff_char,p4Q2PZ37AUJ_coeff_char]
  have hh : (B i)⁻¹*((Center*g)*B j) = Center*((B i)⁻¹*(g*B j)) := by
    calc
      _ = ((B i)⁻¹*Center)*(g*B j) := by group
      _ = _ := by rw [← p4Q2PZ37ATG_center_comm ((B i)⁻¹)]; group
  rw [hh,p4Q2PZ35D4_originalCharacter_centralFlip]

theorem p4Q2PZ37AUJ_coeff_cont (i j : Fin 4) : Continuous (fun g : G => M g i j) := by
  simp_rw [p4Q2PZ37AUJ_coeff_probe]
  exact continuous_const.inner
    (continuous_subtype_val.comp p4Q2PZ37ADU_originalSU2ToSphere_continuous)

abbrev p4Q2PZ37AUJ_Word (n : ℕ) := Fin n → Fin 4
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "MatN" n => Matrix (Word n) (Word n) ℝ

/-- Explicit coordinate tensor power of the genuine ambient action. -/
def p4Q2PZ37AUJ_tensor (n : ℕ) (g : G) : MatN n :=
  fun i j => ∏ k : Fin n, M g (i k) (j k)
local notation "R" => p4Q2PZ37AUJ_tensor

theorem p4Q2PZ37AUJ_tensor_one (n : ℕ) : R n 1 = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change (∏ k : Fin n, M 1 (i k) (j k)) = _
  by_cases h : i = j
  · subst j
    simp [p4Q2PZ37AUJ_coeff_one]
  · rw [if_neg h]
    have he : ∃ k : Fin n, i k ≠ j k := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    obtain ⟨k,hk⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [p4Q2PZ37AUJ_coeff_one,if_neg hk])

theorem p4Q2PZ37AUJ_tensor_mul (n : ℕ) (g h : G) :
    R n (g*h) = R n g * R n h := by
  ext i j
  change (∏ a : Fin n, M (g*h) (i a) (j a)) =
    ∑ k : Word n, (∏ a : Fin n, M g (i a) (k a)) * (∏ a : Fin n, M h (k a) (j a))
  simp_rw [p4Q2PZ37AUJ_coeff_mul]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  rw [Finset.prod_mul_distrib]

theorem p4Q2PZ37AUJ_tensor_inv_transpose (n : ℕ) (g : G) :
    R n g⁻¹ = (R n g).transpose := by
  ext i j
  change (∏ a : Fin n, M g⁻¹ (i a) (j a)) = ∏ a : Fin n, M g (j a) (i a)
  simp_rw [p4Q2PZ37AUJ_coeff_inv]

theorem p4Q2PZ37AUJ_tensor_orthogonal (n : ℕ) (g : G) :
    R n g * (R n g).transpose = 1 := by
  rw [← p4Q2PZ37AUJ_tensor_inv_transpose,← p4Q2PZ37AUJ_tensor_mul,
    mul_inv_cancel,p4Q2PZ37AUJ_tensor_one]

theorem p4Q2PZ37AUJ_tensor_cont (n : ℕ) (i j : Word n) :
    Continuous (fun g : G => R n g i j) :=
  continuous_finset_prod _ (fun k _ => p4Q2PZ37AUJ_coeff_cont (i k) (j k))

theorem p4Q2PZ37AUJ_tensor_center (n : ℕ) (g : G) (i j : Word n) :
    R n (Center*g) i j = (-1:ℝ)^n * R n g i j := by
  change (∏ k : Fin n, M (Center*g) (i k) (j k)) =
    (-1:ℝ)^n * ∏ k : Fin n, M g (i k) (j k)
  have h (k : Fin n) : M (Center*g) (i k) (j k) = (-1:ℝ)*M g (i k) (j k) :=
    (p4Q2PZ37AUJ_coeff_center g (i k) (j k)).trans (neg_one_mul _).symm
  simp_rw [h]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem p4Q2PZ37AUJ_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37AUJ_left_integral (f : G → ℝ) (hf : Continuous f) (b : G) :
    (∫ g : G, f (b*g) ∂eta) = ∫ g : G, f g ∂eta := by
  let t : G → G := fun g => b*g*1
  have ht : MeasurePreserving t eta eta :=
    normalizedCompactHaar_measurePreserving_mul_left_right G b 1
  have he : (∫ g : G, f g ∂Measure.map t eta) = ∫ g : G, f (t g) ∂eta :=
    integral_map ht.measurable.aemeasurable hf.aestronglyMeasurable
  rw [ht.map_eq] at he
  simpa only [t,mul_one] using he.symm

/-- Entrywise average with the actual normalized SU(2) Haar measure. -/
def p4Q2PZ37AUJ_project (n : ℕ) : MatN n :=
  fun i j => ∫ g : G, R n g i j ∂eta
local notation "P" => p4Q2PZ37AUJ_project

theorem p4Q2PZ37AUJ_project_even (m : ℕ) (i j : Word (m+m)) :
    P (m+m) i j =
      (1/(2^m*(Nat.factorial (m+1) : ℝ))) *
        ((p4Q2PZ37AUH_rows m).map
          (p4Q2PZ37AUH_listWeight m (fun x =>
            Probe (i (p4Q2PZ37AUG_slotEquiv m x)) (j (p4Q2PZ37AUG_slotEquiv m x))))).sum := by
  change (∫ g : G, ∏ k : Fin (m+m), M g (i k) (j k) ∂eta) = _
  simp_rw [p4Q2PZ37AUJ_coeff_probe]
  exact p4Q2PZ37AUH_all_even_recursive_tensor m (fun k => Probe (i k) (j k))

theorem p4Q2PZ37AUJ_project_odd (n : ℕ) (hn : Odd n) : P n = 0 := by
  ext i j
  change (∫ g : G, R n g i j ∂eta) = 0
  have h := p4Q2PZ37AUJ_left_integral (fun g => R n g i j)
    (p4Q2PZ37AUJ_tensor_cont n i j) Center
  have hf (g : G) : R n (Center*g) i j = -R n g i j := by
    rw [p4Q2PZ37AUJ_tensor_center,hn.neg_one_pow,neg_one_mul]
  simp_rw [hf,integral_neg] at h
  linarith only [h]

theorem p4Q2PZ37AUJ_project_left (n : ℕ) (b : G) : R n b * P n = P n := by
  ext i j
  change (∑ k : Word n, R n b i k * (∫ g : G, R n g k j ∂eta)) =
    ∫ g : G, R n g i j ∂eta
  calc
    _ = ∑ k : Word n, (∫ g : G, R n b i k * R n g k j ∂eta) := by
      simp_rw [integral_const_mul]
    _ = ∫ g : G, ∑ k : Word n, R n b i k * R n g k j ∂eta :=
      (integral_finset_sum _ (fun k _ => p4Q2PZ37AUJ_integrable
        (continuous_const.mul (p4Q2PZ37AUJ_tensor_cont n k j)))).symm
    _ = ∫ g : G, R n (b*g) i j ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (R n b * R n g) i j = R n (b*g) i j
      rw [← p4Q2PZ37AUJ_tensor_mul]
    _ = _ := p4Q2PZ37AUJ_left_integral _ (p4Q2PZ37AUJ_tensor_cont n i j) b

theorem p4Q2PZ37AUJ_integrate_mul_right (n : ℕ) (F : G → MatN n)
    (hF : ∀ i j, Continuous (fun g => F g i j)) (C : MatN n) :
    @HMul.hMul (MatN n) (MatN n) (MatN n) inferInstance
      (fun i j => ∫ g : G, F g i j ∂eta) C =
      ((fun i j => ∫ g : G, (F g * C) i j ∂eta) : MatN n) := by
  ext i j
  change (∑ k : Word n, (∫ g : G, F g i k ∂eta) * C k j) =
    ∫ g : G, ∑ k : Word n, F g i k * C k j ∂eta
  calc
    _ = ∑ k : Word n, (∫ g : G, F g i k * C k j ∂eta) := by
      simp_rw [integral_mul_const]
    _ = _ := (integral_finset_sum _ (fun k _ => p4Q2PZ37AUJ_integrable
      ((hF i k).mul continuous_const))).symm

theorem p4Q2PZ37AUJ_project_idempotent (n : ℕ) : P n * P n = P n := by
  calc
    _ = ((fun i j => ∫ g : G, (R n g * P n) i j ∂eta) : MatN n) :=
      p4Q2PZ37AUJ_integrate_mul_right n (R n) (p4Q2PZ37AUJ_tensor_cont n) (P n)
    _ = _ := by
      ext i j
      change (∫ g : G, (R n g * P n) i j ∂eta) = P n i j
      simp [p4Q2PZ37AUJ_project_left]

/-- Symmetry follows from orthogonality and left absorption; no extra
assumption about an integration law for inverses is needed. -/
theorem p4Q2PZ37AUJ_project_symmetric (n : ℕ) : (P n).transpose = P n := by
  have h : (P n).transpose * P n = P n := by
    calc
      _ = ((fun i j => ∫ g : G, ((R n g).transpose * P n) i j ∂eta) : MatN n) :=
        p4Q2PZ37AUJ_integrate_mul_right n (fun g => (R n g).transpose)
          (fun i j => p4Q2PZ37AUJ_tensor_cont n j i) (P n)
      _ = _ := by
        ext i j
        change (∫ g : G, ((R n g).transpose * P n) i j ∂eta) = P n i j
        simp_rw [← p4Q2PZ37AUJ_tensor_inv_transpose,p4Q2PZ37AUJ_project_left]
        simp
  have ht := congrArg (fun A : MatN n => A.transpose) h
  change ((P n).transpose * P n).transpose = (P n).transpose at ht
  rw [Matrix.transpose_mul,Matrix.transpose_transpose] at ht
  exact ht.symm.trans h

def p4Q2PZ37AUJ_Fixed (n : ℕ) (x : Word n → ℝ) : Prop :=
  ∀ g : G, (R n g).mulVec x = x
local notation "Fixed" => p4Q2PZ37AUJ_Fixed

theorem p4Q2PZ37AUJ_project_image_fixed (n : ℕ) (x : Word n → ℝ) :
    Fixed n ((P n).mulVec x) := by
  intro g
  rw [Matrix.mulVec_mulVec,p4Q2PZ37AUJ_project_left]

theorem p4Q2PZ37AUJ_fixed_project (n : ℕ) (x : Word n → ℝ) (hx : Fixed n x) :
    (P n).mulVec x = x := by
  funext i
  change (∑ j : Word n, (∫ g : G, R n g i j ∂eta) * x j) = x i
  calc
    _ = ∑ j : Word n, (∫ g : G, R n g i j*x j ∂eta) := by
      simp_rw [integral_mul_const]
    _ = ∫ g : G, ∑ j : Word n, R n g i j*x j ∂eta :=
      (integral_finset_sum _ (fun j _ => p4Q2PZ37AUJ_integrable
        ((p4Q2PZ37AUJ_tensor_cont n i j).mul continuous_const))).symm
    _ = ∫ _g : G, x i ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      exact congrFun (hx g) i
    _ = _ := by simp

theorem p4Q2PZ37AUJ_project_fixed_iff (n : ℕ) (x : Word n → ℝ) :
    (P n).mulVec x = x ↔ Fixed n x := by
  constructor
  · intro h
    rw [← h]
    exact p4Q2PZ37AUJ_project_image_fixed n x
  · exact p4Q2PZ37AUJ_fixed_project n x

theorem p4Q2PZ37AUJ_project_range (n : ℕ) :
    Set.range (fun x : Word n → ℝ => (P n).mulVec x) = {x | Fixed n x} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact p4Q2PZ37AUJ_project_image_fixed n y
  · intro h
    exact ⟨x,p4Q2PZ37AUJ_fixed_project n x h⟩

theorem p4Q2PZ37AUJ_tensor_trace (n : ℕ) (g : G) :
    Matrix.trace (R n g) = (4*chi g)^n := by
  change (∑ i : Word n, ∏ a : Fin n, M g (i a) (i a)) = _
  have h : (∑ i : Fin 4, M g i i) = 4*chi g := by
    simp [p4Q2PZ37AUJ_coeff_diag]
  rw [← h]
  exact (Fintype.sum_pow (fun i : Fin 4 => M g i i) n).symm

theorem p4Q2PZ37AUJ_project_trace (n : ℕ) :
    Matrix.trace (P n) = ∫ g : G, Matrix.trace (R n g) ∂eta := by
  change (∑ i : Word n, (∫ g : G, R n g i i ∂eta)) =
    ∫ g : G, ∑ i : Word n, R n g i i ∂eta
  exact (integral_finset_sum _ (fun i _ => p4Q2PZ37AUJ_integrable
    (p4Q2PZ37AUJ_tensor_cont n i i))).symm

theorem p4Q2PZ37AUJ_project_even_trace (m : ℕ) :
    Matrix.trace (P (2*m)) = (4:ℝ)^(2*m)*p4Q2PZ37AUE_normalizedCount m := by
  have h (g : G) : chi g = ip (V 1) (V g) := by
    simpa only [inv_one,one_mul] using p4Q2PZ37ATU_relative_inner (1:G) g
  rw [p4Q2PZ37AUJ_project_trace]
  simp_rw [p4Q2PZ37AUJ_tensor_trace,mul_pow,integral_const_mul,h]
  change (4:ℝ)^(2*m)*p4Q2PZ37AUE_unitMoment m = _
  rw [p4Q2PZ37AUE_unitMoment_eq_count]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_basisGroup
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_basis_coords
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_ambient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_col
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_char
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_probe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_probe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_diag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_coeff_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_Word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_tensor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_tensor_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_tensor_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_tensor_inv_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_tensor_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_tensor_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_tensor_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_left_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_odd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_integrate_mul_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_Fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_image_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_fixed_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_fixed_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_tensor_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUJ_project_even_trace
