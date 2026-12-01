import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalCenterSelectionV5_PZ37ATZ
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalHaarFourthMomentV5_PZ37ATT
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-! AUA R2A: extend the actual ATT 24-point polynomial orbit identity
by 24 normalized signed two-axis points. Derive the exact scalar sixth
moment of genuine SU(2) Haar, not a replacement Haar measure.
Separately prove a factorial branch budget for a conditional arbitrary
even pairing contraction. No claim of a constructed higher rewrite,
full polarization, link-integral worldsheet duality, or uniform gap. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "L" => p4Q2PZ37ADX_originalAmbientLinearIsometry
local notation "eta" => normalizedCompactHaar G
local notation "ip" => inner ℝ
local notation "Axis" => p4Q2PZ37AFQ_axisVector

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private def p4Q2PZ37AUA_scale : ℝ := Real.sqrt (1/2)
local notation "c" => p4Q2PZ37AUA_scale

private theorem p4Q2PZ37AUA_scale_sq : c^2 = (1/2 : ℝ) :=
  Real.sq_sqrt (by norm_num)

private theorem p4Q2PZ37AUA_scale_six : c^6 = (1/8 : ℝ) := by
  calc
    c^6 = (c^2)^3 := by ring
    _ = _ := by rw [p4Q2PZ37AUA_scale_sq]; norm_num

def p4Q2PZ37AUA_pairVector (i j : Fin 4) (s t : Bool) : E4 :=
  c • (Axis i s + Axis j t)
local notation "PV" => p4Q2PZ37AUA_pairVector

theorem p4Q2PZ37AUA_pair_inner (a : E4) (i j : Fin 4) (s t : Bool) :
    ip a (PV i j s t) =
      c * (a i * (if s then (-1:ℝ) else 1) + a j * (if t then (-1:ℝ) else 1)) := by
  unfold p4Q2PZ37AUA_pairVector
  rw [real_inner_smul_right,inner_add_right,p4Q2PZ37AFQ_inner_axis,p4Q2PZ37AFQ_inner_axis]

theorem p4Q2PZ37AUA_pair_norm_sq_one (i j : Fin 4) (hij : i ≠ j) (s t : Bool) :
    ‖PV i j s t‖^2 = 1 := by
  have h11 : ip (Axis i s) (Axis i s) = 1 := by
    rw [real_inner_self_eq_norm_sq,p4Q2PZ37AFQ_axis_norm_sq_one]
  have h22 : ip (Axis j t) (Axis j t) = 1 := by
    rw [real_inner_self_eq_norm_sq,p4Q2PZ37AFQ_axis_norm_sq_one]
  have h12 : ip (Axis i s) (Axis j t) = 0 := by
    rw [p4Q2PZ37AFQ_inner_axis]
    simp [p4Q2PZ37AFQ_axisVector,Ne.symm hij]
  have h21 : ip (Axis j t) (Axis i s) = 0 := by
    rw [p4Q2PZ37AFQ_inner_axis]
    simp [p4Q2PZ37AFQ_axisVector,hij]
  rw [← real_inner_self_eq_norm_sq]
  unfold p4Q2PZ37AUA_pairVector
  simp only [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
    h11,h12,h21,h22,add_zero,zero_add]
  nlinarith only [p4Q2PZ37AUA_scale_sq]

def p4Q2PZ37AUA_pairSphere (i j : Fin 4) (hij : i ≠ j) (s t : Bool) : S3 :=
  ⟨PV i j s t, by
    change dist (PV i j s t) (0 : E4) = 1
    rw [dist_zero_right]
    have hs := p4Q2PZ37AUA_pair_norm_sq_one i j hij s t
    have h0 := norm_nonneg (PV i j s t)
    nlinarith⟩

theorem p4Q2PZ37AUA_pair_inner_six (a : E4) (i j : Fin 4) (s t : Bool) :
    (ip a (PV i j s t))^6 =
      (a i * (if s then (-1:ℝ) else 1) + a j * (if t then (-1:ℝ) else 1))^6 / 8 := by
  rw [p4Q2PZ37AUA_pair_inner,mul_pow,p4Q2PZ37AUA_scale_six]
  ring

/-- Six unordered coordinate pairs and four independent signs. -/
def p4Q2PZ37AUA_pairGrid : Fin 24 → S3 :=
  ![p4Q2PZ37AUA_pairSphere 0 1 (by decide) false false,
    p4Q2PZ37AUA_pairSphere 0 1 (by decide) false true,
    p4Q2PZ37AUA_pairSphere 0 1 (by decide) true false,
    p4Q2PZ37AUA_pairSphere 0 1 (by decide) true true,
    p4Q2PZ37AUA_pairSphere 0 2 (by decide) false false,
    p4Q2PZ37AUA_pairSphere 0 2 (by decide) false true,
    p4Q2PZ37AUA_pairSphere 0 2 (by decide) true false,
    p4Q2PZ37AUA_pairSphere 0 2 (by decide) true true,
    p4Q2PZ37AUA_pairSphere 0 3 (by decide) false false,
    p4Q2PZ37AUA_pairSphere 0 3 (by decide) false true,
    p4Q2PZ37AUA_pairSphere 0 3 (by decide) true false,
    p4Q2PZ37AUA_pairSphere 0 3 (by decide) true true,
    p4Q2PZ37AUA_pairSphere 1 2 (by decide) false false,
    p4Q2PZ37AUA_pairSphere 1 2 (by decide) false true,
    p4Q2PZ37AUA_pairSphere 1 2 (by decide) true false,
    p4Q2PZ37AUA_pairSphere 1 2 (by decide) true true,
    p4Q2PZ37AUA_pairSphere 1 3 (by decide) false false,
    p4Q2PZ37AUA_pairSphere 1 3 (by decide) false true,
    p4Q2PZ37AUA_pairSphere 1 3 (by decide) true false,
    p4Q2PZ37AUA_pairSphere 1 3 (by decide) true true,
    p4Q2PZ37AUA_pairSphere 2 3 (by decide) false false,
    p4Q2PZ37AUA_pairSphere 2 3 (by decide) false true,
    p4Q2PZ37AUA_pairSphere 2 3 (by decide) true false,
    p4Q2PZ37AUA_pairSphere 2 3 (by decide) true true]

/-- The two literal finite sums have an exact degree-six isotropic
polynomial identity; this is not an assertion of discrete Haar law. -/
theorem p4Q2PZ37AUA_grid_six (a : E4) :
    (∑ j : Fin 24, (ip a (p4Q2PZ37ATT_grid j : E4))^6) +
    (∑ j : Fin 24, (ip a (p4Q2PZ37AUA_pairGrid j : E4))^6) =
      (15/4 : ℝ)*(ip a a)^3 := by
  rw [real_inner_self_eq_norm_sq,EuclideanSpace.real_norm_sq_eq]
  have h1 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide
  have h2 : Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Fin 4) := by decide
  have h3 : Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Fin 4) := by decide
  norm_num [p4Q2PZ37ATT_grid,p4Q2PZ37AUA_pairGrid,Fin.sum_univ_succ,
    p4Q2PZ37AFQ_axisSphere,p4Q2PZ37AFQ_diagSphere,
    p4Q2PZ37AFQ_inner_axis,p4Q2PZ37AFQ_inner_diag,
    p4Q2PZ37AUA_pairSphere,p4Q2PZ37AUA_pair_inner_six]
  simp only [h1, h2, h3]
  ring

def p4Q2PZ37AUA_pairCenter (j : Fin 24) : G :=
  p4Q2PZ37ADS_originalSphereToSU2 (p4Q2PZ37AUA_pairGrid j)

theorem p4Q2PZ37AUA_pair_coordinates (j : Fin 24) :
    V (p4Q2PZ37AUA_pairCenter j) = (p4Q2PZ37AUA_pairGrid j : E4) :=
  congrArg Subtype.val (p4Q2PZ37ADS_sphere_roundtrip (p4Q2PZ37AUA_pairGrid j))

theorem p4Q2PZ37AUA_pair_orbit (a : E4) (g : G) (n : ℕ) :
    (∑ j : Fin 24, (ip a (V (g * p4Q2PZ37AUA_pairCenter j)))^n) =
      ∑ j : Fin 24, (ip ((L g).symm a) (p4Q2PZ37AUA_pairGrid j : E4))^n := by
  apply Finset.sum_congr rfl
  intro j _hj
  rw [← p4Q2PZ37ADX_ambient_mul_coordinates,p4Q2PZ37AUA_pair_coordinates]
  have h := (L g).inner_map_map ((L g).symm a) (p4Q2PZ37AUA_pairGrid j : E4)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [h]

theorem p4Q2PZ37AUA_orbit_six (a : E4) (g : G) :
    (∑ j : Fin 24, (ip a (V (g * p4Q2PZ37ATT_center j)))^6) +
    (∑ j : Fin 24, (ip a (V (g * p4Q2PZ37AUA_pairCenter j)))^6) =
      (15/4 : ℝ)*(ip a a)^3 := by
  rw [p4Q2PZ37ATT_orbit_power,p4Q2PZ37AUA_pair_orbit,p4Q2PZ37AUA_grid_six,
    (L g).symm.inner_map_map]

private theorem p4Q2PZ37AUA_V_cont : Continuous V :=
  continuous_subtype_val.comp p4Q2PZ37ADU_originalSU2ToSphere_continuous

private theorem p4Q2PZ37AUA_right_integral (f : G → ℝ) (hf : Continuous f) (b : G) :
    (∫ g : G, f (g * b) ∂eta) = ∫ g : G, f g ∂eta := by
  let r : G → G := fun g => 1 * g * b
  have hr : MeasurePreserving r eta eta :=
    normalizedCompactHaar_measurePreserving_mul_left_right G 1 b
  have h : (∫ y : G, f y ∂Measure.map r eta) =
      ∫ g : G, f (r g) ∂eta :=
    integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hr.map_eq] at h
  simpa only [r,one_mul] using h.symm

private theorem p4Q2PZ37AUA_translate_integrable (f : G → ℝ) (hf : Continuous f)
    (b : G) : Integrable (fun g : G => f (g*b)) eta :=
  (hf.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem p4Q2PZ37AUA_sum_integrable (f : G → ℝ) (hf : Continuous f)
    (b : Fin 24 → G) : Integrable (fun g : G => ∑ j, f (g*b j)) eta :=
  integrable_finset_sum _ (fun j _ => p4Q2PZ37AUA_translate_integrable f hf (b j))

theorem p4Q2PZ37AUA_sum_translate (f : G → ℝ) (hf : Continuous f)
    (b : Fin 24 → G) :
    (∫ g : G, ∑ j, f (g*b j) ∂eta) = 24*(∫ g : G, f g ∂eta) := by
  calc
    _ = ∑ j : Fin 24, (∫ g : G, f (g*b j) ∂eta) :=
      integral_finset_sum _ (fun j _ => p4Q2PZ37AUA_translate_integrable f hf (b j))
    _ = _ := by
      simp_rw [p4Q2PZ37AUA_right_integral f hf]
      norm_num

/-- Exact diagonal sixth tensor, for every real four-dimensional probe. -/
theorem p4Q2PZ37AUA_scalar_sixth (a : E4) :
    (∫ g : G, (ip a (V g))^6 ∂eta) = (5/64 : ℝ)*(ip a a)^3 := by
  let f : G → ℝ := fun g => (ip a (V g))^6
  have hf : Continuous f := (continuous_const.inner p4Q2PZ37AUA_V_cont).pow 6
  have hp (g : G) :
      (∑ j : Fin 24, f (g*p4Q2PZ37ATT_center j)) +
      (∑ j : Fin 24, f (g*p4Q2PZ37AUA_pairCenter j)) =
      (15/4 : ℝ)*(ip a a)^3 := p4Q2PZ37AUA_orbit_six a g
  have h :
      (15/4 : ℝ)*(ip a a)^3 = 24*(∫ g : G, f g ∂eta) + 24*(∫ g : G, f g ∂eta) := by
    calc
      _ = ∫ g : G, (∑ j : Fin 24, f (g*p4Q2PZ37ATT_center j)) +
          (∑ j : Fin 24, f (g*p4Q2PZ37AUA_pairCenter j)) ∂eta := by
        simp_rw [hp]
        simp
      _ = (∫ g : G, ∑ j : Fin 24, f (g*p4Q2PZ37ATT_center j) ∂eta) +
          (∫ g : G, ∑ j : Fin 24, f (g*p4Q2PZ37AUA_pairCenter j) ∂eta) :=
        integral_add (p4Q2PZ37AUA_sum_integrable f hf p4Q2PZ37ATT_center)
          (p4Q2PZ37AUA_sum_integrable f hf p4Q2PZ37AUA_pairCenter)
      _ = _ := by rw [p4Q2PZ37AUA_sum_translate f hf p4Q2PZ37ATT_center,
          p4Q2PZ37AUA_sum_translate f hf p4Q2PZ37AUA_pairCenter]
  change (∫ g : G, f g ∂eta) = _
  linarith only [h]

theorem p4Q2PZ37AUA_coordinate_diag_sixth (i : Fin 4) :
    (∫ g : G, (V g i)^6 ∂eta) = (5/64 : ℝ) := by
  let a : E4 := PiLp.single 2 i (1:ℝ)
  have he (x : E4) : ip a x = x i := by
    simpa [a] using (EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1:ℝ) x)
  have hs : ip a a = 1 := by
    rw [he]
    simp [a]
  have h := p4Q2PZ37AUA_scalar_sixth a
  rw [hs] at h
  simpa only [he,one_pow,mul_one] using h

/-- The recursive complete-pairing count candidate (2m-1)!!. The
combinatorial identification with all matchings is a separate task. -/
def p4Q2PZ37AUA_pairCount : ℕ → ℕ
  | 0 => 1
  | m+1 => (2*m+1)*p4Q2PZ37AUA_pairCount m
local notation "PC" => p4Q2PZ37AUA_pairCount

theorem p4Q2PZ37AUA_pairCount_small :
    PC 1 = 1 ∧ PC 2 = 3 ∧ PC 3 = 15 ∧ PC 4 = 105 := by decide

private theorem p4Q2PZ37AUA_budget_step (m k : ℕ)
    (h : PC m * Nat.factorial (k+1+m) ≤ Nat.factorial (k+1+2*m)) :
    PC (m+1) * Nat.factorial (k+(m+1)) < Nat.factorial (k+2*(m+1)) := by
  have h₁ : k+(m+1) = k+1+m := by omega
  have h₂ : k+2*(m+1) = (k+1+2*m)+1 := by omega
  rw [p4Q2PZ37AUA_pairCount,h₁,h₂,Nat.factorial_succ (k+1+2*m),Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ h).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _))

theorem p4Q2PZ37AUA_budget_le (m : ℕ) : ∀ k : ℕ,
    PC m * Nat.factorial (k+m) ≤ Nat.factorial (k+2*m) := by
  induction m with
  | zero =>
    intro k
    simp [p4Q2PZ37AUA_pairCount]
  | succ m ih =>
    intro k
    exact (p4Q2PZ37AUA_budget_step m k (ih (k+1))).le

theorem p4Q2PZ37AUA_budget_strict (m k : ℕ) :
    PC (m+1) * Nat.factorial (k+(m+1)) < Nat.factorial (k+2*(m+1)) :=
  p4Q2PZ37AUA_budget_step m k (p4Q2PZ37AUA_budget_le m (k+1))

def p4Q2PZ37AUA_factorBudget : List ℕ → ℕ
  | [] => 0
  | n::ns => Nat.factorial n + p4Q2PZ37AUA_factorBudget ns
local notation "FB" => p4Q2PZ37AUA_factorBudget

theorem p4Q2PZ37AUA_factorBudget_bound (xs : List ℕ) (n : ℕ)
    (h : ∀ a ∈ xs, a ≤ n) : FB xs ≤ xs.length * Nat.factorial n := by
  induction xs with
  | nil => simp [p4Q2PZ37AUA_factorBudget]
  | cons a as ih =>
    have ha := Nat.factorial_le (h a (by simp))
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [p4Q2PZ37AUA_factorBudget,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem p4Q2PZ37AUA_factorBudget_decrease (m k : ℕ) (xs : List ℕ)
    (hlen : xs.length ≤ PC (m+1)) (hdeg : ∀ a ∈ xs, a ≤ k+(m+1)) :
    FB xs < Nat.factorial (k+2*(m+1)) :=
  (p4Q2PZ37AUA_factorBudget_bound xs _ hdeg).trans_lt
    ((Nat.mul_le_mul_right _ hlen).trans_lt (p4Q2PZ37AUA_budget_strict m k))

local notation "Mon" => p4Q2PZ37ATW_Monomial

/-- A new candidate budget on the actual certified network syntax;
the original ATW/ATY exponential rank is not redefined. -/
def p4Q2PZ37AUA_networkBudget (H : ℕ) (xs : List (Mon H)) : ℕ :=
  FB (xs.map (fun t => t.factors.length))

theorem p4Q2PZ37AUA_networkBudget_decrease (H m k : ℕ) (t : Mon H) (xs : List (Mon H))
    (hin : t.factors.length = k+2*(m+1))
    (hlen : xs.length ≤ PC (m+1))
    (hdeg : ∀ a ∈ xs, a.factors.length ≤ k+(m+1)) :
    p4Q2PZ37AUA_networkBudget H xs < p4Q2PZ37AUA_networkBudget H [t] := by
  change FB (xs.map (fun a => a.factors.length)) < Nat.factorial t.factors.length + 0
  rw [hin,Nat.add_zero]
  apply p4Q2PZ37AUA_factorBudget_decrease m k
  · simpa only [List.length_map] using hlen
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hdeg b hb

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pairVector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pair_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pair_norm_sq_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pairSphere
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pair_inner_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pairGrid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_grid_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pairCenter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pair_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pair_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_orbit_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_sum_translate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_scalar_sixth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_coordinate_diag_sixth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pairCount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_pairCount_small
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_budget_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_budget_strict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_factorBudget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_factorBudget_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_factorBudget_decrease
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_networkBudget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUA_networkBudget_decrease
