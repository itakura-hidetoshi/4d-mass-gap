import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSphereAmbientOrthogonalV5_PZ37ADX
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2Original24CellSphereGridV5_PZ37AFQ
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
/-!
# ATT R5A — exact true SU(2) Haar fourth tensor by the existing 24-cell orbit.
Reuse the actual ADR first-column coordinates, ADS inverse, ADX ambient
orthogonal multiplication, AFQ axis/half-diagonal centers, and normalized
compact Haar right invariance. The finite polynomial sum is an orbit identity,
NOT a replacement Haar law and NOT an assertion about AFQ cell masses.
No change to physical definitions, root, pins or assumptions.
-/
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

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

/-- The very same AFQ signed axes and half-diagonals, explicitly enumerated.
The ordering is irrelevant; no assertion about Haar mass of Voronoi cells. -/
def p4Q2PZ37ATT_grid : Fin 24 → S3 :=
  ![p4Q2PZ37AFQ_axisSphere 0 false,
    p4Q2PZ37AFQ_axisSphere 0 true,
    p4Q2PZ37AFQ_axisSphere 1 false,
    p4Q2PZ37AFQ_axisSphere 1 true,
    p4Q2PZ37AFQ_axisSphere 2 false,
    p4Q2PZ37AFQ_axisSphere 2 true,
    p4Q2PZ37AFQ_axisSphere 3 false,
    p4Q2PZ37AFQ_axisSphere 3 true,
    p4Q2PZ37AFQ_diagSphere ![false, false, false, false],
    p4Q2PZ37AFQ_diagSphere ![true, false, false, false],
    p4Q2PZ37AFQ_diagSphere ![false, true, false, false],
    p4Q2PZ37AFQ_diagSphere ![true, true, false, false],
    p4Q2PZ37AFQ_diagSphere ![false, false, true, false],
    p4Q2PZ37AFQ_diagSphere ![true, false, true, false],
    p4Q2PZ37AFQ_diagSphere ![false, true, true, false],
    p4Q2PZ37AFQ_diagSphere ![true, true, true, false],
    p4Q2PZ37AFQ_diagSphere ![false, false, false, true],
    p4Q2PZ37AFQ_diagSphere ![true, false, false, true],
    p4Q2PZ37AFQ_diagSphere ![false, true, false, true],
    p4Q2PZ37AFQ_diagSphere ![true, true, false, true],
    p4Q2PZ37AFQ_diagSphere ![false, false, true, true],
    p4Q2PZ37AFQ_diagSphere ![true, false, true, true],
    p4Q2PZ37AFQ_diagSphere ![false, true, true, true],
    p4Q2PZ37AFQ_diagSphere ![true, true, true, true]]

def p4Q2PZ37ATT_center (j : Fin 24) : G :=
  p4Q2PZ37ADS_originalSphereToSU2 (p4Q2PZ37ATT_grid j)

theorem p4Q2PZ37ATT_center_coordinates (j : Fin 24) :
    V (p4Q2PZ37ATT_center j) = (p4Q2PZ37ATT_grid j : E4) :=
  congrArg Subtype.val (p4Q2PZ37ADS_sphere_roundtrip (p4Q2PZ37ATT_grid j))

/-- Exact polynomial quadrature on the 24 literal centers. -/
theorem p4Q2PZ37ATT_grid_two (a : E4) :
    (∑ j : Fin 24, (ip a (p4Q2PZ37ATT_grid j : E4)) ^ 2) = 6 * ip a a := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  have h1 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide
  have h2 : Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Fin 4) := by decide
  have h3 : Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Fin 4) := by decide
  norm_num [p4Q2PZ37ATT_grid, Fin.sum_univ_succ,
    p4Q2PZ37AFQ_axisSphere, p4Q2PZ37AFQ_diagSphere,
    p4Q2PZ37AFQ_inner_axis, p4Q2PZ37AFQ_inner_diag]
  simp only [h1, h2, h3]
  ring

theorem p4Q2PZ37ATT_grid_four (a : E4) :
    (∑ j : Fin 24, (ip a (p4Q2PZ37ATT_grid j : E4)) ^ 4) = 3 * (ip a a)^2 := by
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  have h1 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide
  have h2 : Fin.succ (Fin.succ (0 : Fin 2)) = (2 : Fin 4) := by decide
  have h3 : Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))) = (3 : Fin 4) := by decide
  norm_num [p4Q2PZ37ATT_grid, Fin.sum_univ_succ,
    p4Q2PZ37AFQ_axisSphere, p4Q2PZ37AFQ_diagSphere,
    p4Q2PZ37AFQ_inner_axis, p4Q2PZ37AFQ_inner_diag]
  simp only [h1, h2, h3]
  ring

/-- Actual multiplication by the Haar variable rotates the literal orbit.
No independence of orbit points is needed or claimed. -/
theorem p4Q2PZ37ATT_orbit_power (a : E4) (g : G) (n : ℕ) :
    (∑ j : Fin 24, (ip a (V (g * p4Q2PZ37ATT_center j)))^n) =
      ∑ j : Fin 24, (ip ((L g).symm a) (p4Q2PZ37ATT_grid j : E4))^n := by
  apply Finset.sum_congr rfl
  intro j _hj
  rw [← p4Q2PZ37ADX_ambient_mul_coordinates, p4Q2PZ37ATT_center_coordinates]
  have h := (L g).inner_map_map ((L g).symm a) (p4Q2PZ37ATT_grid j : E4)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  rw [h]

private theorem p4Q2PZ37ATT_V_cont : Continuous V :=
  continuous_subtype_val.comp p4Q2PZ37ADU_originalSU2ToSphere_continuous

private theorem p4Q2PZ37ATT_linear_cont (a : E4) :
    Continuous (fun g : G => ip a (V g)) :=
  continuous_const.inner p4Q2PZ37ATT_V_cont

private theorem p4Q2PZ37ATT_integrable {f : G → ℝ} (hf : Continuous f) :
    Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem p4Q2PZ37ATT_right_integral (f : G → ℝ) (hf : Continuous f) (b : G) :
    (∫ g : G, f (g * b) ∂eta) = ∫ g : G, f g ∂eta := by
  let r : G → G := fun g => 1 * g * b
  have hr : MeasurePreserving r eta eta :=
    normalizedCompactHaar_measurePreserving_mul_left_right G 1 b
  have h : (∫ y : G, f y ∂Measure.map r eta) =
      ∫ g : G, f (r g) ∂eta :=
    integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hr.map_eq] at h
  simpa only [r, one_mul] using h.symm

private theorem p4Q2PZ37ATT_average_power (a : E4) (n : ℕ) (c : ℝ)
    (h : ∀ g : G, (∑ j : Fin 24, (ip a (V (g * p4Q2PZ37ATT_center j)))^n) = c) :
    (∫ g : G, (ip a (V g))^n ∂eta) = c / 24 := by
  let f : G → ℝ := fun g => (ip a (V g))^n
  have hf : Continuous f := (p4Q2PZ37ATT_linear_cont a).pow n
  have hi (j : Fin 24) :
      Integrable (fun g : G => f (g * p4Q2PZ37ATT_center j)) eta :=
    p4Q2PZ37ATT_integrable (hf.comp (continuous_id.mul continuous_const))
  have he (j : Fin 24) :
      (∫ g : G, f (g * p4Q2PZ37ATT_center j) ∂eta) = ∫ g : G, f g ∂eta :=
    p4Q2PZ37ATT_right_integral f hf (p4Q2PZ37ATT_center j)
  have hc : c = 24 * (∫ g : G, f g ∂eta) := by
    calc
      c = ∫ g : G, ∑ j : Fin 24, f (g * p4Q2PZ37ATT_center j) ∂eta := by
        have hp (g : G) : (∑ j : Fin 24, f (g * p4Q2PZ37ATT_center j)) = c := h g
        simp_rw [hp]
        simp
      _ = ∑ j : Fin 24, ∫ g : G, f (g * p4Q2PZ37ATT_center j) ∂eta :=
        integral_finset_sum _ (fun j _hj => hi j)
      _ = 24 * (∫ g : G, f g ∂eta) := by
        simp_rw [he]
        norm_num
  change (∫ g : G, f g ∂eta) = c / 24
  linarith

theorem p4Q2PZ37ATT_scalar_second (a : E4) :
    (∫ g : G, (ip a (V g))^2 ∂eta) = ip a a / 4 := by
  have h (g : G) : (∑ j : Fin 24, (ip a (V (g * p4Q2PZ37ATT_center j)))^2) =
      6 * ip a a := by
    rw [p4Q2PZ37ATT_orbit_power, p4Q2PZ37ATT_grid_two, (L g).symm.inner_map_map]
  rw [p4Q2PZ37ATT_average_power a 2 _ h]
  ring

theorem p4Q2PZ37ATT_scalar_fourth (a : E4) :
    (∫ g : G, (ip a (V g))^4 ∂eta) = (ip a a)^2 / 8 := by
  have h (g : G) : (∑ j : Fin 24, (ip a (V (g * p4Q2PZ37ATT_center j)))^4) =
      3 * (ip a a)^2 := by
    rw [p4Q2PZ37ATT_orbit_power, p4Q2PZ37ATT_grid_four, (L g).symm.inner_map_map]
  rw [p4Q2PZ37ATT_average_power a 4 _ h]
  ring

theorem p4Q2PZ37ATT_linear_second (a b : E4) :
    (∫ g : G, ip a (V g) * ip b (V g) ∂eta) = ip a b / 4 := by
  let f : G → ℝ := fun g => ip a (V g)
  let k : G → ℝ := fun g => ip b (V g)
  have hf : Continuous f := p4Q2PZ37ATT_linear_cont a
  have hk : Continuous k := p4Q2PZ37ATT_linear_cont b
  have h :
      (∫ g : G, (ip (a+b) (V g))^2 ∂eta) =
        (∫ g : G, (ip a (V g))^2 ∂eta) +
        (∫ g : G, (ip b (V g))^2 ∂eta) +
        2 * (∫ g : G, ip a (V g) * ip b (V g) ∂eta) := by
    calc
      _ = ∫ g : G, f g ^ 2 + k g ^ 2 + 2 * (f g * k g) ∂eta := by
        apply integral_congr_ae
        apply ae_of_all
        intro g
        dsimp [f, k]
        rw [inner_add_left]
        ring
      _ = _ := by
        have hF : Integrable (fun g : G => f g ^ 2) eta :=
          p4Q2PZ37ATT_integrable (hf.pow 2)
        have hK : Integrable (fun g : G => k g ^ 2) eta :=
          p4Q2PZ37ATT_integrable (hk.pow 2)
        have hSum : Integrable (fun g : G => f g ^ 2 + k g ^ 2) eta :=
          hF.add hK
        have hCross : Integrable (fun g : G => (2 : ℝ) * (f g * k g)) eta :=
          p4Q2PZ37ATT_integrable (continuous_const.mul (hf.mul hk))
        rw [integral_add hSum hCross, integral_add hF hK, integral_const_mul]
  rw [p4Q2PZ37ATT_scalar_second, p4Q2PZ37ATT_scalar_second, p4Q2PZ37ATT_scalar_second] at h
  simp only [inner_add_left, inner_add_right, real_inner_comm a b] at h
  linarith

private def p4Q2PZ37ATT_polarVec (a b c d : E4) : Fin 8 → E4 :=
  ![a+b+c+d, a+b+c-d, a+b-c+d, a+b-c-d,
    a-b+c+d, a-b+c-d, a-b-c+d, a-b-c-d]

private def p4Q2PZ37ATT_polarSign : Fin 8 → ℝ :=
  ![1,-1,-1,1,-1,1,1,-1]

private theorem p4Q2PZ37ATT_polar_point (a b c d x : E4) :
    (∑ j : Fin 8, p4Q2PZ37ATT_polarSign j * (ip (p4Q2PZ37ATT_polarVec a b c d j) x)^4) =
      192 * (ip a x * ip b x * ip c x * ip d x) := by
  norm_num [Fin.sum_univ_succ, p4Q2PZ37ATT_polarVec, p4Q2PZ37ATT_polarSign, inner_add_left, inner_sub_left]
  ring

private theorem p4Q2PZ37ATT_polar_self (a b c d : E4) :
    (∑ j : Fin 8, p4Q2PZ37ATT_polarSign j *
      (ip (p4Q2PZ37ATT_polarVec a b c d j) (p4Q2PZ37ATT_polarVec a b c d j))^2) =
      64 * (ip a b * ip c d + ip a c * ip b d + ip a d * ip b c) := by
  -- Expand the signed finite sum before introducing diagonal inner products.
  have hExpand (F : E4 → ℝ) :
      (∑ j : Fin 8, p4Q2PZ37ATT_polarSign j *
        F (p4Q2PZ37ATT_polarVec a b c d j)) =
        F (a+b+c+d) - F (a+b+c-d) - F (a+b-c+d) +
        F (a+b-c-d) - F (a-b+c+d) + F (a-b+c-d) +
        F (a-b-c+d) - F (a-b-c-d) := by
    norm_num [Fin.sum_univ_succ, p4Q2PZ37ATT_polarVec, p4Q2PZ37ATT_polarSign]
    all_goals ring
  calc
    _ = (ip (a+b+c+d) (a+b+c+d))^2 -
        (ip (a+b+c-d) (a+b+c-d))^2 -
        (ip (a+b-c+d) (a+b-c+d))^2 +
        (ip (a+b-c-d) (a+b-c-d))^2 -
        (ip (a-b+c+d) (a-b+c+d))^2 +
        (ip (a-b+c-d) (a-b+c-d))^2 +
        (ip (a-b-c+d) (a-b-c+d))^2 -
        (ip (a-b-c-d) (a-b-c-d))^2 :=
      hExpand (fun x : E4 => (ip x x)^2)
    _ = _ := by
      simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
      simp only [real_inner_comm a b, real_inner_comm a c, real_inner_comm a d,
        real_inner_comm b c, real_inner_comm b d, real_inner_comm c d]
      ring

/-- Full polarized tensor for arbitrary real linear forms on the SAME SU(2). -/
theorem p4Q2PZ37ATT_linear_fourth (a b c d : E4) :
    (∫ g : G, ip a (V g) * ip b (V g) * ip c (V g) * ip d (V g) ∂eta) =
      (ip a b * ip c d + ip a c * ip b d + ip a d * ip b c) / 24 := by
  let w := p4Q2PZ37ATT_polarVec a b c d
  let s := p4Q2PZ37ATT_polarSign
  have hi (j : Fin 8) :
      Integrable (fun g : G => s j * (ip (w j) (V g))^4) eta :=
    p4Q2PZ37ATT_integrable (continuous_const.mul ((p4Q2PZ37ATT_linear_cont (w j)).pow 4))
  have hpoint (g : G) :
      (∑ j : Fin 8, s j * (ip (w j) (V g))^4) =
        192 * (ip a (V g) * ip b (V g) * ip c (V g) * ip d (V g)) :=
    p4Q2PZ37ATT_polar_point a b c d (V g)
  have h :
      192 * (∫ g : G, ip a (V g) * ip b (V g) * ip c (V g) * ip d (V g) ∂eta) =
        8 * (ip a b * ip c d + ip a c * ip b d + ip a d * ip b c) := by
    calc
      _ = ∫ g : G, ∑ j : Fin 8, s j * (ip (w j) (V g))^4 ∂eta := by
        simp_rw [hpoint]
        rw [integral_const_mul]
      _ = ∑ j : Fin 8, ∫ g : G, s j * (ip (w j) (V g))^4 ∂eta :=
        integral_finset_sum _ (fun j _hj => hi j)
      _ = (∑ j : Fin 8, s j * (ip (w j) (w j))^2) / 8 := by
        simp_rw [integral_const_mul, p4Q2PZ37ATT_scalar_fourth]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _hj
        ring
      _ = _ := by
        change (∑ j : Fin 8, p4Q2PZ37ATT_polarSign j *
          (ip (p4Q2PZ37ATT_polarVec a b c d j) (p4Q2PZ37ATT_polarVec a b c d j))^2) / 8 = _
        rw [p4Q2PZ37ATT_polar_self]
        ring
  linarith

private def p4Q2PZ37ATT_basis (i : Fin 4) : E4 := PiLp.single 2 i (1 : ℝ)

private theorem p4Q2PZ37ATT_basis_eval (i : Fin 4) (x : E4) :
    ip (p4Q2PZ37ATT_basis i) x = x i := by
  simpa using (EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1 : ℝ) x)

private theorem p4Q2PZ37ATT_basis_inner (i j : Fin 4) :
    ip (p4Q2PZ37ATT_basis i) (p4Q2PZ37ATT_basis j) = if i = j then (1 : ℝ) else 0 := by
  rw [p4Q2PZ37ATT_basis_eval]
  simp [p4Q2PZ37ATT_basis, PiLp.single_apply]

theorem p4Q2PZ37ATT_coordinate_second (i j : Fin 4) :
    (∫ g : G, V g i * V g j ∂eta) = if i = j then (1/4 : ℝ) else 0 := by
  have h := p4Q2PZ37ATT_linear_second (p4Q2PZ37ATT_basis i) (p4Q2PZ37ATT_basis j)
  rw [p4Q2PZ37ATT_basis_inner] at h
  simp only [p4Q2PZ37ATT_basis_eval] at h
  by_cases hij : i = j <;> simpa [hij] using h

theorem p4Q2PZ37ATT_coordinate_fourth (i j k l : Fin 4) :
    (∫ g : G, V g i * V g j * V g k * V g l ∂eta) =
      (((if i = j then (1 : ℝ) else 0) * (if k = l then 1 else 0)) +
       ((if i = k then 1 else 0) * (if j = l then 1 else 0)) +
       ((if i = l then 1 else 0) * (if j = k then 1 else 0))) / 24 := by
  have h := p4Q2PZ37ATT_linear_fourth (p4Q2PZ37ATT_basis i)
    (p4Q2PZ37ATT_basis j) (p4Q2PZ37ATT_basis k) (p4Q2PZ37ATT_basis l)
  simp only [p4Q2PZ37ATT_basis_inner] at h
  simpa only [p4Q2PZ37ATT_basis_eval] using h

theorem p4Q2PZ37ATT_coordinate_diag_fourth (i : Fin 4) :
    (∫ g : G, (V g i)^4 ∂eta) = (1/8 : ℝ) := by
  have h := p4Q2PZ37ATT_coordinate_fourth i i i i
  norm_num at h
  calc
    _ = ∫ g : G, V g i * V g i * V g i * V g i ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      ring
    _ = _ := by linarith

theorem p4Q2PZ37ATT_coordinate_mixed_fourth (i j : Fin 4) (hij : i ≠ j) :
    (∫ g : G, (V g i)^2 * (V g j)^2 ∂eta) = (1/24 : ℝ) := by
  have h := p4Q2PZ37ATT_coordinate_fourth i i j j
  norm_num [hij] at h
  calc
    _ = ∫ g : G, V g i * V g i * V g j * V g j ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      ring
    _ = _ := by linarith
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_grid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_center_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_grid_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_grid_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_orbit_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_scalar_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_scalar_fourth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_linear_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_linear_fourth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_coordinate_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_coordinate_fourth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_coordinate_diag_fourth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATT_coordinate_mixed_fourth
