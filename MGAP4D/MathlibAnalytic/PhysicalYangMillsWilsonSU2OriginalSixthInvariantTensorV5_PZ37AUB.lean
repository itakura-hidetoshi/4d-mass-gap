import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSixthHaarFactorialPairingBudgetV5_PZ37AUA
import Mathlib.Tactic

/-! AUB R2A. Exact sixth polarized tensor of the genuine normalized SU(2)
Haar measure, using a 4-by-8 signed polarization and the certified AUA
diagonal moment. The 15 explicit pairings are not assumed as a new measure.
The final endpoint-typed local identity is for six incoming paths;
no general higher rewrite, worldsheet duality, or uniform gap is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 100000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "eta" => normalizedCompactHaar G
local notation "ip" => inner ℝ
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "Cfg" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceConfiguration
local notation "Vtx" => PeriodicHypercubicEvenSpatialSliceVertex
local notation "Pth" => p4Q2PZ37ATV_Path
local notation "Hol" => p4Q2PZ37ATV_hol
local notation "Ch" => p4Q2PZ37ATV_char
local notation "Rev" => p4Q2PZ37ATV_rev
local notation "Join" => p4Q2PZ37ATV_join
local notation "VA" => p4Q2PZ37ATR_vertexAverage
local notation "Act" => p4Q2PZ37ATR_action

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G
local instance (H : ℕ) : Fintype (Vtx H) := Fintype.ofFinite _
local instance (H : ℕ) : Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance (H : ℕ) : NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩

/-- Five choices for the partner of a, three pairings of the remaining four. -/
def p4Q2PZ37AUB_pairSix {α : Type*} (K : α → α → ℝ) (a b c d e f : α) : ℝ :=
    K a b*K c d*K e f +
    K a b*K c e*K d f +
    K a b*K c f*K d e +
    K a c*K b d*K e f +
    K a c*K b e*K d f +
    K a c*K b f*K d e +
    K a d*K b c*K e f +
    K a d*K b e*K c f +
    K a d*K b f*K c e +
    K a e*K b c*K d f +
    K a e*K b d*K c f +
    K a e*K b f*K c d +
    K a f*K b c*K d e +
    K a f*K b d*K c e +
    K a f*K b e*K c d
local notation "PS" => p4Q2PZ37AUB_pairSix

theorem p4Q2PZ37AUB_pairSix_diag {α : Type*} (K : α → α → ℝ) (a : α) :
    PS K a a a a a a = 15*(K a a)^3 := by
  unfold p4Q2PZ37AUB_pairSix
  ring

def p4Q2PZ37AUB_outerVec (a b c d : E4) : Fin 8 → E4 :=
  ![a+b+c+d, a+b+c-d, a+b-c+d, a+b-c-d, a-b+c+d, a-b+c-d, a-b-c+d, a-b-c-d]
def p4Q2PZ37AUB_outerSign : Fin 8 → ℝ := ![1, -1, -1, 1, -1, 1, 1, -1]
def p4Q2PZ37AUB_innerVec (u e f : E4) : Fin 4 → E4 :=
  ![u+e+f,u+e-f,u-e+f,u-e-f]
def p4Q2PZ37AUB_innerSign : Fin 4 → ℝ := ![1,-1,-1,1]
local notation "W4" => p4Q2PZ37AUB_outerVec
local notation "S4" => p4Q2PZ37AUB_outerSign
local notation "W2" => p4Q2PZ37AUB_innerVec
local notation "S2" => p4Q2PZ37AUB_innerSign

private theorem p4Q2PZ37AUB_inner_point (u e f x : E4) :
    (∑ k : Fin 4, S2 k * (ip (W2 u e f k) x)^6) =
      120*(ip u x)^4*ip e x*ip f x +
      240*(ip u x)^2*((ip e x)^3*ip f x+ip e x*(ip f x)^3) +
      24*((ip e x)^5*ip f x+ip e x*(ip f x)^5) +
      80*(ip e x)^3*(ip f x)^3 := by
  norm_num [Fin.sum_univ_succ, p4Q2PZ37AUB_innerVec, p4Q2PZ37AUB_innerSign,
    inner_add_left, inner_sub_left]
  ring

private theorem p4Q2PZ37AUB_inner_self (u e f : E4) :
    (∑ k : Fin 4, S2 k * (ip (W2 u e f k) (W2 u e f k))^3) =
      12*(ip u u+ip e e+ip f f)^2*(2*ip e f) +
      24*(ip u u+ip e e+ip f f)*(2*ip u e)*(2*ip u f) +
      12*(2*ip u e)^2*(2*ip e f) +
      12*(2*ip u f)^2*(2*ip e f) + 4*(2*ip e f)^3 := by
  have hExpand (F : E4 → ℝ) :
      (∑ k : Fin 4, S2 k * F (W2 u e f k)) =
        F (u+e+f)-F (u+e-f)-F (u-e+f)+F (u-e-f) := by
    norm_num [Fin.sum_univ_succ, p4Q2PZ37AUB_innerVec, p4Q2PZ37AUB_innerSign]
    all_goals ring
  calc
    _ = (ip (u+e+f) (u+e+f))^3-(ip (u+e-f) (u+e-f))^3-
        (ip (u-e+f) (u-e+f))^3+(ip (u-e-f) (u-e-f))^3 :=
      hExpand (fun z : E4 => (ip z z)^3)
    _ = _ := by
      simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
      simp only [real_inner_comm u e, real_inner_comm u f, real_inner_comm e f]
      ring

private theorem p4Q2PZ37AUB_factor_signs (F : Fin 8 → Fin 4 → ℝ) :
    (∑ j : Fin 8, ∑ k : Fin 4, (S4 j*S2 k)*F j k) =
      ∑ j : Fin 8, S4 j*(∑ k : Fin 4, S2 k*F j k) := by
  apply Finset.sum_congr rfl
  intro j _hj
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  ring

/-- Pointwise sixth polarization, keeping the first sign positive. -/
theorem p4Q2PZ37AUB_polar_point (a b c d e f x : E4) :
    (∑ j : Fin 8, ∑ k : Fin 4, (S4 j*S2 k)*
      (ip (W2 (W4 a b c d j) e f k) x)^6) =
      23040*(ip a x*ip b x*ip c x*ip d x*ip e x*ip f x) := by
  rw [p4Q2PZ37AUB_factor_signs]
  simp_rw [p4Q2PZ37AUB_inner_point]
  norm_num [Fin.sum_univ_succ, p4Q2PZ37AUB_outerVec, p4Q2PZ37AUB_outerSign]
  simp only [inner_add_left, inner_sub_left]
  ring

/-- Self-inner cubic polarization. The two inner signs have already been
eliminated before expanding the remaining eight terms. -/
theorem p4Q2PZ37AUB_polar_self (a b c d e f : E4) :
    (∑ j : Fin 8, ∑ k : Fin 4, (S4 j*S2 k)*
      (ip (W2 (W4 a b c d j) e f k) (W2 (W4 a b c d j) e f k))^3) =
      1536*PS (ip) a b c d e f := by
  rw [p4Q2PZ37AUB_factor_signs]
  simp_rw [p4Q2PZ37AUB_inner_self]
  let P (u : E4) : ℝ :=
    12*(ip u u+ip e e+ip f f)^2*(2*ip e f) +
    24*(ip u u+ip e e+ip f f)*(2*ip u e)*(2*ip u f) +
    12*(2*ip u e)^2*(2*ip e f) +
    12*(2*ip u f)^2*(2*ip e f) + 4*(2*ip e f)^3
  have hExpand (F : E4 → ℝ) :
      (∑ j : Fin 8, S4 j * F (W4 a b c d j)) =
        F (a+b+c+d)-F (a+b+c-d)-F (a+b-c+d)+F (a+b-c-d)-
        F (a-b+c+d)+F (a-b+c-d)+F (a-b-c+d)-F (a-b-c-d) := by
    norm_num [Fin.sum_univ_succ, p4Q2PZ37AUB_outerVec, p4Q2PZ37AUB_outerSign]
    all_goals ring
  change (∑ j : Fin 8, S4 j * P (W4 a b c d j)) = _
  rw [hExpand P]
  dsimp only [P]
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right]
  simp only [real_inner_comm a b, real_inner_comm a c, real_inner_comm a d,
    real_inner_comm b c, real_inner_comm b d, real_inner_comm c d]
  unfold p4Q2PZ37AUB_pairSix
  ring

private theorem p4Q2PZ37AUB_linear_cont (a : E4) :
    Continuous (fun g : G => ip a (V g)) :=
  continuous_const.inner
    (continuous_subtype_val.comp p4Q2PZ37ADU_originalSU2ToSphere_continuous)

private theorem p4Q2PZ37AUB_integrable {f : G → ℝ} (hf : Continuous f) :
    Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37AUB_linear_sixth (a b c d e f : E4) :
    (∫ g : G, ip a (V g)*ip b (V g)*ip c (V g)*ip d (V g)*
      ip e (V g)*ip f (V g) ∂eta) = PS (ip) a b c d e f / 192 := by
  let w (j : Fin 8) (k : Fin 4) := W2 (W4 a b c d j) e f k
  let F (j : Fin 8) (k : Fin 4) : G → ℝ :=
    fun g => (S4 j*S2 k)*(ip (w j k) (V g))^6
  have hi (j : Fin 8) (k : Fin 4) : Integrable (F j k) eta :=
    p4Q2PZ37AUB_integrable (continuous_const.mul ((p4Q2PZ37AUB_linear_cont (w j k)).pow 6))
  have hj (j : Fin 8) : Integrable (fun g : G => ∑ k : Fin 4, F j k g) eta :=
    integrable_finset_sum _ (fun k _hk => hi j k)
  have hp (g : G) : (∑ j : Fin 8, ∑ k : Fin 4, F j k g) =
      23040*(ip a (V g)*ip b (V g)*ip c (V g)*ip d (V g)*ip e (V g)*ip f (V g)) :=
    p4Q2PZ37AUB_polar_point a b c d e f (V g)
  have h :
      23040*(∫ g : G, ip a (V g)*ip b (V g)*ip c (V g)*ip d (V g)*
        ip e (V g)*ip f (V g) ∂eta) = 120*PS (ip) a b c d e f := by
    calc
      _ = ∫ g : G, ∑ j : Fin 8, ∑ k : Fin 4, F j k g ∂eta := by
        simp_rw [hp]
        rw [integral_const_mul]
      _ = ∑ j : Fin 8, ∫ g : G, ∑ k : Fin 4, F j k g ∂eta :=
        integral_finset_sum _ (fun j _hj => hj j)
      _ = ∑ j : Fin 8, ∑ k : Fin 4, ∫ g : G, F j k g ∂eta := by
        apply Finset.sum_congr rfl
        intro j _hj
        exact integral_finset_sum _ (fun k _hk => hi j k)
      _ = (5/64 : ℝ)*(∑ j : Fin 8, ∑ k : Fin 4, (S4 j*S2 k)*(ip (w j k) (w j k))^3) := by
        simp_rw [F, integral_const_mul, p4Q2PZ37AUA_scalar_sixth]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _hk
        ring
      _ = _ := by
        change (5/64 : ℝ)*(∑ j : Fin 8, ∑ k : Fin 4, (S4 j*S2 k)*
          (ip (W2 (W4 a b c d j) e f k) (W2 (W4 a b c d j) e f k))^3) = _
        rw [p4Q2PZ37AUB_polar_self]
        ring
  linarith only [h]

private def p4Q2PZ37AUB_basis (i : Fin 4) : E4 := PiLp.single 2 i (1:ℝ)
private theorem p4Q2PZ37AUB_basis_eval (i : Fin 4) (x : E4) :
    ip (p4Q2PZ37AUB_basis i) x = x i := by
  simpa using (EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1:ℝ) x)
private theorem p4Q2PZ37AUB_basis_inner (i j : Fin 4) :
    ip (p4Q2PZ37AUB_basis i) (p4Q2PZ37AUB_basis j) = if i = j then (1:ℝ) else 0 := by
  rw [p4Q2PZ37AUB_basis_eval]
  simp [p4Q2PZ37AUB_basis, PiLp.single_apply]

theorem p4Q2PZ37AUB_coordinate_sixth (i j k l m n : Fin 4) :
    (∫ g : G, V g i*V g j*V g k*V g l*V g m*V g n ∂eta) =
      PS (fun x y : Fin 4 => if x = y then (1:ℝ) else 0) i j k l m n / 192 := by
  have h := p4Q2PZ37AUB_linear_sixth (p4Q2PZ37AUB_basis i) (p4Q2PZ37AUB_basis j)
    (p4Q2PZ37AUB_basis k) (p4Q2PZ37AUB_basis l) (p4Q2PZ37AUB_basis m) (p4Q2PZ37AUB_basis n)
  simp only [p4Q2PZ37AUB_pairSix, p4Q2PZ37AUB_basis_inner] at h
  unfold p4Q2PZ37AUB_pairSix
  simpa only [p4Q2PZ37AUB_basis_eval] using h

theorem p4Q2PZ37AUB_relative_sixth (a b c d e f : G) :
    (∫ u : G, chi (a⁻¹*u)*chi (b⁻¹*u)*chi (c⁻¹*u)*chi (d⁻¹*u)*
      chi (e⁻¹*u)*chi (f⁻¹*u) ∂eta) =
      PS (fun x y : G => chi (x⁻¹*y)) a b c d e f / 192 := by
  simpa only [p4Q2PZ37AUB_pairSix, p4Q2PZ37ATU_relative_inner] using
    (p4Q2PZ37AUB_linear_sixth (V a) (V b) (V c) (V d) (V e) (V f))

def p4Q2PZ37AUB_sixProduct (F : Fin 6 → ℝ) : ℝ :=
  F 0*F 1*F 2*F 3*F 4*F 5

theorem p4Q2PZ37AUB_incoming_pair (H : ℕ) {s t v : Vtx H}
    (p : Pth H s v) (q : Pth H t v) (A : Cfg H 2) :
    Ch H (Join H p (Rev H q)) A = ip (V (Hol H A p)) (V (Hol H A q)) := by
  unfold p4Q2PZ37ATV_char
  rw [p4Q2PZ37ATV_hol_join,p4Q2PZ37ATV_hol_rev,
    p4Q2PZ37ATU_incoming_relative,p4Q2PZ37ATU_relative_inner]

/-- A single actual vertex Haar integral; the six paths have the same
terminal vertex. Each output pairing joins one path with the reverse of
another. Neither independence nor a link-integral interpretation is used. -/
theorem p4Q2PZ37AUB_incoming_six_closed (H : ℕ) (v : Vtx H)
    (s : Fin 6 → Vtx H) (p : ∀ i : Fin 6, Pth H (s i) v)
    (hs : ∀ i, s i ≠ v) (A : Cfg H 2) :
    VA H v (fun B => p4Q2PZ37AUB_sixProduct (fun i => Ch H (p i) B)) A =
      PS (fun i j : Fin 6 => Ch H (Join H (p i) (Rev H (p j))) A) 0 1 2 3 4 5 / 192 := by
  let a (i : Fin 6) := V (Hol H A (p i))
  have h (u : G) (i : Fin 6) : Ch H (p i) (Act H v u A) = ip (a i) (V u) := by
    unfold p4Q2PZ37ATV_char
    rw [p4Q2PZ37ATV_incoming H (p i) (hs i) u A,
      p4Q2PZ37ATU_incoming_relative,p4Q2PZ37ATU_relative_inner]
  have hp (i j : Fin 6) : Ch H (Join H (p i) (Rev H (p j))) A = ip (a i) (a j) :=
    p4Q2PZ37AUB_incoming_pair H (p i) (p j) A
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ u : G, ip (a 0) (V u)*ip (a 1) (V u)*ip (a 2) (V u)*
      ip (a 3) (V u)*ip (a 4) (V u)*ip (a 5) (V u) ∂eta := by
        apply integral_congr_ae
        apply ae_of_all
        intro u
        simp only [p4Q2PZ37AUB_sixProduct,h]
    _ = _ := by
      rw [p4Q2PZ37AUB_linear_sixth]
      simp only [p4Q2PZ37AUB_pairSix,hp]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_pairSix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_pairSix_diag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_polar_point
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_polar_self
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_linear_sixth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_coordinate_sixth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_relative_sixth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_sixProduct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_incoming_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_incoming_six_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_outerVec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_outerSign
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_innerVec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUB_innerSign
