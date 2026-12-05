import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonExponentialSeriesV5_PZ37AWJ
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Exact multiplicity descent of the original signed Wilson exponential
series. Counts refer to actual ordered plaquette occurrences and all four
boundary slots, including repeated physical links. The grouped coefficient
uses the exact finite fiber cardinal, not an assumed multinomial formula.
No volume-uniform estimate or continuum limit is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "eta" => normalizedCompactHaar G
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Hol" => periodicHypercubicPlaquetteHolonomy
local notation "Step" => periodicHypercubicBoundaryStep
local notation "Mu" => p4Q2PZ37AWH_measure
local notation "TM" => p4Q2PZ37AWJ_tensorMoment
local notation "Deg" => p4Q2PZ37AWI_degree
local notation "Bad" => p4Q2PZ37AWJ_bad
local notation "OC" => p4Q2PZ37AWJ_orderCoefficient
local notation "Total" => p4Q2PZ37AWJ_total
local notation "Action" => p4Q2PZ37AWJ_action

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AWH_link_probability p4Q2PZ37AWH_measure_probability

variable {n k : ℕ}

def p4Q2PZ37AWK_multiplicity (C : Fin k → Plaquette n) (p : Plaquette n) : ℕ :=
  Fintype.card {i : Fin k // C i = p}

local notation "Mult" => p4Q2PZ37AWK_multiplicity

theorem p4Q2PZ37AWK_total_multiplicity [NeZero n] (C : Fin k → Plaquette n) :
    (∑ p : Plaquette n, Mult C p) = k := by
  calc
    _ = ∑ p : Plaquette n, ∑ _i : {i : Fin k // C i = p}, (1 : ℕ) := by
      simp [p4Q2PZ37AWK_multiplicity]
    _ = ∑ _i : Fin k, (1 : ℕ) := Fintype.sum_fiberwise' C (fun _ => (1 : ℕ))
    _ = k := by simp

theorem p4Q2PZ37AWK_product_descends [NeZero n] (C : Fin k → Plaquette n)
    (U : Edge n → G) :
    (∏ i : Fin k, chi (Hol U (C i))) =
      ∏ p : Plaquette n, chi (Hol U p) ^ Mult C p := by
  calc
    _ = ∏ p : Plaquette n, ∏ _i : {i : Fin k // C i = p}, chi (Hol U p) :=
      (Fintype.prod_fiberwise' C (fun p => chi (Hol U p))).symm
    _ = _ := by simp [p4Q2PZ37AWK_multiplicity]

def p4Q2PZ37AWK_boundaryMultiplicity (p : Plaquette n) (e : Edge n) : ℕ :=
  Fintype.card {j : Fin 4 // (Step n p j).edge = e}

local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity

def p4Q2PZ37AWK_degreeEquiv (C : Fin k → Plaquette n) (e : Edge n) :
    p4Q2PZ37AWI_Fiber C e ≃
      Σ i : Fin k, {j : Fin 4 // (Step n (C i) j).edge = e} where
  toFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  invFun x := ⟨(x.1, x.2.1), x.2.2⟩
  left_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    rfl
  right_inv := by
    rintro ⟨i,⟨j,h⟩⟩
    rfl

theorem p4Q2PZ37AWK_degree_by_occurrence (C : Fin k → Plaquette n) (e : Edge n) :
    Deg C e = ∑ i : Fin k, BM (C i) e := by
  unfold p4Q2PZ37AWI_degree
  calc
    _ = Fintype.card (Σ i : Fin k, {j : Fin 4 // (Step n (C i) j).edge = e}) :=
      Fintype.card_congr (p4Q2PZ37AWK_degreeEquiv C e)
    _ = _ := by simp [p4Q2PZ37AWK_boundaryMultiplicity]

def p4Q2PZ37AWK_degree [NeZero n] (m : Plaquette n → ℕ) (e : Edge n) : ℕ :=
  ∑ p : Plaquette n, m p * BM p e

local notation "MD" => p4Q2PZ37AWK_degree

theorem p4Q2PZ37AWK_degree_descends [NeZero n] (C : Fin k → Plaquette n) (e : Edge n) :
    Deg C e = MD (Mult C) e := by
  rw [p4Q2PZ37AWK_degree_by_occurrence]
  calc
    _ = ∑ p : Plaquette n, ∑ _i : {i : Fin k // C i = p}, BM p e :=
      (Fintype.sum_fiberwise' C (fun p => BM p e)).symm
    _ = _ := by simp [p4Q2PZ37AWK_degree, p4Q2PZ37AWK_multiplicity]

def p4Q2PZ37AWK_bad [NeZero n] (S : Finset (Edge n)) (m : Plaquette n → ℕ) : Prop :=
  ∃ e ∈ S, Odd (MD m e)

local notation "MBad" => p4Q2PZ37AWK_bad

theorem p4Q2PZ37AWK_bad_descends [NeZero n] (C : Fin k → Plaquette n)
    (S : Finset (Edge n)) : Bad S C ↔ MBad S (Mult C) := by
  unfold p4Q2PZ37AWJ_bad p4Q2PZ37AWK_bad
  simp only [p4Q2PZ37AWK_degree_descends]

def p4Q2PZ37AWK_moment [NeZero n] (m : Plaquette n → ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  ∫ U : Edge n → G, (∏ p : Plaquette n, chi (Hol U p) ^ m p) ∂Mu S A

local notation "MM" => p4Q2PZ37AWK_moment

theorem p4Q2PZ37AWK_moment_descends [NeZero n] (C : Fin k → Plaquette n)
    (S : Finset (Edge n)) (A : Edge n → G) : TM C S A = MM (Mult C) S A := by
  rw [← p4Q2PZ37AWJ_tensorMoment_eq_integral C S A]
  unfold p4Q2PZ37AWK_moment
  exact integral_congr_ae (Filter.Eventually.of_forall (p4Q2PZ37AWK_product_descends C))

theorem p4Q2PZ37AWK_moment_invariant [NeZero n] (C D : Fin k → Plaquette n)
    (S : Finset (Edge n)) (A : Edge n → G)
    (h : Mult C = Mult D) : TM C S A = TM D S A := by
  rw [p4Q2PZ37AWK_moment_descends, p4Q2PZ37AWK_moment_descends, h]

def p4Q2PZ37AWK_profiles (n : ℕ) [NeZero n] (k : ℕ) : Finset (Plaquette n → ℕ) :=
  (Finset.univ : Finset (Fin k → Plaquette n)).image (fun C => Mult C)

local notation "Profiles" => p4Q2PZ37AWK_profiles

def p4Q2PZ37AWK_fiberCount [NeZero n] (k : ℕ) (m : Plaquette n → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Plaquette n)).filter (fun C => Mult C = m)).card

local notation "FC" => p4Q2PZ37AWK_fiberCount

theorem p4Q2PZ37AWK_profile_mass [NeZero n] (m : Plaquette n → ℕ)
    (hm : m ∈ Profiles n k) : (∑ p : Plaquette n, m p) = k := by
  unfold p4Q2PZ37AWK_profiles at hm
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hm
  exact p4Q2PZ37AWK_total_multiplicity C

theorem p4Q2PZ37AWK_profile_bad_zero [NeZero n] (m : Plaquette n → ℕ)
    (hm : m ∈ Profiles n k) (S : Finset (Edge n)) (A : Edge n → G)
    (hb : MBad S m) : MM m S A = 0 := by
  unfold p4Q2PZ37AWK_profiles at hm
  obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hm
  rw [← p4Q2PZ37AWK_moment_descends C S A]
  exact p4Q2PZ37AWJ_bad_zero C S A ((p4Q2PZ37AWK_bad_descends C S).mpr hb)

theorem p4Q2PZ37AWK_sum_grouped [NeZero n] (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ C : Fin k → Plaquette n, TM C S A) =
      ∑ m ∈ Profiles n k, (FC k m : ℝ) * MM m S A := by
  calc
    _ = ∑ C : Fin k → Plaquette n, MM (Mult C) S A :=
      Finset.sum_congr rfl (fun C _ => p4Q2PZ37AWK_moment_descends C S A)
    _ = ∑ m ∈ Profiles n k,
          ∑ C ∈ (Finset.univ : Finset (Fin k → Plaquette n)) with Mult C = m, MM m S A := by
      symm
      apply Finset.sum_fiberwise_of_maps_to'
      intro C hC
      exact Finset.mem_image.mpr ⟨C,hC,rfl⟩
    _ = _ := by simp [p4Q2PZ37AWK_fiberCount, nsmul_eq_mul]

theorem p4Q2PZ37AWK_sum_grouped_parity [NeZero n] (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∑ C : Fin k → Plaquette n, TM C S A) =
      ∑ m ∈ (Profiles n k).filter (fun m => ¬ MBad S m),
        (FC k m : ℝ) * MM m S A := by
  rw [p4Q2PZ37AWK_sum_grouped, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hb : MBad S m
  · simp [hb, p4Q2PZ37AWK_profile_bad_zero m hm S A hb]
  · simp [hb]

def p4Q2PZ37AWK_coefficient [NeZero n] (beta : ℝ) (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  (beta^k / (Nat.factorial k : ℝ)) *
    ∑ m ∈ (Profiles n k).filter (fun m => ¬ MBad S m),
      (FC k m : ℝ) * MM m S A

local notation "MC" => p4Q2PZ37AWK_coefficient

theorem p4Q2PZ37AWK_coefficient_eq [NeZero n] (beta : ℝ) (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) : MC beta k S A = OC beta k S A := by
  unfold p4Q2PZ37AWK_coefficient p4Q2PZ37AWJ_orderCoefficient
  rw [← p4Q2PZ37AWJ_parity_sum, p4Q2PZ37AWK_sum_grouped_parity]

theorem p4Q2PZ37AWK_absolute_series [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun k => ‖MC beta k S A‖) := by
  simpa only [p4Q2PZ37AWK_coefficient_eq] using
    p4Q2PZ37AWJ_absolute_series beta S A

theorem p4Q2PZ37AWK_hasSum_coefficients [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    HasSum (fun k => MC beta k S A)
      (∫ U : Edge n → G, Real.exp (beta * Total U) ∂Mu S A) := by
  simpa only [p4Q2PZ37AWK_coefficient_eq] using
    p4Q2PZ37AWJ_hasSum_coefficients beta S A

theorem p4Q2PZ37AWK_partition_series [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∫ U : Edge n → G, Real.exp (-beta * Action U) ∂Mu S A) =
      Real.exp (-beta * (Fintype.card (Plaquette n) : ℝ)) *
        ∑' k : ℕ, MC beta k S A := by
  simpa only [p4Q2PZ37AWK_coefficient_eq] using
    p4Q2PZ37AWJ_partition_series beta S A

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_multiplicity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_total_multiplicity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_product_descends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_boundaryMultiplicity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_degreeEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_degree_by_occurrence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_degree_descends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_bad
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_bad_descends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_moment_descends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_moment_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_profiles
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_fiberCount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_profile_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_profile_bad_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_sum_grouped
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_sum_grouped_parity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_coefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_coefficient_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_absolute_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_hasSum_coefficients
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWK_partition_series
