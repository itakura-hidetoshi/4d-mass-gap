import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineProductHaarBoundaryV5_PZ37AWH
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Exact finite moments of the original signed SU(2) plaquette character.
The representation is the AUJ real-four left action. For each plaquette
copy its four boundary occurrences are retained; inverse traversal swaps
row and column indices. Occurrences sharing a physical link are grouped
before Haar integration, including repeated occurrences on small tori.
No support cut is imposed on the resulting tensor coefficients.
The character product moment is finite, not an infinite Wilson expansion. -/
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
local notation "M" => p4Q2PZ37AUJ_coeff
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUJ_project
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Step" => periodicHypercubicBoundaryStep
local notation "Hol" => periodicHypercubicPlaquetteHolonomy
local notation "LinkMu" => p4Q2PZ37AWH_linkMeasure
local notation "Mu" => p4Q2PZ37AWH_measure

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AWH_link_probability p4Q2PZ37AWH_measure_probability

abbrev p4Q2PZ37AWI_Chain := Fin 4 × Fin 4 × Fin 4
local notation "Chain" => p4Q2PZ37AWI_Chain

def p4Q2PZ37AWI_row (x : Chain) (k : Fin 4) : Fin 4 :=
  match k.val with
  | 0 => 0
  | 1 => x.2.2
  | 2 => x.2.1
  | _ => x.1

def p4Q2PZ37AWI_col (x : Chain) (k : Fin 4) : Fin 4 :=
  match k.val with
  | 0 => x.2.2
  | 1 => x.2.1
  | 2 => x.1
  | _ => 0

local notation "Row" => p4Q2PZ37AWI_row
local notation "Col" => p4Q2PZ37AWI_col

theorem p4Q2PZ37AWI_char_four (g : Fin 4 → G) :
    chi (g 0 * g 1 * g 2 * g 3) =
      ∑ x : Chain, ∏ k : Fin 4, M (g k) (Row x k) (Col x k) := by
  calc
    _ = M (g 0 * g 1 * g 2 * g 3) 0 0 :=
      (p4Q2PZ37AUJ_coeff_diag _ 0).symm
    _ = ∑ c : Fin 4, (∑ b : Fin 4, (∑ a : Fin 4,
        M (g 0) 0 a * M (g 1) a b) * M (g 2) b c) * M (g 3) c 0 := by
      simp_rw [p4Q2PZ37AUJ_coeff_mul]
    _ = _ := by
      simp_rw [Fintype.sum_prod_type,Fin.prod_univ_four,
        p4Q2PZ37AWI_row,p4Q2PZ37AWI_col,Finset.sum_mul]

section Incidence
variable {n : ℕ}

def p4Q2PZ37AWI_signedRow (p : Plaquette n) (x : Chain) (k : Fin 4) : Fin 4 :=
  match (Step n p k).orientation with
  | .forward => Row x k
  | .backward => Col x k

def p4Q2PZ37AWI_signedCol (p : Plaquette n) (x : Chain) (k : Fin 4) : Fin 4 :=
  match (Step n p k).orientation with
  | .forward => Col x k
  | .backward => Row x k

local notation "SR" => p4Q2PZ37AWI_signedRow
local notation "SC" => p4Q2PZ37AWI_signedCol

theorem p4Q2PZ37AWI_signed_coeff (p : Plaquette n) (x : Chain)
    (k : Fin 4) (U : Edge n → G) :
    M (periodicHypercubicStepValue U (Step n p k)) (Row x k) (Col x k) =
      M (U (Step n p k).edge) (SR p x k) (SC p x k) := by
  unfold periodicHypercubicStepValue p4Q2PZ37AWI_signedRow p4Q2PZ37AWI_signedCol
  cases (Step n p k).orientation
  · rfl
  · exact p4Q2PZ37AUJ_coeff_inv _ _ _

theorem p4Q2PZ37AWI_plaquette_char (p : Plaquette n) (U : Edge n → G) :
    chi (Hol U p) =
      ∑ x : Chain, ∏ k : Fin 4,
        M (U (Step n p k).edge) (SR p x k) (SC p x k) := by
  unfold periodicHypercubicPlaquetteHolonomy
  calc
    _ = ∑ x : Chain, ∏ k : Fin 4,
        M (periodicHypercubicStepValue U (Step n p k)) (Row x k) (Col x k) :=
      p4Q2PZ37AWI_char_four (fun k => periodicHypercubicStepValue U (Step n p k))
    _ = _ := by
      simp_rw [p4Q2PZ37AWI_signed_coeff]

variable {T : Type}

/-- An occurrence includes the plaquette copy, not just its physical edge. -/
def p4Q2PZ37AWI_edgeOf (C : T → Plaquette n) (o : T × Fin 4) : Edge n :=
  (Step n (C o.1) o.2).edge

local notation "EdgeOf" => p4Q2PZ37AWI_edgeOf

abbrev p4Q2PZ37AWI_Fiber (C : T → Plaquette n) (e : Edge n) :=
  {o : T × Fin 4 // EdgeOf C o = e}

local notation "Fiber" => p4Q2PZ37AWI_Fiber

def p4Q2PZ37AWI_monomial [Fintype T] (C : T → Plaquette n)
    (x : T → Chain) (U : Edge n → G) : ℝ :=
  ∏ o : T × Fin 4, M (U (EdgeOf C o)) (SR (C o.1) (x o.1) o.2)
    (SC (C o.1) (x o.1) o.2)

local notation "Mono" => p4Q2PZ37AWI_monomial

theorem p4Q2PZ37AWI_product_char [Fintype T]
    (C : T → Plaquette n) (U : Edge n → G) :
    (∏ t : T, chi (Hol U (C t))) = ∑ x : T → Chain, Mono C x U := by
  simp_rw [p4Q2PZ37AWI_plaquette_char]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [p4Q2PZ37AWI_monomial,Fintype.prod_prod_type,p4Q2PZ37AWI_edgeOf]

def p4Q2PZ37AWI_degree [Fintype T] (C : T → Plaquette n) (e : Edge n) : ℕ :=
  Fintype.card (Fiber C e)

local notation "Deg" => p4Q2PZ37AWI_degree

def p4Q2PZ37AWI_enum [Fintype T] (C : T → Plaquette n) (e : Edge n) :
    Fin (Deg C e) ≃ Fiber C e :=
  (Fintype.equivFin (Fiber C e)).symm

local notation "Enum" => p4Q2PZ37AWI_enum

def p4Q2PZ37AWI_rowWord [Fintype T] (C : T → Plaquette n)
    (x : T → Chain) (e : Edge n) : Word (Deg C e) :=
  fun k => let o := ((Enum C e) k).1
           SR (C o.1) (x o.1) o.2

def p4Q2PZ37AWI_colWord [Fintype T] (C : T → Plaquette n)
    (x : T → Chain) (e : Edge n) : Word (Deg C e) :=
  fun k => let o := ((Enum C e) k).1
           SC (C o.1) (x o.1) o.2

local notation "RW" => p4Q2PZ37AWI_rowWord
local notation "CW" => p4Q2PZ37AWI_colWord

theorem p4Q2PZ37AWI_tensor_fiber [Fintype T]
    (C : T → Plaquette n) (x : T → Chain) (e : Edge n) (g : G) :
    R (Deg C e) g (RW C x e) (CW C x e) =
      ∏ o : Fiber C e, M g (SR (C o.1.1) (x o.1.1) o.1.2)
        (SC (C o.1.1) (x o.1.1) o.1.2) := by
  unfold p4Q2PZ37AUJ_tensor
  exact Fintype.prod_equiv (Enum C e) _ _ (fun _ => rfl)

theorem p4Q2PZ37AWI_factor_tensor [NeZero n] [Fintype T]
    (C : T → Plaquette n) (x : T → Chain) (U : Edge n → G) :
    Mono C x U =
      ∏ e : Edge n, R (Deg C e) (U e) (RW C x e) (CW C x e) := by
  unfold p4Q2PZ37AWI_monomial
  rw [← Fintype.prod_fiberwise (EdgeOf C)]
  apply Finset.prod_congr rfl
  intro e _
  rw [p4Q2PZ37AWI_tensor_fiber]
  apply Finset.prod_congr rfl
  intro o _
  rw [o.property]

theorem p4Q2PZ37AWI_monomial_cont [Fintype T]
    (C : T → Plaquette n) (x : T → Chain) :
    Continuous (Mono C x) := by
  unfold p4Q2PZ37AWI_monomial
  exact continuous_finset_prod _ (fun o _ =>
    (p4Q2PZ37AUJ_coeff_cont _ _).comp (continuous_apply (EdgeOf C o)))

/-- The unprojected word-pair weight. AWH integrates supported coefficients;
this is the separate exact unrestricted plaquette coefficient moment. -/
def p4Q2PZ37AWI_weight [Fintype T]
    (C : T → Plaquette n) (x : T → Chain) (S : Finset (Edge n))
    (A : Edge n → G) (e : Edge n) : ℝ :=
  if e ∈ S then P (Deg C e) (RW C x e) (CW C x e)
  else R (Deg C e) (A e) (RW C x e) (CW C x e)

local notation "Weight" => p4Q2PZ37AWI_weight

theorem p4Q2PZ37AWI_link_integral [Fintype T]
    (C : T → Plaquette n) (x : T → Chain) (S : Finset (Edge n))
    (A : Edge n → G) (e : Edge n) :
    (∫ g : G, R (Deg C e) g (RW C x e) (CW C x e) ∂LinkMu S A e) =
      Weight C x S A e := by
  by_cases he : e ∈ S
  · simp only [p4Q2PZ37AWH_linkMeasure,p4Q2PZ37AWI_weight,if_pos he,p4Q2PZ37AUJ_project]
  · simp only [p4Q2PZ37AWH_linkMeasure,p4Q2PZ37AWI_weight,if_neg he]
    exact integral_dirac _ _

theorem p4Q2PZ37AWI_monomial_integral [NeZero n] [Fintype T]
    (C : T → Plaquette n) (x : T → Chain) (S : Finset (Edge n))
    (A : Edge n → G) :
    (∫ U : Edge n → G, Mono C x U ∂Mu S A) =
      ∏ e : Edge n, Weight C x S A e := by
  simp_rw [p4Q2PZ37AWI_factor_tensor]
  unfold p4Q2PZ37AWH_measure
  calc
    _ = ∏ e : Edge n, (∫ g : G, R (Deg C e) g (RW C x e) (CW C x e) ∂LinkMu S A e) :=
      integral_fintype_prod_eq_prod (E := fun _ : Edge n => G) (μ := LinkMu S A)
        (fun e g => R (Deg C e) g (RW C x e) (CW C x e))
    _ = _ := Finset.prod_congr rfl (fun e _ => p4Q2PZ37AWI_link_integral C x S A e)

/-- Every finite product of true signed plaquette characters has the exact
unprojected tensor Haar/Dirac moment expansion. -/
theorem p4Q2PZ37AWI_character_moment [NeZero n] [Fintype T]
    (C : T → Plaquette n) (S : Finset (Edge n)) (A : Edge n → G) :
    (∫ U : Edge n → G, (∏ t : T, chi (Hol U (C t))) ∂Mu S A) =
      ∑ x : T → Chain, ∏ e : Edge n, Weight C x S A e := by
  simp_rw [p4Q2PZ37AWI_product_char]
  rw [integral_finset_sum _ (fun x _ =>
    (p4Q2PZ37AWI_monomial_cont C x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro x _
  exact p4Q2PZ37AWI_monomial_integral C x S A

theorem p4Q2PZ37AWI_odd_internal_zero [NeZero n] [Fintype T]
    (C : T → Plaquette n) (S : Finset (Edge n)) (A : Edge n → G)
    (e : Edge n) (he : e ∈ S) (ho : Odd (Deg C e)) :
    (∫ U : Edge n → G, (∏ t : T, chi (Hol U (C t))) ∂Mu S A) = 0 := by
  rw [p4Q2PZ37AWI_character_moment]
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  simp only [p4Q2PZ37AWI_weight,if_pos he,p4Q2PZ37AUJ_project_odd _ ho,Matrix.zero_apply]

end Incidence
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_Chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_col
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_char_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_signedRow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_signedCol
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_signed_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_plaquette_char
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_edgeOf
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_Fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_monomial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_product_char
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_enum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_rowWord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_colWord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_tensor_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_factor_tensor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_monomial_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_link_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_monomial_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_character_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWI_odd_internal_zero
