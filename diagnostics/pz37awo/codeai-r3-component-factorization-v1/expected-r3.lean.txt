import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWorldsheetComponentsV5_PZ37AWN
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

/-! Exact mixed Haar/Dirac moment factorization for the genuine connected
components of AWN. Each factor depends only on its actual physical edge
support. Independence is derived from the original product measure. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "eta" => normalizedCompactHaar G
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "Hol" => periodicHypercubicPlaquetteHolonomy
local notation "Step" => periodicHypercubicBoundaryStep
local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity
local notation "Mu" => p4Q2PZ37AWH_measure
local notation "LinkMu" => p4Q2PZ37AWH_linkMeasure
local notation "MM" => p4Q2PZ37AWK_moment
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Comps" => p4Q2PZ37AWN_components
local notation "Restr" => p4Q2PZ37AWN_restrict
local notation "Edges" => p4Q2PZ37AWN_edgeSupport

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AWH_link_probability p4Q2PZ37AWH_measure_probability

variable {n : ℕ} [hn : NeZero n]

def p4Q2PZ37AWO_integrand (m : Plaquette n → ℕ) (U : Edge n → G) : ℝ :=
  ∏ p : Plaquette n, chi (Hol U p) ^ m p

local notation "F" => p4Q2PZ37AWO_integrand

def p4Q2PZ37AWO_depends (E : Finset (Edge n)) (f : (Edge n → G) → ℝ) : Prop :=
  ∀ U V : Edge n → G, (∀ e ∈ E, U e = V e) → f U = f V

local notation "Depends" => p4Q2PZ37AWO_depends

def p4Q2PZ37AWO_extend (E : Finset (Edge n)) (x : E → G) : Edge n → G :=
  fun e => if h : e ∈ E then x ⟨e,h⟩ else 1

local notation "Extend" => p4Q2PZ37AWO_extend

omit hn in
theorem p4Q2PZ37AWO_slot_positive [NeZero n] (p : Plaquette n) (j : Fin 4) :
    0 < BM p (Step n p j).edge := by
  unfold p4Q2PZ37AWK_boundaryMultiplicity
  exact Fintype.card_pos_iff.mpr ⟨⟨j, rfl⟩⟩

theorem p4Q2PZ37AWO_holonomy_congr (p : Plaquette n) (U V : Edge n → G)
    (h : ∀ e : Edge n, 0 < BM p e → U e = V e) : Hol U p = Hol V p := by
  have hs (j : Fin 4) : periodicHypercubicStepValue U (Step n p j) =
      periodicHypercubicStepValue V (Step n p j) := by
    unfold periodicHypercubicStepValue
    have he := h (Step n p j).edge (p4Q2PZ37AWO_slot_positive p j)
    rw [he]
  unfold periodicHypercubicPlaquetteHolonomy
  rw [hs 0, hs 1, hs 2, hs 3]

theorem p4Q2PZ37AWO_integrand_cont (m : Plaquette n → ℕ) :
    Continuous (F m) := by
  unfold p4Q2PZ37AWO_integrand
  exact continuous_finset_prod _ (fun p _ => (p4Q2PZ37AWJ_face_cont p).pow (m p))

theorem p4Q2PZ37AWO_component_depends (m : Plaquette n → ℕ)
    (c : Finset (Plaquette n)) : Depends (Edges c) (F (Restr m c)) := by
  intro U V h
  unfold p4Q2PZ37AWO_integrand
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p ∈ c
  · have hh : Hol U p = Hol V p := p4Q2PZ37AWO_holonomy_congr p U V (fun e he =>
      h e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, ⟨p, hp, he⟩⟩))
    rw [hh]
  · simp [p4Q2PZ37AWN_restrict, hp]

omit hn in
theorem p4Q2PZ37AWO_extend_cont [NeZero n] (E : Finset (Edge n)) :
    Continuous (Extend E) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ E
  · simpa only [p4Q2PZ37AWO_extend, dif_pos he] using
      (continuous_apply (⟨e, he⟩ : E) : Continuous (fun x : E → G => x ⟨e, he⟩))
  · simpa only [p4Q2PZ37AWO_extend, dif_neg he] using
      (continuous_const : Continuous (fun _ : E → G => (1 : G)))

omit hn in
theorem p4Q2PZ37AWO_factor_through [NeZero n] (E : Finset (Edge n))
    (f : (Edge n → G) → ℝ) (hf : Depends E f) :
    f = fun U => f (Extend E (fun e : E => U e)) := by
  funext U
  apply hf
  intro e he
  simp [p4Q2PZ37AWO_extend, he]

theorem p4Q2PZ37AWO_coordinate_indep (S : Finset (Edge n)) (A : Edge n → G) :
    iIndepFun (fun e (U : Edge n → G) => U e) (Mu S A) := by
  unfold p4Q2PZ37AWH_measure
  exact iIndepFun_pi (μ := fun e : Edge n => LinkMu S A e)
    (X := fun _ : Edge n => (id : G → G)) (fun _ => measurable_id.aemeasurable)

theorem p4Q2PZ37AWO_indep_of_disjoint (S : Finset (Edge n)) (A : Edge n → G)
    (E T : Finset (Edge n)) (hET : Disjoint E T)
    (f g : (Edge n → G) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Depends E f) (hgd : Depends T g) : IndepFun f g (Mu S A) := by
  have h := iIndepFun.indepFun_finset E T hET
    (p4Q2PZ37AWO_coordinate_indep S A) (fun e => measurable_pi_apply e)
  have h' := h.comp (φ := f ∘ Extend E) (ψ := g ∘ Extend T)
    (hf.comp (p4Q2PZ37AWO_extend_cont E)).measurable
    (hg.comp (p4Q2PZ37AWO_extend_cont T)).measurable
  have hfe := p4Q2PZ37AWO_factor_through E f hfd
  have hge := p4Q2PZ37AWO_factor_through T g hgd
  change IndepFun (fun U => f (Extend E (fun e : E => U e)))
    (fun U => g (Extend T (fun e : T => U e))) (Mu S A) at h'
  rw [← hfe, ← hge] at h'
  exact h'

theorem p4Q2PZ37AWO_integral_disjoint (S : Finset (Edge n)) (A : Edge n → G)
    (E T : Finset (Edge n)) (hET : Disjoint E T)
    (f g : (Edge n → G) → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Depends E f) (hgd : Depends T g) :
    (∫ U, f U * g U ∂Mu S A) = (∫ U, f U ∂Mu S A) * (∫ U, g U ∂Mu S A) := by
  exact IndepFun.integral_fun_mul_eq_mul_integral
    (p4Q2PZ37AWO_indep_of_disjoint S A E T hET f g hf hg hfd hgd)
    hf.aestronglyMeasurable hg.aestronglyMeasurable

theorem p4Q2PZ37AWO_product_depends (m : Plaquette n → ℕ)
    (C : Finset (Finset (Plaquette n))) :
    Depends (C.biUnion Edges) (fun U => ∏ c ∈ C, F (Restr m c) U) := by
  intro U V h
  apply Finset.prod_congr rfl
  intro c hc
  apply p4Q2PZ37AWO_component_depends m c U V
  intro e he
  exact h e (Finset.mem_biUnion.mpr ⟨c, hc, he⟩)

theorem p4Q2PZ37AWO_product_cont (m : Plaquette n → ℕ)
    (C : Finset (Finset (Plaquette n))) :
    Continuous (fun U => ∏ c ∈ C, F (Restr m c) U) := by
  exact continuous_finset_prod _ (fun c _ => p4Q2PZ37AWO_integrand_cont (Restr m c))

theorem p4Q2PZ37AWO_component_integrals (m : Plaquette n → ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) (C : Finset (Finset (Plaquette n)))
    (hC : C ⊆ Comps m) :
    (∫ U, (∏ c ∈ C, F (Restr m c) U) ∂Mu S A) =
      ∏ c ∈ C, MM (Restr m c) S A := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert c C hc ih =>
    have hc' : c ∈ Comps m := hC (Finset.mem_insert_self _ _)
    have hC' : C ⊆ Comps m := fun d hd => hC (Finset.mem_insert_of_mem hd)
    have hd : Disjoint (Edges c) (C.biUnion Edges) := by
      apply (Finset.disjoint_biUnion_right _ _ _).2
      intro d hdm
      exact p4Q2PZ37AWN_edge_support_disjoint m c d hc' (hC' hdm)
        (fun h => hc (by simpa only [h] using hdm))
    simp only [Finset.prod_insert hc]
    rw [p4Q2PZ37AWO_integral_disjoint S A (Edges c) (C.biUnion Edges) hd
      (F (Restr m c)) (fun U => ∏ d ∈ C, F (Restr m d) U)
      (p4Q2PZ37AWO_integrand_cont (Restr m c)) (p4Q2PZ37AWO_product_cont m C)
      (p4Q2PZ37AWO_component_depends m c) (p4Q2PZ37AWO_product_depends m C)]
    change (MM (Restr m c) S A) *
      (∫ U, (∏ d ∈ C, F (Restr m d) U) ∂Mu S A) =
        MM (Restr m c) S A * ∏ d ∈ C, MM (Restr m d) S A
    rw [ih hC']

theorem p4Q2PZ37AWO_integrand_decomposition (m : Plaquette n → ℕ) (U : Edge n → G) :
    F m U = ∏ c ∈ Comps m, F (Restr m c) U := by
  unfold p4Q2PZ37AWO_integrand
  calc
    _ = ∏ p : Plaquette n, chi (Hol U p) ^ (∑ c ∈ Comps m, Restr m c p) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [p4Q2PZ37AWN_restrict_sum]
    _ = ∏ p : Plaquette n, ∏ c ∈ Comps m, chi (Hol U p) ^ Restr m c p := by
      apply Finset.prod_congr rfl
      intro p _
      exact (Finset.prod_pow_eq_pow_sum (Comps m) (fun c => Restr m c p)
        (chi (Hol U p))).symm
    _ = _ := Finset.prod_comm

theorem p4Q2PZ37AWO_moment_factorization (m : Plaquette n → ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    MM m S A = ∏ c ∈ Comps m, MM (Restr m c) S A := by
  calc
    MM m S A = ∫ U, F m U ∂Mu S A := rfl
    _ = ∫ U, (∏ c ∈ Comps m, F (Restr m c) U) ∂Mu S A :=
      integral_congr_ae (Filter.Eventually.of_forall (p4Q2PZ37AWO_integrand_decomposition m))
    _ = _ := p4Q2PZ37AWO_component_integrals m S A (Comps m) (fun _ h => h)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_integrand
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_depends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_slot_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_holonomy_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_integrand_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_component_depends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_extend_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_factor_through
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_coordinate_indep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_indep_of_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_integral_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_product_depends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_product_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_component_integrals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_integrand_decomposition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWO_moment_factorization
