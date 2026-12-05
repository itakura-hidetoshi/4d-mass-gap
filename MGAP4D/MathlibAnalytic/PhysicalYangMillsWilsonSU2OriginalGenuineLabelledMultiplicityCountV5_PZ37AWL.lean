import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineMultiplicityFiberDescentV5_PZ37AWK
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic

/-! Exact labelled-occurrence counting for the original Wilson multiplicity
fibers. Labels retain every plaquette occurrence. A global bijection is
equivalent to a multiplicity profile together with independent bijections
of its actual fibers. No orbit-count formula is assumed. The resulting
factorial weights are for finite-volume degree-grouped coefficients. -/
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
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Mu" => p4Q2PZ37AWH_measure
local notation "Mult" => p4Q2PZ37AWK_multiplicity
local notation "Profiles" => p4Q2PZ37AWK_profiles
local notation "FC" => p4Q2PZ37AWK_fiberCount
local notation "MM" => p4Q2PZ37AWK_moment
local notation "MBad" => p4Q2PZ37AWK_bad
local notation "MC" => p4Q2PZ37AWK_coefficient
local notation "Action" => p4Q2PZ37AWJ_action

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AWH_link_probability p4Q2PZ37AWH_measure_probability

variable {n k : ℕ}

abbrev p4Q2PZ37AWL_Labels (m : Plaquette n → ℕ) :=
  Σ p : Plaquette n, Fin (m p)

local notation "Labels" => p4Q2PZ37AWL_Labels

abbrev p4Q2PZ37AWL_Profile (k : ℕ) (m : Plaquette n → ℕ) :=
  {C : Fin k → Plaquette n // Mult C = m}

local notation "Profile" => p4Q2PZ37AWL_Profile

abbrev p4Q2PZ37AWL_Decoration (m : Plaquette n → ℕ) (C : Profile k m) :=
  ∀ p : Plaquette n, {i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p}

local notation "Decoration" => p4Q2PZ37AWL_Decoration

abbrev p4Q2PZ37AWL_Decorated (k : ℕ) (m : Plaquette n → ℕ) :=
  Σ C : Profile k m, Decoration m C

local notation "Decorated" => p4Q2PZ37AWL_Decorated

def p4Q2PZ37AWL_labelFiberEquiv (m : Plaquette n → ℕ) (p : Plaquette n) :
    {z : Labels m // z.1 = p} ≃ Fin (m p) where
  toFun z := z.2 ▸ z.1.2
  invFun j := ⟨⟨p,j⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨a,j⟩,h⟩
    cases h
    rfl
  right_inv := by
    intro j
    rfl

theorem p4Q2PZ37AWL_label_card [NeZero n] (m : Plaquette n → ℕ) :
    Fintype.card (Labels m) = ∑ p : Plaquette n, m p := by
  change Fintype.card (Σ p : Plaquette n, Fin (m p)) = _
  simp

def p4Q2PZ37AWL_labelEquiv [NeZero n] (m : Plaquette n → ℕ)
    (h : (∑ p : Plaquette n, m p) = k) : Fin k ≃ Labels m :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, p4Q2PZ37AWL_label_card, h])

def p4Q2PZ37AWL_profileOf (m : Plaquette n → ℕ)
    (e : Fin k ≃ Labels m) : Profile k m :=
  ⟨fun i => (e i).1, by
    funext p
    unfold p4Q2PZ37AWK_multiplicity
    simpa using Fintype.card_congr
      ((e.subtypeEquivOfSubtype (p := fun z : Labels m => z.1 = p)).trans
        (p4Q2PZ37AWL_labelFiberEquiv m p))⟩

def p4Q2PZ37AWL_extract (m : Plaquette n → ℕ)
    (e : Fin k ≃ Labels m) : Decorated k m :=
  ⟨p4Q2PZ37AWL_profileOf m e, fun p =>
    e.subtypeEquivOfSubtype (p := fun z : Labels m => z.1 = p)⟩

def p4Q2PZ37AWL_pack (m : Plaquette n → ℕ) (d : Decorated k m) :
    Fin k ≃ Labels m :=
  Equiv.ofFiberEquiv (f := d.1.1) (g := fun z : Labels m => z.1) d.2

theorem p4Q2PZ37AWL_pack_map (m : Plaquette n → ℕ) (d : Decorated k m) (i : Fin k) :
    (p4Q2PZ37AWL_pack m d i).1 = d.1.1 i := by
  exact Equiv.ofFiberEquiv_map d.2 i

theorem p4Q2PZ37AWL_pack_extract (m : Plaquette n → ℕ) (e : Fin k ≃ Labels m) :
    p4Q2PZ37AWL_pack m (p4Q2PZ37AWL_extract m e) = e := by
  apply Equiv.ext
  intro i
  rfl

theorem p4Q2PZ37AWL_pack_injective (m : Plaquette n → ℕ) :
    Function.Injective (p4Q2PZ37AWL_pack (k := k) m) := by
  intro x y h
  rcases x with ⟨C,d⟩
  rcases y with ⟨D,f⟩
  have hc : C = D := by
    apply Subtype.ext
    funext i
    calc
      C.1 i = (p4Q2PZ37AWL_pack m ⟨C,d⟩ i).1 := (p4Q2PZ37AWL_pack_map m ⟨C,d⟩ i).symm
      _ = (p4Q2PZ37AWL_pack m ⟨D,f⟩ i).1 := congrArg (fun e : Fin k ≃ Labels m => (e i).1) h
      _ = D.1 i := p4Q2PZ37AWL_pack_map m ⟨D,f⟩ i
  subst D
  have hd : d = f := by
    funext p
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rcases i with ⟨i,hi⟩
    subst p
    exact congrArg (fun e : Fin k ≃ Labels m => e i) h
  subst f
  rfl

def p4Q2PZ37AWL_decoratedEquiv (k : ℕ) (m : Plaquette n → ℕ) :
    Decorated k m ≃ (Fin k ≃ Labels m) :=
  Equiv.ofBijective (p4Q2PZ37AWL_pack m)
    ⟨p4Q2PZ37AWL_pack_injective m, fun e =>
      ⟨p4Q2PZ37AWL_extract m e, p4Q2PZ37AWL_pack_extract m e⟩⟩

theorem p4Q2PZ37AWL_profiles_iff [NeZero n] (m : Plaquette n → ℕ) :
    m ∈ Profiles n k ↔ (∑ p : Plaquette n, m p) = k := by
  constructor
  · exact p4Q2PZ37AWK_profile_mass m
  · intro h
    let C := p4Q2PZ37AWL_profileOf m (p4Q2PZ37AWL_labelEquiv m h)
    unfold p4Q2PZ37AWK_profiles
    exact Finset.mem_image.mpr ⟨C.1, Finset.mem_univ _, C.2⟩

theorem p4Q2PZ37AWL_profile_card [NeZero n] (k : ℕ) (m : Plaquette n → ℕ) :
    Fintype.card (Profile k m) = FC k m := by
  unfold p4Q2PZ37AWK_fiberCount
  exact Fintype.card_subtype (fun C : Fin k → Plaquette n => Mult C = m)

-- These local instances enumerate the actual fibers; no new hypothesis is used.
local instance (C : Fin k → Plaquette n) (p : Plaquette n) :
    DecidableEq {i : Fin k // C i = p} := Classical.decEq _

local instance (m : Plaquette n → ℕ) (p : Plaquette n) :
    DecidableEq {z : Labels m // z.1 = p} := Classical.decEq _

local instance (m : Plaquette n → ℕ) (p : Plaquette n) :
    Fintype {z : Labels m // z.1 = p} :=
  Fintype.ofEquiv (Fin (m p)) (p4Q2PZ37AWL_labelFiberEquiv m p).symm

-- Explicit dependent finite-type family for Sigma cardinality.
local instance awlDecorationFintype [NeZero n] (m : Plaquette n → ℕ)
    (C : Profile k m) : Fintype (Decoration m C) := by
  change Fintype (∀ p : Plaquette n,
    {i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p})
  infer_instance

local instance awlDecoratedFintype [NeZero n] (k : ℕ)
    (m : Plaquette n → ℕ) : Fintype (Decorated k m) :=
  @Sigma.instFintype (Profile k m) (fun C => Decoration m C)
    (fun C => awlDecorationFintype m C) inferInstance

theorem p4Q2PZ37AWL_decoration_card [NeZero n] (m : Plaquette n → ℕ) (C : Profile k m) :
    Fintype.card (Decoration m C) = ∏ p : Plaquette n, Nat.factorial (m p) := by
  let B : Plaquette n → Type := fun p =>
    {i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p}
  let d : DecidableEq (Plaquette n) := inferInstance
  let f : Fintype (Plaquette n) := inferInstance
  let g : ∀ p : Plaquette n, Fintype (B p) := fun p => by
    change Fintype ({i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p})
    infer_instance
  calc
    _ = @Fintype.card (∀ p, B p) (@Pi.instFintype (Plaquette n) B d f g) :=
      congrArg (fun t : Fintype (Decoration m C) => @Fintype.card _ t)
        (Subsingleton.elim _ _)
    _ = ∏ p : Plaquette n, @Fintype.card (B p) (g p) :=
      @Fintype.card_pi (ι := Plaquette n) (α := B) d f g
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      have hc : Fintype.card {i : Fin k // C.1 i = p} = m p := congrFun C.2 p
      have hl : Fintype.card {z : Labels m // z.1 = p} = m p := by
        simpa using Fintype.card_congr (p4Q2PZ37AWL_labelFiberEquiv m p)
      let e := Fintype.equivOfCardEq (hc.trans hl.symm)
      let I : Type := {i : Fin k // C.1 i = p}
      let J : Type := {z : Labels m // z.1 = p}
      let di : DecidableEq I := Classical.decEq _
      let dj : DecidableEq J := Classical.decEq _
      let fi : Fintype I := by
        change Fintype {i : Fin k // C.1 i = p}
        infer_instance
      let fj : Fintype J := by
        change Fintype {z : Labels m // z.1 = p}
        infer_instance
      have hi : @Fintype.card I fi = m p := by
        calc
          _ = Fintype.card {i : Fin k // C.1 i = p} :=
            congrArg (fun t : Fintype I => @Fintype.card I t) (Subsingleton.elim _ _)
          _ = _ := hc
      calc
        _ = @Fintype.card (I ≃ J) (@Equiv.instFintype I J di dj fi fj) :=
          congrArg (fun t : Fintype (I ≃ J) => @Fintype.card _ t) (Subsingleton.elim _ _)
        _ = Nat.factorial (@Fintype.card I fi) :=
          @Fintype.card_equiv I J di dj fi fj e
        _ = _ := congrArg Nat.factorial hi

theorem p4Q2PZ37AWL_decorated_card [NeZero n] (k : ℕ) (m : Plaquette n → ℕ) :
    Fintype.card (Decorated k m) =
      FC k m * ∏ p : Plaquette n, Nat.factorial (m p) := by
  change Fintype.card (Σ C : Profile k m, Decoration m C) = _
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _C : Profile k m, ∏ p : Plaquette n, Nat.factorial (m p) :=
      Finset.sum_congr rfl (fun C _ => p4Q2PZ37AWL_decoration_card m C)
    _ = _ := by simp [p4Q2PZ37AWL_profile_card]

theorem p4Q2PZ37AWL_factorial_count [NeZero n] (m : Plaquette n → ℕ)
    (h : (∑ p : Plaquette n, m p) = k) :
    FC k m * (∏ p : Plaquette n, Nat.factorial (m p)) = Nat.factorial k := by
  calc
    _ = Fintype.card (Decorated k m) := (p4Q2PZ37AWL_decorated_card k m).symm
    _ = Fintype.card (Fin k ≃ Labels m) := Fintype.card_congr (p4Q2PZ37AWL_decoratedEquiv k m)
    _ = Nat.factorial k := by
      rw [Fintype.card_equiv (p4Q2PZ37AWL_labelEquiv m h), Fintype.card_fin]

theorem p4Q2PZ37AWL_multinomial_count [NeZero n] (m : Plaquette n → ℕ)
    (h : (∑ p : Plaquette n, m p) = k) :
    FC k m = Nat.multinomial Finset.univ m := by
  have hp : (∏ p : Plaquette n, Nat.factorial (m p)) ≠ 0 := by positivity
  apply (Nat.mul_right_inj hp).mp
  calc
    _ = Nat.factorial k := (mul_comm _ _).trans (p4Q2PZ37AWL_factorial_count m h)
    _ = _ := by rw [Nat.multinomial_spec, h]

theorem p4Q2PZ37AWL_factorial_weight [NeZero n] (beta : ℝ) (m : Plaquette n → ℕ)
    (hm : m ∈ Profiles n k) :
    (beta^k / (Nat.factorial k : ℝ)) * (FC k m : ℝ) =
      beta^k / ∏ p : Plaquette n, (Nat.factorial (m p) : ℝ) := by
  have h : (∑ p : Plaquette n, m p) = k := p4Q2PZ37AWK_profile_mass m hm
  have hc : (FC k m : ℝ) * (∏ p : Plaquette n, (Nat.factorial (m p) : ℝ)) =
      (Nat.factorial k : ℝ) := by
    exact_mod_cast p4Q2PZ37AWL_factorial_count m h
  have hp : (∏ p : Plaquette n, (Nat.factorial (m p) : ℝ)) ≠ 0 := by positivity
  have hk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff hp).2
  calc
    _ = (beta^k / (Nat.factorial k : ℝ)) *
        ((FC k m : ℝ) * ∏ p : Plaquette n, (Nat.factorial (m p) : ℝ)) := mul_assoc _ _ _
    _ = _ := by rw [hc, div_mul_cancel₀ _ hk]

def p4Q2PZ37AWL_coefficient [NeZero n] (beta : ℝ) (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  ∑ m ∈ (Profiles n k).filter (fun m => ¬ MBad S m),
    (beta^k / ∏ p : Plaquette n, (Nat.factorial (m p) : ℝ)) * MM m S A

local notation "WC" => p4Q2PZ37AWL_coefficient

theorem p4Q2PZ37AWL_coefficient_eq [NeZero n] (beta : ℝ) (k : ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) : WC beta k S A = MC beta k S A := by
  unfold p4Q2PZ37AWL_coefficient p4Q2PZ37AWK_coefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← mul_assoc, p4Q2PZ37AWL_factorial_weight beta m (Finset.mem_filter.mp hm).1]

theorem p4Q2PZ37AWL_absolute_series [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    Summable (fun k => ‖WC beta k S A‖) := by
  simpa only [p4Q2PZ37AWL_coefficient_eq] using p4Q2PZ37AWK_absolute_series beta S A

theorem p4Q2PZ37AWL_partition_series [NeZero n] (beta : ℝ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    (∫ U : Edge n → G, Real.exp (-beta * Action U) ∂Mu S A) =
      Real.exp (-beta * (Fintype.card (Plaquette n) : ℝ)) *
        ∑' k : ℕ, WC beta k S A := by
  simpa only [p4Q2PZ37AWL_coefficient_eq] using p4Q2PZ37AWK_partition_series beta S A

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_Labels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_Profile
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_Decoration
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_Decorated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_labelFiberEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_label_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_labelEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_profileOf
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_pack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_pack_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_pack_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_pack_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_decoratedEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_profiles_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_profile_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_decoration_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_decorated_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_factorial_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_multinomial_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_factorial_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_coefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_coefficient_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_absolute_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWL_partition_series
