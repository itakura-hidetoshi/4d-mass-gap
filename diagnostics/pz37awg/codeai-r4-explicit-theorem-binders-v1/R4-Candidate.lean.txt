import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineDependentLegContractionV5_PZ37AWF
import MGAP4D.MathlibAnalytic.PeriodicHypercubicPlaquetteIncidenceCompleteness
import Mathlib.Tactic

/-! Single-use finite contraction as an explicit sum over dependent
assignments, and its realization on the original signed four-dimensional
periodic plaquette incidence geometry. Each of the four boundary
occurrences reads its actual physical link; repeated physical links are
not replaced by independent variables. The genuine AWF supported Haar
kernels remain the contraction weights. Arbitrary local factors and
boundary functions are retained; no full Wilson or Haar integral
identification is asserted here. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

section Finite
variable {E : Type} [instE : DecidableEq E] {I : E → Type} [instI : ∀ e, Fintype (I e)]

local notation "Elim" => p4Q2PZ37AWF_contract
local notation "Eval" => p4Q2PZ37AWF_eval

/-- A scalar supported on assignments agreeing on a prescribed finite set. -/
def p4Q2PZ37AWG_pin (s : Finset E) (y : ∀ e, I e)
    (c : ℝ) (x : ∀ e, I e) : ℝ :=
  if ∀ e ∈ s, x e = y e then c else 0

local notation "Pin" => p4Q2PZ37AWG_pin

theorem p4Q2PZ37AWG_contract_pin (e : E) (k : I e → ℝ)
    (s : Finset E) (he : e ∉ s) (y : ∀ d, I d) (c : ℝ) :
    Elim e k (Pin (insert e s) y c) = Pin s y (k (y e)*c) := by
  funext x
  have hp (i : I e) :
      (∀ d ∈ insert e s, Function.update x e i d = y d) ↔
        (i = y e ∧ ∀ d ∈ s, x d = y d) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · simpa only [Function.update_self] using h e (Finset.mem_insert_self e s)
      · intro d hd
        have hne : d ≠ e := fun hde => he (hde ▸ hd)
        simpa only [Function.update_of_ne hne] using h d (Finset.mem_insert_of_mem hd)
    · rintro ⟨hi, hs⟩ d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · simpa only [Function.update_self] using hi
      · have hne : d ≠ e := fun hde => he (hde ▸ hd)
        simpa only [Function.update_of_ne hne] using hs d hd
  unfold p4Q2PZ37AWF_contract p4Q2PZ37AWG_pin
  by_cases h : ∀ d ∈ s, x d = y d
  · rw [if_pos h]
    rw [Finset.sum_eq_single (y e)]
    · rw [if_pos ((hp (y e)).2 ⟨rfl,h⟩)]
    · intro i _ hi
      rw [if_neg (fun hh => hi ((hp i).1 hh).1), mul_zero]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg (fun hh => h ((hp i).1 hh).2), mul_zero]

theorem p4Q2PZ37AWG_eval_pin (K : ∀ e, I e → ℝ) (l : List E)
    (hn : l.Nodup) (s : Finset E) (hs : ∀ e ∈ l, e ∉ s)
    (y : ∀ e, I e) (c : ℝ) :
    Eval K l (Pin (l.toFinset ∪ s) y c) =
      Pin s y ((∏ e ∈ l.toFinset, K e (y e))*c) := by
  induction l generalizing s with
  | nil => simp [p4Q2PZ37AWF_eval]
  | cons e l ih =>
    have hn' := List.nodup_cons.mp hn
    have he : e ∉ s := hs e (by simp)
    have hd : ∀ d ∈ l, d ∉ insert e s := by
      intro d hm hmem
      rcases Finset.mem_insert.mp hmem with hde | hds
      · exact hn'.1 (hde ▸ hm)
      · exact hs d (List.mem_cons_of_mem e hm) hds
    have hu : (e::l).toFinset ∪ s = l.toFinset ∪ insert e s := by
      ext d
      simp [or_comm]
    rw [hu]
    simp only [p4Q2PZ37AWF_eval]
    rw [ih hn'.2 (insert e s) hd]
    rw [p4Q2PZ37AWG_contract_pin e (K e) s he y]
    simp only [List.toFinset_cons, Finset.prod_insert (mt List.mem_toFinset.mp hn'.1),
      mul_assoc]

end Finite

theorem p4Q2PZ37AWG_pin_univ {E : Type} [DecidableEq E]
    {I : E → Type} [∀ e, Fintype (I e)] [Fintype E]
    (y x : ∀ e, I e) (c : ℝ) :
    p4Q2PZ37AWG_pin Finset.univ y c x = if x = y then c else 0 := by
  have hp : (∀ e ∈ (Finset.univ : Finset E), x e = y e) ↔ x = y :=
    ⟨fun h => funext (fun e => h e (Finset.mem_univ e)), fun h e _ => congrFun h e⟩
  unfold p4Q2PZ37AWG_pin
  simp only [hp]

section Finite
variable {E : Type} [instE : DecidableEq E] {I : E → Type} [instI : ∀ e, Fintype (I e)]

local notation "Elim" => p4Q2PZ37AWF_contract
local notation "Eval" => p4Q2PZ37AWF_eval
local notation "Pin" => p4Q2PZ37AWG_pin

theorem p4Q2PZ37AWG_eval_sum {A : Type} (t : Finset A)
    (K : ∀ e, I e → ℝ) (l : List E) (f : A → (∀ e, I e) → ℝ) :
    Eval K l (fun x => ∑ a ∈ t, f a x) =
      fun x => ∑ a ∈ t, Eval K l (f a) x := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [p4Q2PZ37AWF_eval,ih]
    funext x
    simp only [p4Q2PZ37AWF_contract,Finset.mul_sum]
    rw [Finset.sum_comm]

theorem p4Q2PZ37AWG_expand [Fintype E] (f : (∀ e, I e) → ℝ) :
    f = fun x => ∑ y : (∀ e, I e), Pin Finset.univ y (f y) x := by
  funext x
  simp only [p4Q2PZ37AWG_pin_univ]
  symm
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- A complete schedule without repetitions equals the joint finite sum. -/
theorem p4Q2PZ37AWG_eval_full_sum [Fintype E]
    (K : ∀ e, I e → ℝ) (l : List E) (hn : l.Nodup) (hc : ∀ e, e ∈ l)
    (f : (∀ e, I e) → ℝ) (x : ∀ e, I e) :
    Eval K l f x =
      ∑ y : (∀ e, I e), (∏ e : E, K e (y e))*f y := by
  have hset : l.toFinset = Finset.univ := by
    ext e
    simp [hc e]
  have hpin (y : ∀ e, I e) :
      Eval K l (Pin Finset.univ y (f y)) x =
        (∏ e : E, K e (y e))*f y := by
    have h := congrFun (p4Q2PZ37AWG_eval_pin K l hn ∅ (by simp) y (f y)) x
    simpa [hset,p4Q2PZ37AWG_pin] using h
  calc
    _ = Eval K l (fun z => ∑ y : (∀ e, I e), Pin Finset.univ y (f y) z) x :=
      congrArg (fun g => Eval K l g x) (p4Q2PZ37AWG_expand f)
    _ = ∑ y : (∀ e, I e), Eval K l (Pin Finset.univ y (f y)) x :=
      congrFun (p4Q2PZ37AWG_eval_sum Finset.univ K l
        (fun y => Pin Finset.univ y (f y))) x
    _ = _ := Finset.sum_congr rfl (fun y _ => hpin y)

end Finite

local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Phys" => periodicHypercubicPhysicalBoundaryEdge
local notation "Touches" => periodicHypercubicPlaquetteTouchesEdge

/-- Four typed occurrences, not a deduplicated set of boundary links. -/
abbrev p4Q2PZ37AWG_localInput {n : ℕ}
    (I : Edge n → Type) (p : Plaquette n) : Type :=
  (k : Fin 4) → I (Phys n p k)

local notation "LocalInput" => p4Q2PZ37AWG_localInput

def p4Q2PZ37AWG_restrict {n : ℕ} {I : Edge n → Type}
    (p : Plaquette n) (x : ∀ e, I e) : LocalInput I p :=
  fun k => x (Phys n p k)

local notation "Restrict" => p4Q2PZ37AWG_restrict

theorem p4Q2PZ37AWG_restrict_update_of_not_touches {n : ℕ}
    {I : Edge n → Type} (p : Plaquette n) (e : Edge n)
    (h : ¬ Touches n p e) (x : ∀ d, I d) (i : I e) :
    Restrict p (Function.update x e i) = Restrict p x := by
  funext k
  exact Function.update_of_ne (fun he => h ⟨k,he⟩) i x

theorem p4Q2PZ37AWG_factor_update_of_not_incident {n : ℕ} [NeZero n]
    {I : Edge n → Type} (W : ∀ p : Plaquette n, LocalInput I p → ℝ)
    (p : Plaquette n) (e : Edge n) (h : p ∉ periodicHypercubicIncidentPlaquettes n e)
    (x : ∀ d, I d) (i : I e) :
    W p (Restrict p (Function.update x e i)) = W p (Restrict p x) := by
  have ht : ¬ Touches n p e :=
    fun hp => h (periodicHypercubicPlaquette_mem_incidentPlaquettes_of_touches n p e hp)
  rw [p4Q2PZ37AWG_restrict_update_of_not_touches p e ht x i]

def p4Q2PZ37AWG_affected {n : ℕ} [NeZero n]
    (ps : Finset (Plaquette n)) (e : Edge n) : Finset (Plaquette n) :=
  ps.filter (fun p => Touches n p e)

theorem p4Q2PZ37AWG_affected_card_le_six {n : ℕ} [NeZero n]
    (ps : Finset (Plaquette n)) (e : Edge n) :
    (p4Q2PZ37AWG_affected ps e).card ≤ 6 := by
  have hs : p4Q2PZ37AWG_affected ps e ⊆ periodicHypercubicIncidentPlaquettes n e := by
    intro p hp
    exact periodicHypercubicPlaquette_mem_incidentPlaquettes_of_touches n p e
      (Finset.mem_filter.mp hp).2
  exact le_trans (Finset.card_le_card hs)
    (periodicHypercubicIncidentPlaquettes_card_le_six n e)

theorem p4Q2PZ37AWG_spectator_product_update {n : ℕ} [NeZero n]
    {I : Edge n → Type} (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput I p → ℝ) (e : Edge n)
    (x : ∀ d, I d) (i : I e) :
    (∏ p ∈ ps \ p4Q2PZ37AWG_affected ps e, W p (Restrict p (Function.update x e i))) =
      ∏ p ∈ ps \ p4Q2PZ37AWG_affected ps e, W p (Restrict p x) := by
  apply Finset.prod_congr rfl
  intro p hp
  have h := Finset.mem_sdiff.mp hp
  have ht : ¬ Touches n p e := by
    intro ht
    exact h.2 (Finset.mem_filter.mpr ⟨h.1,ht⟩)
  rw [p4Q2PZ37AWG_restrict_update_of_not_touches p e ht x i]

/-- The plaquette factors only see the original four boundary occurrences. -/
def p4Q2PZ37AWG_network {n : ℕ} {I : Edge n → Type}
    (ps : Finset (Plaquette n)) (W : ∀ p : Plaquette n, LocalInput I p → ℝ)
    (B : (∀ e, I e) → ℝ) (x : ∀ e, I e) : ℝ :=
  (∏ p ∈ ps, W p (Restrict p x))*B x

local notation "Network" => p4Q2PZ37AWG_network

def p4Q2PZ37AWG_global {n : ℕ} [NeZero n]
    {I : Edge n → Type} [∀ e, Fintype (I e)] (K : ∀ e, I e → ℝ)
    (ps : Finset (Plaquette n)) (W : ∀ p : Plaquette n, LocalInput I p → ℝ)
    (B : (∀ e, I e) → ℝ) : ℝ :=
  ∑ x : (∀ e, I e), (∏ e : Edge n, K e (x e))*Network ps W B x

local notation "Global" => p4Q2PZ37AWG_global

theorem p4Q2PZ37AWG_network_onepass {n : ℕ} [NeZero n]
    {I : Edge n → Type} [∀ e, Fintype (I e)] (K : ∀ e, I e → ℝ)
    (ps : Finset (Plaquette n)) (W : ∀ p : Plaquette n, LocalInput I p → ℝ)
    (B : (∀ e, I e) → ℝ) (l : List (Edge n)) (hn : l.Nodup)
    (hc : ∀ e, e ∈ l) (x : ∀ e, I e) :
    p4Q2PZ37AWF_eval K l (Network ps W B) x = Global K ps W B := by
  exact p4Q2PZ37AWG_eval_full_sum K l hn hc _ x

section Genuine
local notation "Leg" => p4Q2PZ37AWF_Leg
local notation "Pair" => p4Q2PZ37AWF_pair
local notation "WL" => p4Q2PZ37AWF_leftWeight
local notation "WR" => p4Q2PZ37AWF_rightWeight
local notation "WH" => p4Q2PZ37AWF_haarWeight
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
attribute [local instance] p4Q2PZ37AWC_finite p4Q2PZ37AWC_dec

variable {n : ℕ} [NeZero n] (D : Edge n → Leg)

theorem p4Q2PZ37AWG_left_global
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ)
    (l : List (Edge n)) (hn : l.Nodup) (hc : ∀ e, e ∈ l)
    (x : (e : Edge n) → Pair (D e)) :
    p4Q2PZ37AWF_resolved (fun e => WL (D e)) l (Network ps W B) x =
      Global (fun e => WH (D e)) ps W B := by
  rw [p4Q2PZ37AWF_left_resolved_haar D]
  exact p4Q2PZ37AWG_network_onepass _ ps W B l hn hc x

theorem p4Q2PZ37AWG_right_global
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ)
    (l : List (Edge n)) (hn : l.Nodup) (hc : ∀ e, e ∈ l)
    (x : (e : Edge n) → Pair (D e)) :
    p4Q2PZ37AWF_resolved (fun e => WR (D e)) l (Network ps W B) x =
      Global (fun e => WH (D e)) ps W B := by
  rw [p4Q2PZ37AWF_right_resolved_haar D]
  exact p4Q2PZ37AWG_network_onepass _ ps W B l hn hc x

theorem p4Q2PZ37AWG_genuine_closed
    (ps : Finset (Plaquette n))
    (W : ∀ p : Plaquette n, LocalInput (fun e => Pair (D e)) p → ℝ)
    (B : ((e : Edge n) → Pair (D e)) → ℝ)
    (l r : List (Edge n)) (hl : l.Nodup) (hr : r.Nodup)
    (hcl : ∀ e, e ∈ l) (hcr : ∀ e, e ∈ r)
    (x y : (e : Edge n) → Pair (D e)) :
    p4Q2PZ37AWF_resolved (fun e => WL (D e)) l (Network ps W B) x =
      p4Q2PZ37AWF_resolved (fun e => WR (D e)) r (Network ps W B) y := by
  exact (p4Q2PZ37AWG_left_global D ps W B l hl hcl x).trans
    (p4Q2PZ37AWG_right_global D ps W B r hr hcr y).symm

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_pin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_contract_pin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_eval_pin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_pin_univ
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_eval_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_expand
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_eval_full_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_localInput
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_restrict_update_of_not_touches
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_factor_update_of_not_incident
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_affected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_affected_card_le_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_spectator_product_update
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_network
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_global
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_network_onepass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_left_global
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_right_global
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWG_genuine_closed
