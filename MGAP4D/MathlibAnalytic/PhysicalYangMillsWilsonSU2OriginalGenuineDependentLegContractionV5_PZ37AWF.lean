import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineFiniteChannelContractionV5_PZ37AWE
import Mathlib.Tactic

/-! Finite weighted contraction of several distinct internal legs, with
dependent finite carriers on each leg. Contraction updates only that leg
and sums over its two word indices. Arbitrary spectator and boundary
weights remain in the surrounding function. The actual AWE channel kernels
are preserved under rebracketing, and channel summation gives the supported
Haar projector on each leg. This is a finite contraction calculus, not yet
a Wilson-action expansion or a continuum construction. -/
namespace MGAP4D.MathlibAnalytic
open scoped Topology Classical BigOperators Kronecker InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

section Finite
variable {E : Type} [DecidableEq E] {I : E → Type} [∀ e, Fintype (I e)]

/-- Only the coordinate of the distinguished leg is changed. -/
def p4Q2PZ37AWF_contract (e : E) (k : I e → ℝ)
    (f : (∀ d, I d) → ℝ) (x : ∀ d, I d) : ℝ :=
  ∑ i : I e, k i * f (Function.update x e i)

local notation "Elim" => p4Q2PZ37AWF_contract

theorem p4Q2PZ37AWF_contract_comm (K : ∀ e, I e → ℝ) (e d : E)
    (f : (∀ a, I a) → ℝ) :
    Elim e (K e) (Elim d (K d) f) = Elim d (K d) (Elim e (K e) f) := by
  by_cases h : e=d
  · subst d
    rfl
  · funext x
    simp only [p4Q2PZ37AWF_contract,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [Function.update_comm h i j x]
    ring

theorem p4Q2PZ37AWF_contract_update_same (e : E) (k : I e → ℝ)
    (f : (∀ a, I a) → ℝ) (x : ∀ a, I a) (v : I e) :
    Elim e k f (Function.update x e v) = Elim e k f x := by
  simp only [p4Q2PZ37AWF_contract,Function.update_idem]

theorem p4Q2PZ37AWF_contract_preserves (e d : E) (h : e≠d)
    (k : I e → ℝ) (f : (∀ a, I a) → ℝ)
    (hf : ∀ (x : ∀ a, I a) (v : I d), f (Function.update x d v)=f x)
    (x : ∀ a, I a) (v : I d) :
    Elim e k f (Function.update x d v) = Elim e k f x := by
  unfold p4Q2PZ37AWF_contract
  apply Finset.sum_congr rfl
  intro i _
  rw [Function.update_comm (Ne.symm h) v i x,hf]

def p4Q2PZ37AWF_eval (K : ∀ e, I e → ℝ) (l : List E)
    (f : (∀ d, I d) → ℝ) : (∀ d, I d) → ℝ :=
  match l with
  | [] => f
  | e::t => Elim e (K e) (p4Q2PZ37AWF_eval K t f)

local notation "Eval" => p4Q2PZ37AWF_eval

theorem p4Q2PZ37AWF_eval_append (K : ∀ e, I e → ℝ) (l r : List E)
    (f : (∀ d, I d) → ℝ) :
    Eval K (l++r) f = Eval K l (Eval K r f) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.cons_append,p4Q2PZ37AWF_eval,ih]

theorem p4Q2PZ37AWF_eval_perm (K : ∀ e, I e → ℝ) {l r : List E}
    (h : l.Perm r) (f : (∀ d, I d) → ℝ) :
    Eval K l f = Eval K r f := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [p4Q2PZ37AWF_eval,ih]
  | swap e d l =>
    simp only [p4Q2PZ37AWF_eval]
    apply p4Q2PZ37AWF_contract_comm
  | trans _ _ ih ih' => exact ih.trans ih'

theorem p4Q2PZ37AWF_eval_congr (K H : ∀ e, I e → ℝ)
    (h : ∀ e i, K e i=H e i) (l : List E) (f : (∀ d, I d) → ℝ) :
    Eval K l f = Eval H l f := by
  have he : K=H := funext (fun e => funext (h e))
  rw [he]

theorem p4Q2PZ37AWF_eval_update_mem (K : ∀ e, I e → ℝ) (l : List E)
    (f : (∀ a, I a) → ℝ) (d : E) (hd : d∈l) :
    ∀ (x : ∀ a, I a) (v : I d), Eval K l f (Function.update x d v)=Eval K l f x := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hd)
  | cons e l ih =>
    intro x v
    simp only [p4Q2PZ37AWF_eval]
    by_cases he : e=d
    · subst e
      exact p4Q2PZ37AWF_contract_update_same d (K d) (Eval K l f) x v
    · have hm : d∈l := (List.mem_cons.mp hd).resolve_left (Ne.symm he)
      exact p4Q2PZ37AWF_contract_preserves e d he (K e) (Eval K l f) (ih hm) x v

theorem p4Q2PZ37AWF_eval_full_constant [Fintype E] (K : ∀ e, I e → ℝ)
    (l : List E) (f : (∀ a, I a) → ℝ) (h : ∀ e, e∈l)
    (x y : ∀ a, I a) :
    Eval K l f x = Eval K l f y := by
  have aux : ∀ (t : Finset E) (a b : ∀ d, I d),
      (∀ d, d∉t → a d=b d) → Eval K l f a=Eval K l f b := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro a b hab
      have he : a=b := funext (fun d => hab d (by simp))
      rw [he]
    | @insert e t he ih =>
      intro a b hab
      let a' := Function.update a e (b e)
      have hh : ∀ d, d∉t → a' d=b d := by
        intro d hd
        by_cases hde : d=e
        · subst d
          exact Function.update_self e (b e) a
        · have hn : d∉insert e t := fun hm =>
            (Finset.mem_insert.mp hm).elim hde hd
          exact (Function.update_of_ne hde (b e) a).trans (hab d hn)
      exact (p4Q2PZ37AWF_eval_update_mem K l f e (h e) a (b e)).symm.trans
        (ih a' b hh)
  exact aux Finset.univ x y (fun d hd => False.elim (hd (Finset.mem_univ d)))

theorem p4Q2PZ37AWF_contract_channel_sum {H : Type} [Fintype H]
    (e : E) (k : H → I e → ℝ) (f : (∀ d, I d) → ℝ) (x : ∀ d, I d) :
    (∑ a : H, Elim e (k a) f x) =
      Elim e (fun i => ∑ a : H, k a i) f x := by
  unfold p4Q2PZ37AWF_contract
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

def p4Q2PZ37AWF_resolved {H : E → Type} [∀ e, Fintype (H e)]
    (K : ∀ e, H e → I e → ℝ) (l : List E) (f : (∀ d, I d) → ℝ) :
    (∀ d, I d) → ℝ :=
  match l with
  | [] => f
  | e::t => fun x => ∑ a : H e,
      Elim e (K e a) (p4Q2PZ37AWF_resolved K t f) x

local notation "Resolved" => p4Q2PZ37AWF_resolved

theorem p4Q2PZ37AWF_resolved_eq_eval {H : E → Type} [∀ e, Fintype (H e)]
    (K : ∀ e, H e → I e → ℝ) (l : List E) (f : (∀ d, I d) → ℝ) :
    Resolved K l f = Eval (fun e i => ∑ a : H e, K e a i) l f := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    funext x
    simp only [p4Q2PZ37AWF_resolved,p4Q2PZ37AWF_eval,ih]
    exact p4Q2PZ37AWF_contract_channel_sum e (K e) _ x

theorem p4Q2PZ37AWF_resolved_perm {H : E → Type} [∀ e, Fintype (H e)]
    (K : ∀ e, H e → I e → ℝ) {l r : List E} (h : l.Perm r)
    (f : (∀ d, I d) → ℝ) :
    Resolved K l f = Resolved K r f := by
  rw [p4Q2PZ37AWF_resolved_eq_eval,p4Q2PZ37AWF_resolved_eq_eval]
  exact p4Q2PZ37AWF_eval_perm _ h f

theorem p4Q2PZ37AWF_resolved_congr {H : E → Type} [∀ e, Fintype (H e)]
    (K J : ∀ e, H e → I e → ℝ) (h : ∀ e a i, K e a i=J e a i)
    (l : List E) (f : (∀ d, I d) → ℝ) :
    Resolved K l f = Resolved J l f := by
  have he : K=J := funext (fun e => funext (fun a => funext (h e a)))
  rw [he]

end Finite

local notation "Word" => p4Q2PZ37AUJ_Word
local notation "FT" => p4Q2PZ37AVW_Tree
local notation "Deg" => p4Q2PZ37AVW_degree
local notation "HC" => p4Q2PZ37AWC_Context
local notation "Fill" => p4Q2PZ37AWC_fill
local notation "CI" => p4Q2PZ37AWC_chartIndex
local notation "JH" => p4Q2PZ37AVH_project
local notation "Cut" => p4Q2PZ37AVY_cut
attribute [local instance] p4Q2PZ37AVW_finite p4Q2PZ37AVW_dec
attribute [local instance] p4Q2PZ37AWC_finite p4Q2PZ37AWC_dec

structure p4Q2PZ37AWF_Leg where
  context : HC
  left : FT
  middle : FT
  right : FT
  q : ℕ
  s : ℕ

local notation "Leg" => p4Q2PZ37AWF_Leg

def p4Q2PZ37AWF_tree (d : Leg) : FT :=
  Fill d.context (p4Q2PZ37AWC_leftTree d.left d.middle d.right)

local notation "Tree" => p4Q2PZ37AWF_tree

abbrev p4Q2PZ37AWF_label (d : Leg) : Type :=
  CI d.context (p4Q2PZ37AWC_leftTree d.left d.middle d.right) Unit

abbrev p4Q2PZ37AWF_pair (d : Leg) : Type :=
  Word (Deg (Tree d)+d.q) × Word (Deg (Tree d)+d.q)

local notation "Lab" => p4Q2PZ37AWF_label
local notation "Pair" => p4Q2PZ37AWF_pair

def p4Q2PZ37AWF_leftWeight (d : Leg) (a : Lab d) (i : Pair d) : ℝ :=
  p4Q2PZ37AWE_leftKernel d.context d.left d.middle d.right d.q d.s a i.1 i.2

def p4Q2PZ37AWF_rightWeight (d : Leg) (a : Lab d) (i : Pair d) : ℝ :=
  p4Q2PZ37AWE_rightKernel d.context d.left d.middle d.right d.q d.s a i.1 i.2

def p4Q2PZ37AWF_haarWeight (d : Leg) (i : Pair d) : ℝ :=
  JH (Deg (Tree d)) d.q d.s (Cut (Tree d) d.s) i.1 i.2

local notation "WL" => p4Q2PZ37AWF_leftWeight
local notation "WR" => p4Q2PZ37AWF_rightWeight
local notation "WH" => p4Q2PZ37AWF_haarWeight

theorem p4Q2PZ37AWF_weight_eq (d : Leg) (a : Lab d) (i : Pair d) :
    WL d a i = WR d a i := by
  exact congrArg (fun M : Matrix (Word (Deg (Tree d)+d.q))
    (Word (Deg (Tree d)+d.q)) ℝ => M i.1 i.2)
    (p4Q2PZ37AWE_genuine_kernel_eq d.context d.left d.middle d.right d.q d.s a)

theorem p4Q2PZ37AWF_left_weight_sum (d : Leg) (i : Pair d) :
    (∑ a : Lab d, WL d a i) = WH d i := by
  have h := congrArg (fun M : Matrix (Word (Deg (Tree d)+d.q))
    (Word (Deg (Tree d)+d.q)) ℝ => M i.1 i.2)
    (p4Q2PZ37AWE_genuine_kernel_sum d.context d.left d.middle d.right d.q d.s)
  simpa only [Matrix.sum_apply,p4Q2PZ37AWF_leftWeight,p4Q2PZ37AWF_haarWeight] using h

theorem p4Q2PZ37AWF_right_weight_sum (d : Leg) (i : Pair d) :
    (∑ a : Lab d, WR d a i) = WH d i := by
  simp only [← p4Q2PZ37AWF_weight_eq]
  exact p4Q2PZ37AWF_left_weight_sum d i

section Genuine
variable {E : Type} [DecidableEq E] (D : E → Leg)

/-- The untouched finite environment can retain arbitrary correlations
between the internal legs and any fixed exterior boundary data. -/
def p4Q2PZ37AWF_environment {V : Type} (sites : Finset V)
    (weight : V → ((e : E) → Pair (D e)) → ℝ) (boundary : ((e : E) → Pair (D e)) → ℝ)
    (x : ((e : E) → Pair (D e))) : ℝ :=
  (∏ v ∈ sites, weight v x) * boundary x

def p4Q2PZ37AWF_fixedChannels (a : ∀ e, Lab (D e)) (l : List E)
    (f : ((e : E) → Pair (D e)) → ℝ) : ((e : E) → Pair (D e)) → ℝ :=
  p4Q2PZ37AWF_eval (fun e => WL (D e) (a e)) l f

theorem p4Q2PZ37AWF_fixed_rebracket (a : ∀ e, Lab (D e))
    {l r : List E} (h : l.Perm r) (f : ((e : E) → Pair (D e)) → ℝ) :
    p4Q2PZ37AWF_fixedChannels D a l f =
      p4Q2PZ37AWF_eval (fun e => WR (D e) (a e)) r f := by
  unfold p4Q2PZ37AWF_fixedChannels
  calc
    _ = p4Q2PZ37AWF_eval (fun e => WL (D e) (a e)) r f :=
      p4Q2PZ37AWF_eval_perm _ h f
    _ = _ := p4Q2PZ37AWF_eval_congr _ _
      (fun e i => p4Q2PZ37AWF_weight_eq (D e) (a e) i) r f

theorem p4Q2PZ37AWF_left_resolved_haar (l : List E) (f : ((e : E) → Pair (D e)) → ℝ) :
    p4Q2PZ37AWF_resolved (fun e => WL (D e)) l f =
      p4Q2PZ37AWF_eval (fun e => WH (D e)) l f := by
  rw [p4Q2PZ37AWF_resolved_eq_eval]
  exact p4Q2PZ37AWF_eval_congr _ _
    (fun e i => p4Q2PZ37AWF_left_weight_sum (D e) i) l f

theorem p4Q2PZ37AWF_right_resolved_haar (l : List E) (f : ((e : E) → Pair (D e)) → ℝ) :
    p4Q2PZ37AWF_resolved (fun e => WR (D e)) l f =
      p4Q2PZ37AWF_eval (fun e => WH (D e)) l f := by
  rw [p4Q2PZ37AWF_resolved_eq_eval]
  exact p4Q2PZ37AWF_eval_congr _ _
    (fun e i => p4Q2PZ37AWF_right_weight_sum (D e) i) l f

theorem p4Q2PZ37AWF_genuine_order_rebracket {l r : List E} (h : l.Perm r)
    (f : ((e : E) → Pair (D e)) → ℝ) :
    p4Q2PZ37AWF_resolved (fun e => WL (D e)) l f =
      p4Q2PZ37AWF_resolved (fun e => WR (D e)) r f := by
  rw [p4Q2PZ37AWF_left_resolved_haar D,p4Q2PZ37AWF_right_resolved_haar D]
  exact p4Q2PZ37AWF_eval_perm _ h f

theorem p4Q2PZ37AWF_genuine_closed {V : Type} [Fintype E]
    (sites : Finset V) (weight : V → ((e : E) → Pair (D e)) → ℝ) (boundary : ((e : E) → Pair (D e)) → ℝ)
    {l r : List E} (hp : l.Perm r) (hc : ∀ e, e∈l) (x y : ((e : E) → Pair (D e))) :
    p4Q2PZ37AWF_resolved (fun e => WL (D e)) l
      (p4Q2PZ37AWF_environment D sites weight boundary) x =
    p4Q2PZ37AWF_resolved (fun e => WR (D e)) r
      (p4Q2PZ37AWF_environment D sites weight boundary) y := by
  rw [p4Q2PZ37AWF_left_resolved_haar D,p4Q2PZ37AWF_right_resolved_haar D]
  calc
    _ = p4Q2PZ37AWF_eval (fun e => WH (D e)) l
        (p4Q2PZ37AWF_environment D sites weight boundary) y :=
      p4Q2PZ37AWF_eval_full_constant _ l _ hc x y
    _ = _ := congrFun (p4Q2PZ37AWF_eval_perm _ hp _) y

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_contract_comm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_contract_update_same
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_contract_preserves
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_eval_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_eval_perm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_eval_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_eval_update_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_eval_full_constant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_contract_channel_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_resolved
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_resolved_eq_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_resolved_perm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_resolved_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_Leg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_tree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_label
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_leftWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_rightWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_haarWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_weight_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_left_weight_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_right_weight_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_environment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_fixedChannels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_fixed_rebracket
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_left_resolved_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_right_resolved_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_genuine_order_rebracket
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AWF_genuine_closed
