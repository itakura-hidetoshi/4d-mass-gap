import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineTreeGraphCancellationV5_PZ37AWZ
import Mathlib.Tactic

/-! AXA: finite rooted branching majorant and exact ordered block-label
normalization, using the AWL fiber-equivalence counting method.
The AWX activity criterion is used without extra physical assumptions.
The full rooted graph decomposition and infinite cluster convergence are
not asserted here. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 5000

section BlockLabels
variable {d k : ℕ}

abbrev p4Q2PZ37AXA_Labels (m : Fin d → ℕ) :=
  Σ p : Fin d, Fin (m p)

local notation "Labels" => p4Q2PZ37AXA_Labels

abbrev p4Q2PZ37AXA_Profile (k : ℕ) (m : Fin d → ℕ) :=
  {C : Fin k → Fin d // (fun p : Fin d => Fintype.card {i : Fin k // C i = p}) = m}

local notation "Profile" => p4Q2PZ37AXA_Profile

abbrev p4Q2PZ37AXA_Decoration (m : Fin d → ℕ) (C : Profile k m) :=
  ∀ p : Fin d, {i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p}

local notation "Decoration" => p4Q2PZ37AXA_Decoration

abbrev p4Q2PZ37AXA_Decorated (k : ℕ) (m : Fin d → ℕ) :=
  Σ C : Profile k m, Decoration m C

local notation "Decorated" => p4Q2PZ37AXA_Decorated

def p4Q2PZ37AXA_labelFiberEquiv (m : Fin d → ℕ) (p : Fin d) :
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

theorem p4Q2PZ37AXA_label_card (m : Fin d → ℕ) :
    Fintype.card (Labels m) = ∑ p : Fin d, m p := by
  change Fintype.card (Σ p : Fin d, Fin (m p)) = _
  simp

def p4Q2PZ37AXA_labelEquiv (m : Fin d → ℕ)
    (h : (∑ p : Fin d, m p) = k) : Fin k ≃ Labels m :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, p4Q2PZ37AXA_label_card, h])

def p4Q2PZ37AXA_profileOf (m : Fin d → ℕ)
    (e : Fin k ≃ Labels m) : Profile k m :=
  ⟨fun i => (e i).1, by
    funext p
    simpa using Fintype.card_congr
      ((e.subtypeEquivOfSubtype (p := fun z : Labels m => z.1 = p)).trans
        (p4Q2PZ37AXA_labelFiberEquiv m p))⟩

def p4Q2PZ37AXA_extract (m : Fin d → ℕ)
    (e : Fin k ≃ Labels m) : Decorated k m :=
  ⟨p4Q2PZ37AXA_profileOf m e, fun p =>
    e.subtypeEquivOfSubtype (p := fun z : Labels m => z.1 = p)⟩

def p4Q2PZ37AXA_pack (m : Fin d → ℕ) (d : Decorated k m) :
    Fin k ≃ Labels m :=
  Equiv.ofFiberEquiv (f := d.1.1) (g := fun z : Labels m => z.1) d.2

theorem p4Q2PZ37AXA_pack_map (m : Fin d → ℕ) (d : Decorated k m) (i : Fin k) :
    (p4Q2PZ37AXA_pack m d i).1 = d.1.1 i := by
  exact Equiv.ofFiberEquiv_map d.2 i

theorem p4Q2PZ37AXA_pack_extract (m : Fin d → ℕ) (e : Fin k ≃ Labels m) :
    p4Q2PZ37AXA_pack m (p4Q2PZ37AXA_extract m e) = e := by
  apply Equiv.ext
  intro i
  rfl

theorem p4Q2PZ37AXA_pack_injective (m : Fin d → ℕ) :
    Function.Injective (p4Q2PZ37AXA_pack (k := k) m) := by
  intro x y h
  rcases x with ⟨C,d⟩
  rcases y with ⟨D,f⟩
  have hc : C = D := by
    apply Subtype.ext
    funext i
    calc
      C.1 i = (p4Q2PZ37AXA_pack m ⟨C,d⟩ i).1 := (p4Q2PZ37AXA_pack_map m ⟨C,d⟩ i).symm
      _ = (p4Q2PZ37AXA_pack m ⟨D,f⟩ i).1 := congrArg (fun e : Fin k ≃ Labels m => (e i).1) h
      _ = D.1 i := p4Q2PZ37AXA_pack_map m ⟨D,f⟩ i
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

def p4Q2PZ37AXA_decoratedEquiv (k : ℕ) (m : Fin d → ℕ) :
    Decorated k m ≃ (Fin k ≃ Labels m) :=
  Equiv.ofBijective (p4Q2PZ37AXA_pack m)
    ⟨p4Q2PZ37AXA_pack_injective m, fun e =>
      ⟨p4Q2PZ37AXA_extract m e, p4Q2PZ37AXA_pack_extract m e⟩⟩

-- These local instances enumerate the actual fibers; no new hypothesis is used.
local instance (C : Fin k → Fin d) (p : Fin d) :
    DecidableEq {i : Fin k // C i = p} := Classical.decEq _

local instance (m : Fin d → ℕ) (p : Fin d) :
    DecidableEq {z : Labels m // z.1 = p} := Classical.decEq _

local instance (m : Fin d → ℕ) (p : Fin d) :
    Fintype {z : Labels m // z.1 = p} :=
  Fintype.ofEquiv (Fin (m p)) (p4Q2PZ37AXA_labelFiberEquiv m p).symm

-- Explicit dependent finite-type family for Sigma cardinality.
local instance axaDecorationFintype (m : Fin d → ℕ)
    (C : Profile k m) : Fintype (Decoration m C) := by
  change Fintype (∀ p : Fin d,
    {i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p})
  infer_instance

local instance axaDecoratedFintype (k : ℕ)
    (m : Fin d → ℕ) : Fintype (Decorated k m) :=
  @Sigma.instFintype (Profile k m) (fun C => Decoration m C)
    (fun C => axaDecorationFintype m C) inferInstance

theorem p4Q2PZ37AXA_decoration_card (m : Fin d → ℕ) (C : Profile k m) :
    Fintype.card (Decoration m C) = ∏ p : Fin d, Nat.factorial (m p) := by
  let B : Fin d → Type := fun p =>
    {i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p}
  let dec : DecidableEq (Fin d) := inferInstance
  let f : Fintype (Fin d) := inferInstance
  let g : ∀ p : Fin d, Fintype (B p) := fun p => by
    change Fintype ({i : Fin k // C.1 i = p} ≃ {z : Labels m // z.1 = p})
    infer_instance
  calc
    _ = @Fintype.card (∀ p, B p) (@Pi.instFintype (Fin d) B dec f g) :=
      congrArg (fun t : Fintype (Decoration m C) => @Fintype.card _ t)
        (Subsingleton.elim _ _)
    _ = ∏ p : Fin d, @Fintype.card (B p) (g p) :=
      @Fintype.card_pi (ι := Fin d) (α := B) dec f g
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p _
      have hc : Fintype.card {i : Fin k // C.1 i = p} = m p := congrFun C.2 p
      have hl : Fintype.card {z : Labels m // z.1 = p} = m p := by
        simpa using Fintype.card_congr (p4Q2PZ37AXA_labelFiberEquiv m p)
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

theorem p4Q2PZ37AXA_decorated_card (k : ℕ) (m : Fin d → ℕ) :
    Fintype.card (Decorated k m) =
      Fintype.card (Profile k m) * ∏ p : Fin d, Nat.factorial (m p) := by
  change Fintype.card (Σ C : Profile k m, Decoration m C) = _
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _C : Profile k m, ∏ p : Fin d, Nat.factorial (m p) :=
      Finset.sum_congr rfl (fun C _ => p4Q2PZ37AXA_decoration_card m C)
    _ = _ := by simp

theorem p4Q2PZ37AXA_factorial_count (m : Fin d → ℕ)
    (h : (∑ p : Fin d, m p) = k) :
    Fintype.card (Profile k m) * (∏ p : Fin d, Nat.factorial (m p)) = Nat.factorial k := by
  calc
    _ = Fintype.card (Decorated k m) := (p4Q2PZ37AXA_decorated_card k m).symm
    _ = Fintype.card (Fin k ≃ Labels m) := Fintype.card_congr (p4Q2PZ37AXA_decoratedEquiv k m)
    _ = Nat.factorial k := by
      rw [Fintype.card_equiv (p4Q2PZ37AXA_labelEquiv m h), Fintype.card_fin]

theorem p4Q2PZ37AXA_multinomial_count (m : Fin d → ℕ)
    (h : (∑ p : Fin d, m p) = k) :
    Fintype.card (Profile k m) = Nat.multinomial Finset.univ m := by
  have hp : (∏ p : Fin d, Nat.factorial (m p)) ≠ 0 := by positivity
  apply (Nat.mul_right_inj hp).mp
  calc
    _ = Nat.factorial k := (mul_comm _ _).trans (p4Q2PZ37AXA_factorial_count m h)
    _ = _ := by rw [Nat.multinomial_spec, h]


theorem p4Q2PZ37AXA_root_choices (s : Fin d → ℕ) :
    Fintype.card (∀ i : Fin d, Fin (s i + 1)) = ∏ i, (s i + 1) := by
  simp

theorem p4Q2PZ37AXA_factorial_normalization (s : Fin d → ℕ) :
    ((Nat.multinomial Finset.univ (fun i => s i + 1) : ℕ) : ℝ) *
      (∏ i : Fin d, ((s i + 1 : ℕ) : ℝ)) /
      ((Nat.factorial (∑ i : Fin d, (s i + 1)) : ℝ) * (Nat.factorial d : ℝ)) =
    1 / ((∏ i : Fin d, (Nat.factorial (s i) : ℝ)) * (Nat.factorial d : ℝ)) := by
  let p : ℝ := ∏ i : Fin d, ((s i + 1 : ℕ) : ℝ)
  let q : ℝ := ∏ i : Fin d, (Nat.factorial (s i) : ℝ)
  let c : ℝ := Nat.multinomial Finset.univ (fun i => s i + 1)
  let z : ℝ := Nat.factorial (∑ i : Fin d, (s i + 1))
  let f : ℝ := Nat.factorial d
  change c * p / (z * f) = 1 / (q * f)
  have hh : (∏ i : Fin d, (Nat.factorial (s i + 1) : ℝ)) * c = z := by
    dsimp [c, z]
    exact_mod_cast Nat.multinomial_spec Finset.univ (fun i : Fin d => s i + 1)
  have he : (∏ i : Fin d, (Nat.factorial (s i + 1) : ℝ)) = p * q := by
    dsimp [p, q]
    simp only [Nat.factorial_succ, Nat.cast_mul, Finset.prod_mul_distrib]
  rw [he] at hh
  have hz : z ≠ 0 := by dsimp [z]; positivity
  have hq : q ≠ 0 := by dsimp [q]; positivity
  have hf : f ≠ 0 := by dsimp [f]; positivity
  apply (div_eq_div_iff (mul_ne_zero hz hf) (mul_ne_zero hq hf)).2
  calc
    c * p * (q * f) = (p * q * c) * f := by ring
    _ = z * f := by rw [hh]
    _ = 1 * (z * f) := by ring

end BlockLabels

section Branching
variable {P : Type}

def p4Q2PZ37AXA_branch (u : Finset P) (R : P → P → Prop)
    (b f : P → ℝ) (r : P) : ℝ :=
  ∑ x ∈ u.filter (R r), b x * f x

def p4Q2PZ37AXA_degree (D : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range D, x ^ j / (Nat.factorial j : ℝ)

def p4Q2PZ37AXA_height (u : Finset P) (R : P → P → Prop)
    (b : P → ℝ) (D : ℕ) : ℕ → P → ℝ
  | 0 => fun _ => 1
  | h + 1 => fun r => p4Q2PZ37AXA_degree D
      (p4Q2PZ37AXA_branch u R b (p4Q2PZ37AXA_height u R b D h) r)

theorem p4Q2PZ37AXA_degree_nonneg (D : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ p4Q2PZ37AXA_degree D x := by
  unfold p4Q2PZ37AXA_degree
  exact Finset.sum_nonneg (fun j _ => div_nonneg (pow_nonneg hx j) (by positivity))

theorem p4Q2PZ37AXA_degree_le_exp (D : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    p4Q2PZ37AXA_degree D x ≤ Real.exp x := by
  have hs : HasSum (fun j : ℕ => x ^ j / (Nat.factorial j : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  unfold p4Q2PZ37AXA_degree
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum (Finset.range D)
    (fun j _ => div_nonneg (pow_nonneg hx j) (by positivity))

theorem p4Q2PZ37AXA_ordered_children (u : Finset P) (R : P → P → Prop)
    (b f : P → ℝ) (r : P) (j : ℕ) :
    p4Q2PZ37AXA_branch u R b f r ^ j =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin j => u.filter (R r)),
        ∏ i, b (p i) * f (p i) := by
  unfold p4Q2PZ37AXA_branch
  exact Finset.sum_pow' (u.filter (R r)) (fun x => b x * f x) j

theorem p4Q2PZ37AXA_degree_children (u : Finset P) (R : P → P → Prop)
    (b f : P → ℝ) (r : P) (D : ℕ) :
    p4Q2PZ37AXA_degree D (p4Q2PZ37AXA_branch u R b f r) =
      ∑ j ∈ Finset.range D,
        (∑ p ∈ Fintype.piFinset (fun _ : Fin j => u.filter (R r)),
          ∏ i, b (p i) * f (p i)) / (Nat.factorial j : ℝ) := by
  unfold p4Q2PZ37AXA_degree
  apply Finset.sum_congr rfl
  intro j _
  rw [p4Q2PZ37AXA_ordered_children]

theorem p4Q2PZ37AXA_height_nonneg (u : Finset P) (R : P → P → Prop)
    (b : P → ℝ) (hb : ∀ x, 0 ≤ b x) (D h : ℕ) (r : P) :
    0 ≤ p4Q2PZ37AXA_height u R b D h r := by
  induction h generalizing r with
  | zero => simp [p4Q2PZ37AXA_height]
  | succ h ih =>
    rw [p4Q2PZ37AXA_height]
    apply p4Q2PZ37AXA_degree_nonneg
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (hb x) (ih x))

theorem p4Q2PZ37AXA_height_bound (u : Finset P) (R : P → P → Prop)
    (b a : P → ℝ) (hb : ∀ x, 0 ≤ b x) (ha : ∀ x, 0 ≤ a x)
    (hc : ∀ r, p4Q2PZ37AXA_branch u R b (fun x => Real.exp (a x)) r ≤ a r)
    (D h : ℕ) (r : P) :
    p4Q2PZ37AXA_height u R b D h r ≤ Real.exp (a r) := by
  induction h generalizing r with
  | zero =>
    rw [p4Q2PZ37AXA_height]
    exact Real.one_le_exp_iff.mpr (ha r)
  | succ h ih =>
    rw [p4Q2PZ37AXA_height]
    have hn : 0 ≤ p4Q2PZ37AXA_branch u R b (p4Q2PZ37AXA_height u R b D h) r := by
      exact Finset.sum_nonneg (fun x _ => mul_nonneg (hb x)
        (p4Q2PZ37AXA_height_nonneg u R b hb D h x))
    refine (p4Q2PZ37AXA_degree_le_exp D _ hn).trans (Real.exp_le_exp.mpr ?_)
    refine le_trans ?_ (hc r)
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ih x) (hb x))

end Branching

section Genuine
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "Weight" => p4Q2PZ37AWW_weight
variable {n : ℕ}

theorem p4Q2PZ37AXA_weight_split [NeZero n] (beta alpha eta : ℝ)
    (m : Plaquette n → ℕ) (S : Finset (Edge n)) (A : Edge n → G) :
    Weight beta eta m S A * Real.exp (alpha * ((Supp m).card : ℝ)) =
      Weight beta (alpha + eta) m S A := by
  rw [p4Q2PZ37AWW_weight_exp beta eta, p4Q2PZ37AWW_weight_exp beta (alpha + eta),
    mul_assoc, ← Real.exp_add]
  have h : ((Supp m).card : ℝ) * eta + alpha * ((Supp m).card : ℝ) =
      ((Supp m).card : ℝ) * (alpha + eta) := by ring
  rw [h]

theorem p4Q2PZ37AXA_genuine_budget [NeZero n] (beta alpha eta : ℝ)
    (ha : 0 < alpha) (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (u : Finset (Plaquette n → ℕ)) (hu : ∀ m ∈ u, Poly m)
    (S : Finset (Edge n)) (A : Edge n → G) (r : Plaquette n → ℕ) :
    p4Q2PZ37AXA_branch u Incompat (fun m => Weight beta eta m S A)
      (fun m => Real.exp (alpha * ((Supp m).card : ℝ))) r ≤
      alpha * ((Supp r).card : ℝ) := by
  unfold p4Q2PZ37AXA_branch
  calc
    _ = ∑ m ∈ u.filter (Incompat r), Weight beta (alpha + eta) m S A := by
      apply Finset.sum_congr rfl
      intro m _
      exact p4Q2PZ37AXA_weight_split beta alpha eta m S A
    _ ≤ _ := p4Q2PZ37AWX_budget_finite_bound beta (alpha + eta) alpha ha hbeta r
      (u.filter (Incompat r))
      (fun m hm => ⟨hu m (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩) S A

theorem p4Q2PZ37AXA_genuine_height_bound [NeZero n] (beta alpha eta : ℝ)
    (ha : 0 < alpha) (hbeta : |beta| ≤ p4Q2PZ37AWX_threshold (alpha + eta) alpha)
    (u : Finset (Plaquette n → ℕ)) (hu : ∀ m ∈ u, Poly m)
    (S : Finset (Edge n)) (A : Edge n → G) (D h : ℕ) (r : Plaquette n → ℕ) :
    p4Q2PZ37AXA_height u Incompat (fun m => Weight beta eta m S A) D h r ≤
      Real.exp (alpha * ((Supp r).card : ℝ)) := by
  exact p4Q2PZ37AXA_height_bound u Incompat (fun m => Weight beta eta m S A)
    (fun m => alpha * ((Supp m).card : ℝ))
    (fun m => p4Q2PZ37AWW_weight_nonneg beta eta m S A)
    (fun m => mul_nonneg ha.le (by positivity))
    (p4Q2PZ37AXA_genuine_budget beta alpha eta ha hbeta u hu S A) D h r

theorem p4Q2PZ37AXA_genuine_tree_weight_bound [NeZero n] (beta eta : ℝ)
    (m : ℕ) (gamma : Fin (m + 1) → Plaquette n → ℕ)
    (S : Finset (Edge n)) (A : Edge n → G) :
    |p4Q2PZ37AWY_clusterCoefficient gamma| *
      (∏ i : Fin m, Weight beta eta (gamma i.succ) S A) ≤
    ((p4Q2PZ37AWY_treeEdges (p4Q2PZ37AWY_graph gamma)).card : ℝ) *
      (∏ i : Fin m, Weight beta eta (gamma i.succ) S A) := by
  exact mul_le_mul_of_nonneg_right (p4Q2PZ37AWZ_genuine_tree_graph_bound gamma)
    (Finset.prod_nonneg (fun i _ => p4Q2PZ37AWW_weight_nonneg beta eta (gamma i.succ) S A))

end Genuine
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_Labels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_Profile
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_Decoration
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_Decorated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_labelFiberEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_label_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_labelEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_profileOf
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_pack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_pack_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_pack_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_pack_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_decoratedEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_decoration_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_decorated_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_factorial_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_multinomial_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_root_choices
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_factorial_normalization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_branch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_height
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_degree_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_degree_le_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_ordered_children
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_degree_children
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_height_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_height_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_weight_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_genuine_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_genuine_height_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXA_genuine_tree_weight_bound
