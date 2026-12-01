import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSixthNetworkFactorialRewriteV5_PZ37AUC
import Mathlib.Data.List.Nodup
import Mathlib.Tactic

/-! AUD R2A: arbitrary labelled complete pairings by a canonical
first-slot recursion, with length, distinctness, completeness relative to
the ordered split presentation and endpoint permutation. Separately
reduce every genuine SU(2) diagonal Haar moment to a single unit probe
using the original sphere inverse and ambient orthogonal left action.
The general unit-probe moment recurrence and its mixed polarization
are distinct remaining obligations; no new physical root. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000
universe u

/-- Select a partner and leave all other labels in their original order. -/
def p4Q2PZ37AUD_pick {α : Type u} : List α → List (α × List α)
  | [] => []
  | a::as => (a,as)::(p4Q2PZ37AUD_pick as).map (fun q => (q.1,a::q.2))
local notation "Pick" => p4Q2PZ37AUD_pick

theorem p4Q2PZ37AUD_pick_length {α : Type u} (xs : List α) :
    (Pick xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [p4Q2PZ37AUD_pick,List.length_cons,List.length_map,ih]

theorem p4Q2PZ37AUD_pick_firsts {α : Type u} (xs : List α) :
    (Pick xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    change a :: (((Pick as).map (fun q => (q.1,a::q.2))).map Prod.fst) = a::as
    rw [List.map_map]
    change a :: ((Pick as).map Prod.fst) = a::as
    rw [ih]

theorem p4Q2PZ37AUD_pick_perm {α : Type u} (xs : List α) (q : α × List α)
    (hq : q ∈ Pick xs) : (q.1::q.2).Perm xs := by
  induction xs generalizing q with
  | nil => exact (List.not_mem_nil hq).elim
  | cons a as ih =>
    change q ∈ (a,as)::((Pick as).map (fun p => (p.1,a::p.2))) at hq
    rcases List.mem_cons.mp hq with he | ht
    · subst q
      exact List.Perm.refl _
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact (List.Perm.swap a p.1 p.2).trans ((ih p hp).cons a)

theorem p4Q2PZ37AUD_pick_split {α : Type u} (xs : List α) (q : α × List α)
    (hq : q ∈ Pick xs) :
    ∃ pre post : List α, xs = pre ++ q.1 :: post ∧ q.2 = pre ++ post := by
  induction xs generalizing q with
  | nil => exact (List.not_mem_nil hq).elim
  | cons a as ih =>
    change q ∈ (a,as)::((Pick as).map (fun p => (p.1,a::p.2))) at hq
    rcases List.mem_cons.mp hq with he | ht
    · subst q
      exact ⟨[],as,rfl,rfl⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      obtain ⟨pre,post,h₁,h₂⟩ := ih p hp
      refine ⟨a::pre,post,?_,?_⟩
      · change a::as = a::(pre ++ p.1::post)
        rw [h₁]
      · change a::p.2 = a::(pre++post)
        rw [h₂]

theorem p4Q2PZ37AUD_pick_complete {α : Type u} (pre post : List α) (b : α) :
    (b,pre++post) ∈ Pick (pre++b::post) := by
  induction pre with
  | nil =>
    change (b,post) ∈ (b,post)::_
    exact List.mem_cons_self
  | cons a pre ih =>
    change (b,a::(pre++post)) ∈ (a,pre++b::post)::
      ((Pick (pre++b::post)).map (fun q => (q.1,a::q.2)))
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(b,pre++post),ih,rfl⟩)

/-- Fuel is the number of pairs, not the number of labelled slots.
A nonempty leftover at fuel zero is rejected. -/
def p4Q2PZ37AUD_Pairings {α : Type u} : ℕ → List α → List (List (α × α))
  | 0, [] => [[]]
  | 0, _::_ => []
  | _+1, [] => []
  | m+1, a::as =>
    (Pick as).flatMap (fun q => (p4Q2PZ37AUD_Pairings m q.2).map (fun ps => (a,q.1)::ps))
local notation "Pairs" => p4Q2PZ37AUD_Pairings

/-- Independent ordered-split presentation: the first remaining label is
paired once, then the ordered complement is paired recursively. -/
inductive p4Q2PZ37AUD_Canonical {α : Type u} : List α → List (α × α) → Prop
  | nil : p4Q2PZ37AUD_Canonical [] []
  | cons (a b : α) (pre post : List α) (ps : List (α × α)) :
      p4Q2PZ37AUD_Canonical (pre++post) ps →
      p4Q2PZ37AUD_Canonical (a::(pre++b::post)) ((a,b)::ps)
local notation "Canon" => p4Q2PZ37AUD_Canonical

def p4Q2PZ37AUD_flatten {α : Type u} : List (α × α) → List α
  | [] => []
  | (a,b)::ps => a::b::p4Q2PZ37AUD_flatten ps
local notation "Flat" => p4Q2PZ37AUD_flatten

theorem p4Q2PZ37AUD_canonical_length {α : Type u} {xs : List α} {ps : List (α × α)}
    (h : Canon xs ps) : xs.length = 2*ps.length := by
  induction h with
  | nil => rfl
  | cons a b pre post ps h ih =>
    simp only [List.length_cons,List.length_append] at ih ⊢
    omega

theorem p4Q2PZ37AUD_canonical_flatten {α : Type u} {xs : List α} {ps : List (α × α)}
    (h : Canon xs ps) : (Flat ps).Perm xs := by
  induction h with
  | nil => exact List.Perm.nil
  | cons a b pre post ps h ih =>
    change (a::b::Flat ps).Perm (a::(pre++b::post))
    have hp : (b::(pre++post)).Perm (pre++b::post) :=
      p4Q2PZ37AUD_pick_perm _ (b,pre++post) (p4Q2PZ37AUD_pick_complete pre post b)
    exact (((ih.cons b).trans hp).cons a)

theorem p4Q2PZ37AUD_sound {α : Type u} (m : ℕ) (xs : List α) (ps : List (α × α))
    (h : ps ∈ Pairs m xs) : Canon xs ps := by
  induction m generalizing xs ps with
  | zero =>
    cases xs with
    | nil =>
      change ps ∈ ([[]] : List (List (α × α))) at h
      have he : ps = [] := List.mem_singleton.mp h
      subst ps
      exact p4Q2PZ37AUD_Canonical.nil
    | cons a as => exact (List.not_mem_nil h).elim
  | succ m ih =>
    cases xs with
    | nil => exact (List.not_mem_nil h).elim
    | cons a as =>
      change ps ∈ (Pick as).flatMap
        (fun q => (Pairs m q.2).map (fun zs => (a,q.1)::zs)) at h
      obtain ⟨q,hq,hr⟩ := List.mem_flatMap.mp h
      obtain ⟨zs,hzs,rfl⟩ := List.mem_map.mp hr
      rcases q with ⟨b,rest⟩
      obtain ⟨pre,post,h₁,h₂⟩ := p4Q2PZ37AUD_pick_split as (b,rest) hq
      change as = pre++b::post at h₁
      change rest = pre++post at h₂
      subst as
      subst rest
      exact p4Q2PZ37AUD_Canonical.cons a b pre post zs (ih _ _ hzs)

theorem p4Q2PZ37AUD_complete {α : Type u} {xs : List α} {ps : List (α × α)}
    (h : Canon xs ps) : ps ∈ Pairs ps.length xs := by
  induction h with
  | nil =>
    change ([] : List (α × α)) ∈ [[]]
    exact List.mem_cons_self
  | cons a b pre post ps h ih =>
    change (a,b)::ps ∈ (Pick (pre++b::post)).flatMap
      (fun q => (Pairs ps.length q.2).map (fun zs => (a,q.1)::zs))
    exact List.mem_flatMap.mpr ⟨(b,pre++post),p4Q2PZ37AUD_pick_complete pre post b,
      List.mem_map.mpr ⟨ps,ih,rfl⟩⟩

theorem p4Q2PZ37AUD_pair_length {α : Type u} (m : ℕ) (xs : List α) (ps : List (α × α))
    (h : ps ∈ Pairs m xs) : ps.length = m := by
  induction m generalizing xs ps with
  | zero =>
    cases xs with
    | nil =>
      change ps ∈ ([[]] : List (List (α × α))) at h
      rw [List.mem_singleton.mp h]
      rfl
    | cons a as => exact (List.not_mem_nil h).elim
  | succ m ih =>
    cases xs with
    | nil => exact (List.not_mem_nil h).elim
    | cons a as =>
      change ps ∈ (Pick as).flatMap
        (fun q => (Pairs m q.2).map (fun zs => (a,q.1)::zs)) at h
      obtain ⟨q,_hq,hr⟩ := List.mem_flatMap.mp h
      obtain ⟨zs,hzs,rfl⟩ := List.mem_map.mp hr
      rw [List.length_cons,ih _ _ hzs]

private theorem p4Q2PZ37AUD_flatMap_length {α β : Type u} (xs : List α)
    (f : α → List β) (k : ℕ) (h : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length*k := by
  induction xs with
  | nil =>
    change 0 = 0 * k
    exact (Nat.zero_mul k).symm
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [List.flatMap_cons,List.length_append,ha,ht,List.length_cons,Nat.add_mul,one_mul]
    omega

local notation "PC" => p4Q2PZ37AUA_pairCount

theorem p4Q2PZ37AUD_count {α : Type u} (m : ℕ) (xs : List α)
    (h : xs.length = 2*m) : (Pairs m xs).length = PC m := by
  induction m generalizing xs with
  | zero =>
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rfl
  | succ m ih =>
    cases xs with
    | nil =>
      change 0 = 2 * (m+1) at h
      omega
    | cons a as =>
      have hlen : as.length = 2*m+1 := by
        simp only [List.length_cons] at h
        omega
      let f : α × List α → List (List (α × α)) :=
        fun q => (Pairs m q.2).map (fun zs => (a,q.1)::zs)
      have hf (q : α × List α) (hq : q ∈ Pick as) : (f q).length = PC m := by
        have hp := (p4Q2PZ37AUD_pick_perm as q hq).length_eq
        have hr : q.2.length = 2*m := by
          simp only [List.length_cons] at hp
          omega
        change ((Pairs m q.2).map (fun zs => (a,q.1)::zs)).length = _
        rw [List.length_map,ih q.2 hr]
      change ((Pick as).flatMap f).length = PC (m+1)
      rw [p4Q2PZ37AUD_flatMap_length _ f _ hf,p4Q2PZ37AUD_pick_length,hlen,p4Q2PZ37AUA_pairCount]

/-- Distinct input labels imply distinct canonical output rows. -/
theorem p4Q2PZ37AUD_nodup {α : Type u} (m : ℕ) (xs : List α) (h : xs.Nodup) :
    (Pairs m xs).Nodup := by
  induction m generalizing xs with
  | zero => cases xs <;> simp [p4Q2PZ37AUD_Pairings]
  | succ m ih =>
    cases xs with
    | nil => simp [p4Q2PZ37AUD_Pairings]
    | cons a as =>
      have ht : as.Nodup := (List.nodup_cons.mp h).2
      let f : α × List α → List (List (α × α)) :=
        fun q => (Pairs m q.2).map (fun zs => (a,q.1)::zs)
      have hfirst : ((Pick as).map Prod.fst).Nodup := by
        rw [p4Q2PZ37AUD_pick_firsts]
        exact ht
      have hp : (Pick as).Pairwise (fun q t => q.1 ≠ t.1) :=
        List.pairwise_map.mp hfirst
      change ((Pick as).flatMap f).Nodup
      apply List.nodup_flatMap.mpr
      constructor
      · intro q hq
        have hr := (List.nodup_cons.mp ((p4Q2PZ37AUD_pick_perm as q hq).symm.nodup ht)).2
        change ((Pairs m q.2).map (fun zs => (a,q.1)::zs)).Nodup
        apply List.Nodup.map _ (ih q.2 hr)
        intro xs ys hxy
        exact (List.cons.inj hxy).2
      · apply hp.imp
        intro q t hqt
        change List.Disjoint (f q) (f t)
        intro z hz₁ hz₂
        change z ∈ (Pairs m q.2).map (fun zs => (a,q.1)::zs) at hz₁
        change z ∈ (Pairs m t.2).map (fun zs => (a,t.1)::zs) at hz₂
        obtain ⟨u,_hu,he₁⟩ := List.mem_map.mp hz₁
        obtain ⟨v,_hv,he₂⟩ := List.mem_map.mp hz₂
        exact hqt (congrArg Prod.snd (List.cons.inj (he₁.trans he₂.symm)).1)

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

def p4Q2PZ37AUD_moment (n : ℕ) (a : E4) : ℝ :=
  ∫ g : G, (ip a (V g))^n ∂eta
local notation "M" => p4Q2PZ37AUD_moment

private theorem p4Q2PZ37AUD_left_integral (f : G → ℝ) (hf : Continuous f) (b : G) :
    (∫ g : G, f (b*g) ∂eta) = ∫ g : G, f g ∂eta := by
  let r : G → G := fun g => b*g*1
  have hr : MeasurePreserving r eta eta :=
    normalizedCompactHaar_measurePreserving_mul_left_right G b 1
  have h : (∫ y : G, f y ∂Measure.map r eta) = ∫ g : G, f (r g) ∂eta :=
    integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable
  rw [hr.map_eq] at h
  simpa only [r,mul_one] using h.symm

theorem p4Q2PZ37AUD_moment_orbit (n : ℕ) (r : ℝ) (b : G) :
    M n (r • V b) = r^n * M n (V 1) := by
  let f : G → ℝ := fun g => (ip (V 1) (V g))^n
  have hf : Continuous f :=
    (continuous_const.inner
      (continuous_subtype_val.comp p4Q2PZ37ADU_originalSU2ToSphere_continuous)).pow n
  have hp (g : G) : ip (r • V b) (V g) = r * ip (V 1) (V (b⁻¹*g)) := by
    have h := (L b).inner_map_map (V 1) (V (b⁻¹*g))
    rw [p4Q2PZ37ADX_ambient_mul_coordinates,p4Q2PZ37ADX_ambient_mul_coordinates,
      mul_one,← mul_assoc,mul_inv_cancel,one_mul] at h
    rw [real_inner_smul_left,h]
  calc
    M n (r • V b) = ∫ g : G, r^n * f (b⁻¹*g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (ip (r • V b) (V g))^n = _
      rw [hp,mul_pow]
    _ = r^n * M n (V 1) := by
      change (∫ g : G, r^n * f (b⁻¹*g) ∂eta) = r^n * (∫ g : G, f g ∂eta)
      rw [integral_const_mul,p4Q2PZ37AUD_left_integral f hf b⁻¹]

/-- Exact all-degree radial reduction on the original Haar probability. -/
theorem p4Q2PZ37AUD_moment_radial (n : ℕ) (a : E4) :
    M n a = ‖a‖^n * M n (V 1) := by
  by_cases ha : a = 0
  · subst a
    cases n with
    | zero => simp [p4Q2PZ37AUD_moment]
    | succ n => simp [p4Q2PZ37AUD_moment]
  · have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    let s : S3 := ⟨‖a‖⁻¹ • a, by
      change dist (‖a‖⁻¹ • a) (0 : E4) = 1
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg a)),inv_mul_cancel₀ hn]⟩
    let b : G := p4Q2PZ37ADS_originalSphereToSU2 s
    have hb : V b = ‖a‖⁻¹ • a :=
      congrArg Subtype.val (p4Q2PZ37ADS_sphere_roundtrip s)
    have he : ‖a‖ • V b = a := by
      rw [hb,smul_smul,mul_inv_cancel₀ hn,one_smul]
    calc
      M n a = M n (‖a‖ • V b) := congrArg (M n) he.symm
      _ = _ := p4Q2PZ37AUD_moment_orbit n ‖a‖ b

/-- A genuine unit vector has self inner product one. -/
theorem p4Q2PZ37AUD_moment_unit_sq : ip (V 1) (V 1) = 1 := by
  rw [real_inner_self_eq_norm_sq,p4Q2PZ37ADR_originalFourCoordinates_norm_sq_one]

theorem p4Q2PZ37AUD_moment_zero : M 0 (V 1) = 1 := by
  simp [p4Q2PZ37AUD_moment]

theorem p4Q2PZ37AUD_moment_second : M 2 (V 1) = (1/4 : ℝ) := by
  unfold p4Q2PZ37AUD_moment
  rw [p4Q2PZ37ATT_scalar_second,p4Q2PZ37AUD_moment_unit_sq]

theorem p4Q2PZ37AUD_moment_fourth : M 4 (V 1) = (1/8 : ℝ) := by
  unfold p4Q2PZ37AUD_moment
  rw [p4Q2PZ37ATT_scalar_fourth,p4Q2PZ37AUD_moment_unit_sq]
  norm_num

theorem p4Q2PZ37AUD_moment_sixth : M 6 (V 1) = (5/64 : ℝ) := by
  unfold p4Q2PZ37AUD_moment
  rw [p4Q2PZ37AUA_scalar_sixth,p4Q2PZ37AUD_moment_unit_sq]
  norm_num

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_pick
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_pick_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_pick_firsts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_pick_perm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_pick_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_pick_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_Pairings
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_Canonical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_canonical_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_canonical_flatten
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_flatten
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_sound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_pair_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_nodup
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_moment_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_moment_radial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_moment_unit_sq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_moment_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_moment_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_moment_fourth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUD_moment_sixth
