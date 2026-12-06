import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalPairingOrbitFibersV5_PZ37AUG
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! AUH R2A: actual AUD canonical rows give an explicit bijection
to AUG conjugate pairing orbits. The map is constructed from the
distinct labelled endpoints of each row, not from cardinality alone.
Prove that the orbit specifies the partner of every row endpoint, use
recursive uniqueness for injectivity, and derive surjectivity from
the certified equal cardinalities. The contraction weight is preserved.
This connects the analytic tensor to a recursive list, not yet a
physical network rewrite or a continuum gap theorem. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000
universe u

local notation "Flat" => p4Q2PZ37AUD_flatten
local notation "Pick" => p4Q2PZ37AUD_pick
local notation "Pairs" => p4Q2PZ37AUD_Pairings
local notation "PC" => p4Q2PZ37AUA_pairCount

/-- Read one endpoint of the indexed pair in a row. -/
def p4Q2PZ37AUH_end {α : Type u} (ps : List (α × α)) (x : Fin ps.length × Bool) : α :=
  if x.2 then (ps.get x.1).2 else (ps.get x.1).1
local notation "End" => p4Q2PZ37AUH_end

theorem p4Q2PZ37AUH_end_mem {α : Type u} (ps : List (α × α)) (x : Fin ps.length × Bool) :
    End ps x ∈ Flat ps := by
  induction ps with
  | nil => exact Fin.elim0 x.1
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    rcases x with ⟨i,t⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · change (if t then b else a) ∈ a::b::Flat ps
      cases t
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    · change End ps (j,t) ∈ a::b::Flat ps
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih (j,t)))

/-- Flattening with no repeated labels implies a genuinely injective
endpoint assignment, including both orientations of every pair. -/
theorem p4Q2PZ37AUH_end_injective {α : Type u} (ps : List (α × α))
    (h : (Flat ps).Nodup) : Function.Injective (End ps) := by
  induction ps with
  | nil =>
    intro x
    exact Fin.elim0 x.1
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    change (a::b::Flat ps).Nodup at h
    have ha := (List.nodup_cons.mp h).1
    have ht := (List.nodup_cons.mp h).2
    have hb := (List.nodup_cons.mp ht).1
    have hd := (List.nodup_cons.mp ht).2
    have hab : a ≠ b := fun e => ha (List.mem_cons.mpr (Or.inl e))
    have han : a ∉ Flat ps := fun e => ha (List.mem_cons_of_mem _ e)
    intro x y
    rcases x with ⟨i,s⟩
    rcases y with ⟨j,t⟩
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro he
        change (if s then b else a) = (if t then b else a) at he
        have hst : s = t := by
          cases s <;> cases t
          · rfl
          · exact (hab he).elim
          · exact (hab he.symm).elim
          · rfl
        exact congrArg (fun z : Bool => ((0 : Fin (ps.length+1)),z)) hst
      · intro he
        change (if s then b else a) = End ps (j',t) at he
        have hm := p4Q2PZ37AUH_end_mem ps (j',t)
        rw [← he] at hm
        cases s
        · exact (han hm).elim
        · exact (hb hm).elim
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro he
        change End ps (i',s) = (if t then b else a) at he
        have hm := p4Q2PZ37AUH_end_mem ps (i',s)
        rw [he] at hm
        cases t
        · exact (han hm).elim
        · exact (hb hm).elim
      · intro he
        change End ps (i',s) = End ps (j',t) at he
        have hh := ih hd he
        exact congrArg (fun z : Fin ps.length × Bool => (z.1.succ,z.2)) hh

theorem p4Q2PZ37AUH_pick_unique {α : Type u} (xs : List α)
    (hx : xs.Nodup) (p q : α × List α)
    (hp : p ∈ Pick xs) (hq : q ∈ Pick xs) (he : p.1 = q.1) : p = q := by
  have hn : ((Pick xs).map Prod.fst).Nodup := by
    rw [p4Q2PZ37AUD_pick_firsts]
    exact hx
  exact List.inj_on_of_nodup_map hn hp hq he

def p4Q2PZ37AUH_Fits {α : Type u} (f : α → α) (ps : List (α × α)) : Prop :=
  ∀ p ∈ ps, f p.1 = p.2 ∧ f p.2 = p.1
local notation "Fits" => p4Q2PZ37AUH_Fits

/-- The same endpoint partner function cannot specify two different
canonical rows of the same ordered label list. -/
theorem p4Q2PZ37AUH_rows_unique {α : Type u} (m : ℕ) (xs : List α)
    (ps qs : List (α × α)) (hx : xs.Nodup)
    (hp : ps ∈ Pairs m xs) (hq : qs ∈ Pairs m xs)
    (f : α → α) (hf : Fits f ps) (hg : Fits f qs) : ps = qs := by
  induction m generalizing xs ps qs with
  | zero =>
    cases xs with
    | nil =>
      change ps ∈ ([[]] : List (List (α × α))) at hp
      change qs ∈ ([[]] : List (List (α × α))) at hq
      exact (List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm
    | cons a as => exact (List.not_mem_nil hp).elim
  | succ m ih =>
    cases xs with
    | nil => exact (List.not_mem_nil hp).elim
    | cons a as =>
      change ps ∈ (Pick as).flatMap
        (fun q => (Pairs m q.2).map (fun zs => (a,q.1)::zs)) at hp
      change qs ∈ (Pick as).flatMap
        (fun q => (Pairs m q.2).map (fun zs => (a,q.1)::zs)) at hq
      obtain ⟨p,hpPick,hr⟩ := List.mem_flatMap.mp hp
      obtain ⟨q,hqPick,hs⟩ := List.mem_flatMap.mp hq
      obtain ⟨us,hu,rfl⟩ := List.mem_map.mp hr
      obtain ⟨vs,hv,rfl⟩ := List.mem_map.mp hs
      have hpa : f a = p.1 := (hf (a,p.1) List.mem_cons_self).1
      have hqa : f a = q.1 := (hg (a,q.1) List.mem_cons_self).1
      have ht : as.Nodup := (List.nodup_cons.mp hx).2
      have hpq : p = q := p4Q2PZ37AUH_pick_unique as ht p q hpPick hqPick (hpa.symm.trans hqa)
      subst q
      have hrn : p.2.Nodup := (List.nodup_cons.mp
        ((p4Q2PZ37AUD_pick_perm as p hpPick).symm.nodup ht)).2
      have huv : us = vs := ih p.2 us vs hrn hu hv
        (fun z hz => hf z (List.mem_cons_of_mem _ hz))
        (fun z hz => hg z (List.mem_cons_of_mem _ hz))
      rw [huv]

local notation "Idx" => p4Q2PZ37AUG_Slots
local notation "Perm" => Equiv.Perm
local notation "Orbit" => p4Q2PZ37AUG_Orbit
local notation "Conj" => p4Q2PZ37AUG_conjugate
local notation "Flip" => p4Q2PZ37AUG_flip
local notation "SE" => p4Q2PZ37AUG_slotEquiv
local instance (m : ℕ) : Fintype (Orbit m) := by
  unfold p4Q2PZ37AUG_Orbit
  exact Fintype.ofFinite _

def p4Q2PZ37AUH_labels (m : ℕ) : List (Idx m) :=
  (List.finRange (m+m)).map (SE m).symm
local notation "Labels" => p4Q2PZ37AUH_labels

theorem p4Q2PZ37AUH_labels_length (m : ℕ) : (Labels m).length = 2*m := by
  unfold p4Q2PZ37AUH_labels
  rw [List.length_map,List.length_finRange]
  omega

theorem p4Q2PZ37AUH_labels_nodup (m : ℕ) : (Labels m).Nodup :=
  List.Nodup.map (SE m).symm.injective (List.nodup_finRange _)

def p4Q2PZ37AUH_rows (m : ℕ) : List (List (Idx m × Idx m)) :=
  Pairs m (Labels m)
local notation "Rows" => p4Q2PZ37AUH_rows

theorem p4Q2PZ37AUH_rows_nodup (m : ℕ) : (Rows m).Nodup :=
  p4Q2PZ37AUD_nodup m (Labels m) (p4Q2PZ37AUH_labels_nodup m)

def p4Q2PZ37AUH_rowSet (m : ℕ) : Finset (List (Idx m × Idx m)) :=
  (Rows m).toFinset
local notation "RS" => p4Q2PZ37AUH_rowSet

abbrev p4Q2PZ37AUH_Row (m : ℕ) := ↥(RS m)
local notation "Row" => p4Q2PZ37AUH_Row

theorem p4Q2PZ37AUH_row_mem (m : ℕ) (r : Row m) : r.1 ∈ Rows m :=
  List.mem_toFinset.mp r.property

theorem p4Q2PZ37AUH_row_length (m : ℕ) (r : Row m) : r.1.length = m :=
  p4Q2PZ37AUD_pair_length m (Labels m) r.1 (p4Q2PZ37AUH_row_mem m r)

theorem p4Q2PZ37AUH_row_flat_nodup (m : ℕ) (r : Row m) : (Flat r.1).Nodup :=
  (p4Q2PZ37AUD_canonical_flatten
    (p4Q2PZ37AUD_sound m (Labels m) r.1 (p4Q2PZ37AUH_row_mem m r))).symm.nodup
      (p4Q2PZ37AUH_labels_nodup m)

theorem p4Q2PZ37AUH_row_card (m : ℕ) : Fintype.card (Row m) = PC m := by
  rw [Fintype.card_coe]
  unfold p4Q2PZ37AUH_rowSet
  rw [List.toFinset_card_of_nodup (p4Q2PZ37AUH_rows_nodup m)]
  exact p4Q2PZ37AUD_count m (Labels m) (p4Q2PZ37AUH_labels_length m)

def p4Q2PZ37AUH_rowPair (m : ℕ) (r : Row m) (i : Fin m) : Idx m × Idx m :=
  r.1.get (Fin.cast (p4Q2PZ37AUH_row_length m r).symm i)
local notation "RP" => p4Q2PZ37AUH_rowPair

def p4Q2PZ37AUH_rowRead (m : ℕ) (r : Row m) (x : Idx m) : Idx m :=
  End r.1 (Fin.cast (p4Q2PZ37AUH_row_length m r).symm x.1,x.2)
local notation "Read" => p4Q2PZ37AUH_rowRead

theorem p4Q2PZ37AUH_rowRead_injective (m : ℕ) (r : Row m) :
    Function.Injective (Read m r) := by
  intro x y h
  have he := p4Q2PZ37AUH_end_injective r.1 (p4Q2PZ37AUH_row_flat_nodup m r) h
  apply Prod.ext
  · exact Fin.cast_injective (p4Q2PZ37AUH_row_length m r).symm (congrArg Prod.fst he)
  · exact congrArg (fun z : Fin r.1.length × Bool => z.2) he

def p4Q2PZ37AUH_rowPerm (m : ℕ) (r : Row m) : Perm (Idx m) :=
  Equiv.ofBijective (Read m r)
    ⟨p4Q2PZ37AUH_rowRead_injective m r,Finite.surjective_of_injective (p4Q2PZ37AUH_rowRead_injective m r)⟩
local notation "SigmaR" => p4Q2PZ37AUH_rowPerm

theorem p4Q2PZ37AUH_rowPerm_false (m : ℕ) (r : Row m) (i : Fin m) :
    SigmaR m r (i,false) = (RP m r i).1 := rfl

theorem p4Q2PZ37AUH_rowPerm_true (m : ℕ) (r : Row m) (i : Fin m) :
    SigmaR m r (i,true) = (RP m r i).2 := rfl

theorem p4Q2PZ37AUH_conj_false (m : ℕ) (s : Perm (Idx m)) (i : Fin m) :
    Conj m s (s (i,false)) = s (i,true) := by
  change s (Flip m (s.symm (s (i,false)))) = s (Flip m (i,false))
  exact congrArg (fun x => s (Flip m x)) (s.symm_apply_apply (i,false))

theorem p4Q2PZ37AUH_conj_true (m : ℕ) (s : Perm (Idx m)) (i : Fin m) :
    Conj m s (s (i,true)) = s (i,false) := by
  change s (Flip m (s.symm (s (i,true)))) = s (Flip m (i,true))
  exact congrArg (fun x => s (Flip m x)) (s.symm_apply_apply (i,true))

def p4Q2PZ37AUH_rowOrbit (m : ℕ) (r : Row m) : Orbit m :=
  ⟨Conj m (SigmaR m r),⟨SigmaR m r,rfl⟩⟩
local notation "RO" => p4Q2PZ37AUH_rowOrbit

theorem p4Q2PZ37AUH_rowOrbit_fits (m : ℕ) (r : Row m) :
    Fits (fun x => (RO m r).1 x) r.1 := by
  intro p hp
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hp
  let j := Fin.cast (p4Q2PZ37AUH_row_length m r) i
  have he : Fin.cast (p4Q2PZ37AUH_row_length m r).symm j = i := Fin.ext rfl
  have hj : RP m r j = p := by
    unfold p4Q2PZ37AUH_rowPair
    rw [he]
    exact hi
  have hl : SigmaR m r (j,false) = p.1 := by
    rw [p4Q2PZ37AUH_rowPerm_false,hj]
  have hr : SigmaR m r (j,true) = p.2 := by
    rw [p4Q2PZ37AUH_rowPerm_true,hj]
  constructor
  · change Conj m (SigmaR m r) p.1 = p.2
    rw [← hl,← hr]
    exact p4Q2PZ37AUH_conj_false m (SigmaR m r) j
  · change Conj m (SigmaR m r) p.2 = p.1
    rw [← hr,← hl]
    exact p4Q2PZ37AUH_conj_true m (SigmaR m r) j

theorem p4Q2PZ37AUH_rowOrbit_injective (m : ℕ) : Function.Injective (RO m) := by
  intro r s h
  apply Subtype.ext
  have hf := p4Q2PZ37AUH_rowOrbit_fits m r
  have hg := p4Q2PZ37AUH_rowOrbit_fits m s
  rw [← h] at hg
  exact p4Q2PZ37AUH_rows_unique m (Labels m) r.1 s.1 (p4Q2PZ37AUH_labels_nodup m)
    (p4Q2PZ37AUH_row_mem m r) (p4Q2PZ37AUH_row_mem m s) (fun x => (RO m r).1 x) hf hg

theorem p4Q2PZ37AUH_rowOrbit_bijective (m : ℕ) : Function.Bijective (RO m) := by
  refine ⟨p4Q2PZ37AUH_rowOrbit_injective m,?_⟩
  intro t
  by_contra h
  have hn : t ∉ Set.range (RO m) := h
  have hl := Fintype.card_lt_of_injective_of_notMem (RO m) (p4Q2PZ37AUH_rowOrbit_injective m) hn
  rw [p4Q2PZ37AUH_row_card,p4Q2PZ37AUG_orbit_card] at hl
  exact (Nat.lt_irrefl _ hl)

def p4Q2PZ37AUH_rowEquiv (m : ℕ) : Row m ≃ Orbit m :=
  Equiv.ofBijective (RO m) (p4Q2PZ37AUH_rowOrbit_bijective m)

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "ip" => inner ℝ
local notation "Wgt" => p4Q2PZ37AUG_weight
local notation "OW" => p4Q2PZ37AUG_orbitWeight
local notation "Fiber" => p4Q2PZ37AUG_Fiber

def p4Q2PZ37AUH_listWeight (m : ℕ) (v : Idx m → E4) (ps : List (Idx m × Idx m)) : ℝ :=
  (ps.map (fun p => ip (v p.1) (v p.2))).prod
local notation "LW" => p4Q2PZ37AUH_listWeight

theorem p4Q2PZ37AUH_rowWeight_preserved (m : ℕ) (v : Idx m → E4) (r : Row m) :
    OW m v (RO m r) = LW m v r.1 := by
  let s : Fiber m (RO m r) := ⟨SigmaR m r,rfl⟩
  have hw := p4Q2PZ37AUG_weight_descends m v (RO m r) s
  change Wgt m v (SigmaR m r) = OW m v (RO m r) at hw
  rw [← hw]
  unfold p4Q2PZ37AUG_weight p4Q2PZ37AUH_listWeight
  simp only [p4Q2PZ37AUH_rowPerm_false,p4Q2PZ37AUH_rowPerm_true]
  rw [← Fin.prod_univ_fun_getElem]
  let e : Fin m ≃ Fin r.1.length :=
    { toFun := Fin.cast (p4Q2PZ37AUH_row_length m r).symm
      invFun := Fin.cast (p4Q2PZ37AUH_row_length m r)
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Fin.ext rfl }
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem p4Q2PZ37AUH_sum_rows (m : ℕ) (v : Idx m → E4) :
    (∑ r : Row m, LW m v r.1) = ((Rows m).map (LW m v)).sum := by
  change (∑ r : ↥(RS m), LW m v r.1) = _
  rw [Finset.sum_coe_sort]
  unfold p4Q2PZ37AUH_rowSet
  exact List.sum_toFinset (LW m v) (p4Q2PZ37AUH_rows_nodup m)

theorem p4Q2PZ37AUH_sum_orbit_eq_rows (m : ℕ) (v : Idx m → E4) :
    (∑ t : Orbit m, OW m v t) = ((Rows m).map (LW m v)).sum := by
  calc
    _ = ∑ r : Row m, LW m v r.1 := by
      symm
      apply Fintype.sum_equiv (p4Q2PZ37AUH_rowEquiv m)
      intro r
      exact (p4Q2PZ37AUH_rowWeight_preserved m v r).symm
    _ = _ := p4Q2PZ37AUH_sum_rows m v

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "eta" => normalizedCompactHaar G
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

/-- The exact original SU(2) Haar integral equals the certified AUD
recursive list of pair contractions, each row used once. -/
theorem p4Q2PZ37AUH_all_even_recursive_tensor (m : ℕ) (v : Fin (m+m) → E4) :
    (∫ g : G, ∏ i, ip (v i) (V g) ∂eta) =
      (1/(2^m*(Nat.factorial (m+1) : ℝ))) *
        ((Rows m).map (LW m (fun x => v (SE m x)))).sum := by
  rw [p4Q2PZ37AUG_all_even_orbit_tensor,p4Q2PZ37AUH_sum_orbit_eq_rows]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_end
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_end_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_end_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_pick_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_Fits
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rows_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_labels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_labels_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_labels_nodup
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rows_nodup
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowSet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_Row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_row_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_row_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_row_flat_nodup
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_row_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowPair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowRead
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowRead_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowPerm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowPerm_false
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowPerm_true
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_conj_false
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_conj_true
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowOrbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowOrbit_fits
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowOrbit_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowOrbit_bijective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_listWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_rowWeight_preserved
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_sum_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_sum_orbit_eq_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUH_all_even_recursive_tensor
