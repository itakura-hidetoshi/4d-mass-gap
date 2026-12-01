import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGeneralPolarizationV5_PZ37AUF
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! AUG R3A: each conjugate of the fixed pair exchange is a distinct
unoriented matching presentation. Explicit pair permutation and Boolean
orientation coordinates compute its exact fiber size. Descend the AUF
permutation sum to the orbit, without division by a guessed multiplicity.
Identification with the AUD ordered recursive row enumeration remains
a separate obligation. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

abbrev p4Q2PZ37AUG_Slots (m : ℕ) := Fin m × Bool
local notation "Idx" => p4Q2PZ37AUG_Slots
local notation "Perm" => Equiv.Perm

def p4Q2PZ37AUG_flip (m : ℕ) : Perm (Idx m) where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by rcases x with ⟨i,b⟩; cases b <;> rfl
  right_inv x := by rcases x with ⟨i,b⟩; cases b <;> rfl
local notation "Flip" => p4Q2PZ37AUG_flip

def p4Q2PZ37AUG_Center (m : ℕ) := { c : Perm (Idx m) // c*Flip m = Flip m*c }
local notation "Center" => p4Q2PZ37AUG_Center
local instance (m : ℕ) : Fintype (Center m) := by
  unfold p4Q2PZ37AUG_Center
  exact Fintype.ofFinite _

theorem p4Q2PZ37AUG_center_eval (m : ℕ) (c : Center m) (x : Idx m) :
    c.1 (Flip m x) = Flip m (c.1 x) := by
  exact congrArg (fun p : Perm (Idx m) => p x) c.property

def p4Q2PZ37AUG_coord (m : ℕ) (c : Center m) (i : Fin m) : Fin m :=
  (c.1 (i,false)).1
def p4Q2PZ37AUG_bit (m : ℕ) (c : Center m) (i : Fin m) : Bool :=
  (c.1 (i,false)).2
local notation "Coord" => p4Q2PZ37AUG_coord
local notation "Bit" => p4Q2PZ37AUG_bit

theorem p4Q2PZ37AUG_center_formula (m : ℕ) (c : Center m) (i : Fin m) (b : Bool) :
    c.1 (i,b) = (Coord m c i, if b then !(Bit m c i) else Bit m c i) := by
  cases b with
  | false => rfl
  | true =>
    have h := p4Q2PZ37AUG_center_eval m c (i,false)
    change c.1 (i,true) = (Coord m c i, !(Bit m c i)) at h
    exact h

theorem p4Q2PZ37AUG_coord_bijective (m : ℕ) (c : Center m) :
    Function.Bijective (Coord m c) := by
  constructor
  · intro i j h
    have hbex : ∀ x y : Bool, ∃ b : Bool, x = (if b then !y else y) := by
      intro x y
      cases x <;> cases y
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
    obtain ⟨b,hb⟩ := hbex (Bit m c i) (Bit m c j)
    have he : c.1 (i,false) = c.1 (j,b) := by
      calc
        _ = (Coord m c i,Bit m c i) := rfl
        _ = (Coord m c j,if b then !(Bit m c j) else Bit m c j) :=
          Prod.ext h hb
        _ = _ := (p4Q2PZ37AUG_center_formula m c j b).symm
    exact congrArg Prod.fst (c.1.injective he)
  · intro j
    obtain ⟨⟨i,b⟩,h⟩ := c.1.surjective (j,false)
    refine ⟨i,?_⟩
    rw [p4Q2PZ37AUG_center_formula m c i b] at h
    exact congrArg Prod.fst h

def p4Q2PZ37AUG_encode (m : ℕ) (c : Center m) : Perm (Fin m) × (Fin m → Bool) :=
  (Equiv.ofBijective (Coord m c) (p4Q2PZ37AUG_coord_bijective m c),Bit m c)

def p4Q2PZ37AUG_decode (m : ℕ) (p : Perm (Fin m)) (b : Fin m → Bool) : Center m := by
  let c : Perm (Idx m) :=
    { toFun := fun x => (p x.1, if x.2 then !(b x.1) else b x.1)
      invFun := fun x => (p.symm x.1,
        if x.2 then !(b (p.symm x.1)) else b (p.symm x.1))
      left_inv := by
        rintro ⟨i,t⟩
        cases t <;> cases hb : b i <;> simp [hb]
      right_inv := by
        rintro ⟨i,t⟩
        cases t <;> cases hb : b (p.symm i) <;> simp [hb] }
  refine ⟨c,?_⟩
  apply Equiv.ext
  rintro ⟨i,t⟩
  change (p i,if !t then !(b i) else b i) =
    (p i, !(if t then !(b i) else b i))
  cases t <;> simp

def p4Q2PZ37AUG_centerEquiv (m : ℕ) :
    Center m ≃ (Perm (Fin m) × (Fin m → Bool)) where
  toFun := p4Q2PZ37AUG_encode m
  invFun z := p4Q2PZ37AUG_decode m z.1 z.2
  left_inv c := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,b⟩
    change (Coord m c i,if b then !(Bit m c i) else Bit m c i) = c.1 (i,b)
    exact (p4Q2PZ37AUG_center_formula m c i b).symm
  right_inv z := by
    rcases z with ⟨p,b⟩
    apply Prod.ext
    · apply Equiv.ext
      intro i
      change (p i, if (false : Bool) then !(b i) else b i).1 = p i
      rfl
    · funext i
      change (if (false : Bool) then !(b i) else b i) = b i
      rfl

theorem p4Q2PZ37AUG_center_card (m : ℕ) :
    Fintype.card (Center m) = 2^m*Nat.factorial m := by
  have hb : Fintype.card Bool = 2 := by decide
  rw [Fintype.card_congr (p4Q2PZ37AUG_centerEquiv m),Fintype.card_prod,
    Fintype.card_perm,Fintype.card_fun,Fintype.card_fin,hb]
  exact Nat.mul_comm _ _

def p4Q2PZ37AUG_conjugate (m : ℕ) (σ : Perm (Idx m)) : Perm (Idx m) :=
  σ*Flip m*σ⁻¹
local notation "Conj" => p4Q2PZ37AUG_conjugate

def p4Q2PZ37AUG_Orbit (m : ℕ) :=
  { t : Perm (Idx m) // ∃ σ : Perm (Idx m), Conj m σ = t }
local notation "Orbit" => p4Q2PZ37AUG_Orbit
local instance (m : ℕ) : Fintype (Orbit m) := by
  unfold p4Q2PZ37AUG_Orbit
  exact Fintype.ofFinite _

def p4Q2PZ37AUG_Fiber (m : ℕ) (t : Orbit m) :=
  { σ : Perm (Idx m) // Conj m σ = t.1 }
local notation "Fiber" => p4Q2PZ37AUG_Fiber
local instance (m : ℕ) (t : Orbit m) : Fintype (Fiber m t) := by
  unfold p4Q2PZ37AUG_Fiber
  exact Fintype.ofFinite _

def p4Q2PZ37AUG_rep (m : ℕ) (t : Orbit m) : Perm (Idx m) :=
  Classical.choose t.property
local notation "Rep" => p4Q2PZ37AUG_rep

theorem p4Q2PZ37AUG_rep_spec (m : ℕ) (t : Orbit m) : Conj m (Rep m t) = t.1 :=
  Classical.choose_spec t.property

theorem p4Q2PZ37AUG_conjugate_mul_center (m : ℕ) (σ : Perm (Idx m)) (c : Center m) :
    Conj m (σ*c.1) = Conj m σ := by
  unfold p4Q2PZ37AUG_conjugate
  calc
    _ = σ*(c.1*Flip m)*c.1⁻¹*σ⁻¹ := by group
    _ = σ*(Flip m*c.1)*c.1⁻¹*σ⁻¹ := by rw [c.property]
    _ = _ := by group

theorem p4Q2PZ37AUG_center_of_conjugate_eq (m : ℕ) (σ ρ : Perm (Idx m))
    (h : Conj m σ = Conj m ρ) :
    (ρ⁻¹*σ)*Flip m = Flip m*(ρ⁻¹*σ) := by
  calc
    _ = ρ⁻¹*(Conj m σ)*σ := by unfold p4Q2PZ37AUG_conjugate; group
    _ = ρ⁻¹*(Conj m ρ)*σ := by rw [h]
    _ = _ := by unfold p4Q2PZ37AUG_conjugate; group

def p4Q2PZ37AUG_fiberEquiv (m : ℕ) (t : Orbit m) : Center m ≃ Fiber m t where
  toFun c := ⟨Rep m t*c.1,
    (p4Q2PZ37AUG_conjugate_mul_center m (Rep m t) c).trans (p4Q2PZ37AUG_rep_spec m t)⟩
  invFun σ := ⟨(Rep m t)⁻¹*σ.1,
    p4Q2PZ37AUG_center_of_conjugate_eq m σ.1 (Rep m t)
      (σ.property.trans (p4Q2PZ37AUG_rep_spec m t).symm)⟩
  left_inv c := by
    apply Subtype.ext
    change (Rep m t)⁻¹*(Rep m t*c.1) = c.1
    group
  right_inv σ := by
    apply Subtype.ext
    change Rep m t*((Rep m t)⁻¹*σ.1) = σ.1
    group

theorem p4Q2PZ37AUG_fiber_card (m : ℕ) (t : Orbit m) :
    Fintype.card (Fiber m t) = 2^m*Nat.factorial m := by
  rw [← Fintype.card_congr (p4Q2PZ37AUG_fiberEquiv m t),p4Q2PZ37AUG_center_card]

def p4Q2PZ37AUG_splitEquiv (m : ℕ) : Perm (Idx m) ≃ (Σ t : Orbit m, Fiber m t) where
  toFun σ := ⟨⟨Conj m σ,⟨σ,rfl⟩⟩,⟨σ,rfl⟩⟩
  invFun z := z.2.1
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨⟨t,ht⟩,⟨σ,hσ⟩⟩
    change Conj m σ = t at hσ
    subst t
    rfl

local notation "PC" => p4Q2PZ37AUA_pairCount

theorem p4Q2PZ37AUG_pairCount_factorial (m : ℕ) :
    PC m*(2^m*Nat.factorial m) = Nat.factorial (m+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change PC (m+1)*(2^(m+1)*Nat.factorial (m+1)) = Nat.factorial ((m+1)+(m+1))
    rw [p4Q2PZ37AUA_pairCount,pow_succ,Nat.factorial_succ m,
      show (m+1)+(m+1) = (m+m+1)+1 by omega,
      Nat.factorial_succ (m+m+1),Nat.factorial_succ (m+m)]
    calc
      _ = (2*(m+1)*(2*m+1))*(PC m*(2^m*Nat.factorial m)) := by ring
      _ = _ := by rw [ih]; ring

theorem p4Q2PZ37AUG_orbit_card (m : ℕ) : Fintype.card (Orbit m) = PC m := by
  have hb : Fintype.card Bool = 2 := by decide
  have h := Fintype.card_congr (p4Q2PZ37AUG_splitEquiv m)
  rw [Fintype.card_perm,Fintype.card_prod,Fintype.card_fin,hb,
    Fintype.card_sigma] at h
  simp only [p4Q2PZ37AUG_fiber_card,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  have h' : Nat.factorial (m+m) =
      Fintype.card (Orbit m)*(2^m*Nat.factorial m) := by
    rw [show m+m = m*2 by omega]
    exact h
  have he : Fintype.card (Orbit m)*(2^m*Nat.factorial m) = PC m*(2^m*Nat.factorial m) := by
    rw [← h',p4Q2PZ37AUG_pairCount_factorial]
  exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^m*Nat.factorial m) he

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "ip" => inner ℝ

def p4Q2PZ37AUG_weight (m : ℕ) (v : Idx m → E4) (σ : Perm (Idx m)) : ℝ :=
  ∏ i : Fin m, ip (v (σ (i,false))) (v (σ (i,true)))
local notation "Wgt" => p4Q2PZ37AUG_weight

theorem p4Q2PZ37AUG_weight_mul_center (m : ℕ) (v : Idx m → E4)
    (σ : Perm (Idx m)) (c : Center m) :
    Wgt m v (σ*c.1) = Wgt m v σ := by
  let p : Perm (Fin m) := (p4Q2PZ37AUG_encode m c).1
  unfold p4Q2PZ37AUG_weight
  apply Fintype.prod_equiv p
  intro i
  change ip (v (σ (c.1 (i,false)))) (v (σ (c.1 (i,true)))) =
    ip (v (σ (p i,false))) (v (σ (p i,true)))
  have h₀ : c.1 (i,false) = (p i,Bit m c i) := rfl
  have h₁ : c.1 (i,true) = (p i,!(Bit m c i)) :=
    p4Q2PZ37AUG_center_formula m c i true
  rw [h₀,h₁]
  cases hb : Bit m c i with
  | false => rfl
  | true => exact real_inner_comm _ _

def p4Q2PZ37AUG_orbitWeight (m : ℕ) (v : Idx m → E4) (t : Orbit m) : ℝ :=
  Wgt m v (Rep m t)
local notation "OW" => p4Q2PZ37AUG_orbitWeight

theorem p4Q2PZ37AUG_weight_descends (m : ℕ) (v : Idx m → E4) (t : Orbit m)
    (σ : Fiber m t) : Wgt m v σ.1 = OW m v t := by
  let c := (p4Q2PZ37AUG_fiberEquiv m t).symm σ
  have h := congrArg Subtype.val ((p4Q2PZ37AUG_fiberEquiv m t).apply_symm_apply σ)
  change Rep m t*c.1 = σ.1 at h
  change Wgt m v σ.1 = Wgt m v (Rep m t)
  rw [← h,p4Q2PZ37AUG_weight_mul_center]

theorem p4Q2PZ37AUG_sum_descends (m : ℕ) (v : Idx m → E4) :
    (∑ σ : Perm (Idx m), Wgt m v σ) =
      (2^m*(Nat.factorial m : ℝ)) * ∑ t : Orbit m, OW m v t := by
  calc
    _ = ∑ z : (Σ t : Orbit m, Fiber m t), Wgt m v z.2.1 :=
      Fintype.sum_equiv (p4Q2PZ37AUG_splitEquiv m) _ _ (fun _ => rfl)
    _ = ∑ t : Orbit m, ∑ σ : Fiber m t, Wgt m v σ.1 :=
      Fintype.sum_sigma _
    _ = _ := by
      simp only [p4Q2PZ37AUG_weight_descends,Finset.sum_const,Finset.card_univ,
        p4Q2PZ37AUG_fiber_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        Finset.mul_sum]

def p4Q2PZ37AUG_slotEquiv (m : ℕ) : Idx m ≃ Fin (m+m) :=
  ({ toFun := fun x : Idx m => if x.2 then Sum.inr x.1 else Sum.inl x.1
     invFun := fun x : Fin m ⊕ Fin m => Sum.elim (fun i => (i,false)) (fun i => (i,true)) x
     left_inv := by rintro ⟨i,b⟩; cases b <;> rfl
     right_inv := by intro x; cases x <;> rfl } : Idx m ≃ Fin m ⊕ Fin m).trans finSumFinEquiv
local notation "SlotsEquiv" => p4Q2PZ37AUG_slotEquiv

theorem p4Q2PZ37AUG_slotEquiv_false (m : ℕ) (i : Fin m) :
    SlotsEquiv m (i,false) = Fin.castAdd m i := rfl
theorem p4Q2PZ37AUG_slotEquiv_true (m : ℕ) (i : Fin m) :
    SlotsEquiv m (i,true) = Fin.natAdd m i := rfl

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "eta" => normalizedCompactHaar G
local notation "NC" => p4Q2PZ37AUE_normalizedCount
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

/-- Exact sum over distinct conjugate matching presentations, with the
common coefficient and the fiber cardinality explicitly certified. -/
theorem p4Q2PZ37AUG_all_even_orbit_tensor (m : ℕ) (v : Fin (m+m) → E4) :
    (∫ g : G, ∏ i, ip (v i) (V g) ∂eta) =
      (1/(2^m*(Nat.factorial (m+1) : ℝ))) *
        ∑ t : Orbit m, OW m (fun x => v (SlotsEquiv m x)) t := by
  let e := SlotsEquiv m
  let w : Idx m → E4 := fun x => v (e x)
  have hs : (∑ σ : Perm (Fin (m+m)),
      ∏ i : Fin m, ip (v (σ (Fin.castAdd m i))) (v (σ (Fin.natAdd m i)))) =
      ∑ σ : Perm (Idx m), Wgt m w σ := by
    symm
    apply Fintype.sum_equiv e.permCongr
    intro σ
    unfold p4Q2PZ37AUG_weight
    apply Finset.prod_congr rfl
    intro i _hi
    have hl : e (i,false) = Fin.castAdd m i := p4Q2PZ37AUG_slotEquiv_false m i
    have hr : e (i,true) = Fin.natAdd m i := p4Q2PZ37AUG_slotEquiv_true m i
    rw [← hl,← hr]
    simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,w]
  have hf : (PC m : ℝ)*(2^m*(Nat.factorial m : ℝ)) =
      (Nat.factorial (m+m) : ℝ) := by
    exact_mod_cast p4Q2PZ37AUG_pairCount_factorial m
  have hD : (2:ℝ)^m*(Nat.factorial (m+1) : ℝ) ≠ 0 := by positivity
  have hN : (Nat.factorial (m+m) : ℝ) ≠ 0 := by positivity
  have hc : (NC m/(Nat.factorial (m+m) : ℝ))*(2^m*(Nat.factorial m : ℝ)) =
      1/(2^m*(Nat.factorial (m+1) : ℝ)) := by
    unfold p4Q2PZ37AUE_normalizedCount
    calc
      _ = ((PC m : ℝ)*(2^m*(Nat.factorial m : ℝ))) /
        ((2^m*(Nat.factorial (m+1) : ℝ))*(Nat.factorial (m+m) : ℝ)) := by
          field_simp [hD,hN]
      _ = _ := by rw [hf]; field_simp [hD,hN]
  rw [p4Q2PZ37AUF_all_even_permutation_tensor,hs,p4Q2PZ37AUG_sum_descends,← mul_assoc,hc]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_Slots
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_Center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_center_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_coord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_bit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_center_formula
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_coord_bijective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_encode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_centerEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_center_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_conjugate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_Orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_Fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_rep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_rep_spec
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_conjugate_mul_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_center_of_conjugate_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_fiberEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_fiber_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_splitEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_pairCount_factorial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_orbit_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_weight_mul_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_orbitWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_weight_descends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_sum_descends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_slotEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_slotEquiv_false
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_slotEquiv_true
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUG_all_even_orbit_tensor
