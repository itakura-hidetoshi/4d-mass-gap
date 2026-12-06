import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalAllEvenHaarRecurrenceV5_PZ37AUE
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! AUF R3A: diagonal uniqueness by finite coefficient comparison and
currying; genuine mixed Haar tensor as an average of paired products
over permutations. Conversion to AUD canonical matching rows is a
separate fiber-count problem. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Topology Classical BigOperators InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "eta" => normalizedCompactHaar G
local notation "ip" => inner ℝ
local notation "M" => p4Q2PZ37AUD_moment
local notation "NC" => p4Q2PZ37AUE_normalizedCount

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

abbrev p4Q2PZ37AUF_Form (k : ℕ) := MultilinearMap ℝ (fun _ : Fin k => E4) ℝ
local notation "Form" => p4Q2PZ37AUF_Form

def p4Q2PZ37AUF_SwapSym (k : ℕ) (f : Form k) : Prop :=
  ∀ (v : Fin k → E4) (i j : Fin k), f (fun l => v (Equiv.swap i j l)) = f v
local notation "Sym" => p4Q2PZ37AUF_SwapSym

def p4Q2PZ37AUF_diagPoly (k : ℕ) (f : Form k) (x y : E4) : Polynomial ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
    Polynomial.monomial s.card (f (s.piecewise (fun _ => y) (fun _ => x)))
local notation "DP" => p4Q2PZ37AUF_diagPoly

theorem p4Q2PZ37AUF_diagPoly_eval (k : ℕ) (f : Form k) (x y : E4) (t : ℝ) :
    (DP k f x y).eval t = f (fun _ => t • y+x) := by
  calc
    _ = ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
        f (s.piecewise (fun _ => y) (fun _ => x))*t^s.card := by
      unfold p4Q2PZ37AUF_diagPoly
      rw [Polynomial.eval_finset_sum]
      simp only [Polynomial.eval_monomial]
    _ = ∑ s ∈ (Finset.univ : Finset (Fin k)).powerset,
        f (s.piecewise (fun _ => t • y) (fun _ => x)) := by
      apply Finset.sum_congr rfl
      intro s _hs
      let z := s.piecewise (fun _ => y) (fun _ => x)
      have hz : s.piecewise (fun _ => t • y) (fun _ => x) =
          s.piecewise (fun i => t • z i) z := by
        funext i
        by_cases hi : i ∈ s <;> simp [z,Finset.piecewise,hi]
      rw [hz,f.map_piecewise_smul]
      simp only [Finset.prod_const,smul_eq_mul]
      exact mul_comm _ _
    _ = _ := by
      rw [Finset.powerset_univ]
      exact (f.map_add_univ (fun _ => t • y) (fun _ => x)).symm

theorem p4Q2PZ37AUF_singleton_value (k : ℕ) (f : Form (k+1)) (hf : Sym (k+1) f)
    (x y : E4) (i : Fin (k+1)) :
    f (({i} : Finset (Fin (k+1))).piecewise (fun _ => y) (fun _ => x)) =
      f (Fin.cons y (fun _ => x)) := by
  let z := ({(0 : Fin (k+1))} : Finset (Fin (k+1))).piecewise
    (fun _ => y) (fun _ => x)
  have hz : z = Fin.cons y (fun _ => x) := by
    funext l
    refine Fin.cases ?_ (fun j => ?_) l <;> simp [z]
  have he : (fun l => z (Equiv.swap 0 i l)) =
      ({i} : Finset (Fin (k+1))).piecewise (fun _ => y) (fun _ => x) := by
    funext l
    have hiff : Equiv.swap (0 : Fin (k+1)) i l = 0 ↔ l = i := by
      constructor
      · intro h
        apply (Equiv.swap (0 : Fin (k+1)) i).injective
        rw [h,Equiv.swap_apply_right]
      · rintro rfl
        exact Equiv.swap_apply_right _ _
    simp only [z,Finset.piecewise,Finset.mem_singleton,hiff]
  rw [← he,hf z 0 i,hz]

theorem p4Q2PZ37AUF_diagPoly_coeff_one (k : ℕ) (f : Form (k+1)) (hf : Sym (k+1) f)
    (x y : E4) :
    (DP (k+1) f x y).coeff 1 = ((k+1 : ℕ) : ℝ)*f (Fin.cons y (fun _ => x)) := by
  unfold p4Q2PZ37AUF_diagPoly
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [← Finset.sum_filter,← Finset.powersetCard_eq_filter,Finset.powersetCard_one,Finset.sum_map]
  change (∑ i : Fin (k+1), f (({i} : Finset (Fin (k+1))).piecewise
    (fun _ => y) (fun _ => x))) = _
  simp only [p4Q2PZ37AUF_singleton_value k f hf x y,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

theorem p4Q2PZ37AUF_curry_diag_zero (k : ℕ) (f : Form (k+1)) (hf : Sym (k+1) f)
    (h : ∀ x : E4, f (fun _ => x) = 0) (x y : E4) :
    f.curryLeft y (fun _ => x) = 0 := by
  have hp : DP (k+1) f x y = 0 := by
    apply Polynomial.funext
    intro t
    rw [p4Q2PZ37AUF_diagPoly_eval,h,Polynomial.eval_zero]
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff 1) hp
  change (DP (k+1) f x y).coeff 1 = (0 : Polynomial ℝ).coeff 1 at hc
  rw [p4Q2PZ37AUF_diagPoly_coeff_one k f hf,Polynomial.coeff_zero] at hc
  change f (Fin.cons y (fun _ => x)) = 0
  exact (mul_eq_zero.mp hc).resolve_left (by positivity)

theorem p4Q2PZ37AUF_curry_sym (k : ℕ) (f : Form (k+1)) (hf : Sym (k+1) f)
    (y : E4) : Sym k (f.curryLeft y) := by
  intro v i j
  have he : (fun l : Fin (k+1) =>
      Fin.cons (α := fun _ : Fin (k+1) => E4) y v (Equiv.swap i.succ j.succ l)) =
      Fin.cons (α := fun _ : Fin (k+1) => E4) y (fun l : Fin k => v (Equiv.swap i j l)) := by
    funext l
    refine Fin.cases ?_ (fun q => ?_) l
    · have hi0 : (0 : Fin (k+1)) ≠ i.succ := by
        intro e
        have hv := congrArg Fin.val e
        change 0 = i.val + 1 at hv
        omega
      have hj0 : (0 : Fin (k+1)) ≠ j.succ := by
        intro e
        have hv := congrArg Fin.val e
        change 0 = j.val + 1 at hv
        omega
      have h0 : Equiv.swap i.succ j.succ (0 : Fin (k+1)) = 0 :=
        Equiv.swap_apply_of_ne_of_ne hi0 hj0
      rw [h0]
      simp only [Fin.cons_zero]
    · have hs : Equiv.swap i.succ j.succ q.succ = (Equiv.swap i j q).succ := by
        by_cases hq : q = i
        · subst q
          simp only [Equiv.swap_apply_left]
        · by_cases hq' : q = j
          · subst q
            simp only [Equiv.swap_apply_right]
          · have h1 : q.succ ≠ i.succ := by
              intro e
              apply hq
              apply Fin.ext
              have h := congrArg Fin.val e
              simp only [Fin.val_succ] at h
              omega
            have h2 : q.succ ≠ j.succ := by
              intro e
              apply hq'
              apply Fin.ext
              have h := congrArg Fin.val e
              simp only [Fin.val_succ] at h
              omega
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2,Equiv.swap_apply_of_ne_of_ne hq hq']
      rw [hs]
      simp only [Fin.cons_succ]
  change f (Fin.cons (α := fun _ : Fin (k+1) => E4) y
    (fun l : Fin k => v (Equiv.swap i j l))) = f (Fin.cons y v)
  rw [← he,hf]

theorem p4Q2PZ37AUF_zero_of_diagonal (k : ℕ) (f : Form k) (hf : Sym k f)
    (h : ∀ x : E4, f (fun _ => x) = 0) : f = 0 := by
  induction k with
  | zero =>
    ext v
    have hv : v = fun _ => (0 : E4) := funext (fun i => Fin.elim0 i)
    rw [hv,MultilinearMap.zero_apply]
    exact h 0
  | succ k ih =>
    ext v
    have hc : f.curryLeft (v 0) = 0 :=
      ih (f.curryLeft (v 0)) (p4Q2PZ37AUF_curry_sym k f hf _)
        (fun x => p4Q2PZ37AUF_curry_diag_zero k f hf h x _)
    have hh := congrArg (fun g : Form k => g (Fin.tail v)) hc
    change f (Fin.cons (v 0) (Fin.tail v)) = 0 at hh
    rw [Fin.cons_self_tail] at hh
    exact hh

theorem p4Q2PZ37AUF_diagonal_ext (k : ℕ) (f g : Form k)
    (hf : Sym k f) (hg : Sym k g)
    (h : ∀ x : E4, f (fun _ => x) = g (fun _ => x)) : f = g := by
  apply sub_eq_zero.mp
  apply p4Q2PZ37AUF_zero_of_diagonal k (f-g)
  · intro v i j
    simp only [MultilinearMap.sub_apply,hf v i j,hg v i j]
  · intro x
    simp only [MultilinearMap.sub_apply,h x,sub_self]

private theorem p4Q2PZ37AUF_linear_cont (a : E4) :
    Continuous (fun g : G => ip a (V g)) :=
  continuous_const.inner
    (continuous_subtype_val.comp p4Q2PZ37ADU_originalSU2ToSphere_continuous)

private theorem p4Q2PZ37AUF_prod_integrable (k : ℕ) (v : Fin k → E4) :
    Integrable (fun g : G => ∏ i, ip (v i) (V g)) eta :=
  (continuous_finset_prod _ (fun i _ => p4Q2PZ37AUF_linear_cont (v i))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def p4Q2PZ37AUF_pointTensor (k : ℕ) (g : G) : Form k :=
  (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap
    (fun _ => { toFun := fun a => ip a (V g)
                map_add' := fun a b => inner_add_left a b (V g)
                map_smul' := fun t a => by
                  change ip (t • a) (V g) = t*ip a (V g)
                  exact real_inner_smul_left _ _ _ })
local notation "PT" => p4Q2PZ37AUF_pointTensor

theorem p4Q2PZ37AUF_pointTensor_eval (k : ℕ) (g : G) (v : Fin k → E4) :
    PT k g v = ∏ i, ip (v i) (V g) := rfl

def p4Q2PZ37AUF_haarTensor (k : ℕ) : Form k where
  toFun v := ∫ g : G, ∏ i, ip (v i) (V g) ∂eta
  map_update_add' v i x y := by
    have he : (fun g : G => ∏ j, ip ((Function.update v i (x+y)) j) (V g)) =
        fun g => (∏ j, ip ((Function.update v i x) j) (V g))+
          (∏ j, ip ((Function.update v i y) j) (V g)) := by
      funext g
      exact (PT k g).map_update_add v i x y
    change (∫ g : G, ∏ j, ip ((Function.update v i (x+y)) j) (V g) ∂eta) = _
    rw [he,integral_add (p4Q2PZ37AUF_prod_integrable k _) (p4Q2PZ37AUF_prod_integrable k _)]
  map_update_smul' v i t x := by
    have he : (fun g : G => ∏ j, ip ((Function.update v i (t • x)) j) (V g)) =
        fun g => t*(∏ j, ip ((Function.update v i x) j) (V g)) := by
      funext g
      exact (PT k g).map_update_smul v i t x
    change (∫ g : G, ∏ j, ip ((Function.update v i (t • x)) j) (V g) ∂eta) = _
    rw [he,integral_const_mul]
    all_goals rfl
local notation "HT" => p4Q2PZ37AUF_haarTensor

theorem p4Q2PZ37AUF_haarTensor_eval (k : ℕ) (v : Fin k → E4) :
    HT k v = ∫ g : G, ∏ i, ip (v i) (V g) ∂eta := rfl

theorem p4Q2PZ37AUF_haarTensor_sym (k : ℕ) : Sym k (HT k) := by
  intro v i j
  rw [p4Q2PZ37AUF_haarTensor_eval,p4Q2PZ37AUF_haarTensor_eval]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change (∏ l, ip (v (Equiv.swap i j l)) (V g)) = ∏ l, ip (v l) (V g)
  exact Fintype.prod_equiv (Equiv.swap i j) _ _ (fun _ => rfl)

theorem p4Q2PZ37AUF_haarTensor_diag (k : ℕ) (a : E4) :
    HT k (fun _ => a) = M k a := by
  rw [p4Q2PZ37AUF_haarTensor_eval]
  unfold p4Q2PZ37AUD_moment
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem p4Q2PZ37AUF_pair_left (m : ℕ) [DecidableEq (Fin m ⊕ Fin m)]
    (v : Fin m ⊕ Fin m → E4)
    (i : Fin m) (x : E4) :
    (∏ j : Fin m, ip (Function.update v (Sum.inl i) x (Sum.inl j))
      (Function.update v (Sum.inl i) x (Sum.inr j))) =
    (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, ip (v (Sum.inl j)) (v (Sum.inr j)))*
      ip x (v (Sum.inr i)) := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne,hne]
  · simp

private theorem p4Q2PZ37AUF_pair_right (m : ℕ) [DecidableEq (Fin m ⊕ Fin m)]
    (v : Fin m ⊕ Fin m → E4)
    (i : Fin m) (x : E4) :
    (∏ j : Fin m, ip (Function.update v (Sum.inr i) x (Sum.inl j))
      (Function.update v (Sum.inr i) x (Sum.inr j))) =
    (∏ j ∈ (Finset.univ : Finset (Fin m)).erase i, ip (v (Sum.inl j)) (v (Sum.inr j)))*
      ip (v (Sum.inl i)) x := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne,hne]
  · simp

def p4Q2PZ37AUF_pairRaw (m : ℕ) : MultilinearMap ℝ (fun _ : Fin m ⊕ Fin m => E4) ℝ where
  toFun v := ∏ i : Fin m, ip (v (Sum.inl i)) (v (Sum.inr i))
  map_update_add' v i x y := by
    rcases i with i | i
    · change (∏ j : Fin m, ip (Function.update v (Sum.inl i) (x+y) (Sum.inl j))
        (Function.update v (Sum.inl i) (x+y) (Sum.inr j))) =
        (∏ j : Fin m, ip (Function.update v (Sum.inl i) x (Sum.inl j))
        (Function.update v (Sum.inl i) x (Sum.inr j))) + (∏ j : Fin m, ip (Function.update v (Sum.inl i) y (Sum.inl j))
        (Function.update v (Sum.inl i) y (Sum.inr j)))
      rw [p4Q2PZ37AUF_pair_left m v i (x+y),
        p4Q2PZ37AUF_pair_left m v i x,p4Q2PZ37AUF_pair_left m v i y,
        inner_add_left]
      ring
    · change (∏ j : Fin m, ip (Function.update v (Sum.inr i) (x+y) (Sum.inl j))
        (Function.update v (Sum.inr i) (x+y) (Sum.inr j))) =
        (∏ j : Fin m, ip (Function.update v (Sum.inr i) x (Sum.inl j))
        (Function.update v (Sum.inr i) x (Sum.inr j))) + (∏ j : Fin m, ip (Function.update v (Sum.inr i) y (Sum.inl j))
        (Function.update v (Sum.inr i) y (Sum.inr j)))
      rw [p4Q2PZ37AUF_pair_right m v i (x+y),
        p4Q2PZ37AUF_pair_right m v i x,p4Q2PZ37AUF_pair_right m v i y,
        inner_add_right]
      ring
  map_update_smul' v i t x := by
    rcases i with i | i
    · change (∏ j : Fin m, ip (Function.update v (Sum.inl i) (t • x) (Sum.inl j))
        (Function.update v (Sum.inl i) (t • x) (Sum.inr j))) = t * (∏ j : Fin m, ip (Function.update v (Sum.inl i) x (Sum.inl j))
        (Function.update v (Sum.inl i) x (Sum.inr j)))
      rw [p4Q2PZ37AUF_pair_left m v i (t • x),p4Q2PZ37AUF_pair_left m v i x,
        real_inner_smul_left]
      ring
    · change (∏ j : Fin m, ip (Function.update v (Sum.inr i) (t • x) (Sum.inl j))
        (Function.update v (Sum.inr i) (t • x) (Sum.inr j))) = t * (∏ j : Fin m, ip (Function.update v (Sum.inr i) x (Sum.inl j))
        (Function.update v (Sum.inr i) x (Sum.inr j)))
      rw [p4Q2PZ37AUF_pair_right m v i (t • x),p4Q2PZ37AUF_pair_right m v i x,
        real_inner_smul_right]
      ring
local notation "PR" => p4Q2PZ37AUF_pairRaw

theorem p4Q2PZ37AUF_pairRaw_eval (m : ℕ) (v : Fin m ⊕ Fin m → E4) :
    PR m v = ∏ i : Fin m, ip (v (Sum.inl i)) (v (Sum.inr i)) := rfl

def p4Q2PZ37AUF_pairBase (m : ℕ) : Form (m+m) :=
  (PR m).domDomCongr (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m+m))
local notation "PB" => p4Q2PZ37AUF_pairBase

theorem p4Q2PZ37AUF_pairBase_eval (m : ℕ) (v : Fin (m+m) → E4) :
    PB m v = ∏ i : Fin m, ip (v (Fin.castAdd m i)) (v (Fin.natAdd m i)) := rfl

theorem p4Q2PZ37AUF_pairBase_diag (m : ℕ) (a : E4) :
    PB m (fun _ => a) = (ip a a)^m := by
  rw [p4Q2PZ37AUF_pairBase_eval]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def p4Q2PZ37AUF_pairedAverage (m : ℕ) : Form (m+m) :=
  (NC m / (Nat.factorial (m+m) : ℝ)) •
    (∑ σ : Equiv.Perm (Fin (m+m)), (PB m).domDomCongr σ)
local notation "PA" => p4Q2PZ37AUF_pairedAverage

theorem p4Q2PZ37AUF_pairedAverage_eval (m : ℕ) (v : Fin (m+m) → E4) :
    PA m v = (NC m / (Nat.factorial (m+m) : ℝ)) *
      ∑ σ : Equiv.Perm (Fin (m+m)), PB m (fun i => v (σ i)) := by
  unfold p4Q2PZ37AUF_pairedAverage
  simp only [MultilinearMap.smul_apply,MultilinearMap.sum_apply,smul_eq_mul]
  all_goals rfl

theorem p4Q2PZ37AUF_pairedAverage_sym (m : ℕ) : Sym (m+m) (PA m) := by
  intro v i j
  rw [p4Q2PZ37AUF_pairedAverage_eval,p4Q2PZ37AUF_pairedAverage_eval]
  congr 1
  let t := Equiv.swap i j
  let e : Equiv.Perm (Fin (m+m)) ≃ Equiv.Perm (Fin (m+m)) :=
    { toFun := fun σ => t*σ
      invFun := fun σ => t⁻¹*σ
      left_inv := fun σ => by simp [← mul_assoc]
      right_inv := fun σ => by simp [← mul_assoc] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem p4Q2PZ37AUF_pairedAverage_diag (m : ℕ) (a : E4) :
    PA m (fun _ => a) = (ip a a)^m*NC m := by
  rw [p4Q2PZ37AUF_pairedAverage_eval]
  simp only [p4Q2PZ37AUF_pairBase_diag,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have hn : (Nat.factorial (m+m) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (m+m)
  field_simp [hn]

/-- The exact arbitrary-even mixed Haar tensor in permutation form.
Conversion to each canonical matching counted once is separate. -/
theorem p4Q2PZ37AUF_all_even_permutation_tensor (m : ℕ) (v : Fin (m+m) → E4) :
    (∫ g : G, ∏ i, ip (v i) (V g) ∂eta) =
      (NC m / (Nat.factorial (m+m) : ℝ)) *
        ∑ σ : Equiv.Perm (Fin (m+m)),
          ∏ i : Fin m, ip (v (σ (Fin.castAdd m i))) (v (σ (Fin.natAdd m i))) := by
  have he : HT (m+m) = PA m := by
    apply p4Q2PZ37AUF_diagonal_ext (m+m) _ _ (p4Q2PZ37AUF_haarTensor_sym _) (p4Q2PZ37AUF_pairedAverage_sym m)
    intro a
    rw [p4Q2PZ37AUF_haarTensor_diag,p4Q2PZ37AUF_pairedAverage_diag]
    rw [show m+m = 2*m by omega,p4Q2PZ37AUE_all_even]
  have h := congrArg (fun f : Form (m+m) => f v) he
  change HT (m+m) v = PA m v at h
  rw [p4Q2PZ37AUF_haarTensor_eval,p4Q2PZ37AUF_pairedAverage_eval] at h
  simpa only [p4Q2PZ37AUF_pairBase_eval] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_Form
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_SwapSym
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_diagPoly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_diagPoly_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_singleton_value
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_diagPoly_coeff_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_curry_diag_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_curry_sym
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_zero_of_diagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_diagonal_ext
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pointTensor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pointTensor_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_haarTensor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_haarTensor_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_haarTensor_sym
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_haarTensor_diag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pairRaw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pairRaw_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pairBase
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pairBase_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pairBase_diag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pairedAverage
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pairedAverage_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pairedAverage_sym
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_pairedAverage_diag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUF_all_even_permutation_tensor
