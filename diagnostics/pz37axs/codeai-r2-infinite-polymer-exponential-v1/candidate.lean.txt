import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineAbsolutelyConvergentExponentialFormulaV5_PZ37AXR
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The actual finite-alphabet hard-core Mayer series is the sum over
compatible families, with each ordering counted exactly k! times.
Use finite supports in the ambient polymer alphabet to exhaust the
absolutely summable full cluster and compatible-family series. The
original Wilson partition is obtained only after specializing eta=0.
All statements concern the fixed finite lattice and the explicit AWX
threshold. No thermodynamic or continuum limit is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Compat" => p4Q2PZ37AWQ_compatible
local notation "P" => p4Q2PZ37AXK_Polymer
local notation "FI" => p4Q2PZ37AXL_FullIndex
local notation "FullTerm" => p4Q2PZ37AXL_fullTerm
local notation "Label" => p4Q2PZ37AXE_Label
local notation "LI" => p4Q2PZ37AXR_LocalIndex
local notation "LT" => p4Q2PZ37AXR_term
local notation "W" => p4Q2PZ37AXR_weight
local notation "MC" => p4Q2PZ37AXP_mayerCoeff
local notation "MR" => p4Q2PZ37AXP_mayerRaw
local notation "FA" => p4Q2PZ37AWR_familyActivity
local notation "Term" => p4Q2PZ37AWM_term

section FiniteAlphabet
variable {n : ℕ} [NeZero n]
variable (u : Finset (Plaquette n → ℕ))

abbrev p4Q2PZ37AXS_LocalFamily :=
  {C : Finset (Plaquette n → ℕ) // C ∈ u.powerset.filter Compat}
local notation "LF" => p4Q2PZ37AXS_LocalFamily

def p4Q2PZ37AXS_good (k : ℕ) (g : Fin k → Label u) : Prop :=
  Function.Injective (fun i => (g i).1) ∧
    Compat (Finset.univ.image (fun i => (g i).1))
local notation "Good" => p4Q2PZ37AXS_good

abbrev p4Q2PZ37AXS_GoodLabel (k : ℕ) := {g : Fin k → Label u // Good u k g}
local notation "GL" => p4Q2PZ37AXS_GoodLabel
abbrev p4Q2PZ37AXS_OrderedFamily (k : ℕ) :=
  Σ C : LF u, Fin k ≃ Label C.1
local notation "OF" => p4Q2PZ37AXS_OrderedFamily

theorem p4Q2PZ37AXS_family_subset (C : LF u) : C.1 ⊆ u :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp C.2).1

theorem p4Q2PZ37AXS_family_compat (C : LF u) : Compat C.1 :=
  (Finset.mem_filter.mp C.2).2

def p4Q2PZ37AXS_label {k : ℕ} (C : LF u) (e : Fin k ≃ Label C.1)
    (i : Fin k) : Label u :=
  ⟨(e i).1,p4Q2PZ37AXS_family_subset u C (e i).2⟩
local notation "Lab" => p4Q2PZ37AXS_label

theorem p4Q2PZ37AXS_image_label {k : ℕ} (C : LF u) (e : Fin k ≃ Label C.1) :
    Finset.univ.image (fun i => (Lab u C e i).1) = C.1 := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
    change (e i).1 = p at hi
    rw [← hi]
    exact (e i).2
  · intro hp
    obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

def p4Q2PZ37AXS_pack {k : ℕ} (x : OF u k) : GL u k :=
  ⟨Lab u x.1 x.2,by
    constructor
    · intro i j h
      apply x.2.injective
      exact Subtype.ext h
    · rw [p4Q2PZ37AXS_image_label]
      exact p4Q2PZ37AXS_family_compat u x.1⟩
local notation "Pack" => p4Q2PZ37AXS_pack

def p4Q2PZ37AXS_familyOf {k : ℕ} (g : GL u k) : LF u :=
  ⟨Finset.univ.image (fun i => (g.1 i).1),by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,g.2.2⟩
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (g.1 i).2⟩
local notation "FamilyOf" => p4Q2PZ37AXS_familyOf

def p4Q2PZ37AXS_orderOf {k : ℕ} (g : GL u k) :
    Fin k ≃ Label (FamilyOf u g).1 :=
  Equiv.ofBijective (fun i => ⟨(g.1 i).1,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) (by
    constructor
    · intro i j h
      exact g.2.1 (congrArg (fun p : Label (FamilyOf u g).1 => p.1) h)
    · intro p
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp p.2
      exact ⟨i,Subtype.ext hi⟩)

theorem p4Q2PZ37AXS_pack_injective (k : ℕ) :
    Function.Injective (Pack u (k := k)) := by
  rintro ⟨C,e⟩ ⟨D,g⟩ h
  have hval : (fun i : Fin k => (Lab u C e i).1) =
      (fun i : Fin k => (Lab u D g i).1) :=
    congrArg (fun f : GL u k => fun i => (f.1 i).1) h
  have hCD : C = D := by
    apply Subtype.ext
    calc
      C.1 = Finset.univ.image (fun i => (Lab u C e i).1) :=
        (p4Q2PZ37AXS_image_label u C e).symm
      _ = Finset.univ.image (fun i => (Lab u D g i).1) := by rw [hval]
      _ = D.1 := p4Q2PZ37AXS_image_label u D g
  subst D
  have heg : e = g := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    exact congrFun hval i
  subst g
  rfl

theorem p4Q2PZ37AXS_pack_surjective (k : ℕ) :
    Function.Surjective (Pack u (k := k)) := by
  intro g
  refine ⟨⟨FamilyOf u g,p4Q2PZ37AXS_orderOf u g⟩,?_⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  rfl

def p4Q2PZ37AXS_orderedEquiv (k : ℕ) : OF u k ≃ GL u k :=
  Equiv.ofBijective (Pack u) ⟨p4Q2PZ37AXS_pack_injective u k,p4Q2PZ37AXS_pack_surjective u k⟩

theorem p4Q2PZ37AXS_ordering_card (C : LF u) (k : ℕ) :
    Fintype.card (Fin k ≃ Label C.1) =
      if k = C.1.card then Nat.factorial k else 0 := by
  have hc : Fintype.card (Label C.1) = C.1.card := Fintype.card_coe _
  by_cases h : k = C.1.card
  · let e : Fin k ≃ Label C.1 := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc,h])
    rw [if_pos h,Fintype.card_equiv e,Fintype.card_fin]
  · haveI : IsEmpty (Fin k ≃ Label C.1) :=
      ⟨fun e => h (by simpa only [Fintype.card_fin,hc] using Fintype.card_congr e)⟩
    rw [if_neg h,Fintype.card_of_isEmpty]

variable (beta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)

theorem p4Q2PZ37AXS_label_product {k : ℕ} (C : LF u) (e : Fin k ≃ Label C.1) :
    (∏ i : Fin k, W u beta 0 S A (Lab u C e i)) = FA beta C.1 S A := by
  simp_rw [p4Q2PZ37AXR_weight_zero_eta]
  calc
    _ = ∏ p : Label C.1, Term beta p.1 S A :=
      Fintype.prod_equiv e (fun i => Term beta (Lab u C e i).1 S A)
        (fun p => Term beta p.1 S A) (fun _ => rfl)
    _ = _ := by
      unfold p4Q2PZ37AWR_familyActivity
      symm
      exact Finset.prod_subtype C.1 (fun _ => Iff.rfl) (fun p => Term beta p S A)

theorem p4Q2PZ37AXS_raw_good_sum (hu : ∀ p ∈ u, Poly p) (k : ℕ) :
    MR u (W u beta 0 S A) k =
      ∑ g : GL u k, ∏ i : Fin k, W u beta 0 S A (g.1 i) := by
  let f : (Fin k → Label u) → ℝ := fun g => ∏ i, W u beta 0 S A (g i)
  have hpair (g : Fin k → Label u) :
      p4Q2PZ37AWY_pairProduct (fun i => (g i).1) = if Good u k g then 1 else 0 := by
    have h := p4Q2PZ37AWY_pair_product_indicator (fun i => (g i).1) (fun i => hu _ (g i).2)
    refine h.trans ?_
    by_cases hg : Good u k g
    · have hg' : Function.Injective (fun i => (g i).1) ∧
          Compat (Finset.univ.image (fun i => (g i).1)) := hg
      exact (if_pos hg').trans (if_pos hg).symm
    · have hg' : ¬ (Function.Injective (fun i => (g i).1) ∧
          Compat (Finset.univ.image (fun i => (g i).1))) := hg
      exact (if_neg hg').trans (if_neg hg).symm
  unfold p4Q2PZ37AXP_mayerRaw
  calc
    _ = ∑ g : Fin k → Label u, if Good u k g then f g else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      rw [hpair g]
      by_cases hg : Good u k g
      · simp only [if_pos hg,one_mul,f]
      · simp only [if_neg hg,zero_mul]
    _ = ∑ g ∈ Finset.univ.filter (Good u k), f g := (Finset.sum_filter _ _).symm
    _ = _ := by
      have hmem : ∀ g : Fin k → Label u,
          g ∈ Finset.univ.filter (Good u k) ↔ Good u k g := by
        intro g
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Finset.sum_subtype (p := Good u k) (Finset.univ.filter (Good u k)) hmem f

theorem p4Q2PZ37AXS_mayer_raw_family (hu : ∀ p ∈ u, Poly p) (k : ℕ) :
    MR u (W u beta 0 S A) k =
      ∑ C : LF u, (if k = C.1.card then (Nat.factorial k : ℝ) else 0) * FA beta C.1 S A := by
  rw [p4Q2PZ37AXS_raw_good_sum u beta S A hu k]
  calc
    _ = ∑ x : OF u k, FA beta x.1.1 S A := by
      symm
      apply Fintype.sum_equiv (p4Q2PZ37AXS_orderedEquiv u k)
      intro x
      exact (p4Q2PZ37AXS_label_product u beta S A x.1 x.2).symm
    _ = ∑ C : LF u, ∑ _e : Fin k ≃ Label C.1, FA beta C.1 S A :=
      Fintype.sum_sigma' (ι := LF u) (α := fun C => Fin k ≃ Label C.1)
        (fun C _ => FA beta C.1 S A)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro C _
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,p4Q2PZ37AXS_ordering_card]
      by_cases h : k = C.1.card
      · simp only [if_pos h]
      · simp only [if_neg h,Nat.cast_zero]

theorem p4Q2PZ37AXS_mayer_coeff_family (hu : ∀ p ∈ u, Poly p) (k : ℕ) :
    MC u (W u beta 0 S A) k =
      ∑ C : LF u, if k = C.1.card then FA beta C.1 S A else 0 := by
  unfold p4Q2PZ37AXP_mayerCoeff
  rw [p4Q2PZ37AXS_mayer_raw_family u beta S A hu k,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro C _
  by_cases h : k = C.1.card
  · simp only [if_pos h]
    field_simp
  · simp only [if_neg h,zero_mul,zero_div]

theorem p4Q2PZ37AXS_mayer_zero_above (hu : ∀ p ∈ u, Poly p) (k : ℕ) (hk : u.card < k) :
    MC u (W u beta 0 S A) k = 0 := by
  rw [p4Q2PZ37AXS_mayer_coeff_family u beta S A hu k]
  apply Finset.sum_eq_zero
  intro C _
  have hc := Finset.card_le_card (p4Q2PZ37AXS_family_subset u C)
  exact if_neg (by omega)

theorem p4Q2PZ37AXS_finite_mayer_family (hu : ∀ p ∈ u, Poly p) :
    (∑' k : ℕ, MC u (W u beta 0 S A) k) = ∑ C : LF u, FA beta C.1 S A := by
  rw [tsum_eq_sum (s := Finset.range (u.card+1))]
  · simp_rw [p4Q2PZ37AXS_mayer_coeff_family u beta S A hu]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro C _
    have hc := Finset.card_le_card (p4Q2PZ37AXS_family_subset u C)
    have hm : C.1.card ∈ Finset.range (u.card+1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single C.1.card]
    · simp
    · intro b _ hb
      exact if_neg hb
    · intro hn
      exact (hn hm).elim
  · intro k hk
    apply p4Q2PZ37AXS_mayer_zero_above u beta S A hu k
    have h : ¬ k < u.card+1 := fun hlt => hk (Finset.mem_range.mpr hlt)
    omega

theorem p4Q2PZ37AXS_finite_family_exponential (hu : ∀ p ∈ u, Poly p)
    (alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+0) alpha) :
    (∑ C : LF u, FA beta C.1 S A) =
      Real.exp (∑' x : LI u, LT u (W u beta 0 S A) x) := by
  rw [← p4Q2PZ37AXS_finite_mayer_family u beta S A hu]
  exact p4Q2PZ37AXR_finite_genuine_exponential u hu beta 0 S A alpha ha hb
end FiniteAlphabet

section Exhaustion
variable {I L : Type*}

theorem p4Q2PZ37AXS_restrict_tendsto (s : I → Finset L) (f : I → ℝ)
    (hf : Summable (fun x => ‖f x‖)) (q : L → Prop) [DecidablePred q]
    (hq : ∀ x a, a ∈ s x → q a) :
    Tendsto (fun u : Finset L => ∑' x : {x : I // s x ⊆ u.filter q}, f x.1)
      atTop (𝓝 (∑' x : I, f x)) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨t,ht⟩ := summable_iff_vanishing_norm.mp hf (eps/2) (by linarith)
  refine ⟨t.biUnion s,?_⟩
  intro u hu
  let Q : Set I := {x | s x ⊆ u.filter q}
  have hsub : ∀ x ∈ t, x ∈ Q := by
    intro x hx a ha
    exact Finset.mem_filter.mpr ⟨hu (Finset.mem_biUnion.mpr ⟨x,hx,ha⟩),hq x a ha⟩
  have hQ : Summable (fun x : Q => f x.1) :=
    hf.of_norm.comp_injective Subtype.val_injective
  have hQc : Summable (fun x : (Qᶜ : Set I) => f x.1) :=
    hf.of_norm.comp_injective Subtype.val_injective
  have habs : Summable (fun x : (Qᶜ : Set I) => ‖f x.1‖) :=
    hf.comp_injective Subtype.val_injective
  have htail : (∑' x : (Qᶜ : Set I), ‖f x.1‖) ≤ eps/2 := by
    apply Real.tsum_le_of_sum_le (fun _ => norm_nonneg _)
    intro F
    let e : (Qᶜ : Set I) ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
    have hd : Disjoint (F.map e) t := by
      apply Finset.disjoint_left.mpr
      intro y hy hyt
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hy
      exact x.2 (hsub x.1 hyt)
    have h := ht (F.map e) hd
    rw [Finset.sum_map] at h
    have hn : 0 ≤ ∑ x ∈ F, ‖f x.1‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    change ‖∑ x ∈ F, ‖f x.1‖‖ < eps/2 at h
    rw [Real.norm_eq_abs,abs_of_nonneg hn] at h
    exact h.le
  have hnorm := norm_tsum_le_tsum_norm habs
  have hsplit : (∑' x : Q, f x.1) + (∑' x : (Qᶜ : Set I), f x.1) = ∑' x : I, f x :=
    hQ.tsum_add_tsum_compl hQc
  change dist (∑' x : Q, f x.1) (∑' x : I, f x) < eps
  rw [dist_eq_norm,← hsplit]
  have he : (∑' x : Q, f x.1) - ((∑' x : Q, f x.1) + (∑' x : (Qᶜ : Set I), f x.1)) =
      -(∑' x : (Qᶜ : Set I), f x.1) := by ring
  rw [he,norm_neg]
  exact (hnorm.trans htail).trans_lt (by linarith)
end Exhaustion

section Global
variable {n : ℕ} [NeZero n]
local notation "LF" => p4Q2PZ37AXS_LocalFamily
abbrev p4Q2PZ37AXS_Family (n : ℕ) [NeZero n] :=
  {C : Finset (Plaquette n → ℕ) // Compat C}
local notation "CF" => p4Q2PZ37AXS_Family

def p4Q2PZ37AXS_cut (u : Finset (Plaquette n → ℕ)) := u.filter Poly
local notation "Cut" => p4Q2PZ37AXS_cut

theorem p4Q2PZ37AXS_cut_poly (u : Finset (Plaquette n → ℕ)) :
    ∀ p ∈ Cut u, Poly p := fun _ hp => (Finset.mem_filter.mp hp).2

def p4Q2PZ37AXS_familyRestrictEquiv (u : Finset (Plaquette n → ℕ)) :
    LF u ≃ {C : CF n // C.1 ⊆ u} where
  toFun C := ⟨⟨C.1,p4Q2PZ37AXS_family_compat u C⟩,p4Q2PZ37AXS_family_subset u C⟩
  invFun C := ⟨C.1.1,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr C.2,C.1.2⟩⟩
  left_inv C := by cases C; rfl
  right_inv C := by rcases C with ⟨⟨C,hC⟩,hU⟩; rfl

def p4Q2PZ37AXS_clusterSupport (x : FI n) : Finset (Plaquette n → ℕ) :=
  Finset.univ.image (fun i : Fin (x.1+1) => (x.2 i).1)
local notation "Support" => p4Q2PZ37AXS_clusterSupport

theorem p4Q2PZ37AXS_cluster_support_poly (x : FI n) (p : Plaquette n → ℕ)
    (hp : p ∈ Support x) : Poly p := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact (x.2 i).2

def p4Q2PZ37AXS_clusterRestrictEquiv (u : Finset (Plaquette n → ℕ))
    (hu : ∀ p ∈ u, Poly p) : LI u ≃ {x : FI n // Support x ⊆ u} where
  toFun x := ⟨p4Q2PZ37AXR_embed u hu x,by
    intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
    change (x.2 i).1 = p at hi
    rw [← hi]
    exact (x.2 i).2⟩
  invFun x := ⟨x.1.1,fun i => ⟨(x.1.2 i).1,x.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩⟩
  left_inv x := by
    rcases x with ⟨m,g⟩
    change (⟨m,fun i => ⟨(g i).1,_⟩⟩ : LI u) = ⟨m,g⟩
    congr
  right_inv x := by
    rcases x with ⟨⟨m,g⟩,hg⟩
    apply Subtype.ext
    change (⟨m,fun i => ⟨(g i).1,_⟩⟩ : FI n) = ⟨m,g⟩
    congr

variable (beta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)

theorem p4Q2PZ37AXS_local_family_tsum (u : Finset (Plaquette n → ℕ)) :
    (∑ C : LF u, FA beta C.1 S A) =
      ∑' C : {C : CF n // C.1 ⊆ u}, FA beta C.1.1 S A := by
  calc
    _ = ∑' C : LF u, FA beta C.1 S A := (tsum_fintype _).symm
    _ = _ := (p4Q2PZ37AXS_familyRestrictEquiv u).tsum_eq
      (fun C : {C : CF n // C.1 ⊆ u} => FA beta C.1.1 S A)

theorem p4Q2PZ37AXS_local_cluster_tsum (u : Finset (Plaquette n → ℕ))
    (hu : ∀ p ∈ u, Poly p) :
    (∑' x : LI u, LT u (W u beta 0 S A) x) =
      ∑' x : {x : FI n // Support x ⊆ u}, FullTerm beta 0 S A x.1 := by
  calc
    _ = ∑' x : LI u, FullTerm beta 0 S A (p4Q2PZ37AXR_embed u hu x) :=
      tsum_congr (p4Q2PZ37AXR_term_transport u hu beta 0 S A)
    _ = _ := (p4Q2PZ37AXS_clusterRestrictEquiv u hu).tsum_eq
      (fun x : {x : FI n // Support x ⊆ u} => FullTerm beta 0 S A x.1)

theorem p4Q2PZ37AXS_family_tendsto :
    Tendsto (fun u : Finset (Plaquette n → ℕ) => ∑ C : LF (Cut u), FA beta C.1 S A)
      atTop (𝓝 (∑' C : CF n, FA beta C.1 S A)) := by
  have h := p4Q2PZ37AXS_restrict_tendsto (fun C : CF n => C.1) (fun C => FA beta C.1 S A)
    (p4Q2PZ37AWR_family_absolute_series beta S A) Poly (fun C p hp => C.2.1 p hp)
  refine h.congr' (Filter.Eventually.of_forall fun u => ?_)
  exact (p4Q2PZ37AXS_local_family_tsum beta S A (Cut u)).symm

theorem p4Q2PZ37AXS_cluster_tendsto (alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+0) alpha) :
    Tendsto (fun u : Finset (Plaquette n → ℕ) => ∑' x : LI (Cut u), LT (Cut u) (W (Cut u) beta 0 S A) x)
      atTop (𝓝 (∑' x : FI n, FullTerm beta 0 S A x)) := by
  have hs : Summable (fun x : FI n => ‖FullTerm beta 0 S A x‖) := by
    simpa only [Real.norm_eq_abs] using p4Q2PZ37AXL_full_abs_summable beta 0 S A alpha ha hb
  have h := p4Q2PZ37AXS_restrict_tendsto Support (FullTerm beta 0 S A) hs Poly
    p4Q2PZ37AXS_cluster_support_poly
  refine h.congr' (Filter.Eventually.of_forall fun u => ?_)
  exact (p4Q2PZ37AXS_local_cluster_tsum beta S A (Cut u) (p4Q2PZ37AXS_cut_poly u)).symm

theorem p4Q2PZ37AXS_infinite_family_exponential (alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+0) alpha) :
    (∑' C : CF n, FA beta C.1 S A) =
      Real.exp (∑' x : FI n, FullTerm beta 0 S A x) := by
  have hC := p4Q2PZ37AXS_cluster_tendsto beta S A alpha ha hb
  have hE := (Real.continuous_exp.tendsto (∑' x : FI n, FullTerm beta 0 S A x)).comp hC
  have hE' : Tendsto (fun u : Finset (Plaquette n → ℕ) => ∑ C : LF (Cut u), FA beta C.1 S A)
      atTop (𝓝 (Real.exp (∑' x : FI n, FullTerm beta 0 S A x))) := by
    refine hE.congr' (Filter.Eventually.of_forall fun u => ?_)
    exact (p4Q2PZ37AXS_finite_family_exponential (Cut u) beta S A (p4Q2PZ37AXS_cut_poly u) alpha ha hb).symm
  exact tendsto_nhds_unique (p4Q2PZ37AXS_family_tendsto beta S A) hE'

local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local notation "Mu" => p4Q2PZ37AWH_measure
local notation "Action" => p4Q2PZ37AWJ_action

theorem p4Q2PZ37AXS_wilson_partition_exponential (alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+0) alpha) :
    (∫ U : Edge n → G, Real.exp (-beta * Action U) ∂Mu S A) =
      Real.exp (-beta * (Fintype.card (Plaquette n) : ℝ) + ∑' x : FI n, FullTerm beta 0 S A x) := by
  rw [p4Q2PZ37AWR_partition_function beta S A,
    p4Q2PZ37AXS_infinite_family_exponential beta S A alpha ha hb,Real.exp_add]

theorem p4Q2PZ37AXS_wilson_log_partition (alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+0) alpha) :
    Real.log (∫ U : Edge n → G, Real.exp (-beta * Action U) ∂Mu S A) =
      -beta * (Fintype.card (Plaquette n) : ℝ) + ∑' x : FI n, FullTerm beta 0 S A x := by
  rw [p4Q2PZ37AXS_wilson_partition_exponential beta S A alpha ha hb,Real.log_exp]
end Global
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_LocalFamily
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_good
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_GoodLabel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_OrderedFamily
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_family_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_family_compat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_label
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_image_label
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_pack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_familyOf
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_orderOf
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_pack_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_pack_surjective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_orderedEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_ordering_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_label_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_raw_good_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_mayer_raw_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_mayer_coeff_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_mayer_zero_above
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_finite_mayer_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_finite_family_exponential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_restrict_tendsto
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_Family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_cut_poly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_familyRestrictEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_clusterSupport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_cluster_support_poly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_clusterRestrictEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_local_family_tsum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_local_cluster_tsum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_family_tendsto
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_cluster_tendsto
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_infinite_family_exponential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_wilson_partition_exponential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXS_wilson_log_partition
