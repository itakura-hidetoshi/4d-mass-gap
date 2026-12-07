import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuinePositiveSizeProfileCountingV5_PZ37AXQ
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! From AXQ's finite normalized coefficients to an absolutely convergent
exponential identity over a finite genuine polymer alphabet. The signed
activity is exactly AXK's activity (including eta); the uniform absolute
bound is inherited from AXL by an actual injective label map.
Positive sizes retain every ordered slot and are reindexed by total degree.
No infinite-alphabet partition-function identification is asserted. -/
namespace MGAP4D.MathlibAnalytic
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "P" => p4Q2PZ37AXK_Polymer
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Label" => p4Q2PZ37AXE_Label
local notation "FI" => p4Q2PZ37AXL_FullIndex
local notation "FullTerm" => p4Q2PZ37AXL_fullTerm
local notation "Signed" => p4Q2PZ37AXK_signedActivity
local notation "CC" => p4Q2PZ37AXP_connectedCoeff
local notation "MC" => p4Q2PZ37AXP_mayerCoeff
local notation "SC" => p4Q2PZ37AXQ_SizeCode

section Restriction
variable {n : ℕ} [NeZero n] (u : Finset (Plaquette n → ℕ))

def p4Q2PZ37AXR_weight (beta eta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (p : Label u) : ℝ := Signed beta eta S A p.1
local notation "W" => p4Q2PZ37AXR_weight

theorem p4Q2PZ37AXR_weight_zero_eta (beta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (p : Label u) :
    W u beta 0 S A p = p4Q2PZ37AWM_term beta p.1 S A := by
  simp [p4Q2PZ37AXR_weight,p4Q2PZ37AXK_signedActivity]

theorem p4Q2PZ37AXR_mayer_zero (w : Label u → ℝ) : MC u w 0 = 1 := by
  simp [p4Q2PZ37AXP_mayerCoeff,p4Q2PZ37AXP_mayerRaw,
    p4Q2PZ37AWY_pairProduct,p4Q2PZ37AWY_orderedEdges]

abbrev p4Q2PZ37AXR_LocalIndex :=
  Σ m : ℕ, Fin (m+1) → Label u
local notation "LI" => p4Q2PZ37AXR_LocalIndex

def p4Q2PZ37AXR_embed (hu : ∀ p ∈ u, Poly p) : LI u ↪ FI n where
  toFun x := ⟨x.1,fun i => ⟨(x.2 i).1,hu _ (x.2 i).2⟩⟩
  inj' := by
    rintro ⟨m,f⟩ ⟨j,g⟩ h
    have hm : m = j := congrArg Sigma.fst h
    subst j
    have hh : (fun i : Fin (m+1) => (⟨(f i).1,hu _ (f i).2⟩ : P n)) =
        (fun i : Fin (m+1) => (⟨(g i).1,hu _ (g i).2⟩ : P n)) :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    have hfg : f = g := by
      funext i
      apply Subtype.ext
      exact congrArg (fun q : Fin (m+1) → P n => (q i).1) hh
    subst g
    rfl
local notation "Emb" => p4Q2PZ37AXR_embed

def p4Q2PZ37AXR_term (w : Label u → ℝ) (x : LI u) : ℝ :=
  p4Q2PZ37AXP_connectedWeight u w x.2 / (Nat.factorial (x.1+1) : ℝ)
local notation "LT" => p4Q2PZ37AXR_term

theorem p4Q2PZ37AXR_term_transport (hu : ∀ p ∈ u, Poly p)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) (x : LI u) :
    LT u (W u beta eta S A) x = FullTerm beta eta S A (Emb u hu x) := rfl

theorem p4Q2PZ37AXR_connected_succ_sum (w : Label u → ℝ) (m : ℕ) :
    CC u w (m+1) = ∑ f : Fin (m+1) → Label u, LT u w ⟨m,f⟩ := by
  unfold p4Q2PZ37AXP_connectedCoeff p4Q2PZ37AXP_connectedRaw
  simp only [Finset.sum_div,p4Q2PZ37AXR_term]

theorem p4Q2PZ37AXR_local_abs_summable (hu : ∀ p ∈ u, Poly p)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)
    (alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha) :
    Summable (fun x : LI u => |LT u (W u beta eta S A) x|) := by
  have h := (p4Q2PZ37AXL_full_abs_summable beta eta S A alpha ha hb).comp_injective
    (Emb u hu).injective
  simpa only [Function.comp_def,p4Q2PZ37AXR_term_transport u hu] using h

theorem p4Q2PZ37AXR_connected_abs_summable (w : Label u → ℝ)
    (h : Summable (fun x : LI u => |LT u w x|)) :
    Summable (fun m : ℕ => |CC u w (m+1)|) := by
  have hs := h.sigma
  simp only [tsum_fintype] at hs
  apply hs.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro m
  rw [p4Q2PZ37AXR_connected_succ_sum]
  exact Finset.abs_sum_le_sum_abs _ _

theorem p4Q2PZ37AXR_connected_abs_genuine (hu : ∀ p ∈ u, Poly p)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)
    (alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha) :
    Summable (fun m : ℕ => |CC u (W u beta eta S A) (m+1)|) :=
  p4Q2PZ37AXR_connected_abs_summable u _
    (p4Q2PZ37AXR_local_abs_summable u hu beta eta S A alpha ha hb)

theorem p4Q2PZ37AXR_local_tsum_eq_coeff (w : Label u → ℝ)
    (h : Summable (fun x : LI u => |LT u w x|)) :
    (∑' x : LI u, LT u w x) = ∑' m : ℕ, CC u w (m+1) := by
  have hs : Summable (LT u w) := Summable.of_norm (by simpa only [Real.norm_eq_abs] using h)
  rw [hs.tsum_sigma]
  apply tsum_congr
  intro m
  rw [tsum_fintype,p4Q2PZ37AXR_connected_succ_sum]

theorem p4Q2PZ37AXR_global_tsum_by_degree
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)
    (alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha) :
    (∑' x : FI n, FullTerm beta eta S A x) =
      ∑' m : ℕ, ∑' f : Fin (m+1) → P n, FullTerm beta eta S A ⟨m,f⟩ :=
  (p4Q2PZ37AXL_full_summable beta eta S A alpha ha hb).tsum_sigma
end Restriction

section Profiles
abbrev p4Q2PZ37AXR_PositiveCode (k d : ℕ) :=
  {p : SC k d // (∀ i, 0 < (p i).val) ∧ (∑ i : Fin d, (p i).val) = k}
local notation "PC" => p4Q2PZ37AXR_PositiveCode
abbrev p4Q2PZ37AXR_DegreeFiber (k : ℕ) := Σ j : Fin (k+1), PC k j.val
local notation "DF" => p4Q2PZ37AXR_DegreeFiber
abbrev p4Q2PZ37AXR_DegreeIndex := Σ k : ℕ, DF k
local notation "DI" => p4Q2PZ37AXR_DegreeIndex
abbrev p4Q2PZ37AXR_LengthIndex := Σ d : ℕ, Fin d → ℕ
local notation "PI" => p4Q2PZ37AXR_LengthIndex

def p4Q2PZ37AXR_degree {d : ℕ} (s : Fin d → ℕ) : ℕ :=
  ∑ i, (s i + 1)
local notation "Deg" => p4Q2PZ37AXR_degree

theorem p4Q2PZ37AXR_length_le_degree {d : ℕ} (s : Fin d → ℕ) : d ≤ Deg s := by
  unfold p4Q2PZ37AXR_degree
  calc
    d = ∑ _i : Fin d, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin d, (s i + 1) := Finset.sum_le_sum (fun i _ => by omega)

theorem p4Q2PZ37AXR_size_le_degree {d : ℕ} (s : Fin d → ℕ) (i : Fin d) :
    s i + 1 ≤ Deg s := by
  unfold p4Q2PZ37AXR_degree
  exact Finset.single_le_sum (f := fun j : Fin d => s j + 1)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

def p4Q2PZ37AXR_encode (x : PI) : DI :=
  ⟨Deg x.2,⟨⟨x.1,Nat.lt_succ_of_le (p4Q2PZ37AXR_length_le_degree x.2)⟩,
    ⟨fun i => ⟨x.2 i + 1,Nat.lt_succ_of_le (p4Q2PZ37AXR_size_le_degree x.2 i)⟩,
      ⟨fun i => by
        change 0 < x.2 i + 1
        exact Nat.succ_pos _,rfl⟩⟩⟩⟩

def p4Q2PZ37AXR_decode (x : DI) : PI :=
  ⟨x.2.1.val,fun i => (x.2.2.1 i).val - 1⟩
local notation "Enc" => p4Q2PZ37AXR_encode
local notation "Dec" => p4Q2PZ37AXR_decode

theorem p4Q2PZ37AXR_decode_encode (x : PI) : Dec (Enc x) = x := by
  rcases x with ⟨d,s⟩
  change (⟨d,fun i => s i + 1 - 1⟩ : PI) = ⟨d,s⟩
  simp

theorem p4Q2PZ37AXR_decode_degree (x : DI) : Deg (Dec x).2 = x.1 := by
  rcases x with ⟨k,j,p⟩
  change (∑ i : Fin j.val, ((p.1 i).val - 1 + 1)) = k
  calc
    _ = ∑ i : Fin j.val, (p.1 i).val := by
      apply Finset.sum_congr rfl
      intro i _
      have hp := p.2.1 i
      omega
    _ = k := p.2.2

theorem p4Q2PZ37AXR_decode_injective : Function.Injective Dec := by
  rintro ⟨k,j,p⟩ ⟨l,e,q⟩ h
  have hk := p4Q2PZ37AXR_decode_degree (⟨k,j,p⟩ : DI)
  have hl := p4Q2PZ37AXR_decode_degree (⟨l,e,q⟩ : DI)
  rw [h] at hk
  have hkl : k = l := hk.symm.trans hl
  subst l
  have hd : j.val = e.val := congrArg Sigma.fst h
  have he : j = e := Fin.ext hd
  subst e
  have hh : (fun i : Fin j.val => (p.1 i).val - 1) =
      (fun i : Fin j.val => (q.1 i).val - 1) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hpq : p = q := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := congrFun hh i
    have hp := p.2.1 i
    have hq := q.2.1 i
    omega
  subst q
  rfl

def p4Q2PZ37AXR_profileEquiv : DI ≃ PI where
  toFun := Dec
  invFun := Enc
  left_inv x := p4Q2PZ37AXR_decode_injective (p4Q2PZ37AXR_decode_encode (Dec x))
  right_inv := p4Q2PZ37AXR_decode_encode

def p4Q2PZ37AXR_profileWeight (C : ℕ → ℝ) (x : PI) : ℝ :=
  (∏ i : Fin x.1, C (x.2 i)) / (Nat.factorial x.1 : ℝ)
local notation "PW" => p4Q2PZ37AXR_profileWeight

theorem p4Q2PZ37AXR_finite_coeff_profile {n : ℕ} [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (w : Label u → ℝ) (k : ℕ) :
    MC u w k = ∑ x : DF k, PW (fun m => CC u w (m+1)) (Dec ⟨k,x⟩) := by
  rw [p4Q2PZ37AXQ_finite_exponential_coefficient]
  have hσ : (∑ x : DF k, PW (fun m => CC u w (m+1)) (Dec ⟨k,x⟩)) =
      ∑ j : Fin (k+1), ∑ p : PC k j.val,
        PW (fun m => CC u w (m+1)) (Dec ⟨k,j,p⟩) :=
    Fintype.sum_sigma' (ι := Fin (k+1)) (α := fun j => PC k j.val)
      (fun j p => PW (fun m => CC u w (m+1)) (Dec ⟨k,j,p⟩))
  rw [hσ]
  apply Finset.sum_congr rfl
  intro j _
  let test : SC k j.val → Prop := fun p =>
    (∀ i, 0 < (p i).val) ∧ (∑ i : Fin j.val, (p i).val) = k
  let f : SC k j.val → ℝ := fun p => ∏ i : Fin j.val, CC u w (p i).val
  calc
    _ = (∑ p ∈ Finset.univ.filter test, f p) / (Nat.factorial j.val : ℝ) := by
      simp only [Finset.sum_filter,test,f]
    _ = (∑ p : PC k j.val, f p.1) / (Nat.factorial j.val : ℝ) := by
      have hmem : ∀ p : SC k j.val, p ∈ Finset.univ.filter test ↔ test p := by
        intro p
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact congrArg (fun a : ℝ => a / (Nat.factorial j.val : ℝ))
        (Finset.sum_subtype (p := test) (Finset.univ.filter test) hmem f)
    _ = ∑ p : PC k j.val, PW (fun m => CC u w (m+1)) (Dec ⟨k,j,p⟩) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p _
      unfold p4Q2PZ37AXR_profileWeight p4Q2PZ37AXR_decode
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have hp := p.2.1 i
      have he : (p.1 i).val - 1 + 1 = (p.1 i).val := by omega
      simp only [he]

end Profiles

local notation "DF" => p4Q2PZ37AXR_DegreeFiber
local notation "DI" => p4Q2PZ37AXR_DegreeIndex
local notation "PI" => p4Q2PZ37AXR_LengthIndex
local notation "Dec" => p4Q2PZ37AXR_decode
local notation "PW" => p4Q2PZ37AXR_profileWeight
local notation "LI" => p4Q2PZ37AXR_LocalIndex
local notation "LT" => p4Q2PZ37AXR_term

section Analytic
theorem p4Q2PZ37AXR_nonneg_product_series (C : ℕ → ℝ)
    (hn : ∀ i, 0 ≤ C i) (hs : Summable C) (d : ℕ) :
    Summable (fun f : Fin d → ℕ => ∏ i, C (f i)) ∧
      (∑' f : Fin d → ℕ, ∏ i, C (f i)) = (∑' i, C i)^d := by
  induction d with
  | zero =>
    constructor
    · exact Summable.of_finite
    · simp [tsum_fintype]
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
    let F := fun f : Fin d → ℕ => ∏ i, C (f i)
    have he : ∀ x : ℕ × (Fin d → ℕ), (∏ i, C (e x i)) = C x.1 * F x.2 := by
      intro x
      rw [Fin.prod_univ_succ]
      simp [e,Fin.consEquiv,F]
    have hprod : Summable (fun x : ℕ × (Fin d → ℕ) => C x.1 * F x.2) := by
      apply (summable_prod_of_nonneg (fun x => mul_nonneg (hn _) (Finset.prod_nonneg (fun i _ => hn _)))).2
      constructor
      · intro i
        change Summable (fun y : Fin d → ℕ => C i * F y)
        exact ih.1.mul_left (C i)
      · change Summable (fun i : ℕ => ∑' y : Fin d → ℕ, C i * F y)
        simp_rw [tsum_mul_left]
        change Summable (fun i : ℕ => C i * (∑' f : Fin d → ℕ, ∏ j, C (f j)))
        rw [ih.2]
        exact hs.mul_right _
    have hnext : Summable (fun f : Fin (d+1) → ℕ => ∏ i, C (f i)) := by
      apply e.summable_iff.mp
      change Summable (fun x : ℕ × (Fin d → ℕ) => ∏ i, C (e x i))
      simp_rw [he]
      exact hprod
    refine ⟨hnext,?_⟩
    calc
      _ = ∑' x : ℕ × (Fin d → ℕ), ∏ i, C (e x i) := (e.tsum_eq _).symm
      _ = ∑' x : ℕ × (Fin d → ℕ), C x.1 * F x.2 := tsum_congr he
      _ = (∑' i, C i) * (∑' f : Fin d → ℕ, F f) :=
        (hs.tsum_mul_tsum ih.1 hprod).symm
      _ = _ := by rw [ih.2,pow_succ,mul_comm]

theorem p4Q2PZ37AXR_product_abs_summable (C : ℕ → ℝ)
    (hs : Summable (fun i => |C i|)) (d : ℕ) :
    Summable (fun f : Fin d → ℕ => |∏ i, C (f i)|) := by
  simpa only [Finset.abs_prod] using
    (p4Q2PZ37AXR_nonneg_product_series (fun i => |C i|) (fun _ => abs_nonneg _) hs d).1

theorem p4Q2PZ37AXR_product_tsum (C : ℕ → ℝ)
    (hs : Summable (fun i => |C i|)) (d : ℕ) :
    (∑' f : Fin d → ℕ, ∏ i, C (f i)) = (∑' i, C i)^d := by
  have hC : Summable C := Summable.of_norm (by simpa only [Real.norm_eq_abs] using hs)
  induction d with
  | zero => simp [tsum_fintype]
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
    let F := fun f : Fin d → ℕ => ∏ i, C (f i)
    have he : ∀ x : ℕ × (Fin d → ℕ), (∏ i, C (e x i)) = C x.1 * F x.2 := by
      intro x
      rw [Fin.prod_univ_succ]
      simp [e,Fin.consEquiv,F]
    have hd : Summable F := Summable.of_norm (by
      simpa only [F,Real.norm_eq_abs] using p4Q2PZ37AXR_product_abs_summable C hs d)
    have hnext : Summable (fun f : Fin (d+1) → ℕ => ∏ i, C (f i)) :=
      Summable.of_norm (by simpa only [Real.norm_eq_abs] using
        p4Q2PZ37AXR_product_abs_summable C hs (d+1))
    have hprod : Summable (fun x : ℕ × (Fin d → ℕ) => C x.1 * F x.2) := by
      have ht := e.summable_iff.mpr hnext
      change Summable (fun x : ℕ × (Fin d → ℕ) => ∏ i, C (e x i)) at ht
      simpa only [he] using ht
    calc
      _ = ∑' x : ℕ × (Fin d → ℕ), ∏ i, C (e x i) := (e.tsum_eq _).symm
      _ = ∑' x : ℕ × (Fin d → ℕ), C x.1 * F x.2 := tsum_congr he
      _ = (∑' i, C i) * (∑' f : Fin d → ℕ, F f) :=
        (hC.tsum_mul_tsum hd hprod).symm
      _ = _ := by rw [ih,pow_succ,mul_comm]

theorem p4Q2PZ37AXR_profile_abs_summable (C : ℕ → ℝ)
    (hs : Summable (fun i => |C i|)) :
    Summable (fun x : PI => |PW C x|) := by
  have hf : ∀ d : ℕ, Summable (fun f : Fin d → ℕ => |PW C ⟨d,f⟩|) := by
    intro d
    have h := (p4Q2PZ37AXR_nonneg_product_series (fun i => |C i|)
      (fun _ => abs_nonneg _) hs d).1
    change Summable (fun f : Fin d → ℕ => |(∏ i, C (f i)) / (Nat.factorial d : ℝ)|)
    simp only [abs_div,Finset.abs_prod,
      abs_of_nonneg (show 0 ≤ (Nat.factorial d : ℝ) by positivity)]
    exact h.div_const _
  refine (summable_sigma_of_nonneg (fun x : PI => abs_nonneg (PW C x))).2 ⟨hf,?_⟩
  have he : ∀ d : ℕ, (∑' f : Fin d → ℕ, |PW C ⟨d,f⟩|) =
      (∑' i, |C i|)^d / (Nat.factorial d : ℝ) := by
    intro d
    change (∑' f : Fin d → ℕ, |(∏ i, C (f i)) / (Nat.factorial d : ℝ)|) = _
    simp only [abs_div,Finset.abs_prod,
      abs_of_nonneg (show 0 ≤ (Nat.factorial d : ℝ) by positivity)]
    rw [tsum_div_const,(p4Q2PZ37AXR_nonneg_product_series (fun i => |C i|)
      (fun _ => abs_nonneg _) hs d).2]
  simp_rw [he]
  exact NormedSpace.expSeries_div_summable (∑' i, |C i|)

theorem p4Q2PZ37AXR_profile_tsum_exp (C : ℕ → ℝ)
    (hs : Summable (fun i => |C i|)) :
    (∑' x : PI, PW C x) = Real.exp (∑' i, C i) := by
  have h : Summable (PW C) := Summable.of_norm (by
    simpa only [Real.norm_eq_abs] using p4Q2PZ37AXR_profile_abs_summable C hs)
  rw [h.tsum_sigma]
  have he : ∀ d : ℕ, (∑' f : Fin d → ℕ, PW C ⟨d,f⟩) =
      (∑' i, C i)^d / (Nat.factorial d : ℝ) := by
    intro d
    simp only [p4Q2PZ37AXR_profileWeight,div_eq_mul_inv,tsum_mul_right]
    rw [p4Q2PZ37AXR_product_tsum C hs d]
  simp_rw [he]
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp (∑' i, C i)).tsum_eq

theorem p4Q2PZ37AXR_degree_abs_summable (C : ℕ → ℝ)
    (hs : Summable (fun i => |C i|)) :
    Summable (fun x : DI => |PW C (Dec x)|) :=
  p4Q2PZ37AXR_profileEquiv.summable_iff.mpr (p4Q2PZ37AXR_profile_abs_summable C hs)

theorem p4Q2PZ37AXR_mayer_abs_summable {n : ℕ} [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (w : Label u → ℝ)
    (hs : Summable (fun m : ℕ => |CC u w (m+1)|)) :
    Summable (fun k : ℕ => |MC u w k|) := by
  have h := (p4Q2PZ37AXR_degree_abs_summable (fun m => CC u w (m+1)) hs).sigma
  simp only [tsum_fintype] at h
  apply h.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro k
  rw [p4Q2PZ37AXR_finite_coeff_profile]
  exact Finset.abs_sum_le_sum_abs _ _

theorem p4Q2PZ37AXR_mayer_tsum_exp {n : ℕ} [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (w : Label u → ℝ)
    (hs : Summable (fun m : ℕ => |CC u w (m+1)|)) :
    (∑' k : ℕ, MC u w k) = Real.exp (∑' m : ℕ, CC u w (m+1)) := by
  let C := fun m : ℕ => CC u w (m+1)
  have h : Summable (fun x : DI => PW C (Dec x)) := Summable.of_norm (by
    simpa only [C,Real.norm_eq_abs] using p4Q2PZ37AXR_degree_abs_summable C hs)
  calc
    _ = ∑' k : ℕ, ∑' x : DF k, PW C (Dec ⟨k,x⟩) := by
      apply tsum_congr
      intro k
      rw [tsum_fintype,p4Q2PZ37AXR_finite_coeff_profile]
    _ = ∑' x : DI, PW C (Dec x) := h.tsum_sigma.symm
    _ = ∑' x : PI, PW C x := p4Q2PZ37AXR_profileEquiv.tsum_eq (PW C)
    _ = _ := p4Q2PZ37AXR_profile_tsum_exp C hs

theorem p4Q2PZ37AXR_finite_genuine_exponential {n : ℕ} [NeZero n]
    (u : Finset (Plaquette n → ℕ)) (hu : ∀ p ∈ u, Poly p)
    (beta eta : ℝ) (S : Finset (Edge n)) (A : Edge n → G)
    (alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha) :
    (∑' k : ℕ, MC u (p4Q2PZ37AXR_weight u beta eta S A) k) =
      Real.exp (∑' x : LI u, LT u (p4Q2PZ37AXR_weight u beta eta S A) x) := by
  rw [p4Q2PZ37AXR_local_tsum_eq_coeff u _
    (p4Q2PZ37AXR_local_abs_summable u hu beta eta S A alpha ha hb)]
  exact p4Q2PZ37AXR_mayer_tsum_exp u _
    (p4Q2PZ37AXR_connected_abs_genuine u hu beta eta S A alpha ha hb)

end Analytic
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_weight_zero_eta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_mayer_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_LocalIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_term
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_term_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_connected_succ_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_local_abs_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_connected_abs_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_connected_abs_genuine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_local_tsum_eq_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_global_tsum_by_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_PositiveCode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_DegreeFiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_DegreeIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_LengthIndex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_length_le_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_size_le_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_encode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_decode_encode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_decode_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_decode_injective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_profileEquiv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_profileWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_finite_coeff_profile
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_nonneg_product_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_product_abs_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_product_tsum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_profile_abs_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_profile_tsum_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_degree_abs_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_mayer_abs_summable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_mayer_tsum_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXR_finite_genuine_exponential
