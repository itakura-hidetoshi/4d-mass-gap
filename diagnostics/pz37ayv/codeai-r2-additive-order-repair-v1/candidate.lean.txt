import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonBoundaryInfluenceV5_PZ37AYU
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Finite influence propagation on the actual integer Wilson edge geometry.
The influence coefficients are the certified AYU bounds. A finite transfer
operator has nonnegative entries and row sum at most 72 * abs beta.
Its iterates vanish in the absence of shared-plaquette walks. A bounded
comparison subsolution with a localized source has a geometric spatial bound.
The subsolution inequality for global Gibbs marginals is a separate task. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "C" => p4Q2PZ37AYU_influence
local notation "Count" => p4Q2PZ37AYU_count
local notation "Law" => p4Q2PZ37AYT_law
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AYV_rate (beta : ℝ) : ℝ := 72 * |beta|
local notation "Q" => p4Q2PZ37AYV_rate

theorem p4Q2PZ37AYV_rate_nonneg (beta : ℝ) : 0 ≤ Q beta := by
  unfold p4Q2PZ37AYV_rate
  positivity

theorem p4Q2PZ37AYV_rate_lt_one (beta : ℝ) (hb : |beta| < 1/72) :
    Q beta < 1 := by
  unfold p4Q2PZ37AYV_rate
  linarith only [hb]

def p4Q2PZ37AYV_transfer (beta : ℝ) (S : Finset IE) (u : IE → ℝ) (e : IE) : ℝ :=
  ∑ f ∈ S.erase e, C beta e f * u f
local notation "T" => p4Q2PZ37AYV_transfer

theorem p4Q2PZ37AYV_transfer_nonneg (beta : ℝ) (S : Finset IE) (u : IE → ℝ)
    (hu : ∀ f, 0 ≤ u f) (e : IE) : 0 ≤ T beta S u e := by
  unfold p4Q2PZ37AYV_transfer
  exact Finset.sum_nonneg (fun f _ =>
    mul_nonneg (p4Q2PZ37AYU_influence_bound beta e f).1 (hu f))

theorem p4Q2PZ37AYV_transfer_mono (beta : ℝ) (S : Finset IE) (u v : IE → ℝ)
    (h : ∀ f, u f ≤ v f) (e : IE) : T beta S u e ≤ T beta S v e := by
  unfold p4Q2PZ37AYV_transfer
  exact Finset.sum_le_sum (fun f _ =>
    mul_le_mul_of_nonneg_left (h f) (p4Q2PZ37AYU_influence_bound beta e f).1)

theorem p4Q2PZ37AYV_transfer_add (beta : ℝ) (S : Finset IE) (u v : IE → ℝ)
    (e : IE) : T beta S (fun f => u f + v f) e = T beta S u e + T beta S v e := by
  simp only [p4Q2PZ37AYV_transfer,mul_add,Finset.sum_add_distrib]

theorem p4Q2PZ37AYV_transfer_bound (beta : ℝ) (S : Finset IE) (u : IE → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hu : ∀ f, u f ≤ M) (e : IE) :
    T beta S u e ≤ Q beta * M := by
  unfold p4Q2PZ37AYV_transfer
  calc
    _ ≤ ∑ f ∈ S.erase e, C beta e f * M :=
      Finset.sum_le_sum (fun f _ =>
        mul_le_mul_of_nonneg_left (hu f) (p4Q2PZ37AYU_influence_bound beta e f).1)
    _ = (∑ f ∈ S.erase e, C beta e f) * M := by rw [Finset.sum_mul]
    _ ≤ Q beta * M :=
      mul_le_mul_of_nonneg_right (p4Q2PZ37AYU_row_bound beta e S) hM

def p4Q2PZ37AYV_iterate (beta : ℝ) (S : Finset IE) (u : IE → ℝ) : ℕ → IE → ℝ
  | 0 => u
  | n+1 => T beta S (p4Q2PZ37AYV_iterate beta S u n)
local notation "I" => p4Q2PZ37AYV_iterate

theorem p4Q2PZ37AYV_iterate_nonneg (beta : ℝ) (S : Finset IE) (u : IE → ℝ)
    (hu : ∀ f, 0 ≤ u f) (n : ℕ) : ∀ e, 0 ≤ I beta S u n e := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    intro e
    exact p4Q2PZ37AYV_transfer_nonneg beta S _ ih e

theorem p4Q2PZ37AYV_iterate_mono (beta : ℝ) (S : Finset IE) (u v : IE → ℝ)
    (h : ∀ f, u f ≤ v f) (n : ℕ) : ∀ e, I beta S u n e ≤ I beta S v n e := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro e
    exact p4Q2PZ37AYV_transfer_mono beta S _ _ ih e

theorem p4Q2PZ37AYV_iterate_add (beta : ℝ) (S : Finset IE) (u v : IE → ℝ)
    (n : ℕ) : ∀ e, I beta S (fun f => u f + v f) n e =
      I beta S u n e + I beta S v n e := by
  induction n with
  | zero => intro e; rfl
  | succ n ih =>
    intro e
    change T beta S (I beta S (fun f => u f + v f) n) e =
      T beta S (I beta S u n) e + T beta S (I beta S v n) e
    rw [show I beta S (fun f => u f + v f) n =
      (fun f => I beta S u n f + I beta S v n f) from funext ih]
    exact p4Q2PZ37AYV_transfer_add beta S _ _ e

theorem p4Q2PZ37AYV_iterate_shift (beta : ℝ) (S : Finset IE) (u : IE → ℝ)
    (n : ℕ) : I beta S (T beta S u) n = I beta S u (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T beta S (I beta S (T beta S u) n) =
      T beta S (I beta S u (n+1))
    rw [ih]

theorem p4Q2PZ37AYV_iterate_bound (beta : ℝ) (S : Finset IE) (u : IE → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hu : ∀ f, u f ≤ M) (n : ℕ) :
    ∀ e, I beta S u n e ≤ (Q beta)^n * M := by
  have hq := p4Q2PZ37AYV_rate_nonneg beta
  induction n with
  | zero => simpa only [p4Q2PZ37AYV_iterate,pow_zero,one_mul] using hu
  | succ n ih =>
    intro e
    change T beta S (I beta S u n) e ≤ (Q beta)^(n+1) * M
    calc
      _ ≤ Q beta * ((Q beta)^n * M) :=
        p4Q2PZ37AYV_transfer_bound beta S _ _ (mul_nonneg (pow_nonneg hq n) hM) ih e
      _ = _ := by rw [pow_succ]; ring

def p4Q2PZ37AYV_reach (S B : Finset IE) : ℕ → IE → Prop
  | 0, e => e ∈ B
  | n+1, e => ∃ f ∈ S.erase e, Count e f ≠ 0 ∧ p4Q2PZ37AYV_reach S B n f
local notation "Reach" => p4Q2PZ37AYV_reach

theorem p4Q2PZ37AYV_iterate_zero (beta : ℝ) (S B : Finset IE) (u : IE → ℝ)
    (hu : ∀ e, e ∉ B → u e = 0) (n : ℕ) :
    ∀ e, ¬ Reach S B n e → I beta S u n e = 0 := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    intro e h
    change ¬ (∃ f ∈ S.erase e, Count e f ≠ 0 ∧ Reach S B n f) at h
    change (∑ f ∈ S.erase e, C beta e f * I beta S u n f) = 0
    apply Finset.sum_eq_zero
    intro f hf
    by_cases hz : Count e f = 0
    · rw [p4Q2PZ37AYU_nonadjacent_zero beta e f hz,zero_mul]
    · have hn : ¬ Reach S B n f := fun hr => h ⟨f,hf,hz,hr⟩
      rw [ih f hn,mul_zero]

theorem p4Q2PZ37AYV_tail_scaled (beta : ℝ) (S : Finset IE) (u : IE → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hu : ∀ f, u f ≤ M) (hq : Q beta < 1)
    (d n : ℕ) (e : IE) :
    (1-Q beta) * (∑ k ∈ Finset.range n, I beta S u (d+k) e) ≤
      (Q beta)^d * M * (1-(Q beta)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add]
    have h := mul_le_mul_of_nonneg_left
      (p4Q2PZ37AYV_iterate_bound beta S u M hM hu (d+n) e)
      (sub_nonneg.mpr hq.le)
    calc
      _ ≤ (Q beta)^d * M * (1-(Q beta)^n) +
          (1-Q beta) * ((Q beta)^(d+n) * M) := add_le_add ih h
      _ = _ := by rw [pow_add,pow_succ]; ring

theorem p4Q2PZ37AYV_tail_bound (beta : ℝ) (S : Finset IE) (u : IE → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hu : ∀ f, u f ≤ M) (hq : Q beta < 1)
    (d n : ℕ) (e : IE) :
    (∑ k ∈ Finset.range n, I beta S u (d+k) e) ≤ (Q beta)^d * M / (1-Q beta) := by
  have h := p4Q2PZ37AYV_tail_scaled beta S u M hM hu hq d n e
  have hq0 := p4Q2PZ37AYV_rate_nonneg beta
  apply (le_div_iff₀ (sub_pos.mpr hq)).2
  rw [mul_comm]
  calc
    _ ≤ (Q beta)^d * M * (1-(Q beta)^n) := h
    _ ≤ (Q beta)^d * M * 1 := mul_le_mul_of_nonneg_left
      (sub_le_self _ (pow_nonneg hq0 n)) (mul_nonneg (pow_nonneg hq0 d) hM)
    _ = _ := mul_one _

theorem p4Q2PZ37AYV_spatial_sum (beta : ℝ) (S B : Finset IE) (u : IE → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (hu : ∀ f, u f ≤ M)
    (hs : ∀ f, f ∉ B → u f = 0) (hq : Q beta < 1)
    (d n : ℕ) (e : IE) (hr : ∀ k < d, ¬ Reach S B k e) :
    (∑ k ∈ Finset.range n, I beta S u k e) ≤ (Q beta)^d * M / (1-Q beta) := by
  have hz (m : ℕ) (hm : m ≤ d) : (∑ k ∈ Finset.range m, I beta S u k e) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact p4Q2PZ37AYV_iterate_zero beta S B u hs k e
      (hr k ((Finset.mem_range.mp hk).trans_le hm))
  by_cases hdn : d ≤ n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hdn
    rw [Finset.sum_range_add,hz d le_rfl,zero_add]
    exact p4Q2PZ37AYV_tail_bound beta S u M hM hu hq d m e
  · rw [hz n (le_of_lt (lt_of_not_ge hdn))]
    exact div_nonneg (mul_nonneg (pow_nonneg (p4Q2PZ37AYV_rate_nonneg beta) d) hM)
      (sub_pos.mpr hq).le

theorem p4Q2PZ37AYV_comparison_iter (beta : ℝ) (S : Finset IE) (u v : IE → ℝ)
    (h : ∀ e, v e ≤ u e + T beta S v e) (n : ℕ) (e : IE) :
    v e ≤ (∑ k ∈ Finset.range n, I beta S u k e) + I beta S v n e := by
  induction n with
  | zero => simp [p4Q2PZ37AYV_iterate]
  | succ n ih =>
    have hstep := p4Q2PZ37AYV_iterate_mono beta S v (fun f => u f + T beta S v f) h n e
    rw [p4Q2PZ37AYV_iterate_add,p4Q2PZ37AYV_iterate_shift] at hstep
    rw [Finset.sum_range_succ]
    calc
      _ ≤ (∑ k ∈ Finset.range n, I beta S u k e) + I beta S v n e := ih
      _ ≤ (∑ k ∈ Finset.range n, I beta S u k e) +
          (I beta S u n e + I beta S v (n+1) e) := add_le_add (le_refl _) hstep
      _ = _ := by ring

theorem p4Q2PZ37AYV_spatial_comparison (beta : ℝ) (S B : Finset IE) (u v : IE → ℝ)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hu : ∀ f, u f ≤ M) (hv : ∀ f, v f ≤ N)
    (hs : ∀ f, f ∉ B → u f = 0) (hq : Q beta < 1)
    (h : ∀ e, v e ≤ u e + T beta S v e)
    (d : ℕ) (e : IE) (hr : ∀ k < d, ¬ Reach S B k e) :
    v e ≤ (Q beta)^d * M / (1-Q beta) := by
  let L := (Q beta)^d * M / (1-Q beta)
  have hb (n : ℕ) : v e ≤ L + (Q beta)^n * N :=
    (p4Q2PZ37AYV_comparison_iter beta S u v h n e).trans
      (add_le_add (p4Q2PZ37AYV_spatial_sum beta S B u M hM hu hs hq d n e hr)
        (p4Q2PZ37AYV_iterate_bound beta S v N hN hv n e))
  have hp : Tendsto (fun n : ℕ => (Q beta)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (p4Q2PZ37AYV_rate_nonneg beta) hq
  have hc : Tendsto (fun _ : ℕ => N) atTop (𝓝 N) := tendsto_const_nhds
  have hl : Tendsto (fun _ : ℕ => L) atTop (𝓝 L) := tendsto_const_nhds
  have ht : Tendsto (fun n : ℕ => L + (Q beta)^n*N) atTop (𝓝 L) := by
    simpa only [zero_mul,add_zero] using hl.add (hp.mul hc)
  exact ge_of_tendsto' ht hb

theorem p4Q2PZ37AYV_event_telescope (beta : ℝ) (e : IE) (D : Finset IE)
    (A B : Cfg) (hAB : ∀ f, f ∉ D → A f = B f)
    (s : Set (({e} : Finset IE) → G)) :
    |(Law beta {e} A s).toReal - (Law beta {e} B s).toReal| ≤
      ∑ f ∈ D, C beta e f := by
  induction D using Finset.induction_on generalizing A B with
  | empty =>
    have h : A = B := funext (fun f => hAB f (by simp))
    subst B
    simp
  | insert f D hf ih =>
    let M : Cfg := fun g => if g = f then B g else A g
    have hAM : ∀ g : IE, g ≠ f → A g = M g := by
      intro g hg
      simp [M,hg]
    have hMB : ∀ g : IE, g ∉ D → M g = B g := by
      intro g hg
      by_cases hgf : g = f
      · simp [M,hgf]
      · exact (if_neg hgf).trans (hAB g (by simp [hgf,hg]))
    have h1 := p4Q2PZ37AYU_event_influence beta e f A M hAM s
    have h2 := ih M B hMB
    rw [Finset.sum_insert hf]
    calc
      _ = |((Law beta {e} A s).toReal - (Law beta {e} M s).toReal) +
          ((Law beta {e} M s).toReal - (Law beta {e} B s).toReal)| := by congr 1; ring
      _ ≤ |(Law beta {e} A s).toReal - (Law beta {e} M s).toReal| +
          |(Law beta {e} M s).toReal - (Law beta {e} B s).toReal| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_rate_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_rate_lt_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_transfer_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_transfer_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_transfer_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_transfer_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_iterate_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_iterate_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_iterate_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_iterate_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_iterate_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_reach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_iterate_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_tail_scaled
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_tail_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_spatial_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_comparison_iter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_spatial_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYV_event_telescope
