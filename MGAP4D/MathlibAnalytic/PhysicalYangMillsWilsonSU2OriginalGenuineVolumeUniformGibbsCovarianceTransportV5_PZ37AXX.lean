import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineFiniteVolumeGibbsCovarianceDecayV5_PZ37AXW
import Mathlib.Tactic

/-! Transport of the genuine finite-volume Wilson covariance bound.
The anchor count is bounded by six times the physical edge support size.
Limit transport is conditional on convergence of the three actual moments;
no existence, uniqueness or continuum statement is made. -/
namespace MGAP4D.MathlibAnalytic
open Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Cfg" => fun n : ℕ => (Edge n → G)
local notation "QFaces" => p4Q2PZ37AXU_anchorFaces
local notation "Inc" => p4Q2PZ37AWT_incident
local notation "Ex" => p4Q2PZ37AXV_expectation
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "Depends" => p4Q2PZ37AWO_depends
local notation "Threshold" => p4Q2PZ37AWX_threshold

section Finite
variable {n : ℕ} [NeZero n]

theorem p4Q2PZ37AXX_anchor_eq (D : Finset (Edge n)) :
    QFaces D = D.biUnion (fun e => Inc e) := by
  ext p
  simp only [p4Q2PZ37AXU_anchorFaces, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion, p4Q2PZ37AWT_incident_mem]

theorem p4Q2PZ37AXX_anchor_card (D : Finset (Edge n)) :
    (QFaces D).card ≤ 6 * D.card := by
  rw [p4Q2PZ37AXX_anchor_eq D]
  calc
    _ ≤ ∑ e ∈ D, (Inc e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ D, 6 := Finset.sum_le_sum (fun e _ => p4Q2PZ37AWT_incident_bound e)
    _ = _ := by simp [Nat.mul_comm]

theorem p4Q2PZ37AXX_mapped_anchor_card {I : Type*} (S : Finset I)
    (j : I ↪ Edge n) : (QFaces (S.map j)).card ≤ 6 * S.card := by
  simpa only [Finset.card_map] using p4Q2PZ37AXX_anchor_card (S.map j)

theorem p4Q2PZ37AXX_uniform_covariance (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (d K : ℕ)
    (hsep : Sep D E d) (hK : D.card ≤ K)
    (f g : Cfg n → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Depends D f) (hge : Depends E g)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfB : ∀ x, |f x| ≤ M) (hgB : ∀ x, |g x| ≤ N) :
    |Ex beta (fun U => f U*g U)-Ex beta f*Ex beta g| ≤
      M*N*(24*(K : ℝ)*(alpha/21))*Real.exp (24*(K : ℝ)*(alpha/21))*
        Real.exp (-eta*(d : ℝ)) := by
  let C : ℝ := 4*((QFaces D).card : ℝ)*(alpha/21)
  let B : ℝ := 24*(K : ℝ)*(alpha/21)
  have hcNat : (QFaces D).card ≤ 6*K :=
    (p4Q2PZ37AXX_anchor_card D).trans (Nat.mul_le_mul_left 6 hK)
  have hc : ((QFaces D).card : ℝ) ≤ 6*(K : ℝ) := by exact_mod_cast hcNat
  have hCB : C ≤ B := by
    unfold C B
    nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ alpha/21 by positivity)]
  have hB : 0 ≤ B := by positivity
  have h := p4Q2PZ37AXW_gibbs_covariance_exponential beta eta alpha ha he hb D E hDE d hsep
    f g hf hg hfd hge M N hM hN hfB hgB
  change _ ≤ M*N*B*Real.exp B*Real.exp (-eta*(d : ℝ))
  calc
    _ ≤ M*N*C*Real.exp C*Real.exp (-eta*(d : ℝ)) := h
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hCB (mul_nonneg hM hN))
        (Real.exp_le_exp.mpr hCB) (Real.exp_pos _).le (mul_nonneg (mul_nonneg hM hN) hB)
end Finite

theorem p4Q2PZ37AXX_covariance_limit {I : Type*} {l : Filter I} [NeBot l]
    (a b c : I → ℝ) (A B C R : ℝ)
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (hc : Tendsto c l (𝓝 C))
    (h : ∀ᶠ i in l, |c i-a i*b i| ≤ R) : |C-A*B| ≤ R := by
  have ht : Tendsto (fun i => c i-a i*b i) l (𝓝 (C-A*B)) := hc.sub (ha.mul hb)
  have ht' : Tendsto (fun i => |c i-a i*b i|) l (𝓝 |C-A*B|) := ht.abs
  exact le_of_tendsto ht' h

theorem p4Q2PZ37AXX_genuine_limit {I : Type*} {l : Filter I} [NeBot l]
    (vol : I → ℕ) (beta eta alpha : ℝ) (ha : 0 < alpha) (he : 0 < eta)
    (hb : |beta| ≤ Threshold (alpha+eta) alpha) (K d : ℕ)
    (D E : (i : I) → Finset (Edge (vol i+1)))
    (f g : (i : I) → Cfg (vol i+1) → ℝ)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hfd : ∀ i, Depends (D i) (f i)) (hge : ∀ i, Depends (E i) (g i))
    (hfB : ∀ i x, |f i x| ≤ M) (hgB : ∀ i x, |g i x| ≤ N)
    (hlocal : ∀ᶠ i in l, Disjoint (D i) (E i) ∧ Sep (D i) (E i) d ∧ (D i).card ≤ K)
    (A B C : ℝ)
    (hA : Tendsto (fun i => Ex beta (f i)) l (𝓝 A))
    (hB : Tendsto (fun i => Ex beta (g i)) l (𝓝 B))
    (hC : Tendsto (fun i => Ex beta (fun U => f i U*g i U)) l (𝓝 C)) :
    |C-A*B| ≤ M*N*(24*(K : ℝ)*(alpha/21))*Real.exp (24*(K : ℝ)*(alpha/21))*
      Real.exp (-eta*(d : ℝ)) := by
  apply p4Q2PZ37AXX_covariance_limit _ _ _ A B C _ hA hB hC
  filter_upwards [hlocal] with i hi
  exact p4Q2PZ37AXX_uniform_covariance beta eta alpha ha he hb (D i) (E i)
    hi.1 d K hi.2.1 hi.2.2 (f i) (g i) (hf i) (hg i) (hfd i) (hge i)
    M N hM hN (hfB i) (hgB i)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXX_anchor_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXX_anchor_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXX_mapped_anchor_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXX_uniform_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXX_covariance_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXX_genuine_limit
