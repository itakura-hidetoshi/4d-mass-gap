import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonTwoRefreshEntropyV5_PZ37BAM
import Mathlib.Tactic

/-! Integrated genuine Wilson local entropy propagation. The diagonal vanishes.
Zero geometric interaction has no artificial amplification. The final finite
sum bound has explicit incoming and outgoing excess-coefficient budgets.
No numerical budget, approximate tensorization or MLSI is asserted here. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Law" => p4Q2PZ37AYT_law
local notation "Alpha" => p4Q2PZ37AZZ_alpha
local notation "Eps" => p4Q2PZ37AZX_epsilon
local notation "Ext" => p4Q2PZ37AZZ_exterior
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "BE" => p4Q2PZ37AZY_blockEntropy
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Single" => p4Q2PZ37AYY_single
local notation "Diss" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) (e : IE) (g : Cfg → ℝ) =>
  ∫ U, BE beta (Singleton.singleton e) g U ∂Single beta S A)
local notation "P" => (fun (k : ℕ) (beta : ℝ) (S : Finset IE) (A : Cfg) (e f : IE) =>
  ite (e = f ∨ Eps beta e f = 0) (0:ℝ)
    ((1+1/((k:ℝ)+1))*Alpha beta S A e f*Alpha beta S A f e-1))
local notation "Q" => (fun (k : ℕ) (beta : ℝ) (S : Finset IE) (A : Cfg) (e f : IE) =>
  ite (e = f ∨ Eps beta e f = 0) (0:ℝ)
    (((k:ℝ)+2)*(Alpha beta S A e f)^(k+1)*(Alpha beta S A e f-1)^2))
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37BAN_local_nonneg (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e : IE) (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) : 0 ≤ Diss beta S A e g := by
  change 0 ≤ ∫ U, BE beta {e} g U ∂Single beta S A
  apply integral_nonneg
  intro U
  exact p4Q2PZ37AZY_blockEntropy_nonneg beta {e} g hg a ha hlo U

theorem p4Q2PZ37BAN_integrated_two_refresh (k : ℕ) (beta : ℝ) (S : Finset IE)
    (A : Cfg) (e f : IE) (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) :
    Diss beta S A f (R beta {e} g) ≤
      (1+1/((k:ℝ)+1))*Alpha beta S A e f*Alpha beta S A f e*Diss beta S A f g +
      ((k:ℝ)+2)*(Alpha beta S A e f)^(k+1)*(Alpha beta S A e f-1)^2*Diss beta S A e g := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  letI := p4Q2PZ37AYT_law_probability beta S A
  let c := (1+1/((k:ℝ)+1))*Alpha beta S A e f*Alpha beta S A f e
  let b := ((k:ℝ)+2)*(Alpha beta S A e f)^(k+1)*(Alpha beta S A e f-1)^2
  let L := BE beta {f} (R beta {e} g)
  let H := fun U => c*R beta {e} (BE beta {f} g) U + b*R beta {f} (BE beta {e} g) U
  have hrg := p4Q2PZ37AZF_refresh_cont beta {e} g hg
  have hrlo := p4Q2PZ37AZY_refresh_lower beta {e} g hg a hlo
  have hL : Continuous L := p4Q2PZ37AZY_blockEntropy_cont beta {f} _ hrg a ha hrlo
  have hbe := p4Q2PZ37AZY_blockEntropy_cont beta {e} g hg a ha hlo
  have hbf := p4Q2PZ37AZY_blockEntropy_cont beta {f} g hg a ha hlo
  have hc := (p4Q2PZ37AZF_refresh_cont beta {e} _ hbf).const_mul c
  have hb := (p4Q2PZ37AZF_refresh_cont beta {f} _ hbe).const_mul b
  have hH : Continuous H := hc.add hb
  have hp : Continuous (Patch S A) :=
    (p4Q2PZ37AYF_patch_cont S).comp (continuous_const.prodMk continuous_id)
  have hInt : (∫ U, L U ∂mu) ≤ ∫ U, H U ∂mu := by
    change (∫ U, L U ∂Measure.map (Patch S A) (Law beta S A)) ≤
      ∫ U, H U ∂Measure.map (Patch S A) (Law beta S A)
    rw [integral_map_of_stronglyMeasurable hp.measurable hL.stronglyMeasurable,
      integral_map_of_stronglyMeasurable hp.measurable hH.stronglyMeasurable]
    apply integral_mono
      ((hL.comp hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hH.comp hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro x
    exact p4Q2PZ37BAM_two_refresh_entropy k beta S A (Patch S A x) e f he hf hef
      (p4Q2PZ37AZZ_patch_exterior S A x) g hg a ha hlo
  have heS : ({e} : Finset IE) ⊆ S := Finset.singleton_subset_iff.mpr he
  have hfS : ({f} : Finset IE) ⊆ S := Finset.singleton_subset_iff.mpr hf
  change (∫ U, L U ∂mu) ≤ c*(∫ U, BE beta {f} g U ∂mu) + b*(∫ U, BE beta {e} g U ∂mu)
  calc
    _ ≤ ∫ U, H U ∂mu := hInt
    _ = _ := by
      dsimp only [H]
      rw [integral_add (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        integral_const_mul, integral_const_mul]
      rw [p4Q2PZ37AZF_refresh_invariance beta {e} S heS A _ hbf,
        p4Q2PZ37AZF_refresh_invariance beta {f} S hfS A _ hbe]

theorem p4Q2PZ37BAN_self_refresh_zero (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e : IE) (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) : Diss beta S A e (R beta {e} g) = 0 := by
  have hr := p4Q2PZ37AZF_refresh_cont beta {e} g hg
  have hrpos (U : Cfg) : 0 < R beta {e} g U :=
    ha.trans_le (p4Q2PZ37AZY_refresh_lower beta {e} g hg a hlo U)
  have hzero (U : Cfg) : BE beta {e} (R beta {e} g) U = 0 := by
    letI := p4Q2PZ37AYT_law_probability beta {e} U
    have hconst (x : ({e} : Finset IE) → G) : R beta {e} g (Patch {e} U x) = R beta {e} g U := by
      have hlaw : Law beta {e} (Patch {e} U x) = Law beta {e} U := by
        unfold p4Q2PZ37AYT_law
        rw [show p4Q2PZ37AYT_density beta {e} (Patch {e} U x) =
          p4Q2PZ37AYT_density beta {e} U from funext (fun y =>
            p4Q2PZ37AZZ_density_exterior beta {e} U (Patch {e} U x)
              (p4Q2PZ37AZZ_patch_exterior {e} U x) y)]
      rw [p4Q2PZ37BAI_refresh_fiber beta {e} (Patch {e} U x) g hg,
        p4Q2PZ37BAI_refresh_fiber beta {e} U g hg, hlaw]
      simp_rw [p4Q2PZ37AYY_patch_absorb]
    rw [p4Q2PZ37BAH_block_entropy_fiber beta {e} U _ hr hrpos]
    simp_rw [hconst]
    simp
  change (∫ U, BE beta {e} (R beta {e} g) U ∂Single beta S A) = 0
  simp only [hzero, integral_zero]

theorem p4Q2PZ37BAN_inactive_pair (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) (he : e ∈ S) (hf : f ∈ S) (hef : e ≠ f)
    (hz : Eps beta e f = 0)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) :
    Diss beta S A f (R beta {e} g) ≤ Diss beta S A f g := by
  have hzf : Eps beta f e = 0 := (p4Q2PZ37AZX_epsilon_symm beta e f).symm.trans hz
  have hα : Alpha beta S A e f = 1 := le_antisymm
    (by simpa [hz] using (p4Q2PZ37AZZ_alpha_bounds beta S A e f).2)
    (p4Q2PZ37AZZ_alpha_bounds beta S A e f).1
  have hα' : Alpha beta S A f e = 1 := le_antisymm
    (by simpa [hzf] using (p4Q2PZ37AZZ_alpha_bounds beta S A f e).2)
    (p4Q2PZ37AZZ_alpha_bounds beta S A f e).1
  let x := Diss beta S A f (R beta {e} g)
  let y := Diss beta S A f g
  have h (k : ℕ) : x ≤ (1+1/((k:ℝ)+1))*y := by
    simpa [x,y,hα,hα'] using
      p4Q2PZ37BAN_integrated_two_refresh k beta S A e f he hf hef g hg a ha hlo
  change x ≤ y
  by_contra! hn
  have hpos : 0 < x-y := sub_pos.mpr hn
  obtain ⟨k,hk⟩ := exists_nat_gt (y/(x-y))
  have hden : 0 < (k:ℝ)+1 := by positivity
  have hlt : y/(x-y) < (k:ℝ)+1 := by linarith only [hk]
  have hm := (div_lt_iff₀ hpos).mp hlt
  have hsmall : y/((k:ℝ)+1) < x-y :=
    (div_lt_iff₀ hden).mpr (by simpa only [mul_comm] using hm)
  have hrewrite : (1+1/((k:ℝ)+1))*y = y+y/((k:ℝ)+1) := by
    ring
  linarith only [h k,hsmall,hrewrite]

theorem p4Q2PZ37BAN_finite_sum_absorb (S : Finset IE)
    (d : IE → ℝ) (w p q : IE → IE → ℝ) (γ κ : ℝ)
    (hd : ∀ e ∈ S, 0 ≤ d e)
    (hpoint : ∀ e ∈ S, ∀ f ∈ S, w e f + (if e = f then d e else 0) ≤
      d f + p e f*d f + q e f*d e)
    (hp : ∀ f ∈ S, (∑ e ∈ S, p e f) ≤ γ)
    (hq : ∀ e ∈ S, (∑ f ∈ S, q e f) ≤ κ) :
    (∑ e ∈ S, ∑ f ∈ S, w e f) + (∑ e ∈ S, d e) ≤
      ((S.card:ℝ)+γ+κ)*(∑ e ∈ S, d e) := by
  have h : (∑ e ∈ S, ∑ f ∈ S, (w e f + (if e = f then d e else 0))) ≤
      ∑ e ∈ S, ∑ f ∈ S, (d f + p e f*d f + q e f*d e) :=
    Finset.sum_le_sum (fun e he => Finset.sum_le_sum (fun f hf => hpoint e he f hf))
  simp only [Finset.sum_add_distrib] at h
  have hdiag : (∑ e ∈ S, ∑ f ∈ S, (if e = f then d e else 0)) = ∑ e ∈ S, d e := by
    apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_eq_single e]
    · simp
    · intro f _ hfe
      simp [Ne.symm hfe]
    · intro hne
      exact (hne he).elim
  have hmain : (∑ _e ∈ S, ∑ f ∈ S, d f) = (S.card:ℝ)*(∑ f ∈ S, d f) := by
    simp [nsmul_eq_mul]
  have hP : (∑ e ∈ S, ∑ f ∈ S, p e f*d f) ≤ γ*(∑ f ∈ S, d f) := by
    calc
      _ = ∑ f ∈ S, ∑ e ∈ S, p e f*d f := Finset.sum_comm
      _ = ∑ f ∈ S, (∑ e ∈ S, p e f)*d f := by
        apply Finset.sum_congr rfl
        intro f _
        rw [Finset.sum_mul]
      _ ≤ ∑ f ∈ S, γ*d f :=
        Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_right (hp f hf) (hd f hf))
      _ = _ := by rw [Finset.mul_sum]
  have hQ : (∑ e ∈ S, ∑ f ∈ S, q e f*d e) ≤ κ*(∑ e ∈ S, d e) := by
    calc
      _ = ∑ e ∈ S, (∑ f ∈ S, q e f)*d e := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_mul]
      _ ≤ ∑ e ∈ S, κ*d e :=
        Finset.sum_le_sum (fun e he => mul_le_mul_of_nonneg_right (hq e he) (hd e he))
      _ = _ := by rw [Finset.mul_sum]
  rw [hdiag,hmain] at h
  calc
    _ ≤ (S.card:ℝ)*(∑ e ∈ S, d e)+
        (∑ e ∈ S, ∑ f ∈ S, p e f*d f)+(∑ e ∈ S, ∑ f ∈ S, q e f*d e) := h
    _ ≤ (S.card:ℝ)*(∑ e ∈ S, d e)+γ*(∑ e ∈ S, d e)+κ*(∑ e ∈ S, d e) :=
      add_le_add (add_le_add le_rfl hP) hQ
    _ = _ := by ring

theorem p4Q2PZ37BAN_summed_refresh_budget (k : ℕ) (beta : ℝ) (S : Finset IE) (A : Cfg)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ g U) (γ κ : ℝ)
    (hp : ∀ f ∈ S, (∑ e ∈ S, P k beta S A e f) ≤ γ)
    (hq : ∀ e ∈ S, (∑ f ∈ S, Q k beta S A e f) ≤ κ) :
    (∑ e ∈ S, ∑ f ∈ S, Diss beta S A f (R beta {e} g)) +
      (∑ e ∈ S, Diss beta S A e g) ≤
      ((S.card:ℝ)+γ+κ)*(∑ e ∈ S, Diss beta S A e g) := by
  apply p4Q2PZ37BAN_finite_sum_absorb S (fun e => Diss beta S A e g)
    (fun e f => Diss beta S A f (R beta {e} g)) (P k beta S A) (Q k beta S A) γ κ
  · intro e _
    exact p4Q2PZ37BAN_local_nonneg beta S A e g hg a ha hlo
  · intro e he f hf
    by_cases hef : e = f
    · subst f
      rw [p4Q2PZ37BAN_self_refresh_zero beta S A e g hg a ha hlo]
      simp
    · by_cases hz : Eps beta e f = 0
      · simpa [hef,hz] using p4Q2PZ37BAN_inactive_pair beta S A e f he hf hef hz g hg a ha hlo
      · have h := p4Q2PZ37BAN_integrated_two_refresh k beta S A e f he hf hef g hg a ha hlo
        simp [hef,hz]
        calc
          _ ≤ (1+1/((k:ℝ)+1))*Alpha beta S A e f*Alpha beta S A f e*Diss beta S A f g +
            ((k:ℝ)+2)*(Alpha beta S A e f)^(k+1)*(Alpha beta S A e f-1)^2*Diss beta S A e g := h
          _ = _ := by ring
  · exact hp
  · exact hq

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAN_local_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAN_integrated_two_refresh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAN_self_refresh_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAN_inactive_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAN_finite_sum_absorb
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAN_summed_refresh_budget
