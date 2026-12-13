import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonIntegratedEntropyPropagationV5_PZ37BAN
import Mathlib.Tactic

/-! Numerical absorption budgets for the exact BAN coefficients in finite
volume. No approximate tensorization, MLSI or continuum limit is asserted. -/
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
local notation "Count" => p4Q2PZ37AYU_count
local notation "Alpha" => p4Q2PZ37AZZ_alpha
local notation "Eps" => p4Q2PZ37AZX_epsilon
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

theorem p4Q2PZ37BAO_epsilon_cap (beta : ℝ) (e f : IE)
    (hb : |beta| ≤ 1/6912) : Eps beta e f ≤ 1/288 := by
  have hc : (Count e f : ℝ) ≤ 6 := by
    exact_mod_cast p4Q2PZ37AZX_count_cap e f
  have hn : 0 ≤ (Count e f : ℝ) := by positivity
  unfold p4Q2PZ37AZX_epsilon
  calc
    _ ≤ 4 * (1/6912 : ℝ) * (Count e f : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) hn
    _ ≤ 1/288 := by linarith only [hc]

theorem p4Q2PZ37BAO_incoming_entry (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) (hb : |beta| ≤ 1/6912) :
    P 35 beta S A e f ≤ (1/36:ℝ)*(Count e f : ℝ) +
      (37/36)*(12/5)*Eps beta e f := by
  have hn : 0 ≤ Eps beta e f := p4Q2PZ37AZX_epsilon_nonneg beta e f
  have hc : 0 ≤ (Count e f : ℝ) := by positivity
  by_cases hz : e = f ∨ Eps beta e f = 0
  · simp only [if_pos hz]
    positivity
  · have heps : Eps beta e f ≠ 0 := fun h => hz (Or.inr h)
    have hcount : Count e f ≠ 0 := by
      intro h
      apply heps
      simp [p4Q2PZ37AZX_epsilon,h]
    have hc1n : 1 ≤ Count e f := by omega
    have hc1 : (1:ℝ) ≤ (Count e f : ℝ) := by exact_mod_cast hc1n
    have hb' : |beta| ≤ 1/288 := hb.trans (by norm_num)
    have hp := (p4Q2PZ37AZZ_entry_bounds beta S A e f).1
    change |Alpha beta S A e f * Alpha beta S A f e - 1| ≤
      p4Q2PZ37AZX_gammaEntry beta e f at hp
    have hprod : Alpha beta S A e f * Alpha beta S A f e - 1 ≤
        (12/5)*Eps beta e f :=
      (le_abs_self _).trans (hp.trans (p4Q2PZ37AZX_gamma_linear beta e f hb'))
    simp only [if_neg hz]
    norm_num
    linarith only [hprod,hc1]

theorem p4Q2PZ37BAO_outgoing_entry (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e f : IE) (hb : |beta| ≤ 1/6912) :
    Q 35 beta S A e f ≤ (296/288:ℝ)*Eps beta e f := by
  let x := Eps beta e f
  let a := Alpha beta S A e f
  have hx : 0 ≤ x := p4Q2PZ37AZX_epsilon_nonneg beta e f
  have hcap : x ≤ 1/288 := p4Q2PZ37BAO_epsilon_cap beta e f hb
  by_cases hz : e = f ∨ Eps beta e f = 0
  · simp only [if_pos hz]
    change 0 ≤ (296/288:ℝ)*x
    positivity
  · have ha : 1 ≤ a ∧ a ≤ Real.exp x := p4Q2PZ37AZZ_alpha_bounds beta S A e f
    have hden : 0 < 1-x := by linarith only [hcap]
    have hexp : Real.exp x ≤ (288/287:ℝ) :=
      (p4Q2PZ37AZX_exp_rational_bound x (by linarith only [hcap])).trans
        ((div_le_iff₀ hden).mpr (by linarith only [hcap]))
    have hapow : a^36 ≤ (2:ℝ) :=
      (pow_le_pow_left₀ (show 0 ≤ a by linarith only [ha.1])
        (ha.2.trans hexp) 36).trans (by norm_num)
    have hsmall : a-1 ≤ 2*x := calc
      _ ≤ Real.exp x-1 := sub_le_sub_right ha.2 1
      _ ≤ x*Real.exp x := p4Q2PZ37AZX_exp_sub_one_le x
      _ ≤ x*2 := mul_le_mul_of_nonneg_left (hexp.trans (by norm_num)) hx
      _ = _ := by ring
    have hsquare : (a-1)^2 ≤ (2*x)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr ha.1) hsmall 2
    have hnon : 0 ≤ a^36 := by positivity
    have hbound : 37*a^36*(a-1)^2 ≤ 296*x^2 := calc
      _ ≤ 37*a^36*(2*x)^2 :=
        mul_le_mul_of_nonneg_left hsquare (mul_nonneg (by norm_num) hnon)
      _ ≤ 37*2*(2*x)^2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hapow (by norm_num)) (sq_nonneg _)
      _ = _ := by ring
    simp only [if_neg hz]
    have hcoef : ((35 : ℕ) : ℝ) + 2 = 37 := by norm_num
    have hexponent : (35 : ℕ) + 1 = 36 := by norm_num
    rw [hcoef, hexponent]
    change 37*a^36*(a-1)^2 ≤ (296/288:ℝ)*x
    calc
      _ ≤ 296*x^2 := hbound
      _ ≤ (296/288:ℝ)*x := by
        have hm := mul_le_mul_of_nonneg_left hcap hx
        nlinarith only [hm]

theorem p4Q2PZ37BAO_incoming_budget (beta : ℝ) (S : Finset IE) (A : Cfg)
    (f : IE) (hf : f ∈ S) (hb : |beta| ≤ 1/6912) :
    (∑ e ∈ S, P 35 beta S A e f) ≤ 3/5 := by
  have hcount : (∑ e ∈ S.erase f, (Count f e : ℝ)) ≤ 18 := by
    exact_mod_cast p4Q2PZ37AYU_row_count f S
  have hrow := p4Q2PZ37AZX_epsilon_row beta S f
  calc
    _ = (∑ e ∈ S.erase f, P 35 beta S A e f) + P 35 beta S A f f :=
      (Finset.sum_erase_add S (fun e => P 35 beta S A e f) hf).symm
    _ = ∑ e ∈ S.erase f, P 35 beta S A e f := by simp
    _ ≤ ∑ e ∈ S.erase f, ((1/36:ℝ)*(Count f e : ℝ) +
        (37/36)*(12/5)*Eps beta f e) := by
      apply Finset.sum_le_sum
      intro e _
      simpa only [p4Q2PZ37AZX_count_symm e f,p4Q2PZ37AZX_epsilon_symm beta e f] using
        p4Q2PZ37BAO_incoming_entry beta S A e f hb
    _ = (1/36:ℝ)*(∑ e ∈ S.erase f, (Count f e : ℝ)) +
        (37/36)*(12/5)*(∑ e ∈ S.erase f, Eps beta f e) := by
      rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    _ ≤ 3/5 := by linarith only [hcount,hrow,hb]

theorem p4Q2PZ37BAO_outgoing_budget (beta : ℝ) (S : Finset IE) (A : Cfg)
    (e : IE) (he : e ∈ S) (hb : |beta| ≤ 1/6912) :
    (∑ f ∈ S, Q 35 beta S A e f) ≤ 1/20 := by
  have hrow := p4Q2PZ37AZX_epsilon_row beta S e
  calc
    _ = (∑ f ∈ S.erase e, Q 35 beta S A e f) + Q 35 beta S A e e :=
      (Finset.sum_erase_add S (fun f => Q 35 beta S A e f) he).symm
    _ = ∑ f ∈ S.erase e, Q 35 beta S A e f := by simp
    _ ≤ ∑ f ∈ S.erase e, (296/288:ℝ)*Eps beta e f :=
      Finset.sum_le_sum (fun f _ => p4Q2PZ37BAO_outgoing_entry beta S A e f hb)
    _ = (296/288:ℝ)*(∑ f ∈ S.erase e, Eps beta e f) := by
      rw [Finset.mul_sum]
    _ ≤ 1/20 := by linarith only [hrow,hb]

theorem p4Q2PZ37BAO_uniform_absorption (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hb : |beta| ≤ 1/6912) (g : Cfg → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    (∑ e ∈ S, ∑ f ∈ S, Diss beta S A f (R beta {e} g)) ≤
      ((S.card:ℝ)-7/20)*(∑ e ∈ S, Diss beta S A e g) := by
  have h := p4Q2PZ37BAN_summed_refresh_budget 35 beta S A g hg a ha hlo
    (3/5) (1/20)
    (fun f hf => p4Q2PZ37BAO_incoming_budget beta S A f hf hb)
    (fun e he => p4Q2PZ37BAO_outgoing_budget beta S A e he hb)
  calc
    _ ≤ ((S.card:ℝ)+3/5+1/20)*(∑ e ∈ S, Diss beta S A e g) -
        (∑ e ∈ S, Diss beta S A e g) := (le_sub_iff_add_le).mpr h
    _ = _ := by ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAO_epsilon_cap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAO_incoming_entry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAO_outgoing_entry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAO_incoming_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAO_outgoing_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAO_uniform_absorption
