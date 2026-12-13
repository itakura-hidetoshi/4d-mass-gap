import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonRandomScanEntropyConvexityV5_PZ37BAP
import Mathlib.Tactic

/-! Genuine finite Wilson random-refresh histories, expressed as iterated
finite averaging on scalar observables of densities. BAO supplies the
energy-induced propagation budget; exact AZY local entropy loss telescopes.
No terminal convergence, tensorization, MLSI or physical mass gap asserted. -/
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
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Single" => p4Q2PZ37AYY_single
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "BE" => p4Q2PZ37AZY_blockEntropy
local notation "Diss" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) (e : IE) (g : Cfg → ℝ) =>
  ∫ U, BE beta (Singleton.singleton e) g U ∂Single beta S A)
local notation "Total" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) (g : Cfg → ℝ) =>
  ∑ e ∈ S, Diss beta S A e g)
local notation "H" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) =>
  Ent (Single beta S A))
local notation "Step" => (fun (beta : ℝ) (S : Finset IE) (F : (Cfg → ℝ) → ℝ)
    (g : Cfg → ℝ) => (Finset.card S:ℝ)⁻¹ * (∑ e ∈ S, F (R beta (Singleton.singleton e) g)))
local notation "Path" => (fun (beta : ℝ) (S : Finset IE) (n : ℕ) =>
  Nat.iterate (Step beta S) n)
local notation "q" => (fun (S : Finset IE) => 1-7/(20*(Finset.card S:ℝ)))
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37BAQ_step_budget (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1/6912) (g : Cfg → ℝ)
    (hg : Continuous g) (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    Step beta S (Total beta S A) g ≤ q S * Total beta S A g := by
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  change (S.card:ℝ)⁻¹*(∑ e ∈ S,∑ f ∈ S,Diss beta S A f (R beta {e} g)) ≤
    (1-7/(20*(S.card:ℝ)))*(∑ f ∈ S,Diss beta S A f g)
  calc
    _ ≤ (S.card:ℝ)⁻¹*(((S.card:ℝ)-7/20)*(∑ f ∈ S,Diss beta S A f g)) :=
      mul_le_mul_of_nonneg_left
        (p4Q2PZ37BAO_uniform_absorption beta S A hb g hg a ha hlo) (inv_pos.mpr hn).le
    _ = _ := by field_simp [hn.ne']

theorem p4Q2PZ37BAQ_step_entropy_balance (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (g : Cfg → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    H beta S A g - Step beta S (H beta S A) g =
      (S.card:ℝ)⁻¹ * Total beta S A g := by
  let w := (S.card:ℝ)⁻¹
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hs : (∑ e ∈ S, (H beta S A g-H beta S A (R beta {e} g))) =
      Total beta S A g :=
    Finset.sum_congr rfl (fun e he => p4Q2PZ37AZY_entropy_drop beta {e} S
      (Finset.singleton_subset_iff.mpr he) A g hg a ha hlo)
  rw [Finset.sum_sub_distrib] at hs
  have hc : (∑ _e ∈ S,H beta S A g) = (S.card:ℝ)*H beta S A g := by
    simp [nsmul_eq_mul]
  rw [hc] at hs
  have hw : w*((S.card:ℝ)*H beta S A g) = H beta S A g := by
    dsimp only [w]
    rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  change H beta S A g-w*(∑ e ∈ S,H beta S A (R beta {e} g)) =
    w*Total beta S A g
  calc
    _ = w*((S.card:ℝ)*H beta S A g-(∑ e ∈ S,H beta S A (R beta {e} g))) := by
      rw [mul_sub,hw]
    _ = _ := by rw [hs]

theorem p4Q2PZ37BAQ_path_local_decay (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1/6912) (n : ℕ) (g : Cfg → ℝ)
    (hg : Continuous g) (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    Path beta S n (Total beta S A) g ≤ (q S)^n * Total beta S A g := by
  let w := (S.card:ℝ)⁻¹
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hc : (1:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr hS : 0 < S.card)
  have hden : 0 < 20*(S.card:ℝ) := by positivity
  have hq : 0 ≤ q S := sub_nonneg.mpr ((div_le_iff₀ hden).mpr (by linarith only [hc]))
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have hs : Path beta S (n+1) (Total beta S A) g =
        w*(∑ e ∈ S, Path beta S n (Total beta S A) (R beta {e} g)) :=
      congrFun (Function.iterate_succ_apply' (Step beta S) n (Total beta S A)) g
    rw [hs]
    calc
      _ ≤ w*(∑ e ∈ S,(q S)^n*Total beta S A (R beta {e} g)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hn).le
        apply Finset.sum_le_sum
        intro e _
        exact ih (R beta {e} g) (p4Q2PZ37AZF_refresh_cont beta {e} g hg)
          (p4Q2PZ37AZY_refresh_lower beta {e} g hg a hlo)
      _ = (q S)^n*Step beta S (Total beta S A) g := by
        rw [← Finset.mul_sum]
        change w*((q S)^n*(∑ e ∈ S,Total beta S A (R beta {e} g))) =
          (q S)^n*(w*(∑ e ∈ S,Total beta S A (R beta {e} g)))
        ring
      _ ≤ (q S)^n*(q S*Total beta S A g) :=
        mul_le_mul_of_nonneg_left
          (p4Q2PZ37BAQ_step_budget beta S A hS hb g hg a ha hlo) (pow_nonneg hq n)
      _ = _ := by rw [pow_succ,mul_assoc]

theorem p4Q2PZ37BAQ_path_entropy_step (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (n : ℕ) (g : Cfg → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    Path beta S n (H beta S A) g - Path beta S (n+1) (H beta S A) g =
      (S.card:ℝ)⁻¹ * Path beta S n (Total beta S A) g := by
  let w := (S.card:ℝ)⁻¹
  induction n generalizing g with
  | zero =>
    simpa only [Function.iterate_zero_apply,Function.iterate_succ_apply'] using
      p4Q2PZ37BAQ_step_entropy_balance beta S A hS g hg a ha hlo
  | succ n ih =>
    have h1 : Path beta S (n+1) (H beta S A) g =
        w*(∑ e ∈ S,Path beta S n (H beta S A) (R beta {e} g)) :=
      congrFun (Function.iterate_succ_apply' (Step beta S) n (H beta S A)) g
    have h2 : Path beta S (n+1+1) (H beta S A) g =
        w*(∑ e ∈ S,Path beta S (n+1) (H beta S A) (R beta {e} g)) :=
      congrFun (Function.iterate_succ_apply' (Step beta S) (n+1) (H beta S A)) g
    have h3 : Path beta S (n+1) (Total beta S A) g =
        w*(∑ e ∈ S,Path beta S n (Total beta S A) (R beta {e} g)) :=
      congrFun (Function.iterate_succ_apply' (Step beta S) n (Total beta S A)) g
    change Path beta S (n+1) (H beta S A) g-Path beta S (n+1+1) (H beta S A) g =
      w*Path beta S (n+1) (Total beta S A) g
    rw [h1,h2,h3,← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    calc
      _ = ∑ e ∈ S,w*Path beta S n (Total beta S A) (R beta {e} g) :=
        Finset.sum_congr rfl (fun e _ => ih (R beta {e} g)
          (p4Q2PZ37AZF_refresh_cont beta {e} g hg)
          (p4Q2PZ37AZY_refresh_lower beta {e} g hg a hlo))
      _ = _ := by rw [← Finset.mul_sum]

theorem p4Q2PZ37BAQ_path_entropy_telescope (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (n : ℕ) (g : Cfg → ℝ) (hg : Continuous g)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    H beta S A g-Path beta S n (H beta S A) g =
      (S.card:ℝ)⁻¹*(∑ j ∈ Finset.range n,Path beta S j (Total beta S A) g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,← ih]
    have hs := p4Q2PZ37BAQ_path_entropy_step beta S A hS n g hg a ha hlo
    linarith only [hs]

theorem p4Q2PZ37BAQ_path_finite_budget (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1/6912) (n : ℕ) (g : Cfg → ℝ)
    (hg : Continuous g) (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    H beta S A g-Path beta S n (H beta S A) g ≤
      (20/7:ℝ)*(1-(q S)^n)*Total beta S A g := by
  let w := (S.card:ℝ)⁻¹
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hw : 0 ≤ w := (inv_pos.mpr hn).le
  have hcoeff : (20/7:ℝ)*(1-q S)=w := by
    change (20/7:ℝ)*(1-(1-7/(20*(S.card:ℝ))))=(S.card:ℝ)⁻¹
    field_simp [hn.ne']
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := p4Q2PZ37BAQ_path_entropy_step beta S A hS n g hg a ha hlo
    have hd := p4Q2PZ37BAQ_path_local_decay beta S A hS hb n g hg a ha hlo
    calc
      _ = (H beta S A g-Path beta S n (H beta S A) g) +
          w*Path beta S n (Total beta S A) g := by
        change _ = _ + (S.card:ℝ)⁻¹*_
        linarith only [hs]
      _ ≤ (20/7:ℝ)*(1-(q S)^n)*Total beta S A g +
          w*((q S)^n*Total beta S A g) :=
        add_le_add ih (mul_le_mul_of_nonneg_left hd hw)
      _ = _ := by rw [pow_succ,← hcoeff]; ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAQ_step_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAQ_step_entropy_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAQ_path_local_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAQ_path_entropy_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAQ_path_entropy_telescope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAQ_path_finite_budget
