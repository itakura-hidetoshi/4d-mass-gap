import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFiniteRefreshCancellationV5_PZ37BBH
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bbiProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Step" => (fun (b : ℝ) (K : Cfg → ℝ) (e : IE) => R b (Singleton.singleton e : Finset IE) K)
local notation "NextJ" => (fun (J : Finset IE) (e : IE) =>
  ite (e ∈ J) (Finset.erase J e ∪ p4Q2PZ37AZC_neighbors e) J)
local notation "Mix" => (fun (b : ℝ) (W : Finset (List IE)) (a : List IE → ℝ)
  (H : Cfg → ℝ) (U : Cfg) => Finset.sum W (fun w => a w * List.foldl (Step b) H w U))

/-- Track active updates only. Every word in S preserves the Gibbs integral. -/
theorem p4Q2PZ37BBI_active (beta : ℝ) (S : Finset IE) (A : Cfg) (w : List IE)
    (hw : ∀ e ∈ w, e ∈ S) (J : Finset IE) (H : Cfg → ℝ)
    (hc : Continuous H) (hl : Local J H) :
    Continuous (w.foldl (Step beta) H) ∧
    Local (w.foldl NextJ J) (w.foldl (Step beta) H) ∧
    (∫ U, w.foldl (Step beta) H U ∂Single beta S A) = ∫ U, H U ∂Single beta S A := by
  induction w generalizing J H with
  | nil => exact ⟨hc,hl,rfl⟩
  | cons e w ih =>
    have he : e ∈ S := hw e (List.mem_cons_self ..)
    have ht : ∀ f ∈ w, f ∈ S := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    have hs : Local (NextJ J e) (R beta {e} H) := by
      change Local (if e ∈ J then J.erase e ∪ p4Q2PZ37AZC_neighbors e else J) (R beta {e} H)
      by_cases hj : e ∈ J
      · simp only [if_pos hj]
        exact p4Q2PZ37BBG_single_support beta e J H hc hl
      · simp only [if_neg hj]
        rw [p4Q2PZ37BBG_outside beta e J hj H hc hl]
        exact hl
    obtain ⟨hc',hl',hm⟩ := ih ht (NextJ J e) (R beta {e} H)
      (p4Q2PZ37AZF_refresh_cont beta {e} H hc) hs
    exact ⟨hc',hl',hm.trans (p4Q2PZ37AZF_refresh_invariance beta {e} S
      (Finset.singleton_subset_iff.mpr he) A H hc)⟩

/-- The mixture of separated words is exterior-local with known total mass. -/
theorem p4Q2PZ37BBI_exterior_mix (beta : ℝ) (S : Finset IE) (A : Cfg)
    (J D : Finset IE) (H : Cfg → ℝ) (hc : Continuous H) (hl : Local J H)
    (hm : (∫ U, H U ∂Single beta S A) = 1)
    (W : Finset (List IE)) (a : List IE → ℝ)
    (hw : ∀ w ∈ W, ∀ e ∈ w, e ∈ S)
    (hd : ∀ w ∈ W, Disjoint D (w.foldl NextJ J)) :
    Continuous (Mix beta W a H) ∧
    (∫ U, Mix beta W a H U ∂Single beta S A) = ∑ w ∈ W, a w ∧
    ∃ K : Finset IE, Disjoint D K ∧ Local K (Mix beta W a H) := by
  have h := fun w hmem => p4Q2PZ37BBI_active beta S A w (hw w hmem) J H hc hl
  have ht (w : List IE) (hmem : w ∈ W) :
      Continuous (fun U => a w * w.foldl (Step beta) H U) :=
    continuous_const.mul (h w hmem).1
  have hs (T : Finset (List IE)) (hT : T ⊆ W) :
      Continuous (fun U => ∑ w ∈ T, a w * w.foldl (Step beta) H U) ∧
      (∫ U, ∑ w ∈ T, a w * w.foldl (Step beta) H U ∂Single beta S A) = ∑ w ∈ T, a w := by
    induction T using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, integral_zero]
      exact ⟨continuous_const,True.intro⟩
    | @insert w T hwT ih =>
      have hw' := hT (Finset.mem_insert_self w T)
      obtain ⟨htc,htm⟩ := ih (fun _ hx => hT (Finset.mem_insert.mpr (Or.inr hx)))
      simp only [Finset.sum_insert hwT]
      refine ⟨(ht w hw').add htc,?_⟩
      have hi : Integrable (fun U => a w * w.foldl (Step beta) H U) (Single beta S A) :=
        (ht w hw').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hj : Integrable (fun U => ∑ v ∈ T, a v * v.foldl (Step beta) H U) (Single beta S A) :=
        htc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_add hi hj, integral_const_mul, (h w hw').2.2, hm, mul_one, htm]
  obtain ⟨hcont,htotal⟩ := hs W (fun _ hx => hx)
  refine ⟨hcont,htotal,W.biUnion (fun w => w.foldl NextJ J),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨w,hw',hwe⟩ := Finset.mem_biUnion.mp he'
    exact Finset.disjoint_left.mp (hd w hw') he hwe
  · intro U V huv
    apply Finset.sum_congr rfl
    intro w hw'
    exact congrArg (fun x : ℝ => a w * x) ((h w hw').2.1 U V
      (fun e he => huv e (Finset.mem_biUnion.mpr ⟨w,hw',he⟩)))

/-- Combine entropy decay and the Yoshida boundary factor with an explicit
    overshoot correction. No domination or Poisson representation is assumed. -/
theorem p4Q2PZ37BBI_entropy_yoshida (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (hm : (∫ U, u U ∂Single beta S A) = 1)
    (hp : Integrable (fun U => Psi (u U)) (Single beta S A)) (t : NNReal)
    (F : Finset IE) (d : ℕ) (hD : Ball F d ⊆ S) (hq : Q beta < 1)
    (O : Cfg → ℝ) (hOc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ U, |O U| ≤ M) (hlocO : Local F O)
    (J : Finset IE) (H : Cfg → ℝ) (hc : Continuous H) (hl : Local J H)
    (hi : H =ᵐ[Single beta S A] (fun U => u U))
    (W : Finset (List IE)) (a : List IE → ℝ)
    (hw : ∀ w ∈ W, ∀ e ∈ w, e ∈ S)
    (hd : ∀ w ∈ W, Disjoint (Ball F d) (w.foldl NextJ J)) :
    |(∫ U, T1 beta S A t u U * O U ∂Single beta S A) -
      (∫ U, O U ∂Single beta S A)| ≤
    min (M * (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
        Real.exp (-(7/40 : ℝ)*(t : ℝ))))
      (2*M * (1 - (∑ w ∈ W, a w) +
        2 * (∫ U, max (Mix beta W a H U - T1 beta S A t u U) 0 ∂Single beta S A)) +
       ((2*M*(F.card : ℝ)) * ((Q beta)^d * Q beta / (1-Q beta))) *
        (Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) *
         Real.exp (-(7/40 : ℝ)*(t : ℝ)))) := by
  have hmass : (∫ U, H U ∂Single beta S A) = 1 := (integral_congr_ae hi).trans hm
  obtain ⟨hc',hm',K,hK,hl'⟩ :=
    p4Q2PZ37BBI_exterior_mix beta S A J (Ball F d) H hc hl hmass W a hw hd
  have res := p4Q2PZ37BBF_unrefreshed_ball beta S hS hb A u hu hm hp t F d hD hq
    O hOc M hM hO hlocO K hK (Mix beta W a H) hc' hl'
  let mu := Single beta S A
  let v : Cfg → ℝ := fun U => T1 beta S A t u U
  let g : Cfg → ℝ := Mix beta W a H
  have hv : Integrable v mu := L1.integrable_coeFn _
  have hg : Integrable g mu :=
    hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvm : (∫ U, v U ∂mu) = 1 := (p4Q2PZ37BAZ_semigroupL1_mass beta S A t u).trans hm
  have hgm : (∫ U, g U ∂mu) = ∑ w ∈ W, a w := hm'
  have hgap : (∫ U, |v U - g U| ∂mu) =
      1 - (∑ w ∈ W, a w) + 2 * (∫ U, max (g U - v U) 0 ∂mu) := by
    have he : 2 * (∫ U, max (g U - v U) 0 ∂mu) =
        (∫ U, |v U - g U| ∂mu) - (∫ U, (v U - g U) ∂mu) := by
      have hdif : Integrable (fun U => v U - g U) mu := hv.sub hg
      have habs : Integrable (fun U => |v U - g U|) mu := hdif.abs
      rw [← integral_const_mul, ← integral_sub habs hdif]
      apply integral_congr_ae
      filter_upwards [] with U
      change 2 * max (g U - v U) 0 = |v U - g U| - (v U - g U)
      rcases le_total (g U) (v U) with h | h
      · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    rw [he, integral_sub hv hg, hvm, hgm]
    ring
  rw [hgap] at res
  exact res

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBI_active
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBI_exterior_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBI_entropy_yoshida
