import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonVolumeUniformEntropyPropagationBudgetV5_PZ37BAO
import Mathlib.Tactic

/-! Genuine finite Wilson random-scan local entropy convexity and one-step
contraction. Use the log-sum inequality, not a difference of Jensen bounds.
No iteration limit, approximate tensorization, MLSI or continuum gap here. -/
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
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "BE" => p4Q2PZ37AZY_blockEntropy
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Single" => p4Q2PZ37AYY_single
local notation "K" => (fun (x m : ℝ) => x*(Real.log x-Real.log m))
local notation "Avg" => (fun (S : Finset IE) (g : IE → Cfg → ℝ) (U : Cfg) =>
  (Finset.card S:ℝ)⁻¹ * (∑ e ∈ S, g e U))
local notation "Scan" => (fun (beta : ℝ) (S : Finset IE) (g : Cfg → ℝ) =>
  Avg S (fun e => R beta (Singleton.singleton e) g))
local notation "Diss" => (fun (beta : ℝ) (S : Finset IE) (A : Cfg) (e : IE) (g : Cfg → ℝ) =>
  ∫ U, BE beta (Singleton.singleton e) g U ∂Single beta S A)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37BAP_logsum (S : Finset IE) (hS : S.Nonempty)
    (x m : IE → ℝ) (hx : ∀ e ∈ S, 0 < x e) (hm : ∀ e ∈ S, 0 < m e)
    (w : ℝ) (hw : 0 < w) :
    K (w*(∑ e ∈ S, x e)) (w*(∑ e ∈ S, m e)) ≤
      w*(∑ e ∈ S, K (x e) (m e)) := by
  let X := w*(∑ e ∈ S, x e)
  let M := w*(∑ e ∈ S, m e)
  have hX : 0 < X := mul_pos hw (Finset.sum_pos hx hS)
  have hM : 0 < M := mul_pos hw (Finset.sum_pos hm hS)
  let z := X/M
  have hz : 0 < z := div_pos hX hM
  have hMz : M*z = X := by
    dsimp only [z]
    rw [mul_comm M, div_mul_cancel₀ _ hM.ne']
  have hlog : Real.log z = Real.log X-Real.log M :=
    Real.log_div hX.ne' hM.ne'
  have hpoint (e : IE) (he : e ∈ S) :
      x e*(1+Real.log z)-m e*z ≤ K (x e) (m e) := by
    have ht := p4Q2PZ37AZY_log_tangent (m e*z) (x e)
      (mul_pos (hm e he) hz) (hx e he)
    rw [Real.log_mul (hm e he).ne' hz.ne'] at ht
    change x e*(1+Real.log z)-m e*z ≤ x e*(Real.log (x e)-Real.log (m e))
    nlinarith only [ht]
  change K X M ≤ w*(∑ e ∈ S, K (x e) (m e))
  calc
    _ = X*(1+Real.log z)-M*z := by
      change X*(Real.log X-Real.log M) = X*(1+Real.log z)-M*z
      rw [hMz,hlog]
      ring
    _ = w*((∑ e ∈ S, x e)*(1+Real.log z)-(∑ e ∈ S, m e)*z) := by
      dsimp only [X,M]
      ring
    _ = w*(∑ e ∈ S, (x e*(1+Real.log z)-m e*z)) := by
      rw [Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun e he => hpoint e he)) hw.le

theorem p4Q2PZ37BAP_average_cont (S : Finset IE) (g : IE → Cfg → ℝ)
    (hg : ∀ e, Continuous (g e)) : Continuous (Avg S g) := by
  have hsum : Continuous (fun U : Cfg => ∑ e ∈ S, g e U) := by
    induction S using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : Cfg => (0:ℝ)))
    | @insert e T he ih =>
      simpa only [Finset.sum_insert he] using (hg e).add ih
  exact hsum.const_mul _

theorem p4Q2PZ37BAP_average_lower (S : Finset IE) (hS : S.Nonempty)
    (g : IE → Cfg → ℝ) (a : ℝ) (hlo : ∀ e U, a ≤ g e U) (U : Cfg) :
    a ≤ Avg S g U := by
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hs : (S.card:ℝ)*a ≤ ∑ e ∈ S, g e U := by
    calc
      _ = ∑ _e ∈ S, a := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun e _ => hlo e U)
  change a ≤ (S.card:ℝ)⁻¹*(∑ e ∈ S, g e U)
  calc
    _ = (S.card:ℝ)⁻¹*((S.card:ℝ)*a) := by
      rw [← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_pos.mpr hn).le

theorem p4Q2PZ37BAP_entropy_logratio (mu : Measure Cfg)
    (g : Cfg → ℝ) (hg : Continuous g) (hp : ∀ U, 0 < g U)
    [IsProbabilityMeasure mu] :
    (∫ U, K (g U) (∫ V, g V ∂mu) ∂mu) = Ent mu g := by
  let m := ∫ V, g V ∂mu
  have hi : Integrable g mu :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hphi : Integrable (fun U => Phi (g U)) mu :=
    (p4Q2PZ37AZY_phi_cont g hg hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc : Integrable (fun U => g U * Real.log m) mu := hi.mul_const _
  have heq : (fun U => K (g U) m) = (fun U => Phi (g U)-g U*Real.log m) := by
    funext U
    unfold p4Q2PZ37AZY_phi
    ring
  change (∫ U, K (g U) m ∂mu) = (∫ U, Phi (g U) ∂mu)-Phi m
  rw [heq,integral_sub hphi hc,integral_mul_const]; rfl

theorem p4Q2PZ37BAP_entropy_average (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (S : Finset IE) (hS : S.Nonempty) (g : IE → Cfg → ℝ)
    (hg : ∀ e, Continuous (g e)) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ e U, a ≤ g e U) :
    Ent mu (Avg S g) ≤ (S.card:ℝ)⁻¹*(∑ e ∈ S, Ent mu (g e)) := by
  let w := (S.card:ℝ)⁻¹
  let H := Avg S g
  let m := fun e => ∫ V, g e V ∂mu
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hw : 0 < w := inv_pos.mpr hn
  have hH : Continuous H := p4Q2PZ37BAP_average_cont S g hg
  have hHpos : ∀ U, 0 < H U :=
    fun U => ha.trans_le (p4Q2PZ37BAP_average_lower S hS g a hlo U)
  have hp (e : IE) (U : Cfg) : 0 < g e U := ha.trans_le (hlo e U)
  have hi (e : IE) : Integrable (g e) mu :=
    (hg e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (e : IE) : 0 < m e := by
    have h : a ≤ ∫ V, g e V ∂mu := by
      calc
        a = ∫ _ : Cfg, a ∂mu := by simp
        _ ≤ _ := integral_mono (integrable_const a) (hi e) (hlo e)
    exact ha.trans_le h
  have hmean : (∫ U, H U ∂mu) = w*(∑ e ∈ S, m e) := by
    change (∫ U, w*(∑ e ∈ S, g e U) ∂mu) = w*(∑ e ∈ S, m e)
    rw [integral_const_mul,integral_finset_sum S (fun e _ => hi e)]
  have hK (f : Cfg → ℝ) (hf : Continuous f) (hfpos : ∀ U, 0 < f U) (b : ℝ) :
      Continuous (fun U => K (f U) b) :=
    hf.mul ((hf.log (fun U => (hfpos U).ne')).sub continuous_const)
  have hki (e : IE) : Integrable (fun U => K (g e U) (m e)) mu :=
    (hK (g e) (hg e) (hp e) (m e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hLeft : Integrable (fun U => K (H U) (∫ V, H V ∂mu)) mu :=
    (hK H hH hHpos (∫ U, H U ∂mu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRight : Integrable (fun U => w*(∑ e ∈ S, K (g e U) (m e))) mu :=
    (p4Q2PZ37BAP_average_cont S (fun e U => K (g e U) (m e))
      (fun e => hK (g e) (hg e) (hp e) (m e))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  change Ent mu H ≤ w*(∑ e ∈ S, Ent mu (g e))
  calc
    _ = ∫ U, K (H U) (∫ V, H V ∂mu) ∂mu :=
      (p4Q2PZ37BAP_entropy_logratio mu H hH hHpos).symm
    _ ≤ ∫ U, w*(∑ e ∈ S, K (g e U) (m e)) ∂mu := by
      apply integral_mono hLeft hRight
      intro U
      rw [hmean]
      exact p4Q2PZ37BAP_logsum S hS (fun e => g e U) m
        (fun e _ => hp e U) (fun e _ => hm e) w hw
    _ = _ := by
      rw [integral_const_mul,integral_finset_sum S (fun e _ => hki e)]
      congr 1
      exact Finset.sum_congr rfl (fun e _ =>
        p4Q2PZ37BAP_entropy_logratio mu (g e) (hg e) (hp e))

theorem p4Q2PZ37BAP_block_average (beta : ℝ) (D S : Finset IE) (hS : S.Nonempty)
    (g : IE → Cfg → ℝ) (hg : ∀ e, Continuous (g e))
    (a : ℝ) (ha : 0 < a) (hlo : ∀ e U, a ≤ g e U) (U : Cfg) :
    BE beta D (Avg S g) U ≤ (S.card:ℝ)⁻¹*(∑ e ∈ S, BE beta D (g e) U) := by
  letI := p4Q2PZ37AYY_single_probability beta D U
  simp only [p4Q2PZ37AZY_blockEntropy_is_entropy]
  exact p4Q2PZ37BAP_entropy_average (Single beta D U) S hS g hg a ha hlo

theorem p4Q2PZ37BAP_integrated_average (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (f : IE) (g : IE → Cfg → ℝ)
    (hg : ∀ e, Continuous (g e)) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ e U, a ≤ g e U) :
    Diss beta S A f (Avg S g) ≤ (S.card:ℝ)⁻¹*(∑ e ∈ S, Diss beta S A f (g e)) := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  have hleft := p4Q2PZ37AZY_blockEntropy_cont beta {f} (Avg S g)
    (p4Q2PZ37BAP_average_cont S g hg) a ha (p4Q2PZ37BAP_average_lower S hS g a hlo)
  have hc (e : IE) := p4Q2PZ37AZY_blockEntropy_cont beta {f} (g e) (hg e) a ha (hlo e)
  have hr := p4Q2PZ37BAP_average_cont S (fun e => BE beta {f} (g e)) hc
  have hi (e : IE) : Integrable (BE beta {f} (g e)) mu :=
    (hc e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ U, BE beta {f} (Avg S g) U ∂mu) ≤
    (S.card:ℝ)⁻¹*(∑ e ∈ S, ∫ U, BE beta {f} (g e) U ∂mu)
  calc
    _ ≤ ∫ U, (S.card:ℝ)⁻¹*(∑ e ∈ S, BE beta {f} (g e) U) ∂mu :=
      integral_mono (hleft.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun U => p4Q2PZ37BAP_block_average beta {f} S hS g hg a ha hlo U)
    _ = _ := by rw [integral_const_mul,integral_finset_sum S (fun e _ => hi e)]

theorem p4Q2PZ37BAP_scan_preservation (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (g : Cfg → ℝ) (hg : Continuous g) (a : ℝ) (hlo : ∀ U, a ≤ g U) :
    Continuous (Scan beta S g) ∧ ∀ U, a ≤ Scan beta S g U := by
  exact ⟨p4Q2PZ37BAP_average_cont S _ (fun e => p4Q2PZ37AZF_refresh_cont beta {e} g hg),
    p4Q2PZ37BAP_average_lower S hS _ a
      (fun e U => p4Q2PZ37AZY_refresh_lower beta {e} g hg a hlo U)⟩

theorem p4Q2PZ37BAP_scan_invariance (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (g : Cfg → ℝ) (hg : Continuous g) :
    (∫ U, Scan beta S g U ∂Single beta S A) = ∫ U, g U ∂Single beta S A := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hi (e : IE) : Integrable (R beta {e} g) mu :=
    (p4Q2PZ37AZF_refresh_cont beta {e} g hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ U, (S.card:ℝ)⁻¹*(∑ e ∈ S, R beta {e} g U) ∂mu) = ∫ U, g U ∂mu
  rw [integral_const_mul,integral_finset_sum S (fun e _ => hi e)]
  have hs : (∑ e ∈ S, ∫ U, R beta {e} g U ∂mu) =
      (S.card:ℝ)*(∫ U, g U ∂mu) := by
    calc
      _ = ∑ _e ∈ S, ∫ U, g U ∂mu := Finset.sum_congr rfl (fun e he =>
        p4Q2PZ37AZF_refresh_invariance beta {e} S (Finset.singleton_subset_iff.mpr he) A g hg)
      _ = _ := by simp [nsmul_eq_mul]
  rw [hs,← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]

theorem p4Q2PZ37BAP_scan_contraction (beta : ℝ) (S : Finset IE) (A : Cfg)
    (hS : S.Nonempty) (hb : |beta| ≤ 1/6912) (g : Cfg → ℝ)
    (hg : Continuous g) (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ g U) :
    (∑ f ∈ S, Diss beta S A f (Scan beta S g)) ≤
      (1-7/(20*(S.card:ℝ)))*(∑ f ∈ S, Diss beta S A f g) := by
  let w := (S.card:ℝ)⁻¹
  have hn : (0:ℝ) < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hw : 0 ≤ w := (inv_pos.mpr hn).le
  have hpoint (f : IE) : Diss beta S A f (Scan beta S g) ≤
      w*(∑ e ∈ S, Diss beta S A f (R beta {e} g)) :=
    p4Q2PZ37BAP_integrated_average beta S A hS f
      (fun e => R beta {e} g) (fun e => p4Q2PZ37AZF_refresh_cont beta {e} g hg)
      a ha (fun e U => p4Q2PZ37AZY_refresh_lower beta {e} g hg a hlo U)
  calc
    _ ≤ ∑ f ∈ S, w*(∑ e ∈ S, Diss beta S A f (R beta {e} g)) :=
      Finset.sum_le_sum (fun f _ => hpoint f)
    _ = w*(∑ e ∈ S, ∑ f ∈ S, Diss beta S A f (R beta {e} g)) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ w*(((S.card:ℝ)-7/20)*(∑ f ∈ S, Diss beta S A f g)) :=
      mul_le_mul_of_nonneg_left (p4Q2PZ37BAO_uniform_absorption beta S A hb g hg a ha hlo) hw
    _ = _ := by
      dsimp only [w]
      field_simp [hn.ne']

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_logsum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_average_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_average_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_entropy_logratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_entropy_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_block_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_integrated_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_scan_preservation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_scan_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_scan_contraction
