import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonVolumeUniformExponentialEntropyMixingV5_PZ37BAV
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! Remove the finite positive box for genuine nonnegative L2 inputs.
Clipping is dominated by u+1; positivity of the actual heat-bath semigroup
transports the dominator. Pass the BAV bound via dominated subsequences.
No unrestricted L1 or continuum claim. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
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
local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "Box" => p4Q2PZ37BAC_box
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "Pot" => p4Q2PZ37BAC_potential
local notation "Mean" => p4Q2PZ37BAB_mean
local notation "One" => p4Q2PZ37AZT_oneL2
local notation "NN" => p4Q2PZ37BAA_nonnegative
local notation "T" => p4Q2PZ37BAA_semigroup
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bawProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAW_phi_bound (x : ℝ) (hx : 0 ≤ x) :
    ‖Phi x‖ ≤ 1+x^2 := by
  change ‖x * Real.log x‖ ≤ 1+x^2
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  · by_cases h1 : x ≤ 1
    · have hlog := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
      rw [Real.log_inv, mul_sub, mul_inv_cancel₀ h.ne'] at hlog
      rw [Real.norm_eq_abs, abs_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos h.le (Real.log_nonpos h.le h1))]
      nlinarith [sq_nonneg x]
    · have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) h.le
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg h.le (Real.log_nonneg (le_of_lt (lt_of_not_ge h1))))]
      nlinarith

theorem p4Q2PZ37BAW_clip_pointwise (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => max (((n : ℝ)+1)⁻¹) (min x ((n : ℝ)+1)))
      atTop (𝓝 x) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ)+1 by linarith)
    exact tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hn
  have hm : Tendsto (fun n : ℕ => min x ((n : ℝ)+1)) atTop (𝓝 x) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hn.eventually_ge_atTop x] with n h
    exact (min_eq_left h).symm
  simpa only [max_eq_right hx] using hi.max hm

theorem p4Q2PZ37BAW_box_approximation (mu : Measure Cfg) [IsFiniteMeasure mu]
    (u : H mu) (hu : NN mu u) :
    ∃ v : ℕ → H mu,
      (∀ n : ℕ, v n ∈ Box mu (((n : ℝ)+1)⁻¹) ((n : ℝ)+1)) ∧
      (∀ n, ∀ᵐ U ∂mu, v n U ≤ u U+1) ∧
      Tendsto v atTop (𝓝 u) := by
  let f (n : ℕ) (U : Cfg) := max (((n : ℝ)+1)⁻¹) (min (u U) ((n : ℝ)+1))
  have hn (n : ℕ) : 0 < (n : ℝ)+1 := by positivity
  have hN (n : ℕ) : 1 ≤ (n : ℝ)+1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hi (n : ℕ) : ((n : ℝ)+1)⁻¹ ≤ 1 := by
    rw [← one_div]
    exact (div_le_iff₀ (hn n)).2 (by rw [one_mul]; exact hN n)
  have hl (n : ℕ) (U : Cfg) : ((n : ℝ)+1)⁻¹ ≤ f n U := le_max_left _ _
  have hh (n : ℕ) (U : Cfg) : f n U ≤ (n : ℝ)+1 :=
    max_le ((hi n).trans (hN n)) (min_le_right _ _)
  have hf (n : ℕ) : MemLp (f n) (2 : ℝ≥0∞) mu := by
    have hm : AEStronglyMeasurable (f n) mu :=
      (continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u)
    apply memLp_of_bounded (a := ((n : ℝ)+1)⁻¹) (b := (n : ℝ)+1) _ hm
    exact Eventually.of_forall fun U => ⟨hl n U,hh n U⟩
  let v : ℕ → H mu := fun n => (hf n).toLp (f n)
  have he (n : ℕ) : ∀ᵐ U ∂mu, v n U = f n U := (hf n).coeFn_toLp
  have hb (n : ℕ) : v n ∈ Box mu (((n : ℝ)+1)⁻¹) ((n : ℝ)+1) := by
    constructor
    · filter_upwards [he n] with U hU
      rw [hU]
      exact hl n U
    · filter_upwards [he n] with U hU
      rw [hU]
      exact hh n U
  have hd (n : ℕ) : ∀ᵐ U ∂mu, v n U ≤ u U+1 := by
    filter_upwards [he n,hu] with U hU hp
    rw [hU]
    exact max_le ((hi n).trans (by linarith)) ((min_le_left _ _).trans (by linarith))
  refine ⟨v,hb,hd,?_⟩
  have hdom : Integrable (fun U => (u U+1)^2) mu := by
    have hmem : MemLp (fun U => u U+1) (2 : ℝ≥0∞) mu :=
      (Lp.memLp u).add (memLp_const (1 : ℝ))
    exact hmem.integrable_sq
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun U => (v n U-u U)^2) mu :=
    ((Lp.aestronglyMeasurable (v n)).sub (Lp.aestronglyMeasurable u)).pow 2
  have hbound (n : ℕ) : ∀ᵐ U ∂mu, ‖(v n U-u U)^2‖ ≤ (u U+1)^2 := by
    filter_upwards [hu,(hb n).1,hd n] with U hU hlow hhigh
    have hp : 0 ≤ v n U := (inv_nonneg.mpr (hn n).le).trans hlow
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ (u U+1)-(v n U-u U) := by linarith
    have h2 : 0 ≤ (u U+1)+(v n U-u U) := by linarith
    nlinarith only [mul_nonneg h1 h2]
  have hlim : ∀ᵐ U ∂mu, Tendsto (fun n => (v n U-u U)^2) atTop (𝓝 (0 : ℝ)) := by
    have hall : ∀ᵐ U ∂mu, ∀ n, v n U = f n U := ae_all_iff.mpr he
    filter_upwards [hu,hall] with U hU hV
    have ht : Tendsto (fun n => v n U) atTop (𝓝 (u U)) := by
      apply (p4Q2PZ37BAW_clip_pointwise (u U) hU).congr'
      exact Eventually.of_forall fun n => (hV n).symm
    have hc : Tendsto (fun _ : ℕ => u U) atTop (𝓝 (u U)) := tendsto_const_nhds
    simpa only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (ht.sub hc).pow 2
  have hs : Tendsto (fun n => ‖v n-u‖^2) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_integral_of_dominated_convergence _ hmeas hdom hbound hlim
    simpa only [← p4Q2PZ37BAC_sub_square mu, integral_zero] using h
  rw [tendsto_iff_dist_tendsto_zero]
  simp_rw [dist_eq_norm]
  have hs' := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hs'

theorem p4Q2PZ37BAW_dominated_entropy_tendsto (beta : ℝ) (S : Finset IE) (A : Cfg)
    (v : ℕ → H (Single beta S A)) (u w : H (Single beta S A))
    (hv : Tendsto v atTop (𝓝 u))
    (hn : ∀ n, NN (Single beta S A) (v n))
    (hd : ∀ n, ∀ᵐ U ∂Single beta S A, v n U ≤ w U) :
    Tendsto (fun n => Ent (Single beta S A) (fun U => v n U)) atTop
      (𝓝 (Ent (Single beta S A) (fun U => u U))) := by
  let mu := Single beta S A
  have hdom : Integrable (fun U => 1+(w U)^2) mu :=
    (integrable_const (1 : ℝ)).add (Lp.memLp w).integrable_sq
  have hpot : Tendsto (fun n => Pot mu (v n)) atTop (𝓝 (Pot mu u)) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have hm := tendstoInMeasure_of_tendsto_Lp hv
    obtain ⟨ms,_,hms⟩ := TendstoInMeasure.exists_seq_tendsto_ae
      (fun ε hε => (hm ε hε).comp hns)
    refine ⟨ms,?_⟩
    apply tendsto_integral_of_dominated_convergence (fun U => 1+(w U)^2)
    · intro n
      exact Real.continuous_mul_log.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (v (ns (ms n))))
    · exact hdom
    · intro n
      filter_upwards [hn (ns (ms n)),hd (ns (ms n))] with U h1 h2
      have h := p4Q2PZ37BAW_phi_bound (v (ns (ms n)) U) h1
      have hw : 0 ≤ w U := h1.trans h2
      have hprod : 0 ≤ (w U-v (ns (ms n)) U)*(w U+v (ns (ms n)) U) :=
        mul_nonneg (sub_nonneg.mpr h2) (add_nonneg hw h1)
      apply h.trans
      nlinarith only [hprod]
    · filter_upwards [hms] with U hU
      exact Real.continuous_mul_log.continuousAt.tendsto.comp hU
  have hm : Continuous (fun z : H mu => Mean beta S A z) := by
    unfold p4Q2PZ37BAB_mean
    exact continuous_const.inner continuous_id
  have hmean := (Real.continuous_mul_log.comp hm).continuousAt.tendsto.comp hv
  have he (z : H mu) : Ent mu (fun U => z U) = Pot mu z-Phi (Mean beta S A z) := by
    rw [p4Q2PZ37BAB_mean_integral]
    rfl
  have hfun : (fun n : ℕ => Ent mu (fun U => v n U)) =
      (fun n : ℕ => Pot mu (v n)-Phi (Mean beta S A (v n))) :=
    funext fun n => he (v n)
  change Tendsto (fun n : ℕ => Ent mu (fun U => v n U)) atTop
    (𝓝 (Ent mu (fun U => u U)))
  rw [hfun, he u]
  exact hpot.sub hmean

theorem p4Q2PZ37BAW_semigroup_order (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (ht : 0 ≤ t) (v w : H (Single beta S A))
    (h : ∀ᵐ U ∂Single beta S A, v U ≤ w U) :
    ∀ᵐ U ∂Single beta S A, T beta S A t v U ≤ T beta S A t w U := by
  have hn : NN (Single beta S A) (w-v) := by
    filter_upwards [Lp.coeFn_sub w v,h] with U hU hle
    change 0 ≤ (w-v) U
    rw [show (w-v) U = w U-v U from hU]
    exact sub_nonneg.mpr hle
  have hp := p4Q2PZ37BAA_semigroup_nonnegative beta S A t ht (w-v) hn
  rw [map_sub] at hp
  filter_upwards [Lp.coeFn_sub (T beta S A t w) (T beta S A t v),hp] with U hU hP
  change 0 ≤ (T beta S A t w-T beta S A t v) U at hP
  rw [show (T beta S A t w-T beta S A t v) U =
    T beta S A t w U-T beta S A t v U from hU] at hP
  exact sub_nonneg.mp hP

theorem p4Q2PZ37BAW_interval_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : H (Single beta S A)) (hu : NN (Single beta S A) u)
    (r t : ℝ) (hr : 0 ≤ r) (hrt : r ≤ t) :
    Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      Real.exp (-(7 / 20 : ℝ)*(t-r))*Ent (Single beta S A) (fun U => T beta S A r u U) := by
  let mu := Single beta S A
  obtain ⟨v,hbox,hdom,hv⟩ := p4Q2PZ37BAW_box_approximation mu u hu
  let w := u+One beta S A
  have hle (n : ℕ) : ∀ᵐ U ∂mu, v n U ≤ w U := by
    filter_upwards [hdom n,Lp.coeFn_add u (One beta S A),
      p4Q2PZ37BAB_one_ae beta S A] with U h1 h2 h3
    change w U = u U+One beta S A U at h2
    rw [h2,h3]
    exact h1
  have hnn (n : ℕ) : NN mu (v n) := by
    filter_upwards [(hbox n).1] with U hU
    exact (inv_nonneg.mpr (by positivity : 0 ≤ (n : ℝ)+1)).trans hU
  have he (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => Ent mu (fun U => T beta S A s (v n) U)) atTop
        (𝓝 (Ent mu (fun U => T beta S A s u U))) := by
    apply p4Q2PZ37BAW_dominated_entropy_tendsto beta S A
      (fun n => T beta S A s (v n)) (T beta S A s u) (T beta S A s w)
    · exact (T beta S A s).continuous.continuousAt.tendsto.comp hv
    · intro n
      exact p4Q2PZ37BAA_semigroup_nonnegative beta S A s hs _ (hnn n)
    · intro n
      exact p4Q2PZ37BAW_semigroup_order beta S A s hs _ _ (hle n)
  apply le_of_tendsto_of_tendsto (he t (hr.trans hrt))
    (tendsto_const_nhds.mul (he r hr))
  apply Eventually.of_forall
  intro n
  have ha : 0 < ((n : ℝ)+1)⁻¹ := by positivity
  have hab : ((n : ℝ)+1)⁻¹ ≤ (n : ℝ)+1 := by
    rw [← one_div]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).2
    have hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith
  exact p4Q2PZ37BAV_interval_decay beta S hS hb A _ _ ha hab (v n) (hbox n) r t hr hrt

theorem p4Q2PZ37BAW_initial_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : H (Single beta S A)) (hu : NN (Single beta S A) u)
    (t : ℝ) (ht : 0 ≤ t) :
    Ent (Single beta S A) (fun U => T beta S A t u U) ≤
      Real.exp (-(7 / 20 : ℝ)*t)*Ent (Single beta S A) (fun U => u U) := by
  have h := p4Q2PZ37BAW_interval_decay beta S hS hb A u hu 0 t le_rfl ht
  simpa only [sub_zero,p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAW_phi_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAW_clip_pointwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAW_box_approximation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAW_dominated_entropy_tendsto
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAW_semigroup_order
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAW_interval_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAW_initial_decay
