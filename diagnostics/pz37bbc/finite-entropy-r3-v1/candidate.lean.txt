import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonL1StrongContinuityV5_PZ37BBA
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonNonnegativeL2EntropyMixingV5_PZ37BAW
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! BBC R1 research candidate: genuine finite-entropy L1 mixing.
Truncations are not normalized; retain the moving mass correction.
Prove terminal integrability by Fatou in ENNReal before taking real
integrals. No infinite-volume, spatial mixing or continuum claim. -/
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
local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "T" => p4Q2PZ37BAA_semigroup
local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "E" => p4Q2PZ37BAY_inclusion
local notation "NN" => p4Q2PZ37BAA_nonnegative
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bbcProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BBC_psi_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Psi x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    norm_num
  · have hl := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr h)) h.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ h.ne'] at hl
    change 0 ≤ x * Real.log x - x + 1
    nlinarith only [hl]

theorem p4Q2PZ37BBC_psi_continuous : Continuous Psi := by
  exact (Real.continuous_mul_log.sub continuous_id).add continuous_const

theorem p4Q2PZ37BBC_psi_clip_le (x a : ℝ) (ha : 1 ≤ a) :
    Psi (min x a) ≤ Psi x := by
  by_cases h : x ≤ a
  · rw [min_eq_left h]
  · have hax : a ≤ x := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right hax]
    have ha0 : 0 < a := zero_lt_one.trans_le ha
    have hx0 : 0 < x := ha0.trans_le hax
    have hl := Real.log_le_sub_one_of_pos (div_pos ha0 hx0)
    rw [Real.log_div ha0.ne' hx0.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hx0.le
    have he : x * (a / x - 1) = a - x := by
      rw [mul_sub, mul_one, mul_comm x (a / x), div_mul_cancel₀ _ hx0.ne']
    rw [he] at hm
    have hprod := mul_nonneg (sub_nonneg.mpr hax) (Real.log_nonneg ha)
    change a * Real.log a - a + 1 ≤ x * Real.log x - x + 1
    nlinarith only [hm,hprod]

theorem p4Q2PZ37BBC_clip_pointwise (x : ℝ) :
    Tendsto (fun n : ℕ => min x ((n : ℝ)+1)) atTop (𝓝 x) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop := by
    apply tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ)+1 by linarith)
    exact tendsto_natCast_atTop_atTop
  apply tendsto_const_nhds.congr'
  filter_upwards [hn.eventually_ge_atTop x] with n h
  exact (min_eq_left h).symm

theorem p4Q2PZ37BBC_entropy_congr (mu : Measure Cfg) (f g : Cfg → ℝ)
    (he : f =ᵐ[mu] g) : Ent mu f = Ent mu g := by
  unfold p4Q2PZ37AZY_entropy
  have hPhi : (fun U => Phi (f U)) =ᵐ[mu] (fun U => Phi (g U)) := by
    filter_upwards [he] with U hU
    rw [hU]
  rw [integral_congr_ae hPhi, integral_congr_ae he]

theorem p4Q2PZ37BBC_entropy_corrected (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (f : Cfg → ℝ) (hf : Integrable f mu)
    (hp : Integrable (fun U => Psi (f U)) mu) :
    Ent mu f = (∫ U, Psi (f U) ∂mu) - Psi (∫ U, f U ∂mu) := by
  have hphi : Integrable (fun U => f U * Real.log (f U)) mu := by
    apply ((hp.add hf).sub (integrable_const (1 : ℝ))).congr
    exact Eventually.of_forall fun U => by
      change f U * Real.log (f U) - f U + 1 + f U - 1 = _
      ring
  unfold p4Q2PZ37AZY_entropy p4Q2PZ37AZY_phi
  change (∫ U, f U * Real.log (f U) ∂mu) -
      (∫ U, f U ∂mu) * Real.log (∫ U, f U ∂mu) =
    (∫ U, f U * Real.log (f U) - f U + 1 ∂mu) -
      ((∫ U, f U ∂mu) * Real.log (∫ U, f U ∂mu) - (∫ U, f U ∂mu) + 1)
  have hsub : (∫ U, f U * Real.log (f U) - f U ∂mu) =
      (∫ U, f U * Real.log (f U) ∂mu) - ∫ U, f U ∂mu :=
    integral_sub hphi hf
  have hadd : (∫ U, f U * Real.log (f U) - f U + 1 ∂mu) =
      (∫ U, f U * Real.log (f U) - f U ∂mu) + ∫ _ : Cfg, (1 : ℝ) ∂mu :=
    integral_add (hphi.sub hf) (integrable_const (1 : ℝ))
  rw [hadd,hsub]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem p4Q2PZ37BBC_psi_L2_integrable (mu : Measure Cfg) [IsFiniteMeasure mu]
    (u : H mu) (hu : NN mu u) : Integrable (fun U => Psi (u U)) mu := by
  have hd : Integrable (fun U => 1+(u U)^2) mu :=
    (integrable_const (1 : ℝ)).add (Lp.memLp u).integrable_sq
  have hp : Integrable (fun U => Phi (u U)) mu := by
    apply hd.mono' (Real.continuous_mul_log.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u))
    filter_upwards [hu] with U hU
    exact p4Q2PZ37BAW_phi_bound (u U) hU
  have hi := (Lp.memLp u).integrable (by norm_num)
  exact (hp.sub hi).add (integrable_const (1 : ℝ))

theorem p4Q2PZ37BBC_truncation_approximation (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (u : L mu) (hu : 0 ≤ u)
    (hp : Integrable (fun U => Psi (u U)) mu) :
    ∃ v : ℕ → H mu, (∀ n, NN mu (v n)) ∧
      Tendsto (fun n => E mu (v n)) atTop (𝓝 u) ∧
      Tendsto (fun n => Ent mu (fun U => v n U)) atTop (𝓝 (Ent mu (fun U => u U))) := by
  let f (n : ℕ) (U : Cfg) := min (u U) ((n : ℝ)+1)
  have hu' : 0 ≤ᵐ[mu] u := (Lp.coeFn_nonneg u).2 hu
  have hN (n : ℕ) : 1 ≤ (n : ℝ)+1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n) mu :=
    (continuous_id.min continuous_const).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)
  have hf (n : ℕ) : MemLp (f n) (2 : ℝ≥0∞) mu := by
    apply memLp_of_bounded (a := (0 : ℝ)) (b := (n : ℝ)+1) _ (hmeas n)
    filter_upwards [hu'] with U hU
    exact ⟨le_min hU (zero_le_one.trans (hN n)),min_le_right _ _⟩
  let v : ℕ → H mu := fun n => (hf n).toLp (f n)
  have he (n : ℕ) : ∀ᵐ U ∂mu, v n U = f n U := (hf n).coeFn_toLp
  have hv (n : ℕ) : NN mu (v n) := by
    filter_upwards [he n,hu'] with U h1 h2
    rw [h1]
    exact le_min h2 (zero_le_one.trans (hN n))
  have he1 (n : ℕ) : ∀ᵐ U ∂mu, E mu (v n) U = f n U := by
    rw [p4Q2PZ37BAY_inclusion_apply]
    exact (p4Q2PZ37BAY_toL1_ae mu (v n)).trans (he n)
  have hnorm (n : ℕ) : ‖E mu (v n)-u‖ = ∫ U, ‖f n U-u U‖ ∂mu := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (E mu (v n)) u,he1 n] with U h1 h2
    change (E mu (v n)-u) U = E mu (v n) U-u U at h1
    rw [h1,h2]
  have hi : Integrable (fun U => u U) mu := L1.integrable_coeFn u
  have hL : Tendsto (fun n => E mu (v n)) atTop (𝓝 u) := by
    have hD : Tendsto (fun n => ∫ U, ‖f n U-u U‖ ∂mu) atTop (𝓝 (∫ _ : Cfg, (0 : ℝ) ∂mu)) := by
      apply tendsto_integral_of_dominated_convergence (fun U => u U)
      · intro n
        exact ((hmeas n).sub (Lp.aestronglyMeasurable u)).norm
      · exact hi
      · intro n
        filter_upwards [hu'] with U hU
        have hlow : 0 ≤ f n U := le_min hU (zero_le_one.trans (hN n))
        have hhigh : f n U ≤ u U := min_le_left _ _
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hhigh)]
        linarith
      · apply Eventually.of_forall
        intro U
        have hc : Tendsto (fun _ : ℕ => u U) atTop (𝓝 (u U)) :=
          tendsto_const_nhds
        have h := (p4Q2PZ37BBC_clip_pointwise (u U)).sub hc
        simpa only [sub_self,norm_zero] using h.norm
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [dist_eq_norm,hnorm]
    simpa only [integral_zero] using hD
  have hVlim : ∀ᵐ U ∂mu, Tendsto (fun n => v n U) atTop (𝓝 (u U)) := by
    have hall : ∀ᵐ U ∂mu, ∀ n, v n U = f n U := ae_all_iff.mpr he
    filter_upwards [hall] with U hU
    apply (p4Q2PZ37BBC_clip_pointwise (u U)).congr'
    exact Eventually.of_forall fun n => (hU n).symm
  have hP : Tendsto (fun n => ∫ U, Psi (v n U) ∂mu) atTop
      (𝓝 (∫ U, Psi (u U) ∂mu)) := by
    apply tendsto_integral_of_dominated_convergence (fun U => Psi (u U))
    · intro n
      exact p4Q2PZ37BBC_psi_continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (v n))
    · exact hp
    · intro n
      filter_upwards [he n,hv n] with U h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (p4Q2PZ37BBC_psi_nonneg _ h2),h1]
      exact p4Q2PZ37BBC_psi_clip_le (u U) ((n : ℝ)+1) (hN n)
    · filter_upwards [hVlim] with U hU
      exact p4Q2PZ37BBC_psi_continuous.continuousAt.tendsto.comp hU
  have hI : Continuous (fun w : L mu => ∫ U, w U ∂mu) := continuous_integral
  have hM : Tendsto (fun n => ∫ U, v n U ∂mu) atTop
      (𝓝 (∫ U, u U ∂mu)) := by
    have ht := hI.continuousAt.tendsto.comp hL
    change Tendsto (fun n => ∫ U, E mu (v n) U ∂mu) atTop (𝓝 (∫ U, u U ∂mu)) at ht
    simpa only [p4Q2PZ37BAZ_inclusion_integral] using ht
  have hPM := p4Q2PZ37BBC_psi_continuous.continuousAt.tendsto.comp hM
  refine ⟨v,hv,hL,?_⟩
  have hEq (n : ℕ) := p4Q2PZ37BBC_entropy_corrected mu (fun U => v n U)
    ((Lp.memLp (v n)).integrable (by norm_num)) (p4Q2PZ37BBC_psi_L2_integrable mu (v n) (hv n))
  simp_rw [hEq, p4Q2PZ37BBC_entropy_corrected mu (fun U => u U) hi hp]
  exact hP.sub hPM

theorem p4Q2PZ37BBC_psi_fatou_bound (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (g : ℕ → L mu) (z : L mu) (hz : 0 ≤ z)
    (hg : Tendsto g atTop (𝓝 z)) (hn : ∀ n, 0 ≤ g n)
    (hi : ∀ n, Integrable (fun U => Psi (g n U)) mu)
    (c : ℕ → ℝ) (C : ℝ) (hc : Tendsto c atTop (𝓝 C))
    (hb : ∀ n, (∫ U, Psi (g n U) ∂mu) ≤ c n) :
    Integrable (fun U => Psi (z U)) mu ∧ (∫ U, Psi (z U) ∂mu) ≤ C := by
  have hnon (n : ℕ) : 0 ≤ᵐ[mu] (fun U => Psi (g n U)) :=
    ((Lp.coeFn_nonneg (g n)).2 (hn n)).mono fun U hU => p4Q2PZ37BBC_psi_nonneg _ hU
  have hnonz : 0 ≤ᵐ[mu] (fun U => Psi (z U)) :=
    ((Lp.coeFn_nonneg z).2 hz).mono fun U hU => p4Q2PZ37BBC_psi_nonneg _ hU
  have hc0 (n : ℕ) : 0 ≤ c n := (integral_nonneg_of_ae (hnon n)).trans (hb n)
  have hC : 0 ≤ C := le_of_tendsto_of_tendsto tendsto_const_nhds hc
    (Eventually.of_forall hc0)
  obtain ⟨ns,hns,hae⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    (tendstoInMeasure_of_tendsto_Lp hg)
  let F (n : ℕ) (U : Cfg) := ENNReal.ofReal (Psi (g (ns n) U))
  have hF (n : ℕ) : AEMeasurable (F n) mu :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hi (ns n)).aestronglyMeasurable.aemeasurable
  have hlim : (fun U => liminf (fun n => F n U) atTop) =ᵐ[mu]
      (fun U => ENNReal.ofReal (Psi (z U))) := by
    filter_upwards [hae] with U hU
    exact (ENNReal.tendsto_ofReal (p4Q2PZ37BBC_psi_continuous.continuousAt.tendsto.comp hU)).liminf_eq
  have hbound (n : ℕ) : (∫⁻ U, F n U ∂mu) ≤ ENNReal.ofReal (c (ns n)) := by
    change (∫⁻ U, ENNReal.ofReal (Psi (g (ns n) U)) ∂mu) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hi (ns n)) (hnon (ns n))]
    exact ENNReal.ofReal_le_ofReal (hb (ns n))
  have hle : (∫⁻ U, ENNReal.ofReal (Psi (z U)) ∂mu) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ U, liminf (fun n => F n U) atTop ∂mu := lintegral_congr_ae (Filter.EventuallyEq.symm hlim)
      _ ≤ liminf (fun n => ∫⁻ U, F n U ∂mu) atTop := lintegral_liminf_le' hF
      _ ≤ liminf (fun n => ENNReal.ofReal (c (ns n))) atTop :=
        liminf_le_liminf (Eventually.of_forall hbound)
      _ = _ := (ENNReal.tendsto_ofReal (hc.comp hns.tendsto_atTop)).liminf_eq
  have hzi : Integrable (fun U => Psi (z U)) mu :=
    ⟨p4Q2PZ37BBC_psi_continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable z),
      (hasFiniteIntegral_iff_ofReal hnonz).2 (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hzi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hzi hnonz] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hle

theorem p4Q2PZ37BBC_initial_decay (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (hp : Integrable (fun U => Psi (u U)) (Single beta S A)) (t : NNReal) :
    Integrable (fun U => Psi (T1 beta S A t u U)) (Single beta S A) ∧
      Ent (Single beta S A) (fun U => T1 beta S A t u U) ≤
        Real.exp (-(7 / 20 : ℝ)*(t : ℝ))*Ent (Single beta S A) (fun U => u U) := by
  let mu := Single beta S A
  obtain ⟨v,hv,hL,hEnt⟩ := p4Q2PZ37BBC_truncation_approximation mu u hu hp
  let g (n : ℕ) : L mu := T1 beta S A t (E mu (v n))
  let z : L mu := T1 beta S A t u
  have hgae (n : ℕ) : (fun U => g n U) =ᵐ[mu] (fun U => T beta S A (t : ℝ) (v n) U) := by
    change (fun U => T1 beta S A t (E mu (v n)) U) =ᵐ[mu] _
    rw [p4Q2PZ37BAY_semigroupL1_agrees,p4Q2PZ37BAY_inclusion_apply]
    exact p4Q2PZ37BAY_toL1_ae mu _
  have hNN (n : ℕ) : NN mu (T beta S A (t : ℝ) (v n)) :=
    p4Q2PZ37BAA_semigroup_nonnegative beta S A (t : ℝ) t.coe_nonneg _ (hv n)
  have hg0 (n : ℕ) : 0 ≤ g n := by
    apply (Lp.coeFn_nonneg (g n)).1
    filter_upwards [hgae n,hNN n] with U h1 h2
    rw [h1]
    exact h2
  have hgi (n : ℕ) : Integrable (fun U => Psi (g n U)) mu :=
    (p4Q2PZ37BBC_psi_L2_integrable mu _ (hNN n)).congr ((hgae n).symm.fun_comp Psi)
  have hz0 : 0 ≤ z := p4Q2PZ37BAZ_semigroupL1_nonnegative beta S A t u hu
  have hg : Tendsto g atTop (𝓝 z) :=
    (T1 beta S A t).continuous.continuousAt.tendsto.comp hL
  let k : ℝ := Real.exp (-(7 / 20 : ℝ)*(t : ℝ))
  let c (n : ℕ) := k * Ent mu (fun U => v n U) + Psi (∫ U, g n U ∂mu)
  let C := k * Ent mu (fun U => u U) + Psi (∫ U, z U ∂mu)
  have hI : Continuous (fun w : L mu => ∫ U, w U ∂mu) := continuous_integral
  have hc : Tendsto c atTop (𝓝 C) :=
    (tendsto_const_nhds.mul hEnt).add
      (p4Q2PZ37BBC_psi_continuous.continuousAt.tendsto.comp (hI.continuousAt.tendsto.comp hg))
  have hbound (n : ℕ) : (∫ U, Psi (g n U) ∂mu) ≤ c n := by
    have h := p4Q2PZ37BAW_initial_decay beta S hS hb A (v n) (hv n) (t : ℝ) t.coe_nonneg
    have he := p4Q2PZ37BBC_entropy_congr mu _ _ (hgae n)
    rw [← he] at h
    rw [p4Q2PZ37BBC_entropy_corrected mu (fun U => g n U)
      (L1.integrable_coeFn (g n)) (hgi n)] at h
    change (∫ U, Psi (g n U) ∂mu) - Psi (∫ U, g n U ∂mu) ≤
      k * Ent mu (fun U => v n U) at h
    dsimp [c]
    linarith only [h]
  obtain ⟨hzi,hzbound⟩ := p4Q2PZ37BBC_psi_fatou_bound mu g z hz0 hg hg0 hgi c C hc hbound
  have hm : (∫ U, z U ∂mu) = ∫ U, u U ∂mu :=
    p4Q2PZ37BAZ_semigroupL1_mass beta S A t u
  refine ⟨hzi,?_⟩
  change Ent mu (fun U => z U) ≤ k * Ent mu (fun U => u U)
  rw [p4Q2PZ37BBC_entropy_corrected mu (fun U => z U) (L1.integrable_coeFn z) hzi]
  change (∫ U, Psi (z U) ∂mu) ≤ k * Ent mu (fun U => u U) + Psi (∫ U, z U ∂mu) at hzbound
  -- The target inequality retains the input entropy; the mass correction is
  -- explicitly conserved by BAZ (hm), including for unnormalized input.
  rw [hm] at hzbound ⊢
  linarith only [hzbound]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_psi_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_psi_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_psi_clip_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_clip_pointwise
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_entropy_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_entropy_corrected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_psi_L2_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_truncation_approximation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_psi_fatou_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBC_initial_decay
