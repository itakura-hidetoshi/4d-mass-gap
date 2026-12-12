import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonHeatBathEntropyDifferentiationV5_PZ37BAC
import Mathlib.Tactic

/-! Genuine Wilson L2 local entropy dissipation.
Actual stationary refresh pair measures identify fixed points of the genuine
orthogonal refresh, including their admissible logarithms. The BAC tangent
estimate then gives both inequalities for the actual entropy drop.
The local L2 entropy density uses the same refresh on phi(u); its integral
agrees with that drop, and the continuous core agrees with AZY.
No approximate tensorization, MLSI or physical continuum gap is asserted. -/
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
local notation "PairCfg" => (Cfg × Cfg)
local notation "Single" => p4Q2PZ37AYY_single
local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "RL2" => p4Q2PZ37AZS_refreshL2
local notation "Pair" => p4Q2PZ37AZQ_refreshPair
local notation "Diff" => p4Q2PZ37AZQ_difference
local notation "One" => p4Q2PZ37AZT_oneL2
local notation "Mean" => p4Q2PZ37BAB_mean
local notation "NN" => p4Q2PZ37BAA_nonnegative
local notation "Box" => p4Q2PZ37BAC_box
local notation "Log" => p4Q2PZ37BAC_logL2
local notation "Pot" => p4Q2PZ37BAC_potential
local notation "Phi" => p4Q2PZ37AZY_phi
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Diss" => p4Q2PZ37BAC_dissipation
local notation "Gen" => p4Q2PZ37AZU_generator
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance badProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem p4Q2PZ37BAD_refresh_box (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (a b : ℝ) (u : H (Single beta S A))
    (hu : u ∈ Box (Single beta S A) a b) :
    RL2 beta D S hDS A u ∈ Box (Single beta S A) a b := by
  let mu := Single beta S A
  let P := RL2 beta D S hDS A
  have hl : NN mu (u-a • One beta S A) := by
    filter_upwards [Lp.coeFn_sub u (a • One beta S A),Lp.coeFn_smul a (One beta S A),
      p4Q2PZ37BAB_one_ae beta S A,hu.1] with U h1 h2 h3 h4
    change (u-a • One beta S A) U = u U-(a • One beta S A) U at h1
    change (a • One beta S A) U = a*One beta S A U at h2
    rw [h1,h2,h3,mul_one]
    exact sub_nonneg.mpr h4
  have hh : NN mu (b • One beta S A-u) := by
    filter_upwards [Lp.coeFn_sub (b • One beta S A) u,Lp.coeFn_smul b (One beta S A),
      p4Q2PZ37BAB_one_ae beta S A,hu.2] with U h1 h2 h3 h4
    change (b • One beta S A-u) U = (b • One beta S A) U-u U at h1
    change (b • One beta S A) U = b*One beta S A U at h2
    rw [h1,h2,h3,mul_one]
    exact sub_nonneg.mpr h4
  have hl' := p4Q2PZ37BAA_refresh_nonnegative beta D S hDS A _ hl
  have hh' := p4Q2PZ37BAA_refresh_nonnegative beta D S hDS A _ hh
  rw [map_sub,map_smul,p4Q2PZ37AZT_refresh_one] at hl' hh'
  change NN mu (P u-a • One beta S A) at hl'
  change NN mu (b • One beta S A-P u) at hh'
  change (∀ᵐ U ∂mu, a ≤ P u U) ∧ (∀ᵐ U ∂mu, P u U ≤ b)
  constructor
  · filter_upwards [Lp.coeFn_sub (P u) (a • One beta S A),
      Lp.coeFn_smul a (One beta S A),p4Q2PZ37BAB_one_ae beta S A,hl'] with U h1 h2 h3 h4
    change 0 ≤ (P u-a • One beta S A) U at h4
    change (P u-a • One beta S A) U = P u U-(a • One beta S A) U at h1
    change (a • One beta S A) U = a*One beta S A U at h2
    rw [h1,h2,h3,mul_one] at h4
    exact sub_nonneg.mp h4
  · filter_upwards [Lp.coeFn_sub (b • One beta S A) (P u),
      Lp.coeFn_smul b (One beta S A),p4Q2PZ37BAB_one_ae beta S A,hh'] with U h1 h2 h3 h4
    change 0 ≤ (b • One beta S A-P u) U at h4
    change (b • One beta S A-P u) U = (b • One beta S A) U-P u U at h1
    change (b • One beta S A) U = b*One beta S A U at h2
    rw [h1,h2,h3,mul_one] at h4
    exact sub_nonneg.mp h4

theorem p4Q2PZ37BAD_fixed_pair_ae (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (v : H (Single beta S A))
    (hv : RL2 beta D S hDS A v = v) :
    ∀ᵐ z ∂Pair beta D S A, v z.1 = v z.2 := by
  let mu := Single beta S A
  let rho := Pair beta D S A
  let h1 := p4Q2PZ37AZQ_pair_fst beta D S A
  let h2 := p4Q2PZ37AZQ_pair_snd beta D S hDS A
  have he := p4Q2PZ37AZT_refresh_energy_residual beta D S hDS A v
  change ‖Diff mu rho h1 h2 v‖^2/2 = ‖v-RL2 beta D S hDS A v‖^2 at he
  rw [hv,sub_self,norm_zero] at he
  have hs : ‖Diff mu rho h1 h2 v‖^2 = 0 := by linarith
  have hd : Diff mu rho h1 h2 v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  have hz := p4Q2PZ37AZQ_difference_ae mu rho h1 h2 v
  rw [hd] at hz
  filter_upwards [hz,Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := rho)] with z hza hzb
  exact sub_eq_zero.mp (hza.symm.trans hzb)

theorem p4Q2PZ37BAD_pair_ae_fixed (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (v : H (Single beta S A))
    (hv : ∀ᵐ z ∂Pair beta D S A, v z.1 = v z.2) :
    RL2 beta D S hDS A v = v := by
  let mu := Single beta S A
  let rho := Pair beta D S A
  let h1 := p4Q2PZ37AZQ_pair_fst beta D S A
  let h2 := p4Q2PZ37AZQ_pair_snd beta D S hDS A
  have hd : Diff mu rho h1 h2 v = 0 := by
    apply Lp.ext
    filter_upwards [p4Q2PZ37AZQ_difference_ae mu rho h1 h2 v,hv,
      Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := rho)] with z hz he hzero
    rw [hz,he,sub_self]
    exact hzero.symm
  have he := p4Q2PZ37AZT_refresh_energy_residual beta D S hDS A v
  change ‖Diff mu rho h1 h2 v‖^2/2 = ‖v-RL2 beta D S hDS A v‖^2 at he
  rw [hd,norm_zero] at he
  have hs : ‖v-RL2 beta D S hDS A v‖^2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))).symm

theorem p4Q2PZ37BAD_fixed_comp (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (v w : H (Single beta S A))
    (hv : RL2 beta D S hDS A v = v) (F : ℝ → ℝ)
    (hw : ∀ᵐ U ∂Single beta S A, w U = F (v U)) :
    RL2 beta D S hDS A w = w := by
  apply p4Q2PZ37BAD_pair_ae_fixed beta D S hDS A w
  have h1 := (p4Q2PZ37AZQ_pair_fst beta D S A).quasiMeasurePreserving.ae_eq hw
  have h2 := (p4Q2PZ37AZQ_pair_snd beta D S hDS A).quasiMeasurePreserving.ae_eq hw
  filter_upwards [p4Q2PZ37BAD_fixed_pair_ae beta D S hDS A v hv,h1,h2] with z hz ha hb
  change w z.1 = F (v z.1) at ha
  change w z.2 = F (v z.2) at hb
  rw [ha,hb,hz]

theorem p4Q2PZ37BAD_refresh_log_fixed (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : H (Single beta S A))
    (h : MemLp (fun U => Real.log (RL2 beta D S hDS A u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    RL2 beta D S hDS A (Log (Single beta S A) (RL2 beta D S hDS A u) h) =
      Log (Single beta S A) (RL2 beta D S hDS A u) h :=
  p4Q2PZ37BAD_fixed_comp beta D S hDS A _ _
    (p4Q2PZ37AZT_refresh_idempotent_apply beta D S hDS A u) Real.log
    (p4Q2PZ37BAC_log_ae (Single beta S A) (RL2 beta D S hDS A u) h)

theorem p4Q2PZ37BAD_refresh_mean (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : H (Single beta S A)) :
    Mean beta S A (RL2 beta D S hDS A u) = Mean beta S A u :=
  p4Q2PZ37AZT_refresh_mean_pairing beta D S hDS A u

def p4Q2PZ37BAD_drop (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : H (Single beta S A)) : ℝ :=
  Ent (Single beta S A) (fun U => u U) -
    Ent (Single beta S A) (fun U => RL2 beta D S hDS A u U)
local notation "Drop" => p4Q2PZ37BAD_drop

theorem p4Q2PZ37BAD_drop_potential (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : H (Single beta S A)) :
    Drop beta D S hDS A u =
      Pot (Single beta S A) u-Pot (Single beta S A) (RL2 beta D S hDS A u) := by
  have hm : (∫ U, RL2 beta D S hDS A u U ∂Single beta S A) =
      ∫ U, u U ∂Single beta S A := by
    rw [← p4Q2PZ37BAB_mean_integral beta S A (RL2 beta D S hDS A u),
      ← p4Q2PZ37BAB_mean_integral beta S A u,p4Q2PZ37BAD_refresh_mean]
  unfold p4Q2PZ37BAD_drop p4Q2PZ37AZY_entropy p4Q2PZ37BAC_potential
  rw [hm]
  ring

def p4Q2PZ37BAD_blockDissipation (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : H (Single beta S A)) : ℝ :=
  ∫ U, (u U-RL2 beta D S hDS A u U)*Real.log (u U) ∂Single beta S A
local notation "BD" => p4Q2PZ37BAD_blockDissipation

theorem p4Q2PZ37BAD_blockDissipation_pairing (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : H (Single beta S A))
    (h : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    Integrable (fun U => (u U-RL2 beta D S hDS A u U)*Real.log (u U)) (Single beta S A) ∧
    ⟪Log (Single beta S A) u h,u-RL2 beta D S hDS A u⟫_ℝ = BD beta D S hDS A u := by
  let mu := Single beta S A
  let v := RL2 beta D S hDS A u
  have hp := p4Q2PZ37BAC_log_pairing mu u (u-v) h
  have he : (fun U => (u-v) U*Real.log (u U)) =ᵐ[mu]
      (fun U => (u U-v U)*Real.log (u U)) := by
    filter_upwards [p4Q2PZ37BAC_sub_ae mu v u] with U hU
    rw [hU]
  exact ⟨hp.1.congr he,hp.2.trans (integral_congr_ae he)⟩

theorem p4Q2PZ37BAD_block_comparison (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (a b : ℝ) (ha : 0 < a)
    (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    0 ≤ Drop beta D S hDS A u ∧
      Drop beta D S hDS A u ≤ BD beta D S hDS A u := by
  let mu := Single beta S A
  let v := RL2 beta D S hDS A u
  have hv : v ∈ Box mu a b := p4Q2PZ37BAD_refresh_box beta D S hDS A a b u hu
  let hl := p4Q2PZ37BAC_log_memLp mu a b ha u hu
  let hlv := p4Q2PZ37BAC_log_memLp mu a b ha v hv
  have hf : RL2 beta D S hDS A (Log mu v hlv) = Log mu v hlv :=
    p4Q2PZ37BAD_refresh_log_fixed beta D S hDS A u hlv
  have ho : ⟪Log mu v hlv,u-v⟫_ℝ = 0 := by
    calc
      _ = ⟪RL2 beta D S hDS A (Log mu v hlv),u-v⟫_ℝ := by rw [hf]
      _ = 0 := p4Q2PZ37AZT_refresh_orthogonal_residual beta D S hDS A (Log mu v hlv) u
  have hm : ⟪One beta S A,v⟫_ℝ = ⟪One beta S A,u⟫_ℝ :=
    p4Q2PZ37AZT_refresh_mean_pairing beta D S hDS A u
  have hm1 : ⟪One beta S A,u-v⟫_ℝ = 0 := by rw [inner_sub_right,hm,sub_self]
  have hm2 : ⟪One beta S A,v-u⟫_ℝ = 0 := by rw [inner_sub_right,hm,sub_self]
  have hlo := (p4Q2PZ37BAC_potential_remainder beta S A a b ha v u hv hu hlv).1
  rw [inner_add_left,hm1,ho,zero_add,sub_zero] at hlo
  have hhi := (p4Q2PZ37BAC_potential_remainder beta S A a b ha u v hu hv hl).1
  have hn : ⟪Log mu u hl,v-u⟫_ℝ = -⟪Log mu u hl,u-v⟫_ℝ := by
    rw [← neg_sub u v,inner_neg_right]
  rw [inner_add_left,hm2,zero_add,hn] at hhi
  have hp := (p4Q2PZ37BAD_blockDissipation_pairing beta D S hDS A u hl).2
  change ⟪Log mu u hl,u-v⟫_ℝ = BD beta D S hDS A u at hp
  rw [hp] at hhi
  rw [p4Q2PZ37BAD_drop_potential]
  exact ⟨hlo,by linarith⟩

theorem p4Q2PZ37BAD_phi_memLp (mu : Measure Cfg) [IsFiniteMeasure mu]
    (a b : ℝ) (ha : 0 < a) (u : H mu) (hu : u ∈ Box mu a b) :
    MemLp (fun U => Phi (u U)) (2 : ℝ≥0∞) mu := by
  let C := max |Real.log a| |Real.log b|
  have hm : AEStronglyMeasurable (fun U => Phi (u U)) mu :=
    Real.continuous_mul_log.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  apply memLp_of_bounded (a := -(b*C)) (b := b*C) _ hm
  filter_upwards [hu.1,hu.2] with U h1 h2
  have hp : 0 < u U := ha.trans_le h1
  have hlog : |Real.log (u U)| ≤ C :=
    abs_le_max_abs_abs (Real.log_le_log ha h1) (Real.log_le_log hp h2)
  have hc : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  have hbound : |Phi (u U)| ≤ b*C := by
    unfold p4Q2PZ37AZY_phi
    rw [abs_mul,abs_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left hlog hp.le).trans (mul_le_mul_of_nonneg_right h2 hc)
  exact abs_le.mp hbound

def p4Q2PZ37BAD_phiL2 (mu : Measure Cfg) (u : H mu)
    (h : MemLp (fun U => Phi (u U)) (2 : ℝ≥0∞) mu) : H mu :=
  h.toLp (fun U => Phi (u U))
local notation "PhiL2" => p4Q2PZ37BAD_phiL2

theorem p4Q2PZ37BAD_phi_mean (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A))
    (h : MemLp (fun U => Phi (u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    Mean beta S A (PhiL2 (Single beta S A) u h) = Pot (Single beta S A) u := by
  rw [p4Q2PZ37BAB_mean_integral]
  exact integral_congr_ae h.coeFn_toLp

def p4Q2PZ37BAD_localEntropy (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : H (Single beta S A))
    (h : MemLp (fun U => Phi (u U)) (2 : ℝ≥0∞) (Single beta S A))
    (h' : MemLp (fun U => Phi (RL2 beta D S hDS A u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    H (Single beta S A) :=
  RL2 beta D S hDS A (PhiL2 (Single beta S A) u h) -
    PhiL2 (Single beta S A) (RL2 beta D S hDS A u) h'

theorem p4Q2PZ37BAD_localEntropy_integral (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : H (Single beta S A))
    (h : MemLp (fun U => Phi (u U)) (2 : ℝ≥0∞) (Single beta S A))
    (h' : MemLp (fun U => Phi (RL2 beta D S hDS A u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    (∫ U, p4Q2PZ37BAD_localEntropy beta D S hDS A u h h' U ∂Single beta S A) =
      Drop beta D S hDS A u := by
  rw [← p4Q2PZ37BAB_mean_integral,p4Q2PZ37BAD_drop_potential]
  unfold p4Q2PZ37BAD_localEntropy p4Q2PZ37BAB_mean
  rw [inner_sub_right,p4Q2PZ37AZT_refresh_mean_pairing]
  change Mean beta S A (PhiL2 (Single beta S A) u h) -
    Mean beta S A (PhiL2 (Single beta S A) (RL2 beta D S hDS A u) h') = _
  rw [p4Q2PZ37BAD_phi_mean,p4Q2PZ37BAD_phi_mean]

theorem p4Q2PZ37BAD_entropy_toLp (mu : Measure Cfg) [IsFiniteMeasure mu]
    (f : C(Cfg,ℝ)) :
    Ent mu (fun U => ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f U) = Ent mu f := by
  have he := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) f
  have hp : (fun U => Phi (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f U)) =ᵐ[mu]
      (fun U => Phi (f U)) := by
    filter_upwards [he] with U hU
    rw [hU]
  unfold p4Q2PZ37AZY_entropy
  rw [integral_congr_ae hp,integral_congr_ae he]

theorem p4Q2PZ37BAD_drop_continuous (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f : C(Cfg,ℝ)) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ f U) :
    Drop beta D S hDS A (ContinuousMap.toLp (2 : ℝ≥0∞) (Single beta S A) ℝ f) =
      ∫ U, p4Q2PZ37AZY_blockEntropy beta D f U ∂Single beta S A := by
  unfold p4Q2PZ37BAD_drop
  rw [p4Q2PZ37AZS_refresh_toLp,p4Q2PZ37BAD_entropy_toLp,p4Q2PZ37BAD_entropy_toLp]
  exact p4Q2PZ37AZY_entropy_drop beta D S hDS A f f.continuous a ha hlo

theorem p4Q2PZ37BAD_dissipation_sum (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A))
    (h : MemLp (fun U => Real.log (u U)) (2 : ℝ≥0∞) (Single beta S A)) :
    Diss beta S A u =
      ∑ e : S, BD beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A u := by
  have hp := (p4Q2PZ37BAC_log_pairing (Single beta S A) u (Gen beta S A u) h).2
  unfold p4Q2PZ37BAC_dissipation
  rw [← hp,← inner_neg_right,p4Q2PZ37AZU_generator_apply,← Finset.sum_neg_distrib]
  simp only [neg_sub,inner_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact (p4Q2PZ37BAD_blockDissipation_pairing beta {(e : IE)} S
    (Finset.singleton_subset_iff.mpr e.property) A u h).2

theorem p4Q2PZ37BAD_dissipation_ge_localEntropy (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    0 ≤ (∑ e : S, Drop beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A u) ∧
    (∑ e : S, Drop beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A u) ≤
      Diss beta S A u := by
  have h := p4Q2PZ37BAC_log_memLp (Single beta S A) a b ha u hu
  rw [p4Q2PZ37BAD_dissipation_sum beta S A u h]
  constructor
  · exact Finset.sum_nonneg (fun e _ =>
      (p4Q2PZ37BAD_block_comparison beta {(e : IE)} S
        (Finset.singleton_subset_iff.mpr e.property) A a b ha u hu).1)
  · exact Finset.sum_le_sum (fun e _ =>
      (p4Q2PZ37BAD_block_comparison beta {(e : IE)} S
        (Finset.singleton_subset_iff.mpr e.property) A a b ha u hu).2)

theorem p4Q2PZ37BAD_dissipation_nonneg (beta : ℝ) (S : Finset IE) (A : Cfg)
    (a b : ℝ) (ha : 0 < a) (u : H (Single beta S A)) (hu : u ∈ Box (Single beta S A) a b) :
    0 ≤ Diss beta S A u :=
  (p4Q2PZ37BAD_dissipation_ge_localEntropy beta S A a b ha u hu).1.trans
    (p4Q2PZ37BAD_dissipation_ge_localEntropy beta S A a b ha u hu).2

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_refresh_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_fixed_pair_ae
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_pair_ae_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_fixed_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_refresh_log_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_refresh_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_drop_potential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_blockDissipation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_blockDissipation_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_block_comparison
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_phi_memLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_phiL2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_phi_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_localEntropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_localEntropy_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_entropy_toLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_drop_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_dissipation_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_dissipation_ge_localEntropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAD_dissipation_nonneg
