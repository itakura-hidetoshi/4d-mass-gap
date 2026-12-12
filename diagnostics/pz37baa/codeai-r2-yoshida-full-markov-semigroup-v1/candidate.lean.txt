import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonFixedExteriorEntropyMixingCoefficientsV5_PZ37AZZ
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic

/-! Genuine full Gibbs L2 Wilson heat-bath semigroup.
The positive cone is the actual a.e. nonnegative cone of Lp.
AZS continuous refresh agreement and density extend positivity to all L2.
The AZU generator is the sum of positive refresh operators minus the
volume cardinal times identity. The positive exponential series yields
Markov positivity, constants and mass are preserved, and the AZW centered
semigroup is intertwined by the genuine centered inclusion.
No entropy derivative, approximate tensorization, MLSI or physical gap
is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section Exponential
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
theorem p4Q2PZ37BAA_power_intertwine (B : E →L[ℝ] E) (C : F →L[ℝ] F)
    (J : E →L[ℝ] F) (h : ∀ u : E, J (B u) = C (J u)) (n : ℕ) (u : E) :
    J ((B^n) u) = (C^n) (J u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ',ContinuousLinearMap.mul_apply,h,ih]

theorem p4Q2PZ37BAA_exp_intertwine (B : E →L[ℝ] E) (C : F →L[ℝ] F)
    (J : E →L[ℝ] F) (h : ∀ u : E, J (B u) = C (J u)) (u : E) :
    J (NormedSpace.exp B u) = NormedSpace.exp C (J u) := by
  have hB := (ContinuousLinearMap.apply ℝ E u).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have hC := (ContinuousLinearMap.apply ℝ F (J u)).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) C)
  have hJ := J.hasSum hB
  have hJ' : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((C^n) (J u)))
      (J (NormedSpace.exp B u)) := by
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,map_smul,
      p4Q2PZ37BAA_power_intertwine B C J h] using hJ
  have hC' : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((C^n) (J u)))
      (NormedSpace.exp C (J u)) := by
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply] using hC
  exact hJ'.unique hC'

omit [CompleteSpace F] in
theorem p4Q2PZ37BAA_exp_fixed (B : E →L[ℝ] E) (u : E) (hu : B u = 0) :
    NormedSpace.exp B u = u := by
  have h := (ContinuousLinearMap.apply ℝ E u).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((B^n) u))
      (NormedSpace.exp B u) := by
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply] using h
  calc
    _ = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • ((B^n) u) := hs.tsum_eq.symm
    _ = ((Nat.factorial 0 : ℝ)⁻¹) • ((B^0) u) := by
      apply tsum_eq_single 0
      intro n hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [pow_succ,ContinuousLinearMap.mul_apply,hu]
    _ = u := by simp

omit [CompleteSpace E] [CompleteSpace F] in
theorem p4Q2PZ37BAA_exp_scalar (c : ℝ) :
    NormedSpace.exp (c • (1 : E →L[ℝ] E)) = Real.exp c • (1 : E →L[ℝ] E) := by
  simpa only [Algebra.algebraMap_eq_smul_one,← Real.exp_eq_exp_ℝ] using
    (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := E →L[ℝ] E) c).symm

end Exponential

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local notation "H" => (fun μ : Measure Cfg => Lp ℝ (2 : ℝ≥0∞) μ)
local notation "RL2" => p4Q2PZ37AZS_refreshL2
local notation "RMap" => p4Q2PZ37AZS_refreshMap
local notation "One" => p4Q2PZ37AZT_oneL2
local notation "Gen" => p4Q2PZ37AZU_generator
local notation "Centered" => p4Q2PZ37AZU_centered
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance baaProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance baaCenteredComplete (beta : ℝ) (S : Finset IE) (A : Cfg) :
    CompleteSpace (Centered beta S A) := p4Q2PZ37AZV_centered_complete beta S A

def p4Q2PZ37BAA_nonnegative (mu : Measure Cfg) (u : H mu) : Prop :=
  ∀ᵐ U ∂mu, 0 ≤ u U
local notation "NN" => p4Q2PZ37BAA_nonnegative

theorem p4Q2PZ37BAA_nonnegative_iff_posPart (mu : Measure Cfg) (u : H mu) :
    NN mu u ↔ Lp.posPart u = u := by
  constructor
  · intro hu
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart u,hu] with U hp h
    exact hp.trans (max_eq_left h)
  · intro hu
    filter_upwards [Lp.coeFn_posPart u] with U hp
    rw [hu] at hp
    exact (le_max_right (u U) 0).trans_eq hp.symm

theorem p4Q2PZ37BAA_posPart_nonnegative (mu : Measure Cfg) (u : H mu) :
    NN mu (Lp.posPart u) := by
  filter_upwards [Lp.coeFn_posPart u] with U hp
  rw [hp]
  exact le_max_right _ _

theorem p4Q2PZ37BAA_nonnegative_closed (mu : Measure Cfg) :
    IsClosed {u : H mu | NN mu u} := by
  have he : {u : H mu | NN mu u} = {u : H mu | Lp.posPart u = u} := by
    ext u
    exact p4Q2PZ37BAA_nonnegative_iff_posPart mu u
  rw [he]
  exact isClosed_eq Lp.continuous_posPart continuous_id

theorem p4Q2PZ37BAA_nonnegative_zero (mu : Measure Cfg) : NN mu 0 := by
  filter_upwards [Lp.coeFn_zero (E := ℝ) (p := (2 : ℝ≥0∞)) (μ := mu)] with U h
  rw [h]
  exact le_rfl

theorem p4Q2PZ37BAA_nonnegative_add (mu : Measure Cfg) (u v : H mu)
    (hu : NN mu u) (hv : NN mu v) : NN mu (u+v) := by
  filter_upwards [Lp.coeFn_add u v,hu,hv] with U h h1 h2
  rw [h]
  exact add_nonneg h1 h2

theorem p4Q2PZ37BAA_nonnegative_smul (mu : Measure Cfg) (u : H mu)
    (c : ℝ) (hc : 0 ≤ c) (hu : NN mu u) : NN mu (c • u) := by
  filter_upwards [Lp.coeFn_smul c u,hu] with U h h1
  rw [h]
  exact mul_nonneg hc h1

theorem p4Q2PZ37BAA_nonnegative_sum (mu : Measure Cfg) {ι : Type*}
    (s : Finset ι) (u : ι → H mu) (hu : ∀ i ∈ s, NN mu (u i)) :
    NN mu (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact p4Q2PZ37BAA_nonnegative_zero mu
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact p4Q2PZ37BAA_nonnegative_add mu _ _ (hu i (Finset.mem_insert_self i s))
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

theorem p4Q2PZ37BAA_posPart_toLp (mu : Measure Cfg) [IsFiniteMeasure mu]
    (f : C(Cfg,ℝ)) :
    Lp.posPart (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f) =
      ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ
        (⟨fun U => max (f U) 0,f.continuous.max continuous_const⟩ : C(Cfg,ℝ)) := by
  let g : C(Cfg,ℝ) := ⟨fun U => max (f U) 0,f.continuous.max continuous_const⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ f),
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) f,
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ) g] with U h1 h2 h3
  rw [h1,h2,h3]
  rfl

theorem p4Q2PZ37BAA_refresh_nonnegative (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (u : H (Single beta S A))
    (hu : NN (Single beta S A) u) : NN (Single beta S A) (RL2 beta D S hDS A u) := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  let T := RL2 beta D S hDS A
  let J := (ContinuousMap.toLp (2 : ℝ≥0∞) mu ℝ : C(Cfg,ℝ) →L[ℝ] H mu)
  have hd : DenseRange J :=
    ContinuousMap.toLp_denseRange (p := (2 : ℝ≥0∞)) (E := ℝ) (μ := mu) (𝕜 := ℝ) (by norm_num)
  have hc : IsClosed {v : H mu | Lp.posPart (T (Lp.posPart v)) = T (Lp.posPart v)} :=
    isClosed_eq (Lp.continuous_posPart.comp (T.continuous.comp Lp.continuous_posPart))
      (T.continuous.comp Lp.continuous_posPart)
  have hs : Set.range J ⊆ {v : H mu | Lp.posPart (T (Lp.posPart v)) = T (Lp.posPart v)} := by
    rintro v ⟨f,rfl⟩
    let g : C(Cfg,ℝ) := ⟨fun U => max (f U) 0,f.continuous.max continuous_const⟩
    have hp : Lp.posPart (J f) = J g := p4Q2PZ37BAA_posPart_toLp mu f
    change Lp.posPart (T (Lp.posPart (J f))) = T (Lp.posPart (J f))
    rw [hp]
    have hT : T (J g) = J (RMap beta D g) :=
      p4Q2PZ37AZS_refresh_toLp beta D S hDS A g
    rw [hT]
    apply (p4Q2PZ37BAA_nonnegative_iff_posPart mu _).mp
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := mu) (𝕜 := ℝ)
      (RMap beta D g)] with U hU
    change 0 ≤ J (RMap beta D g) U
    rw [hU]
    change 0 ≤ ∫ V, max (f V) 0 ∂Single beta D U
    exact integral_nonneg (fun V => le_max_right _ _)
  have ht := closure_minimal hs hc
  rw [hd.closure_eq] at ht
  have hh : Lp.posPart (T (Lp.posPart u)) = T (Lp.posPart u) := ht (Set.mem_univ u)
  rw [(p4Q2PZ37BAA_nonnegative_iff_posPart mu u).mp hu] at hh
  exact (p4Q2PZ37BAA_nonnegative_iff_posPart mu _).mpr hh

theorem p4Q2PZ37BAA_positive_power (mu : Measure Cfg) (B : H mu →L[ℝ] H mu)
    (hB : ∀ u : H mu, NN mu u → NN mu (B u)) (u : H mu) (hu : NN mu u)
    (n : ℕ) : NN mu ((B^n) u) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact hB _ ih

theorem p4Q2PZ37BAA_positive_exp (mu : Measure Cfg) (B : H mu →L[ℝ] H mu)
    (hB : ∀ u : H mu, NN mu u → NN mu (B u)) (u : H mu) (hu : NN mu u) :
    NN mu (NormedSpace.exp B u) := by
  have h := (ContinuousLinearMap.apply ℝ (H mu) u).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B)
  have hs : HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((B^n) u))
      (NormedSpace.exp B u) := by
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply] using h
  exact (p4Q2PZ37BAA_nonnegative_closed mu).mem_of_tendsto hs
    (Eventually.of_forall (fun s : Finset ℕ =>
      p4Q2PZ37BAA_nonnegative_sum mu s _ (fun n _ =>
        p4Q2PZ37BAA_nonnegative_smul mu _ _ (by positivity)
          (p4Q2PZ37BAA_positive_power mu B hB u hu n))))

def p4Q2PZ37BAA_refreshSum (beta : ℝ) (S : Finset IE) (A : Cfg) :
    H (Single beta S A) →L[ℝ] H (Single beta S A) :=
  ∑ e : S, RL2 beta {(e : IE)} S (Finset.singleton_subset_iff.mpr e.property) A
local notation "RS" => p4Q2PZ37BAA_refreshSum

theorem p4Q2PZ37BAA_refreshSum_nonnegative (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) (hu : NN (Single beta S A) u) :
    NN (Single beta S A) (RS beta S A u) := by
  simp only [p4Q2PZ37BAA_refreshSum,ContinuousLinearMap.sum_apply]
  exact p4Q2PZ37BAA_nonnegative_sum _ _ _ (fun e _ =>
    p4Q2PZ37BAA_refresh_nonnegative beta {(e : IE)} S
      (Finset.singleton_subset_iff.mpr e.property) A u hu)

theorem p4Q2PZ37BAA_generator_split (beta : ℝ) (S : Finset IE) (A : Cfg) :
    Gen beta S A = RS beta S A - (S.card : ℝ) • 1 := by
  unfold p4Q2PZ37AZU_generator p4Q2PZ37BAA_refreshSum
  rw [Finset.sum_sub_distrib]
  congr 1
  change (∑ _e : S, (1 : H (Single beta S A) →L[ℝ] H (Single beta S A))) =
    (S.card : ℝ) • 1
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,Nat.cast_smul_eq_nsmul ℝ]

def p4Q2PZ37BAA_semigroup (beta : ℝ) (S : Finset IE) (A : Cfg) (t : ℝ) :
    H (Single beta S A) →L[ℝ] H (Single beta S A) :=
  NormedSpace.exp (t • Gen beta S A)
local notation "T" => p4Q2PZ37BAA_semigroup

theorem p4Q2PZ37BAA_semigroup_zero (beta : ℝ) (S : Finset IE) (A : Cfg) :
    T beta S A 0 = 1 := by
  simp [p4Q2PZ37BAA_semigroup,NormedSpace.exp_zero]

theorem p4Q2PZ37BAA_semigroup_add (beta : ℝ) (S : Finset IE) (A : Cfg) (s t : ℝ) :
    T beta S A (s+t) = T beta S A s * T beta S A t := by
  simpa only [p4Q2PZ37BAA_semigroup,p4Q2PZ37AZW_flow,neg_neg] using
    p4Q2PZ37AZW_flow_add (-Gen beta S A) s t

theorem p4Q2PZ37BAA_semigroup_derivative (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : H (Single beta S A)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => T beta S A s u) (Gen beta S A (T beta S A t u)) t := by
  simpa only [p4Q2PZ37BAA_semigroup,p4Q2PZ37AZW_flow,neg_neg,ContinuousLinearMap.neg_apply] using
    p4Q2PZ37AZW_flow_derivative (-Gen beta S A) u t

theorem p4Q2PZ37BAA_semigroup_shift (beta : ℝ) (S : Finset IE) (A : Cfg) (t : ℝ) :
    T beta S A t = Real.exp (-(t*(S.card : ℝ))) • NormedSpace.exp (t • RS beta S A) := by
  let B := t • RS beta S A
  let c : ℝ := -(t*(S.card : ℝ))
  have h : t • Gen beta S A = c • (1 : H (Single beta S A) →L[ℝ] H (Single beta S A)) + B := by
    rw [p4Q2PZ37BAA_generator_split,smul_sub,smul_smul]
    dsimp [c,B]
    rw [neg_smul,sub_eq_add_neg,add_comm]
  have hc : Commute (c • (1 : H (Single beta S A) →L[ℝ] H (Single beta S A))) B :=
    (Commute.one_left B).smul_left c
  have he : NormedSpace.exp (c • (1 : H (Single beta S A) →L[ℝ] H (Single beta S A)) + B) =
      NormedSpace.exp (c • (1 : H (Single beta S A) →L[ℝ] H (Single beta S A))) *
        NormedSpace.exp B := by
    refine NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc ?_ ?_
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (H (Single beta S A) →L[ℝ] H (Single beta S A))]
      exact edist_lt_top _ _
    · rw [NormedSpace.expSeries_radius_eq_top ℝ (H (Single beta S A) →L[ℝ] H (Single beta S A))]
      exact edist_lt_top _ _
  unfold p4Q2PZ37BAA_semigroup
  rw [h,he,p4Q2PZ37BAA_exp_scalar,smul_mul_assoc,one_mul]

theorem p4Q2PZ37BAA_semigroup_nonnegative (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (ht : 0 ≤ t) (u : H (Single beta S A)) (hu : NN (Single beta S A) u) :
    NN (Single beta S A) (T beta S A t u) := by
  rw [p4Q2PZ37BAA_semigroup_shift,ContinuousLinearMap.smul_apply]
  apply p4Q2PZ37BAA_nonnegative_smul _ _ _ (Real.exp_pos _).le
  apply p4Q2PZ37BAA_positive_exp _ _ _ u hu
  intro v hv
  rw [ContinuousLinearMap.smul_apply]
  exact p4Q2PZ37BAA_nonnegative_smul _ _ t ht
    (p4Q2PZ37BAA_refreshSum_nonnegative beta S A v hv)

theorem p4Q2PZ37BAA_semigroup_one (beta : ℝ) (S : Finset IE) (A : Cfg) (t : ℝ) :
    T beta S A t (One beta S A) = One beta S A := by
  unfold p4Q2PZ37BAA_semigroup
  apply p4Q2PZ37BAA_exp_fixed
  rw [ContinuousLinearMap.smul_apply,p4Q2PZ37AZU_generator_one,smul_zero]

theorem p4Q2PZ37BAA_semigroup_mass (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (u : H (Single beta S A)) :
    ⟪One beta S A,T beta S A t u⟫_ℝ = ⟪One beta S A,u⟫_ℝ := by
  let J := innerSL ℝ (One beta S A)
  have h : ∀ v : H (Single beta S A),
      J ((t • Gen beta S A) v) = (0 : ℝ →L[ℝ] ℝ) (J v) := by
    intro v
    change ⟪One beta S A,t • Gen beta S A v⟫_ℝ = 0
    rw [inner_smul_right,p4Q2PZ37AZU_generator_mean_zero,mul_zero]
  have hh := p4Q2PZ37BAA_exp_intertwine (t • Gen beta S A) (0 : ℝ →L[ℝ] ℝ) J h u
  simpa only [NormedSpace.exp_zero,ContinuousLinearMap.one_apply,J,p4Q2PZ37BAA_semigroup] using hh

theorem p4Q2PZ37BAA_semigroup_lower (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t a : ℝ) (ht : 0 ≤ t) (u : H (Single beta S A))
    (hu : NN (Single beta S A) (u-a • One beta S A)) :
    NN (Single beta S A) (T beta S A t u-a • One beta S A) := by
  have h := p4Q2PZ37BAA_semigroup_nonnegative beta S A t ht _ hu
  rw [map_sub,map_smul,p4Q2PZ37BAA_semigroup_one] at h
  exact h

theorem p4Q2PZ37BAA_semigroup_upper (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t b : ℝ) (ht : 0 ≤ t) (u : H (Single beta S A))
    (hu : NN (Single beta S A) (b • One beta S A-u)) :
    NN (Single beta S A) (b • One beta S A-T beta S A t u) := by
  have h := p4Q2PZ37BAA_semigroup_nonnegative beta S A t ht _ hu
  rw [map_sub,map_smul,p4Q2PZ37BAA_semigroup_one] at h
  exact h

theorem p4Q2PZ37BAA_semigroup_centered (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (u : Centered beta S A) :
    (p4Q2PZ37AZW_semigroup beta S A t u : H (Single beta S A)) =
      T beta S A t (u : H (Single beta S A)) := by
  let J := (Centered beta S A).subtypeL
  let B := t • p4Q2PZ37AZV_restrictedGenerator beta S A
  let C := t • Gen beta S A
  have h : ∀ v : Centered beta S A, J (B v) = C (J v) := by
    intro v
    change (↑(t • p4Q2PZ37AZV_restrictedGenerator beta S A v) :
      H (Single beta S A)) = t • Gen beta S A (v : H (Single beta S A))
    rw [Submodule.coe_smul,p4Q2PZ37AZV_restrictedGenerator_coe]
  have hh := p4Q2PZ37BAA_exp_intertwine B C J h u
  simpa only [J,B,C,p4Q2PZ37AZW_semigroup,p4Q2PZ37AZW_flow,p4Q2PZ37AZV_positiveGenerator,
    neg_neg,p4Q2PZ37BAA_semigroup] using hh

theorem p4Q2PZ37BAA_semigroup_contract (beta : ℝ) (S : Finset IE) (A : Cfg)
    (t : ℝ) (ht : 0 ≤ t) (u : H (Single beta S A)) :
    ‖T beta S A t u‖ ≤ ‖u‖ := by
  have h := p4Q2PZ37AZW_flow_decay (-Gen beta S A) 0
    (fun v => by
      rw [zero_mul,ContinuousLinearMap.neg_apply,inner_neg_left,real_inner_comm]
      exact neg_nonneg.mpr (p4Q2PZ37AZU_generator_nonpositive beta S A v)) u t ht
  simpa only [p4Q2PZ37AZW_flow,p4Q2PZ37BAA_semigroup,neg_neg,neg_zero,zero_mul,
    Real.exp_zero,one_mul] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_power_intertwine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_exp_intertwine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_exp_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_exp_scalar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_nonnegative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_nonnegative_iff_posPart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_posPart_nonnegative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_nonnegative_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_nonnegative_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_nonnegative_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_nonnegative_smul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_nonnegative_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_posPart_toLp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_refresh_nonnegative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_positive_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_positive_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_refreshSum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_refreshSum_nonnegative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_generator_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_derivative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_nonnegative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_centered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BAA_semigroup_contract
