import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonRandomScanCesaroV5_PZ37AZA
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-! Construct a stationary coupling of the actual finite-region Wilson
Gibbs laws, not a postulated stationary joint distribution. Compactness,
Feller continuity and the exact AZA Cesaro balance are the only limit
ingredients. No small-beta restriction, spatial comparison or
continuum mass gap is asserted here. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory BoundedContinuousFunction
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "P" => (Cfg × Cfg)
local notation "Single" => p4Q2PZ37AYY_single
local notation "Scan" => p4Q2PZ37AZA_scan
local notation "Iter" => p4Q2PZ37AZA_iterate
local notation "Ces" => p4Q2PZ37AZA_cesaro
local notation "Init" => p4Q2PZ37AYZ_initial
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AZB_scanLaw (beta : ℝ) (S : Finset IE)
    (mu : ProbabilityMeasure P) : ProbabilityMeasure P :=
  ⟨(mu : Measure P).bind (Scan beta S),
    p4Q2PZ37AZA_scan_bind_probability beta S (mu : Measure P)⟩
local notation "SL" => p4Q2PZ37AZB_scanLaw

def p4Q2PZ37AZB_cesaroLaw (beta : ℝ) (S : Finset IE)
    (gamma : ProbabilityMeasure P) (n : ℕ) : ProbabilityMeasure P :=
  ⟨Ces beta S (gamma : Measure P) n,
    p4Q2PZ37AZA_cesaro_probability beta S (gamma : Measure P) n⟩
local notation "CL" => p4Q2PZ37AZB_cesaroLaw

theorem p4Q2PZ37AZB_scan_integral (beta : ℝ) (S : Finset IE)
    (mu : ProbabilityMeasure P) (F : P →ᵇ ℝ) :
    (∫ z, F z ∂(SL beta S mu : Measure P)) =
      ∫ p, (∫ z, F z ∂Scan beta S p) ∂(mu : Measure P) := by
  let m := (mu : Measure P)
  let k := Scan beta S
  letI : IsMarkovKernel k := p4Q2PZ37AZA_scan_markov beta S
  letI : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure (mu : Measure P))
  letI : IsProbabilityMeasure (m.bind k) := p4Q2PZ37AZA_scan_bind_probability beta S m
  have hc : m.bind k = (k ∘ₖ Kernel.const Unit m) () :=
    Measure.comp_eq_comp_const_apply (κ := k) (μ := m)
  have hi : Integrable F ((k ∘ₖ Kernel.const Unit m) ()) := by
    rw [← hc]
    exact F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, F z ∂(m.bind k)) = _
  rw [hc,Kernel.integral_comp hi,Kernel.const_apply]


theorem p4Q2PZ37AZB_scanLaw_continuous (beta : ℝ) (S : Finset IE) :
    Continuous (SL beta S) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro F
  let H : P →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    (⟨fun p => ∫ z, F z ∂Scan beta S p,
      p4Q2PZ37AZA_scan_expectation_cont beta S F F.continuous ‖F‖
        (norm_nonneg F) F.norm_coe_le_norm⟩ : C(P, ℝ))
  have he (mu : ProbabilityMeasure P) :
      (∫ z, F z ∂(SL beta S mu : Measure P)) = ∫ p, H p ∂(mu : Measure P) :=
    p4Q2PZ37AZB_scan_integral beta S mu F
  simp_rw [he]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction H

theorem p4Q2PZ37AZB_integral_bound (m : Measure P) [IsProbabilityMeasure m]
    (F : P →ᵇ ℝ) : ‖∫ z, F z ∂m‖ ≤ ‖F‖ := by
  simpa only [probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ := m) (f := fun z => F z)
      (C := ‖F‖) (ae_of_all m F.norm_coe_le_norm))

theorem p4Q2PZ37AZB_cesaro_integral_balance (beta : ℝ) (S : Finset IE)
    (gamma : ProbabilityMeasure P) (n : ℕ) (F : P →ᵇ ℝ) :
    (∫ z, F z ∂(SL beta S (CL beta S gamma n) : Measure P)) +
        ((n+1 : ℕ) : ℝ)⁻¹ * (∫ z, F z ∂(gamma : Measure P)) =
      (∫ z, F z ∂(CL beta S gamma n : Measure P)) +
        ((n+1 : ℕ) : ℝ)⁻¹ *
          (∫ z, F z ∂Iter beta S (gamma : Measure P) (n+1)) := by
  let m := (gamma : Measure P)
  let a := Ces beta S m n
  let b := Iter beta S m (n+1)
  let r : ℝ≥0∞ := ((n+1 : ℕ) : ℝ≥0∞)⁻¹
  letI : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure (gamma : Measure P))
  letI : IsProbabilityMeasure a := p4Q2PZ37AZA_cesaro_probability beta S m n
  letI : IsProbabilityMeasure b := p4Q2PZ37AZA_iterate_probability beta S m (n+1)
  letI : IsProbabilityMeasure (a.bind (Scan beta S)) :=
    p4Q2PZ37AZA_scan_bind_probability beta S a
  have hr : r ≠ ∞ := by
    dsimp [r]
    apply ENNReal.inv_ne_top.mpr
    exact_mod_cast Nat.succ_ne_zero n
  have hi (v : Measure P) [IsFiniteMeasure v] : Integrable F v :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : (∫ z, F z ∂(a.bind (Scan beta S) + r • m)) =
      ∫ z, F z ∂(a + r • b) :=
    congrArg (fun v : Measure P => ∫ z, F z ∂v) (p4Q2PZ37AZA_cesaro_balance beta S m n)
  rw [integral_add_measure (hi (a.bind (Scan beta S))) ((hi m).smul_measure hr),
    integral_add_measure (hi a) ((hi b).smul_measure hr)] at h
  simp_rw [integral_smul_measure,smul_eq_mul] at h
  have hreal : r.toReal = ((n+1 : ℕ) : ℝ)⁻¹ := by
    change (((n+1 : ℕ) : ℝ≥0∞)⁻¹).toReal = _
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hreal] at h
  exact h

theorem p4Q2PZ37AZB_cesaro_defect (beta : ℝ) (S : Finset IE)
    (gamma : ProbabilityMeasure P) (n : ℕ) (F : P →ᵇ ℝ) :
    ‖(∫ z, F z ∂(SL beta S (CL beta S gamma n) : Measure P)) -
      (∫ z, F z ∂(CL beta S gamma n : Measure P))‖ ≤
      (2 * ‖F‖) / ((n+1 : ℕ) : ℝ) := by
  let m := (gamma : Measure P)
  let b := Iter beta S m (n+1)
  letI : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure (gamma : Measure P))
  letI : IsProbabilityMeasure b := p4Q2PZ37AZA_iterate_probability beta S m (n+1)
  have h := p4Q2PZ37AZB_cesaro_integral_balance beta S gamma n F
  have he : (∫ z, F z ∂(SL beta S (CL beta S gamma n) : Measure P)) -
      (∫ z, F z ∂(CL beta S gamma n : Measure P)) =
      ((n+1 : ℕ) : ℝ)⁻¹ * ((∫ z, F z ∂b) - (∫ z, F z ∂m)) := by
    dsimp [b,m]
    rw [mul_sub]
    linarith only [h]
  have hp : 0 ≤ ((n+1 : ℕ) : ℝ)⁻¹ := by positivity
  rw [he,norm_mul,Real.norm_of_nonneg hp]
  calc
    _ ≤ ((n+1 : ℕ) : ℝ)⁻¹ * (‖∫ z, F z ∂b‖ + ‖∫ z, F z ∂m‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp
    _ ≤ ((n+1 : ℕ) : ℝ)⁻¹ * (‖F‖ + ‖F‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (p4Q2PZ37AZB_integral_bound b F) (p4Q2PZ37AZB_integral_bound m F)) hp
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem p4Q2PZ37AZB_cesaro_subsequence (beta : ℝ) (S : Finset IE)
    (gamma : ProbabilityMeasure P) :
    ∃ mu : ProbabilityMeasure P, ∃ phi : ℕ → ℕ,
      StrictMono phi ∧ Tendsto (fun j => CL beta S gamma (phi j)) atTop (𝓝 mu) := by
  have ht : IsTightMeasureSet {((v : ProbabilityMeasure P) : Measure P) |
      v ∈ Set.range (CL beta S gamma)} := IsTightMeasureSet.of_compactSpace
  have hc := isCompact_closure_of_isTightMeasureSet ht
  obtain ⟨mu,_hmem,phi,hmono,hlim⟩ :=
    hc.isSeqCompact (fun k => subset_closure (Set.mem_range_self k))
  exact ⟨mu,phi,hmono,hlim⟩

theorem p4Q2PZ37AZB_limit_stationary (beta : ℝ) (S : Finset IE)
    (gamma mu : ProbabilityMeasure P) (phi : ℕ → ℕ)
    (hmono : StrictMono phi)
    (hlim : Tendsto (fun j => CL beta S gamma (phi j)) atTop (𝓝 mu)) :
    (mu : Measure P).bind (Scan beta S) = (mu : Measure P) := by
  change (SL beta S mu : Measure P) = (mu : Measure P)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have ht := (p4Q2PZ37AZB_scanLaw_continuous beta S).continuousAt.tendsto.comp hlim
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) F
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht) F
  have hbound : Tendsto (fun j : ℕ => (2 * ‖F‖) / ((phi j+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hs : Tendsto (fun j : ℕ => j + 1) atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).2 tendsto_id
    have hn : Tendsto (fun j : ℕ => phi j + 1) atTop atTop :=
      hs.comp hmono.tendsto_atTop
    exact (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖F‖)).comp hn
  have hle : ‖(∫ z, F z ∂(SL beta S mu : Measure P)) -
      (∫ z, F z ∂(mu : Measure P))‖ ≤ 0 :=
    le_of_tendsto_of_tendsto (h2.sub h1).norm hbound
      (Eventually.of_forall fun j => p4Q2PZ37AZB_cesaro_defect beta S gamma (phi j) F)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

theorem p4Q2PZ37AZB_limit_marginals (beta : ℝ) (S : Finset IE)
    (A B : Cfg) (gamma mu : ProbabilityMeasure P) (phi : ℕ → ℕ)
    (hA : Measure.map Prod.fst (gamma : Measure P) = Single beta S A)
    (hB : Measure.map Prod.snd (gamma : Measure P) = Single beta S B)
    (hlim : Tendsto (fun j => CL beta S gamma (phi j)) atTop (𝓝 mu)) :
    Measure.map Prod.fst (mu : Measure P) = Single beta S A ∧
      Measure.map Prod.snd (mu : Measure P) = Single beta S B := by
  let mA : ProbabilityMeasure Cfg := ⟨Single beta S A,p4Q2PZ37AYY_single_probability beta S A⟩
  let mB : ProbabilityMeasure Cfg := ⟨Single beta S B,p4Q2PZ37AYY_single_probability beta S B⟩
  have hp (n : ℕ) := p4Q2PZ37AZA_cesaro_marginals beta S A B (gamma : Measure P) hA hB n
  have hfst (j : ℕ) : (CL beta S gamma (phi j)).map measurable_fst.aemeasurable = mA :=
    ProbabilityMeasure.toMeasure_injective ((hp (phi j)).1)
  have hsnd (j : ℕ) : (CL beta S gamma (phi j)).map measurable_snd.aemeasurable = mB :=
    ProbabilityMeasure.toMeasure_injective ((hp (phi j)).2)
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun j => CL beta S gamma (phi j)) mu hlim continuous_fst
  have hr := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun j => CL beta S gamma (phi j)) mu hlim continuous_snd
  simp_rw [hfst] at hl
  simp_rw [hsnd] at hr
  exact ⟨congrArg (fun p : ProbabilityMeasure Cfg => (p : Measure Cfg))
      (tendsto_nhds_unique hl tendsto_const_nhds),
    congrArg (fun p : ProbabilityMeasure Cfg => (p : Measure Cfg))
      (tendsto_nhds_unique hr tendsto_const_nhds)⟩

theorem p4Q2PZ37AZB_stationary_coupling (beta : ℝ) (S : Finset IE) (A B : Cfg) :
    ∃ gamma : ProbabilityMeasure P,
      (gamma : Measure P).bind (Scan beta S) = (gamma : Measure P) ∧
      Measure.map Prod.fst (gamma : Measure P) = Single beta S A ∧
      Measure.map Prod.snd (gamma : Measure P) = Single beta S B := by
  let initial : ProbabilityMeasure P :=
    ⟨Init beta S A B,p4Q2PZ37AYZ_initial_probability beta S A B⟩
  obtain ⟨mu,phi,hmono,hlim⟩ := p4Q2PZ37AZB_cesaro_subsequence beta S initial
  obtain ⟨hA,hB⟩ := p4Q2PZ37AYZ_initial_marginals beta S A B
  exact ⟨mu,p4Q2PZ37AZB_limit_stationary beta S initial mu phi hmono hlim,
    p4Q2PZ37AZB_limit_marginals beta S A B initial mu phi hA hB hlim⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_scanLaw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_cesaroLaw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_scan_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_scanLaw_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_integral_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_cesaro_integral_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_cesaro_defect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_cesaro_subsequence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_limit_stationary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_limit_marginals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZB_stationary_coupling
