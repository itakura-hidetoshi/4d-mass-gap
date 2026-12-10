import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonTemporalScanContractionV5_PZ37AZM
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-! Genuine Wilson random-scan powers, reversibility, positivity and temporal
decay to the fixed-exterior Gibbs expectation. This connects AZM's actual
coupled kernels with the quadratic form of AZJ. No spectral transfer,
volume-uniform Poincare or physical Hamiltonian gap is assumed. -/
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
local notation "P" => (Cfg × Cfg)
local notation "Bad" => p4Q2PZ37AZC_bad
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Rate" => p4Q2PZ37AZM_rate
local notation "Scan" => p4Q2PZ37AZA_scan
local notation "Iter" => p4Q2PZ37AZA_iterate
local notation "Joint" => p4Q2PZ37AYY_joint
local notation "Single" => p4Q2PZ37AYY_single
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Op" => p4Q2PZ37AZM_operator
local notation "Local" => p4Q2PZ37AZE_local
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AZN_operator_cont (beta : ℝ) (S : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) : Continuous (Op beta S f) := by
  by_cases hS : S.Nonempty
  · have he : Op beta S f = (fun U : Cfg =>
        (S.card : ℝ)⁻¹ * ∑ e ∈ S, R beta {e} f U) := by
      funext U
      rw [p4Q2PZ37AZM_operator,if_pos hS]
    rw [he]
    exact continuous_const.mul (continuous_finset_sum _ (fun e _ =>
      p4Q2PZ37AZF_refresh_cont beta {e} f hf))
  · have he : Op beta S f = f := by
      funext U
      rw [p4Q2PZ37AZM_operator,if_neg hS]
    rw [he]
    exact hf

theorem p4Q2PZ37AZN_operator_snd (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (f : Cfg → ℝ) (hf : Continuous f) (U W : Cfg) :
    (∫ z, f z.2 ∂Scan beta S (U,W)) = Op beta S f W := by
  rw [p4Q2PZ37AZA_scan,if_pos hS,p4Q2PZ37AZM_operator,if_pos hS]
  change (∫ z, f z.2 ∂p4Q2PZ37AZA_mean S (fun e => Joint beta {e} (U,W))) = _
  have hi : ∀ e ∈ S, Integrable (fun z : P => f z.2) (Joint beta {e} (U,W)) := by
    intro e _
    letI := (p4Q2PZ37AYY_joint_markov beta {e}).isProbabilityMeasure (U,W)
    exact (hf.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [p4Q2PZ37AZA_mean_integral S _ _ hi,ENNReal.toReal_inv]
  simp only [ENNReal.toReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have hm := (p4Q2PZ37AYY_joint_marginals beta {e} (U,W)).2
  unfold p4Q2PZ37AZF_refresh
  rw [← hm]
  exact (integral_map_of_stronglyMeasurable measurable_snd hf.stronglyMeasurable).symm

theorem p4Q2PZ37AZN_scan_integral (beta : ℝ) (S : Finset IE)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (f : P → ℝ) (hf : Continuous f) :
    (∫ z, f z ∂gamma.bind (Scan beta S)) =
      ∫ p, (∫ z, f z ∂Scan beta S p) ∂gamma := by
  letI := p4Q2PZ37AZA_scan_markov beta S
  letI := p4Q2PZ37AZA_scan_bind_probability beta S gamma
  have hi : Integrable f (gamma.bind (Scan beta S)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ z, f z ∂(Scan beta S ∘ₘ gamma)) = _
  change Integrable f (Scan beta S ∘ₘ gamma) at hi
  rw [Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi,Kernel.const_apply]

theorem p4Q2PZ37AZN_scan_fst (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ z, f z.1 ∂gamma.bind (Scan beta S)) =
      ∫ z, Op beta S f z.1 ∂gamma := by
  have hc : Continuous (fun z : P => f z.1) := hf.comp continuous_fst
  rw [p4Q2PZ37AZN_scan_integral beta S gamma (fun z : P => f z.1) hc]
  exact integral_congr_ae (Eventually.of_forall (fun p =>
    p4Q2PZ37AZM_operator_fst beta S hS f hf p.1 p.2))

theorem p4Q2PZ37AZN_scan_snd (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ z, f z.2 ∂gamma.bind (Scan beta S)) =
      ∫ z, Op beta S f z.2 ∂gamma := by
  have hc : Continuous (fun z : P => f z.2) := hf.comp continuous_snd
  rw [p4Q2PZ37AZN_scan_integral beta S gamma (fun z : P => f z.2) hc]
  exact integral_congr_ae (Eventually.of_forall (fun p =>
    p4Q2PZ37AZN_operator_snd beta S hS f hf p.1 p.2))

def p4Q2PZ37AZN_power (beta : ℝ) (S : Finset IE) (f : Cfg → ℝ) (n : ℕ) : Cfg → ℝ :=
  Nat.rec f (fun _ g => Op beta S g) n
local notation "Pow" => p4Q2PZ37AZN_power

theorem p4Q2PZ37AZN_power_cont (beta : ℝ) (S : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) (n : ℕ) : Continuous (Pow beta S f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact p4Q2PZ37AZN_operator_cont beta S _ ih

theorem p4Q2PZ37AZN_power_shift (beta : ℝ) (S : Finset IE) (f : Cfg → ℝ) (n : ℕ) :
    Pow beta S (Op beta S f) n = Pow beta S f (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Op beta S (Pow beta S (Op beta S f) n) =
      Op beta S (Pow beta S f (n+1))
    rw [ih]

theorem p4Q2PZ37AZN_iterate_fst (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (f : Cfg → ℝ) (hf : Continuous f) (n : ℕ) :
    (∫ z, f z.1 ∂Iter beta S gamma n) =
      ∫ z, Pow beta S f n z.1 ∂gamma := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    letI := p4Q2PZ37AZA_iterate_probability beta S gamma n
    change (∫ z, f z.1 ∂(Iter beta S gamma n).bind (Scan beta S)) = _
    rw [p4Q2PZ37AZN_scan_fst beta S hS _ f hf,
      ih (Op beta S f) (p4Q2PZ37AZN_operator_cont beta S f hf),
      p4Q2PZ37AZN_power_shift beta S f n]

theorem p4Q2PZ37AZN_iterate_snd (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (f : Cfg → ℝ) (hf : Continuous f) (n : ℕ) :
    (∫ z, f z.2 ∂Iter beta S gamma n) =
      ∫ z, Pow beta S f n z.2 ∂gamma := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    letI := p4Q2PZ37AZA_iterate_probability beta S gamma n
    change (∫ z, f z.2 ∂(Iter beta S gamma n).bind (Scan beta S)) = _
    rw [p4Q2PZ37AZN_scan_snd beta S hS _ f hf,
      ih (Op beta S f) (p4Q2PZ37AZN_operator_cont beta S f hf),
      p4Q2PZ37AZN_power_shift beta S f n]

theorem p4Q2PZ37AZN_operator_invariance (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ U, Op beta S f U ∂Single beta S A) = ∫ U, f U ∂Single beta S A := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hexp (U : Cfg) : Op beta S f U =
      (S.card : ℝ)⁻¹ * ∑ e ∈ S, R beta {e} f U := by
    rw [p4Q2PZ37AZM_operator,if_pos hS]
  simp_rw [hexp]
  rw [integral_const_mul,
    integral_finset_sum S (fun e _ => p4Q2PZ37AZF_refresh_integrable beta {e} S A f hf)]
  have he : (∑ e ∈ S, ∫ U, R beta {e} f U ∂Single beta S A) =
      ∑ _e ∈ S, ∫ U, f U ∂Single beta S A := by
    exact Finset.sum_congr rfl (fun e he =>
      p4Q2PZ37AZF_refresh_invariance beta {e} S (Finset.singleton_subset_iff.mpr he) A f hf)
  rw [he,Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem p4Q2PZ37AZN_power_invariance (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) (n : ℕ) :
    (∫ U, Pow beta S f n U ∂Single beta S A) = ∫ U, f U ∂Single beta S A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (∫ U, Op beta S (Pow beta S f n) U ∂Single beta S A) = _
    rw [p4Q2PZ37AZN_operator_invariance beta S hS A _
      (p4Q2PZ37AZN_power_cont beta S f hf n),ih]

theorem p4Q2PZ37AZN_operator_pair (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ U, Op beta S g U * f U ∂Single beta S A) =
      (S.card : ℝ)⁻¹ * ∑ e ∈ S, ∫ U, R beta {e} g U * f U ∂Single beta S A := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  have hi (e : IE) : Integrable (fun U => R beta {e} g U * f U) (Single beta S A) :=
    ((p4Q2PZ37AZF_refresh_cont beta {e} g hg).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (U : Cfg) : Op beta S g U * f U =
      (S.card : ℝ)⁻¹ * ∑ e ∈ S, R beta {e} g U * f U := by
    rw [p4Q2PZ37AZM_operator,if_pos hS,mul_assoc,Finset.sum_mul]
  simp_rw [he]
  rw [integral_const_mul,integral_finset_sum S (fun e _ => hi e)]

theorem p4Q2PZ37AZN_operator_symmetric (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ U, Op beta S g U * f U ∂Single beta S A) =
      ∫ U, Op beta S f U * g U ∂Single beta S A := by
  rw [p4Q2PZ37AZN_operator_pair beta S hS A f g hf hg,
    p4Q2PZ37AZN_operator_pair beta S hS A g f hg hf]
  congr 1
  exact Finset.sum_congr rfl (fun e he =>
    p4Q2PZ37AZJ_refresh_symmetric beta {e} S (Finset.singleton_subset_iff.mpr he) A f g hf hg)

theorem p4Q2PZ37AZN_operator_positive (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    0 ≤ ∫ U, Op beta S f U * f U ∂Single beta S A := by
  rw [p4Q2PZ37AZN_operator_pair beta S hS A f f hf hf]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro e he
  rw [p4Q2PZ37AZJ_integrated_pair beta {e} S (Finset.singleton_subset_iff.mpr he) A f f hf hf]
  exact integral_nonneg (fun U => mul_self_nonneg _)

theorem p4Q2PZ37AZN_same_exterior_decay (beta : ℝ) (S F : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (U W : Cfg)
    (hext : ∀ e ∉ S, U e = W e) (n : ℕ)
    (f : Cfg → ℝ) (hf : Continuous f) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ V, |f V| ≤ M) (hloc : Local F f) :
    |Pow beta S f n U - Pow beta S f n W| ≤ (2*M*(F.card : ℝ))*(Rate beta S)^n := by
  let gamma : Measure P := Measure.dirac (U,W)
  letI : IsProbabilityMeasure gamma := by dsimp [gamma]; infer_instance
  have hz : ∀ e ∉ S, p4Q2PZ37AZM_mismatch gamma e = 0 := by
    intro e he
    have hnot : (U,W) ∉ Bad e := by simpa [p4Q2PZ37AZC_bad] using hext e he
    change ((Measure.dirac (U,W)) (Bad e)).toReal = 0
    rw [Measure.dirac_apply' _ (p4Q2PZ37AZC_bad_measurable e),
      Set.indicator_of_notMem hnot,ENNReal.toReal_zero]
  let g := Iter beta S gamma n
  letI : IsProbabilityMeasure g := p4Q2PZ37AZA_iterate_probability beta S gamma n
  have hi : Integrable (fun p : P => f p.1) g :=
    (hf.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun p : P => f p.2) g :=
    (hf.comp continuous_snd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := p4Q2PZ37AZM_coupled_observable_decay beta S F hS gamma hq hz n f hf M hM hb hloc
  change |∫ p, f p.1-f p.2 ∂g| ≤ _ at h
  rw [integral_sub hi hj] at h
  change |(∫ p, f p.1 ∂Iter beta S gamma n)-(∫ p, f p.2 ∂Iter beta S gamma n)| ≤ _ at h
  rw [p4Q2PZ37AZN_iterate_fst beta S hS gamma f hf n,
    p4Q2PZ37AZN_iterate_snd beta S hS gamma f hf n] at h
  simpa only [gamma,integral_dirac] using h

theorem p4Q2PZ37AZN_gibbs_mean_decay (beta : ℝ) (S F : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A U : Cfg)
    (hext : ∀ e ∉ S, U e = A e) (n : ℕ)
    (f : Cfg → ℝ) (hf : Continuous f) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ V, |f V| ≤ M) (hloc : Local F f) :
    |Pow beta S f n U - (∫ V, f V ∂Single beta S A)| ≤
      (2*M*(F.card : ℝ))*(Rate beta S)^n := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  let K := (2*M*(F.card : ℝ))*(Rate beta S)^n
  let g := Pow beta S f n
  have hg : Continuous g := p4Q2PZ37AZN_power_cont beta S f hf n
  have hi : Integrable g (Single beta S A) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ V, g V ∂Single beta S A) = ∫ V, f V ∂Single beta S A :=
    p4Q2PZ37AZN_power_invariance beta S hS A f hf n
  have hdiff : (∫ V, g U-g V ∂Single beta S A) =
      g U - (∫ V, f V ∂Single beta S A) := by
    rw [integral_sub (integrable_const _) hi,hmean]
    simp
  have hp : Continuous (p4Q2PZ37AYF_patch S A) :=
    (p4Q2PZ37AYF_patch_cont S).comp (continuous_const.prodMk continuous_id)
  have hfun : Continuous (fun V : Cfg => g U-g V) := continuous_const.sub hg
  have hbound (x : S → G) : |g U-g (p4Q2PZ37AYF_patch S A x)| ≤ K := by
    apply p4Q2PZ37AZN_same_exterior_decay beta S F hS hq U _ _ n f hf M hM hb hloc
    intro e he
    simpa [p4Q2PZ37AYF_patch,he] using hext e he
  change |g U-(∫ V, f V ∂Single beta S A)| ≤ K
  rw [← hdiff]
  change |∫ V, g U-g V ∂Measure.map (p4Q2PZ37AYF_patch S A) (p4Q2PZ37AYT_law beta S A)| ≤ K
  rw [integral_map_of_stronglyMeasurable hp.measurable hfun.stronglyMeasurable,← Real.norm_eq_abs]
  letI := p4Q2PZ37AYT_law_probability beta S A
  calc
    _ ≤ ∫ _ : S → G, K ∂p4Q2PZ37AYT_law beta S A := by
      apply norm_integral_le_of_norm_le (integrable_const K)
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      exact hbound x
    _ = K := by simp

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_operator_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_operator_snd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_scan_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_scan_fst
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_scan_snd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_power_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_power_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_iterate_fst
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_iterate_snd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_operator_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_power_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_operator_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_operator_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_operator_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_same_exterior_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZN_gibbs_mean_decay
