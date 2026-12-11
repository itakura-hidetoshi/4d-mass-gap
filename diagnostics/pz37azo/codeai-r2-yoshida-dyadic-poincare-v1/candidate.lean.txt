import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonReversibleScanPowersV5_PZ37AZN
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Dyadic moment transfer from genuine Wilson temporal mixing to the
volume-uniform Poincare inequality on continuous finite-support observables.
No a priori Hilbert-space spectral gap is assumed. The full L2 extension,
entropy factorization and the physical Hamiltonian remain separate. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

theorem p4Q2PZ37AZO_dyadic_transfer (m : ℕ → ℝ) (v C rho : ℝ)
    (hv : 0 < v) (hC : 0 ≤ C) (hrho : 0 ≤ rho)
    (h0 : 0 ≤ m 1)
    (hrec : ∀ n, (m n)^2 ≤ v*m (2*n))
    (hupper : ∀ n, m n ≤ C*rho^n) :
    m 1 ≤ rho*v := by
  let b := m 1/v
  have hb : 0 ≤ b := div_nonneg h0 hv.le
  have hpow (k : ℕ) : b^(2^k) ≤ m (2^k)/v := by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      have hnon : 0 ≤ b^(2^k) := pow_nonneg hb _
      have hr : 0 ≤ m (2^k)/v := hnon.trans ih
      have hs : (b^(2^k))^2 ≤ (m (2^k)/v)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ih) (add_nonneg hnon hr)]
      have hstep : (m (2^k)/v)^2 ≤ m (2*2^k)/v := by
        apply (le_div_iff₀ hv).2
        have h := hrec (2^k)
        have he : (m (2^k)/v)^2*v = (m (2^k))^2/v := by
          field_simp [hv.ne']
        rw [he]
        exact (div_le_iff₀ hv).2 (by nlinarith only [h])
      rw [pow_succ,pow_mul]
      have ht := hs.trans hstep
      simpa only [Nat.mul_comm (2^k) 2] using ht
  by_contra! hbad
  have hrb : rho < b := (lt_div_iff₀ hv).2 (by simpa only [mul_comm rho v] using hbad)
  have hbpos : 0 < b := hrho.trans_lt hrb
  let t := rho/b
  have ht0 : 0 ≤ t := div_nonneg hrho hbpos.le
  have ht1 : t < 1 := (div_lt_iff₀ hbpos).2 (by simpa using hrb)
  have hD : ∀ k : ℕ, (1 : ℝ) ≤ (C/v)*t^(2^k) := by
    intro k
    have hpos : 0 < b^(2^k) := pow_pos hbpos _
    have hu : b^(2^k) ≤ (C/v)*rho^(2^k) := by
      calc
        _ ≤ m (2^k)/v := hpow k
        _ ≤ (C*rho^(2^k))/v := div_le_div_of_nonneg_right (hupper _) hv.le
        _ = _ := by ring
    have hm := (div_le_div_of_nonneg_right hu hpos.le)
    rw [div_self hpos.ne'] at hm
    simpa only [t,div_pow,mul_div_assoc] using hm
  have hk (k : ℕ) : k ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 0 < (2 : ℕ)^k := pow_pos (by decide) _
      rw [pow_succ]
      omega
  have htPow (n : ℕ) : t^n ≤ 1 := by
    induction n with
    | zero => rw [pow_zero]
    | succ n ih =>
      calc
        t^(n+1) = t^n*t := pow_succ t n
        _ ≤ 1*t := mul_le_mul_of_nonneg_right ih ht0
        _ ≤ 1 := by simpa only [one_mul] using ht1.le
  have hall (k : ℕ) : (1 : ℝ) ≤ (C/v)*t^k := by
    have hle := hk k
    have hdiff : (2 : ℕ)^k = k+(2^k-k) := by omega
    have hm : t^(2^k) ≤ t^k := by
      calc
        _ = t^k*t^(2^k-k) := by
          calc
            t^(2^k) = t^(k+(2^k-k)) := congrArg (fun n : ℕ => t^n) hdiff
            _ = _ := pow_add t k (2^k-k)
        _ ≤ t^k*1 := mul_le_mul_of_nonneg_left (htPow _) (pow_nonneg ht0 _)
        _ = _ := mul_one _
    calc
      _ ≤ (C/v)*t^(2^k) := hD k
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (div_nonneg hC hv.le)
  have hlim : Tendsto (fun k : ℕ => (C/v)*t^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C/v)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1)
  have hf := ge_of_tendsto' hlim hall
  norm_num at hf

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local notation "Op" => p4Q2PZ37AZM_operator
local notation "Pow" => p4Q2PZ37AZN_power
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Rate" => p4Q2PZ37AZM_rate
local notation "Var" => p4Q2PZ37AZJ_variance
local notation "Dir" => p4Q2PZ37AZJ_dirichlet
local notation "Local" => p4Q2PZ37AZE_local
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AZO_integral_cs (mu : Measure Cfg) [IsProbabilityMeasure mu]
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hv : 0 < ∫ U, (f U)^2 ∂mu) :
    (∫ U, g U*f U ∂mu)^2 ≤ (∫ U, (f U)^2 ∂mu)*(∫ U, (g U)^2 ∂mu) := by
  let v := ∫ U, (f U)^2 ∂mu
  let b := ∫ U, g U*f U ∂mu
  let w := ∫ U, (g U)^2 ∂mu
  have hvi : 0 < v := hv
  have hi : Integrable (fun U => (v^2)*(g U)^2) mu :=
    (continuous_const.mul (hg.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => (2*v*b)*(g U*f U)) mu :=
    (continuous_const.mul (hg.mul hf)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk : Integrable (fun U => (b^2)*(f U)^2) mu :=
    (continuous_const.mul (hf.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : 0 ≤ ∫ U, (v*g U-b*f U)^2 ∂mu := integral_nonneg (fun U => sq_nonneg _)
  have he : (∫ U, (v*g U-b*f U)^2 ∂mu) =
      ∫ U, (v^2)*(g U)^2-(2*v*b)*(g U*f U)+(b^2)*(f U)^2 ∂mu := by
    apply integral_congr_ae
    filter_upwards [] with U
    ring
  have hadd : (∫ U, (v^2)*(g U)^2-(2*v*b)*(g U*f U)+(b^2)*(f U)^2 ∂mu) =
      (∫ U, (v^2)*(g U)^2-(2*v*b)*(g U*f U) ∂mu) +
        (∫ U, (b^2)*(f U)^2 ∂mu) :=
    integral_add (hi.sub hj) hk
  have hsub : (∫ U, (v^2)*(g U)^2-(2*v*b)*(g U*f U) ∂mu) =
      (∫ U, (v^2)*(g U)^2 ∂mu) - (∫ U, (2*v*b)*(g U*f U) ∂mu) :=
    integral_sub hi hj
  rw [he,hadd,hsub] at h
  simp_rw [integral_const_mul] at h
  change 0 ≤ v^2*w-(2*v*b)*b+b^2*v at h
  change b^2 ≤ v*w
  by_contra! hbad
  have hs := mul_lt_mul_of_pos_left hbad hvi
  nlinarith only [h,hs]

theorem p4Q2PZ37AZO_power_add (beta : ℝ) (S : Finset IE) (f : Cfg → ℝ) (m n : ℕ) :
    Pow beta S (Pow beta S f m) n = Pow beta S f (m+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Op beta S (Pow beta S (Pow beta S f m) n) =
      Op beta S (Pow beta S f (m+n))
    rw [ih]

theorem p4Q2PZ37AZO_power_symmetric (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    (∫ U, Pow beta S g n U*f U ∂Single beta S A) =
      ∫ U, Pow beta S f n U*g U ∂Single beta S A := by
  induction n generalizing f with
  | zero => exact integral_congr_ae (Eventually.of_forall (fun U => mul_comm _ _))
  | succ n ih =>
    change (∫ U, Op beta S (Pow beta S g n) U*f U ∂Single beta S A) =
      ∫ U, Op beta S (Pow beta S f n) U*g U ∂Single beta S A
    calc
      _ = ∫ U, Op beta S f U*Pow beta S g n U ∂Single beta S A :=
        p4Q2PZ37AZN_operator_symmetric beta S hS A f _
          hf (p4Q2PZ37AZN_power_cont beta S g hg n)
      _ = ∫ U, Pow beta S g n U*Op beta S f U ∂Single beta S A :=
        integral_congr_ae (Eventually.of_forall (fun U => mul_comm _ _))
      _ = ∫ U, Pow beta S (Op beta S f) n U*g U ∂Single beta S A :=
        ih (Op beta S f) (p4Q2PZ37AZN_operator_cont beta S f hf)
      _ = _ := congrArg (fun h : Cfg → ℝ =>
       ∫ U, h U*g U ∂Single beta S A)
         (p4Q2PZ37AZN_power_shift beta S f n)

def p4Q2PZ37AZO_moment (beta : ℝ) (S : Finset IE) (A : Cfg) (f : Cfg → ℝ) (n : ℕ) : ℝ :=
  ∫ U, Pow beta S f n U*f U ∂Single beta S A
local notation "Mom" => p4Q2PZ37AZO_moment

theorem p4Q2PZ37AZO_moment_double (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) (n : ℕ) :
    Mom beta S A f (2*n) = ∫ U, (Pow beta S f n U)^2 ∂Single beta S A := by
  unfold p4Q2PZ37AZO_moment
  rw [show 2*n = n+n by omega,← p4Q2PZ37AZO_power_add beta S f n n]
  rw [p4Q2PZ37AZO_power_symmetric beta S hS A f (Pow beta S f n) hf
    (p4Q2PZ37AZN_power_cont beta S f hf n) n]
  simp only [pow_two]

theorem p4Q2PZ37AZO_moment_recurrence (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f)
    (hv : 0 < ∫ U, (f U)^2 ∂Single beta S A) (n : ℕ) :
    (Mom beta S A f n)^2 ≤ (∫ U, (f U)^2 ∂Single beta S A)*Mom beta S A f (2*n) := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  rw [p4Q2PZ37AZO_moment_double beta S hS A f hf n]
  exact p4Q2PZ37AZO_integral_cs (Single beta S A) f _ hf
    (p4Q2PZ37AZN_power_cont beta S f hf n) hv

theorem p4Q2PZ37AZO_centered_moment_decay (beta : ℝ) (S F : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A : Cfg)
    (f : Cfg → ℝ) (hf : Continuous f) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ U, |f U| ≤ M) (hloc : Local F f)
    (hz : (∫ U, f U ∂Single beta S A) = 0) (n : ℕ) :
    |Mom beta S A f n| ≤ (2*M*M*(F.card : ℝ))*(Rate beta S)^n := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  let K := (2*M*M*(F.card : ℝ))*(Rate beta S)^n
  have hg : Continuous (fun U => Pow beta S f n U*f U) :=
    (p4Q2PZ37AZN_power_cont beta S f hf n).mul hf
  have hp : Continuous (p4Q2PZ37AYF_patch S A) :=
    (p4Q2PZ37AYF_patch_cont S).comp (continuous_const.prodMk continuous_id)
  have hk : 0 ≤ (2*M*(F.card : ℝ))*(Rate beta S)^n :=
    mul_nonneg (by positivity) (pow_nonneg (p4Q2PZ37AZM_rate_bounds beta S hS hq).1 _)
  have hbound (x : S → G) :
      |Pow beta S f n (p4Q2PZ37AYF_patch S A x)*f (p4Q2PZ37AYF_patch S A x)| ≤ K := by
    have he : ∀ e ∉ S, (p4Q2PZ37AYF_patch S A x) e = A e := by
      intro e he
      simp [p4Q2PZ37AYF_patch,he]
    have h := p4Q2PZ37AZN_gibbs_mean_decay beta S F hS hq A _ he n f hf M hM hb hloc
    rw [hz,sub_zero] at h
    rw [abs_mul]
    calc
      _ ≤ ((2*M*(F.card : ℝ))*(Rate beta S)^n)*M :=
        mul_le_mul h (hb _) (abs_nonneg _) hk
      _ = _ := by dsimp [K]; ring
  unfold p4Q2PZ37AZO_moment
  change |∫ U, Pow beta S f n U*f U ∂Measure.map (p4Q2PZ37AYF_patch S A) (p4Q2PZ37AYT_law beta S A)| ≤ K
  rw [integral_map_of_stronglyMeasurable hp.measurable hg.stronglyMeasurable,← Real.norm_eq_abs]
  letI := p4Q2PZ37AYT_law_probability beta S A
  calc
    _ ≤ ∫ _ : S → G, K ∂p4Q2PZ37AYT_law beta S A := by
      apply norm_integral_le_of_norm_le (integrable_const K)
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      exact hbound x
    _ = K := by simp

theorem p4Q2PZ37AZO_centered_rayleigh (beta : ℝ) (S F : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A : Cfg)
    (f : Cfg → ℝ) (hf : Continuous f) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ U, |f U| ≤ M) (hloc : Local F f)
    (hz : (∫ U, f U ∂Single beta S A) = 0)
    (hv : 0 < ∫ U, (f U)^2 ∂Single beta S A) :
    (∫ U, Op beta S f U*f U ∂Single beta S A) ≤
      Rate beta S*(∫ U, (f U)^2 ∂Single beta S A) := by
  change Mom beta S A f 1 ≤ _
  apply p4Q2PZ37AZO_dyadic_transfer (Mom beta S A f) _ (2*M*M*(F.card : ℝ))
    (Rate beta S) hv (by positivity) (p4Q2PZ37AZM_rate_bounds beta S hS hq).1
  · exact p4Q2PZ37AZN_operator_positive beta S hS A f hf
  · exact p4Q2PZ37AZO_moment_recurrence beta S hS A f hf hv
  · intro n
    exact (le_abs_self _).trans
      (p4Q2PZ37AZO_centered_moment_decay beta S F hS hq A f hf M hM hb hloc hz n)

theorem p4Q2PZ37AZO_dirichlet_shift (beta : ℝ) (S : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) (c : ℝ) :
    Dir beta S A (fun U => f U-c) = Dir beta S A f := by
  have he (e : IE) (U : Cfg) :
      p4Q2PZ37AZF_refresh beta {e} (fun V => f V-c) U =
        p4Q2PZ37AZF_refresh beta {e} f U-c := by
    letI := p4Q2PZ37AYY_single_probability beta {e} U
    have hi : Integrable f (Single beta {e} U) :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold p4Q2PZ37AZF_refresh
    rw [integral_sub hi (integrable_const c)]
    simp
  unfold p4Q2PZ37AZJ_dirichlet
  apply Finset.sum_congr rfl
  intro e _
  apply integral_congr_ae
  filter_upwards [] with U
  rw [p4Q2PZ37AZJ_blockVariance_centered beta {e} _ (hf.sub continuous_const) U,
    p4Q2PZ37AZJ_blockVariance_centered beta {e} f hf U,he e U]
  apply integral_congr_ae
  filter_upwards [] with V
  ring

theorem p4Q2PZ37AZO_centered_dirichlet (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (A : Cfg) (g : Cfg → ℝ) (hg : Continuous g) :
    Dir beta S A g = (S.card : ℝ)*((∫ U, (g U)^2 ∂Single beta S A)-
      (∫ U, Op beta S g U*g U ∂Single beta S A)) := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  have hi : Integrable (fun U => (g U)^2) (Single beta S A) :=
    (hg.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun U => Op beta S g U*g U) (Single beta S A) :=
    ((p4Q2PZ37AZN_operator_cont beta S g hg).mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [p4Q2PZ37AZJ_dirichlet_generator beta S A g hg]
  calc
    _ = ∫ U, (S.card : ℝ)*((g U)^2-Op beta S g U*g U) ∂Single beta S A := by
      apply integral_congr_ae
      filter_upwards [] with U
      rw [p4Q2PZ37AZM_generator_normalization beta S hS g U]
      ring
    _ = _ := by rw [integral_const_mul,integral_sub hi hj]

theorem p4Q2PZ37AZO_uniform_poincare_scaled (beta : ℝ) (S F : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A : Cfg)
    (f : Cfg → ℝ) (hf : Continuous f) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ U, |f U| ≤ M) (hloc : Local F f) :
    (1-Q beta)*Var (Single beta S A) f ≤ Dir beta S A f := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  let c := ∫ U, f U ∂mu
  let g : Cfg → ℝ := fun U => f U-c
  have hg : Continuous g := hf.sub continuous_const
  have hv : Var mu f = ∫ U, (g U)^2 ∂mu :=
    p4Q2PZ37AZK_centered_square mu f hf
  have hnon : 0 ≤ Var mu f := p4Q2PZ37AZK_variance_nonneg mu f hf
  by_cases hzv : Var mu f = 0
  · change (1-Q beta)*Var mu f ≤ _
    rw [hzv,mul_zero]
    exact p4Q2PZ37AZJ_dirichlet_nonneg beta S A f hf
  · have hvpos : 0 < ∫ U, (g U)^2 ∂mu := by rw [← hv]; exact lt_of_le_of_ne hnon (Ne.symm hzv)
    have hfi : Integrable f mu :=
      hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hz : (∫ U, g U ∂mu) = 0 := by
      change (∫ U, f U-c ∂mu) = 0
      rw [integral_sub hfi (integrable_const c)]
      simp [c]
    have hc : |c| ≤ M := by
      change |∫ U, f U ∂mu| ≤ M
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ∫ _ : Cfg, M ∂mu := norm_integral_le_of_norm_le (integrable_const M)
          (Eventually.of_forall (fun U => by simpa only [Real.norm_eq_abs] using hb U))
        _ = M := by simp
    have hbg (U : Cfg) : |g U| ≤ 2*M := by
      change |f U-c| ≤ 2*M
      have h1 := abs_le.mp (hb U)
      have h2 := abs_le.mp hc
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hlocg : Local F g := by
      intro U W hUW
      change f U-c = f W-c
      rw [hloc U W hUW]
    have hr := p4Q2PZ37AZO_centered_rayleigh beta S F hS hq A g hg (2*M)
      (by positivity) hbg hlocg hz hvpos
    have hDir : Dir beta S A g = Dir beta S A f :=
      p4Q2PZ37AZO_dirichlet_shift beta S A f hf c
    have he := p4Q2PZ37AZO_centered_dirichlet beta S hS A g hg
    have hrate := p4Q2PZ37AZM_rate_normalization beta S hS
    have hcard : (0 : ℝ) ≤ S.card := by positivity
    change (1-Q beta)*Var mu f ≤ Dir beta S A f
    rw [hv,← hDir,he,← hrate]
    have hmul := mul_le_mul_of_nonneg_left hr hcard
    change (S.card : ℝ)*(1-Rate beta S)*(∫ U, (g U)^2 ∂Single beta S A) ≤
      (S.card : ℝ)*((∫ U, (g U)^2 ∂Single beta S A)-
        ∫ U, Op beta S g U*g U ∂Single beta S A)
    nlinarith only [hmul]

theorem p4Q2PZ37AZO_uniform_poincare (beta : ℝ) (S F : Finset IE)
    (hS : S.Nonempty) (hq : Q beta < 1) (A : Cfg)
    (f : Cfg → ℝ) (hf : Continuous f) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ U, |f U| ≤ M) (hloc : Local F f) :
    Var (Single beta S A) f ≤ Dir beta S A f/(1-Q beta) := by
  apply (le_div_iff₀ (sub_pos.mpr hq)).2
  rw [mul_comm]
  exact p4Q2PZ37AZO_uniform_poincare_scaled beta S F hS hq A f hf M hM hb hloc

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_dyadic_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_integral_cs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_power_add
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_power_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_moment_double
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_moment_recurrence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_centered_moment_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_centered_rayleigh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_dirichlet_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_centered_dirichlet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_uniform_poincare_scaled
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZO_uniform_poincare
