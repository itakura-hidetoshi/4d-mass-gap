import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonYoshidaPinskerEntropyCovarianceV5_PZ37AZL
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic

/-! Genuine temporal random-scan contraction, from the certified Wilson
coupled kernels and the Dobrushin row bound. Use the maximum of the
coordinate mismatch probabilities, not an unproved column-sum bound.
The finite rate is 1-(1-q)/|S|. The rate-one generator identification
does not yet assert a volume-uniform Poincare or logarithmic Sobolev inequality. -/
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
local notation "Nbr" => p4Q2PZ37AZC_neighbors
local notation "C" => p4Q2PZ37AYU_influence
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Joint" => p4Q2PZ37AYY_joint
local notation "Scan" => p4Q2PZ37AZA_scan
local notation "Iter" => p4Q2PZ37AZA_iterate
local notation "Single" => p4Q2PZ37AYY_single
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AZM_mismatch (gamma : Measure P) (e : IE) : ℝ :=
  (gamma (Bad e)).toReal
local notation "V" => p4Q2PZ37AZM_mismatch

theorem p4Q2PZ37AZM_mismatch_bounds (gamma : Measure P) [IsProbabilityMeasure gamma]
    (e : IE) : 0 ≤ V gamma e ∧ V gamma e ≤ 1 := by
  exact p4Q2PZ37AZD_mismatch_bounds (⟨gamma,inferInstance⟩ : ProbabilityMeasure P) e

theorem p4Q2PZ37AZM_local_update_bound (beta : ℝ) (gamma : Measure P)
    [IsProbabilityMeasure gamma] (e : IE) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ f, V gamma f ≤ t) :
    V (gamma.bind (Joint beta {e})) e ≤ Q beta*t := by
  have hf : ∀ f ∈ Nbr e, ENNReal.ofReal (C beta e f) * gamma (Bad f) ≠ ∞ :=
    fun f _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top gamma (Bad f))
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hf)
    (p4Q2PZ37AZC_bind_local_bound beta e gamma)
  rw [ENNReal.toReal_sum hf] at hr
  calc
    _ ≤ ∑ f ∈ Nbr e, (ENNReal.ofReal (C beta e f) * gamma (Bad f)).toReal := hr
    _ = ∑ f ∈ Nbr e, C beta e f * V gamma f := by
      exact Finset.sum_congr rfl (fun f _ =>
        ENNReal.toReal_ofReal_mul _ _ (p4Q2PZ37AYU_influence_bound beta e f).1)
    _ ≤ ∑ f ∈ Nbr e, C beta e f * t :=
      Finset.sum_le_sum (fun f _ =>
        mul_le_mul_of_nonneg_left (h f) (p4Q2PZ37AYU_influence_bound beta e f).1)
    _ = (∑ f ∈ Nbr e, C beta e f)*t := by rw [Finset.sum_mul]
    _ ≤ Q beta*t := by
      apply mul_le_mul_of_nonneg_right _ ht
      exact p4Q2PZ37AYU_row_bound beta e (p4Q2PZ37AYE_support (p4Q2PZ37AYE_incident {e}))

theorem p4Q2PZ37AZM_other_update (beta : ℝ) (gamma : Measure P)
    (e f : IE) (hne : e ≠ f) :
    V (gamma.bind (Joint beta {f})) e = V gamma e := by
  unfold p4Q2PZ37AZM_mismatch
  rw [p4Q2PZ37AZC_bind_other_event beta e f hne gamma]

theorem p4Q2PZ37AZM_scan_average (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (e : IE) :
    V (gamma.bind (Scan beta S)) e =
      (S.card : ℝ)⁻¹ * ∑ f ∈ S, V (gamma.bind (Joint beta {f})) e := by
  have hf : ∀ f ∈ S, (gamma.bind (Joint beta {f})) (Bad e) ≠ ∞ := by
    intro f _
    letI := p4Q2PZ37AYZ_joint_bind_probability beta {f} gamma
    exact measure_ne_top _ _
  unfold p4Q2PZ37AZM_mismatch
  rw [p4Q2PZ37AZA_scan,if_pos hS,p4Q2PZ37AZA_mean_bind_right,
    p4Q2PZ37AZA_mean_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_sum hf]
  simp

theorem p4Q2PZ37AZM_scan_exterior (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (e : IE) (he : e ∉ S) :
    V (gamma.bind (Scan beta S)) e = V gamma e := by
  rw [p4Q2PZ37AZM_scan_average beta S hS gamma e]
  have hsum : (∑ f ∈ S, V (gamma.bind (Joint beta {f})) e) =
      ∑ f ∈ S, V gamma e := by
    apply Finset.sum_congr rfl
    intro f hf
    exact p4Q2PZ37AZM_other_update beta gamma e f (fun h => he (h ▸ hf))
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  rw [hsum,Finset.sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

def p4Q2PZ37AZM_rate (beta : ℝ) (S : Finset IE) : ℝ :=
  ((S.card : ℝ)-1+Q beta)/(S.card : ℝ)
local notation "Rate" => p4Q2PZ37AZM_rate

theorem p4Q2PZ37AZM_rate_bounds (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (hq : Q beta < 1) : 0 ≤ Rate beta S ∧ Rate beta S < 1 := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.one_le_card.mpr hS
  have hq0 := p4Q2PZ37AYV_rate_nonneg beta
  unfold p4Q2PZ37AZM_rate
  exact ⟨div_nonneg (by linarith) hn.le,(div_lt_iff₀ hn).2 (by linarith)⟩

theorem p4Q2PZ37AZM_rate_normalization (beta : ℝ) (S : Finset IE) (hS : S.Nonempty) :
    (S.card : ℝ)*(1-Rate beta S) = 1-Q beta := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  unfold p4Q2PZ37AZM_rate
  field_simp [hn]
  ring

theorem p4Q2PZ37AZM_scan_interior (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (gamma : Measure P) [IsProbabilityMeasure gamma] (e : IE) (he : e ∈ S)
    (t : ℝ) (ht : 0 ≤ t) (h : ∀ f, V gamma f ≤ t) :
    V (gamma.bind (Scan beta S)) e ≤ Rate beta S*t := by
  let u : IE → ℝ := fun f => V (gamma.bind (Joint beta {f})) e
  have hother : ∀ f ∈ S.erase e, u f ≤ t := by
    intro f hf
    rw [show u f = V gamma e from p4Q2PZ37AZM_other_update beta gamma e f
      (Finset.mem_erase.mp hf).1.symm]
    exact h e
  have hsum : (∑ f ∈ S.erase e, u f) ≤ ((S.erase e).card : ℝ)*t := by
    calc
      _ ≤ ∑ _f ∈ S.erase e, t := Finset.sum_le_sum hother
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have hself : u e ≤ Q beta*t :=
    p4Q2PZ37AZM_local_update_bound beta gamma e t ht h
  have hcard : ((S.erase e).card : ℝ)+1 = (S.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one he
  have htotal : (∑ f ∈ S, u f) ≤ ((S.card : ℝ)-1+Q beta)*t := by
    rw [← Finset.sum_erase_add S u he]
    calc
      _ ≤ ((S.erase e).card : ℝ)*t+Q beta*t := add_le_add hsum hself
      _ = _ := by rw [show ((S.erase e).card : ℝ) = (S.card : ℝ)-1 by linarith]; ring
  rw [p4Q2PZ37AZM_scan_average beta S hS gamma e]
  have hn : (0 : ℝ) ≤ S.card := by positivity
  calc
    _ ≤ (S.card : ℝ)⁻¹ * (((S.card : ℝ)-1+Q beta)*t) :=
      mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr hn)
    _ = _ := by unfold p4Q2PZ37AZM_rate; rw [div_eq_mul_inv]; ring

theorem p4Q2PZ37AZM_iterate_mismatch (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (gamma : Measure P) [IsProbabilityMeasure gamma]
    (hq : Q beta < 1) (hext : ∀ e ∉ S, V gamma e = 0) (n : ℕ) :
    (∀ e ∉ S, V (Iter beta S gamma n) e = 0) ∧
      (∀ e, V (Iter beta S gamma n) e ≤ (Rate beta S)^n) := by
  have hrate := p4Q2PZ37AZM_rate_bounds beta S hS hq
  induction n with
  | zero =>
    constructor
    · exact hext
    · intro e
      simpa only [p4Q2PZ37AZA_iterate,pow_zero] using
        (p4Q2PZ37AZM_mismatch_bounds gamma e).2
  | succ n ih =>
    let g := Iter beta S gamma n
    letI : IsProbabilityMeasure g := p4Q2PZ37AZA_iterate_probability beta S gamma n
    have hzero : ∀ e ∉ S, V (g.bind (Scan beta S)) e = 0 := by
      intro e he
      rw [p4Q2PZ37AZM_scan_exterior beta S hS g e he]
      exact ih.1 e he
    constructor
    · exact hzero
    · intro e
      change V (g.bind (Scan beta S)) e ≤ (Rate beta S)^(n+1)
      by_cases he : e ∈ S
      · calc
          _ ≤ Rate beta S * (Rate beta S)^n :=
            p4Q2PZ37AZM_scan_interior beta S hS g e he _ (pow_nonneg hrate.1 n) ih.2
          _ = _ := by rw [pow_succ]; ring
      · rw [hzero e he]
        exact pow_nonneg hrate.1 _

theorem p4Q2PZ37AZM_coupled_observable_decay (beta : ℝ) (S F : Finset IE)
    (hS : S.Nonempty) (gamma : Measure P) [IsProbabilityMeasure gamma]
    (hq : Q beta < 1) (hext : ∀ e ∉ S, V gamma e = 0) (n : ℕ)
    (O : Cfg → ℝ) (hc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ U, |O U| ≤ M) (hloc : Local F O) :
    |∫ p, O p.1-O p.2 ∂Iter beta S gamma n| ≤
      (2*M*(F.card : ℝ))*(Rate beta S)^n := by
  let g := Iter beta S gamma n
  letI : IsProbabilityMeasure g := p4Q2PZ37AZA_iterate_probability beta S gamma n
  let p : ProbabilityMeasure P := ⟨g,inferInstance⟩
  have hi (e : IE) : Integrable (p4Q2PZ37AZE_indicator M e) g := by
    unfold p4Q2PZ37AZE_indicator
    exact (integrable_const (2*M)).indicator (p4Q2PZ37AZC_bad_measurable e)
  have hs := integrable_finset_sum F (fun e _ => hi e)
  have hbnd := (p4Q2PZ37AZM_iterate_mismatch beta S hS gamma hq hext n).2
  have hd : Integrable (fun z : P => O z.1-O z.2) g :=
    ((hc.comp continuous_fst).sub (hc.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change |∫ z, O z.1-O z.2 ∂g| ≤ _
  calc
    _ ≤ ∫ z, |O z.1-O z.2| ∂g := abs_integral_le_integral_abs
    _ ≤ ∫ z, ∑ e ∈ F, p4Q2PZ37AZE_indicator M e z ∂g :=
      integral_mono_ae hd.abs hs
        (Eventually.of_forall (p4Q2PZ37AZE_point_bound F O M hM hb hloc))
    _ = ∑ e ∈ F, ∫ z, p4Q2PZ37AZE_indicator M e z ∂g :=
      integral_finset_sum F (fun e _ => hi e)
    _ = (2*M)*∑ e ∈ F, V g e := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => p4Q2PZ37AZE_indicator_integral M e p)
    _ ≤ (2*M)*∑ _e ∈ F, (Rate beta S)^n :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun e _ => hbnd e)) (by positivity)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

def p4Q2PZ37AZM_operator (beta : ℝ) (S : Finset IE) (f : Cfg → ℝ) (U : Cfg) : ℝ :=
  if S.Nonempty then (S.card : ℝ)⁻¹*∑ e ∈ S, R beta {e} f U else f U
local notation "Op" => p4Q2PZ37AZM_operator

theorem p4Q2PZ37AZM_operator_fst (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (f : Cfg → ℝ) (hf : Continuous f) (U W : Cfg) :
    (∫ z, f z.1 ∂Scan beta S (U,W)) = Op beta S f U := by
  rw [p4Q2PZ37AZA_scan,if_pos hS,p4Q2PZ37AZM_operator,if_pos hS]
  change (∫ z, f z.1 ∂p4Q2PZ37AZA_mean S (fun e => Joint beta {e} (U,W))) = _
  have hi : ∀ e ∈ S, Integrable (fun z : P => f z.1) (Joint beta {e} (U,W)) := by
    intro e _
    letI := (p4Q2PZ37AYY_joint_markov beta {e}).isProbabilityMeasure (U,W)
    exact (hf.comp continuous_fst).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [p4Q2PZ37AZA_mean_integral S _ _ hi,ENNReal.toReal_inv]
  simp only [ENNReal.toReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have hm := (p4Q2PZ37AYY_joint_marginals beta {e} (U,W)).1
  unfold p4Q2PZ37AZF_refresh
  rw [← hm]
  exact (integral_map_of_stronglyMeasurable measurable_fst hf.stronglyMeasurable).symm

theorem p4Q2PZ37AZM_generator_normalization (beta : ℝ) (S : Finset IE) (hS : S.Nonempty)
    (f : Cfg → ℝ) (U : Cfg) :
    p4Q2PZ37AZJ_generator beta S f U = (S.card : ℝ)*(Op beta S f U-f U) := by
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  rw [p4Q2PZ37AZJ_generator,p4Q2PZ37AZM_operator,if_pos hS,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,mul_sub,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_mismatch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_mismatch_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_local_update_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_other_update
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_scan_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_scan_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_rate_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_rate_normalization
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_scan_interior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_iterate_mismatch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_coupled_observable_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_operator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_operator_fst
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZM_generator_normalization
