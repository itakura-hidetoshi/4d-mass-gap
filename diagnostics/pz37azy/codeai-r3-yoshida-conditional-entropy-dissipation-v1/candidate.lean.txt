import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonEntropyMixingCoefficientEnvelopesV5_PZ37AZX
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Genuine finite Wilson block entropy and logarithmic heat-bath dissipation.
Use the actual AZF refresh, AYY fixed-exterior Gibbs measure and AZJ generator.
Strictly positive continuous densities with a common positive lower bound
ensure finite logarithmic integrals. The local balance uses stationarity,
and the dissipation comparison uses the scalar logarithm tangent bound.
No approximate tensorization, MLSI, full semigroup or physical gap is asserted. -/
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
local notation "R" => p4Q2PZ37AZF_refresh
local notation "Single" => p4Q2PZ37AYY_single
local notation "Gen" => p4Q2PZ37AZJ_generator
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

def p4Q2PZ37AZY_phi (x : ℝ) : ℝ := x * Real.log x
local notation "Phi" => p4Q2PZ37AZY_phi

theorem p4Q2PZ37AZY_log_tangent (x m : ℝ) (hx : 0 < x) (hm : 0 < m) :
    m * (Real.log x - Real.log m) ≤ x - m := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hm)
  rw [Real.log_div hx.ne' hm.ne'] at h
  calc
    _ ≤ m * (x/m-1) := mul_le_mul_of_nonneg_left h hm.le
    _ = m*(x/m)-m := by ring
    _ = x-m := by rw [mul_comm m (x/m),div_mul_cancel₀ _ hm.ne']

theorem p4Q2PZ37AZY_phi_tangent (x m : ℝ) (hx : 0 < x) (hm : 0 < m) :
    Phi m + (1 + Real.log m)*(x-m) ≤ Phi x := by
  have h := p4Q2PZ37AZY_log_tangent m x hm hx
  unfold p4Q2PZ37AZY_phi
  nlinarith only [h]

theorem p4Q2PZ37AZY_phi_cont (f : Cfg → ℝ) (hf : Continuous f)
    (hfpos : ∀ U, 0 < f U) : Continuous (fun U => Phi (f U)) :=
  hf.mul (hf.log (fun U => (hfpos U).ne'))

theorem p4Q2PZ37AZY_refresh_lower (beta : ℝ) (D : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) (a : ℝ) (ha : ∀ U, a ≤ f U) (U : Cfg) :
    a ≤ R beta D f U := by
  letI := p4Q2PZ37AYY_single_probability beta D U
  have hi : Integrable f (Single beta D U) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change a ≤ ∫ V, f V ∂Single beta D U
  calc
    a = ∫ _ : Cfg, a ∂Single beta D U := by simp
    _ ≤ _ := integral_mono (integrable_const a) hi ha

def p4Q2PZ37AZY_entropy (mu : Measure Cfg) (f : Cfg → ℝ) : ℝ :=
  (∫ U, Phi (f U) ∂mu) - Phi (∫ U, f U ∂mu)
local notation "Ent" => p4Q2PZ37AZY_entropy

def p4Q2PZ37AZY_blockEntropy (beta : ℝ) (D : Finset IE) (f : Cfg → ℝ)
    (U : Cfg) : ℝ :=
  R beta D (fun V => Phi (f V)) U - Phi (R beta D f U)
local notation "BE" => p4Q2PZ37AZY_blockEntropy

theorem p4Q2PZ37AZY_blockEntropy_cont (beta : ℝ) (D : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ f U) : Continuous (BE beta D f) := by
  have hp : ∀ U, 0 < f U := fun U => ha.trans_le (hlo U)
  have hr := p4Q2PZ37AZF_refresh_cont beta D f hf
  have hpr : ∀ U, 0 < R beta D f U :=
    fun U => ha.trans_le (p4Q2PZ37AZY_refresh_lower beta D f hf a hlo U)
  exact (p4Q2PZ37AZF_refresh_cont beta D _ (p4Q2PZ37AZY_phi_cont f hf hp)).sub
    (p4Q2PZ37AZY_phi_cont _ hr hpr)

theorem p4Q2PZ37AZY_blockEntropy_is_entropy (beta : ℝ) (D : Finset IE)
    (f : Cfg → ℝ) (U : Cfg) :
    BE beta D f U = Ent (Single beta D U) f := by
  rfl

theorem p4Q2PZ37AZY_blockEntropy_nonneg (beta : ℝ) (D : Finset IE)
    (f : Cfg → ℝ) (hf : Continuous f) (a : ℝ) (ha : 0 < a)
    (hlo : ∀ U, a ≤ f U) (U : Cfg) : 0 ≤ BE beta D f U := by
  let mu := Single beta D U
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta D U
  let m := R beta D f U
  have hm : 0 < m := ha.trans_le (p4Q2PZ37AZY_refresh_lower beta D f hf a hlo U)
  have hp : ∀ V, 0 < f V := fun V => ha.trans_le (hlo V)
  have hi : Integrable f mu :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hphi : Integrable (fun V => Phi (f V)) mu :=
    (p4Q2PZ37AZY_phi_cont f hf hp).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun V => f V-m) mu := hi.sub (integrable_const m)
  have hl : Integrable (fun V => (1+Real.log m)*(f V-m)) mu := hs.const_mul _
  have h : (∫ V, Phi m + (1+Real.log m)*(f V-m) ∂mu) ≤
      ∫ V, Phi (f V) ∂mu :=
    integral_mono ((integrable_const (Phi m)).add hl) hphi
      (fun V => p4Q2PZ37AZY_phi_tangent (f V) m (hp V) hm)
  have hmean : (∫ V, f V ∂mu) = m := rfl
  have hc : (∫ _ : Cfg, m ∂mu) = m := by simp
  have hc' : (∫ _ : Cfg, Phi m ∂mu) = Phi m := by simp
  rw [integral_add (integrable_const _) hl,integral_const_mul,
    integral_sub hi (integrable_const m),hmean,hc,hc',sub_self,mul_zero,add_zero] at h
  exact sub_nonneg.mpr h

theorem p4Q2PZ37AZY_entropy_drop (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ f U) :
    Ent (Single beta S A) f - Ent (Single beta S A) (R beta D f) =
      ∫ U, BE beta D f U ∂Single beta S A := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  have hp : ∀ U, 0 < f U := fun U => ha.trans_le (hlo U)
  have hr := p4Q2PZ37AZF_refresh_cont beta D f hf
  have hpr : ∀ U, 0 < R beta D f U :=
    fun U => ha.trans_le (p4Q2PZ37AZY_refresh_lower beta D f hf a hlo U)
  have hphi := p4Q2PZ37AZY_phi_cont f hf hp
  have hri : Integrable (fun U => Phi (R beta D f U)) (Single beta S A) :=
    (p4Q2PZ37AZY_phi_cont _ hr hpr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AZY_entropy p4Q2PZ37AZY_blockEntropy
  rw [integral_sub (p4Q2PZ37AZF_refresh_integrable beta D S A _ hphi) hri,
    p4Q2PZ37AZF_refresh_invariance beta D S hDS A _ hphi,
    p4Q2PZ37AZF_refresh_invariance beta D S hDS A f hf]
  ring

def p4Q2PZ37AZY_blockDissipation (beta : ℝ) (D S : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) : ℝ :=
  ∫ U, (f U - R beta D f U)*Real.log (f U) ∂Single beta S A
local notation "BD" => p4Q2PZ37AZY_blockDissipation

theorem p4Q2PZ37AZY_blockDissipation_ge (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ f U) :
    (∫ U, BE beta D f U ∂Single beta S A) ≤ BD beta D S A f := by
  let mu := Single beta S A
  letI : IsProbabilityMeasure mu := p4Q2PZ37AYY_single_probability beta S A
  have hp : ∀ U, 0 < f U := fun U => ha.trans_le (hlo U)
  have hr := p4Q2PZ37AZF_refresh_cont beta D f hf
  have hpr : ∀ U, 0 < R beta D f U :=
    fun U => ha.trans_le (p4Q2PZ37AZY_refresh_lower beta D f hf a hlo U)
  have hphi := p4Q2PZ37AZY_phi_cont f hf hp
  have hrphi := p4Q2PZ37AZY_phi_cont _ hr hpr
  have hi : Integrable f mu :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hri : Integrable (R beta D f) mu :=
    hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun U => Phi (f U)) mu :=
    hphi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun U => Phi (R beta D f U)) mu :=
    hrphi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : Integrable (fun U => (f U - R beta D f U)*Real.log (f U)) mu :=
    ((hf.sub hr).mul (hf.log (fun U => (hp U).ne'))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (U : Cfg) :
      Phi (f U) - Phi (R beta D f U) ≤
        (f U - R beta D f U)*Real.log (f U) + (f U - R beta D f U) := by
    have ht := p4Q2PZ37AZY_log_tangent (f U) (R beta D f U) (hp U) (hpr U)
    unfold p4Q2PZ37AZY_phi
    nlinarith only [ht]
  have h : (∫ U, Phi (f U) - Phi (R beta D f U) ∂mu) ≤
      ∫ U, (f U - R beta D f U)*Real.log (f U) + (f U - R beta D f U) ∂mu :=
    integral_mono (h1.sub h2) (hd.add (hi.sub hri)) hpoint
  have hm : (∫ U, R beta D f U ∂mu) = ∫ U, f U ∂mu :=
    p4Q2PZ37AZF_refresh_invariance beta D S hDS A f hf
  have hs : Integrable (fun U => f U - R beta D f U) mu := hi.sub hri
  have hsplit :
      (∫ U, (f U - R beta D f U)*Real.log (f U) + (f U - R beta D f U) ∂mu) =
        (∫ U, (f U - R beta D f U)*Real.log (f U) ∂mu) +
          (∫ U, f U - R beta D f U ∂mu) :=
    integral_add hd hs
  have hz : (∫ U, f U - R beta D f U ∂mu) = 0 := by
    rw [integral_sub hi hri,hm,sub_self]
  rw [integral_sub h1 h2,hsplit,hz,add_zero] at h
  unfold p4Q2PZ37AZY_blockEntropy p4Q2PZ37AZY_blockDissipation
  rw [integral_sub (p4Q2PZ37AZF_refresh_integrable beta D S A _ hphi) h2,
    p4Q2PZ37AZF_refresh_invariance beta D S hDS A _ hphi]
  exact h

def p4Q2PZ37AZY_dissipation (beta : ℝ) (S : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) : ℝ :=
  ∑ e ∈ S, BD beta {e} S A f
local notation "DE" => p4Q2PZ37AZY_dissipation

theorem p4Q2PZ37AZY_dissipation_generator (beta : ℝ) (S : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ f U) :
    DE beta S A f = ∫ U, -(Gen beta S f U * Real.log (f U)) ∂Single beta S A := by
  letI := p4Q2PZ37AYY_single_probability beta S A
  have hlog : Continuous (fun U => Real.log (f U)) :=
    hf.log (fun U => (ha.trans_le (hlo U)).ne')
  have hi (e : IE) : Integrable (fun U => (f U - R beta {e} f U)*Real.log (f U))
      (Single beta S A) :=
    ((hf.sub (p4Q2PZ37AZF_refresh_cont beta {e} f hf)).mul hlog).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AZY_dissipation p4Q2PZ37AZY_blockDissipation
  rw [← integral_finset_sum S (fun e _ => hi e)]
  apply integral_congr_ae
  filter_upwards [] with U
  unfold p4Q2PZ37AZJ_generator
  rw [Finset.sum_mul,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem p4Q2PZ37AZY_dissipation_ge_localEntropy (beta : ℝ) (S : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ f U) :
    (∑ e ∈ S, ∫ U, BE beta {e} f U ∂Single beta S A) ≤ DE beta S A f := by
  unfold p4Q2PZ37AZY_dissipation
  exact Finset.sum_le_sum (fun e he => p4Q2PZ37AZY_blockDissipation_ge
    beta {e} S (Finset.singleton_subset_iff.mpr he) A f hf a ha hlo)

theorem p4Q2PZ37AZY_dissipation_nonneg (beta : ℝ) (S : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f)
    (a : ℝ) (ha : 0 < a) (hlo : ∀ U, a ≤ f U) :
    0 ≤ DE beta S A f := by
  exact (Finset.sum_nonneg (fun e _ => integral_nonneg
    (p4Q2PZ37AZY_blockEntropy_nonneg beta {e} f hf a ha hlo))).trans
      (p4Q2PZ37AZY_dissipation_ge_localEntropy beta S A f hf a ha hlo)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_phi
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_log_tangent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_phi_tangent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_phi_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_refresh_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_blockEntropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_blockEntropy_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_blockEntropy_is_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_blockEntropy_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_entropy_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_blockDissipation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_blockDissipation_ge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_dissipation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_dissipation_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_dissipation_ge_localEntropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AZY_dissipation_nonneg
