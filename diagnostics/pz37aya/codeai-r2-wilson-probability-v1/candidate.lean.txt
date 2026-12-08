import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineCofinalPeriodicPlaquetteSeparationV5_PZ37AXZ
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Tactic

/-! Genuine finite-volume Wilson probability measures and their periodic
pushforwards on the common infinite integer-lattice SU(2) field space.
The density and real expectations are exactly AXV's normalized Haar weight.
No independent infinite-volume measure, DLR condition or scaling limit is assumed. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Edge" => PeriodicHypercubicEdge
local notation "Cfg" => fun n : ℕ => (Edge n → G)
local notation "InfCfg" => (IE → G)
local notation "Extend" => p4Q2PZ37AXY_extend
local notation "Pull" => p4Q2PZ37AXY_pullback
local notation "Ex" => p4Q2PZ37AXV_expectation
local notation "W" => p4Q2PZ37AXV_weight
local notation "Local" => p4Q2PZ37AXY_local
local notation "IL1" => p4Q2PZ37AXZ_integerL1
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "Haar" => normalizedCompactHaar G
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G

def p4Q2PZ37AYA_haar (n : ℕ) [NeZero n] : Measure (Cfg n) :=
  Measure.pi (fun _ : Edge n => Haar)
local notation "H" => p4Q2PZ37AYA_haar

theorem p4Q2PZ37AYA_haar_probability (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (H n) := by
  unfold p4Q2PZ37AYA_haar
  infer_instance

def p4Q2PZ37AYA_exponent (n : ℕ) [NeZero n] (beta : ℝ) (U : Cfg n) : ℝ :=
  -beta * p4Q2PZ37AWJ_action U
local notation "ExpArg" => p4Q2PZ37AYA_exponent

theorem p4Q2PZ37AYA_exp_weight (n : ℕ) [NeZero n] (beta : ℝ) (U : Cfg n) :
    Real.exp (ExpArg n beta U) = W beta U := rfl

theorem p4Q2PZ37AYA_weight_integrable (n : ℕ) [NeZero n] (beta : ℝ) :
    Integrable (fun U : Cfg n => W beta U) (H n) := by
  letI := p4Q2PZ37AYA_haar_probability n
  exact (p4Q2PZ37AXV_weight_cont beta).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def p4Q2PZ37AYA_gibbs (n : ℕ) [NeZero n] (beta : ℝ) : Measure (Cfg n) :=
  (H n).tilted (ExpArg n beta)
local notation "Mu" => p4Q2PZ37AYA_gibbs

theorem p4Q2PZ37AYA_gibbs_probability (n : ℕ) [NeZero n] (beta : ℝ) :
    IsProbabilityMeasure (Mu n beta) := by
  letI := p4Q2PZ37AYA_haar_probability n
  unfold p4Q2PZ37AYA_gibbs
  exact MeasureTheory.isProbabilityMeasure_tilted (p4Q2PZ37AYA_weight_integrable n beta)

theorem p4Q2PZ37AYA_gibbs_density (n : ℕ) [NeZero n] (beta : ℝ) :
    Mu n beta = (H n).withDensity
      (fun U => ENNReal.ofReal (W beta U / (∫ V, W beta V ∂(H n)))) := rfl

theorem p4Q2PZ37AYA_gibbs_integral (n : ℕ) [NeZero n] (beta : ℝ)
    (f : Cfg n → ℝ) : (∫ U, f U ∂(Mu n beta)) = Ex beta f := by
  unfold p4Q2PZ37AYA_gibbs
  rw [MeasureTheory.integral_tilted]
  change (∫ U, (W beta U / (∫ V, W beta V ∂(H n))) • f U ∂(H n)) = _
  simp only [smul_eq_mul]
  have h : (fun U : Cfg n => W beta U / (∫ V, W beta V ∂(H n)) * f U) =
      (fun U => (f U * W beta U) / (∫ V, W beta V ∂(H n))) := by
    funext U
    ring
  rw [h, integral_div]
  rfl

theorem p4Q2PZ37AYA_extend_measurable (n : ℕ) : Measurable (Extend n) := by
  apply measurable_pi_lambda
  intro e
  exact measurable_pi_apply (integerHypercubicEdgeToPeriodic n e)

def p4Q2PZ37AYA_push (n : ℕ) [NeZero n] (beta : ℝ) : Measure InfCfg :=
  Measure.map (Extend n) (Mu n beta)
local notation "Nu" => p4Q2PZ37AYA_push

theorem p4Q2PZ37AYA_push_probability (n : ℕ) [NeZero n] (beta : ℝ) :
    IsProbabilityMeasure (Nu n beta) := by
  letI := p4Q2PZ37AYA_gibbs_probability n beta
  exact Measure.isProbabilityMeasure_map (p4Q2PZ37AYA_extend_measurable n).aemeasurable

theorem p4Q2PZ37AYA_push_integral (n : ℕ) [NeZero n] (beta : ℝ)
    (f : InfCfg → ℝ) (hf : Continuous f) :
    (∫ U, f U ∂(Nu n beta)) = Ex beta (Pull n f) := by
  unfold p4Q2PZ37AYA_push
  rw [integral_map (p4Q2PZ37AYA_extend_measurable n).aemeasurable hf.aestronglyMeasurable]
  exact p4Q2PZ37AYA_gibbs_integral n beta (Pull n f)

def p4Q2PZ37AYA_law (beta : ℝ) (k : ℕ) : ProbabilityMeasure InfCfg :=
  ⟨Nu (k+1) beta, p4Q2PZ37AYA_push_probability (k+1) beta⟩

theorem p4Q2PZ37AYA_law_tight (beta : ℝ) :
    IsTightMeasureSet (Set.range (fun k : ℕ => (p4Q2PZ37AYA_law beta k : Measure InfCfg))) :=
  IsTightMeasureSet.of_compactSpace

theorem p4Q2PZ37AYA_law_covariance (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset IE) (hDE : Disjoint D E) (d : ℕ)
    (hsep : ∀ e ∈ D, ∀ f ∈ E, 2*d+2 ≤ IL1 e f)
    (f g : InfCfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Local D f) (hge : Local E g)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfB : ∀ U, |f U| ≤ M) (hgB : ∀ U, |g U| ≤ N) :
    ∀ᶠ k : ℕ in atTop,
      |(∫ U, f U*g U ∂(Nu (k+1) beta))-
        (∫ U, f U ∂(Nu (k+1) beta))*(∫ U, g U ∂(Nu (k+1) beta))| ≤
        M*N*(24*(D.card : ℝ)*(alpha/21))*Real.exp (24*(D.card : ℝ)*(alpha/21))*
          Real.exp (-eta*(d : ℝ)) := by
  filter_upwards [p4Q2PZ37AXZ_cofinal_covariance beta eta alpha ha he hb D E hDE d hsep
    f g hf hg hfd hge M N hM hN hfB hgB] with k hk
  rw [p4Q2PZ37AYA_push_integral (k+1) beta (fun U => f U*g U) (hf.mul hg),
      p4Q2PZ37AYA_push_integral (k+1) beta f hf,
      p4Q2PZ37AYA_push_integral (k+1) beta g hg]
  exact hk

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_haar_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_exponent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_exp_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_weight_integrable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_gibbs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_gibbs_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_gibbs_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_gibbs_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_extend_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_push
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_push_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_push_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_law
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_law_tight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYA_law_covariance
