import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineThermodynamicWeakSubsequenceLimitV5_PZ37AYB
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Genuine finite-volume conditional Wilson averages on the actual periodic
physical links. The conditional weight is the same AXV weight and the
ambient Gibbs law is precisely AYA. The exterior is fixed by patching.
This proves finite-volume integral identities, not an infinite-volume
DLR specification or a continuum limit. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Patch" => p4Q2PZ37AXT_patch
local notation "W" => p4Q2PZ37AXV_weight
local notation "Mu" => p4Q2PZ37AYA_gibbs
local notation "Zp" => p4Q2PZ37AXV_partition
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
variable {n : ℕ} [NeZero n]
local notation "Cfg" => (Edge n → G)
local notation "H" => p4Q2PZ37AYA_haar n

def p4Q2PZ37AYC_average (D : Finset (Edge n)) (f : Cfg → ℝ) (A : Cfg) : ℝ :=
  ∫ V, f (Patch D A V) ∂H
local notation "Av" => p4Q2PZ37AYC_average

theorem p4Q2PZ37AYC_average_cont (D : Finset (Edge n)) (f : Cfg → ℝ)
    (hf : Continuous f) : Continuous (Av D f) := by
  letI := p4Q2PZ37AYA_haar_probability n
  have hc : Continuous (fun p : Cfg × Cfg => f (Patch D p.1 p.2)) :=
    hf.comp (p4Q2PZ37AXV_patch_cont D Prod.fst Prod.snd continuous_fst continuous_snd)
  have h := continuous_parametric_integral_of_continuous (μ := H)
    (f := fun A V : Cfg => f (Patch D A V)) hc (isCompact_univ : IsCompact (Set.univ : Set Cfg))
  simpa only [setIntegral_univ, p4Q2PZ37AYC_average] using h

theorem p4Q2PZ37AYC_average_exterior (D : Finset (Edge n)) (f : Cfg → ℝ)
    (A B : Cfg) (h : ∀ e, e ∉ D → A e = B e) : Av D f A = Av D f B := by
  unfold p4Q2PZ37AYC_average
  apply integral_congr_ae
  filter_upwards [] with V
  apply congrArg f
  funext e
  by_cases he : e ∈ D
  · simp [p4Q2PZ37AXT_patch,he]
  · simp [p4Q2PZ37AXT_patch,he,h e he]

theorem p4Q2PZ37AYC_average_mul_exterior (D : Finset (Edge n)) (g f : Cfg → ℝ)
    (hg : ∀ A B : Cfg, (∀ e, e ∉ D → A e = B e) → g A = g B)
    (A : Cfg) : Av D (fun U => g U*f U) A = g A * Av D f A := by
  unfold p4Q2PZ37AYC_average
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with V
  have h : g (Patch D A V) = g A := by
    apply hg
    intro e he
    simp [p4Q2PZ37AXT_patch,he]
  rw [h]

theorem p4Q2PZ37AYC_average_integral (D : Finset (Edge n)) (f : Cfg → ℝ)
    (hf : Continuous f) : (∫ U, Av D f U ∂H) = ∫ U, f U ∂H := by
  have h := p4Q2PZ37AXV_integral_resample (Finset.univ \ D) f hf
  change (∫ U, f U ∂H) = ∫ A, ∫ V, f (Patch (Finset.univ \ D) V A) ∂H ∂H at h
  rw [h]
  unfold p4Q2PZ37AYC_average
  apply integral_congr_ae
  filter_upwards [] with A
  apply integral_congr_ae
  filter_upwards [] with V
  apply congrArg f
  funext e
  by_cases he : e ∈ D <;> simp [p4Q2PZ37AXT_patch,he]

theorem p4Q2PZ37AYC_normalizer_eq (beta : ℝ) (D : Finset (Edge n)) (A : Cfg) :
    Av D (fun U => W beta U) A = Zp beta D A := by
  exact (p4Q2PZ37AXT_integral_freeze D A (fun U => W beta U)
    (p4Q2PZ37AXV_weight_cont beta)).symm

theorem p4Q2PZ37AYC_normalizer_pos (beta : ℝ) (D : Finset (Edge n)) (A : Cfg) :
    0 < Av D (fun U => W beta U) A := by
  rw [p4Q2PZ37AYC_normalizer_eq]
  exact p4Q2PZ37AXV_partition_pos beta D A

def p4Q2PZ37AYC_conditional (beta : ℝ) (D : Finset (Edge n)) (f : Cfg → ℝ)
    (A : Cfg) : ℝ :=
  Av D (fun U => f U*W beta U) A / Av D (fun U => W beta U) A
local notation "K" => p4Q2PZ37AYC_conditional

theorem p4Q2PZ37AYC_conditional_cont (beta : ℝ) (D : Finset (Edge n))
    (f : Cfg → ℝ) (hf : Continuous f) : Continuous (K beta D f) := by
  unfold p4Q2PZ37AYC_conditional
  exact (p4Q2PZ37AYC_average_cont D _ (hf.mul (p4Q2PZ37AXV_weight_cont beta))).div
    (p4Q2PZ37AYC_average_cont D _ (p4Q2PZ37AXV_weight_cont beta))
    (fun A => (p4Q2PZ37AYC_normalizer_pos beta D A).ne')

theorem p4Q2PZ37AYC_conditional_exterior (beta : ℝ) (D : Finset (Edge n))
    (f : Cfg → ℝ) (A B : Cfg) (h : ∀ e, e ∉ D → A e = B e) :
    K beta D f A = K beta D f B := by
  unfold p4Q2PZ37AYC_conditional
  rw [p4Q2PZ37AYC_average_exterior D _ A B h,
    p4Q2PZ37AYC_average_exterior D _ A B h]

theorem p4Q2PZ37AYC_conditional_one (beta : ℝ) (D : Finset (Edge n)) (A : Cfg) :
    K beta D (fun _ => 1) A = 1 := by
  unfold p4Q2PZ37AYC_conditional
  simp only [one_mul]
  exact div_self (p4Q2PZ37AYC_normalizer_pos beta D A).ne'

theorem p4Q2PZ37AYC_conditional_nonneg (beta : ℝ) (D : Finset (Edge n))
    (f : Cfg → ℝ) (hf : ∀ U, 0 ≤ f U) (A : Cfg) :
    0 ≤ K beta D f A := by
  apply div_nonneg
  · unfold p4Q2PZ37AYC_average
    apply integral_nonneg
    intro V
    exact mul_nonneg (hf _) (Real.exp_pos _).le
  · exact (p4Q2PZ37AYC_normalizer_pos beta D A).le

theorem p4Q2PZ37AYC_conditional_mul_exterior (beta : ℝ) (D : Finset (Edge n))
    (g f : Cfg → ℝ)
    (hg : ∀ A B : Cfg, (∀ e, e ∉ D → A e = B e) → g A = g B)
    (A : Cfg) : K beta D (fun U => g U*f U) A = g A * K beta D f A := by
  unfold p4Q2PZ37AYC_conditional
  simp only [mul_assoc]
  rw [p4Q2PZ37AYC_average_mul_exterior D g (fun U => f U*W beta U) hg A,
    mul_div_assoc]

theorem p4Q2PZ37AYC_conditional_weighted_average (beta : ℝ) (D : Finset (Edge n))
    (f : Cfg → ℝ) (A : Cfg) :
    Av D (fun U => K beta D f U * W beta U) A =
      Av D (fun U => f U*W beta U) A := by
  rw [p4Q2PZ37AYC_average_mul_exterior D (K beta D f) _
    (p4Q2PZ37AYC_conditional_exterior beta D f) A]
  unfold p4Q2PZ37AYC_conditional
  exact div_mul_cancel₀ _ (p4Q2PZ37AYC_normalizer_pos beta D A).ne'

theorem p4Q2PZ37AYC_conditional_invariant (beta : ℝ) (D : Finset (Edge n))
    (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ U, K beta D f U ∂(Mu n beta)) = ∫ U, f U ∂(Mu n beta) := by
  rw [p4Q2PZ37AYA_gibbs_integral n beta (K beta D f),
    p4Q2PZ37AYA_gibbs_integral n beta f]
  unfold p4Q2PZ37AXV_expectation
  have hw := p4Q2PZ37AXV_weight_cont (n := n) beta
  have hk := p4Q2PZ37AYC_conditional_cont beta D f hf
  change (∫ U, K beta D f U*W beta U ∂H) / (∫ U, W beta U ∂H) =
    (∫ U, f U*W beta U ∂H) / (∫ U, W beta U ∂H)
  rw [← p4Q2PZ37AYC_average_integral D (fun U => K beta D f U*W beta U) (hk.mul hw),
    ← p4Q2PZ37AYC_average_integral D (fun U => f U*W beta U) (hf.mul hw)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with A
  exact p4Q2PZ37AYC_conditional_weighted_average beta D f A

theorem p4Q2PZ37AYC_conditional_identity (beta : ℝ) (D : Finset (Edge n))
    (g f : Cfg → ℝ) (hg : Continuous g) (hf : Continuous f)
    (hext : ∀ A B : Cfg, (∀ e, e ∉ D → A e = B e) → g A = g B) :
    (∫ U, g U * K beta D f U ∂(Mu n beta)) =
      ∫ U, g U*f U ∂(Mu n beta) := by
  calc
    _ = ∫ U, K beta D (fun V => g V*f V) U ∂(Mu n beta) := by
      apply integral_congr_ae
      filter_upwards [] with U
      exact (p4Q2PZ37AYC_conditional_mul_exterior beta D g f hext U).symm
    _ = _ := p4Q2PZ37AYC_conditional_invariant beta D _ (hg.mul hf)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_average_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_average_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_average_mul_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_average_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_normalizer_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_normalizer_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_conditional
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_conditional_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_conditional_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_conditional_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_conditional_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_conditional_mul_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_conditional_weighted_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_conditional_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYC_conditional_identity
