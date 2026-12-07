import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineVolumeUniformAnchoredClusterResponseV5_PZ37AXU
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-! Genuine local observable insertion by product Haar resampling.
The joint marginal kernel is the actual mixed-boundary Wilson partition,
not a new activity or an assumed Gibbs density. Disjoint finite physical
edge supports permit exact independent Haar resampling before integration
of the remaining edges. AXU controls the four-point cross ratio of this
positive kernel. This leaf does not assert a Gibbs covariance estimate
or a thermodynamic or continuum limit. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Haar" => normalizedCompactHaar G
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Mu" => p4Q2PZ37AWH_measure
local notation "Patch" => p4Q2PZ37AXT_patch
local notation "Freeze" => p4Q2PZ37AXT_freeze
local notation "Depends" => p4Q2PZ37AWO_depends
local notation "LP" => p4Q2PZ37AXT_logPartition
local notation "ML" => p4Q2PZ37AXT_mixedLog
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "QFaces" => p4Q2PZ37AXU_anchorFaces
local notation "Threshold" => p4Q2PZ37AWX_threshold

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AWH_link_probability p4Q2PZ37AWH_measure_probability

variable {n : ℕ} [NeZero n]
local notation "Cfg" => (Edge n → G)
local notation "H" => (Measure.pi (fun _ : Edge n => Haar))

section ProductHaar

omit [NeZero n] in
theorem p4Q2PZ37AXV_patch_cont {X : Type*} [TopologicalSpace X]
    (D : Finset (Edge n)) (f g : X → Cfg) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => Patch D (f x) (g x)) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ D
  · simpa only [p4Q2PZ37AXT_patch,if_pos he] using (continuous_apply e).comp hg
  · simpa only [p4Q2PZ37AXT_patch,if_neg he] using (continuous_apply e).comp hf

theorem p4Q2PZ37AXV_resample_preserving (D : Finset (Edge n)) :
    MeasurePreserving (fun x : Cfg × Cfg => Patch D x.2 x.1) (Measure.prod H H) H := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow G G (Edge n)
  have he : MeasurePreserving e (Measure.pi (fun _ : Edge n => Measure.prod Haar Haar)) (Measure.prod H H) :=
    measurePreserving_arrowProdEquivProdArrow G G (Edge n) (fun _ => Haar) (fun _ => Haar)
  have hs : MeasurePreserving
      (fun x : Edge n → G × G => fun i => if i ∈ D then (x i).1 else (x i).2)
      (Measure.pi (fun _ : Edge n => Measure.prod Haar Haar)) H := by
    apply measurePreserving_pi (fun _ : Edge n => Measure.prod Haar Haar) (fun _ : Edge n => Haar)
      (f := fun i (p : G × G) => if i ∈ D then p.1 else p.2)
    intro i
    by_cases hi : i ∈ D
    · simpa only [if_pos hi] using (measurePreserving_fst (μ := Haar) (ν := Haar))
    · simpa only [if_neg hi] using (measurePreserving_snd (μ := Haar) (ν := Haar))
  exact hs.comp (MeasurePreserving.symm e he)

theorem p4Q2PZ37AXV_integral_resample (D : Finset (Edge n)) (f : Cfg → ℝ)
    (hf : Continuous f) :
    (∫ U, f U ∂H) = ∫ X, ∫ Y, f (Patch D Y X) ∂H ∂H := by
  have hm := p4Q2PZ37AXV_resample_preserving D
  have hi : (∫ U, f U ∂H) = ∫ p : Cfg × Cfg, f (Patch D p.2 p.1) ∂(Measure.prod H H) := by
    simpa only [hm.map_eq] using (integral_map (μ := Measure.prod H H) (f := f) hm.measurable.aemeasurable hf.aestronglyMeasurable)
  rw [hi]
  apply integral_prod
  exact (hf.comp (p4Q2PZ37AXV_patch_cont D Prod.snd Prod.fst continuous_snd continuous_fst)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def p4Q2PZ37AXV_rest (D E : Finset (Edge n)) : Finset (Edge n) :=
  Finset.univ \ (D ∪ E)
local notation "Rest" => p4Q2PZ37AXV_rest

def p4Q2PZ37AXV_boundary (D E : Finset (Edge n)) (A X Y : Cfg) : Cfg :=
  Patch E (Patch D A X) Y
local notation "Bdry" => p4Q2PZ37AXV_boundary

theorem p4Q2PZ37AXV_assemble_freeze (D E : Finset (Edge n)) (hDE : Disjoint D E)
    (A X Y Z : Cfg) : Patch D (Patch E Z Y) X = Freeze (Rest D E) (Bdry D E A X Y) Z := by
  funext e
  by_cases hd : e ∈ D
  · have he : e ∉ E := fun h => Finset.disjoint_left.mp hDE hd h
    simp [p4Q2PZ37AXV_rest,p4Q2PZ37AXV_boundary,p4Q2PZ37AXT_patch,p4Q2PZ37AXT_freeze,hd,he]
  · by_cases he : e ∈ E
    · simp [p4Q2PZ37AXV_rest,p4Q2PZ37AXV_boundary,p4Q2PZ37AXT_patch,p4Q2PZ37AXT_freeze,hd,he]
    · simp [p4Q2PZ37AXV_rest,p4Q2PZ37AXT_patch,p4Q2PZ37AXT_freeze,hd,he]

omit [NeZero n] in
theorem p4Q2PZ37AXV_observable_left (D E : Finset (Edge n)) (f : Cfg → ℝ)
    (hf : Depends D f) (X Y Z : Cfg) : f (Patch D (Patch E Z Y) X) = f X := by
  apply hf
  intro e he
  simp [p4Q2PZ37AXT_patch,he]

omit [NeZero n] in
theorem p4Q2PZ37AXV_observable_right (D E : Finset (Edge n)) (hDE : Disjoint D E)
    (g : Cfg → ℝ) (hg : Depends E g) (X Y Z : Cfg) :
    g (Patch D (Patch E Z Y) X) = g Y := by
  apply hg
  intro e he
  have hd : e ∉ D := fun h => Finset.disjoint_left.mp hDE h he
  simp [p4Q2PZ37AXT_patch,hd,he]

end ProductHaar

section GenuineKernel
local notation "Rest" => p4Q2PZ37AXV_rest
local notation "Bdry" => p4Q2PZ37AXV_boundary

def p4Q2PZ37AXV_weight (beta : ℝ) (U : Cfg) : ℝ :=
  Real.exp (-beta * p4Q2PZ37AWJ_action U)
local notation "W" => p4Q2PZ37AXV_weight

theorem p4Q2PZ37AXV_weight_cont (beta : ℝ) : Continuous (p4Q2PZ37AXV_weight (n := n) beta) := by
  have h : Continuous (fun U : Cfg => p4Q2PZ37AWJ_action U) := by
    simp_rw [p4Q2PZ37AWJ_action_eq]
    exact continuous_const.sub p4Q2PZ37AWJ_total_cont
  exact Real.continuous_exp.comp (continuous_const.mul h)

def p4Q2PZ37AXV_partition (beta : ℝ) (S : Finset (Edge n)) (A : Cfg) : ℝ :=
  ∫ U, W beta U ∂Mu S A
local notation "Zp" => p4Q2PZ37AXV_partition

theorem p4Q2PZ37AXV_partition_pos (beta : ℝ) (S : Finset (Edge n)) (A : Cfg) :
    0 < Zp beta S A := by
  unfold p4Q2PZ37AXV_partition p4Q2PZ37AXV_weight
  apply integral_exp_pos
  exact (p4Q2PZ37AXV_weight_cont beta).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37AXV_partition_log (beta : ℝ) (S : Finset (Edge n)) (A : Cfg) :
    Real.log (Zp beta S A) = LP beta S A := rfl

def p4Q2PZ37AXV_kernel (beta : ℝ) (D E : Finset (Edge n)) (A X Y : Cfg) : ℝ :=
  Zp beta (Rest D E) (Bdry D E A X Y)
local notation "K" => p4Q2PZ37AXV_kernel

theorem p4Q2PZ37AXV_kernel_pos (beta : ℝ) (D E : Finset (Edge n)) (A X Y : Cfg) :
    0 < K beta D E A X Y :=
  p4Q2PZ37AXV_partition_pos beta (Rest D E) (Bdry D E A X Y)

theorem p4Q2PZ37AXV_kernel_freeze (beta : ℝ) (D E : Finset (Edge n)) (A X Y : Cfg) :
    K beta D E A X Y = ∫ Z, W beta (Freeze (Rest D E) (Bdry D E A X Y) Z) ∂H := by
  unfold p4Q2PZ37AXV_kernel p4Q2PZ37AXV_partition
  exact p4Q2PZ37AXT_integral_freeze (Rest D E) (Bdry D E A X Y) (W beta)
    (p4Q2PZ37AXV_weight_cont beta)

theorem p4Q2PZ37AXV_joint_insertion (beta : ℝ) (D E : Finset (Edge n)) (hDE : Disjoint D E)
    (A : Cfg) (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Depends D f) (hge : Depends E g) :
    (∫ U, (f U * g U) * W beta U ∂H) =
      ∫ X, ∫ Y, (f X * g Y) * K beta D E A X Y ∂H ∂H := by
  let F := fun U : Cfg => (f U * g U) * W beta U
  have hF : Continuous F := (hf.mul hg).mul (p4Q2PZ37AXV_weight_cont beta)
  change (∫ U, F U ∂H) = _
  rw [p4Q2PZ37AXV_integral_resample D F hF]
  apply integral_congr_ae
  filter_upwards [] with X
  have hc : Continuous (fun Y => F (Patch D Y X)) :=
    hF.comp (p4Q2PZ37AXV_patch_cont D id (fun _ => X) continuous_id continuous_const)
  rw [p4Q2PZ37AXV_integral_resample E _ hc]
  apply integral_congr_ae
  filter_upwards [] with Y
  have hpoint (Z : Cfg) : F (Patch D (Patch E Z Y) X) =
      (f X * g Y) * W beta (Freeze (Rest D E) (Bdry D E A X Y) Z) := by
    change (f (Patch D (Patch E Z Y) X) * g (Patch D (Patch E Z Y) X)) *
      W beta (Patch D (Patch E Z Y) X) = _
    rw [p4Q2PZ37AXV_observable_left D E f hfd X Y Z,
      p4Q2PZ37AXV_observable_right D E hDE g hge X Y Z,
      p4Q2PZ37AXV_assemble_freeze D E hDE A X Y Z]
  simp_rw [hpoint]
  rw [integral_const_mul,← p4Q2PZ37AXV_kernel_freeze beta D E A X Y]

theorem p4Q2PZ37AXV_joint_normalizer (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    (∫ U, W beta U ∂H) = ∫ X, ∫ Y, K beta D E A X Y ∂H ∂H := by
  have h := p4Q2PZ37AXV_joint_insertion beta D E hDE A (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    continuous_const continuous_const (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  simpa only [one_mul] using h

def p4Q2PZ37AXV_expectation (beta : ℝ) (f : Cfg → ℝ) : ℝ :=
  (∫ U, f U * W beta U ∂H) / (∫ U, W beta U ∂H)
local notation "Ex" => p4Q2PZ37AXV_expectation

theorem p4Q2PZ37AXV_normalizer_pos (beta : ℝ) :
    0 < (∫ U : Cfg, W beta U ∂H) := by
  let A : Cfg := fun _ => 1
  have h := p4Q2PZ37AXV_partition_pos beta Finset.univ A
  unfold p4Q2PZ37AXV_partition at h
  rw [p4Q2PZ37AWH_measure_univ A] at h
  exact h

theorem p4Q2PZ37AXV_expectation_one (beta : ℝ) : p4Q2PZ37AXV_expectation (n := n) beta (fun _ => 1) = 1 := by
  unfold p4Q2PZ37AXV_expectation
  simp only [one_mul]
  exact div_self (p4Q2PZ37AXV_normalizer_pos (n := n) beta).ne'

theorem p4Q2PZ37AXV_joint_expectation (beta : ℝ) (D E : Finset (Edge n)) (hDE : Disjoint D E)
    (A : Cfg) (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Depends D f) (hge : Depends E g) :
    Ex beta (fun U => f U * g U) =
      (∫ X, ∫ Y, (f X * g Y) * K beta D E A X Y ∂H ∂H) /
        (∫ X, ∫ Y, K beta D E A X Y ∂H ∂H) := by
  unfold p4Q2PZ37AXV_expectation
  rw [p4Q2PZ37AXV_joint_insertion beta D E hDE A f g hf hg hfd hge,
    p4Q2PZ37AXV_joint_normalizer beta D E hDE A]

theorem p4Q2PZ37AXV_left_expectation (beta : ℝ) (D E : Finset (Edge n)) (hDE : Disjoint D E)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) (hfd : Depends D f) :
    Ex beta f =
      (∫ X, ∫ Y, f X * K beta D E A X Y ∂H ∂H) /
        (∫ X, ∫ Y, K beta D E A X Y ∂H ∂H) := by
  simpa only [mul_one] using
    p4Q2PZ37AXV_joint_expectation beta D E hDE A f (fun _ => (1 : ℝ))
      hf continuous_const hfd (fun _ _ _ => rfl)

theorem p4Q2PZ37AXV_right_expectation (beta : ℝ) (D E : Finset (Edge n)) (hDE : Disjoint D E)
    (A : Cfg) (g : Cfg → ℝ) (hg : Continuous g) (hge : Depends E g) :
    Ex beta g =
      (∫ X, ∫ Y, g Y * K beta D E A X Y ∂H ∂H) /
        (∫ X, ∫ Y, K beta D E A X Y ∂H ∂H) := by
  simpa only [one_mul] using
    p4Q2PZ37AXV_joint_expectation beta D E hDE A (fun _ => (1 : ℝ)) g
      continuous_const hg (fun _ _ _ => rfl) hge

end GenuineKernel

section CrossRatio
local notation "Rest" => p4Q2PZ37AXV_rest
local notation "Bdry" => p4Q2PZ37AXV_boundary
local notation "K" => p4Q2PZ37AXV_kernel

omit [NeZero n] in
theorem p4Q2PZ37AXV_replace_left (D E : Finset (Edge n)) (hDE : Disjoint D E)
    (A X X' Y : Cfg) : Patch D (Bdry D E A X' Y) X = Bdry D E A X Y := by
  funext e
  by_cases hd : e ∈ D
  · have he : e ∉ E := fun h => Finset.disjoint_left.mp hDE hd h
    simp [p4Q2PZ37AXV_boundary,p4Q2PZ37AXT_patch,hd,he]
  · simp [p4Q2PZ37AXV_boundary,p4Q2PZ37AXT_patch,hd]

omit [NeZero n] in
theorem p4Q2PZ37AXV_replace_right (D E : Finset (Edge n)) (A X Y Y' : Cfg) :
    Patch E (Bdry D E A X Y') Y = Bdry D E A X Y := by
  funext e
  by_cases he : e ∈ E <;> simp [p4Q2PZ37AXV_boundary,p4Q2PZ37AXT_patch,he]

def p4Q2PZ37AXV_epsilon (alpha eta : ℝ) (D : Finset (Edge n)) (d : ℕ) : ℝ :=
  (4 * (((QFaces D).card : ℝ) * (alpha/21))) * Real.exp (-eta * (d : ℝ))
local notation "Eps" => p4Q2PZ37AXV_epsilon

theorem p4Q2PZ37AXV_epsilon_nonneg (alpha eta : ℝ) (ha : 0 ≤ alpha)
    (D : Finset (Edge n)) (d : ℕ) : 0 ≤ Eps alpha eta D d := by
  unfold p4Q2PZ37AXV_epsilon
  positivity

theorem p4Q2PZ37AXV_log_cross (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (A X X' Y Y' : Cfg)
    (d : ℕ) (hsep : Sep D E d) :
    |Real.log (K beta D E A X Y) - Real.log (K beta D E A X Y') -
      Real.log (K beta D E A X' Y) + Real.log (K beta D E A X' Y')| ≤ Eps alpha eta D d := by
  have h := p4Q2PZ37AXU_mixed_log_anchored_bound beta eta alpha ha he hb
    (Rest D E) D E (Bdry D E A X' Y') X Y d hsep
  unfold p4Q2PZ37AXT_mixedLog at h
  rw [p4Q2PZ37AXV_replace_left D E hDE A X X' Y',
    p4Q2PZ37AXV_replace_right D E A X Y Y',
    p4Q2PZ37AXV_replace_right D E A X' Y Y'] at h
  simpa only [p4Q2PZ37AXV_kernel,p4Q2PZ37AXV_partition_log,p4Q2PZ37AXV_epsilon] using h

theorem p4Q2PZ37AXV_cross_upper (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (A X X' Y Y' : Cfg)
    (d : ℕ) (hsep : Sep D E d) :
    K beta D E A X Y * K beta D E A X' Y' ≤
      Real.exp (Eps alpha eta D d) * (K beta D E A X Y' * K beta D E A X' Y) := by
  have h := (abs_le.mp (p4Q2PZ37AXV_log_cross beta eta alpha ha he hb D E hDE A X X' Y Y' d hsep)).2
  have hp (U V : Cfg) := p4Q2PZ37AXV_kernel_pos beta D E A U V
  calc
    _ = Real.exp (Real.log (K beta D E A X Y) + Real.log (K beta D E A X' Y')) := by
      rw [Real.exp_add,Real.exp_log (hp X Y),Real.exp_log (hp X' Y')]
    _ ≤ Real.exp (Eps alpha eta D d + (Real.log (K beta D E A X Y') + Real.log (K beta D E A X' Y))) :=
      Real.exp_le_exp.mpr (by linarith only [h])
    _ = _ := by rw [Real.exp_add,Real.exp_add,Real.exp_log (hp X Y'),Real.exp_log (hp X' Y)]

theorem p4Q2PZ37AXV_cross_difference (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (A X X' Y Y' : Cfg)
    (d : ℕ) (hsep : Sep D E d) :
    |K beta D E A X Y * K beta D E A X' Y' - K beta D E A X Y' * K beta D E A X' Y| ≤
      (Real.exp (Eps alpha eta D d)-1) *
        (K beta D E A X Y * K beta D E A X' Y' + K beta D E A X Y' * K beta D E A X' Y) := by
  let a := K beta D E A X Y * K beta D E A X' Y'
  let b := K beta D E A X Y' * K beta D E A X' Y
  let c := Real.exp (Eps alpha eta D d)
  have h1 : a ≤ c*b :=
    p4Q2PZ37AXV_cross_upper beta eta alpha ha he hb D E hDE A X X' Y Y' d hsep
  have h2 : b ≤ c*a :=
    p4Q2PZ37AXV_cross_upper beta eta alpha ha he hb D E hDE A X X' Y' Y d hsep
  have ha0 : 0 ≤ a := mul_nonneg (p4Q2PZ37AXV_kernel_pos beta D E A X Y).le
    (p4Q2PZ37AXV_kernel_pos beta D E A X' Y').le
  have hb0 : 0 ≤ b := mul_nonneg (p4Q2PZ37AXV_kernel_pos beta D E A X Y').le
    (p4Q2PZ37AXV_kernel_pos beta D E A X' Y).le
  have hc : 1 ≤ c := by
    change 1 ≤ Real.exp (Eps alpha eta D d)
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (p4Q2PZ37AXV_epsilon_nonneg alpha eta ha.le D d)
  change |a-b| ≤ (c-1)*(a+b)
  apply abs_le.mpr
  constructor
  · have h := mul_nonneg (sub_nonneg.mpr hc) hb0
    nlinarith only [h2,h]
  · have h := mul_nonneg (sub_nonneg.mpr hc) ha0
    nlinarith only [h1,h]

end CrossRatio
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_patch_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_resample_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_integral_resample
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_rest
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_assemble_freeze
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_observable_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_observable_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_weight_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_partition_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_partition_log
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_kernel_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_kernel_freeze
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_joint_insertion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_joint_normalizer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_expectation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_normalizer_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_expectation_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_joint_expectation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_left_expectation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_right_expectation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_replace_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_replace_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_epsilon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_epsilon_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_log_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_cross_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXV_cross_difference
