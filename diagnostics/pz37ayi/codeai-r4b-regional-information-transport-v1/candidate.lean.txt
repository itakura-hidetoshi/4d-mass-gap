import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInformationDecayV5_PZ37AYH
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! Exact regional density transport for the genuine Wilson insertion
kernel. The two auxiliary configurations are restricted to their actual
finite link regions using product Haar preservation. All continuous joint test integrals are identified with the normalized
regional kernel density. The two regional marginal density factors are
transported exactly. Measure equality to tilted laws is a separate target. The regional density
KL integral agrees with AYH, with no new decay assumption. No
thermodynamic or continuum information limit is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Haar" => normalizedCompactHaar G
local notation "Patch" => p4Q2PZ37AXT_patch
local notation "K" => p4Q2PZ37AXV_kernel
local notation "W" => p4Q2PZ37AXV_weight
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "Eps" => p4Q2PZ37AXV_epsilon
local notation "QFaces" => p4Q2PZ37AXU_anchorFaces
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G

section Coordinates
variable {n : ℕ}
local notation "Cfg" => (Edge n → G)

def p4Q2PZ37AYI_restrict (D : Finset (Edge n)) (U : Cfg) : D → G :=
  fun e => U e
local notation "Restr" => p4Q2PZ37AYI_restrict

def p4Q2PZ37AYI_lift (D : Finset (Edge n)) (u : D → G) : Cfg :=
  fun e => if h : e ∈ D then u ⟨e,h⟩ else 1
local notation "Lift" => p4Q2PZ37AYI_lift

theorem p4Q2PZ37AYI_restrict_cont (D : Finset (Edge n)) : Continuous (Restr D) := by
  apply continuous_pi
  intro e
  exact continuous_apply (e : Edge n)

theorem p4Q2PZ37AYI_lift_cont (D : Finset (Edge n)) : Continuous (Lift D) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ D
  · simpa only [p4Q2PZ37AYI_lift,dif_pos he] using
      (continuous_apply (⟨e,he⟩ : D))
  · simp only [p4Q2PZ37AYI_lift,dif_neg he]
    exact continuous_const

def p4Q2PZ37AYI_haar (D : Finset (Edge n)) : Measure (D → G) :=
  Measure.pi (fun _ : D => Haar)

theorem p4Q2PZ37AYI_haar_probability (D : Finset (Edge n)) :
    IsProbabilityMeasure (p4Q2PZ37AYI_haar D) := by
  unfold p4Q2PZ37AYI_haar
  infer_instance

def p4Q2PZ37AYI_pair (D E : Finset (Edge n)) (p : Cfg × Cfg) : (D → G) × (E → G) :=
  (Restr D p.1,Restr E p.2)

theorem p4Q2PZ37AYI_pair_cont (D E : Finset (Edge n)) :
    Continuous (p4Q2PZ37AYI_pair D E) :=
  ((p4Q2PZ37AYI_restrict_cont D).comp continuous_fst).prodMk
    ((p4Q2PZ37AYI_restrict_cont E).comp continuous_snd)

def p4Q2PZ37AYI_projection (D E : Finset (Edge n)) (U : Cfg) : (D → G) × (E → G) :=
  (Restr D U,Restr E U)

theorem p4Q2PZ37AYI_projection_cont (D E : Finset (Edge n)) :
    Continuous (p4Q2PZ37AYI_projection D E) :=
  (p4Q2PZ37AYI_restrict_cont D).prodMk (p4Q2PZ37AYI_restrict_cont E)
end Coordinates

section Physical
variable {n : ℕ} [NeZero n]
local notation "Cfg" => (Edge n → G)
local notation "H" => (Measure.pi (fun _ : Edge n => Haar))
local notation "RH" => p4Q2PZ37AYI_haar
local notation "Restr" => p4Q2PZ37AYI_restrict
local notation "Lift" => p4Q2PZ37AYI_lift
local notation "Pair" => p4Q2PZ37AYI_pair
local notation "Proj" => p4Q2PZ37AYI_projection
local notation "Mu" => p4Q2PZ37AYA_gibbs
attribute [local instance] p4Q2PZ37AYI_haar_probability

theorem p4Q2PZ37AYI_restrict_preserving (D : Finset (Edge n)) :
    MeasurePreserving (Restr D) H (RH D) := by
  have hi : Function.Injective (fun e : D => (e : Edge n)) := Subtype.val_injective
  have hind : iIndepFun (fun q : Edge n => fun U : Cfg => U q) H :=
    iIndepFun_pi (μ := fun _ : Edge n => Haar)
      (X := fun _ : Edge n => (id : G → G)) (fun _ => measurable_id.aemeasurable)
  have hsub := iIndepFun.precomp hi hind
  have hm (e : D) : Measurable (fun U : Cfg => U e) := measurable_pi_apply _
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  unfold p4Q2PZ37AYI_restrict
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e : D => (hm e).aemeasurable)).mp hsub]
  unfold p4Q2PZ37AYI_haar
  congr 1
  funext e
  change (Measure.pi (fun _ : Edge n => Haar)).map (Function.eval (e : Edge n)) = Haar
  rw [Measure.pi_map_eval]
  simp

theorem p4Q2PZ37AYI_pair_preserving (D E : Finset (Edge n)) :
    MeasurePreserving (Pair D E) (Measure.prod H H) (Measure.prod (RH D) (RH E)) := by
  have hD := p4Q2PZ37AYI_restrict_preserving D
  have hE := p4Q2PZ37AYI_restrict_preserving E
  refine ⟨hD.measurable.prodMap hE.measurable,?_⟩
  change (Measure.prod H H).map (Prod.map (Restr D) (Restr E)) = _
  rw [← Measure.map_prod_map H H hD.measurable hE.measurable,hD.map_eq,hE.map_eq]

theorem p4Q2PZ37AYI_pair_integral (D E : Finset (Edge n))
    (f : (D → G) × (E → G) → ℝ) (hf : Continuous f) :
    (∫ p : Cfg × Cfg, f (Pair D E p) ∂(Measure.prod H H)) =
      ∫ p, f p ∂(Measure.prod (RH D) (RH E)) := by
  have h := p4Q2PZ37AYI_pair_preserving D E
  rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm

def p4Q2PZ37AYI_kernel (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg)
    (p : (D → G) × (E → G)) : ℝ :=
  K beta D E A (Lift D p.1) (Lift E p.2)
local notation "RK" => p4Q2PZ37AYI_kernel

theorem p4Q2PZ37AYI_kernel_factor (beta : ℝ) (D E : Finset (Edge n)) (A X Y : Cfg) :
    K beta D E A X Y = RK beta D E A (Pair D E (X,Y)) := by
  have h : p4Q2PZ37AXV_boundary D E A X Y =
      p4Q2PZ37AXV_boundary D E A (Lift D (Restr D X)) (Lift E (Restr E Y)) := by
    funext e
    by_cases he : e ∈ E
    · simp [p4Q2PZ37AXV_boundary,p4Q2PZ37AXT_patch,p4Q2PZ37AYI_lift,
        p4Q2PZ37AYI_restrict,he]
    · by_cases hd : e ∈ D
      · simp [p4Q2PZ37AXV_boundary,p4Q2PZ37AXT_patch,p4Q2PZ37AYI_lift,
          p4Q2PZ37AYI_restrict,he,hd]
      · simp [p4Q2PZ37AXV_boundary,p4Q2PZ37AXT_patch,he,hd]
  unfold p4Q2PZ37AYI_kernel p4Q2PZ37AXV_kernel
  change p4Q2PZ37AXV_partition beta _ (p4Q2PZ37AXV_boundary D E A X Y) =
    p4Q2PZ37AXV_partition beta _ (p4Q2PZ37AXV_boundary D E A
      (Lift D (Restr D X)) (Lift E (Restr E Y)))
  rw [h]

theorem p4Q2PZ37AYI_kernel_cont (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) : Continuous (RK beta D E A) := by
  have hD : Continuous (fun p : (D → G) × (E → G) => Lift D p.1) :=
    (p4Q2PZ37AYI_lift_cont D).comp continuous_fst
  have hE : Continuous (fun p : (D → G) × (E → G) => Lift E p.2) :=
    (p4Q2PZ37AYI_lift_cont E).comp continuous_snd
  have hPair : Continuous (fun p : (D → G) × (E → G) => (Lift D p.1,Lift E p.2)) :=
    hD.prodMk hE
  have hK : Continuous (fun p : Cfg × Cfg => K beta D E A p.1 p.2) :=
    p4Q2PZ37AXW_genuine_kernel_cont beta D E hDE A
  have compose (f : Cfg × Cfg → ℝ)
      (g : ((D → G) × (E → G)) → Cfg × Cfg)
      (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p => f (g p)) := by
    exact hf.comp hg
  unfold p4Q2PZ37AYI_kernel
  exact compose (fun q : Cfg × Cfg => K beta D E A q.1 q.2)
    (fun p : (D → G) × (E → G) => (Lift D p.1,Lift E p.2)) hK hPair

theorem p4Q2PZ37AYI_kernel_pos (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg)
    (p : (D → G) × (E → G)) : 0 < RK beta D E A p :=
  p4Q2PZ37AXV_kernel_pos beta D E A (Lift D p.1) (Lift E p.2)

def p4Q2PZ37AYI_mass (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg) : ℝ :=
  ∫ p, RK beta D E A p ∂(Measure.prod (RH D) (RH E))
def p4Q2PZ37AYI_left (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg) (x : D → G) : ℝ :=
  ∫ y, RK beta D E A (x,y) ∂(RH E)
def p4Q2PZ37AYI_right (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg) (y : E → G) : ℝ :=
  ∫ x, RK beta D E A (x,y) ∂(RH D)
local notation "RZ" => p4Q2PZ37AYI_mass
local notation "RL" => p4Q2PZ37AYI_left
local notation "RR" => p4Q2PZ37AYI_right

theorem p4Q2PZ37AYI_mass_transport (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    p4Q2PZ37AXW_mass H (fun p : Cfg × Cfg => K beta D E A p.1 p.2) = RZ beta D E A := by
  unfold p4Q2PZ37AXW_mass p4Q2PZ37AYI_mass
  calc
    _ = ∫ p : Cfg × Cfg, RK beta D E A (Pair D E p) ∂(Measure.prod H H) := by
      apply integral_congr_ae
      filter_upwards [] with p
      exact p4Q2PZ37AYI_kernel_factor beta D E A p.1 p.2
    _ = _ := p4Q2PZ37AYI_pair_integral D E _ (p4Q2PZ37AYI_kernel_cont beta D E hDE A)

theorem p4Q2PZ37AYI_left_transport (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A X : Cfg) :
    p4Q2PZ37AXW_left H (fun p : Cfg × Cfg => K beta D E A p.1 p.2) X =
      RL beta D E A (Restr D X) := by
  unfold p4Q2PZ37AXW_left p4Q2PZ37AYI_left
  have hm := p4Q2PZ37AYI_restrict_preserving E
  have hc : Continuous (fun y => RK beta D E A (Restr D X,y)) :=
    (p4Q2PZ37AYI_kernel_cont beta D E hDE A).comp (continuous_const.prodMk continuous_id)
  calc
    _ = ∫ Y, RK beta D E A (Restr D X,Restr E Y) ∂H := by
      apply integral_congr_ae
      filter_upwards [] with Y
      exact p4Q2PZ37AYI_kernel_factor beta D E A X Y
    _ = _ := by
      rw [← hm.map_eq]
      exact (integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable).symm

theorem p4Q2PZ37AYI_right_transport (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A Y : Cfg) :
    p4Q2PZ37AXW_right H (fun p : Cfg × Cfg => K beta D E A p.1 p.2) Y =
      RR beta D E A (Restr E Y) := by
  unfold p4Q2PZ37AXW_right p4Q2PZ37AYI_right
  have hm := p4Q2PZ37AYI_restrict_preserving D
  have hc : Continuous (fun x => RK beta D E A (x,Restr E Y)) :=
    (p4Q2PZ37AYI_kernel_cont beta D E hDE A).comp (continuous_id.prodMk continuous_const)
  calc
    _ = ∫ X, RK beta D E A (Restr D X,Restr E Y) ∂H := by
      apply integral_congr_ae
      filter_upwards [] with X
      exact p4Q2PZ37AYI_kernel_factor beta D E A X Y
    _ = _ := by
      rw [← hm.map_eq]
      exact (integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable).symm

theorem p4Q2PZ37AYI_normalizer (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    RZ beta D E A = ∫ U : Cfg, W beta U ∂H := by
  rw [← p4Q2PZ37AYI_mass_transport beta D E hDE A,
    p4Q2PZ37AXW_mass_iterated H _ (p4Q2PZ37AXW_genuine_kernel_cont beta D E hDE A)]
  exact (p4Q2PZ37AXV_joint_normalizer beta D E hDE A).symm

omit [NeZero n] in
theorem p4Q2PZ37AYI_projection_patch (D E : Finset (Edge n)) (hDE : Disjoint D E)
    (X Y Z : Cfg) : Proj D E (Patch D (Patch E Z Y) X) = Pair D E (X,Y) := by
  apply Prod.ext
  · funext e
    simp [p4Q2PZ37AYI_projection,p4Q2PZ37AYI_pair,p4Q2PZ37AYI_restrict,
      p4Q2PZ37AXT_patch,e.property]
  · funext e
    have hd : (e : Edge n) ∉ D := fun h => Finset.disjoint_left.mp hDE h e.property
    simp [p4Q2PZ37AYI_projection,p4Q2PZ37AYI_pair,p4Q2PZ37AYI_restrict,
      p4Q2PZ37AXT_patch,hd,e.property]

theorem p4Q2PZ37AYI_joint_insertion (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) (f : (D → G) × (E → G) → ℝ) (hf : Continuous f) :
    (∫ U, f (Proj D E U) * W beta U ∂H) =
      ∫ X, ∫ Y, f (Pair D E (X,Y)) * K beta D E A X Y ∂H ∂H := by
  let F := fun U : Cfg => f (Proj D E U) * W beta U
  have hF : Continuous F :=
    (hf.comp (p4Q2PZ37AYI_projection_cont D E)).mul (p4Q2PZ37AXV_weight_cont beta)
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
      f (Pair D E (X,Y)) * W beta (p4Q2PZ37AXT_freeze (p4Q2PZ37AXV_rest D E)
        (p4Q2PZ37AXV_boundary D E A X Y) Z) := by
    change f (Proj D E (Patch D (Patch E Z Y) X)) * W beta (Patch D (Patch E Z Y) X) = _
    rw [p4Q2PZ37AYI_projection_patch D E hDE X Y Z,
      p4Q2PZ37AXV_assemble_freeze D E hDE A X Y Z]
  simp_rw [hpoint]
  rw [integral_const_mul,← p4Q2PZ37AXV_kernel_freeze beta D E A X Y]

theorem p4Q2PZ37AYI_joint_moment (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) (f : (D → G) × (E → G) → ℝ) (hf : Continuous f) :
    (∫ U, f (Proj D E U) ∂(Mu n beta)) =
      (∫ p, f p * RK beta D E A p ∂(Measure.prod (RH D) (RH E))) / RZ beta D E A := by
  rw [p4Q2PZ37AYA_gibbs_integral]
  unfold p4Q2PZ37AXV_expectation
  rw [← p4Q2PZ37AYI_normalizer beta D E hDE A,
    p4Q2PZ37AYI_joint_insertion beta D E hDE A f hf]
  have hc : Continuous (fun p : Cfg × Cfg => f (Pair D E p)*K beta D E A p.1 p.2) :=
    (hf.comp (p4Q2PZ37AYI_pair_cont D E)).mul
      (p4Q2PZ37AXW_genuine_kernel_cont beta D E hDE A)
  rw [← integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  congr 1
  calc
    _ = ∫ p : Cfg × Cfg, f (Pair D E p)*RK beta D E A (Pair D E p) ∂(Measure.prod H H) := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [p4Q2PZ37AYI_kernel_factor beta D E A p.1 p.2]
    _ = _ := p4Q2PZ37AYI_pair_integral D E _ (hf.mul (p4Q2PZ37AYI_kernel_cont beta D E hDE A))

def p4Q2PZ37AYI_information (beta : ℝ) (D E : Finset (Edge n)) (A : Cfg) : ℝ :=
  ∫ p, (RK beta D E A p / RZ beta D E A) *
    Real.log ((RK beta D E A p / RZ beta D E A) /
      (RL beta D E A p.1 * RR beta D E A p.2 / (RZ beta D E A * RZ beta D E A)))
    ∂(Measure.prod (RH D) (RH E))

theorem p4Q2PZ37AYI_information_transport (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) :
    p4Q2PZ37AYH_wilson_information beta D E A = p4Q2PZ37AYI_information beta D E A := by
  let k := RK beta D E A
  let z := RZ beta D E A
  let l := RL beta D E A
  let r := RR beta D E A
  have hk : Continuous k := p4Q2PZ37AYI_kernel_cont beta D E hDE A
  have hz : 0 < z := by
    unfold z
    rw [p4Q2PZ37AYI_normalizer beta D E hDE A]
    exact p4Q2PZ37AXV_normalizer_pos (n := n) beta
  have hl : Continuous l := p4Q2PZ37AXW_continuous_parameter_integral (RH E) _ hk
  have hr : Continuous r := p4Q2PZ37AXW_continuous_parameter_integral (RH D) _
    (hk.comp (continuous_snd.prodMk continuous_fst))
  have hlp (x : D → G) : 0 < l x :=
    p4Q2PZ37AYH_positive_integral (RH E) (fun y => k (x,y))
      (hk.comp (continuous_const.prodMk continuous_id))
      (fun y => p4Q2PZ37AYI_kernel_pos beta D E A (x,y))
  have hrp (y : E → G) : 0 < r y :=
    p4Q2PZ37AYH_positive_integral (RH D) (fun x => k (x,y))
      (hk.comp (continuous_id.prodMk continuous_const))
      (fun x => p4Q2PZ37AYI_kernel_pos beta D E A (x,y))
  let J := fun p => k p/z
  let Q := fun p : (D → G) × (E → G) => l p.1*r p.2/(z*z)
  have hj : Continuous J := hk.div_const _
  have hq : Continuous Q := ((hl.comp continuous_fst).mul (hr.comp continuous_snd)).div_const _
  have hjp (p : (D → G) × (E → G)) : 0 < J p :=
    div_pos (p4Q2PZ37AYI_kernel_pos beta D E A p) hz
  have hqp (p : (D → G) × (E → G)) : 0 < Q p :=
    div_pos (mul_pos (hlp p.1) (hrp p.2)) (mul_pos hz hz)
  let F := fun p => J p * Real.log (J p/Q p)
  have hF : Continuous F := hj.mul ((hj.div hq (fun p => (hqp p).ne')).log
    (fun p => (div_pos (hjp p) (hqp p)).ne'))
  unfold p4Q2PZ37AYH_wilson_information p4Q2PZ37AYH_information
    p4Q2PZ37AYH_joint p4Q2PZ37AYH_product
  change _ = ∫ p, F p ∂(Measure.prod (RH D) (RH E))
  rw [← p4Q2PZ37AYI_pair_integral D E F hF]
  apply integral_congr_ae
  filter_upwards [] with p
  dsimp only [F,J,Q,k,z,l,r]
  rw [p4Q2PZ37AYI_mass_transport beta D E hDE A,
    p4Q2PZ37AYI_left_transport beta D E hDE A,
    p4Q2PZ37AYI_right_transport beta D E hDE A,
    p4Q2PZ37AYI_kernel_factor beta D E A p.1 p.2]
  rfl

theorem p4Q2PZ37AYI_information_exponential (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (A : Cfg)
    (d : ℕ) (hsep : Sep D E d) :
    0 ≤ p4Q2PZ37AYI_information beta D E A ∧
      p4Q2PZ37AYI_information beta D E A ≤
        (4*((QFaces D).card : ℝ)*(alpha/21))^2 *
          Real.exp (4*((QFaces D).card : ℝ)*(alpha/21))*Real.exp (-2*eta*(d : ℝ)) := by
  rw [← p4Q2PZ37AYI_information_transport beta D E hDE A]
  exact ⟨(p4Q2PZ37AYH_wilson_information_bound beta eta alpha ha he hb D E hDE A d hsep).1,
    p4Q2PZ37AYH_wilson_information_exponential beta eta alpha ha he hb D E hDE A d hsep⟩
end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_restrict_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_lift_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_haar_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_pair_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_projection_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_restrict_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_pair_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_pair_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_kernel_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_kernel_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_kernel_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_mass_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_left_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_right_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_normalizer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_projection_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_joint_insertion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_joint_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_information
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_information_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYI_information_exponential
