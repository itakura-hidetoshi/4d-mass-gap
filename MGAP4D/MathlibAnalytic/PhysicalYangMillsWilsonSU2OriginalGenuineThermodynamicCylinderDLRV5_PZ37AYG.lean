import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineIntegerConditionalHaarTransportV5_PZ37AYF
import Mathlib.Tactic

/-! Genuine thermodynamic DLR integral identities for continuous cylinder
observables. The infinite conditional operator is exactly AYF's normalized
finite-region Haar integral. For all real beta, any convergent subsequence
of the actual periodic AYA laws has the identity against every continuous
exterior cylinder observable. The common limit can additionally inherit
AYB's strong-coupling clustering bound. No measurable-kernel extension
to arbitrary bounded measurable observables or continuum limit is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter Set
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Edge" => PeriodicHypercubicEdge
local notation "InfCfg" => (IE → G)
local notation "Red" => integerHypercubicEdgeToPeriodic
local notation "Width" => p4Q2PZ37AXY_width
local notation "Extend" => p4Q2PZ37AXY_extend
local notation "Pull" => p4Q2PZ37AXY_pullback
local notation "Local" => p4Q2PZ37AXY_local
local notation "Law" => p4Q2PZ37AYA_law
local notation "Nu" => p4Q2PZ37AYA_push
local notation "Mu" => p4Q2PZ37AYA_gibbs
local notation "IK" => p4Q2PZ37AYF_conditional
local notation "KL" => p4Q2PZ37AYD_conditional
local notation "IPatch" => p4Q2PZ37AYF_patch
local notation "IAv" => p4Q2PZ37AYF_average
local notation "IW" => p4Q2PZ37AYF_weight
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Supp" => p4Q2PZ37AYE_support
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "IL1" => p4Q2PZ37AXZ_integerL1
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

theorem p4Q2PZ37AYG_conditional_exterior (beta : ℝ) (D : Finset IE)
    (f : InfCfg → ℝ) (A B : InfCfg) (h : ∀ e, e ∉ D → A e = B e) :
    IK beta D f A = IK beta D f B := by
  have hp (x : D → G) : IPatch D A x = IPatch D B x := by
    funext e
    by_cases he : e ∈ D
    · simp [p4Q2PZ37AYF_patch,he]
    · simp [p4Q2PZ37AYF_patch,he,h e he]
  have ha (v : InfCfg → ℝ) : IAv D v A = IAv D v B := by
    unfold p4Q2PZ37AYF_average
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hp x]
  unfold p4Q2PZ37AYF_conditional
  rw [ha (fun U => f U * IW beta D U),ha (IW beta D)]

theorem p4Q2PZ37AYG_conditional_one (beta : ℝ) (D : Finset IE) (A : InfCfg) :
    IK beta D (fun _ => 1) A = 1 := by
  unfold p4Q2PZ37AYF_conditional
  simp only [one_mul]
  exact div_self (p4Q2PZ37AYF_normalizer_pos beta D A).ne'

theorem p4Q2PZ37AYG_conditional_nonneg (beta : ℝ) (D : Finset IE)
    (f : InfCfg → ℝ) (hf : ∀ U, 0 ≤ f U) (A : InfCfg) : 0 ≤ IK beta D f A := by
  unfold p4Q2PZ37AYF_conditional
  apply div_nonneg
  · unfold p4Q2PZ37AYF_average
    apply integral_nonneg
    intro x
    exact mul_nonneg (hf _) (Real.exp_pos _).le
  · exact (p4Q2PZ37AYF_normalizer_pos beta D A).le

theorem p4Q2PZ37AYG_conditional_local (beta : ℝ) (D E : Finset IE)
    (f : InfCfg → ℝ) (hf : Local E f) :
    Local ((E ∪ Supp (Inc D)) \ D) (IK beta D f) := by
  let S := E ∪ Supp (Inc D)
  have hfS : Local S f := fun U V h =>
    hf U V (fun e he => h e (Finset.mem_union_left _ he))
  have hwS : Local S (IW beta D) := fun U V h =>
    p4Q2PZ37AYF_weight_local beta D U V (fun e he => h e (Finset.mem_union_right _ he))
  have hm : Local S (fun U => f U * IW beta D U) := by
    intro U V h
    change f U * IW beta D U = f V * IW beta D V
    rw [hfS U V h,hwS U V h]
  intro U V h
  unfold p4Q2PZ37AYF_conditional
  rw [p4Q2PZ37AYF_average_local D S (fun A => f A * IW beta D A) hm U V h,
    p4Q2PZ37AYF_average_local D S (IW beta D) hwS U V h]

theorem p4Q2PZ37AYG_exterior_pullback (n : ℕ) (D T : Finset IE)
    (hDT : Disjoint D T) (hn : Width (D ∪ T) < n)
    (g : InfCfg → ℝ) (hg : Local T g)
    (A B : Edge n → G) (h : ∀ q, q ∉ D.image (Red n) → A q = B q) :
    Pull n g A = Pull n g B := by
  have hd := p4Q2PZ37AXY_image_disjoint n D T hDT hn
  apply p4Q2PZ37AXY_pullback_depends n T g hg A B
  intro q hq
  apply h q
  intro hqD
  exact Finset.disjoint_left.mp hd hqD hq

theorem p4Q2PZ37AYG_push_moment (n : ℕ) [NeZero n] (beta : ℝ)
    (v : InfCfg → ℝ) (hv : Continuous v) :
    (∫ A, v A ∂(Nu n beta)) = ∫ U, Pull n v U ∂(Mu n beta) := by
  rw [p4Q2PZ37AYA_push_integral n beta v hv,
    p4Q2PZ37AYA_gibbs_integral n beta (Pull n v)]

theorem p4Q2PZ37AYG_eventual_identity (beta : ℝ) (D E T : Finset IE)
    (hDT : Disjoint D T) (f g : InfCfg → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hfe : Local E f) (hgt : Local T g) :
    ∀ᶠ k : ℕ in atTop,
      (∫ A, g A * IK beta D f A ∂(Nu (k+1) beta)) =
        ∫ A, g A * f A ∂(Nu (k+1) beta) := by
  have hk := p4Q2PZ37AYF_eventual_conditional_reduce beta D E f hf hfe
  have hwidth : ∀ᶠ k : ℕ in atTop, Width (D ∪ T) < k+1 := by
    apply eventually_atTop.2
    exact ⟨Width (D ∪ T),fun k hk => by omega⟩
  filter_upwards [hk,hwidth] with k hK hw
  rw [p4Q2PZ37AYG_push_moment (k+1) beta (fun A => g A * IK beta D f A)
      (hg.mul (p4Q2PZ37AYF_conditional_cont beta D f hf)),
    p4Q2PZ37AYG_push_moment (k+1) beta (fun A => g A*f A) (hg.mul hf)]
  calc
    _ = ∫ U, Pull (k+1) g U * KL beta (D.image (Red (k+1))) (Pull (k+1) f) U
        ∂(Mu (k+1) beta) := by
      apply integral_congr_ae
      filter_upwards [] with U
      change g (Extend (k+1) U) * IK beta D f (Extend (k+1) U) = _
      rw [hK U]
      rfl
    _ = ∫ U, Pull (k+1) g U * Pull (k+1) f U ∂(Mu (k+1) beta) :=
      p4Q2PZ37AYD_local_identity beta (D.image (Red (k+1))) (Pull (k+1) g)
        (Pull (k+1) f) (p4Q2PZ37AXY_pullback_continuous (k+1) g hg)
        (p4Q2PZ37AXY_pullback_continuous (k+1) f hf)
        (p4Q2PZ37AYG_exterior_pullback (k+1) D T hDT hw g hgt)
    _ = _ := rfl

theorem p4Q2PZ37AYG_limit_identity (beta : ℝ)
    (mu : ProbabilityMeasure InfCfg) (phi : ℕ → ℕ) (hmono : StrictMono phi)
    (hlim : Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu))
    (D E T : Finset IE) (hDT : Disjoint D T) (f g : InfCfg → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hfe : Local E f) (hgt : Local T g) :
    (∫ A, g A * IK beta D f A ∂(mu : Measure InfCfg)) =
      ∫ A, g A * f A ∂(mu : Measure InfCfg) := by
  have hL := p4Q2PZ37AYB_moment_tendsto beta mu phi hlim
    (fun A => g A * IK beta D f A) (hg.mul (p4Q2PZ37AYF_conditional_cont beta D f hf))
  have hR := p4Q2PZ37AYB_moment_tendsto beta mu phi hlim
    (fun A => g A*f A) (hg.mul hf)
  have heq := hmono.tendsto_atTop.eventually
    (p4Q2PZ37AYG_eventual_identity beta D E T hDT f g hf hg hfe hgt)
  exact tendsto_nhds_unique_of_eventuallyEq hL hR heq

def p4Q2PZ37AYG_cylinderDLR (beta : ℝ) (mu : ProbabilityMeasure InfCfg) : Prop :=
  ∀ (D E T : Finset IE), Disjoint D T → ∀ (f g : InfCfg → ℝ),
    Continuous f → Continuous g → Local E f → Local T g →
    (∫ A, g A * IK beta D f A ∂(mu : Measure InfCfg)) =
      ∫ A, g A * f A ∂(mu : Measure InfCfg)

theorem p4Q2PZ37AYG_limit_cylinderDLR (beta : ℝ)
    (mu : ProbabilityMeasure InfCfg) (phi : ℕ → ℕ) (hmono : StrictMono phi)
    (hlim : Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu)) :
    p4Q2PZ37AYG_cylinderDLR beta mu := by
  intro D E T hDT f g hf hg hfe hgt
  exact p4Q2PZ37AYG_limit_identity beta mu phi hmono hlim D E T hDT f g hf hg hfe hgt

theorem p4Q2PZ37AYG_cylinderDLR_exists (beta : ℝ) :
    ∃ mu : ProbabilityMeasure InfCfg, ∃ phi : ℕ → ℕ,
      StrictMono phi ∧ Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu) ∧
        p4Q2PZ37AYG_cylinderDLR beta mu := by
  obtain ⟨mu,phi,hmono,hlim⟩ := p4Q2PZ37AYB_weak_subsequence_exists beta
  exact ⟨mu,phi,hmono,hlim,p4Q2PZ37AYG_limit_cylinderDLR beta mu phi hmono hlim⟩

theorem p4Q2PZ37AYG_clustered_cylinderDLR_exists (beta eta alpha : ℝ)
    (ha : 0 < alpha) (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha) :
    ∃ mu : ProbabilityMeasure InfCfg, ∃ phi : ℕ → ℕ,
      StrictMono phi ∧ Tendsto (fun j => Law beta (phi j)) atTop (𝓝 mu) ∧
      p4Q2PZ37AYG_cylinderDLR beta mu ∧
      ∀ (D E : Finset IE), Disjoint D E → ∀ d : ℕ,
        (∀ e ∈ D, ∀ f ∈ E, 2*d+2 ≤ IL1 e f) →
        ∀ (f g : InfCfg → ℝ), Continuous f → Continuous g →
        Local D f → Local E g → ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
        (∀ U, |f U| ≤ M) → (∀ U, |g U| ≤ N) →
        |(∫ U, f U*g U ∂(mu : Measure InfCfg))-
          (∫ U, f U ∂(mu : Measure InfCfg))*(∫ U, g U ∂(mu : Measure InfCfg))| ≤
          M*N*(24*(D.card : ℝ)*(alpha/21))*Real.exp (24*(D.card : ℝ)*(alpha/21))*
            Real.exp (-eta*(d : ℝ)) := by
  obtain ⟨mu,phi,hmono,hlim,hcluster⟩ :=
    p4Q2PZ37AYB_clustered_limit_exists beta eta alpha ha he hb
  exact ⟨mu,phi,hmono,hlim,p4Q2PZ37AYG_limit_cylinderDLR beta mu phi hmono hlim,hcluster⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_conditional_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_conditional_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_conditional_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_conditional_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_exterior_pullback
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_push_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_eventual_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_limit_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_cylinderDLR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_limit_cylinderDLR
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_cylinderDLR_exists
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYG_clustered_cylinderDLR_exists
