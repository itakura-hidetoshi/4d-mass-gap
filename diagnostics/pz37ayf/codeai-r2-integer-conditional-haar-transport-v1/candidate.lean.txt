import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineIntegerLocalWilsonActionTransportV5_PZ37AYE
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-! Genuine finite-region conditional Haar averages on the infinite integer
lattice, using exactly the finite product of normalized SU(2) Haar
measures. The periodic Haar restriction has this product law by
independence and injectivity, and the patch transport holds on the
actual finite observable and interaction supports. No global infinite
product Haar measure or DLR identity is assumed. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "IP" => IntegerHypercubicPlaquette
local notation "Edge" => PeriodicHypercubicEdge
local notation "Red" => integerHypercubicEdgeToPeriodic
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Supp" => p4Q2PZ37AYE_support
local notation "IAct" => p4Q2PZ37AYE_action
local notation "IH" => p4Q2PZ37AYE_holonomy
local notation "Width" => p4Q2PZ37AXY_width
local notation "Extend" => p4Q2PZ37AXY_extend
local notation "Pull" => p4Q2PZ37AXY_pullback
local notation "Local" => p4Q2PZ37AXY_local
local notation "Av" => p4Q2PZ37AYC_average
local notation "Patch" => p4Q2PZ37AXT_patch
local notation "H" => p4Q2PZ37AYA_haar
local notation "Haar" => normalizedCompactHaar G
local notation "En" => specialUnitaryWilsonPlaquetteEnergy 2
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "Wt" => p4Q2PZ37AYD_weight
local notation "KL" => p4Q2PZ37AYD_conditional
local notation "InfCfg" => (IE → G)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G

def p4Q2PZ37AYF_haar (D : Finset IE) : Measure (D → G) :=
  Measure.pi (fun _ : D => Haar)
local notation "DH" => p4Q2PZ37AYF_haar

theorem p4Q2PZ37AYF_haar_probability (D : Finset IE) : IsProbabilityMeasure (DH D) := by
  unfold p4Q2PZ37AYF_haar
  infer_instance

def p4Q2PZ37AYF_patch (D : Finset IE) (A : InfCfg) (x : D → G) : InfCfg :=
  fun e => if h : e ∈ D then x ⟨e,h⟩ else A e
local notation "IPatch" => p4Q2PZ37AYF_patch

theorem p4Q2PZ37AYF_patch_cont (D : Finset IE) :
    Continuous (fun p : InfCfg × (D → G) => IPatch D p.1 p.2) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ D
  · simpa only [p4Q2PZ37AYF_patch,dif_pos he] using
      (continuous_apply (⟨e,he⟩ : D)).comp continuous_snd
  · simpa only [p4Q2PZ37AYF_patch,dif_neg he] using
      (continuous_apply e).comp continuous_fst

def p4Q2PZ37AYF_average (D : Finset IE) (f : InfCfg → ℝ) (A : InfCfg) : ℝ :=
  ∫ x, f (IPatch D A x) ∂DH D
local notation "IAv" => p4Q2PZ37AYF_average

theorem p4Q2PZ37AYF_average_cont (D : Finset IE) (f : InfCfg → ℝ)
    (hf : Continuous f) : Continuous (IAv D f) := by
  letI := p4Q2PZ37AYF_haar_probability D
  have hc : Continuous (fun p : InfCfg × (D → G) => f (IPatch D p.1 p.2)) :=
    hf.comp (p4Q2PZ37AYF_patch_cont D)
  have h := continuous_parametric_integral_of_continuous (μ := DH D)
    (f := fun A x => f (IPatch D A x)) hc (isCompact_univ : IsCompact (Set.univ : Set (D → G)))
  simpa only [setIntegral_univ,p4Q2PZ37AYF_average] using h

theorem p4Q2PZ37AYF_average_local (D S : Finset IE) (f : InfCfg → ℝ)
    (hf : Local S f) : Local (S \ D) (IAv D f) := by
  intro A B h
  unfold p4Q2PZ37AYF_average
  apply integral_congr_ae
  filter_upwards [] with x
  apply hf
  intro e he
  by_cases hd : e ∈ D
  · simp [p4Q2PZ37AYF_patch,hd]
  · simp [p4Q2PZ37AYF_patch,hd,h e (Finset.mem_sdiff.mpr ⟨he,hd⟩)]

theorem p4Q2PZ37AYF_width_mono (S T : Finset IE) (h : S ⊆ T) :
    Width S ≤ Width T := by
  unfold p4Q2PZ37AXY_width
  apply Finset.sup_le
  intro e he
  apply Finset.sup_le
  intro f hf
  apply Finset.sup_le
  intro i _
  exact p4Q2PZ37AXY_width_bound T e f (h he) (h hf) i

theorem p4Q2PZ37AYF_restrict_preserving (n : ℕ) [NeZero n]
    (D : Finset IE) (hn : Width D < n) :
    MeasurePreserving (fun V : Edge n → G => fun e : D => V (Red n e)) (H n) (DH D) := by
  letI := p4Q2PZ37AYA_haar_probability n
  have hi : Function.Injective (fun e : D => Red n e) := by
    intro e f h
    apply Subtype.ext
    exact p4Q2PZ37AXY_reduction_injOn n D hn e.property f.property h
  have hind : iIndepFun (fun q : Edge n => fun V : Edge n → G => V q) (H n) := by
    unfold p4Q2PZ37AYA_haar
    exact iIndepFun_pi (μ := fun _ : Edge n => Haar)
      (X := fun _ : Edge n => (id : G → G)) (fun _ => measurable_id.aemeasurable)
  have hsub := iIndepFun.precomp hi hind
  have hm (e : D) : Measurable (fun V : Edge n → G => V (Red n e)) :=
    measurable_pi_apply (Red n e)
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e : D => (hm e).aemeasurable)).mp hsub]
  unfold p4Q2PZ37AYF_haar
  congr 1
  funext e
  change (Measure.pi (fun _ : Edge n => Haar)).map (Function.eval (Red n e)) = Haar
  rw [Measure.pi_map_eval]
  simp

theorem p4Q2PZ37AYF_patch_reduce (n : ℕ) (D S : Finset IE)
    (hDS : D ⊆ S) (hn : Width S < n) (A V : Edge n → G)
    (e : IE) (he : e ∈ S) :
    IPatch D (Extend n A) (fun q : D => V (Red n q)) e =
      Extend n (Patch (D.image (Red n)) A V) e := by
  by_cases hd : e ∈ D
  · have hm := Finset.mem_image_of_mem (Red n) hd
    simp [p4Q2PZ37AYF_patch,hd,p4Q2PZ37AXY_extend,p4Q2PZ37AXT_patch,hm]
  · have hm : Red n e ∉ D.image (Red n) := by
      intro hm
      obtain ⟨q,hq,heq⟩ := Finset.mem_image.mp hm
      have h := p4Q2PZ37AXY_reduction_injOn n S hn (hDS hq) he heq
      exact hd (h ▸ hq)
    simp [p4Q2PZ37AYF_patch,hd,p4Q2PZ37AXY_extend,p4Q2PZ37AXT_patch,hm]

theorem p4Q2PZ37AYF_average_reduce (n : ℕ) [NeZero n] (D S : Finset IE)
    (hDS : D ⊆ S) (hn : Width S < n) (f : InfCfg → ℝ)
    (hf : Continuous f) (hlocal : Local S f) (A : Edge n → G) :
    IAv D f (Extend n A) = Av (D.image (Red n)) (Pull n f) A := by
  have hm := p4Q2PZ37AYF_restrict_preserving n D
    ((p4Q2PZ37AYF_width_mono D S hDS).trans_lt hn)
  have hc : Continuous (fun x : D → G => f (IPatch D (Extend n A) x)) :=
    hf.comp ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
  unfold p4Q2PZ37AYF_average p4Q2PZ37AYC_average
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with V
  apply hlocal
  intro e he
  exact p4Q2PZ37AYF_patch_reduce n D S hDS hn A V e he

theorem p4Q2PZ37AYF_holonomy_cont (p : IP) : Continuous (fun U : InfCfg => IH U p) := by
  unfold p4Q2PZ37AYE_holonomy
  exact (((continuous_apply (IR p 0)).mul (continuous_apply (IR p 1))).mul
    (continuous_apply (IR p 2)).inv).mul (continuous_apply (IR p 3)).inv

theorem p4Q2PZ37AYF_action_cont (P : Finset IP) : Continuous (IAct P) := by
  unfold p4Q2PZ37AYE_action
  apply continuous_finset_sum
  intro p hp
  have h : (fun U : InfCfg => En (IH U p)) = (fun U => 1-chi (IH U p)) := by
    funext U
    unfold p4Q2PZ35C_originalOneLinkCharacter
    ring
  rw [h]
  exact continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))

theorem p4Q2PZ37AYF_action_local (P : Finset IP) : Local (Supp P) (IAct P) := by
  intro A B h
  unfold p4Q2PZ37AYE_action
  apply Finset.sum_congr rfl
  intro p hp
  apply congrArg En
  have he (j : Fin 4) : A (IR p j) = B (IR p j) :=
    h _ (Finset.mem_biUnion.mpr ⟨p,hp,p4Q2PZ37AXY_boundary_mem p j⟩)
  unfold p4Q2PZ37AYE_holonomy
  rw [he 0,he 1,he 2,he 3]

def p4Q2PZ37AYF_weight (beta : ℝ) (D : Finset IE) (A : InfCfg) : ℝ :=
  Real.exp (-beta * IAct (Inc D) A)
local notation "IW" => p4Q2PZ37AYF_weight

theorem p4Q2PZ37AYF_weight_cont (beta : ℝ) (D : Finset IE) : Continuous (IW beta D) :=
  Real.continuous_exp.comp (continuous_const.mul (p4Q2PZ37AYF_action_cont (Inc D)))

theorem p4Q2PZ37AYF_weight_local (beta : ℝ) (D : Finset IE) :
    Local (Supp (Inc D)) (IW beta D) := by
  intro A B h
  unfold p4Q2PZ37AYF_weight
  rw [p4Q2PZ37AYF_action_local (Inc D) A B h]

theorem p4Q2PZ37AYF_normalizer_pos (beta : ℝ) (D : Finset IE) (A : InfCfg) :
    0 < IAv D (IW beta D) A := by
  letI := p4Q2PZ37AYF_haar_probability D
  unfold p4Q2PZ37AYF_average p4Q2PZ37AYF_weight
  apply integral_exp_pos
  have hc : Continuous (fun x : D → G => IW beta D (IPatch D A x)) :=
    (p4Q2PZ37AYF_weight_cont beta D).comp
      ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def p4Q2PZ37AYF_conditional (beta : ℝ) (D : Finset IE)
    (f : InfCfg → ℝ) (A : InfCfg) : ℝ :=
  IAv D (fun U => f U*IW beta D U) A / IAv D (IW beta D) A
local notation "IK" => p4Q2PZ37AYF_conditional

theorem p4Q2PZ37AYF_conditional_cont (beta : ℝ) (D : Finset IE)
    (f : InfCfg → ℝ) (hf : Continuous f) : Continuous (IK beta D f) := by
  unfold p4Q2PZ37AYF_conditional
  exact (p4Q2PZ37AYF_average_cont D _ (hf.mul (p4Q2PZ37AYF_weight_cont beta D))).div
    (p4Q2PZ37AYF_average_cont D _ (p4Q2PZ37AYF_weight_cont beta D))
    (fun A => (p4Q2PZ37AYF_normalizer_pos beta D A).ne')

theorem p4Q2PZ37AYF_conditional_reduce (n : ℕ) [NeZero n] (beta : ℝ)
    (D S E : Finset IE) (hDS : D ⊆ S) (hES : E ⊆ S)
    (hPS : Supp (Inc D) ⊆ S) (hn : Width S < n)
    (f : InfCfg → ℝ) (hf : Continuous f) (hlocal : Local E f) (A : Edge n → G) :
    IK beta D f (Extend n A) = KL beta (D.image (Red n)) (Pull n f) A := by
  have hw := p4Q2PZ37AYF_weight_cont beta D
  have hfS : Local S f := fun U V h => hlocal U V (fun e he => h e (hES he))
  have hwS : Local S (IW beta D) := fun U V h =>
    p4Q2PZ37AYF_weight_local beta D U V (fun e he => h e (hPS he))
  have hmul : Local S (fun U => f U * IW beta D U) := by
    intro U V h
    change f U * IW beta D U = f V * IW beta D V
    rw [hfS U V h,hwS U V h]
  have hW : Pull n (IW beta D) = Wt beta (p4Q2PZ37AYD_incident (D.image (Red n))) := by
    funext U
    change Real.exp (-beta * IAct (Inc D) (Extend n U)) =
      Real.exp (-beta * p4Q2PZ37AYD_action (p4Q2PZ37AYD_incident (D.image (Red n))) U)
    rw [p4Q2PZ37AYE_incident_action_reduce n D
      ((p4Q2PZ37AYF_width_mono _ _ hPS).trans_lt hn) U]
  have hFW : Pull n (fun U => f U * IW beta D U) =
      fun V => Pull n f V * Wt beta (p4Q2PZ37AYD_incident (D.image (Red n))) V := by
    rw [p4Q2PZ37AXY_pullback_mul,hW]
  unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYD_conditional
  rw [p4Q2PZ37AYF_average_reduce n D S hDS hn (fun U => f U * IW beta D U) (hf.mul hw) hmul A,
    p4Q2PZ37AYF_average_reduce n D S hDS hn (IW beta D) hw hwS A,hFW,hW]

theorem p4Q2PZ37AYF_eventual_conditional_reduce (beta : ℝ)
    (D E : Finset IE) (f : InfCfg → ℝ) (hf : Continuous f) (hlocal : Local E f) :
    ∀ᶠ k : ℕ in atTop, ∀ A : Edge (k+1) → G,
      IK beta D f (Extend (k+1) A) =
        KL beta (D.image (Red (k+1))) (Pull (k+1) f) A := by
  let S := D ∪ (E ∪ Supp (Inc D))
  apply eventually_atTop.2
  refine ⟨Width S,?_⟩
  intro k hk A
  apply p4Q2PZ37AYF_conditional_reduce (k+1) beta D S E
  · exact Finset.subset_union_left
  · exact Finset.subset_union_left.trans Finset.subset_union_right
  · exact Finset.subset_union_right.trans Finset.subset_union_right
  · omega
  · exact hf
  · exact hlocal

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_haar_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_patch_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_average_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_average_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_width_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_restrict_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_patch_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_average_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_holonomy_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_action_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_action_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_weight_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_weight_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_normalizer_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_conditional
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_conditional_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_conditional_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYF_eventual_conditional_reduce
