import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonCouplingKernelV5_PZ37AYX
import Mathlib.Data.Finset.Update
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Tactic

/-! Finite genuine Wilson update invariance, with a fixed exterior.
Split the actual incident action, and the actual normalized Haar product,
rather than postulating conditional consistency. The AYX block coupling
is lifted to a configuration-pair Markov update with exact marginals.
Continuous observable invariance is proved at finite volume.
The stationary coupling and spatial comparison are separate targets. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "IP" => IntegerHypercubicPlaquette
local notation "Cfg" => (IE → G)
local notation "P" => (Cfg × Cfg)
local notation "X[" D "]" => (D → G)
local notation "H" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "W" => p4Q2PZ37AYF_weight
local notation "K" => p4Q2PZ37AYF_conditional
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Act" => p4Q2PZ37AYE_action
local notation "Hol" => p4Q2PZ37AYE_holonomy
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Law" => p4Q2PZ37AYT_law
local notation "Coupling" => p4Q2PZ37AYW_coupling
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G

theorem p4Q2PZ37AYY_patch_absorb (D : Finset IE) (A : Cfg) (x y : X[D]) :
    Patch D (Patch D A x) y = Patch D A y := by
  funext e
  by_cases he : e ∈ D
  · simp only [p4Q2PZ37AYF_patch, dif_pos he]
  · simp only [p4Q2PZ37AYF_patch, dif_neg he]

theorem p4Q2PZ37AYY_patch_comm (D E : Finset IE) (hd : Disjoint D E)
    (A : Cfg) (x : X[D]) (y : X[E]) :
    Patch E (Patch D A x) y = Patch D (Patch E A y) x := by
  funext e
  by_cases hD : e ∈ D
  · have hE : e ∉ E := fun h => Finset.disjoint_left.mp hd hD h
    simp only [p4Q2PZ37AYF_patch, dif_pos hD, dif_neg hE]
  · by_cases hE : e ∈ E
    · simp only [p4Q2PZ37AYF_patch, dif_neg hD, dif_pos hE]
    · simp only [p4Q2PZ37AYF_patch, dif_neg hD, dif_neg hE]

theorem p4Q2PZ37AYY_union_patch (D E : Finset IE) (hd : Disjoint D E)
    (A : Cfg) (x : X[D]) (y : X[E]) :
    Patch (D ∪ E) A (MeasurableEquiv.piFinsetUnion (fun _ : IE => G) hd (x,y)) =
      Patch D (Patch E A y) x := by
  rw [← p4Q2PZ37AYY_patch_comm D E hd A x y]
  change Function.updateFinset A (D ∪ E)
      (Equiv.piFinsetUnion (fun _ : IE => G) hd (x,y)) =
    Function.updateFinset (Function.updateFinset A D x) E y
  exact (Function.updateFinset_updateFinset hd).symm

theorem p4Q2PZ37AYY_union_average (D E : Finset IE) (hd : Disjoint D E)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    Av (D ∪ E) f A = ∫ y, Av D f (Patch E A y) ∂H E := by
  letI := p4Q2PZ37AYF_haar_probability D
  letI := p4Q2PZ37AYF_haar_probability E
  let e : (X[D] × X[E]) ≃ᵐ (↥(D ∪ E : Finset IE) → G) :=
    MeasurableEquiv.piFinsetUnion (fun _ : IE => G) (s := D) (t := E) hd
  have hp : MeasurePreserving e ((H D).prod (H E)) (H (D ∪ E)) :=
    measurePreserving_piFinsetUnion (s := D) (t := E) hd
      (fun _ : IE => normalizedCompactHaar G)
  have hE : Continuous (fun z : X[D] × X[E] => Patch E A z.2) := by
    have hmap : Continuous (fun z : X[D] × X[E] => (A,z.2)) :=
      continuous_const.prodMk continuous_snd
    exact (p4Q2PZ37AYF_patch_cont E).comp hmap
  have hD : Continuous (fun z : X[D] × X[E] => Patch D (Patch E A z.2) z.1) := by
    have hmap : Continuous (fun z : X[D] × X[E] => (Patch E A z.2,z.1)) :=
      hE.prodMk continuous_fst
    exact (p4Q2PZ37AYF_patch_cont D).comp hmap
  have hi : Integrable (fun z : X[D] × X[E] => f (Patch D (Patch E A z.2) z.1))
      ((H D).prod (H E)) :=
    (hf.comp hD).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37AYF_average
  calc
    _ = ∫ z, f (Patch (D ∪ E) A (e z)) ∂(H D).prod (H E) :=
      (hp.integral_comp' (fun z : ↥(D ∪ E : Finset IE) → G =>
        f (Patch (D ∪ E) A z))).symm
    _ = ∫ z, f (Patch D (Patch E A z.2) z.1) ∂(H D).prod (H E) := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact congrArg f (p4Q2PZ37AYY_union_patch D E hd A z.1 z.2)
    _ = _ := integral_prod_symm _ hi

theorem p4Q2PZ37AYY_incident_mono (D S : Finset IE) (hDS : D ⊆ S) :
    Inc D ⊆ Inc S := by
  intro p hp
  obtain ⟨e,he,j,hj⟩ := (p4Q2PZ37AYE_incident_mem D p).mp hp
  exact (p4Q2PZ37AYE_incident_mem S p).mpr ⟨e,hDS he,j,hj⟩

def p4Q2PZ37AYY_restWeight (beta : ℝ) (D S : Finset IE) (A : Cfg) : ℝ :=
  Real.exp (-beta * Act (Inc S \ Inc D) A)
local notation "Rest" => p4Q2PZ37AYY_restWeight

theorem p4Q2PZ37AYY_rest_patch (beta : ℝ) (D S : Finset IE) (A : Cfg) (x : X[D]) :
    Rest beta D S (Patch D A x) = Rest beta D S A := by
  have ha : Act (Inc S \ Inc D) (Patch D A x) = Act (Inc S \ Inc D) A := by
    unfold p4Q2PZ37AYE_action
    apply Finset.sum_congr rfl
    intro p hp
    have hnot : p ∉ Inc D := (Finset.mem_sdiff.mp hp).2
    have he (j : Fin 4) : IR p j ∉ D := fun h =>
      hnot ((p4Q2PZ37AYE_incident_mem D p).mpr ⟨IR p j,h,j,rfl⟩)
    have hval (j : Fin 4) : Patch D A x (IR p j) = A (IR p j) := by
      simp only [p4Q2PZ37AYF_patch,dif_neg (he j)]
    unfold p4Q2PZ37AYE_holonomy
    rw [hval 0,hval 1,hval 2,hval 3]
  unfold p4Q2PZ37AYY_restWeight
  rw [ha]

theorem p4Q2PZ37AYY_weight_split (beta : ℝ) (D S : Finset IE) (hDS : D ⊆ S) (A : Cfg) :
    W beta S A = W beta D A * Rest beta D S A := by
  have hs := p4Q2PZ37AYY_incident_mono D S hDS
  have ha : Act (Inc S) A = Act (Inc D) A + Act (Inc S \ Inc D) A := by
    unfold p4Q2PZ37AYE_action
    rw [add_comm, Finset.sum_sdiff hs]
  unfold p4Q2PZ37AYF_weight p4Q2PZ37AYY_restWeight
  rw [← Real.exp_add,ha]
  congr 1
  ring

theorem p4Q2PZ37AYY_average_patch (D : Finset IE) (A : Cfg) (f : Cfg → ℝ) (x : X[D]) :
    Av D f (Patch D A x) = Av D f A := by
  unfold p4Q2PZ37AYF_average
  simp_rw [p4Q2PZ37AYY_patch_absorb]

theorem p4Q2PZ37AYY_conditional_patch (beta : ℝ) (D : Finset IE)
    (A : Cfg) (f : Cfg → ℝ) (x : X[D]) :
    K beta D f (Patch D A x) = K beta D f A := by
  unfold p4Q2PZ37AYF_conditional
  rw [p4Q2PZ37AYY_average_patch,p4Q2PZ37AYY_average_patch]

theorem p4Q2PZ37AYY_inner_invariance (beta : ℝ) (D S : Finset IE) (hDS : D ⊆ S)
    (A : Cfg) (f : Cfg → ℝ) :
    Av D (fun U => K beta D f U * W beta S U) A =
      Av D (fun U => f U * W beta S U) A := by
  have hpos := p4Q2PZ37AYF_normalizer_pos beta D A
  have hmul : K beta D f A * Av D (W beta D) A =
      Av D (fun U => f U * W beta D U) A := by
    unfold p4Q2PZ37AYF_conditional
    exact div_mul_cancel₀ _ hpos.ne'
  unfold p4Q2PZ37AYF_average at hmul ⊢
  simp_rw [p4Q2PZ37AYY_conditional_patch beta D A f,
    p4Q2PZ37AYY_weight_split beta D S hDS,p4Q2PZ37AYY_rest_patch]
  calc
    _ = (K beta D f A * (∫ x, W beta D (Patch D A x) ∂H D)) * Rest beta D S A := by
      simp_rw [← mul_assoc,integral_mul_const,integral_const_mul]
    _ = (∫ x, f (Patch D A x) * W beta D (Patch D A x) ∂H D) * Rest beta D S A := by
      rw [hmul]
    _ = _ := by simp_rw [← mul_assoc,integral_mul_const]

theorem p4Q2PZ37AYY_union_invariance (beta : ℝ) (D E : Finset IE) (hd : Disjoint D E)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    K beta (D ∪ E) (K beta D f) A = K beta (D ∪ E) f A := by
  have hDS : D ⊆ D ∪ E := Finset.subset_union_left
  have h1 : Continuous (fun U => K beta D f U * W beta (D ∪ E) U) :=
    (p4Q2PZ37AYF_conditional_cont beta D f hf).mul (p4Q2PZ37AYF_weight_cont beta (D ∪ E))
  have h2 : Continuous (fun U => f U * W beta (D ∪ E) U) :=
    hf.mul (p4Q2PZ37AYF_weight_cont beta (D ∪ E))
  change Av (D ∪ E) (fun U => K beta D f U * W beta (D ∪ E) U) A /
      Av (D ∪ E) (W beta (D ∪ E)) A =
    Av (D ∪ E) (fun U => f U * W beta (D ∪ E) U) A /
      Av (D ∪ E) (W beta (D ∪ E)) A
  rw [p4Q2PZ37AYY_union_average D E hd A _ h1,
    p4Q2PZ37AYY_union_average D E hd A _ h2]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  exact p4Q2PZ37AYY_inner_invariance beta D (D ∪ E) hDS (Patch E A y) f

theorem p4Q2PZ37AYY_finite_invariance (beta : ℝ) (D S : Finset IE) (hDS : D ⊆ S)
    (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    K beta S (K beta D f) A = K beta S f A := by
  have hd : Disjoint D (S \ D) := by
    rw [Finset.disjoint_left]
    intro e hD hE
    exact (Finset.mem_sdiff.mp hE).2 hD
  have hu : D ∪ (S \ D) = S := by
    ext e
    simp only [Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact hDS h
      · exact h.1
    · intro h
      by_cases hD : e ∈ D
      · exact Or.inl hD
      · exact Or.inr ⟨h,hD⟩
  have h := p4Q2PZ37AYY_union_invariance beta D (S \ D) hd A f hf
  rw [hu] at h
  exact h

def p4Q2PZ37AYY_single (beta : ℝ) (D : Finset IE) (A : Cfg) : Measure Cfg :=
  Measure.map (Patch D A) (Law beta D A)
local notation "Single" => p4Q2PZ37AYY_single

theorem p4Q2PZ37AYY_single_probability (beta : ℝ) (D : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta D A) := by
  letI := p4Q2PZ37AYT_law_probability beta D A
  have hc : Continuous (Patch D A) := by
    have hm : Continuous (fun x : X[D] => (A,x)) := continuous_const.prodMk continuous_id
    exact (p4Q2PZ37AYF_patch_cont D).comp hm
  constructor
  unfold p4Q2PZ37AYY_single
  rw [Measure.map_apply hc.measurable MeasurableSet.univ,Set.preimage_univ]
  exact measure_univ

theorem p4Q2PZ37AYY_single_expectation (beta : ℝ) (D : Finset IE) (A : Cfg)
    (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ U, f U ∂Single beta D A) = K beta D f A := by
  have hc : Continuous (Patch D A) := by
    have hm : Continuous (fun x : X[D] => (A,x)) := continuous_const.prodMk continuous_id
    exact (p4Q2PZ37AYF_patch_cont D).comp hm
  unfold p4Q2PZ37AYY_single
  rw [integral_map_of_stronglyMeasurable hc.measurable hf.stronglyMeasurable]
  exact p4Q2PZ37AYT_law_observable beta D A f

theorem p4Q2PZ37AYY_finite_observable_invariance (beta : ℝ) (D S : Finset IE)
    (hDS : D ⊆ S) (A : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ U, (∫ V, f V ∂Single beta D U) ∂Single beta S A) =
      ∫ U, f U ∂Single beta S A := by
  simp_rw [p4Q2PZ37AYY_single_expectation beta D _ f hf]
  rw [p4Q2PZ37AYY_single_expectation beta S A _ (p4Q2PZ37AYF_conditional_cont beta D f hf),
    p4Q2PZ37AYY_single_expectation beta S A f hf]
  exact p4Q2PZ37AYY_finite_invariance beta D S hDS A f hf

def p4Q2PZ37AYY_patchPair (D : Finset IE) (z : P × (X[D] × X[D])) : P :=
  (Patch D z.1.1 z.2.1,Patch D z.1.2 z.2.2)
local notation "PP" => p4Q2PZ37AYY_patchPair

theorem p4Q2PZ37AYY_patchPair_measurable (D : Finset IE) : Measurable (PP D) := by
  have hp : Measurable (fun z : Cfg × X[D] => Patch D z.1 z.2) :=
    (p4Q2PZ37AYF_patch_cont D).measurable
  have hA : Measurable (fun z : P × (X[D] × X[D]) => (z.1.1,z.2.1)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have hB : Measurable (fun z : P × (X[D] × X[D]) => (z.1.2,z.2.2)) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  unfold p4Q2PZ37AYY_patchPair
  exact (hp.comp hA).prodMk (hp.comp hB)

def p4Q2PZ37AYY_joint (beta : ℝ) (D : Finset IE) : Kernel P P :=
  Kernel.map (Kernel.id ×ₖ p4Q2PZ37AYX_kernel beta D) (PP D)
local notation "Joint" => p4Q2PZ37AYY_joint

theorem p4Q2PZ37AYY_joint_markov (beta : ℝ) (D : Finset IE) :
    IsMarkovKernel (Joint beta D) := by
  letI := p4Q2PZ37AYX_markov beta D
  unfold p4Q2PZ37AYY_joint
  exact Kernel.IsMarkovKernel.map _ (p4Q2PZ37AYY_patchPair_measurable D)

theorem p4Q2PZ37AYY_joint_apply (beta : ℝ) (D : Finset IE) (p : P) :
    Joint beta D p = Measure.map (fun z : X[D] × X[D] => PP D (p,z))
      (Coupling beta D p.1 p.2) := by
  letI := p4Q2PZ37AYX_markov beta D
  have hp := p4Q2PZ37AYY_patchPair_measurable D
  have hpart : Measurable (fun z : X[D] × X[D] => PP D (p,z)) :=
    hp.comp (measurable_const.prodMk measurable_id)
  unfold p4Q2PZ37AYY_joint
  rw [Kernel.map_apply _ hp]
  ext s hs
  rw [Measure.map_apply hp hs, Kernel.id_prod_apply' _ p (hp hs),
    Measure.map_apply hpart hs]
  rfl

theorem p4Q2PZ37AYY_joint_marginals (beta : ℝ) (D : Finset IE) (p : P) :
    Measure.map Prod.fst (Joint beta D p) = Single beta D p.1 ∧
      Measure.map Prod.snd (Joint beta D p) = Single beta D p.2 := by
  have hp : Measurable (fun z : X[D] × X[D] => PP D (p,z)) :=
    (p4Q2PZ37AYY_patchPair_measurable D).comp (measurable_const.prodMk measurable_id)
  have hA : Measurable (Patch D p.1) := by
    have hm : Continuous (fun x : X[D] => (p.1,x)) := continuous_const.prodMk continuous_id
    exact ((p4Q2PZ37AYF_patch_cont D).comp hm).measurable
  have hB : Measurable (Patch D p.2) := by
    have hm : Continuous (fun x : X[D] => (p.2,x)) := continuous_const.prodMk continuous_id
    exact ((p4Q2PZ37AYF_patch_cont D).comp hm).measurable
  have hc := p4Q2PZ37AYW_coupling_marginals beta D p.1 p.2
  rw [p4Q2PZ37AYY_joint_apply]
  unfold p4Q2PZ37AYY_single
  constructor
  · rw [Measure.map_map measurable_fst hp,← hc.1,Measure.map_map hA measurable_fst]
    rfl
  · rw [Measure.map_map measurable_snd hp,← hc.2,Measure.map_map hB measurable_snd]
    rfl

theorem p4Q2PZ37AYY_single_measurable (beta : ℝ) (D : Finset IE) :
    Measurable (Single beta D) := by
  have hj : Measurable (fun A : Cfg => Joint beta D (A,A)) :=
    (Kernel.measurable (Joint beta D)).comp (measurable_id.prodMk measurable_id)
  have hm : Measurable (fun A : Cfg => Measure.map Prod.fst (Joint beta D (A,A))) :=
    (Measure.measurable_map _ measurable_fst).comp hj
  have he : (fun A : Cfg => Measure.map Prod.fst (Joint beta D (A,A))) = Single beta D :=
    funext (fun A => (p4Q2PZ37AYY_joint_marginals beta D (A,A)).1)
  rw [he] at hm
  exact hm

def p4Q2PZ37AYY_singleKernel (beta : ℝ) (D : Finset IE) : Kernel Cfg Cfg where
  toFun := Single beta D
  measurable' := p4Q2PZ37AYY_single_measurable beta D

theorem p4Q2PZ37AYY_single_markov (beta : ℝ) (D : Finset IE) :
    IsMarkovKernel (p4Q2PZ37AYY_singleKernel beta D) :=
  ⟨p4Q2PZ37AYY_single_probability beta D⟩

theorem p4Q2PZ37AYY_joint_expectation_cont (beta : ℝ) (D : Finset IE)
    (F : P → ℝ) (hf : Continuous F) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ z, ‖F z‖ ≤ C) :
    Continuous (fun p : P => ∫ z, F z ∂Joint beta D p) := by
  have he (p : P) : (∫ z, F z ∂Joint beta D p) =
      ∫ z, F (PP D (p,z)) ∂Coupling beta D p.1 p.2 := by
    have hp : Measurable (fun z : X[D] × X[D] => PP D (p,z)) :=
      (p4Q2PZ37AYY_patchPair_measurable D).comp (measurable_const.prodMk measurable_id)
    rw [p4Q2PZ37AYY_joint_apply,integral_map_of_stronglyMeasurable hp hf.stronglyMeasurable]
  simp_rw [he]
  exact p4Q2PZ37AYX_patch_expectation_cont beta D F hf C hC hb

theorem p4Q2PZ37AYY_bind_marginals (beta : ℝ) (D : Finset IE) (mu : Measure P) :
    Measure.map Prod.fst (mu.bind (Joint beta D)) =
      (Measure.map Prod.fst mu).bind (Single beta D) ∧
    Measure.map Prod.snd (mu.bind (Joint beta D)) =
      (Measure.map Prod.snd mu).bind (Single beta D) := by
  have hj : Measurable (Joint beta D) := Kernel.measurable _
  have hm : Measurable (Single beta D) := p4Q2PZ37AYY_single_measurable beta D
  constructor
  · ext s hs
    have hms : Measurable (fun a : Cfg => Single beta D a s) :=
      (Measure.measurable_coe hs).comp hm
    rw [Measure.map_apply measurable_fst hs,Measure.bind_apply (measurable_fst hs) hj.aemeasurable,
      Measure.bind_apply hs hm.aemeasurable]
    rw [lintegral_map hms measurable_fst]
    apply lintegral_congr_ae
    filter_upwards [] with p
    rw [← Measure.map_apply measurable_fst hs,(p4Q2PZ37AYY_joint_marginals beta D p).1]
  · ext s hs
    have hms : Measurable (fun a : Cfg => Single beta D a s) :=
      (Measure.measurable_coe hs).comp hm
    rw [Measure.map_apply measurable_snd hs,Measure.bind_apply (measurable_snd hs) hj.aemeasurable,
      Measure.bind_apply hs hm.aemeasurable]
    rw [lintegral_map hms measurable_snd]
    apply lintegral_congr_ae
    filter_upwards [] with p
    rw [← Measure.map_apply measurable_snd hs,(p4Q2PZ37AYY_joint_marginals beta D p).2]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_patch_absorb
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_patch_comm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_union_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_union_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_incident_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_restWeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_rest_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_weight_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_average_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_conditional_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_inner_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_union_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_finite_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_single
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_single_probability
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_single_expectation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_finite_observable_invariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_patchPair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_patchPair_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_joint_markov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_joint_apply
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_joint_marginals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_single_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_singleKernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_single_markov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_joint_expectation_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYY_bind_marginals
