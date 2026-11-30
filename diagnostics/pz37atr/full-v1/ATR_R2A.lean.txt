import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalIndexedHaarParityV5_PZ37ATQ
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2ThreeModeKrylovAdjacentPairHaarQuaternionWilsonHaarContractionV5_PZ35D4
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATR R2A: actual single-vertex SU(2) Haar averaging, its absorption by the full gauge average, and exact two-link fundamental character contraction at a nonloop intermediate vertex. The full measure is unchanged. No general invariant-tensor completeness or uniform bound. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATR_two_pos : 0 < (2 : ℕ) := by decide

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Cfg" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceConfiguration
local notation "Mu" => periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
local notation "K" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonal
local notation "Phys" => PeriodicHypercubicEvenSpecialUnitaryTransferWordPhysicalHilbert
local notation "Emb" => periodicHypercubicEvenSpecialUnitaryPhysicalExcitationL2LinearIsometry
local notation "Step" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonalTransferOperator
local notation "Raw" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2
local notation "Kernel" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel
local notation "L" => periodicHypercubicEvenSpatialSliceLinkList
local notation "NK" => p4Q2PZ37ARA_normalizedKernel
local notation "h2" => p4Q2PZ37ATR_two_pos

local instance p4Q2PZ37ATR_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATR_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATR_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATR_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATR_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATR_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATR_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATR_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATR_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATR_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00







local notation "GaugeT" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
local notation "GT" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform
local notation "Vtx" => PeriodicHypercubicEvenSpatialSliceVertex
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Shift" => periodicHypercubicEvenSpatialSliceShift
local notation "Nu" => p4Q2PZ37ATM_gaugeHaar
local notation "Avg" => p4Q2PZ37ATO_averageRight
local notation "W" => periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight
local notation "eta" => normalizedCompactHaar G
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter

local instance p4Q2PZ37ATR_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37ATR_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)

def p4Q2PZ37ATR_single (H : ℕ) (v : Vtx H) (u : G) : GaugeT H 2 :=
  fun w => if w = v then u else 1
local notation "SG" => p4Q2PZ37ATR_single

theorem p4Q2PZ37ATR_single_mul (H : ℕ) (v : Vtx H) (u b : G) :
    SG H v (u*b) = SG H v u * SG H v b := by
  funext w
  by_cases hw : w = v <;> simp [p4Q2PZ37ATR_single,hw,Pi.mul_apply]

theorem p4Q2PZ37ATR_single_commute (H : ℕ) (v w : Vtx H) (hvw : v ≠ w)
    (u b : G) : SG H v u * SG H w b = SG H w b * SG H v u := by
  funext z
  change (if z = v then u else 1) * (if z = w then b else 1) =
    (if z = w then b else 1) * (if z = v then u else 1)
  by_cases hz : z = v
  · have hn : z ≠ w := fun h => hvw (hz.symm.trans h)
    rw [if_pos hz,if_neg hn,mul_one,one_mul]
  · rw [if_neg hz,one_mul,mul_one]

def p4Q2PZ37ATR_action (H : ℕ) (v : Vtx H) (u : G) (A : Cfg H 2) : Cfg H 2 :=
  GT H 2 (SG H v u) A
local notation "Act" => p4Q2PZ37ATR_action

theorem p4Q2PZ37ATR_action_mul (H : ℕ) (v : Vtx H) (u b : G) (A : Cfg H 2) :
    Act H v (u*b) A = Act H v u (Act H v b A) := by
  unfold p4Q2PZ37ATR_action
  rw [p4Q2PZ37ATR_single_mul,
    periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_mul]

theorem p4Q2PZ37ATR_action_off (H : ℕ) (v : Vtx H) (u : G) (A : Cfg H 2)
    (e : Link H) (hs : e.1 ≠ v) (ht : Shift H e.1 e.2 ≠ v) :
    Act H v u A e = A e := by
  simp [p4Q2PZ37ATR_action,periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply,
    p4Q2PZ37ATR_single,hs,ht]

theorem p4Q2PZ37ATR_action_incoming (H : ℕ) (v : Vtx H) (u : G) (A : Cfg H 2)
    (e : Link H) (hs : e.1 ≠ v) (ht : Shift H e.1 e.2 = v) :
    Act H v u A e = A e*u⁻¹ := by
  simp [p4Q2PZ37ATR_action,periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply,
    p4Q2PZ37ATR_single,hs,ht]

theorem p4Q2PZ37ATR_action_outgoing (H : ℕ) (v : Vtx H) (u : G) (A : Cfg H 2)
    (e : Link H) (hs : e.1 = v) (ht : Shift H e.1 e.2 ≠ v) :
    Act H v u A e = u*A e := by
  change (if e.1 = v then u else 1) * A e *
    (if Shift H e.1 e.2 = v then u else 1)⁻¹ = u*A e
  rw [if_pos hs,if_neg ht,inv_one,mul_one]

private theorem p4Q2PZ37ATR_cont_if
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : Prop) [Decidable p] (f : X → Y) (c : Y) (hf : Continuous f) :
    Continuous (fun x => if p then f x else c) := by
  by_cases hp : p
  · simpa only [if_pos hp] using hf
  · simpa only [if_neg hp] using (continuous_const : Continuous (fun _ : X => c))

private theorem p4Q2PZ37ATR_cont_link_aux
    {X : Type*} [TopologicalSpace X]
    (ps pt : Prop) [Decidable ps] [Decidable pt]
    (u a : X → G) (hu : Continuous u) (ha : Continuous a) :
    Continuous (fun x => (if ps then u x else 1) * a x *
      (if pt then u x else 1)⁻¹) := by
  have hl := p4Q2PZ37ATR_cont_if ps u (1 : G) hu
  have hr := p4Q2PZ37ATR_cont_if pt u (1 : G) hu
  exact (hl.mul ha).mul hr.inv

theorem p4Q2PZ37ATR_action_continuous (H : ℕ) (v : Vtx H) :
    Continuous (fun p : Cfg H 2 × G => Act H v p.2 p.1) := by
  apply continuous_pi
  intro e
  change Continuous (fun p : Cfg H 2 × G =>
    (if e.1 = v then p.2 else 1) * p.1 e *
      (if Shift H e.1 e.2 = v then p.2 else 1)⁻¹)
  have hu : Continuous (fun p : Cfg H 2 × G => p.2) := continuous_snd
  have ha : Continuous (fun p : Cfg H 2 × G => p.1 e) :=
    (continuous_apply e).comp continuous_fst
  exact p4Q2PZ37ATR_cont_link_aux (e.1 = v) (Shift H e.1 e.2 = v) _ _ hu ha

private theorem p4Q2PZ37ATR_localFiber_continuous (H : ℕ) (v : Vtx H) (B : Cfg H 2) :
    Continuous (fun u : G => Act H v u B) := by
  apply continuous_pi
  intro e
  change Continuous (fun u : G => (if e.1 = v then u else 1) * B e *
    (if Shift H e.1 e.2 = v then u else 1)⁻¹)
  exact p4Q2PZ37ATR_cont_link_aux (e.1 = v) (Shift H e.1 e.2 = v)
    (fun u : G => u) (fun _ : G => B e) continuous_id continuous_const

def p4Q2PZ37ATR_vertexAverage (H : ℕ) (v : Vtx H) (f : Cfg H 2 → ℝ)
    (A : Cfg H 2) : ℝ := ∫ u : G, f (Act H v u A) ∂eta
local notation "VA" => p4Q2PZ37ATR_vertexAverage

theorem p4Q2PZ37ATR_vertexAverage_measurable (H : ℕ) (v : Vtx H)
    (f : Cfg H 2 → ℝ) (hf : Measurable f) : Measurable (VA H v f) := by
  exact ((hf.comp (p4Q2PZ37ATR_action_continuous H v).measurable).stronglyMeasurable.integral_prod_right'
    (ν := eta)).measurable

private theorem p4Q2PZ37ATR_integral_preserving_aux
    {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (r : X → X) (hr : MeasurePreserving r mu mu)
    (f : X → ℝ) (hf : Measurable f) :
    (∫ x, f (r x) ∂mu) = ∫ x, f x ∂mu := by
  have h := integral_map_of_stronglyMeasurable (μ := mu)
    (f := f) hr.measurable hf.stronglyMeasurable
  rw [hr.map_eq] at h
  exact h.symm

theorem p4Q2PZ37ATR_vertexAverage_invariant (H : ℕ) (v : Vtx H)
    (f : Cfg H 2 → ℝ) (hf : Measurable f) (b : G) (A : Cfg H 2) :
    VA H v f (Act H v b A) = VA H v f A := by
  let q : G → ℝ := fun u => f (Act H v u A)
  have hq : Measurable q := hf.comp (p4Q2PZ37ATR_localFiber_continuous H v A).measurable
  let r : G → G := fun u => 1*u*b
  have hp : MeasurePreserving r eta eta :=
    normalizedCompactHaar_measurePreserving_mul_left_right G 1 b
  have he (u : G) : f (Act H v u (Act H v b A)) = q (r u) := by
    change f (Act H v u (Act H v b A)) = f (Act H v (1*u*b) A)
    rw [one_mul,p4Q2PZ37ATR_action_mul]
  change (∫ u : G, f (Act H v u (Act H v b A)) ∂eta) = ∫ u : G, q u ∂eta
  calc
    _ = ∫ u : G, q (r u) ∂eta := integral_congr_ae (ae_of_all _ he)
    _ = _ := p4Q2PZ37ATR_integral_preserving_aux eta r hp q hq

theorem p4Q2PZ37ATR_vertexAverage_fixed (H : ℕ) (v : Vtx H)
    (f : Cfg H 2 → ℝ) (hf : ∀ u A, f (Act H v u A) = f A) (A : Cfg H 2) :
    VA H v f A = f A := by
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ _u : G, f A ∂eta := integral_congr_ae (ae_of_all _ (fun u => hf u A))
    _ = _ := by simp

theorem p4Q2PZ37ATR_vertexAverage_idempotent (H : ℕ) (v : Vtx H)
    (f : Cfg H 2 → ℝ) (hf : Measurable f) (A : Cfg H 2) :
    VA H v (VA H v f) A = VA H v f A :=
  p4Q2PZ37ATR_vertexAverage_fixed H v (VA H v f)
    (p4Q2PZ37ATR_vertexAverage_invariant H v f hf) A

theorem p4Q2PZ37ATR_local_after_global (H : ℕ) (v : Vtx H)
    (f : Cfg H 2 → ℝ) (hf : Measurable f) (A : Cfg H 2) :
    VA H v (Avg H f) A = Avg H f A := by
  apply p4Q2PZ37ATR_vertexAverage_fixed
  intro u B
  exact p4Q2PZ37ATO_averageRight_invariant H f hf (SG H v u) B

private theorem p4Q2PZ37ATR_fullFiber_continuous (H : ℕ) (B : Cfg H 2) :
    Continuous (fun g : GaugeT H 2 => GT H 2 g B) := by
  apply continuous_pi
  intro e
  change Continuous (fun g : GaugeT H 2 => g e.1 * B e * (g (Shift H e.1 e.2))⁻¹)
  fun_prop

private theorem p4Q2PZ37ATR_global_translate (H : ℕ) (v : Vtx H)
    (f : Cfg H 2 → ℝ) (hf : Measurable f) (u : G) (B : Cfg H 2) :
    (∫ g : GaugeT H 2, f (Act H v u (GT H 2 g B)) ∂(Nu H)) = Avg H f B := by
  let q : GaugeT H 2 → ℝ := fun g => f (GT H 2 g B)
  have hq : Measurable q := hf.comp (p4Q2PZ37ATR_fullFiber_continuous H B).measurable
  let r : GaugeT H 2 → GaugeT H 2 := fun g => SG H v u*g*1
  have hr : MeasurePreserving r (Nu H) (Nu H) :=
    normalizedCompactHaar_measurePreserving_mul_left_right (GaugeT H 2) (SG H v u) 1
  have he (g : GaugeT H 2) : f (Act H v u (GT H 2 g B)) = q (r g) := by
    change f (GT H 2 (SG H v u) (GT H 2 g B)) = f (GT H 2 (SG H v u*g*1) B)
    rw [mul_one,periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_mul]
  calc
    _ = ∫ g : GaugeT H 2, q (r g) ∂(Nu H) := integral_congr_ae (ae_of_all _ he)
    _ = _ := p4Q2PZ37ATR_integral_preserving_aux (Nu H) r hr q hq

/-- Local averaging can be inserted into the actual full group average without
changing it. Fubini is justified on the genuine compact product. -/
theorem p4Q2PZ37ATR_global_after_local (H : ℕ) (v : Vtx H)
    (f : Cfg H 2 → ℝ) (hf : Continuous f) (B : Cfg H 2) :
    Avg H (VA H v f) B = Avg H f B := by
  let F : GaugeT H 2 × G → ℝ := fun p => f (Act H v p.2 (GT H 2 p.1 B))
  have hg : Continuous (fun p : GaugeT H 2 × G => Act H v p.2 (GT H 2 p.1 B)) := by
    apply continuous_pi
    intro e
    change Continuous (fun p : GaugeT H 2 × G =>
      (if e.1 = v then p.2 else 1) *
        (p.1 e.1 * B e * (p.1 (Shift H e.1 e.2))⁻¹) *
        (if Shift H e.1 e.2 = v then p.2 else 1)⁻¹)
    have hu : Continuous (fun p : GaugeT H 2 × G => p.2) := continuous_snd
    have ha : Continuous (fun p : GaugeT H 2 × G =>
        p.1 e.1 * B e * (p.1 (Shift H e.1 e.2))⁻¹) := by fun_prop
    exact p4Q2PZ37ATR_cont_link_aux (e.1 = v) (Shift H e.1 e.2 = v) _ _ hu ha
  have hc : Continuous F := hf.comp hg
  have hi : Integrable F ((Nu H).prod eta) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ g : GaugeT H 2, ∫ u : G, F (g,u) ∂eta ∂(Nu H)) = Avg H f B
  calc
    _ = ∫ p : GaugeT H 2 × G, F p ∂((Nu H).prod eta) := (integral_prod _ hi).symm
    _ = ∫ u : G, ∫ g : GaugeT H 2, F (g,u) ∂(Nu H) ∂eta := integral_prod_symm _ hi
    _ = ∫ _u : G, Avg H f B ∂eta := by
      apply integral_congr_ae
      exact ae_of_all _ (fun u => p4Q2PZ37ATR_global_translate H v f hf.measurable u B)
    _ = _ := by simp

private theorem p4Q2PZ37ATR_chi_continuous : Continuous chi :=
  continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)

theorem p4Q2PZ37ATR_chi_cyclic (x y : G) : chi (x*y) = chi (y*x) := by
  have h := specialUnitaryWilsonPlaquetteEnergy_conjInvariant (N := 2) x (y*x)
  have he : x*(y*x)*x⁻¹ = x*y := by group
  rw [he] at h
  exact congrArg (fun z : ℝ => 1-z) h

/-- The actual normalized Haar second contraction, in incoming/outgoing
orientation, follows from D4 by right translation, not a finite group average. -/
theorem p4Q2PZ37ATR_character_contract (x y : G) :
    (∫ u : G, chi (x*u⁻¹)*chi (u*y) ∂eta) = (1/4 : ℝ)*chi (x*y) := by
  let f : G → ℝ := fun t => chi t*chi (t⁻¹*(x*y))
  have ht : Continuous (fun t : G => t⁻¹*(x*y)) := by fun_prop
  have hf : Measurable f :=
    (p4Q2PZ37ATR_chi_continuous.mul (p4Q2PZ37ATR_chi_continuous.comp ht)).measurable
  let r : G → G := fun u => 1*u*y
  have hr : MeasurePreserving r eta eta :=
    normalizedCompactHaar_measurePreserving_mul_left_right G 1 y
  have he (u : G) : chi (x*u⁻¹)*chi (u*y) = f (r u) := by
    have hg : (x*y)*(u*y)⁻¹ = x*u⁻¹ := by group
    have hc := p4Q2PZ37ATR_chi_cyclic (u*y)⁻¹ (x*y)
    rw [hg] at hc
    change chi (x*u⁻¹)*chi (u*y) = chi (1*u*y)*chi ((1*u*y)⁻¹*(x*y))
    rw [one_mul,hc]
    ring
  calc
    _ = ∫ u : G, f (r u) ∂eta := integral_congr_ae (ae_of_all _ he)
    _ = ∫ u : G, f u ∂eta := p4Q2PZ37ATR_integral_preserving_aux eta r hr f hf
    _ = _ := p4Q2PZ35D4_originalOneLinkHaar_characterQuarter (x*y)

/-- Literal two-link contraction at a vertex with exactly the specified
incoming/outgoing incidences. Other links and the full lattice are unchanged. -/
theorem p4Q2PZ37ATR_path_contract (H : ℕ) (v : Vtx H) (e l : Link H)
    (hes : e.1 ≠ v) (het : Shift H e.1 e.2 = v)
    (hls : l.1 = v) (hlt : Shift H l.1 l.2 ≠ v) (A : Cfg H 2) :
    VA H v (fun B => chi (B e)*chi (B l)) A =
      (1/4 : ℝ)*chi (A e*A l) := by
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ u : G, chi (A e*u⁻¹)*chi (u*A l) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change chi (Act H v u A e)*chi (Act H v u A l) = _
      rw [p4Q2PZ37ATR_action_incoming H v u A e hes het,
        p4Q2PZ37ATR_action_outgoing H v u A l hls hlt]
    _ = _ := p4Q2PZ37ATR_character_contract (A e) (A l)

theorem p4Q2PZ37ATR_weighted_path_contract (H : ℕ) (beta : ℝ) (v : Vtx H) (e l : Link H)
    (hes : e.1 ≠ v) (het : Shift H e.1 e.2 = v)
    (hls : l.1 = v) (hlt : Shift H l.1 l.2 ≠ v) (A : Cfg H 2) :
    VA H v (fun B => W H 2 beta B*(chi (B e)*chi (B l))) A =
      W H 2 beta A*((1/4 : ℝ)*chi (A e*A l)) := by
  have he (u : G) : W H 2 beta (Act H v u A) = W H 2 beta A :=
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta (SG H v u) A
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ u : G, W H 2 beta A*(chi (Act H v u A e)*chi (Act H v u A l)) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change W H 2 beta (Act H v u A)*(chi (Act H v u A e)*chi (Act H v u A l)) = _
      rw [he u]
    _ = W H 2 beta A*(∫ u : G, chi (Act H v u A e)*chi (Act H v u A l) ∂eta) :=
      integral_const_mul _ _
    _ = _ := congrArg (fun z : ℝ => W H 2 beta A*z)
      (p4Q2PZ37ATR_path_contract H v e l hes het hls hlt A)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_single
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_single_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_single_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_action_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_action_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_action_incoming
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_action_outgoing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_action_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_vertexAverage
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_vertexAverage_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_vertexAverage_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_vertexAverage_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_vertexAverage_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_local_after_global
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_global_after_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_chi_cyclic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_character_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_path_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATR_weighted_path_contract
