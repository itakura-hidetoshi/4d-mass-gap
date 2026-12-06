import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalVertexHaarContractionV5_PZ37ATR
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATS R2A: arbitrary-length recursive SU(2) character chain contraction, literal connected path holonomy covariance, endpoint Haar contraction with invariant spectators, exact two consecutive contractions and closed-path full average. Independent integration variables in the abstract recurrence are not identified with repeated lattice vertices. No arbitrary network contraction, continuum or uniform spectral bound. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATS_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATS_two_pos

local instance p4Q2PZ37ATS_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATS_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATS_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATS_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATS_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATS_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATS_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATS_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATS_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATS_nontrivial : Nontrivial G := by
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
local notation "SG" => p4Q2PZ37ATR_single
local notation "Act" => p4Q2PZ37ATR_action
local notation "VA" => p4Q2PZ37ATR_vertexAverage

local instance p4Q2PZ37ATS_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37ATS_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)

/-- One initial group element, followed by a list of further elements.
Each cons introduces one fresh independent integration variable. -/
def p4Q2PZ37ATS_chainIntegral : G → List G → ℝ
  | x, [] => chi x
  | x, y::ys => ∫ u : G, chi (x*u⁻¹) * p4Q2PZ37ATS_chainIntegral (u*y) ys ∂eta

theorem p4Q2PZ37ATS_chain_exact (x : G) (xs : List G) :
    p4Q2PZ37ATS_chainIntegral x xs = (1/4 : ℝ)^xs.length * chi (x*xs.prod) := by
  induction xs generalizing x with
  | nil => simp [p4Q2PZ37ATS_chainIntegral]
  | cons y ys ih =>
    have he (u : G) :
        chi (x*u⁻¹) * p4Q2PZ37ATS_chainIntegral (u*y) ys =
          (1/4 : ℝ)^ys.length * (chi (x*u⁻¹)*chi (u*(y*ys.prod))) := by
      rw [ih (u*y),mul_assoc u y ys.prod]
      ring
    calc
      _ = ∫ u : G, chi (x*u⁻¹)*p4Q2PZ37ATS_chainIntegral (u*y) ys ∂eta := rfl
      _ = ∫ u : G, (1/4 : ℝ)^ys.length *
          (chi (x*u⁻¹)*chi (u*(y*ys.prod))) ∂eta :=
        integral_congr_ae (ae_of_all _ he)
      _ = (1/4 : ℝ)^ys.length *
          (∫ u : G, chi (x*u⁻¹)*chi (u*(y*ys.prod)) ∂eta) :=
        integral_const_mul _ _
      _ = _ := by
        rw [p4Q2PZ37ATR_character_contract x (y*ys.prod),List.length_cons,pow_succ,List.prod_cons]
        ring

theorem p4Q2PZ37ATS_chi_conj (a b : G) : chi (a*b*a⁻¹) = chi b := by
  have h := p4Q2PZ37ATR_chi_cyclic (a*b) a⁻¹
  rw [show a⁻¹*(a*b) = b by group] at h
  exact h

/-- A literal directed connected path, with both endpoint labels explicit.
This definition does not impose simplicity; the covariance theorem does not
need it. Additional distinctness is required for independent contractions. -/
def p4Q2PZ37ATS_connected (H : ℕ) : Vtx H → Vtx H → List (Link H) → Prop
  | s,t,[] => s = t
  | s,t,e::es => e.1 = s ∧ p4Q2PZ37ATS_connected H (Shift H e.1 e.2) t es
local notation "Conn" => p4Q2PZ37ATS_connected

def p4Q2PZ37ATS_word (H : ℕ) (A : Cfg H 2) (es : List (Link H)) : G :=
  (es.map A).prod
local notation "Word" => p4Q2PZ37ATS_word

theorem p4Q2PZ37ATS_word_append (H : ℕ) (A : Cfg H 2) (es fs : List (Link H)) :
    Word H A (es++fs) = Word H A es * Word H A fs := by
  simp only [p4Q2PZ37ATS_word,List.map_append,List.prod_append]

theorem p4Q2PZ37ATS_connected_append (H : ℕ) (es fs : List (Link H))
    (s v t : Vtx H) (he : Conn H s v es) (hf : Conn H v t fs) :
    Conn H s t (es++fs) := by
  induction es generalizing s with
  | nil =>
    have h : s = v := he
    subst s
    exact hf
  | cons e es ih =>
    have h : e.1 = s ∧ Conn H (Shift H e.1 e.2) v es := he
    change e.1 = s ∧ Conn H (Shift H e.1 e.2) t (es++fs)
    exact ⟨h.1,ih (Shift H e.1 e.2) h.2⟩

theorem p4Q2PZ37ATS_word_covariant (H : ℕ) (es : List (Link H))
    (s t : Vtx H) (he : Conn H s t es) (g : GaugeT H 2) (A : Cfg H 2) :
    Word H (GT H 2 g A) es = g s * Word H A es * (g t)⁻¹ := by
  induction es generalizing s with
  | nil =>
    have hst : s = t := he
    subst s
    change (1 : G) = g t*1*(g t)⁻¹
    group
  | cons e es ih =>
    have h : e.1 = s ∧ Conn H (Shift H e.1 e.2) t es := he
    have ht := ih (Shift H e.1 e.2) h.2
    change GT H 2 g A e * Word H (GT H 2 g A) es =
      g s*(A e*Word H A es)*(g t)⁻¹
    rw [ht,periodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransform_apply,h.1]
    group

private theorem p4Q2PZ37ATS_cont_prod_aux
    {X I : Type*} [TopologicalSpace X] (f : I → X → G)
    (hf : ∀ i, Continuous (f i)) (es : List I) :
    Continuous (fun x => (es.map fun e => f e x).prod) := by
  induction es with
  | nil => simpa only [List.map_nil,List.prod_nil] using
      (continuous_const : Continuous (fun _ : X => (1 : G)))
  | cons e es ih =>
    simpa only [List.map_cons,List.prod_cons] using (hf e).mul ih

theorem p4Q2PZ37ATS_word_continuous (H : ℕ) (es : List (Link H)) :
    Continuous (fun A : Cfg H 2 => Word H A es) := by
  unfold p4Q2PZ37ATS_word
  exact p4Q2PZ37ATS_cont_prod_aux (fun e : Link H => fun A : Cfg H 2 => A e)
    (fun e => continuous_apply e) es

private theorem p4Q2PZ37ATS_single_self (H : ℕ) (v : Vtx H) (u : G) :
    SG H v u v = u := by
  unfold p4Q2PZ37ATR_single
  exact if_pos rfl

private theorem p4Q2PZ37ATS_single_other (H : ℕ) (v s : Vtx H) (u : G) (hs : s ≠ v) :
    SG H v u s = 1 := by
  unfold p4Q2PZ37ATR_single
  exact if_neg hs

theorem p4Q2PZ37ATS_word_incoming (H : ℕ) (es : List (Link H)) (s v : Vtx H)
    (he : Conn H s v es) (hs : s ≠ v) (u : G) (A : Cfg H 2) :
    Word H (Act H v u A) es = Word H A es*u⁻¹ := by
  change Word H (GT H 2 (SG H v u) A) es = _
  rw [p4Q2PZ37ATS_word_covariant H es s v he (SG H v u) A,
    p4Q2PZ37ATS_single_other H v s u hs,p4Q2PZ37ATS_single_self,one_mul]

theorem p4Q2PZ37ATS_word_outgoing (H : ℕ) (es : List (Link H)) (v t : Vtx H)
    (he : Conn H v t es) (ht : t ≠ v) (u : G) (A : Cfg H 2) :
    Word H (Act H v u A) es = u*Word H A es := by
  change Word H (GT H 2 (SG H v u) A) es = _
  rw [p4Q2PZ37ATS_word_covariant H es v t he (SG H v u) A,
    p4Q2PZ37ATS_single_other H v t u ht,p4Q2PZ37ATS_single_self,inv_one,mul_one]

theorem p4Q2PZ37ATS_word_off (H : ℕ) (es : List (Link H)) (s t v : Vtx H)
    (he : Conn H s t es) (hs : s ≠ v) (ht : t ≠ v) (u : G) (A : Cfg H 2) :
    Word H (Act H v u A) es = Word H A es := by
  change Word H (GT H 2 (SG H v u) A) es = _
  rw [p4Q2PZ37ATS_word_covariant H es s t he (SG H v u) A,
    p4Q2PZ37ATS_single_other H v s u hs,p4Q2PZ37ATS_single_other H v t u ht,
    inv_one,one_mul,mul_one]

theorem p4Q2PZ37ATS_closed_chi_invariant (H : ℕ) (es : List (Link H))
    (s : Vtx H) (he : Conn H s s es) (g : GaugeT H 2) (A : Cfg H 2) :
    chi (Word H (GT H 2 g A) es) = chi (Word H A es) := by
  rw [p4Q2PZ37ATS_word_covariant H es s s he g A]
  exact p4Q2PZ37ATS_chi_conj (g s) (Word H A es)

theorem p4Q2PZ37ATS_segment_contract (H : ℕ) (es fs : List (Link H))
    (s v t : Vtx H) (he : Conn H s v es) (hf : Conn H v t fs)
    (hs : s ≠ v) (ht : t ≠ v) (A : Cfg H 2) :
    VA H v (fun B => chi (Word H B es)*chi (Word H B fs)) A =
      (1/4 : ℝ)*chi (Word H A (es++fs)) := by
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ u : G, chi (Word H A es*u⁻¹)*chi (u*Word H A fs) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change chi (Word H (Act H v u A) es)*chi (Word H (Act H v u A) fs) = _
      rw [p4Q2PZ37ATS_word_incoming H es s v he hs u A,
        p4Q2PZ37ATS_word_outgoing H fs v t hf ht u A]
    _ = (1/4 : ℝ)*chi (Word H A es*Word H A fs) :=
      p4Q2PZ37ATR_character_contract (Word H A es) (Word H A fs)
    _ = _ := by rw [p4Q2PZ37ATS_word_append]

theorem p4Q2PZ37ATS_vertexAverage_mul_fixed (H : ℕ) (v : Vtx H)
    (F f : Cfg H 2 → ℝ) (hF : ∀ u B, F (Act H v u B) = F B) (A : Cfg H 2) :
    VA H v (fun B => F B*f B) A = F A*VA H v f A := by
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ u : G, F A*f (Act H v u A) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      change F (Act H v u A)*f (Act H v u A) = F A*f (Act H v u A)
      rw [hF u A]
    _ = _ := integral_const_mul _ _

theorem p4Q2PZ37ATS_weighted_segment_contract (H : ℕ) (beta : ℝ)
    (es fs : List (Link H)) (s v t : Vtx H)
    (he : Conn H s v es) (hf : Conn H v t fs) (hs : s ≠ v) (ht : t ≠ v)
    (A : Cfg H 2) :
    VA H v (fun B => W H 2 beta B*(chi (Word H B es)*chi (Word H B fs))) A =
      W H 2 beta A*((1/4 : ℝ)*chi (Word H A (es++fs))) := by
  have hw (u : G) (B : Cfg H 2) : W H 2 beta (Act H v u B) = W H 2 beta B :=
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta (SG H v u) B
  rw [p4Q2PZ37ATS_vertexAverage_mul_fixed H v (W H 2 beta) _ hw A,
    p4Q2PZ37ATS_segment_contract H es fs s v t he hf hs ht A]

private theorem p4Q2PZ37ATS_chi_continuous : Continuous chi :=
  continuous_const.sub (continuous_specialUnitaryWilsonPlaquetteEnergy 2)

/-- Local contraction can be inserted in the original full average. -/
theorem p4Q2PZ37ATS_full_segment_contract (H : ℕ) (beta : ℝ)
    (es fs : List (Link H)) (s v t : Vtx H)
    (he : Conn H s v es) (hf : Conn H v t fs) (hs : s ≠ v) (ht : t ≠ v)
    (A : Cfg H 2) :
    Avg H (fun B => W H 2 beta B*(chi (Word H B es)*chi (Word H B fs))) A =
      Avg H (fun B => W H 2 beta B*((1/4 : ℝ)*chi (Word H B (es++fs)))) A := by
  let f : Cfg H 2 → ℝ := fun B => W H 2 beta B*(chi (Word H B es)*chi (Word H B fs))
  have hl : Continuous (fun B : Cfg H 2 => chi (Word H B es)) :=
    p4Q2PZ37ATS_chi_continuous.comp (p4Q2PZ37ATS_word_continuous H es)
  have hr : Continuous (fun B : Cfg H 2 => chi (Word H B fs)) :=
    p4Q2PZ37ATS_chi_continuous.comp (p4Q2PZ37ATS_word_continuous H fs)
  have hc : Continuous f :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_continuous H 2 beta).mul (hl.mul hr)
  have hh : VA H v f = fun B => W H 2 beta B*((1/4 : ℝ)*chi (Word H B (es++fs))) :=
    funext (p4Q2PZ37ATS_weighted_segment_contract H beta es fs s v t he hf hs ht)
  calc
    _ = Avg H (VA H v f) A := (p4Q2PZ37ATR_global_after_local H v f hc A).symm
    _ = _ := congrArg (fun k : Cfg H 2 → ℝ => Avg H k A) hh

theorem p4Q2PZ37ATS_closed_weighted_average (H : ℕ) (beta c : ℝ)
    (es : List (Link H)) (s : Vtx H) (he : Conn H s s es) (A : Cfg H 2) :
    Avg H (fun B => W H 2 beta B*(c*chi (Word H B es))) A =
      W H 2 beta A*(c*chi (Word H A es)) := by
  unfold p4Q2PZ37ATO_averageRight
  calc
    _ = ∫ _g : GaugeT H 2, W H 2 beta A*(c*chi (Word H A es)) ∂(Nu H) := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change W H 2 beta (GT H 2 g A)*(c*chi (Word H (GT H 2 g A) es)) = _
      rw [periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta g A,
        p4Q2PZ37ATS_closed_chi_invariant H es s he g A]
    _ = _ := by simp

theorem p4Q2PZ37ATS_closed_two_segment (H : ℕ) (beta : ℝ)
    (es fs : List (Link H)) (s v : Vtx H)
    (he : Conn H s v es) (hf : Conn H v s fs) (hs : s ≠ v) (A : Cfg H 2) :
    Avg H (fun B => W H 2 beta B*(chi (Word H B es)*chi (Word H B fs))) A =
      W H 2 beta A*((1/4 : ℝ)*chi (Word H A (es++fs))) := by
  rw [p4Q2PZ37ATS_full_segment_contract H beta es fs s v s he hf hs hs A]
  exact p4Q2PZ37ATS_closed_weighted_average H beta (1/4) (es++fs) s
    (p4Q2PZ37ATS_connected_append H es fs s v s he hf) A

/-- Two genuinely distinct middle vertices may be contracted in succession.
The spectator segment is invariant at the first middle vertex because both
its endpoints are different from that vertex. No disjoint-support assumption
on internal links is needed for holonomy covariance itself. -/
theorem p4Q2PZ37ATS_three_segment (H : ℕ) (beta : ℝ)
    (es fs gs : List (Link H)) (s v w t : Vtx H)
    (he : Conn H s v es) (hf : Conn H v w fs) (hg : Conn H w t gs)
    (hsv : s ≠ v) (hwv : w ≠ v) (htv : t ≠ v)
    (hsw : s ≠ w) (htw : t ≠ w) (A : Cfg H 2) :
    VA H w (VA H v (fun B => (W H 2 beta B*chi (Word H B gs))*
      (chi (Word H B es)*chi (Word H B fs)))) A =
      (1/4 : ℝ)^2*(W H 2 beta A*chi (Word H A ((es++fs)++gs))) := by
  let F : Cfg H 2 → ℝ := fun B => W H 2 beta B*chi (Word H B gs)
  let q : Cfg H 2 → ℝ := fun B => chi (Word H B es)*chi (Word H B fs)
  have hF (u : G) (B : Cfg H 2) : F (Act H v u B) = F B := by
    change W H 2 beta (Act H v u B)*chi (Word H (Act H v u B) gs) =
      W H 2 beta B*chi (Word H B gs)
    have hw : W H 2 beta (Act H v u B) = W H 2 beta B :=
      periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta (SG H v u) B
    rw [hw,p4Q2PZ37ATS_word_off H gs w t v hg hwv htv u B]
  have hi : VA H v (fun B => F B*q B) =
      fun B => (1/4 : ℝ)*(W H 2 beta B*
        (chi (Word H B (es++fs))*chi (Word H B gs))) := by
    funext B
    rw [p4Q2PZ37ATS_vertexAverage_mul_fixed H v F q hF B]
    change F B*VA H v (fun C => chi (Word H C es)*chi (Word H C fs)) B = _
    rw [p4Q2PZ37ATS_segment_contract H es fs s v w he hf hsv hwv B]
    unfold F
    ring
  have hp : Conn H s w (es++fs) :=
    p4Q2PZ37ATS_connected_append H es fs s v w he hf
  change VA H w (VA H v (fun B => F B*q B)) A = _
  rw [hi]
  let f : Cfg H 2 → ℝ := fun B => W H 2 beta B*
    (chi (Word H B (es++fs))*chi (Word H B gs))
  have hh : VA H w (fun B => (1/4 : ℝ)*f B) A =
      (1/4 : ℝ)*VA H w f A := by
    unfold p4Q2PZ37ATR_vertexAverage
    exact integral_const_mul _ _
  change VA H w (fun B => (1/4 : ℝ)*f B) A = _
  rw [hh]
  change (1/4 : ℝ)*VA H w
    (fun B => W H 2 beta B*(chi (Word H B (es++fs))*chi (Word H B gs))) A = _
  rw [p4Q2PZ37ATS_weighted_segment_contract H beta (es++fs) gs s w t hp hg hsw htw A]
  ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_chainIntegral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_chain_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_chi_conj
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_connected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_word_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_connected_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_word_covariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_word_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_word_incoming
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_word_outgoing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_word_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_closed_chi_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_segment_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_vertexAverage_mul_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_weighted_segment_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_full_segment_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_closed_weighted_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_closed_two_segment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATS_three_segment
