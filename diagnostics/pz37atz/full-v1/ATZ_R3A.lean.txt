import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalQuietSpectatorLiftV5_PZ37ATY
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalLocalStarHaarMomentV5_PZ37ATG
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATZ R3A: exact SU(2) center selection on genuine oriented path networks. Odd normalized active degree forces zero local Haar average and zero original Wilson weighted average; construct an ATW strict zero certificate and a necessary even-incidence condition for a nonzero gauge average. This is a center selection rule toward invariant-network and surface representations, not a worldsheet representation, confinement, or uniform spectral estimate. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATZ_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATZ_two_pos

local instance p4Q2PZ37ATZ_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATZ_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATZ_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATZ_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATZ_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATZ_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATZ_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATZ_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATZ_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATZ_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ATZ_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37ATZ_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
  normalizedCompactHaar_isProbabilityMeasure (GaugeT H 2)


local notation "V" => p4Q2PZ37ADR_originalFourCoordinates
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Conn" => p4Q2PZ37ATS_connected
local notation "Word" => p4Q2PZ37ATS_word



local notation "Pth" => p4Q2PZ37ATV_Path
local notation "Rev" => p4Q2PZ37ATV_rev
local notation "Join" => p4Q2PZ37ATV_join
local notation "Ch" => p4Q2PZ37ATV_char
local notation "Pair" => p4Q2PZ37ATV_pairSum


local notation "Edge" => p4Q2PZ37ATW_Edge
local notation "Pack" => p4Q2PZ37ATW_pack
local notation "EV" => p4Q2PZ37ATW_edgeVal
local notation "NV" => p4Q2PZ37ATW_netVal
local notation "Off" => p4Q2PZ37ATW_off
local notation "Mon" => p4Q2PZ37ATW_Monomial
local notation "TV" => p4Q2PZ37ATW_termVal
local notation "Budget" => p4Q2PZ37ATW_termBudget
local notation "Cert" => p4Q2PZ37ATW_Rule
local notation "Touch" => p4Q2PZ37ATW_touchCount



local notation "Inc" => p4Q2PZ37ATX_Incoming
local notation "IE" => p4Q2PZ37ATX_inEdge
local notation "Scan" => p4Q2PZ37ATX_Scan
local notation "Eval" => p4Q2PZ37ATW_exprVal
local notation "Rank" => p4Q2PZ37ATW_rank
local notation "WA" => p4Q2PZ37ATW_weightedAvg
local notation "Hol" => p4Q2PZ37ATV_hol
local notation "Center" => p4Q2PZ35D4_centralMinusOne

/-- Each normalized incoming factor carries the fundamental center sign. -/
theorem p4Q2PZ37ATZ_incoming_flip (H : ℕ) (v : Vtx H) (e : Inc H v)
    (A : Cfg H 2) :
    EV H (IE H v e) (Act H v Center A) = -EV H (IE H v e) A := by
  change chi (Hol H (Act H v Center A) e.path) = -chi (Hol H A e.path)
  rw [p4Q2PZ37ATV_incoming H e.path e.away Center A,
    p4Q2PZ37ATG_center_inv,← p4Q2PZ37ATG_center_comm (Hol H A e.path)]
  exact p4Q2PZ35D4_originalCharacter_centralFlip (Hol H A e.path)

/-- All active factors are evaluated at the same local group variable;
the exponent is their number, not the number of internal path visits. -/
theorem p4Q2PZ37ATZ_active_flip (H : ℕ) (v : Vtx H) (es : List (Inc H v))
    (A : Cfg H 2) :
    NV H (es.map (IE H v)) (Act H v Center A) =
      (-1 : ℝ)^es.length * NV H (es.map (IE H v)) A := by
  induction es with
  | nil => simp [p4Q2PZ37ATW_netVal]
  | cons e es ih =>
    change EV H (IE H v e) (Act H v Center A) *
      NV H (es.map (IE H v)) (Act H v Center A) =
      (-1 : ℝ)^(es.length+1) *
        (EV H (IE H v e) A * NV H (es.map (IE H v)) A)
    rw [p4Q2PZ37ATZ_incoming_flip,ih,pow_succ]
    ring

/-- Directly reuse ATX semantic normalization and the exact fixed
spectator property; in particular closed paths have no center sign. -/
theorem p4Q2PZ37ATZ_scan_flip (H : ℕ) (v : Vtx H) (fs : List (Edge H))
    (d : Scan H v fs) (A : Cfg H 2) :
    NV H fs (Act H v Center A) = (-1 : ℝ)^d.active.length * NV H fs A := by
  calc
    _ = NV H (d.active.map (IE H v) ++ d.rest) (Act H v Center A) :=
      d.eval_eq _
    _ = (-1 : ℝ)^d.active.length * NV H (d.active.map (IE H v) ++ d.rest) A := by
      rw [p4Q2PZ37ATX_net_append,p4Q2PZ37ATX_net_append,
        p4Q2PZ37ATZ_active_flip,d.fixed]
      ring
    _ = _ := congrArg (fun z : ℝ => (-1 : ℝ)^d.active.length * z) (d.eval_eq A).symm

def p4Q2PZ37ATZ_degree (H : ℕ) (v : Vtx H) (fs : List (Edge H)) : ℕ :=
  (p4Q2PZ37ATX_scan H v fs).active.length
local notation "Deg" => p4Q2PZ37ATZ_degree

theorem p4Q2PZ37ATZ_term_flip (H : ℕ) (v : Vtx H) (m : Mon H)
    (A : Cfg H 2) :
    TV H m (Act H v Center A) = (-1 : ℝ)^Deg H v m.factors * TV H m A := by
  change m.coefficient * NV H m.factors (Act H v Center A) =
    (-1 : ℝ)^Deg H v m.factors * (m.coefficient * NV H m.factors A)
  rw [p4Q2PZ37ATZ_scan_flip H v m.factors (p4Q2PZ37ATX_scan H v m.factors)]
  unfold p4Q2PZ37ATZ_degree
  ring

theorem p4Q2PZ37ATZ_odd_flip (H : ℕ) (v : Vtx H) (m : Mon H)
    (ho : Odd (Deg H v m.factors)) (A : Cfg H 2) :
    TV H m (Act H v Center A) = -TV H m A := by
  rw [p4Q2PZ37ATZ_term_flip,ho.neg_one_pow,neg_one_mul]

/-- The local projector already has a certified translation invariant
interface. Prove the odd selection rule at that interface, without
re-elaborating the configuration-space continuity composition. -/
private theorem p4Q2PZ37ATZ_local_antivariant_zero (H : ℕ) (v : Vtx H)
    (f : Cfg H 2 → ℝ) (hf : Measurable f)
    (ho : ∀ B : Cfg H 2, f (Act H v Center B) = -f B)
    (A : Cfg H 2) : VA H v f A = 0 := by
  have hi : VA H v f (Act H v Center A) = VA H v f A :=
    p4Q2PZ37ATR_vertexAverage_invariant H v f hf Center A
  have hcomm (u : G) :
      Act H v u (Act H v Center A) = Act H v Center (Act H v u A) := by
    rw [← p4Q2PZ37ATR_action_mul H v u Center A,
      ← p4Q2PZ37ATR_action_mul H v Center u A,
      p4Q2PZ37ATG_center_comm u]
  have he : VA H v f (Act H v Center A) = -(VA H v f A) := by
    unfold p4Q2PZ37ATR_vertexAverage
    calc
      _ = ∫ u : G, -f (Act H v u A) ∂eta := by
        apply integral_congr_ae
        apply ae_of_all
        intro u
        change f (Act H v u (Act H v Center A)) = -f (Act H v u A)
        exact (congrArg f (hcomm u)).trans (ho (Act H v u A))
      _ = _ := integral_neg _
  linarith only [hi,he]

/-- Exact integral cancellation under Haar translation, not independence
of incident factors or replacement of the genuine Haar law. -/
theorem p4Q2PZ37ATZ_local_odd_zero (H : ℕ) (v : Vtx H) (m : Mon H)
    (ho : Odd (Deg H v m.factors)) (A : Cfg H 2) :
    VA H v (TV H m) A = 0 :=
  p4Q2PZ37ATZ_local_antivariant_zero H v (TV H m)
    (p4Q2PZ37ATW_term_continuous H m).measurable
    (p4Q2PZ37ATZ_odd_flip H v m ho) A

/-- Zero output is a genuinely strict ATW certificate, including all
previous exclusions. There is no need to drop the spectator condition. -/
def p4Q2PZ37ATZ_zeroRule (H : ℕ) (v : Vtx H) (m : Mon H)
    (ho : Odd (Deg H v m.factors)) : Cert H where
  vertex := v
  input := m
  output := []
  local_exact := fun A => p4Q2PZ37ATZ_local_odd_zero H v m ho A
  rank_lt := by
    change 0 < (2 : ℕ)^m.factors.length
    positivity
  eliminated := trivial
  retained := fun _ _ => trivial

theorem p4Q2PZ37ATZ_odd_weighted_zero (H : ℕ) (beta : ℝ) (v : Vtx H) (m : Mon H)
    (ho : Odd (Deg H v m.factors)) (A : Cfg H 2) :
    WA H beta [m] A = WA H beta [] A :=
  p4Q2PZ37ATW_rule_weighted H beta (p4Q2PZ37ATZ_zeroRule H v m ho) A

theorem p4Q2PZ37ATZ_empty_weighted (H : ℕ) (beta : ℝ) (A : Cfg H 2) :
    WA H beta [] A = 0 := by
  unfold p4Q2PZ37ATW_weightedAvg p4Q2PZ37ATO_averageRight
  simp [p4Q2PZ37ATW_exprVal]

theorem p4Q2PZ37ATZ_nonzero_even (H : ℕ) (beta : ℝ) (m : Mon H) (A : Cfg H 2)
    (hn : WA H beta [m] A ≠ 0) :
    ∀ v : Vtx H, Even (Deg H v m.factors) := by
  intro v
  by_contra h
  exact hn ((p4Q2PZ37ATZ_odd_weighted_zero H beta v m
    (Nat.not_even_iff_odd.mp h) A).trans (p4Q2PZ37ATZ_empty_weighted H beta A))

/-- Center-admissibility is a necessary support condition, not sufficient
for a nonzero Haar average or a claim of a worldsheet representation. -/
def p4Q2PZ37ATZ_admissible (H : ℕ) (m : Mon H) : Prop :=
  ∀ v : Vtx H, Even (Deg H v m.factors)
local notation "Admissible" => p4Q2PZ37ATZ_admissible

theorem p4Q2PZ37ATZ_nonsurvivor_zero (H : ℕ) (beta : ℝ) (m : Mon H)
    (h : ¬ Admissible H m) (A : Cfg H 2) : WA H beta [m] A = 0 := by
  by_contra hn
  exact h (p4Q2PZ37ATZ_nonzero_even H beta m A hn)

def p4Q2PZ37ATZ_filter (H : ℕ) (xs : List (Mon H)) : List (Mon H) := by
  classical
  exact xs.filter (fun m => decide (Admissible H m))
local notation "Keep" => p4Q2PZ37ATZ_filter

theorem p4Q2PZ37ATZ_filter_weighted (H : ℕ) (beta : ℝ) (xs : List (Mon H))
    (A : Cfg H 2) : WA H beta xs A = WA H beta (Keep H xs) A := by
  classical
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    by_cases hm : Admissible H m
    · have he : Keep H (m::ms) = m::Keep H ms := by
        simp [p4Q2PZ37ATZ_filter,hm]
      rw [he]
      change WA H beta ([m]++ms) A = WA H beta ([m]++Keep H ms) A
      rw [p4Q2PZ37ATW_weightedAvg_append,p4Q2PZ37ATW_weightedAvg_append,ih]
    · have he : Keep H (m::ms) = Keep H ms := by
        simp [p4Q2PZ37ATZ_filter,hm]
      rw [he]
      change WA H beta ([m]++ms) A = WA H beta (Keep H ms) A
      rw [p4Q2PZ37ATW_weightedAvg_append,
        p4Q2PZ37ATZ_nonsurvivor_zero H beta m hm A,zero_add,ih]

theorem p4Q2PZ37ATZ_filter_rank (H : ℕ) (xs : List (Mon H)) :
    Rank H (Keep H xs) ≤ Rank H xs := by
  classical
  induction xs with
  | nil => rfl
  | cons m ms ih =>
    by_cases hm : Admissible H m
    · have he : Keep H (m::ms) = m::Keep H ms := by
        simp [p4Q2PZ37ATZ_filter,hm]
      rw [he]
      change Budget H m + Rank H (Keep H ms) ≤ Budget H m + Rank H ms
      omega
    · have he : Keep H (m::ms) = Keep H ms := by
        simp [p4Q2PZ37ATZ_filter,hm]
      rw [he]
      change Rank H (Keep H ms) ≤ Budget H m + Rank H ms
      omega

/-- A local parity decision: odd degrees give an exact zero rule;
even degrees are retained for further invariant-tensor contraction. -/
inductive p4Q2PZ37ATZ_Parity (H : ℕ) (v : Vtx H) (m : Mon H) : Type where
  | oddZero (h : Odd (Deg H v m.factors)) : p4Q2PZ37ATZ_Parity H v m
  | evenResidual (h : Even (Deg H v m.factors)) : p4Q2PZ37ATZ_Parity H v m

def p4Q2PZ37ATZ_parity (H : ℕ) (v : Vtx H) (m : Mon H) :
    p4Q2PZ37ATZ_Parity H v m := by
  by_cases h : Even (Deg H v m.factors)
  · exact .evenResidual h
  · exact .oddZero (Nat.not_even_iff_odd.mp h)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_incoming_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_active_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_scan_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_term_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_odd_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_local_odd_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_zeroRule
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_odd_weighted_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_empty_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_nonzero_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_admissible
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_nonsurvivor_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_filter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_filter_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_filter_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_Parity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATZ_parity
