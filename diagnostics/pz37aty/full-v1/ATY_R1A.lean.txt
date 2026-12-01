import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalEndpointScanCertifiedSearchV5_PZ37ATX
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATY R1A: lift a strict certified active-core contraction through an unchanged, syntactically quiet spectator list; preserve the original Wilson weighted average, strict exclusions and rank descent without claiming strict elimination of closed spectators. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATY_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATY_two_pos

local instance p4Q2PZ37ATY_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATY_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATY_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATY_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATY_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATY_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATY_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATY_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATY_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATY_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ATY_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37ATY_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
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
local notation "OE" => p4Q2PZ37ATX_outEdge
local notation "Scan" => p4Q2PZ37ATX_Scan
local notation "Eval" => p4Q2PZ37ATW_exprVal
local notation "Rank" => p4Q2PZ37ATW_rank
local notation "EOff" => p4Q2PZ37ATW_exprOff
local notation "WA" => p4Q2PZ37ATW_weightedAvg

/-- No single-endpoint activity at v. Both endpoints at v are permitted,
so this is deliberately different from the existing strict Off. -/
def p4Q2PZ37ATY_quiet (H : ℕ) (v : Vtx H) : List (Edge H) → Prop
  | [] => True
  | e::es => (e.source = v ↔ e.target = v) ∧ p4Q2PZ37ATY_quiet H v es
local notation "Quiet" => p4Q2PZ37ATY_quiet

theorem p4Q2PZ37ATY_off_quiet (H : ℕ) (v : Vtx H) (es : List (Edge H))
    (h : Off H v es) : Quiet H v es := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨hs,ht,hr⟩ := h
    exact ⟨⟨fun he => (hs he).elim,fun he => (ht he).elim⟩,ih hr⟩

theorem p4Q2PZ37ATY_quiet_append (H : ℕ) (v : Vtx H) (xs ys : List (Edge H)) :
    Quiet H v (xs++ys) ↔ Quiet H v xs ∧ Quiet H v ys := by
  induction xs with
  | nil => simp [p4Q2PZ37ATY_quiet]
  | cons e es ih =>
    change ((e.source = v ↔ e.target = v) ∧ Quiet H v (es++ys)) ↔
      ((e.source = v ↔ e.target = v) ∧ Quiet H v es) ∧ Quiet H v ys
    rw [ih]
    tauto

theorem p4Q2PZ37ATY_quiet_fixed (H : ℕ) (v : Vtx H) (es : List (Edge H))
    (h : Quiet H v es) (u : G) (A : Cfg H 2) :
    NV H es (Act H v u A) = NV H es A := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he,hr⟩ := h
    have hx : EV H e (Act H v u A) = EV H e A := by
      rcases e with ⟨s,t,p⟩
      change (s = v ↔ t = v) at he
      by_cases hs : s = v
      · have ht := he.mp hs
        subst s
        subst t
        exact p4Q2PZ37ATX_closed_fixed H p (SG H v u) A
      · have ht : t ≠ v := fun ht => hs (he.mpr ht)
        exact p4Q2PZ37ATV_char_off H p v hs ht u A
    change EV H e (Act H v u A) * NV H es (Act H v u A) =
      EV H e A * NV H es A
    rw [hx,ih hr]

/-- A closed edge at v is quiet but is not strictly off v. -/
theorem p4Q2PZ37ATY_closed_separation (H : ℕ) (v : Vtx H) (p : Pth H v v) :
    Quiet H v [Pack H p] ∧ ¬ Off H v [Pack H p] := by
  constructor
  · change (v = v ↔ v = v) ∧ True
    exact ⟨Iff.rfl,trivial⟩
  · intro h
    exact h.1 rfl

def p4Q2PZ37ATY_appendMon (H : ℕ) (rest : List (Edge H)) (m : Mon H) : Mon H :=
  ⟨m.coefficient,m.factors++rest⟩
local notation "AM" => p4Q2PZ37ATY_appendMon

def p4Q2PZ37ATY_attach (H : ℕ) (rest : List (Edge H)) (xs : List (Mon H)) :
    List (Mon H) := xs.map (AM H rest)
local notation "Attach" => p4Q2PZ37ATY_attach

theorem p4Q2PZ37ATY_appendMon_val (H : ℕ) (rest : List (Edge H)) (m : Mon H)
    (A : Cfg H 2) : TV H (AM H rest m) A = TV H m A * NV H rest A := by
  change m.coefficient * NV H (m.factors++rest) A =
    (m.coefficient * NV H m.factors A) * NV H rest A
  rw [p4Q2PZ37ATX_net_append,mul_assoc]

theorem p4Q2PZ37ATY_attach_val (H : ℕ) (rest : List (Edge H)) (xs : List (Mon H))
    (A : Cfg H 2) : Eval H (Attach H rest xs) A = Eval H xs A * NV H rest A := by
  induction xs with
  | nil => simp [p4Q2PZ37ATY_attach,p4Q2PZ37ATW_exprVal]
  | cons m ms ih =>
    change TV H (AM H rest m) A + Eval H (Attach H rest ms) A =
      (TV H m A + Eval H ms A) * NV H rest A
    rw [p4Q2PZ37ATY_appendMon_val,ih,add_mul]

theorem p4Q2PZ37ATY_appendMon_budget (H : ℕ) (rest : List (Edge H)) (m : Mon H) :
    Budget H (AM H rest m) = Budget H m * 2^rest.length := by
  change (2:ℕ)^(m.factors++rest).length = 2^m.factors.length * 2^rest.length
  rw [List.length_append,pow_add]

theorem p4Q2PZ37ATY_attach_rank (H : ℕ) (rest : List (Edge H)) (xs : List (Mon H)) :
    Rank H (Attach H rest xs) = Rank H xs * 2^rest.length := by
  induction xs with
  | nil => simp [p4Q2PZ37ATY_attach,p4Q2PZ37ATW_rank]
  | cons m ms ih =>
    change Budget H (AM H rest m) + Rank H (Attach H rest ms) =
      (Budget H m + Rank H ms) * 2^rest.length
    rw [p4Q2PZ37ATY_appendMon_budget,ih,Nat.add_mul]

theorem p4Q2PZ37ATY_attach_off (H : ℕ) (w : Vtx H) (rest : List (Edge H))
    (xs : List (Mon H)) (hr : Off H w rest) (hx : EOff H w xs) :
    EOff H w (Attach H rest xs) := by
  induction xs with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨hm,ht⟩ := hx
    change Off H w (m.factors++rest) ∧ EOff H w (Attach H rest ms)
    exact ⟨(p4Q2PZ37ATX_off_append H w _ _).mpr ⟨hm,hr⟩,ih ht⟩

def p4Q2PZ37ATY_exprQuiet (H : ℕ) (v : Vtx H) : List (Mon H) → Prop
  | [] => True
  | m::ms => Quiet H v m.factors ∧ p4Q2PZ37ATY_exprQuiet H v ms
local notation "EQ" => p4Q2PZ37ATY_exprQuiet

theorem p4Q2PZ37ATY_attach_quiet (H : ℕ) (v : Vtx H) (rest : List (Edge H))
    (xs : List (Mon H)) (hr : Quiet H v rest) (hx : EOff H v xs) :
    EQ H v (Attach H rest xs) := by
  induction xs with
  | nil => trivial
  | cons m ms ih =>
    obtain ⟨hm,ht⟩ := hx
    change Quiet H v (m.factors++rest) ∧ EQ H v (Attach H rest ms)
    exact ⟨(p4Q2PZ37ATY_quiet_append H v _ _).mpr
      ⟨p4Q2PZ37ATY_off_quiet H v _ hm,hr⟩,ih ht⟩

/-- Keep a strict ATW certificate for the active core and an unchanged
quiet spectator list. No change to the ATW contract. -/
structure p4Q2PZ37ATY_Lift (H : ℕ) (v : Vtx H) (m : Mon H) where
  core : Cert H
  rest : List (Edge H)
  core_vertex : core.vertex = v
  quiet : Quiet H v rest
  value_eq : ∀ A : Cfg H 2, TV H m A = TV H (AM H rest core.input) A
  budget_eq : Budget H m = Budget H (AM H rest core.input)
  support : ∀ w : Vtx H, Off H w m.factors → Off H w (core.input.factors++rest)
local notation "Lift" => p4Q2PZ37ATY_Lift

def p4Q2PZ37ATY_output (H : ℕ) {v : Vtx H} {m : Mon H} (r : Lift H v m) :
    List (Mon H) := Attach H r.rest r.core.output
local notation "Out" => p4Q2PZ37ATY_output

theorem p4Q2PZ37ATY_local_exact (H : ℕ) (v : Vtx H) (m : Mon H)
    (r : Lift H v m) (A : Cfg H 2) :
    VA H v (TV H m) A = Eval H (Out H r) A := by
  have he : TV H m = fun B => NV H r.rest B * TV H r.core.input B := by
    funext B
    rw [r.value_eq B,p4Q2PZ37ATY_appendMon_val]
    ring
  have hf (u : G) (B : Cfg H 2) : NV H r.rest (Act H v u B) = NV H r.rest B :=
    p4Q2PZ37ATY_quiet_fixed H v r.rest r.quiet u B
  have hc := r.core.local_exact A
  rw [r.core_vertex] at hc
  rw [he,p4Q2PZ37ATS_vertexAverage_mul_fixed H v _ _ hf A,hc]
  change NV H r.rest A * Eval H r.core.output A = Eval H (Attach H r.rest r.core.output) A
  rw [p4Q2PZ37ATY_attach_val,mul_comm]

theorem p4Q2PZ37ATY_rank_lt (H : ℕ) (v : Vtx H) (m : Mon H) (r : Lift H v m) :
    Rank H (Out H r) < Budget H m := by
  have hb := r.budget_eq
  rw [p4Q2PZ37ATY_appendMon_budget] at hb
  change Rank H (Attach H r.rest r.core.output) < Budget H m
  rw [p4Q2PZ37ATY_attach_rank]
  have hpos : 0 < (2:ℕ)^r.rest.length := by positivity
  have hh := Nat.mul_lt_mul_of_pos_right r.core.rank_lt hpos
  rw [← hb] at hh
  exact hh

theorem p4Q2PZ37ATY_quiet_output (H : ℕ) (v : Vtx H) (m : Mon H) (r : Lift H v m) :
    EQ H v (Out H r) := by
  have hh := r.core.eliminated
  rw [r.core_vertex] at hh
  exact p4Q2PZ37ATY_attach_quiet H v r.rest r.core.output r.quiet hh

theorem p4Q2PZ37ATY_strict_retained (H : ℕ) (v : Vtx H) (m : Mon H) (r : Lift H v m)
    (w : Vtx H) (hw : Off H w m.factors) : EOff H w (Out H r) := by
  have h := (p4Q2PZ37ATX_off_append H w _ _).mp (r.support w hw)
  exact p4Q2PZ37ATY_attach_off H w r.rest r.core.output h.2 (r.core.retained w h.1)

theorem p4Q2PZ37ATY_strict_if_rest_off (H : ℕ) (v : Vtx H) (m : Mon H)
    (r : Lift H v m) (hr : Off H v r.rest) : EOff H v (Out H r) := by
  have hh := r.core.eliminated
  rw [r.core_vertex] at hh
  exact p4Q2PZ37ATY_attach_off H v r.rest r.core.output hr hh

theorem p4Q2PZ37ATY_weighted (H : ℕ) (beta : ℝ) (v : Vtx H) (m : Mon H)
    (r : Lift H v m) (A : Cfg H 2) :
    WA H beta [m] A = WA H beta (Out H r) A := by
  let f : Cfg H 2 → ℝ := fun B => W H 2 beta B*TV H m B
  have hw (u : G) (B : Cfg H 2) : W H 2 beta (Act H v u B) = W H 2 beta B :=
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta
      (SG H v u) B
  have hc : Continuous f :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_continuous H 2 beta).mul
      (p4Q2PZ37ATW_term_continuous H m)
  have hh : VA H v f = fun B => W H 2 beta B*Eval H (Out H r) B := by
    funext B
    change VA H v (fun C => W H 2 beta C*TV H m C) B = _
    rw [p4Q2PZ37ATS_vertexAverage_mul_fixed H v (W H 2 beta) _ hw B,
      p4Q2PZ37ATY_local_exact H v m r B]
  calc
    _ = Avg H f A := by
      unfold p4Q2PZ37ATW_weightedAvg f
      simp only [p4Q2PZ37ATW_exprVal,add_zero]
    _ = Avg H (VA H v f) A := (p4Q2PZ37ATR_global_after_local H v f hc A).symm
    _ = _ := congrArg (fun k : Cfg H 2 → ℝ => Avg H k A) hh

def p4Q2PZ37ATY_two (H : ℕ) (v : Vtx H) (m : Mon H)
    (d : Scan H v m.factors) (a b : Inc H v)
    (ha : d.active = [a,b]) (hq : Quiet H v d.rest) : Lift H v m := by
  let fs := [IE H v a,OE H v b]
  let r := p4Q2PZ37ATW_ruleTwo H a.path (Rev H b.path) a.away b.away
    m.coefficient fs [] (List.Perm.refl _) trivial
  refine ⟨r,d.rest,rfl,hq,?_,?_,?_⟩
  · intro A
    have he := d.eval_eq A
    rw [ha] at he
    change NV H m.factors A = EV H (IE H v a) A *
      (EV H (IE H v b) A * NV H d.rest A) at he
    change m.coefficient * NV H m.factors A = m.coefficient *
      (EV H (IE H v a) A * (EV H (OE H v b) A * NV H d.rest A))
    rw [he,p4Q2PZ37ATX_out_val]
  · have hh := d.len_eq
    rw [ha] at hh
    simp only [List.length_cons,List.length_nil] at hh
    change (2:ℕ)^m.factors.length = 2^(d.rest.length+1+1)
    congr 1
    omega
  · intro w hw
    have hh := d.support w hw
    rw [ha] at hh
    change a.source ≠ w ∧ v ≠ w ∧ b.source ≠ w ∧ v ≠ w ∧ Off H w d.rest at hh
    obtain ⟨h₁,h₂,h₃,_,hr⟩ := hh
    change a.source ≠ w ∧ v ≠ w ∧ v ≠ w ∧ b.source ≠ w ∧ Off H w d.rest
    exact ⟨h₁,h₂,h₂,h₃,hr⟩

def p4Q2PZ37ATY_four (H : ℕ) (v : Vtx H) (m : Mon H)
    (d : Scan H v m.factors) (a b c e : Inc H v)
    (ha : d.active = [a,b,c,e]) (hq : Quiet H v d.rest) : Lift H v m := by
  let fs := [IE H v a,IE H v b,OE H v c,OE H v e]
  let r := p4Q2PZ37ATW_ruleFour H a.path b.path (Rev H c.path) (Rev H e.path)
    a.away b.away c.away e.away m.coefficient fs [] (List.Perm.refl _) trivial
  refine ⟨r,d.rest,rfl,hq,?_,?_,?_⟩
  · intro A
    have he := d.eval_eq A
    rw [ha] at he
    change NV H m.factors A = EV H (IE H v a) A * (EV H (IE H v b) A *
      (EV H (IE H v c) A * (EV H (IE H v e) A * NV H d.rest A))) at he
    change m.coefficient * NV H m.factors A = m.coefficient *
      (EV H (IE H v a) A * (EV H (IE H v b) A *
        (EV H (OE H v c) A * (EV H (OE H v e) A * NV H d.rest A))))
    rw [he,p4Q2PZ37ATX_out_val,p4Q2PZ37ATX_out_val]
  · have hh := d.len_eq
    rw [ha] at hh
    simp only [List.length_cons,List.length_nil] at hh
    change (2:ℕ)^m.factors.length = 2^(d.rest.length+1+1+1+1)
    congr 1
    omega
  · intro w hw
    have hh := d.support w hw
    rw [ha] at hh
    change a.source ≠ w ∧ v ≠ w ∧ b.source ≠ w ∧ v ≠ w ∧
      c.source ≠ w ∧ v ≠ w ∧ e.source ≠ w ∧ v ≠ w ∧ Off H w d.rest at hh
    obtain ⟨h₁,h₂,h₃,_,h₄,_,h₅,_,hr⟩ := hh
    change a.source ≠ w ∧ v ≠ w ∧ b.source ≠ w ∧ v ≠ w ∧
      v ≠ w ∧ c.source ≠ w ∧ v ≠ w ∧ e.source ≠ w ∧ Off H w d.rest
    exact ⟨h₁,h₂,h₃,h₂,h₂,h₄,h₂,h₅,hr⟩

theorem p4Q2PZ37ATY_zero_active_fixed (H : ℕ) (v : Vtx H) (m : Mon H)
    (d : Scan H v m.factors) (h : d.active = []) (u : G) (A : Cfg H 2) :
    TV H m (Act H v u A) = TV H m A := by
  have hval (B : Cfg H 2) : NV H m.factors B = NV H d.rest B := by
    have hh := d.eval_eq B
    rw [h] at hh
    exact hh
  change m.coefficient * NV H m.factors (Act H v u A) =
    m.coefficient * NV H m.factors A
  rw [hval,d.fixed,hval]

/-- The spectator structural gate is independently checked. A residual is
not a no-go for all possible rules. Already fixed is not strict elimination. -/
inductive p4Q2PZ37ATY_Outcome (H : ℕ) (v : Vtx H) (m : Mon H) : Type where
  | found : Lift H v m → p4Q2PZ37ATY_Outcome H v m
  | alreadyFixed (d : Scan H v m.factors) (zero : d.active = []) :
      p4Q2PZ37ATY_Outcome H v m
  | degreeResidual (d : Scan H v m.factors)
      (blocked : d.active.length ≠ 0 ∧ d.active.length ≠ 2 ∧ d.active.length ≠ 4) :
      p4Q2PZ37ATY_Outcome H v m
  | spectatorResidual (d : Scan H v m.factors) (blocked : ¬ Quiet H v d.rest) :
      p4Q2PZ37ATY_Outcome H v m

def p4Q2PZ37ATY_search (H : ℕ) (v : Vtx H) (m : Mon H) :
    p4Q2PZ37ATY_Outcome H v m := by
  let d := p4Q2PZ37ATX_scan H v m.factors
  by_cases hq : Quiet H v d.rest
  · exact match ha : d.active with
    | [] => .alreadyFixed d ha
    | [_] => .degreeResidual d (by rw [ha]; simp)
    | [a,b] => .found (p4Q2PZ37ATY_two H v m d a b ha hq)
    | [_,_,_] => .degreeResidual d (by rw [ha]; simp)
    | [a,b,c,e] => .found (p4Q2PZ37ATY_four H v m d a b c e ha hq)
    | _::_::_::_::_::tl => .degreeResidual d (by rw [ha]; simp only [List.length_cons]; omega)
  · exact .spectatorResidual d hq

/-- Append-only extension of the expression-level rewrite relation.
The prior strict ATW relation is not redefined. -/
def p4Q2PZ37ATY_rewrite (H : ℕ) (xs ys : List (Mon H)) : Prop :=
  ∃ (v : Vtx H) (m : Mon H) (r : Lift H v m) (pre post : List (Mon H)),
    xs = pre ++ (m :: post) ∧ ys = pre ++ (Out H r ++ post)
local notation "Rewrite" => p4Q2PZ37ATY_rewrite

theorem p4Q2PZ37ATY_rewrite_rank (H : ℕ) {xs ys : List (Mon H)} (h : Rewrite H xs ys) :
    Rank H ys < Rank H xs := by
  obtain ⟨v,m,r,pre,post,rfl,rfl⟩ := h
  simp only [p4Q2PZ37ATW_rank_append,p4Q2PZ37ATW_rank]
  have hr := p4Q2PZ37ATY_rank_lt H v m r
  omega

theorem p4Q2PZ37ATY_rewrite_weighted (H : ℕ) (beta : ℝ) {xs ys : List (Mon H)}
    (h : Rewrite H xs ys) (A : Cfg H 2) : WA H beta xs A = WA H beta ys A := by
  obtain ⟨v,m,r,pre,post,rfl,rfl⟩ := h
  change WA H beta (pre ++ ([m] ++ post)) A =
    WA H beta (pre ++ (Out H r ++ post)) A
  simp only [p4Q2PZ37ATW_weightedAvg_append,p4Q2PZ37ATY_weighted H beta v m r A]

theorem p4Q2PZ37ATY_rewrite_off (H : ℕ) {xs ys : List (Mon H)}
    (h : Rewrite H xs ys) (w : Vtx H) (hw : EOff H w xs) : EOff H w ys := by
  obtain ⟨v,m,r,pre,post,rfl,rfl⟩ := h
  simp only [p4Q2PZ37ATW_exprOff_append,p4Q2PZ37ATW_exprOff] at hw
  simp only [p4Q2PZ37ATW_exprOff_append]
  exact ⟨hw.1,p4Q2PZ37ATY_strict_retained H v m r w hw.2.1,hw.2.2⟩

theorem p4Q2PZ37ATY_sequence_bound (H : ℕ) (f : ℕ → List (Mon H))
    (h : ∀ n, Rewrite H (f n) (f (n+1))) (n : ℕ) :
    Rank H (f n) + n ≤ Rank H (f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := p4Q2PZ37ATY_rewrite_rank H (h n)
    omega

theorem p4Q2PZ37ATY_no_infinite_rewrite (H : ℕ) :
    ¬ ∃ f : ℕ → List (Mon H), ∀ n, Rewrite H (f n) (f (n+1)) := by
  rintro ⟨f,h⟩
  have hb := p4Q2PZ37ATY_sequence_bound H f h (Rank H (f 0)+1)
  omega

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_quiet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_off_quiet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_quiet_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_quiet_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_closed_separation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_appendMon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_attach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_appendMon_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_attach_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_appendMon_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_attach_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_attach_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_exprQuiet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_attach_quiet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_Lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_output
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_local_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_rank_lt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_quiet_output
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_strict_retained
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_strict_if_rest_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_zero_active_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_Outcome
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_search
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_rewrite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_rewrite_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_rewrite_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_rewrite_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_sequence_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATY_no_infinite_rewrite
