import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalFiniteNetworkRewriteV5_PZ37ATW
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATX R2A: proof-carrying endpoint scan, orientation normalization, closed spectator invariance and exact strict two/four candidate selection. A residual is relative to this search, not a universal no-go. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATX_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATX_two_pos

local instance p4Q2PZ37ATX_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATX_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATX_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATX_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATX_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATX_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATX_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATX_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATX_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATX_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ATX_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37ATX_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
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

theorem p4Q2PZ37ATX_net_append (H : ℕ) (xs ys : List (Edge H)) (A : Cfg H 2) :
    NV H (xs++ys) A = NV H xs A * NV H ys A := by
  induction xs with
  | nil => simp [p4Q2PZ37ATW_netVal]
  | cons e es ih =>
    change EV H e A * NV H (es++ys) A = (EV H e A * NV H es A) * NV H ys A
    rw [ih, mul_assoc]

theorem p4Q2PZ37ATX_off_append (H : ℕ) (v : Vtx H) (xs ys : List (Edge H)) :
    Off H v (xs++ys) ↔ Off H v xs ∧ Off H v ys := by
  induction xs with
  | nil => simp [p4Q2PZ37ATW_off]
  | cons e es ih =>
    change (e.source ≠ v ∧ e.target ≠ v ∧ Off H v (es++ys)) ↔
      (e.source ≠ v ∧ e.target ≠ v ∧ Off H v es) ∧ Off H v ys
    rw [ih]
    tauto

theorem p4Q2PZ37ATX_closed_fixed (H : ℕ) {v : Vtx H} (p : Pth H v v)
    (g : GaugeT H 2) (A : Cfg H 2) :
    Ch H p (GT H 2 g A) = Ch H p A := by
  unfold p4Q2PZ37ATV_char
  rw [p4Q2PZ37ATV_hol_covariant H p g A]
  exact p4Q2PZ37ATS_chi_conj (g v) (p4Q2PZ37ATV_hol H A p)

structure p4Q2PZ37ATX_Incoming (H : ℕ) (v : Vtx H) where
  source : Vtx H
  path : Pth H source v
  away : source ≠ v
local notation "Inc" => p4Q2PZ37ATX_Incoming

def p4Q2PZ37ATX_inEdge (H : ℕ) (v : Vtx H) (x : Inc H v) : Edge H :=
  Pack H x.path
local notation "IE" => p4Q2PZ37ATX_inEdge

def p4Q2PZ37ATX_outEdge (H : ℕ) (v : Vtx H) (x : Inc H v) : Edge H :=
  Pack H (Rev H x.path)
local notation "OE" => p4Q2PZ37ATX_outEdge

theorem p4Q2PZ37ATX_out_val (H : ℕ) (v : Vtx H) (x : Inc H v) (A : Cfg H 2) :
    EV H (OE H v x) A = EV H (IE H v x) A :=
  p4Q2PZ37ATV_char_rev H x.path A

/-- Normalized active factors and invariant spectators. Closed spectators
remain in the support; zero loops is needed for the strict ATW interface. -/
structure p4Q2PZ37ATX_Scan (H : ℕ) (v : Vtx H) (fs : List (Edge H)) where
  active : List (Inc H v)
  rest : List (Edge H)
  loops : ℕ
  len_eq : active.length + rest.length = fs.length
  touch_eq : Touch H v fs = active.length + loops
  eval_eq : ∀ A : Cfg H 2, NV H fs A = NV H (active.map (IE H v) ++ rest) A
  fixed : ∀ (u : G) (A : Cfg H 2), NV H rest (Act H v u A) = NV H rest A
  strict : loops = 0 → Off H v rest
  support : ∀ w : Vtx H, Off H w fs → Off H w (active.map (IE H v) ++ rest)
local notation "Scan" => p4Q2PZ37ATX_Scan

private def p4Q2PZ37ATX_pushActive (H : ℕ) (v : Vtx H)
    {fs : List (Edge H)} (e : Edge H) (x : Inc H v) (d : Scan H v fs)
    (he : ∀ A : Cfg H 2, EV H e A = EV H (IE H v x) A)
    (ht : e.source = v ∨ e.target = v)
    (hs : ∀ w : Vtx H, e.source ≠ w ∧ e.target ≠ w →
      x.source ≠ w ∧ v ≠ w) : Scan H v (e::fs) where
  active := x::d.active
  rest := d.rest
  loops := d.loops
  len_eq := by
    have hh := d.len_eq
    simp only [List.length_cons]
    omega
  touch_eq := by
    change (if e.source = v ∨ e.target = v then 1 else 0) + Touch H v fs =
      (x::d.active).length + d.loops
    rw [if_pos ht,d.touch_eq]
    simp only [List.length_cons]
    omega
  eval_eq := by
    intro A
    change EV H e A * NV H fs A = EV H (IE H v x) A *
      NV H (d.active.map (IE H v) ++ d.rest) A
    rw [he,d.eval_eq]
  fixed := d.fixed
  strict := d.strict
  support := by
    intro w hw
    change e.source ≠ w ∧ e.target ≠ w ∧ Off H w fs at hw
    obtain ⟨hsw,htw,hr⟩ := hw
    have hx := hs w ⟨hsw,htw⟩
    change x.source ≠ w ∧ v ≠ w ∧ Off H w (d.active.map (IE H v) ++ d.rest)
    exact ⟨hx.1,hx.2,d.support w hr⟩

private def p4Q2PZ37ATX_pushRest (H : ℕ) (v : Vtx H)
    {fs : List (Edge H)} (e : Edge H) (d : Scan H v fs) (ell : ℕ)
    (ht : (if e.source = v ∨ e.target = v then 1 else 0) = ell)
    (hs : ell = 0 → e.source ≠ v ∧ e.target ≠ v)
    (hf : ∀ (u : G) (A : Cfg H 2), EV H e (Act H v u A) = EV H e A) :
    Scan H v (e::fs) where
  active := d.active
  rest := e::d.rest
  loops := ell+d.loops
  len_eq := by
    have hh := d.len_eq
    simp only [List.length_cons]
    omega
  touch_eq := by
    change (if e.source = v ∨ e.target = v then 1 else 0) + Touch H v fs =
      d.active.length + (ell+d.loops)
    rw [ht,d.touch_eq]
    omega
  eval_eq := by
    intro A
    change EV H e A * NV H fs A = NV H (d.active.map (IE H v) ++ (e::d.rest)) A
    rw [d.eval_eq,p4Q2PZ37ATX_net_append,p4Q2PZ37ATX_net_append]
    change EV H e A * (NV H (d.active.map (IE H v)) A * NV H d.rest A) =
      NV H (d.active.map (IE H v)) A * (EV H e A * NV H d.rest A)
    ring
  fixed := by
    intro u A
    change EV H e (Act H v u A) * NV H d.rest (Act H v u A) =
      EV H e A * NV H d.rest A
    rw [hf,d.fixed]
  strict := by
    intro hz
    have h₁ : ell = 0 := by omega
    have h₂ : d.loops = 0 := by omega
    exact ⟨(hs h₁).1,(hs h₁).2,d.strict h₂⟩
  support := by
    intro w hw
    change e.source ≠ w ∧ e.target ≠ w ∧ Off H w fs at hw
    obtain ⟨hsw,htw,hr⟩ := hw
    have hh := (p4Q2PZ37ATX_off_append H w _ _).mp (d.support w hr)
    exact (p4Q2PZ37ATX_off_append H w _ _).mpr ⟨hh.1,hsw,htw,hh.2⟩

def p4Q2PZ37ATX_scan (H : ℕ) (v : Vtx H) (fs : List (Edge H)) : Scan H v fs := by
  induction fs with
  | nil =>
    exact ⟨[],[],0,rfl,rfl,fun _ => rfl,fun _ _ => rfl,fun _ => trivial,fun _ _ => trivial⟩
  | cons e es d =>
    rcases e with ⟨s,t,p⟩
    by_cases hs : s = v
    · subst s
      by_cases ht : t = v
      · subst t
        refine p4Q2PZ37ATX_pushRest H v ⟨v,v,p⟩ d 1 ?_ ?_ ?_
        · exact if_pos (Or.inl rfl)
        · intro h
          omega
        · intro u A
          exact p4Q2PZ37ATX_closed_fixed H p (SG H v u) A
      · refine p4Q2PZ37ATX_pushActive H v ⟨v,t,p⟩ ⟨t,Rev H p,ht⟩ d ?_ (Or.inl rfl) ?_
        · intro A
          exact (p4Q2PZ37ATV_char_rev H p A).symm
        · intro w hw
          exact ⟨hw.2,hw.1⟩
    · by_cases ht : t = v
      · subst t
        exact p4Q2PZ37ATX_pushActive H v ⟨s,v,p⟩ ⟨s,p,hs⟩ d
          (fun _ => rfl) (Or.inr rfl) (fun _ hw => hw)
      · refine p4Q2PZ37ATX_pushRest H v ⟨s,t,p⟩ d 0 ?_ (fun _ => ⟨hs,ht⟩) ?_
        · exact if_neg (fun h => h.elim hs ht)
        · intro u A
          exact p4Q2PZ37ATV_char_off H p v hs ht u A

/-- Reattach a verified normalized rule to its original input, preserving
both its exact semantics and every previous strict endpoint exclusion. -/
def p4Q2PZ37ATX_retarget (H : ℕ) (m : Mon H) (r : Cert H)
    (hv : ∀ A : Cfg H 2, TV H m A = TV H r.input A)
    (hb : Budget H m = Budget H r.input)
    (hs : ∀ w : Vtx H, Off H w m.factors → Off H w r.input.factors) : Cert H where
  vertex := r.vertex
  input := m
  output := r.output
  local_exact := by
    intro A
    rw [show TV H m = TV H r.input from funext hv]
    exact r.local_exact A
  rank_lt := by
    rw [hb]
    exact r.rank_lt
  eliminated := r.eliminated
  retained := fun w hw => r.retained w (hs w hw)

structure p4Q2PZ37ATX_Found (H : ℕ) (v : Vtx H) (m : Mon H) where
  rule : Cert H
  input_eq : rule.input = m
  vertex_eq : rule.vertex = v
local notation "Found" => p4Q2PZ37ATX_Found

def p4Q2PZ37ATX_two (H : ℕ) (v : Vtx H) (m : Mon H)
    (d : Scan H v m.factors) (a b : Inc H v)
    (ha : d.active = [a,b]) (hz : d.loops = 0) : Found H v m := by
  let fs := IE H v a :: OE H v b :: d.rest
  let r := p4Q2PZ37ATW_ruleTwo H a.path (Rev H b.path) a.away b.away
    m.coefficient fs d.rest (List.Perm.refl _) (d.strict hz)
  have hv (A : Cfg H 2) : TV H m A = TV H r.input A := by
    have he := d.eval_eq A
    rw [ha] at he
    change NV H m.factors A = EV H (IE H v a) A *
      (EV H (IE H v b) A * NV H d.rest A) at he
    change m.coefficient * NV H m.factors A = m.coefficient *
      (EV H (IE H v a) A * (EV H (OE H v b) A * NV H d.rest A))
    rw [he,p4Q2PZ37ATX_out_val]
  have hb : Budget H m = Budget H r.input := by
    have hh := d.len_eq
    rw [ha] at hh
    simp only [List.length_cons,List.length_nil] at hh
    change (2:ℕ)^m.factors.length = 2^(d.rest.length+1+1)
    congr 1
    omega
  have hs (w : Vtx H) (hw : Off H w m.factors) : Off H w r.input.factors := by
    have hh := d.support w hw
    rw [ha] at hh
    change a.source ≠ w ∧ v ≠ w ∧ b.source ≠ w ∧ v ≠ w ∧ Off H w d.rest at hh
    obtain ⟨h₁,h₂,h₃,_,hr⟩ := hh
    change a.source ≠ w ∧ v ≠ w ∧ v ≠ w ∧ b.source ≠ w ∧ Off H w d.rest
    exact ⟨h₁,h₂,h₂,h₃,hr⟩
  exact ⟨p4Q2PZ37ATX_retarget H m r hv hb hs,rfl,rfl⟩

def p4Q2PZ37ATX_four (H : ℕ) (v : Vtx H) (m : Mon H)
    (d : Scan H v m.factors) (a b c e : Inc H v)
    (ha : d.active = [a,b,c,e]) (hz : d.loops = 0) : Found H v m := by
  let fs := IE H v a :: IE H v b :: OE H v c :: OE H v e :: d.rest
  let r := p4Q2PZ37ATW_ruleFour H a.path b.path (Rev H c.path) (Rev H e.path)
    a.away b.away c.away e.away m.coefficient fs d.rest (List.Perm.refl _) (d.strict hz)
  have hv (A : Cfg H 2) : TV H m A = TV H r.input A := by
    have he := d.eval_eq A
    rw [ha] at he
    change NV H m.factors A = EV H (IE H v a) A * (EV H (IE H v b) A *
      (EV H (IE H v c) A * (EV H (IE H v e) A * NV H d.rest A))) at he
    change m.coefficient * NV H m.factors A = m.coefficient *
      (EV H (IE H v a) A * (EV H (IE H v b) A *
        (EV H (OE H v c) A * (EV H (OE H v e) A * NV H d.rest A))))
    rw [he,p4Q2PZ37ATX_out_val,p4Q2PZ37ATX_out_val]
  have hb : Budget H m = Budget H r.input := by
    have hh := d.len_eq
    rw [ha] at hh
    simp only [List.length_cons,List.length_nil] at hh
    change (2:ℕ)^m.factors.length = 2^(d.rest.length+1+1+1+1)
    congr 1
    omega
  have hs (w : Vtx H) (hw : Off H w m.factors) : Off H w r.input.factors := by
    have hh := d.support w hw
    rw [ha] at hh
    change a.source ≠ w ∧ v ≠ w ∧ b.source ≠ w ∧ v ≠ w ∧
      c.source ≠ w ∧ v ≠ w ∧ e.source ≠ w ∧ v ≠ w ∧ Off H w d.rest at hh
    obtain ⟨h₁,h₂,h₃,_,h₄,_,h₅,_,hr⟩ := hh
    change a.source ≠ w ∧ v ≠ w ∧ b.source ≠ w ∧ v ≠ w ∧
      v ≠ w ∧ c.source ≠ w ∧ v ≠ w ∧ e.source ≠ w ∧ Off H w d.rest
    exact ⟨h₁,h₂,h₃,h₂,h₂,h₄,h₂,h₅,hr⟩
  exact ⟨p4Q2PZ37ATX_retarget H m r hv hb hs,rfl,rfl⟩

/-- The failure witness is only about the strict, normalized 2/4 search. -/
inductive p4Q2PZ37ATX_Outcome (H : ℕ) (v : Vtx H) (m : Mon H) : Type where
  | found : Found H v m → p4Q2PZ37ATX_Outcome H v m
  | residual (d : Scan H v m.factors)
      (blocked : d.loops ≠ 0 ∨ (d.active.length ≠ 2 ∧ d.active.length ≠ 4)) :
      p4Q2PZ37ATX_Outcome H v m

def p4Q2PZ37ATX_search (H : ℕ) (v : Vtx H) (m : Mon H) :
    p4Q2PZ37ATX_Outcome H v m := by
  let d := p4Q2PZ37ATX_scan H v m.factors
  by_cases hz : d.loops = 0
  · exact match ha : d.active with
    | [] => .residual d (Or.inr (by rw [ha]; simp))
    | [_] => .residual d (Or.inr (by rw [ha]; simp))
    | [a,b] => .found (p4Q2PZ37ATX_two H v m d a b ha hz)
    | [_,_,_] => .residual d (Or.inr (by rw [ha]; simp))
    | [a,b,c,e] => .found (p4Q2PZ37ATX_four H v m d a b c e ha hz)
    | _::_::_::_::_::tl => .residual d (Or.inr (by rw [ha]; simp only [List.length_cons]; omega))
  · exact .residual d (Or.inl hz)

theorem p4Q2PZ37ATX_found_rewrite (H : ℕ) (v : Vtx H) (m : Mon H)
    (f : Found H v m) :
    p4Q2PZ37ATW_rewrite H [m] f.rule.output := by
  refine ⟨f.rule,[],[],?_,?_⟩
  · change [m] = [f.rule.input]
    rw [f.input_eq]
  · simp

theorem p4Q2PZ37ATX_found_weighted (H : ℕ) (beta : ℝ) (v : Vtx H) (m : Mon H)
    (f : Found H v m) (A : Cfg H 2) :
    p4Q2PZ37ATW_weightedAvg H beta [m] A =
      p4Q2PZ37ATW_weightedAvg H beta f.rule.output A :=
  p4Q2PZ37ATW_rewrite_weighted H beta (p4Q2PZ37ATX_found_rewrite H v m f) A

theorem p4Q2PZ37ATX_found_rank (H : ℕ) (v : Vtx H) (m : Mon H)
    (f : Found H v m) :
    p4Q2PZ37ATW_rank H f.rule.output < Budget H m := by
  have h := f.rule.rank_lt
  rw [f.input_eq] at h
  exact h

theorem p4Q2PZ37ATX_found_eliminated (H : ℕ) (v : Vtx H) (m : Mon H)
    (f : Found H v m) : p4Q2PZ37ATW_exprOff H v f.rule.output := by
  have h := f.rule.eliminated
  rw [f.vertex_eq] at h
  exact h

theorem p4Q2PZ37ATX_scan_touch (H : ℕ) (v : Vtx H) (fs : List (Edge H)) :
    Touch H v fs = (p4Q2PZ37ATX_scan H v fs).active.length +
      (p4Q2PZ37ATX_scan H v fs).loops :=
  (p4Q2PZ37ATX_scan H v fs).touch_eq

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_net_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_off_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_closed_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_Incoming
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_inEdge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_outEdge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_out_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_Scan
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_scan
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_retarget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_Found
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_Outcome
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_search
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_found_rewrite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_found_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_found_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_found_eliminated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATX_scan_touch
