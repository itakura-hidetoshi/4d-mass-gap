import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSixthInvariantTensorV5_PZ37AUB
import Mathlib.Tactic

/-! AUC R3A: exact six-active vertex contraction on the existing ATX
orientation scan, with all fifteen explicit pairings and untouched quiet
spectators. Factorial descent uses the actual AUA network budget. This
is a separate certificate calculus, not a redefinition of ATW or ATY.
No arbitrary even-degree rule, link-integral or uniform gap claim. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000
universe i

private theorem p4Q2PZ37AUC_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37AUC_two_pos

local instance p4Q2PZ37AUC_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37AUC_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37AUC_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37AUC_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37AUC_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37AUC_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37AUC_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37AUC_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37AUC_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37AUC_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37AUC_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37AUC_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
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
local notation "Attach" => p4Q2PZ37ATY_attach


local notation "Quiet" => p4Q2PZ37ATY_quiet
local notation "EQ" => p4Q2PZ37ATY_exprQuiet
local notation "NB" => p4Q2PZ37AUA_networkBudget
local notation "FB" => p4Q2PZ37AUA_factorBudget
local notation "PC" => p4Q2PZ37AUA_pairCount
local notation "PS" => p4Q2PZ37AUB_pairSix
local notation "SP" => p4Q2PZ37AUB_sixProduct

abbrev p4Q2PZ37AUC_Row := (Fin 6 × Fin 6) × (Fin 6 × Fin 6) × (Fin 6 × Fin 6)
local notation "Row" => p4Q2PZ37AUC_Row

def p4Q2PZ37AUC_rows : List Row :=
  [((0,1),(2,3),(4,5)),
    ((0,1),(2,4),(3,5)),
    ((0,1),(2,5),(3,4)),
    ((0,2),(1,3),(4,5)),
    ((0,2),(1,4),(3,5)),
    ((0,2),(1,5),(3,4)),
    ((0,3),(1,2),(4,5)),
    ((0,3),(1,4),(2,5)),
    ((0,3),(1,5),(2,4)),
    ((0,4),(1,2),(3,5)),
    ((0,4),(1,3),(2,5)),
    ((0,4),(1,5),(2,3)),
    ((0,5),(1,2),(3,4)),
    ((0,5),(1,3),(2,4)),
    ((0,5),(1,4),(2,3))]
local notation "Rows" => p4Q2PZ37AUC_rows

theorem p4Q2PZ37AUC_rows_length : (Rows).length = 15 := by decide
theorem p4Q2PZ37AUC_rows_nodup : (Rows).Nodup := by decide

/-- Each literal row uses six distinct labelled slots. -/
theorem p4Q2PZ37AUC_row_valid (r : Row) (hr : r ∈ Rows) :
    ([r.1.1,r.1.2,r.2.1.1,r.2.1.2,r.2.2.1,r.2.2.2] : List (Fin 6)).Nodup := by
  simp only [p4Q2PZ37AUC_rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def p4Q2PZ37AUC_activeList (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v) : List (Inc H v) :=
  [p 0,p 1,p 2,p 3,p 4,p 5]
local notation "Active" => p4Q2PZ37AUC_activeList

theorem p4Q2PZ37AUC_active_val (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v)
    (A : Cfg H 2) :
    NV H ((Active H v p).map (IE H v)) A = SP (fun i => Ch H (p i).path A) := by
  change Ch H (p 0).path A * (Ch H (p 1).path A * (Ch H (p 2).path A * (Ch H (p 3).path A * (Ch H (p 4).path A * (Ch H (p 5).path A * (1)))))) = _
  unfold p4Q2PZ37AUB_sixProduct
  ring

def p4Q2PZ37AUC_pairEdge (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v)
    (i j : Fin 6) : Edge H :=
  Pack H (Join H (p i).path (Rev H (p j).path))
local notation "PE" => p4Q2PZ37AUC_pairEdge

def p4Q2PZ37AUC_rowMon (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v)
    (c : ℝ) (r : Row) : Mon H :=
  ⟨c/192,[PE H v p r.1.1 r.1.2,PE H v p r.2.1.1 r.2.1.2,PE H v p r.2.2.1 r.2.2.2]⟩
local notation "RM" => p4Q2PZ37AUC_rowMon

def p4Q2PZ37AUC_core (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v) (c : ℝ) : List (Mon H) :=
  (Rows).map (RM H v p c)
local notation "Core" => p4Q2PZ37AUC_core

theorem p4Q2PZ37AUC_core_length (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v) (c : ℝ) :
    (Core H v p c).length = 15 := by
  rw [p4Q2PZ37AUC_core,List.length_map,p4Q2PZ37AUC_rows_length]

theorem p4Q2PZ37AUC_core_val (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v) (c : ℝ)
    (A : Cfg H 2) :
    Eval H (Core H v p c) A =
      c*(PS (fun i j : Fin 6 => Ch H (Join H (p i).path (Rev H (p j).path)) A) 0 1 2 3 4 5 / 192) := by
  change (c/192) * (Ch H (Join H (p 0).path (Rev H (p 1).path)) A * (Ch H (Join H (p 2).path (Rev H (p 3).path)) A * (Ch H (Join H (p 4).path (Rev H (p 5).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 1).path)) A * (Ch H (Join H (p 2).path (Rev H (p 4).path)) A * (Ch H (Join H (p 3).path (Rev H (p 5).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 1).path)) A * (Ch H (Join H (p 2).path (Rev H (p 5).path)) A * (Ch H (Join H (p 3).path (Rev H (p 4).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 2).path)) A * (Ch H (Join H (p 1).path (Rev H (p 3).path)) A * (Ch H (Join H (p 4).path (Rev H (p 5).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 2).path)) A * (Ch H (Join H (p 1).path (Rev H (p 4).path)) A * (Ch H (Join H (p 3).path (Rev H (p 5).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 2).path)) A * (Ch H (Join H (p 1).path (Rev H (p 5).path)) A * (Ch H (Join H (p 3).path (Rev H (p 4).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 3).path)) A * (Ch H (Join H (p 1).path (Rev H (p 2).path)) A * (Ch H (Join H (p 4).path (Rev H (p 5).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 3).path)) A * (Ch H (Join H (p 1).path (Rev H (p 4).path)) A * (Ch H (Join H (p 2).path (Rev H (p 5).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 3).path)) A * (Ch H (Join H (p 1).path (Rev H (p 5).path)) A * (Ch H (Join H (p 2).path (Rev H (p 4).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 4).path)) A * (Ch H (Join H (p 1).path (Rev H (p 2).path)) A * (Ch H (Join H (p 3).path (Rev H (p 5).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 4).path)) A * (Ch H (Join H (p 1).path (Rev H (p 3).path)) A * (Ch H (Join H (p 2).path (Rev H (p 5).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 4).path)) A * (Ch H (Join H (p 1).path (Rev H (p 5).path)) A * (Ch H (Join H (p 2).path (Rev H (p 3).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 5).path)) A * (Ch H (Join H (p 1).path (Rev H (p 2).path)) A * (Ch H (Join H (p 3).path (Rev H (p 4).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 5).path)) A * (Ch H (Join H (p 1).path (Rev H (p 3).path)) A * (Ch H (Join H (p 2).path (Rev H (p 4).path)) A * 1))) + (
      (c/192) * (Ch H (Join H (p 0).path (Rev H (p 5).path)) A * (Ch H (Join H (p 1).path (Rev H (p 4).path)) A * (Ch H (Join H (p 2).path (Rev H (p 3).path)) A * 1))) + (
      0))))))))))))))) = _
  unfold p4Q2PZ37AUB_pairSix
  ring

private theorem p4Q2PZ37AUC_row_off (H : ℕ) (v w : Vtx H) (p : Fin 6 → Inc H v)
    (c : ℝ) (r : Row) (hs : ∀ i, (p i).source ≠ w) :
    Off H w (RM H v p c r).factors := by
  change (p r.1.1).source ≠ w ∧ (p r.1.2).source ≠ w ∧
    (p r.2.1.1).source ≠ w ∧ (p r.2.1.2).source ≠ w ∧
    (p r.2.2.1).source ≠ w ∧ (p r.2.2.2).source ≠ w ∧ True
  exact ⟨hs _,hs _,hs _,hs _,hs _,hs _,trivial⟩

theorem p4Q2PZ37AUC_core_off (H : ℕ) (v w : Vtx H) (p : Fin 6 → Inc H v)
    (c : ℝ) (hs : ∀ i, (p i).source ≠ w) : EOff H w (Core H v p c) := by
  have hh : ∀ rs : List Row, EOff H w (rs.map (RM H v p c)) := by
    intro rs
    induction rs with
    | nil => trivial
    | cons q qs ih =>
      change Off H w (RM H v p c q).factors ∧ EOff H w (qs.map (RM H v p c))
      exact ⟨p4Q2PZ37AUC_row_off H v w p c q hs,ih⟩
  exact hh Rows

def p4Q2PZ37AUC_output (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v) (c : ℝ)
    (rest : List (Edge H)) : List (Mon H) :=
  Attach H rest (Core H v p c)
local notation "Out" => p4Q2PZ37AUC_output

theorem p4Q2PZ37AUC_output_length (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v) (c : ℝ)
    (rest : List (Edge H)) : (Out H v p c rest).length = 15 := by
  rw [p4Q2PZ37AUC_output,p4Q2PZ37ATY_attach,List.length_map,p4Q2PZ37AUC_core_length]

theorem p4Q2PZ37AUC_output_degree (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v) (c : ℝ)
    (rest : List (Edge H)) (x : Mon H) (hx : x ∈ Out H v p c rest) :
    x.factors.length = rest.length+3 := by
  change x ∈ (Core H v p c).map (p4Q2PZ37ATY_appendMon H rest) at hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  change q ∈ (Rows).map (RM H v p c) at hq
  obtain ⟨z,_hz,rfl⟩ := List.mem_map.mp hq
  change ([PE H v p z.1.1 z.1.2,PE H v p z.2.1.1 z.2.1.2,
    PE H v p z.2.2.1 z.2.2.2]++rest).length = rest.length+3
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

theorem p4Q2PZ37AUC_output_budget (H : ℕ) (v : Vtx H) (m : Mon H)
    (d : Scan H v m.factors) (p : Fin 6 → Inc H v)
    (ha : d.active = Active H v p) :
    NB H (Out H v p m.coefficient d.rest) < NB H [m] := by
  apply p4Q2PZ37AUA_networkBudget_decrease H 2 d.rest.length
  · have hh := d.len_eq
    rw [ha] at hh
    change 6+d.rest.length = m.factors.length at hh
    omega
  · rw [p4Q2PZ37AUC_output_length]
    decide
  · intro x hx
    rw [p4Q2PZ37AUC_output_degree H v p m.coefficient d.rest x hx]

theorem p4Q2PZ37AUC_local_exact (H : ℕ) (v : Vtx H) (m : Mon H)
    (d : Scan H v m.factors) (p : Fin 6 → Inc H v)
    (ha : d.active = Active H v p) (A : Cfg H 2) :
    VA H v (TV H m) A = Eval H (Out H v p m.coefficient d.rest) A := by
  have he : TV H m = fun B => (m.coefficient*NV H d.rest B) *
      SP (fun i => Ch H (p i).path B) := by
    funext B
    change m.coefficient*NV H m.factors B = _
    rw [d.eval_eq B,ha,p4Q2PZ37ATX_net_append,p4Q2PZ37AUC_active_val]
    ring
  have hf (u : G) (B : Cfg H 2) :
      m.coefficient*NV H d.rest (Act H v u B) = m.coefficient*NV H d.rest B := by
    rw [d.fixed]
  rw [he,p4Q2PZ37ATS_vertexAverage_mul_fixed H v _ _ hf A,
    p4Q2PZ37AUB_incoming_six_closed H v (fun i => (p i).source)
      (fun i => (p i).path) (fun i => (p i).away) A]
  change _ = Eval H (Attach H d.rest (Core H v p m.coefficient)) A
  rw [p4Q2PZ37ATY_attach_val,p4Q2PZ37AUC_core_val]
  ring

theorem p4Q2PZ37AUC_quiet_output (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v)
    (c : ℝ) (rest : List (Edge H)) (hq : Quiet H v rest) : EQ H v (Out H v p c rest) :=
  p4Q2PZ37ATY_attach_quiet H v rest (Core H v p c) hq
    (p4Q2PZ37AUC_core_off H v v p c (fun i => (p i).away))

theorem p4Q2PZ37AUC_strict_output (H : ℕ) (v : Vtx H) (p : Fin 6 → Inc H v)
    (c : ℝ) (rest : List (Edge H)) (hr : Off H v rest) : EOff H v (Out H v p c rest) :=
  p4Q2PZ37ATY_attach_off H v rest (Core H v p c) hr
    (p4Q2PZ37AUC_core_off H v v p c (fun i => (p i).away))

theorem p4Q2PZ37AUC_retained (H : ℕ) (v : Vtx H) (m : Mon H)
    (d : Scan H v m.factors) (p : Fin 6 → Inc H v)
    (ha : d.active = Active H v p) (w : Vtx H) (hw : Off H w m.factors) :
    EOff H w (Out H v p m.coefficient d.rest) := by
  have hh := d.support w hw
  rw [ha,p4Q2PZ37ATX_off_append] at hh
  have hs (i : Fin 6) : (p i).source ≠ w := by
    have hm : p i ∈ Active H v p := by
      fin_cases i <;> simp [p4Q2PZ37AUC_activeList]
    have hi : IE H v (p i) ∈ (Active H v p).map (IE H v) :=
      List.mem_map.mpr ⟨p i,hm,rfl⟩
    exact ((p4Q2PZ37ATW_off_iff H w _).mp hh.1 _ hi).1
  exact p4Q2PZ37ATY_attach_off H w d.rest (Core H v p m.coefficient) hh.2
    (p4Q2PZ37AUC_core_off H v w p m.coefficient hs)

/-- A separate factorial-ranked certificate. Quiet is not strict Off. -/
structure p4Q2PZ37AUC_Rule (H : ℕ) (v : Vtx H) (m : Mon H) where
  output : List (Mon H)
  local_exact : ∀ A : Cfg H 2, VA H v (TV H m) A = Eval H output A
  budget_lt : NB H output < NB H [m]
  quiet : EQ H v output
  retained : ∀ w : Vtx H, Off H w m.factors → EOff H w output
local notation "FR" => p4Q2PZ37AUC_Rule

def p4Q2PZ37AUC_ruleSix (H : ℕ) (v : Vtx H) (m : Mon H)
    (d : Scan H v m.factors) (p : Fin 6 → Inc H v)
    (ha : d.active = Active H v p) (hq : Quiet H v d.rest) : FR H v m where
  output := Out H v p m.coefficient d.rest
  local_exact := p4Q2PZ37AUC_local_exact H v m d p ha
  budget_lt := p4Q2PZ37AUC_output_budget H v m d p ha
  quiet := p4Q2PZ37AUC_quiet_output H v p m.coefficient d.rest hq
  retained := p4Q2PZ37AUC_retained H v m d p ha

/-- The actual direction-normalizing ATX scan, not a guessed orientation. -/
def p4Q2PZ37AUC_scanSix (H : ℕ) (v : Vtx H) (m : Mon H) (p : Fin 6 → Inc H v)
    (ha : (p4Q2PZ37ATX_scan H v m.factors).active = Active H v p)
    (hq : Quiet H v (p4Q2PZ37ATX_scan H v m.factors).rest) : FR H v m :=
  p4Q2PZ37AUC_ruleSix H v m (p4Q2PZ37ATX_scan H v m.factors) p ha hq

theorem p4Q2PZ37AUC_weighted (H : ℕ) (beta : ℝ) (v : Vtx H) (m : Mon H)
    (r : FR H v m) (A : Cfg H 2) : WA H beta [m] A = WA H beta r.output A := by
  let f : Cfg H 2 → ℝ := fun B => W H 2 beta B*TV H m B
  have hw (u : G) (B : Cfg H 2) : W H 2 beta (Act H v u B) = W H 2 beta B :=
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta
      (SG H v u) B
  have hc : Continuous f :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_continuous H 2 beta).mul
      (p4Q2PZ37ATW_term_continuous H m)
  have hh : VA H v f = fun B => W H 2 beta B*Eval H r.output B := by
    funext B
    change VA H v (fun C => W H 2 beta C*TV H m C) B = _
    rw [p4Q2PZ37ATS_vertexAverage_mul_fixed H v (W H 2 beta) _ hw B,r.local_exact B]
  calc
    _ = Avg H f A := by
      unfold p4Q2PZ37ATW_weightedAvg f
      simp only [p4Q2PZ37ATW_exprVal,add_zero]
    _ = Avg H (VA H v f) A := (p4Q2PZ37ATR_global_after_local H v f hc A).symm
    _ = _ := congrArg (fun k : Cfg H 2 → ℝ => Avg H k A) hh

theorem p4Q2PZ37AUC_budget_append (H : ℕ) (xs ys : List (Mon H)) :
    NB H (xs++ys) = NB H xs + NB H ys := by
  induction xs with
  | nil => simp [p4Q2PZ37AUA_networkBudget,p4Q2PZ37AUA_factorBudget]
  | cons x xs ih =>
    change Nat.factorial x.factors.length + NB H (xs++ys) =
      (Nat.factorial x.factors.length + NB H xs) + NB H ys
    rw [ih,Nat.add_assoc]

def p4Q2PZ37AUC_rewrite (H : ℕ) (xs ys : List (Mon H)) : Prop :=
  ∃ (v : Vtx H) (m : Mon H) (r : FR H v m) (pre post : List (Mon H)),
    xs = pre ++ (m::post) ∧ ys = pre ++ (r.output++post)
local notation "FRW" => p4Q2PZ37AUC_rewrite

theorem p4Q2PZ37AUC_rewrite_budget (H : ℕ) {xs ys : List (Mon H)} (h : FRW H xs ys) :
    NB H ys < NB H xs := by
  obtain ⟨v,m,r,pre,post,rfl,rfl⟩ := h
  rw [p4Q2PZ37AUC_budget_append,p4Q2PZ37AUC_budget_append,p4Q2PZ37AUC_budget_append]
  change NB H pre + (NB H r.output + NB H post) <
    NB H pre + (Nat.factorial m.factors.length + NB H post)
  have hh := r.budget_lt
  change NB H r.output < Nat.factorial m.factors.length + 0 at hh
  omega

theorem p4Q2PZ37AUC_rewrite_weighted (H : ℕ) (beta : ℝ) {xs ys : List (Mon H)}
    (h : FRW H xs ys) (A : Cfg H 2) : WA H beta xs A = WA H beta ys A := by
  obtain ⟨v,m,r,pre,post,rfl,rfl⟩ := h
  change WA H beta (pre ++ ([m] ++ post)) A = WA H beta (pre ++ (r.output++post)) A
  simp only [p4Q2PZ37ATW_weightedAvg_append,p4Q2PZ37AUC_weighted H beta v m r A]

theorem p4Q2PZ37AUC_rewrite_off (H : ℕ) {xs ys : List (Mon H)}
    (h : FRW H xs ys) (w : Vtx H) (hw : EOff H w xs) : EOff H w ys := by
  obtain ⟨v,m,r,pre,post,rfl,rfl⟩ := h
  simp only [p4Q2PZ37ATW_exprOff_append,p4Q2PZ37ATW_exprOff] at hw
  simp only [p4Q2PZ37ATW_exprOff_append]
  exact ⟨hw.1,r.retained w hw.2.1,hw.2.2⟩

theorem p4Q2PZ37AUC_sequence_bound (H : ℕ) (f : ℕ → List (Mon H))
    (h : ∀ n, FRW H (f n) (f (n+1))) (n : ℕ) :
    NB H (f n) + n ≤ NB H (f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := p4Q2PZ37AUC_rewrite_budget H (h n)
    omega

theorem p4Q2PZ37AUC_no_infinite_rewrite (H : ℕ) :
    ¬ ∃ f : ℕ → List (Mon H), ∀ n, FRW H (f n) (f (n+1)) := by
  rintro ⟨f,h⟩
  have hb := p4Q2PZ37AUC_sequence_bound H f h (NB H (f 0)+1)
  omega

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_Row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_rows_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_rows_nodup
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_row_valid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_activeList
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_active_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_pairEdge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_rowMon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_core
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_core_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_core_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_core_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_output
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_output_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_output_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_output_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_local_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_quiet_output
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_strict_output
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_retained
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_Rule
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_ruleSix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_scanSix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_budget_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_rewrite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_rewrite_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_rewrite_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_rewrite_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_sequence_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUC_no_infinite_rewrite
