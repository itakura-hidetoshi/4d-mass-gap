import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalCanonicalOrbitBijectionV5_PZ37AUH
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSixthNetworkFactorialRewriteV5_PZ37AUC
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! AUI R2A: actual endpoint-typed arbitrary positive even Haar contraction.
Use the exact AUH recursive rows and AUB endpoint inner product identity.
Reuse the original ATX scan, ATY quiet attachment and AUC factorial
certificate calculus; odd zero is separately lifted to that same calculus.
No change to physical root, link integral, representation completeness,
worldsheet duality or continuum gap. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000
universe i

private theorem p4Q2PZ37AUI_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37AUI_two_pos

local instance p4Q2PZ37AUI_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37AUI_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37AUI_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37AUI_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37AUI_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37AUI_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37AUI_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37AUI_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37AUI_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37AUI_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37AUI_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37AUI_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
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


local notation "Idx" => p4Q2PZ37AUG_Slots
local notation "SE" => p4Q2PZ37AUG_slotEquiv
local notation "Rows" => p4Q2PZ37AUH_rows
local notation "Labels" => p4Q2PZ37AUH_labels
local notation "LW" => p4Q2PZ37AUH_listWeight
local notation "Hol" => p4Q2PZ37ATV_hol
local notation "ip" => inner ℝ
local notation "FR" => p4Q2PZ37AUC_Rule

def p4Q2PZ37AUI_scale (n : ℕ) : ℝ :=
  1/(2^n*(Nat.factorial (n+1) : ℝ))
local notation "Scale" => p4Q2PZ37AUI_scale

def p4Q2PZ37AUI_activeList (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) : List (Inc H v) := List.ofFn p
local notation "Active" => p4Q2PZ37AUI_activeList

theorem p4Q2PZ37AUI_active_val (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (A : Cfg H 2) :
    NV H ((Active H v n p).map (IE H v)) A =
      ∏ i, Ch H (p i).path A := by
  change (((List.ofFn p).map (IE H v)).map (fun e => EV H e A)).prod = _
  rw [List.map_map,← List.ofFn_comp',Fin.prod_ofFn]
  apply Finset.prod_congr rfl
  intro i _hi
  rfl

def p4Q2PZ37AUI_pairEdge (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (i j : Idx n) : Edge H :=
  Pack H (Join H (p (SE n i)).path (Rev H (p (SE n j)).path))
local notation "PE" => p4Q2PZ37AUI_pairEdge

def p4Q2PZ37AUI_rowMon (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (r : List (Idx n × Idx n)) : Mon H :=
  ⟨c*Scale n,r.map (fun ij => PE H v n p ij.1 ij.2)⟩
local notation "RM" => p4Q2PZ37AUI_rowMon

def p4Q2PZ37AUI_core (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) : List (Mon H) :=
  (Rows n).map (RM H v n p c)
local notation "Core" => p4Q2PZ37AUI_core

theorem p4Q2PZ37AUI_row_val (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (r : List (Idx n × Idx n)) (A : Cfg H 2) :
    NV H (r.map (fun ij => PE H v n p ij.1 ij.2)) A =
      LW n (fun i => V (Hol H A (p (SE n i)).path)) r := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    change Ch H (Join H (p (SE n x.1)).path (Rev H (p (SE n x.2)).path)) A *
      NV H (xs.map (fun ij => PE H v n p ij.1 ij.2)) A =
      ip (V (Hol H A (p (SE n x.1)).path)) (V (Hol H A (p (SE n x.2)).path)) *
        LW n (fun i => V (Hol H A (p (SE n i)).path)) xs
    rw [p4Q2PZ37AUB_incoming_pair,ih]

theorem p4Q2PZ37AUI_eval_rows (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (rs : List (List (Idx n × Idx n)))
    (A : Cfg H 2) :
    Eval H (rs.map (RM H v n p c)) A =
      (c*Scale n)*(rs.map (LW n (fun i => V (Hol H A (p (SE n i)).path)))).sum := by
  induction rs with
  | nil => simp [p4Q2PZ37ATW_exprVal]
  | cons r rs ih =>
    change (c*Scale n)*NV H (r.map (fun ij => PE H v n p ij.1 ij.2)) A +
      Eval H (rs.map (RM H v n p c)) A =
      (c*Scale n)*(LW n (fun i => V (Hol H A (p (SE n i)).path)) r +
        (rs.map (LW n (fun i => V (Hol H A (p (SE n i)).path)))).sum)
    rw [p4Q2PZ37AUI_row_val,ih,mul_add]

theorem p4Q2PZ37AUI_core_val (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (A : Cfg H 2) :
    Eval H (Core H v n p c) A =
      (c*Scale n)*((Rows n).map (LW n (fun i => V (Hol H A (p (SE n i)).path)))).sum :=
  p4Q2PZ37AUI_eval_rows H v n p c (Rows n) A

/-- The same actual local gauge variable acts on all incoming paths. -/
theorem p4Q2PZ37AUI_incoming_even (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (A : Cfg H 2) :
    VA H v (fun B => ∏ i, Ch H (p i).path B) A =
      Scale n*((Rows n).map (LW n (fun i => V (Hol H A (p (SE n i)).path)))).sum := by
  let a (i : Fin (n+n)) := V (Hol H A (p i).path)
  have h (u : G) (i : Fin (n+n)) :
      Ch H (p i).path (Act H v u A) = ip (a i) (V u) := by
    unfold p4Q2PZ37ATV_char
    rw [p4Q2PZ37ATV_incoming H (p i).path (p i).away u A,
      p4Q2PZ37ATU_incoming_relative,p4Q2PZ37ATU_relative_inner]
  unfold p4Q2PZ37ATR_vertexAverage
  calc
    _ = ∫ u : G, ∏ i, ip (a i) (V u) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro u
      simp only [h]
    _ = _ := p4Q2PZ37AUH_all_even_recursive_tensor n a

theorem p4Q2PZ37AUI_rows_length (n : ℕ) : (Rows n).length = PC n :=
  p4Q2PZ37AUD_count n (Labels n) (p4Q2PZ37AUH_labels_length n)

theorem p4Q2PZ37AUI_core_length (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) : (Core H v n p c).length = PC n := by
  rw [p4Q2PZ37AUI_core,List.length_map,p4Q2PZ37AUI_rows_length]

theorem p4Q2PZ37AUI_row_off (H : ℕ) (v w : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (r : List (Idx n × Idx n))
    (hs : ∀ i, (p i).source ≠ w) : Off H w (RM H v n p c r).factors := by
  induction r with
  | nil => trivial
  | cons x xs ih =>
    change (p (SE n x.1)).source ≠ w ∧ (p (SE n x.2)).source ≠ w ∧
      Off H w (RM H v n p c xs).factors
    exact ⟨hs _,hs _,ih⟩

theorem p4Q2PZ37AUI_core_off (H : ℕ) (v w : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (hs : ∀ i, (p i).source ≠ w) :
    EOff H w (Core H v n p c) := by
  have hh : ∀ rs : List (List (Idx n × Idx n)), EOff H w (rs.map (RM H v n p c)) := by
    intro rs
    induction rs with
    | nil => trivial
    | cons x xs ih =>
      change Off H w (RM H v n p c x).factors ∧ EOff H w (xs.map (RM H v n p c))
      exact ⟨p4Q2PZ37AUI_row_off H v w n p c x hs,ih⟩
  exact hh (Rows n)

def p4Q2PZ37AUI_output (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (rest : List (Edge H)) : List (Mon H) :=
  Attach H rest (Core H v n p c)
local notation "Out" => p4Q2PZ37AUI_output

theorem p4Q2PZ37AUI_output_length (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (rest : List (Edge H)) :
    (Out H v n p c rest).length = PC n := by
  rw [p4Q2PZ37AUI_output,p4Q2PZ37ATY_attach,List.length_map,p4Q2PZ37AUI_core_length]

theorem p4Q2PZ37AUI_output_degree (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (rest : List (Edge H))
    (x : Mon H) (hx : x ∈ Out H v n p c rest) : x.factors.length = rest.length+n := by
  change x ∈ (Core H v n p c).map (p4Q2PZ37ATY_appendMon H rest) at hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
  change q ∈ (Rows n).map (RM H v n p c) at hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  have hlen : r.length = n :=
    p4Q2PZ37AUD_pair_length n (Labels n) r hr
  change ((r.map (fun ij => PE H v n p ij.1 ij.2))++rest).length = rest.length+n
  rw [List.length_append,List.length_map,hlen]
  omega

theorem p4Q2PZ37AUI_output_budget (H : ℕ) (v : Vtx H) (n : ℕ) (t : Mon H)
    (d : Scan H v t.factors) (p : Fin ((n+1)+(n+1)) → Inc H v)
    (ha : d.active = Active H v (n+1) p) :
    NB H (Out H v (n+1) p t.coefficient d.rest) < NB H [t] := by
  apply p4Q2PZ37AUA_networkBudget_decrease H n d.rest.length
  · have hh := d.len_eq
    rw [ha,p4Q2PZ37AUI_activeList,List.length_ofFn] at hh
    omega
  · rw [p4Q2PZ37AUI_output_length]
  · intro x hx
    rw [p4Q2PZ37AUI_output_degree H v (n+1) p t.coefficient d.rest x hx]

theorem p4Q2PZ37AUI_local_exact (H : ℕ) (v : Vtx H) (n : ℕ) (t : Mon H)
    (d : Scan H v t.factors) (p : Fin (n+n) → Inc H v)
    (ha : d.active = Active H v n p) (A : Cfg H 2) :
    VA H v (TV H t) A = Eval H (Out H v n p t.coefficient d.rest) A := by
  have he : TV H t = fun B => (t.coefficient*NV H d.rest B) *
      (∏ i, Ch H (p i).path B) := by
    funext B
    change t.coefficient*NV H t.factors B = _
    rw [d.eval_eq B,ha,p4Q2PZ37ATX_net_append,p4Q2PZ37AUI_active_val]
    ring
  have hf (u : G) (B : Cfg H 2) :
      t.coefficient*NV H d.rest (Act H v u B) = t.coefficient*NV H d.rest B := by
    rw [d.fixed]
  rw [he,p4Q2PZ37ATS_vertexAverage_mul_fixed H v _ _ hf A,
    p4Q2PZ37AUI_incoming_even H v n p A]
  change _ = Eval H (Attach H d.rest (Core H v n p t.coefficient)) A
  rw [p4Q2PZ37ATY_attach_val,p4Q2PZ37AUI_core_val]
  ring

theorem p4Q2PZ37AUI_quiet_output (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (rest : List (Edge H)) (hq : Quiet H v rest) :
    EQ H v (Out H v n p c rest) :=
  p4Q2PZ37ATY_attach_quiet H v rest (Core H v n p c) hq
    (p4Q2PZ37AUI_core_off H v v n p c (fun i => (p i).away))

theorem p4Q2PZ37AUI_strict_output (H : ℕ) (v : Vtx H) (n : ℕ)
    (p : Fin (n+n) → Inc H v) (c : ℝ) (rest : List (Edge H)) (hr : Off H v rest) :
    EOff H v (Out H v n p c rest) :=
  p4Q2PZ37ATY_attach_off H v rest (Core H v n p c) hr
    (p4Q2PZ37AUI_core_off H v v n p c (fun i => (p i).away))

theorem p4Q2PZ37AUI_retained (H : ℕ) (v : Vtx H) (n : ℕ) (t : Mon H)
    (d : Scan H v t.factors) (p : Fin (n+n) → Inc H v)
    (ha : d.active = Active H v n p) (w : Vtx H) (hw : Off H w t.factors) :
    EOff H w (Out H v n p t.coefficient d.rest) := by
  have hh := d.support w hw
  rw [ha,p4Q2PZ37ATX_off_append] at hh
  have hs (i : Fin (n+n)) : (p i).source ≠ w := by
    have hm : p i ∈ Active H v n p := by
      unfold p4Q2PZ37AUI_activeList
      exact (List.mem_ofFn' p (p i)).mpr ⟨i,rfl⟩
    have hi : IE H v (p i) ∈ (Active H v n p).map (IE H v) :=
      List.mem_map.mpr ⟨p i,hm,rfl⟩
    exact ((p4Q2PZ37ATW_off_iff H w _).mp hh.1 _ hi).1
  exact p4Q2PZ37ATY_attach_off H w d.rest (Core H v n p t.coefficient) hh.2
    (p4Q2PZ37AUI_core_off H v w n p t.coefficient hs)

/-- Positive even contraction lands in the pre-existing AUC rule type. -/
def p4Q2PZ37AUI_ruleEven (H : ℕ) (v : Vtx H) (n : ℕ) (t : Mon H)
    (d : Scan H v t.factors) (p : Fin ((n+1)+(n+1)) → Inc H v)
    (ha : d.active = Active H v (n+1) p) (hq : Quiet H v d.rest) : FR H v t where
  output := Out H v (n+1) p t.coefficient d.rest
  local_exact := p4Q2PZ37AUI_local_exact H v (n+1) t d p ha
  budget_lt := p4Q2PZ37AUI_output_budget H v n t d p ha
  quiet := p4Q2PZ37AUI_quiet_output H v (n+1) p t.coefficient d.rest hq
  retained := p4Q2PZ37AUI_retained H v (n+1) t d p ha

/-- Recover the active indexing from the actual scan length, rather
than requiring an externally supplied enumeration. -/
def p4Q2PZ37AUI_scanEven (H : ℕ) (v : Vtx H) (n : ℕ) (t : Mon H)
    (h : (p4Q2PZ37ATX_scan H v t.factors).active.length = (n+1)+(n+1))
    (hq : Quiet H v (p4Q2PZ37ATX_scan H v t.factors).rest) : FR H v t := by
  let d := p4Q2PZ37ATX_scan H v t.factors
  let p (i : Fin ((n+1)+(n+1))) := d.active.get (Fin.cast h.symm i)
  have ha : d.active = Active H v (n+1) p := by
    calc
      d.active = List.ofFn d.active.get := (List.ofFn_get d.active).symm
      _ = Active H v (n+1) p := List.ofFn_congr h d.active.get
  exact p4Q2PZ37AUI_ruleEven H v n t d p ha hq

/-- Odd active degree is the exact empty output in the same factorial
certificate calculus; the existing center theorem is not weakened. -/
def p4Q2PZ37AUI_ruleOdd (H : ℕ) (v : Vtx H) (t : Mon H)
    (h : Odd (p4Q2PZ37ATZ_degree H v t.factors)) : FR H v t where
  output := []
  local_exact := fun A => p4Q2PZ37ATZ_local_odd_zero H v t h A
  budget_lt := by
    change 0 < Nat.factorial t.factors.length + 0
    exact Nat.factorial_pos _
  quiet := trivial
  retained := fun _ _ => trivial

/-- In particular, the old six-degree certificate and a new general
certificate for the same input agree in evaluation, not necessarily
in literal row ordering. -/
theorem p4Q2PZ37AUI_rule_agrees (H : ℕ) (v : Vtx H) (t : Mon H)
    (a b : FR H v t) (A : Cfg H 2) :
    Eval H a.output A = Eval H b.output A :=
  (a.local_exact A).symm.trans (b.local_exact A)

theorem p4Q2PZ37AUI_even_weighted (H : ℕ) (beta : ℝ) (v : Vtx H) (n : ℕ)
    (t : Mon H) (d : Scan H v t.factors) (p : Fin ((n+1)+(n+1)) → Inc H v)
    (ha : d.active = Active H v (n+1) p) (hq : Quiet H v d.rest) (A : Cfg H 2) :
    WA H beta [t] A = WA H beta (Out H v (n+1) p t.coefficient d.rest) A :=
  p4Q2PZ37AUC_weighted H beta v t (p4Q2PZ37AUI_ruleEven H v n t d p ha hq) A

theorem p4Q2PZ37AUI_no_infinite_certified_rewrite (H : ℕ) :
    ¬ ∃ f : ℕ → List (Mon H), ∀ n, p4Q2PZ37AUC_rewrite H (f n) (f (n+1)) :=
  p4Q2PZ37AUC_no_infinite_rewrite H

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_activeList
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_active_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_pairEdge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_rowMon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_core
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_row_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_eval_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_core_val
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_incoming_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_rows_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_core_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_row_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_core_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_output
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_output_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_output_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_output_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_local_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_quiet_output
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_strict_output
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_retained
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_ruleEven
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_scanEven
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_ruleOdd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_rule_agrees
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_even_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AUI_no_infinite_certified_rewrite
