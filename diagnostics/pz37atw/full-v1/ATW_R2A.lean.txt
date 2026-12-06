import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalOrientedPathClosureV5_PZ37ATV
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! ATW R2A: finite sums of genuine oriented path monomials; exact certified two and four contractions in arbitrary list context, endpoint support preservation, weighted full-average soundness and strictly decreasing exponential branch budget. This is a certificate calculus, not a complete search procedure. Unhandled degrees are recorded without claiming impossibility of other rules. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ATW_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ATW_two_pos

local instance p4Q2PZ37ATW_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ATW_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ATW_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ATW_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ATW_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ATW_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ATW_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ATW_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ATW_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ATW_nontrivial : Nontrivial G := by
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

local instance p4Q2PZ37ATW_haarProb : IsProbabilityMeasure eta :=
  normalizedCompactHaar_isProbabilityMeasure G
local instance p4Q2PZ37ATW_gaugeProb (H : ℕ) : IsProbabilityMeasure (Nu H) :=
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

structure p4Q2PZ37ATW_Edge (H : ℕ) where
  source : Vtx H
  target : Vtx H
  path : Pth H source target
local notation "Edge" => p4Q2PZ37ATW_Edge

def p4Q2PZ37ATW_pack (H : ℕ) {s t : Vtx H} (p : Pth H s t) : Edge H :=
  ⟨s,t,p⟩
local notation "Pack" => p4Q2PZ37ATW_pack

def p4Q2PZ37ATW_edgeVal (H : ℕ) (e : Edge H) (A : Cfg H 2) : ℝ :=
  Ch H e.path A
local notation "EV" => p4Q2PZ37ATW_edgeVal

def p4Q2PZ37ATW_netVal (H : ℕ) (fs : List (Edge H)) (A : Cfg H 2) : ℝ :=
  (fs.map (fun e => EV H e A)).prod
local notation "NV" => p4Q2PZ37ATW_netVal

theorem p4Q2PZ37ATW_net_perm (H : ℕ) {fs gs : List (Edge H)}
    (h : fs.Perm gs) (A : Cfg H 2) : NV H fs A = NV H gs A :=
  (h.map (fun e => EV H e A)).prod_eq

theorem p4Q2PZ37ATW_net_continuous (H : ℕ) (fs : List (Edge H)) :
    Continuous (NV H fs) := by
  induction fs with
  | nil => exact continuous_const
  | cons e es ih =>
    change Continuous (fun A : Cfg H 2 => Ch H e.path A * NV H es A)
    exact (p4Q2PZ37ATV_char_continuous H e.path).mul ih

/-- Strict endpoint exclusion; internal visits to an eliminated vertex
remain legal, since its action depends only on endpoints. -/
def p4Q2PZ37ATW_off (H : ℕ) (v : Vtx H) : List (Edge H) → Prop
  | [] => True
  | e::es => e.source ≠ v ∧ e.target ≠ v ∧ p4Q2PZ37ATW_off H v es
local notation "Off" => p4Q2PZ37ATW_off

theorem p4Q2PZ37ATW_off_iff (H : ℕ) (v : Vtx H) (fs : List (Edge H)) :
    Off H v fs ↔ ∀ e ∈ fs, e.source ≠ v ∧ e.target ≠ v := by
  induction fs with
  | nil => simp [p4Q2PZ37ATW_off]
  | cons e es ih =>
    change (e.source ≠ v ∧ e.target ≠ v ∧ Off H v es) ↔ _
    rw [List.forall_mem_cons, ← ih]
    exact and_assoc.symm

theorem p4Q2PZ37ATW_off_perm (H : ℕ) (v : Vtx H) {fs gs : List (Edge H)}
    (h : fs.Perm gs) : Off H v fs ↔ Off H v gs := by
  rw [p4Q2PZ37ATW_off_iff H v fs,p4Q2PZ37ATW_off_iff H v gs]
  constructor
  · intro hf e he
    exact hf e (h.mem_iff.mpr he)
  · intro hg e he
    exact hg e (h.mem_iff.mp he)

theorem p4Q2PZ37ATW_net_fixed (H : ℕ) (v : Vtx H) (fs : List (Edge H))
    (hf : Off H v fs) (u : G) (A : Cfg H 2) :
    NV H fs (Act H v u A) = NV H fs A := by
  induction fs with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hs,ht,hr⟩ := hf
    change Ch H e.path (Act H v u A) * NV H es (Act H v u A) =
      Ch H e.path A * NV H es A
    rw [p4Q2PZ37ATV_char_off H e.path v hs ht u A,ih hr]

structure p4Q2PZ37ATW_Monomial (H : ℕ) where
  coefficient : ℝ
  factors : List (Edge H)
local notation "Mon" => p4Q2PZ37ATW_Monomial

def p4Q2PZ37ATW_termVal (H : ℕ) (m : Mon H) (A : Cfg H 2) : ℝ :=
  m.coefficient * NV H m.factors A
local notation "TV" => p4Q2PZ37ATW_termVal

def p4Q2PZ37ATW_exprVal (H : ℕ) : List (Mon H) → Cfg H 2 → ℝ
  | [], _ => 0
  | m::ms, A => TV H m A + p4Q2PZ37ATW_exprVal H ms A
local notation "Eval" => p4Q2PZ37ATW_exprVal

theorem p4Q2PZ37ATW_expr_append (H : ℕ) (xs ys : List (Mon H)) (A : Cfg H 2) :
    Eval H (xs++ys) A = Eval H xs A + Eval H ys A := by
  induction xs with
  | nil => simp [p4Q2PZ37ATW_exprVal]
  | cons m ms ih =>
    simp only [List.cons_append,p4Q2PZ37ATW_exprVal,ih,add_assoc]

theorem p4Q2PZ37ATW_term_continuous (H : ℕ) (m : Mon H) :
    Continuous (TV H m) :=
  continuous_const.mul (p4Q2PZ37ATW_net_continuous H m.factors)

theorem p4Q2PZ37ATW_expr_continuous (H : ℕ) (xs : List (Mon H)) :
    Continuous (Eval H xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons m ms ih =>
    change Continuous (fun A : Cfg H 2 => TV H m A + Eval H ms A)
    exact (p4Q2PZ37ATW_term_continuous H m).add ih

def p4Q2PZ37ATW_exprOff (H : ℕ) (v : Vtx H) : List (Mon H) → Prop
  | [] => True
  | m::ms => Off H v m.factors ∧ p4Q2PZ37ATW_exprOff H v ms
local notation "EOff" => p4Q2PZ37ATW_exprOff

theorem p4Q2PZ37ATW_exprOff_append (H : ℕ) (v : Vtx H) (xs ys : List (Mon H)) :
    EOff H v (xs++ys) ↔ EOff H v xs ∧ EOff H v ys := by
  induction xs with
  | nil => simp [p4Q2PZ37ATW_exprOff]
  | cons m ms ih =>
    simp only [List.cons_append,p4Q2PZ37ATW_exprOff,ih,and_assoc]

def p4Q2PZ37ATW_termBudget (H : ℕ) (m : Mon H) : ℕ :=
  2^m.factors.length
local notation "Budget" => p4Q2PZ37ATW_termBudget

def p4Q2PZ37ATW_rank (H : ℕ) : List (Mon H) → ℕ
  | [] => 0
  | m::ms => Budget H m + p4Q2PZ37ATW_rank H ms
local notation "Rank" => p4Q2PZ37ATW_rank

theorem p4Q2PZ37ATW_rank_append (H : ℕ) (xs ys : List (Mon H)) :
    Rank H (xs++ys) = Rank H xs + Rank H ys := by
  induction xs with
  | nil => simp [p4Q2PZ37ATW_rank]
  | cons m ms ih =>
    simp only [List.cons_append,p4Q2PZ37ATW_rank,ih,Nat.add_assoc]

/-- A local rule is accepted only with exact Haar semantics, a decreasing
budget, removal of its own endpoint and preservation of previous exclusions.
This proof-carrying interface is deliberately not a search algorithm. -/
structure p4Q2PZ37ATW_Rule (H : ℕ) where
  vertex : Vtx H
  input : Mon H
  output : List (Mon H)
  local_exact : ∀ A : Cfg H 2, VA H vertex (TV H input) A = Eval H output A
  rank_lt : Rank H output < Budget H input
  eliminated : EOff H vertex output
  retained : ∀ w : Vtx H, Off H w input.factors → EOff H w output
local notation "Cert" => p4Q2PZ37ATW_Rule

/-- Arbitrary factor order is accepted through a literal list permutation. -/
def p4Q2PZ37ATW_ruleTwo (H : ℕ) {s v t : Vtx H}
    (p : Pth H s v) (q : Pth H v t) (hs : s ≠ v) (ht : t ≠ v)
    (c : ℝ) (fs rest : List (Edge H))
    (hp : fs.Perm (Pack H p :: Pack H q :: rest)) (hr : Off H v rest) : Cert H where
  vertex := v
  input := ⟨c,fs⟩
  output := [⟨c/4,Pack H (Join H p q)::rest⟩]
  local_exact := by
    intro A
    have he : TV H (⟨c,fs⟩ : Mon H) =
        fun B => (c*NV H rest B)*(Ch H p B*Ch H q B) := by
      funext B
      change c*NV H fs B = _
      rw [p4Q2PZ37ATW_net_perm H hp B]
      simp only [p4Q2PZ37ATW_netVal,List.map_cons,List.prod_cons,
        p4Q2PZ37ATW_edgeVal,p4Q2PZ37ATW_pack]
      ring
    have hF (u : G) (B : Cfg H 2) :
        c*NV H rest (Act H v u B) = c*NV H rest B := by
      rw [p4Q2PZ37ATW_net_fixed H v rest hr u B]
    rw [he,p4Q2PZ37ATS_vertexAverage_mul_fixed H v (fun B => c*NV H rest B) _ hF A,
      p4Q2PZ37ATV_two_closed H p q hs ht A]
    simp only [p4Q2PZ37ATW_exprVal,p4Q2PZ37ATW_termVal,p4Q2PZ37ATW_netVal,
      List.map_cons,List.prod_cons,p4Q2PZ37ATW_edgeVal,p4Q2PZ37ATW_pack]
    ring
  rank_lt := by
    change 2^(rest.length+1) + 0 < 2^fs.length
    rw [hp.length_eq]
    simp only [List.length_cons,pow_succ]
    have hpos : 0 < (2 : ℕ)^rest.length := by positivity
    omega
  eliminated := by
    change (s ≠ v ∧ t ≠ v ∧ Off H v rest) ∧ True
    exact ⟨⟨hs,ht,hr⟩,trivial⟩
  retained := by
    intro w hw
    have h := (p4Q2PZ37ATW_off_perm H w hp).mp hw
    change s ≠ w ∧ v ≠ w ∧ v ≠ w ∧ t ≠ w ∧ Off H w rest at h
    obtain ⟨hsw,_,_,htw,hrw⟩ := h
    change (s ≠ w ∧ t ≠ w ∧ Off H w rest) ∧ True
    exact ⟨⟨hsw,htw,hrw⟩,trivial⟩

def p4Q2PZ37ATW_ruleFour (H : ℕ) {s₁ s₂ v t₁ t₂ : Vtx H}
    (p₁ : Pth H s₁ v) (p₂ : Pth H s₂ v) (q₁ : Pth H v t₁) (q₂ : Pth H v t₂)
    (hs₁ : s₁ ≠ v) (hs₂ : s₂ ≠ v) (ht₁ : t₁ ≠ v) (ht₂ : t₂ ≠ v)
    (c : ℝ) (fs rest : List (Edge H))
    (hp : fs.Perm (Pack H p₁ :: Pack H p₂ :: Pack H q₁ :: Pack H q₂ :: rest))
    (hr : Off H v rest) : Cert H where
  vertex := v
  input := ⟨c,fs⟩
  output :=
    [⟨c/24,Pack H (Join H p₁ (Rev H p₂)) :: Pack H (Join H (Rev H q₁) q₂) :: rest⟩,
     ⟨c/24,Pack H (Join H p₁ q₁) :: Pack H (Join H p₂ q₂) :: rest⟩,
     ⟨c/24,Pack H (Join H p₁ q₂) :: Pack H (Join H p₂ q₁) :: rest⟩]
  local_exact := by
    intro A
    have he : TV H (⟨c,fs⟩ : Mon H) =
        fun B => (c*NV H rest B)*(Ch H p₁ B*Ch H p₂ B*Ch H q₁ B*Ch H q₂ B) := by
      funext B
      change c*NV H fs B = _
      rw [p4Q2PZ37ATW_net_perm H hp B]
      simp only [p4Q2PZ37ATW_netVal,List.map_cons,List.prod_cons,
        p4Q2PZ37ATW_edgeVal,p4Q2PZ37ATW_pack]
      ring
    have hF (u : G) (B : Cfg H 2) :
        c*NV H rest (Act H v u B) = c*NV H rest B := by
      rw [p4Q2PZ37ATW_net_fixed H v rest hr u B]
    rw [he,p4Q2PZ37ATS_vertexAverage_mul_fixed H v (fun B => c*NV H rest B) _ hF A,
      p4Q2PZ37ATV_four_closed H p₁ p₂ q₁ q₂ hs₁ hs₂ ht₁ ht₂ A]
    simp only [p4Q2PZ37ATV_pairSum,p4Q2PZ37ATW_exprVal,p4Q2PZ37ATW_termVal,
      p4Q2PZ37ATW_netVal,List.map_cons,List.prod_cons,
      p4Q2PZ37ATW_edgeVal,p4Q2PZ37ATW_pack]
    ring
  rank_lt := by
    change 2^(rest.length+1+1) + (2^(rest.length+1+1) +
      (2^(rest.length+1+1) + 0)) < 2^fs.length
    rw [hp.length_eq]
    simp only [List.length_cons,pow_succ]
    have hpos : 0 < (2 : ℕ)^rest.length := by positivity
    omega
  eliminated := by
    change (s₁ ≠ v ∧ s₂ ≠ v ∧ t₁ ≠ v ∧ t₂ ≠ v ∧ Off H v rest) ∧
      (s₁ ≠ v ∧ t₁ ≠ v ∧ s₂ ≠ v ∧ t₂ ≠ v ∧ Off H v rest) ∧
      (s₁ ≠ v ∧ t₂ ≠ v ∧ s₂ ≠ v ∧ t₁ ≠ v ∧ Off H v rest) ∧ True
    exact ⟨⟨hs₁,hs₂,ht₁,ht₂,hr⟩,⟨hs₁,ht₁,hs₂,ht₂,hr⟩,
      ⟨hs₁,ht₂,hs₂,ht₁,hr⟩,trivial⟩
  retained := by
    intro w hw
    have h := (p4Q2PZ37ATW_off_perm H w hp).mp hw
    change s₁ ≠ w ∧ v ≠ w ∧ s₂ ≠ w ∧ v ≠ w ∧
      v ≠ w ∧ t₁ ≠ w ∧ v ≠ w ∧ t₂ ≠ w ∧ Off H w rest at h
    obtain ⟨hs₁w,_,hs₂w,_,_,ht₁w,_,ht₂w,hrw⟩ := h
    change (s₁ ≠ w ∧ s₂ ≠ w ∧ t₁ ≠ w ∧ t₂ ≠ w ∧ Off H w rest) ∧
      (s₁ ≠ w ∧ t₁ ≠ w ∧ s₂ ≠ w ∧ t₂ ≠ w ∧ Off H w rest) ∧
      (s₁ ≠ w ∧ t₂ ≠ w ∧ s₂ ≠ w ∧ t₁ ≠ w ∧ Off H w rest) ∧ True
    exact ⟨⟨hs₁w,hs₂w,ht₁w,ht₂w,hrw⟩,⟨hs₁w,ht₁w,hs₂w,ht₂w,hrw⟩,
      ⟨hs₁w,ht₂w,hs₂w,ht₁w,hrw⟩,trivial⟩

/-- Original halfweight and full gauge average, not a product replacement. -/
def p4Q2PZ37ATW_weightedAvg (H : ℕ) (beta : ℝ) (xs : List (Mon H))
    (A : Cfg H 2) : ℝ :=
  Avg H (fun B => W H 2 beta B*Eval H xs B) A
local notation "WA" => p4Q2PZ37ATW_weightedAvg

private theorem p4Q2PZ37ATW_gaugeFiber_cont (H : ℕ) (A : Cfg H 2) :
    Continuous (fun g : GaugeT H 2 => GT H 2 g A) := by
  apply continuous_pi
  intro e
  change Continuous (fun g : GaugeT H 2 => g e.1 * A e * (g (Shift H e.1 e.2))⁻¹)
  fun_prop

theorem p4Q2PZ37ATW_weightedAvg_append (H : ℕ) (beta : ℝ) (xs ys : List (Mon H))
    (A : Cfg H 2) : WA H beta (xs++ys) A = WA H beta xs A + WA H beta ys A := by
  let f : GaugeT H 2 → ℝ := fun g => W H 2 beta (GT H 2 g A)*Eval H xs (GT H 2 g A)
  let k : GaugeT H 2 → ℝ := fun g => W H 2 beta (GT H 2 g A)*Eval H ys (GT H 2 g A)
  have hG := p4Q2PZ37ATW_gaugeFiber_cont H A
  have hW := (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_continuous H 2 beta).comp hG
  have hf : Continuous f := hW.mul ((p4Q2PZ37ATW_expr_continuous H xs).comp hG)
  have hk : Continuous k := hW.mul ((p4Q2PZ37ATW_expr_continuous H ys).comp hG)
  have hfi : Integrable f (Nu H) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hki : Integrable k (Nu H) := hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold p4Q2PZ37ATW_weightedAvg p4Q2PZ37ATO_averageRight
  calc
    _ = ∫ g : GaugeT H 2, f g+k g ∂(Nu H) := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change W H 2 beta (GT H 2 g A)*Eval H (xs++ys) (GT H 2 g A) = _
      rw [p4Q2PZ37ATW_expr_append]
      dsimp [f,k]
      ring
    _ = _ := integral_add hfi hki

theorem p4Q2PZ37ATW_rule_weighted (H : ℕ) (beta : ℝ) (r : Cert H) (A : Cfg H 2) :
    WA H beta [r.input] A = WA H beta r.output A := by
  let f : Cfg H 2 → ℝ := fun B => W H 2 beta B*TV H r.input B
  have hw (u : G) (B : Cfg H 2) : W H 2 beta (Act H r.vertex u B) = W H 2 beta B :=
    periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_gaugeInvariant H 2 beta
      (SG H r.vertex u) B
  have hc : Continuous f :=
    (periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight_continuous H 2 beta).mul
      (p4Q2PZ37ATW_term_continuous H r.input)
  have hh : VA H r.vertex f = fun B => W H 2 beta B*Eval H r.output B := by
    funext B
    change VA H r.vertex (fun C => W H 2 beta C*TV H r.input C) B = _
    rw [p4Q2PZ37ATS_vertexAverage_mul_fixed H r.vertex (W H 2 beta) _ hw B,r.local_exact B]
  calc
    _ = Avg H f A := by
      unfold p4Q2PZ37ATW_weightedAvg f
      simp only [p4Q2PZ37ATW_exprVal,add_zero]
    _ = Avg H (VA H r.vertex f) A := (p4Q2PZ37ATR_global_after_local H r.vertex f hc A).symm
    _ = _ := congrArg (fun k : Cfg H 2 → ℝ => Avg H k A) hh

/-- A single certified monomial replacement, inside any finite sum context. -/
def p4Q2PZ37ATW_rewrite (H : ℕ) (xs ys : List (Mon H)) : Prop :=
  ∃ (r : Cert H) (pre post : List (Mon H)),
    xs = pre ++ (r.input :: post) ∧ ys = pre ++ (r.output ++ post)
local notation "Rewrite" => p4Q2PZ37ATW_rewrite

theorem p4Q2PZ37ATW_rewrite_rank (H : ℕ) {xs ys : List (Mon H)} (h : Rewrite H xs ys) :
    Rank H ys < Rank H xs := by
  obtain ⟨r,pre,post,rfl,rfl⟩ := h
  simp only [p4Q2PZ37ATW_rank_append,p4Q2PZ37ATW_rank]
  have hlt := r.rank_lt
  omega

theorem p4Q2PZ37ATW_rewrite_off (H : ℕ) {xs ys : List (Mon H)}
    (h : Rewrite H xs ys) (w : Vtx H) (hw : EOff H w xs) : EOff H w ys := by
  obtain ⟨r,pre,post,rfl,rfl⟩ := h
  simp only [p4Q2PZ37ATW_exprOff_append,p4Q2PZ37ATW_exprOff] at hw
  simp only [p4Q2PZ37ATW_exprOff_append]
  exact ⟨hw.1,r.retained w hw.2.1,hw.2.2⟩

theorem p4Q2PZ37ATW_rewrite_weighted (H : ℕ) (beta : ℝ) {xs ys : List (Mon H)}
    (h : Rewrite H xs ys) (A : Cfg H 2) : WA H beta xs A = WA H beta ys A := by
  obtain ⟨r,pre,post,rfl,rfl⟩ := h
  change WA H beta (pre ++ ([r.input] ++ post)) A =
    WA H beta (pre ++ (r.output ++ post)) A
  simp only [p4Q2PZ37ATW_weightedAvg_append,p4Q2PZ37ATW_rule_weighted]

inductive p4Q2PZ37ATW_Chain (H : ℕ) : ℕ → List (Mon H) → List (Mon H) → Prop where
  | nil (xs : List (Mon H)) : p4Q2PZ37ATW_Chain H 0 xs xs
  | cons {n : ℕ} {xs ys zs : List (Mon H)} :
      Rewrite H xs ys → p4Q2PZ37ATW_Chain H n ys zs →
      p4Q2PZ37ATW_Chain H (n+1) xs zs
local notation "Chain" => p4Q2PZ37ATW_Chain

theorem p4Q2PZ37ATW_chain_budget (H : ℕ) {n : ℕ} {xs ys : List (Mon H)}
    (h : Chain H n xs ys) : Rank H ys + n ≤ Rank H xs := by
  induction h with
  | nil _ => simp
  | cons hs _ ih =>
    have hr := p4Q2PZ37ATW_rewrite_rank H hs
    omega

theorem p4Q2PZ37ATW_chain_weighted (H : ℕ) (beta : ℝ) {n : ℕ} {xs ys : List (Mon H)}
    (h : Chain H n xs ys) (A : Cfg H 2) : WA H beta xs A = WA H beta ys A := by
  induction h with
  | nil _ => rfl
  | cons hs _ ih => exact (p4Q2PZ37ATW_rewrite_weighted H beta hs A).trans ih

theorem p4Q2PZ37ATW_chain_off (H : ℕ) {n : ℕ} {xs ys : List (Mon H)}
    (h : Chain H n xs ys) (w : Vtx H) (hw : EOff H w xs) : EOff H w ys := by
  induction h with
  | nil _ => exact hw
  | cons hs _ ih => exact ih (p4Q2PZ37ATW_rewrite_off H hs w hw)

theorem p4Q2PZ37ATW_sequence_bound (H : ℕ) (f : ℕ → List (Mon H))
    (h : ∀ n, Rewrite H (f n) (f (n+1))) (n : ℕ) :
    Rank H (f n) + n ≤ Rank H (f 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := p4Q2PZ37ATW_rewrite_rank H (h n)
    omega

theorem p4Q2PZ37ATW_no_infinite_rewrite (H : ℕ) :
    ¬ ∃ f : ℕ → List (Mon H), ∀ n, Rewrite H (f n) (f (n+1)) := by
  rintro ⟨f,h⟩
  have hb := p4Q2PZ37ATW_sequence_bound H f h (Rank H (f 0)+1)
  omega

/-- Count factors touching a vertex, not internal path visits. A closed path
at that vertex counts here; it needs a separate spectator rule. -/
def p4Q2PZ37ATW_touchCount (H : ℕ) (v : Vtx H) : List (Edge H) → ℕ
  | [] => 0
  | e::es => (if e.source = v ∨ e.target = v then 1 else 0) +
    p4Q2PZ37ATW_touchCount H v es

/-- A recorded residual degree is a diagnostic, not a proof that another
exact contraction is impossible. Even 2 or 4 still requires orientation
and all side conditions of an actual certificate. -/
def p4Q2PZ37ATW_degreeResidual (n : ℕ) : Option ℕ :=
  if n = 0 ∨ n = 2 ∨ n = 4 then none else some n

theorem p4Q2PZ37ATW_degreeResidual_six : p4Q2PZ37ATW_degreeResidual 6 = some 6 := by
  decide

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_Edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_pack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_edgeVal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_netVal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_net_perm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_net_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_off_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_off_perm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_net_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_Monomial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_termVal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_exprVal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_expr_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_term_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_expr_continuous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_exprOff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_exprOff_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_termBudget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_rank_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_Rule
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_ruleTwo
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_ruleFour
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_weightedAvg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_weightedAvg_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_rule_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_rewrite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_rewrite_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_rewrite_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_rewrite_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_Chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_chain_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_chain_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_chain_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_sequence_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_no_infinite_rewrite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_touchCount
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_degreeResidual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ATW_degreeResidual_six
