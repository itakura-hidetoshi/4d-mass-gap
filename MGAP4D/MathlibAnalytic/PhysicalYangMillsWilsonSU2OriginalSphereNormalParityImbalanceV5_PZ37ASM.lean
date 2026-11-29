import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalSphereNormalParityCountV5_PZ37ASL
import Mathlib.Tactic

/-!
# P4-Q2-PZ37ASM — exact parity imbalance and the surviving normal-index budget
Use the actual ASL degree weights and ASK projected span. State signed
imbalance as two natural-number identities without truncated subtraction.
Derive exact dominant-weight ratio by cross multiplication, reuse the
certified ASE pivot/free-coordinate bijection, and transfer the scaled
bound to the genuine spectral count with the unchanged ARW gate.
The cubic-exponential lower bound also rules out a fixed exponential
schedule for the literal index count, not for actual rank or spectrum.
-/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASM_two_pos : 0 < (2 : ℕ) := by decide

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Cfg" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceConfiguration
local notation "Mu" => periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
local notation "K" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonal
local notation "Phys" => PeriodicHypercubicEvenSpecialUnitaryTransferWordPhysicalHilbert
local notation "Emb" => periodicHypercubicEvenSpecialUnitaryPhysicalExcitationL2LinearIsometry
local notation "Step" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTopEigenspaceOrthogonalTransferOperator
local notation "T" => periodicHypercubicEvenSpecialUnitaryPhysicalOneSlabTransferOperator
local notation "Raw" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernelPairL2
local notation "Kernel" => periodicHypercubicEvenSpecialUnitaryTemporalGaugeOneSlabKernel
local notation "L" => periodicHypercubicEvenSpatialSliceLinkList
local notation "NK" => p4Q2PZ37ARA_normalizedKernel
local notation "h2" => p4Q2PZ37ASM_two_pos

local instance p4Q2PZ37ASM_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASM_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASM_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASM_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASM_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASM_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASM_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASM_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASM_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASM_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00

local notation "Gauge" => PeriodicHypercubicEvenSpecialUnitarySpatialSliceGaugeTransformation
local notation "Pull" => periodicHypercubicEvenSpecialUnitarySpatialSliceGaugePullbackLinearIsometry
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Idx" => PZ37ARXLocalIndex
local notation "Vtx" => PeriodicHypercubicEvenSpatialSliceVertex
local notation "All" => fun H m : ℕ => Link H → Idx m
local notation "Surv" => p4Q2PZ37ASB_survivors
local notation "Err" => p4Q2PZ37ARW_normalizedError


local notation "J8" => ((Fin 2 × Fin 2) × Bool)
local notation "J4" => (Fin 2 × Bool)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "W" => periodicHypercubicEvenSpecialUnitarySpatialSliceHalfWeight
local notation "Proj" => p4Q2PZ37ASH_rightProjected
local notation "V" => p4Q2PZ37ASH_survivorSpan



local notation "NIdx" => PZ37ASJNormalIndex
local notation "Normal" => fun H m : ℕ => Link H → NIdx m


local notation "F" => ZMod 2
local notation "Pat" => fun H : ℕ => Link H → F
local notation "Lift" => p4Q2PZ37ASK_normalLift
local notation "NS" => p4Q2PZ37ASK_normalSurvivors
local notation "Closed" => p4Q2PZ37ASB_closedPatterns
local notation "Dim" => p4Q2PZ37ASC_cycleDim
local notation "Deg" => p4Q2PZ37ASJ_degree


local notation "Mlt" => p4Q2PZ37ASL_localMultiplicity
local notation "Rank" => p4Q2PZ37ASC_boundaryRank

def p4Q2PZ37ASM_total (m : ℕ) : ℕ := Mlt m 0 + Mlt m 1
def p4Q2PZ37ASM_maxMultiplicity (m : ℕ) : ℕ := max (Mlt m 0) (Mlt m 1)

local notation "S" => p4Q2PZ37ASM_total
local notation "MaxM" => p4Q2PZ37ASM_maxMultiplicity

theorem p4Q2PZ37ASM_total_card (m : ℕ) :
    S m = (m+3).choose 3+(m+2).choose 3 :=
  p4Q2PZ37ASL_local_total m

private theorem p4Q2PZ37ASM_zero_even : Mlt 0 0 = 1 := by
  rw [p4Q2PZ37ASL_range_formula]
  decide

private theorem p4Q2PZ37ASM_zero_odd : Mlt 0 1 = 0 := by
  rw [p4Q2PZ37ASL_range_formula]
  decide

private theorem p4Q2PZ37ASM_even_step (m : ℕ) (h : Even (m+1)) :
    Mlt (m+1) 0 = Mlt m 0 + (m+2)^2 ∧ Mlt (m+1) 1 = Mlt m 1 := by
  have hz := ZMod.natCast_eq_zero_iff_even.mpr h
  constructor
  · rw [p4Q2PZ37ASL_step, hz, if_pos rfl]
  · rw [p4Q2PZ37ASL_step, hz, if_neg (by decide : (0 : F) ≠ 1), add_zero]

private theorem p4Q2PZ37ASM_odd_step (m : ℕ) (h : Odd (m+1)) :
    Mlt (m+1) 1 = Mlt m 1 + (m+2)^2 ∧ Mlt (m+1) 0 = Mlt m 0 := by
  have hz := ZMod.natCast_eq_one_iff_odd.mpr h
  constructor
  · rw [p4Q2PZ37ASL_step, hz, if_pos rfl]
  · rw [p4Q2PZ37ASL_step, hz, if_neg (by decide : (1 : F) ≠ 0), add_zero]

/-- Twice the signed difference, in two subtraction-free natural identities. -/
theorem p4Q2PZ37ASM_exact_imbalance (m : ℕ) :
    (Even m → 2*Mlt m 0 = 2*Mlt m 1+(m+1)*(m+2)) ∧
    (Odd m → 2*Mlt m 1 = 2*Mlt m 0+(m+1)*(m+2)) := by
  induction m with
  | zero =>
    rw [p4Q2PZ37ASM_zero_even,p4Q2PZ37ASM_zero_odd]
    decide
  | succ m ih =>
    constructor
    · intro he
      have ho : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp he)
      obtain ⟨h0,h1⟩ := p4Q2PZ37ASM_even_step m he
      rw [h0,h1]
      nlinarith only [ih.2 ho]
    · intro ho
      have he : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp ho)
      obtain ⟨h1,h0⟩ := p4Q2PZ37ASM_odd_step m ho
      rw [h0,h1]
      nlinarith only [ih.1 he]

theorem p4Q2PZ37ASM_total_step (m : ℕ) : S (m+1) = S m+(m+2)^2 := by
  unfold p4Q2PZ37ASM_total
  by_cases he : Even (m+1)
  · obtain ⟨h0,h1⟩ := p4Q2PZ37ASM_even_step m he
    rw [h0,h1]
    ring
  · obtain ⟨h1,h0⟩ := p4Q2PZ37ASM_odd_step m (Nat.not_even_iff_odd.mp he)
    rw [h0,h1]
    ring

theorem p4Q2PZ37ASM_total_polynomial (m : ℕ) :
    6*S m = (m+1)*(m+2)*(2*m+3) := by
  induction m with
  | zero =>
    unfold p4Q2PZ37ASM_total
    rw [p4Q2PZ37ASM_zero_even,p4Q2PZ37ASM_zero_odd]
  | succ m ih =>
    rw [p4Q2PZ37ASM_total_step]
    nlinarith only [ih]

theorem p4Q2PZ37ASM_total_pos (m : ℕ) : 0 < S m := by
  have h := p4Q2PZ37ASL_local_ge_degree m 0 0 (Nat.zero_le m) (by decide)
  unfold p4Q2PZ37ASM_total
  norm_num at h
  omega

theorem p4Q2PZ37ASM_max_identity (m : ℕ) :
    4*MaxM m = 2*S m+(m+1)*(m+2) := by
  obtain ⟨he,ho⟩ := p4Q2PZ37ASM_exact_imbalance m
  unfold p4Q2PZ37ASM_total p4Q2PZ37ASM_maxMultiplicity
  by_cases h : Even m
  · have hh := he h
    have hle : Mlt m 1 ≤ Mlt m 0 := by omega
    rw [max_eq_left hle]
    omega
  · have hh := ho (Nat.not_even_iff_odd.mp h)
    have hle : Mlt m 0 ≤ Mlt m 1 := by omega
    rw [max_eq_right hle]
    omega

/-- The dominant parity weight is exactly (m+3)/(2m+3) times the total. -/
theorem p4Q2PZ37ASM_scaled_max_eq (m : ℕ) :
    (2*m+3)*MaxM m = (m+3)*S m := by
  have h : 4*((2*m+3)*MaxM m) = 4*((m+3)*S m) := by
    calc
      _ = (2*m+3)*(4*MaxM m) := by ring
      _ = (2*m+3)*(2*S m+(m+1)*(m+2)) := by rw [p4Q2PZ37ASM_max_identity]
      _ = 2*(2*m+3)*S m+(m+1)*(m+2)*(2*m+3) := by ring
      _ = 2*(2*m+3)*S m+6*S m := by rw [← p4Q2PZ37ASM_total_polynomial]
      _ = _ := by ring
  omega

theorem p4Q2PZ37ASM_multiplicity_le_max (m : ℕ) (p : F) : Mlt m p ≤ MaxM m := by
  have hp : p = 0 ∨ p = 1 := by
    have hu : (Finset.univ : Finset F) = {0,1} := by decide
    have h : p ∈ (Finset.univ : Finset F) := Finset.mem_univ _
    rw [hu] at h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  rcases hp with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem p4Q2PZ37ASM_free_sum {I : Type} [Fintype I] [DecidableEq I] (m : ℕ) :
    (∑ p : I → F, ∏ l : I, Mlt m (p l)) =
      (Mlt m 0 + Mlt m 1)^(Fintype.card I) := by
  classical
  rw [← Fintype.prod_sum (fun (_ : I) (z : F) => Mlt m z)]
  have htwo : (Finset.univ : Finset F) = {0, 1} := by decide
  have h01 : (0 : F) ∉ ({1} : Finset F) := by decide
  have hz : (∑ z : F, Mlt m z) = Mlt m 0 + Mlt m 1 := by
    rw [htwo, Finset.sum_insert h01, Finset.sum_singleton]
  simp only [hz, Finset.prod_const, Finset.card_univ]


/-- Bound only pivot weights; sum over all free parity coordinates exactly. -/
theorem p4Q2PZ37ASM_survivors_le_systematic (H m : ℕ) :
    (NS H m).card ≤
      (MaxM m)^(Rank H) * (Mlt m 0 + Mlt m 1)^(Dim H) := by
  classical
  obtain ⟨s, hs, ht, hbij⟩ := p4Q2PZ37ASE_systematic H
  let e : ↥(Closed H) ≃ (↥(sᶜ : Finset (Link H)) → F) :=
    Equiv.ofBijective _ hbij
  have hweight (p : ↥(Closed H)) :
      (∏ l : Link H, Mlt m (p.val l)) ≤
        (MaxM m)^s.card * ∏ l : ↥(sᶜ : Finset (Link H)), Mlt m (e p l) := by
    have h : (∏ l ∈ s, Mlt m (p.val l)) ≤ (MaxM m)^s.card := by
      calc
        _ ≤ ∏ l ∈ s, MaxM m := by
          apply Finset.prod_le_prod
          · intro l _
            exact Nat.zero_le _
          · intro l _
            exact p4Q2PZ37ASM_multiplicity_le_max m (p.val l)
        _ = _ := by rw [Finset.prod_const]
    rw [← Finset.prod_mul_prod_compl s (fun l => Mlt m (p.val l))]
    calc
      _ ≤ (MaxM m)^s.card * ∏ l ∈ sᶜ, Mlt m (p.val l) :=
        Nat.mul_le_mul_right _ h
      _ = _ := by
        change _ = (MaxM m)^s.card *
          ∏ l : ↥(sᶜ : Finset (Link H)), Mlt m (p.val l.val)
        exact congrArg (fun n : ℕ => (MaxM m)^s.card * n)
          (Finset.prod_coe_sort (sᶜ : Finset (Link H))
            (fun l : Link H => Mlt m (p.val l))).symm
  rw [p4Q2PZ37ASL_survivor_card, ← Finset.sum_coe_sort]
  calc
    _ ≤ ∑ p : ↥(Closed H), (MaxM m)^s.card *
        ∏ l : ↥(sᶜ : Finset (Link H)), Mlt m (e p l) := by
      apply Finset.sum_le_sum
      intro p _
      exact hweight p
    _ = (MaxM m)^s.card *
        ∑ f : (↥(sᶜ : Finset (Link H)) → F),
          ∏ l : ↥(sᶜ : Finset (Link H)), Mlt m (f l) := by
      rw [← Finset.mul_sum]
      congr 1
      exact e.sum_comp (fun f => ∏ l : ↥(sᶜ : Finset (Link H)), Mlt m (f l))
    _ = _ := by rw [p4Q2PZ37ASM_free_sum, Fintype.card_coe, hs, ht]


theorem p4Q2PZ37ASM_survivors_le_numeric (H m : ℕ) :
    (NS H m).card ≤
      (MaxM m)^(8*(H+1)^3-1) *
        (Mlt m 0 + Mlt m 1)^(16*(H+1)^3+1) := by
  simpa only [p4Q2PZ37ASD_rank_numeric, p4Q2PZ37ASD_cycleDim_numeric] using
    p4Q2PZ37ASM_survivors_le_systematic H m



/-- Relative suppression of the literal count, without division. -/
theorem p4Q2PZ37ASM_scaled_survivors (H m : ℕ) :
    (2*m+3)^(Rank H)*(NS H m).card ≤
      (m+3)^(Rank H)*(S m)^(Nat.card (Link H)) := by
  have h := p4Q2PZ37ASM_survivors_le_systematic H m
  calc
    _ ≤ (2*m+3)^(Rank H)*((MaxM m)^(Rank H)*(S m)^(Dim H)) :=
      Nat.mul_le_mul_left _ h
    _ = ((2*m+3)*MaxM m)^(Rank H)*(S m)^(Dim H) := by
      rw [mul_pow (2*m+3) (MaxM m)]
      exact (mul_assoc _ _ _).symm
    _ = ((m+3)*S m)^(Rank H)*(S m)^(Dim H) := by
      rw [p4Q2PZ37ASM_scaled_max_eq]
    _ = _ := by
      rw [mul_pow (m+3) (S m),← p4Q2PZ37ASC_rank_nullity H,pow_add]
      exact mul_assoc _ _ _

theorem p4Q2PZ37ASM_scaled_survivors_numeric (H m : ℕ) :
    (2*m+3)^(8*(H+1)^3-1)*(NS H m).card ≤
      (m+3)^(8*(H+1)^3-1)*(S m)^(24*(H+1)^3) := by
  simpa only [p4Q2PZ37ASD_rank_numeric,p4Q2PZ37ASD_link_card] using
    p4Q2PZ37ASM_scaled_survivors H m

theorem p4Q2PZ37ASM_count_scaled
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (B : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (B k) = rho k • B k)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hclose : Err H beta hb m < r) :
    (((2*m+3)^(Rank H) : ℕ) : ℝ≥0∞)*p4Q2PZ37ARL_spectralCount rho r ≤
      (((m+3)^(Rank H)*(S m)^(Nat.card (Link H)) : ℕ) : ℝ≥0∞) := by
  have hc := p4Q2PZ37ASK_count_le_normalSurvivors H beta hb B rho he m r hr hclose
  have h := p4Q2PZ37ASM_scaled_survivors H m
  calc
    _ ≤ (((2*m+3)^(Rank H) : ℕ) : ℝ≥0∞)*((NS H m).card : ℝ≥0∞) :=
      mul_le_mul_right hc _
    _ = ((((2*m+3)^(Rank H))*(NS H m).card : ℕ) : ℝ≥0∞) := by rw [Nat.cast_mul]
    _ ≤ _ := by exact_mod_cast h

theorem p4Q2PZ37ASM_survivors_ge_cycles (H m : ℕ) (hm : 1 ≤ m) :
    2^(Dim H) ≤ (NS H m).card := by
  simpa only [p4Q2PZ37ASD_cycleDim_numeric] using
    p4Q2PZ37ASL_survivors_ge_numeric H m hm

private theorem p4Q2PZ37ASM_lt_two_pow (n : ℕ) : n < (2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- Explicit horizon beyond which the actual survivor count beats a*q^H. -/
theorem p4Q2PZ37ASM_exponential_obstruction
    (a q H m : ℕ) (hH : a+q ≤ H) (hm : 1 ≤ m) :
    a*q^H < (NS H m).card := by
  have ha : a ≤ H := by omega
  have hq : q ≤ H := by omega
  have hlin : a+q*H ≤ H+H*H :=
    Nat.add_le_add ha (Nat.mul_le_mul_right H hq)
  have hquad : H+H*H ≤ (H+1)^3 := by
    calc
      _ = H*(H+1) := by ring
      _ ≤ (H+1)*(H+1) := Nat.mul_le_mul_right _ (by omega)
      _ = (H+1)^2 := by ring
      _ = (H+1)^2*1 := (mul_one _).symm
      _ ≤ (H+1)^2*(H+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hd : a+q*H+1 ≤ Dim H := by
    rw [p4Q2PZ37ASD_cycleDim_numeric]
    omega
  have hp : 0 < (2:ℕ)^(a+q*H) := by positivity
  have hstrict : (2:ℕ)^(a+q*H) < (2:ℕ)^(a+q*H+1) := by
    rw [pow_succ]
    omega
  calc
    a*q^H ≤ 2^a*(2^q)^H :=
      Nat.mul_le_mul (le_of_lt (p4Q2PZ37ASM_lt_two_pow a))
        (Nat.pow_le_pow_left (le_of_lt (p4Q2PZ37ASM_lt_two_pow q)) H)
    _ = 2^(a+q*H) := by rw [pow_add, pow_mul]
    _ < 2^(a+q*H+1) := hstrict
    _ ≤ 2^(Dim H) := pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) hd
    _ ≤ _ := p4Q2PZ37ASM_survivors_ge_cycles H m hm


theorem p4Q2PZ37ASM_no_exponential_schedule
    (m : ℕ → ℕ) (N : ℕ) (hm : ∀ H : ℕ, N ≤ H → 1 ≤ m H) :
    ¬ ∃ a q : ℕ, ∀ H : ℕ, N ≤ H → (NS H (m H)).card ≤ a*q^H := by
  rintro ⟨a,q,hcap⟩
  let H := N+a+q
  have hN : N ≤ H := by dsimp [H]; omega
  have hH : a+q ≤ H := by dsimp [H]; omega
  exact (not_lt_of_ge (hcap H hN))
    (p4Q2PZ37ASM_exponential_obstruction a q H (m H) hH (hm H hN))


/-- The genuine error gate forces positive degree if zero degree is excluded. -/
theorem p4Q2PZ37ASM_error_gate_no_exponential
    (beta : ℝ) (hb : 0 ≤ beta) (r : ℕ → ℝ) (m : ℕ → ℕ) (N : ℕ)
    (hzero : ∀ H : ℕ, N ≤ H → r H ≤ Err H beta hb 0)
    (hclose : ∀ H : ℕ, N ≤ H → Err H beta hb (m H) < r H) :
    ¬ ∃ a q : ℕ, ∀ H : ℕ, N ≤ H → (NS H (m H)).card ≤ a*q^H := by
  apply p4Q2PZ37ASM_no_exponential_schedule m N
  intro H hN
  by_contra hn
  have hm : m H = 0 := by omega
  have hc := hclose H hN
  rw [hm] at hc
  exact (not_lt_of_ge (hzero H hN)) hc



end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_maxMultiplicity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_total_card
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_exact_imbalance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_total_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_total_polynomial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_total_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_max_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_scaled_max_eq
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_multiplicity_le_max
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_free_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_survivors_le_systematic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_survivors_le_numeric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_scaled_survivors
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_scaled_survivors_numeric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_count_scaled
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_survivors_ge_cycles
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_exponential_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_no_exponential_schedule
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASM_error_gate_no_exponential
