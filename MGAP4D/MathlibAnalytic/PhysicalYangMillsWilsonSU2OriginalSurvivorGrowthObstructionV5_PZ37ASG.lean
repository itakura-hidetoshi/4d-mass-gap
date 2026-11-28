import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalParityImbalanceV5_PZ37ASF
import Mathlib.Tactic

/-!
# P4-Q2-PZ37ASG — genuine survivor-count growth obstruction

Use the actual ASC weighted sum and ASD exact kernel dimension. Every
closed parity pattern has at least one local realization at degree >= 1;
at degree >= 2 both local weights are at least eight. Thus the surviving
index count itself exceeds every fixed natural exponential-in-horizon
budget, even for varying Taylor degrees >= 1. Keep the genuine normalized
Taylor error gate and spectral count upper bound separate. This obstructs
a budget on the particular survivor-count envelope, not a budget on the
actual spectrum, and asserts no lower bound on spectral rank.
-/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped ENNReal Topology BigOperators InnerProductSpace InnerProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 50000
universe i

private theorem p4Q2PZ37ASG_two_pos : 0 < (2 : ℕ) := by decide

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
local notation "h2" => p4Q2PZ37ASG_two_pos

local instance p4Q2PZ37ASG_group : IsTopologicalGroup G :=
  specialUnitaryGroupIsTopologicalGroup 2
local instance p4Q2PZ37ASG_compact : CompactSpace G :=
  specialUnitaryGroupCompactSpace 2
local instance p4Q2PZ37ASG_countable : SecondCountableTopology G :=
  specialUnitaryGroupSecondCountableTopology 2
local instance p4Q2PZ37ASG_measurable : MeasurableSpace G :=
  specialUnitaryGroupMeasurableSpace 2
local instance p4Q2PZ37ASG_borel : BorelSpace G :=
  specialUnitaryGroupBorelSpace 2
local instance p4Q2PZ37ASG_vertexFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceVertex H) := Fintype.ofFinite _
local instance p4Q2PZ37ASG_linkFintype (H : ℕ) :
    Fintype (PeriodicHypercubicEvenSpatialSliceLink H) := Fintype.ofFinite _
local instance p4Q2PZ37ASG_sideLength (H : ℕ) :
    NeZero (PeriodicHypercubicEvenSideLength H) := ⟨by
  simp [PeriodicHypercubicEvenSideLength, periodicHypercubicEvenPositiveHalfCylinderSlabCount]⟩
local instance p4Q2PZ37ASG_sliceFinite (H : ℕ) : SFinite (Mu H 2) := by
  unfold periodicHypercubicEvenSpecialUnitarySpatialSliceHaarMeasure
  infer_instance
local instance p4Q2PZ37ASG_nontrivial : Nontrivial G := by
  refine ⟨⟨1, specialUnitaryTwoRotation Real.pi, ?_⟩⟩
  intro h
  have h00 := congrArg
    (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  norm_num [specialUnitaryTwoRotation, specialUnitaryTwoRotationMatrix] at h00



local notation "F" => ZMod 2
local notation "Link" => PeriodicHypercubicEvenSpatialSliceLink
local notation "Mlt" => p4Q2PZ37ASB_localMultiplicity
local notation "A" => p4Q2PZ37ASF_degreeWeight
local notation "S" => p4Q2PZ37ARX_localTerms
local notation "Dim" => p4Q2PZ37ASC_cycleDim
local notation "Rank" => p4Q2PZ37ASC_boundaryRank
local notation "Closed" => p4Q2PZ37ASB_closedPatterns
local notation "Surv" => p4Q2PZ37ASB_survivors
local notation "Err" => p4Q2PZ37ARW_normalizedError

/-- Any allowed degree of the prescribed parity contributes its full weight. -/
theorem p4Q2PZ37ASG_local_ge_degree (m k : ℕ) (p : F)
    (hk : k ≤ m) (hp : (k : F) = p) :
    A k ≤ Mlt m p := by
  classical
  rw [p4Q2PZ37ASF_range_formula]
  have hk' : k ∈ Finset.range (m+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have h : (if (k : F) = p then A k else 0) ≤
      ∑ j ∈ Finset.range (m+1), if (j : F) = p then A j else 0 :=
    Finset.single_le_sum (f := fun j : ℕ => if (j : F) = p then A j else 0)
      (fun j _ => Nat.zero_le _) hk'
  simpa only [if_pos hp] using h

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_local_ge_degree

private theorem p4Q2PZ37ASG_parity_cases (p : F) : p = 0 ∨ p = 1 := by
  have hu : (Finset.univ : Finset F) = {0,1} := by decide
  have h : p ∈ (Finset.univ : Finset F) := Finset.mem_univ _
  rw [hu] at h
  simpa only [Finset.mem_insert, Finset.mem_singleton] using h

theorem p4Q2PZ37ASG_local_ge_one (m : ℕ) (hm : 1 ≤ m) (p : F) :
    1 ≤ Mlt m p := by
  rcases p4Q2PZ37ASG_parity_cases p with rfl | rfl
  · exact (show 1 ≤ A 0 by decide).trans
      (p4Q2PZ37ASG_local_ge_degree m 0 0 (by omega) (by decide))
  · exact (show 1 ≤ A 1 by decide).trans
      (p4Q2PZ37ASG_local_ge_degree m 1 1 hm (by decide))

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_local_ge_one

theorem p4Q2PZ37ASG_local_ge_eight (m : ℕ) (hm : 2 ≤ m) (p : F) :
    8 ≤ Mlt m p := by
  rcases p4Q2PZ37ASG_parity_cases p with rfl | rfl
  · exact (show 8 ≤ A 2 by decide).trans
      (p4Q2PZ37ASG_local_ge_degree m 2 0 hm (by decide))
  · exact (show 8 ≤ A 1 by decide).trans
      (p4Q2PZ37ASG_local_ge_degree m 1 1 (by omega) (by decide))

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_local_ge_eight

/-- Lower bound on the actual weighted survivor sum from all its fibers. -/
theorem p4Q2PZ37ASG_survivors_ge_weight (H m b : ℕ)
    (hb : ∀ p : F, b ≤ Mlt m p) :
    2^(Dim H) * b^(Nat.card (Link H)) ≤ (Surv H m).card := by
  classical
  rw [p4Q2PZ37ASB_survivor_card]
  calc
    _ = ∑ p ∈ Closed H, b^(Nat.card (Link H)) := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, p4Q2PZ37ASC_closed_card]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p _
      calc
        b^(Nat.card (Link H)) = ∏ _l : Link H, b := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card]
        _ ≤ _ := by
          apply Finset.prod_le_prod
          · intro l _
            exact Nat.zero_le _
          · intro l _
            exact hb (p l)

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_survivors_ge_weight

theorem p4Q2PZ37ASG_survivors_ge_cycles (H m : ℕ) (hm : 1 ≤ m) :
    2^(Dim H) ≤ (Surv H m).card := by
  simpa only [one_pow, mul_one] using
    p4Q2PZ37ASG_survivors_ge_weight H m 1 (p4Q2PZ37ASG_local_ge_one m hm)

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_survivors_ge_cycles

theorem p4Q2PZ37ASG_survivors_ge_numeric (H m : ℕ) (hm : 1 ≤ m) :
    2^(16*(H+1)^3+1) ≤ (Surv H m).card := by
  simpa only [p4Q2PZ37ASD_cycleDim_numeric] using
    p4Q2PZ37ASG_survivors_ge_cycles H m hm

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_survivors_ge_numeric

theorem p4Q2PZ37ASG_survivors_ge_eight (H m : ℕ) (hm : 2 ≤ m) :
    2^(16*(H+1)^3+1)*8^(24*(H+1)^3) ≤ (Surv H m).card := by
  simpa only [p4Q2PZ37ASD_cycleDim_numeric, p4Q2PZ37ASD_link_card] using
    p4Q2PZ37ASG_survivors_ge_weight H m 8 (p4Q2PZ37ASG_local_ge_eight m hm)

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_survivors_ge_eight

private theorem p4Q2PZ37ASG_lt_two_pow (n : ℕ) : n < (2:ℕ)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

/-- Explicit horizon beyond which the actual survivor count beats a*q^H. -/
theorem p4Q2PZ37ASG_exponential_obstruction
    (a q H m : ℕ) (hH : a+q ≤ H) (hm : 1 ≤ m) :
    a*q^H < (Surv H m).card := by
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
      Nat.mul_le_mul (le_of_lt (p4Q2PZ37ASG_lt_two_pow a))
        (Nat.pow_le_pow_left (le_of_lt (p4Q2PZ37ASG_lt_two_pow q)) H)
    _ = 2^(a+q*H) := by rw [pow_add, pow_mul]
    _ < 2^(a+q*H+1) := hstrict
    _ ≤ 2^(Dim H) := pow_le_pow_right' (by decide : 1 ≤ (2:ℕ)) hd
    _ ≤ _ := p4Q2PZ37ASG_survivors_ge_cycles H m hm

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_exponential_obstruction

theorem p4Q2PZ37ASG_no_exponential_schedule
    (m : ℕ → ℕ) (N : ℕ) (hm : ∀ H : ℕ, N ≤ H → 1 ≤ m H) :
    ¬ ∃ a q : ℕ, ∀ H : ℕ, N ≤ H → (Surv H (m H)).card ≤ a*q^H := by
  rintro ⟨a,q,hcap⟩
  let H := N+a+q
  have hN : N ≤ H := by dsimp [H]; omega
  have hH : a+q ≤ H := by dsimp [H]; omega
  exact (not_lt_of_ge (hcap H hN))
    (p4Q2PZ37ASG_exponential_obstruction a q H (m H) hH (hm H hN))

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_no_exponential_schedule

/-- The genuine error gate forces positive degree if zero degree is excluded. -/
theorem p4Q2PZ37ASG_error_gate_no_exponential
    (beta : ℝ) (hb : 0 ≤ beta) (r : ℕ → ℝ) (m : ℕ → ℕ) (N : ℕ)
    (hzero : ∀ H : ℕ, N ≤ H → r H ≤ Err H beta hb 0)
    (hclose : ∀ H : ℕ, N ≤ H → Err H beta hb (m H) < r H) :
    ¬ ∃ a q : ℕ, ∀ H : ℕ, N ≤ H → (Surv H (m H)).card ≤ a*q^H := by
  apply p4Q2PZ37ASG_no_exponential_schedule m N
  intro H hN
  by_contra hn
  have hm : m H = 0 := by omega
  have hc := hclose H hN
  rw [hm] at hc
  exact (not_lt_of_ge (hzero H hN)) hc

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_error_gate_no_exponential

/-- The certified scaled estimate transfers to the genuine spectral count
only under the original ARW normalized error threshold. -/
theorem p4Q2PZ37ASG_count_scaled
    (H : ℕ) (beta : ℝ) (hb : 0 ≤ beta)
    {ι : Type i} (B : HilbertBasis ι ℝ (K H 2 h2 beta hb))
    (rho : ι → ℝ) (he : ∀ k, Step H 2 h2 beta hb (B k) = rho k • B k)
    (m : ℕ) (r : ℝ) (hr : 0 < r) (hclose : Err H beta hb m < r) :
    (((2*(m+8))^(Rank H) : ℕ) : ℝ≥0∞) * p4Q2PZ37ARL_spectralCount rho r ≤
      (((m+16)^(Rank H)*(S m)^(Nat.card (Link H)) : ℕ) : ℝ≥0∞) := by
  have hc := p4Q2PZ37ASB_count_le H beta hb B rho he m r hr hclose
  have h := p4Q2PZ37ASF_scaled_survivors H m
  calc
    _ ≤ (((2*(m+8))^(Rank H) : ℕ) : ℝ≥0∞) *
        ((Surv H m).card : ℝ≥0∞) := mul_le_mul_right hc _
    _ = ((((2*(m+8))^(Rank H))*(Surv H m).card : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_mul]
    _ ≤ _ := by exact_mod_cast h

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37ASG_count_scaled

end
end MGAP4D.MathlibAnalytic
