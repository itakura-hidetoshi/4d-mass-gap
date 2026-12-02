import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalProjectedCharacterFusionV5_PZ37AVA
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-! AVB R3A: genuine fusion of the original real tensor channels.
The canonical word splitting is explicit. The fusion projection is a
product of commuting orthogonal projections in the original degree
d+e matrix carrier; no irreducible classification is assumed. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory
open scoped Topology Classical BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "eta" => normalizedCompactHaar G
local notation "Word" => p4Q2PZ37AUJ_Word
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "M" => p4Q2PZ37AUJ_coeff
local notation "P" => p4Q2PZ37AUS_channel
local notation "W" => p4Q2PZ37AUS_weight
local notation "Avg" => p4Q2PZ37AUO_average
local notation "IT" => p4Q2PZ37AUM_intertwines
local notation "T" => p4Q2PZ37AVA_projectedTrace
local notation "c" => p4Q2PZ37AVA_coefficient
local notation "F" => p4Q2PZ37AUZ_fusion
private abbrev AVBMat (d : ℕ) := Matrix (Word d) (Word d) ℝ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

/-- Concatenate the actual tensor words, including empty words. -/
def p4Q2PZ37AVB_append (d e : ℕ) : Word d × Word e ≃ Word (d+e) :=
  Fin.appendEquiv d e
local notation "S" => p4Q2PZ37AVB_append

/-- Transport the genuine Kronecker product to the original carrier. -/
def p4Q2PZ37AVB_kron (d e : ℕ) (A : AVBMat d) (B : AVBMat e) : AVBMat (d+e) :=
  Matrix.reindexAlgEquiv ℝ ℝ (S d e) (A ⊗ₖ B)
local notation "K" => p4Q2PZ37AVB_kron

theorem p4Q2PZ37AVB_kron_mul (d e : ℕ) (A C : AVBMat d) (B D : AVBMat e) :
    K d e (A*C) (B*D) = K d e A B * K d e C D := by
  unfold p4Q2PZ37AVB_kron
  rw [Matrix.mul_kronecker_mul,map_mul]

theorem p4Q2PZ37AVB_kron_transpose (d e : ℕ) (A : AVBMat d) (B : AVBMat e) :
    (K d e A B).transpose = K d e A.transpose B.transpose := by
  ext i j
  rfl

theorem p4Q2PZ37AVB_kron_one (d e : ℕ) :
    K d e 1 1 = 1 := by
  unfold p4Q2PZ37AVB_kron
  rw [Matrix.one_kronecker_one,map_one]

theorem p4Q2PZ37AVB_kron_zero_left (d e : ℕ) (B : AVBMat e) :
    K d e 0 B = 0 := by
  unfold p4Q2PZ37AVB_kron
  rw [Matrix.zero_kronecker,map_zero]

theorem p4Q2PZ37AVB_kron_zero_right (d e : ℕ) (A : AVBMat d) :
    K d e A 0 = 0 := by
  unfold p4Q2PZ37AVB_kron
  rw [Matrix.kronecker_zero,map_zero]

theorem p4Q2PZ37AVB_kron_add_left (d e : ℕ) (A C : AVBMat d) (B : AVBMat e) :
    K d e (A+C) B = K d e A B + K d e C B := by
  unfold p4Q2PZ37AVB_kron
  rw [Matrix.add_kronecker,map_add]

theorem p4Q2PZ37AVB_kron_add_right (d e : ℕ) (A : AVBMat d) (B D : AVBMat e) :
    K d e A (B+D) = K d e A B + K d e A D := by
  unfold p4Q2PZ37AVB_kron
  rw [Matrix.kronecker_add,map_add]

theorem p4Q2PZ37AVB_kron_sum_left (d e : ℕ) (s : Finset ℕ)
    (A : ℕ → AVBMat d) (B : AVBMat e) :
    K d e (∑ j ∈ s, A j) B = ∑ j ∈ s, K d e (A j) B := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,p4Q2PZ37AVB_kron_zero_left]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha,p4Q2PZ37AVB_kron_add_left,ih]

theorem p4Q2PZ37AVB_kron_sum_right (d e : ℕ) (s : Finset ℕ)
    (A : AVBMat d) (B : ℕ → AVBMat e) :
    K d e A (∑ k ∈ s, B k) = ∑ k ∈ s, K d e A (B k) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,p4Q2PZ37AVB_kron_zero_right]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha,Finset.sum_insert ha,p4Q2PZ37AVB_kron_add_right,ih]

theorem p4Q2PZ37AVB_kron_trace (d e : ℕ) (A : AVBMat d) (B : AVBMat e) :
    (K d e A B).trace = A.trace*B.trace := by
  calc
    _ = (A ⊗ₖ B).trace := by
      change (∑ i : Word (d+e), (A ⊗ₖ B) ((S d e).symm i) ((S d e).symm i)) =
        ∑ i : Word d × Word e, (A ⊗ₖ B) i i
      exact Fintype.sum_equiv (S d e).symm _ _ (fun _ => rfl)
    _ = _ := Matrix.trace_kronecker A B

/-- The product of coordinates is split by the actual Fin slot partition. -/
theorem p4Q2PZ37AVB_tensor_append (d e : ℕ) (g : G) :
    R (d+e) g = K d e (R d g) (R e g) := by
  ext i j
  change (∏ a : Fin (d+e), M g (i a) (j a)) =
    (∏ a : Fin d, M g (i (Fin.castAdd e a)) (j (Fin.castAdd e a))) *
      ∏ b : Fin e, M g (i (Fin.natAdd d b)) (j (Fin.natAdd d b))
  exact Fin.prod_univ_add (fun a => M g (i a) (j a))

def p4Q2PZ37AVB_input (d e j k : ℕ) : AVBMat (d+e) :=
  K d e (P d j) (P e k)
local notation "E" => p4Q2PZ37AVB_input

theorem p4Q2PZ37AVB_input_inter (d e j k : ℕ) : IT (d+e) (d+e) (E d e j k) := by
  intro g
  unfold p4Q2PZ37AVB_input
  rw [p4Q2PZ37AVB_tensor_append d e g,← p4Q2PZ37AVB_kron_mul,
    p4Q2PZ37AUS_channel_inter d j g,p4Q2PZ37AUS_channel_inter e k g,
    p4Q2PZ37AVB_kron_mul]

theorem p4Q2PZ37AVB_input_symmetric (d e j k : ℕ) :
    (E d e j k).transpose = E d e j k := by
  unfold p4Q2PZ37AVB_input
  rw [p4Q2PZ37AVB_kron_transpose,p4Q2PZ37AUS_channel_symmetric,
    p4Q2PZ37AUS_channel_symmetric]

theorem p4Q2PZ37AVB_input_mul (d e j k j' k' : ℕ) :
    E d e j k * E d e j' k' = if j=j' ∧ k=k' then E d e j' k' else 0 := by
  unfold p4Q2PZ37AVB_input
  rw [← p4Q2PZ37AVB_kron_mul,p4Q2PZ37AUU_channel_mul d j j',
    p4Q2PZ37AUU_channel_mul e k k']
  by_cases hj : j=j' <;> by_cases hk : k=k' <;>
    simp [hj,hk,p4Q2PZ37AVB_kron_zero_left,p4Q2PZ37AVB_kron_zero_right]

theorem p4Q2PZ37AVB_input_idempotent (d e j k : ℕ) :
    E d e j k * E d e j k = E d e j k := by
  rw [p4Q2PZ37AVB_input_mul,if_pos ⟨rfl,rfl⟩]

theorem p4Q2PZ37AVB_input_comm (d e j k l : ℕ) :
    E d e j k * P (d+e) l = P (d+e) l * E d e j k :=
  p4Q2PZ37AUS_channel_natural (d+e) (d+e) l _ (p4Q2PZ37AVB_input_inter d e j k)

theorem p4Q2PZ37AVB_input_trace (d e j k : ℕ) (g : G) :
    (E d e j k * R (d+e) g).trace = T d j g * T e k g := by
  unfold p4Q2PZ37AVB_input p4Q2PZ37AVA_projectedTrace
  rw [p4Q2PZ37AVB_tensor_append d e g,← p4Q2PZ37AVB_kron_mul,
    p4Q2PZ37AVB_kron_trace]

theorem p4Q2PZ37AVB_input_complete (d e : ℕ) :
    (∑ j ∈ Finset.range (d+1), ∑ k ∈ Finset.range (e+1), E d e j k) = 1 := by
  have hd := p4Q2PZ37AUV_complete d
  have he := p4Q2PZ37AUV_complete e
  change (∑ j ∈ Finset.range (d+1), P d j) = 1 at hd
  change (∑ k ∈ Finset.range (e+1), P e k) = 1 at he
  unfold p4Q2PZ37AVB_input
  simp_rw [← p4Q2PZ37AVB_kron_sum_right]
  rw [← p4Q2PZ37AVB_kron_sum_left,hd,he,p4Q2PZ37AVB_kron_one]

/-- The fusion projector is an actual matrix on the canonical original words. -/
def p4Q2PZ37AVB_fusionProject (d e j k l : ℕ) : AVBMat (d+e) :=
  E d e j k * P (d+e) l
local notation "Q" => p4Q2PZ37AVB_fusionProject

theorem p4Q2PZ37AVB_fusion_inter (d e j k l : ℕ) :
    IT (d+e) (d+e) (Q d e j k l) :=
  p4Q2PZ37AUM_inter_comp (d+e) (d+e) (d+e) _ _
    (p4Q2PZ37AVB_input_inter d e j k) (p4Q2PZ37AUS_channel_inter (d+e) l)

theorem p4Q2PZ37AVB_fusion_symmetric (d e j k l : ℕ) :
    (Q d e j k l).transpose = Q d e j k l := by
  unfold p4Q2PZ37AVB_fusionProject
  rw [Matrix.transpose_mul,p4Q2PZ37AVB_input_symmetric,
    p4Q2PZ37AUS_channel_symmetric,← p4Q2PZ37AVB_input_comm]

theorem p4Q2PZ37AVB_fusion_mul (d e j k l j' k' l' : ℕ) :
    Q d e j k l * Q d e j' k' l' =
      if j=j' ∧ k=k' ∧ l=l' then Q d e j' k' l' else 0 := by
  calc
    _ = E d e j k * (P (d+e) l * E d e j' k') * P (d+e) l' := by
      unfold p4Q2PZ37AVB_fusionProject
      simp only [Matrix.mul_assoc]
    _ = (E d e j k * E d e j' k') * (P (d+e) l * P (d+e) l') := by
      rw [← p4Q2PZ37AVB_input_comm d e j' k' l]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [p4Q2PZ37AVB_input_mul,p4Q2PZ37AUU_channel_mul]
      by_cases hj : j=j' <;> by_cases hk : k=k' <;> by_cases hl : l=l' <;>
        simp [hj,hk,hl,p4Q2PZ37AVB_fusionProject]

theorem p4Q2PZ37AVB_fusion_idempotent (d e j k l : ℕ) :
    Q d e j k l * Q d e j k l = Q d e j k l := by
  rw [p4Q2PZ37AVB_fusion_mul,if_pos ⟨rfl,rfl,rfl⟩]

theorem p4Q2PZ37AVB_fusion_fixed_iff (d e j k l : ℕ) (v : Word (d+e) → ℝ) :
    (Q d e j k l).mulVec v = v ↔
      (E d e j k).mulVec v = v ∧ (P (d+e) l).mulVec v = v := by
  have hE : E d e j k * Q d e j k l = Q d e j k l := by
    unfold p4Q2PZ37AVB_fusionProject
    rw [← Matrix.mul_assoc,p4Q2PZ37AVB_input_idempotent]
  have hP : P (d+e) l * Q d e j k l = Q d e j k l := by
    unfold p4Q2PZ37AVB_fusionProject
    rw [← Matrix.mul_assoc,← p4Q2PZ37AVB_input_comm,Matrix.mul_assoc,
      p4Q2PZ37AUU_channel_idempotent]
  constructor
  · intro h
    constructor
    · calc
        _ = (E d e j k).mulVec ((Q d e j k l).mulVec v) := by rw [h]
        _ = v := by rw [Matrix.mulVec_mulVec,hE,h]
    · calc
        _ = (P (d+e) l).mulVec ((Q d e j k l).mulVec v) := by rw [h]
        _ = v := by rw [Matrix.mulVec_mulVec,hP,h]
  · rintro ⟨hE',hP'⟩
    unfold p4Q2PZ37AVB_fusionProject
    rw [← Matrix.mulVec_mulVec,hP',hE']

theorem p4Q2PZ37AVB_fusion_complete (d e j k : ℕ) :
    (∑ l ∈ Finset.range (d+e+1), Q d e j k l) = E d e j k := by
  have h := p4Q2PZ37AUV_complete (d+e)
  change (∑ l ∈ Finset.range (d+e+1), P (d+e) l) = 1 at h
  unfold p4Q2PZ37AVB_fusionProject
  rw [← Finset.mul_sum,h,mul_one]

theorem p4Q2PZ37AVB_total_complete (d e : ℕ) :
    (∑ j ∈ Finset.range (d+1), ∑ k ∈ Finset.range (e+1),
      ∑ l ∈ Finset.range (d+e+1), Q d e j k l) = 1 := by
  simp_rw [p4Q2PZ37AVB_fusion_complete]
  exact p4Q2PZ37AVB_input_complete d e

private theorem avb_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37AVB_fusion_trace_integral (d e j k l : ℕ) :
    (Q d e j k l).trace = ∫ g : G, W l g*(T d j g*T e k g) ∂eta := by
  have hc (i : Word (d+e)) : Continuous (fun g : G => (E d e j k * R (d+e) g) i i) := by
    simp only [Matrix.mul_apply]
    exact continuous_finset_sum _ (fun q _ => continuous_const.mul
      (p4Q2PZ37AUJ_tensor_cont (d+e) q i))
  change (E d e j k * Avg (d+e) (W l)).trace = _
  rw [p4Q2PZ37AUO_average_left_mul (d+e) (d+e) _ _ (p4Q2PZ37AUS_weight_cont l)]
  calc
    _ = ∫ g : G, ∑ i : Word (d+e), W l g*(E d e j k * R (d+e) g) i i ∂eta := by
      change (∑ i : Word (d+e), ∫ g : G, W l g*(E d e j k * R (d+e) g) i i ∂eta) = _
      exact (integral_finset_sum _ (fun i _ => avb_integrable
        ((p4Q2PZ37AUS_weight_cont l).mul
          (hc i)))).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change (∑ i : Word (d+e), W l g*(E d e j k * R (d+e) g) i i) =
        W l g*(T d j g*T e k g)
      rw [← Finset.mul_sum]
      change W l g*(E d e j k * R (d+e) g).trace = _
      rw [p4Q2PZ37AVB_input_trace]

theorem p4Q2PZ37AVB_fusion_trace (d e j k l : ℕ) :
    (Q d e j k l).trace = if F j k l then ((l:ℝ)+1)*c d j*c e k else 0 := by
  rw [p4Q2PZ37AVB_fusion_trace_integral,p4Q2PZ37AVA_projected_fusion_moment]

/-- Reuse the finite-dimensional projection trace theorem, without a separate spectral assumption. -/
theorem p4Q2PZ37AVB_fusion_trace_rank (d e j k l : ℕ) :
    (Q d e j k l).trace = ((Q d e j k l).rank : ℝ) := by
  let A := Q d e j k l
  let L := Matrix.toLin' A
  have hAA : A * A = A := p4Q2PZ37AVB_fusion_idempotent d e j k l
  have hp : LinearMap.IsProj (LinearMap.range L) L := by
    refine ⟨?_, ?_⟩
    · intro x
      exact ⟨x,rfl⟩
    · intro x hx
      obtain ⟨y,hy⟩ := hx
      change A.mulVec y = x at hy
      change A.mulVec x = x
      rw [← hy,Matrix.mulVec_mulVec,hAA]
  calc
    _ = LinearMap.trace ℝ (Word (d+e) → ℝ) L := (Matrix.trace_toLin'_eq A).symm
    _ = (Module.finrank ℝ (LinearMap.range L) : ℝ) := hp.trace
    _ = _ := rfl

theorem p4Q2PZ37AVB_fusion_rank (d e j k l : ℕ) :
    ((Q d e j k l).rank : ℝ) =
      if F j k l then ((l:ℝ)+1)*c d j*c e k else 0 :=
  (p4Q2PZ37AVB_fusion_trace_rank d e j k l).symm.trans
    (p4Q2PZ37AVB_fusion_trace d e j k l)

private theorem avb_zero_of_trace (d e j k l : ℕ) (h : (Q d e j k l).trace = 0) :
    Q d e j k l = 0 := by
  apply p4Q2PZ37AUP_energy_zero (d+e)
  rw [p4Q2PZ37AVB_fusion_symmetric,p4Q2PZ37AVB_fusion_idempotent,h]

theorem p4Q2PZ37AVB_fusion_zero_of_forbidden (d e j k l : ℕ) (h : ¬ F j k l) :
    Q d e j k l = 0 := by
  apply avb_zero_of_trace
  rw [p4Q2PZ37AVB_fusion_trace,if_neg h]

theorem p4Q2PZ37AVB_fusion_nonzero_iff (d e j k l : ℕ) :
    Q d e j k l ≠ 0 ↔ F j k l ∧ 0 < c d j ∧ 0 < c e k := by
  constructor
  · intro h
    have hf : F j k l := by
      by_contra hn
      exact h (p4Q2PZ37AVB_fusion_zero_of_forbidden d e j k l hn)
    have hd : 0 < c d j := by
      by_contra! hn
      have hz := le_antisymm hn (p4Q2PZ37AVA_coefficient_nonneg d j)
      apply h
      apply avb_zero_of_trace
      rw [p4Q2PZ37AVB_fusion_trace,if_pos hf,hz,mul_zero,zero_mul]
    have he : 0 < c e k := by
      by_contra! hn
      have hz := le_antisymm hn (p4Q2PZ37AVA_coefficient_nonneg e k)
      apply h
      apply avb_zero_of_trace
      rw [p4Q2PZ37AVB_fusion_trace,if_pos hf,hz,mul_zero]
    exact ⟨hf,hd,he⟩
  · rintro ⟨hf,hd,he⟩ h
    have ht := p4Q2PZ37AVB_fusion_trace d e j k l
    rw [h,Matrix.trace_zero,if_pos hf] at ht
    have hp : 0 < ((l:ℝ)+1)*c d j*c e k := by positivity
    linarith

theorem p4Q2PZ37AVB_rank_budget (d e j k : ℕ) :
    (∑ l ∈ Finset.range (d+e+1), (Q d e j k l).rank) = (P d j).rank * (P e k).rank := by
  have h : (∑ l ∈ Finset.range (d+e+1), (Q d e j k l).trace) =
      ((P d j).rank : ℝ)*((P e k).rank : ℝ) := by
    rw [← Matrix.trace_sum,p4Q2PZ37AVB_fusion_complete]
    unfold p4Q2PZ37AVB_input
    rw [p4Q2PZ37AVB_kron_trace,p4Q2PZ37AUV_trace_rank d j,p4Q2PZ37AUV_trace_rank e k]
  simp_rw [p4Q2PZ37AVB_fusion_trace_rank] at h
  exact_mod_cast h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_transpose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_zero_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_zero_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_add_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_add_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_sum_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_sum_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_kron_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_tensor_append
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_input
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_input_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_input_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_input_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_input_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_input_comm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_input_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_input_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusionProject
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_inter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_mul
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_idempotent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_fixed_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_total_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_trace_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_trace_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_zero_of_forbidden
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_fusion_nonzero_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVB_rank_budget
