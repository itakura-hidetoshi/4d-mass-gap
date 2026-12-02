import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineHaarTripleFusionV5_PZ37AUZ
import Mathlib.Tactic

/-! AVA R1A candidate: projected traces of the original real tensor
representation, computed by genuine normalized Haar convolution. The
coefficient is recovered from the actual real projection rank; no
identification with a real irreducible of dimension j+1 is assumed.
The restricted-trace fusion moment is a scalar identity. Realization
as the rank of a tensor-product fusion projector is a separate step. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Polynomial
open scoped Topology Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 4000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "eta" => normalizedCompactHaar G
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "U" => p4Q2PZ37AUS_poly
local notation "H" => p4Q2PZ37AUS_haarPoly
local notation "ch" => p4Q2PZ37AUS_character
local notation "W" => p4Q2PZ37AUS_weight
local notation "R" => p4Q2PZ37AUJ_tensor
local notation "P" => p4Q2PZ37AUS_channel
local notation "Avg" => p4Q2PZ37AUO_average
local notation "F" => p4Q2PZ37AUV_tracePoly
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure eta := normalizedCompactHaar_isProbabilityMeasure G

private theorem ava_integrable {f : G → ℝ} (hf : Continuous f) : Integrable f eta :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The normalized character weight extracts its matching component. -/
theorem p4Q2PZ37AVA_weighted_character_convolution (i j : ℕ) (t : G) :
    (∫ g : G, ch i g * W j (g⁻¹*t) ∂eta) = if i=j then ch j t else 0 := by
  calc
    _ = ((j:ℝ)+1)*(∫ g : G, ch i g*ch j (g⁻¹*t) ∂eta) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro g
      unfold p4Q2PZ37AUS_weight
      ring
    _ = _ := by
      rw [p4Q2PZ37AUU_character_convolution]
      by_cases h : i=j
      · simp only [if_pos h]
        have hn : (j:ℝ)+1 ≠ 0 := by positivity
        field_simp [hn]
      · simp only [if_neg h,mul_zero]

/-- Polynomial convolution is exact on every finite degree, with no
assumption on whether j belongs to the original support. -/
theorem p4Q2PZ37AVA_weighted_poly_convolution (p : Polynomial ℝ) (j : ℕ) (t : G) :
    (∫ g : G, p.eval (chi g)*W j (g⁻¹*t) ∂eta) = H (p*U j)*ch j t := by
  let N := max p.natDegree j
  have hp : p.natDegree ≤ N := le_max_left _ _
  have hj : j ∈ Finset.range (N+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  have he := p4Q2PZ37AUU_expansion N p hp
  have hv (g : G) : p.eval (chi g) =
      ∑ i ∈ Finset.range (N+1), H (p*U i)*ch i g := by
    have h := congrArg (fun q : Polynomial ℝ => q.eval (chi g)) he
    simpa only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,
      p4Q2PZ37AUS_character] using h
  have hint (i : ℕ) : Integrable
      (fun g : G => H (p*U i)*(ch i g*W j (g⁻¹*t))) eta :=
    ava_integrable (continuous_const.mul ((p4Q2PZ37AUS_character_cont i).mul
      ((p4Q2PZ37AUS_weight_cont j).comp (continuous_id.inv.mul continuous_const))))
  calc
    _ = ∫ g : G, ∑ i ∈ Finset.range (N+1), H (p*U i)*(ch i g*W j (g⁻¹*t)) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change p.eval (chi g)*W j (g⁻¹*t) =
        ∑ i ∈ Finset.range (N+1), H (p*U i)*(ch i g*W j (g⁻¹*t))
      rw [hv g,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    _ = ∑ i ∈ Finset.range (N+1), ∫ g : G, H (p*U i)*(ch i g*W j (g⁻¹*t)) ∂eta :=
      integral_finset_sum _ (fun i _ => hint i)
    _ = ∑ i ∈ Finset.range (N+1), H (p*U i)*(if i=j then ch j t else 0) := by
      simp_rw [integral_const_mul,p4Q2PZ37AVA_weighted_character_convolution]
    _ = _ := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro i _hi hne
        rw [if_neg hne,mul_zero]
      · intro hnot
        exact (hnot hj).elim

/-- A coefficient of the actual real tensor character polynomial. -/
def p4Q2PZ37AVA_coefficient (d j : ℕ) : ℝ := H (F d*U j)
local notation "c" => p4Q2PZ37AVA_coefficient

/-- Trace of the actual representation restricted by the Haar projector,
computed on the original finite-dimensional ambient carrier. -/
def p4Q2PZ37AVA_projectedTrace (d j : ℕ) (t : G) : ℝ := (P d j * R d t).trace
local notation "T" => p4Q2PZ37AVA_projectedTrace

theorem p4Q2PZ37AVA_trace_eval (d : ℕ) (t : G) :
    (R d t).trace = (F d).eval (chi t) := by
  rw [p4Q2PZ37AUJ_tensor_trace]
  simp only [p4Q2PZ37AUV_tracePoly,Polynomial.eval_pow,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X]

/-- Translate the actual Haar average, then apply polynomial convolution. -/
theorem p4Q2PZ37AVA_projectedTrace_character (d j : ℕ) (t : G) : T d j t = c d j*ch j t := by
  have hc : Continuous (fun g : G => W j (t⁻¹*g)) :=
    (p4Q2PZ37AUS_weight_cont j).comp (continuous_const.mul continuous_id)
  calc
    _ = (R d t*P d j).trace := Matrix.trace_mul_comm _ _
    _ = (Avg d (fun g : G => W j (t⁻¹*g))).trace := by
      change (R d t*Avg d (W j)).trace = _
      rw [p4Q2PZ37AUO_average_left_translate d t (W j) (p4Q2PZ37AUS_weight_cont j)]
    _ = ∫ g : G, W j (t⁻¹*g)*(R d g).trace ∂eta :=
      p4Q2PZ37AUP_average_trace d _ hc
    _ = ∫ g : G, (F d).eval (chi g)*W j (g⁻¹*t) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change W j (t⁻¹*g)*(R d g).trace = (F d).eval (chi g)*W j (g⁻¹*t)
      have hw : W j (t⁻¹*g) = W j (g⁻¹*t) := by
        calc
          _ = W j (t⁻¹*g)⁻¹ := (p4Q2PZ37AUS_weight_inv j (t⁻¹*g)).symm
          _ = _ := by rw [mul_inv_rev,inv_inv]
      rw [p4Q2PZ37AVA_trace_eval,hw]
      exact mul_comm _ _
    _ = _ := p4Q2PZ37AVA_weighted_poly_convolution (F d) j t

theorem p4Q2PZ37AVA_projectedTrace_one (d j : ℕ) : T d j 1 = ((P d j).rank : ℝ) := by
  unfold p4Q2PZ37AVA_projectedTrace
  rw [p4Q2PZ37AUJ_tensor_one,Matrix.mul_one,p4Q2PZ37AUV_trace_rank]

theorem p4Q2PZ37AVA_rank_coefficient (d j : ℕ) :
    ((P d j).rank : ℝ) = ((j:ℝ)+1)*c d j := by
  exact (p4Q2PZ37AUV_trace_rank d j).symm.trans
    (p4Q2PZ37AUV_channel_trace d j)

theorem p4Q2PZ37AVA_coefficient_rank (d j : ℕ) :
    c d j = ((P d j).rank : ℝ)/((j:ℝ)+1) := by
  have hn : (j:ℝ)+1 ≠ 0 := by positivity
  apply (eq_div_iff hn).2
  rw [mul_comm,p4Q2PZ37AVA_rank_coefficient]

theorem p4Q2PZ37AVA_coefficient_nonneg (d j : ℕ) : 0 ≤ c d j := by
  rw [p4Q2PZ37AVA_coefficient_rank]
  positivity

theorem p4Q2PZ37AVA_coefficient_above (d j : ℕ) (h : d<j) : c d j = 0 :=
  p4Q2PZ37AUU_orthogonal_above d j (F d) (p4Q2PZ37AUV_tracePoly_degree d) h

theorem p4Q2PZ37AVA_projectedTrace_above (d j : ℕ) (h : d<j) (t : G) : T d j t = 0 := by
  rw [p4Q2PZ37AVA_projectedTrace_character,p4Q2PZ37AVA_coefficient_above d j h,zero_mul]

/-- Complete trace reconstruction on the original tensor representation. -/
theorem p4Q2PZ37AVA_trace_reconstruct (d : ℕ) (t : G) :
    (R d t).trace = ∑ j ∈ Finset.range (d+1), T d j t := by
  have hs := p4Q2PZ37AUV_complete d
  change (∑ j ∈ Finset.range (d+1), P d j) = 1 at hs
  symm
  unfold p4Q2PZ37AVA_projectedTrace
  rw [← Matrix.trace_sum,← Matrix.sum_mul,hs,Matrix.one_mul]

theorem p4Q2PZ37AVA_trace_orthogonal (d e j k : ℕ) :
    (∫ g : G, T d j g*T e k g ∂eta) = if j=k then c d j*c e k else 0 := by
  calc
    _ = ∫ g : G, (c d j*c e k)*(ch j g*ch k g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change T d j g*T e k g = (c d j*c e k)*(ch j g*ch k g)
      rw [p4Q2PZ37AVA_projectedTrace_character d j g,p4Q2PZ37AVA_projectedTrace_character e k g]
      ring
    _ = _ := by
      rw [integral_const_mul,p4Q2PZ37AUS_character_orthonormal]
      split_ifs <;> ring

/-- Genuine scalar fusion moment of projected traces. The corresponding
real tensor-product projection and its rank still have to be constructed. -/
theorem p4Q2PZ37AVA_projected_fusion_moment (d e j k l : ℕ) :
    (∫ g : G, W l g*(T d j g*T e k g) ∂eta) =
      if p4Q2PZ37AUZ_fusion j k l then ((l:ℝ)+1)*c d j*c e k else 0 := by
  calc
    _ = ∫ g : G, (((l:ℝ)+1)*c d j*c e k)*(ch j g*ch k g*ch l g) ∂eta := by
      apply integral_congr_ae
      apply ae_of_all
      intro g
      change W l g*(T d j g*T e k g) = (((l:ℝ)+1)*c d j*c e k)*(ch j g*ch k g*ch l g)
      rw [p4Q2PZ37AVA_projectedTrace_character d j g,p4Q2PZ37AVA_projectedTrace_character e k g]
      unfold p4Q2PZ37AUS_weight
      ring
    _ = _ := by
      rw [integral_const_mul,p4Q2PZ37AUZ_triple_haar]
      split_ifs <;> ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_weighted_character_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_weighted_poly_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_coefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_projectedTrace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_trace_eval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_projectedTrace_character
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_projectedTrace_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_rank_coefficient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_coefficient_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_coefficient_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_coefficient_above
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_projectedTrace_above
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_trace_reconstruct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_trace_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AVA_projected_fusion_moment
