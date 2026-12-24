import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralAdjacentHaarGaugeWordBoundsV5_PZ37BGG
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Module
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Quotient.Basic
import MGAP4D.MathlibAnalytic.NormalizedCompactHaarInversion
import MGAP4D.MathlibAnalytic.SpecialUnitaryWilsonPlaquetteEnergyInversion
import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2ThreeModeKrylovAdjacentPairHaarQuaternionOrbitComplexV5_PZ35D3
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000

set_option maxRecDepth 6000
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "DH" => (normalizedCompactHaar G)
local notation "Quat" => p4Q2PZ35B_quaternionFamily

theorem p4Q2PZ37BGH_inv (y : G) : chi y⁻¹ = chi y := by
  have h := (p4Q2PZ37BDJ_char 1).2.2.1 y
  have e : -(1 : ℝ)*(1-chi y⁻¹) = -1*(1-chi y) := Real.exp_injective h
  linarith only [e]

theorem p4Q2PZ37BGH_orbit (b y : G) :
    (∑ k : Fin 4, chi (Quat k*y) * chi ((Quat k*y)⁻¹*b)) = chi b := by
  have h := p4Q2PZ35D3_SU2_complexOrbitTrace b y
  have tr := (p4Q2PZ37BDJ_char 0).2.2.2.2.1
  simp_rw [tr] at h
  rw [Fin.sum_univ_four] at h ⊢
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul]
  linear_combination (norm := ring) h / 4

theorem p4Q2PZ37BGH_convolution (b : G) :
    (∫ y : G, chi y * chi (y⁻¹*b) ∂DH) = chi b / 4 := by
  let F := fun y : G => chi y * chi (y⁻¹*b)
  have hf : Continuous F := p4Q2PZ37AWJ_char_cont.mul
    (p4Q2PZ37AWJ_char_cont.comp (continuous_id.inv.mul continuous_const))
  have hp (k : Fin 4) : MeasurePreserving (fun y : G => Quat k*y) DH DH := by
    simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G (Quat k) 1
  have eq (k : Fin 4) : (∫ y : G, F (Quat k*y) ∂DH) = ∫ y, F y ∂DH := by
    have h := integral_map_of_stronglyMeasurable (μ := DH) (hp k).measurable hf.stronglyMeasurable
    rw [(hp k).map_eq] at h
    exact h.symm
  have hi (k : Fin 4) : Integrable (fun y : G => F (Quat k*y)) DH :=
    (hf.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have orbit (y : G) : (∑ k : Fin 4, F (Quat k*y)) = chi b := p4Q2PZ37BGH_orbit b y
  have h := integral_finset_sum (μ := DH) (Finset.univ : Finset (Fin 4))
    (f := fun k y => F (Quat k*y)) (fun k _ => hi k)
  simp_rw [orbit,eq] at h
  rw [integral_const,probReal_univ,one_smul,Fin.sum_univ_four] at h
  change (∫ y, F y ∂DH) = _
  linarith only [h]

theorem p4Q2PZ37BGH_mixed (g v : G) :
    (∫ y : G, chi (y*g) * chi (y*v) ∂DH) = chi (v⁻¹*g) / 4 := by
  let b := v⁻¹*g
  let F := fun y : G => chi y * chi (y⁻¹*b)
  have hf : Continuous F := p4Q2PZ37AWJ_char_cont.mul
    (p4Q2PZ37AWJ_char_cont.comp (continuous_id.inv.mul continuous_const))
  have hp : MeasurePreserving (fun y : G => y*g) DH DH := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 g
  have eq (y : G) : chi (y*g) * chi (y*v) = F (y*g) := by
    have e : ((y*g)⁻¹*b)⁻¹ = g⁻¹*(v*y)*g := by unfold b; group
    have cyc : chi (v*y) = chi (y*v) := by
      simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (y*v) v).2
    unfold F
    rw [← p4Q2PZ37BGH_inv ((y*g)⁻¹*b),e,(p4Q2PZ37BDJ_char 0).2.2.2.1,cyc]
  have h := integral_map_of_stronglyMeasurable (μ := DH) hp.measurable hf.stronglyMeasurable
  rw [hp.map_eq] at h
  simp_rw [eq]
  exact h.symm.trans (p4Q2PZ37BGH_convolution b)

theorem p4Q2PZ37BGH_diagonal (g : G) :
    (∫ y : G, chi (y*g)^2 ∂DH) = 1/4 := by
  have h : chi (1 : G) = 1 := by
    rw [(p4Q2PZ37BCO_character 1 1).1]
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    norm_num
  simp only [pow_two,p4Q2PZ37BGH_mixed,inv_mul_cancel,h]

theorem p4Q2PZ37BGH_center (g v : G) (c : ℝ) :
    (∫ y : G, (chi (y*g) - c) * chi (y*v) ∂DH) = chi (v⁻¹*g) / 4 := by
  have ct (k : G) : Continuous (fun y : G => chi (y*k)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  have eq (y : G) : (chi (y*g) - c) * chi (y*v) =
      chi (y*g) * chi (y*v) - chi (y*v) * c := by ring
  simp_rw [eq]
  have h1 : Integrable (fun y : G => chi (y*g) * chi (y*v)) DH :=
    ((ct g).mul (ct v)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun y : G => chi (y*v) * c) DH :=
    ((ct v).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub h1 h2,p4Q2PZ37BGH_mixed,p4Q2PZ37BGG_haar,sub_zero]

theorem p4Q2PZ37BGH_criterion (g h v w : G) (c d : ℝ) :
    ((∫ y : G, (chi (y*g) - c) * chi (y*v) ∂DH) -
     (∫ y : G, (chi (y*h) - d) * chi (y*w) ∂DH) = 0) ↔
      chi (v⁻¹*g) = chi (w⁻¹*h) := by
  rw [p4Q2PZ37BGH_center,p4Q2PZ37BGH_center]
  constructor <;> intro e <;> linarith only [e]

theorem p4Q2PZ37BGH_linear (g h v w : G) (c d β a L : ℝ)
    (diff : |chi (v⁻¹*g) - chi (w⁻¹*h)| ≤ a*L) :
    |β*((∫ y : G, (chi (y*g) - c) * chi (y*v) ∂DH) -
      (∫ y : G, (chi (y*h) - d) * chi (y*w) ∂DH))| ≤ a*(|β| *L/4) := by
  rw [p4Q2PZ37BGH_center,p4Q2PZ37BGH_center,← sub_div,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [mul_le_mul_of_nonneg_left diff (abs_nonneg β)]

theorem p4Q2PZ37BGH_words {ι : Type*} (t : Finset ι) (n : ℕ)
    (code : ι → Fin n → Fin 3 × Bool) (inj : Set.InjOn code ↑t)
    (β B M : ℝ) (hB : 0 < B) (hb : |β| ≤ B) (hM : 0 ≤ M)
    (g : G) (v : Fin 3 × Bool → G) (c : ι → ℝ) (hc : ∀ j ∈ t, |c j| ≤ M) :
    |∑ j ∈ t, ((β^n / (n.factorial : ℝ)) *
      (∫ y : G, chi (y*g) * (∏ i : Fin n, chi (y*v (code j i))) ∂DH)) * c j| ≤
      M*((6*B)^n / (n.factorial : ℝ)) := by
  let a := (6*B)^n / (n.factorial : ℝ)
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have ha : 0 < a := by unfold a; positivity
  have gap : Real.log ((6 : ℝ)^n) - Real.log a ≤ Real.log (n.factorial : ℝ) - Real.log (B^n) := by
    unfold a
    rw [mul_pow,Real.log_div (by positivity) hf.ne',Real.log_mul (by positivity) (by positivity)]
    exact le_of_eq (by ring)
  have h := p4Q2PZ37BGG_residual t n code inj β B a M 1 hB hb ha hM zero_le_one
    g v c (by simpa only [mul_one] using hc) gap
  rw [mul_one,mul_comm a M] at h
  exact h

theorem p4Q2PZ37BGH_ratio (x : ℝ) (N : ℕ) (hx : 0 ≤ x) (cut : 2*x ≤ (N : ℝ)+1)
    (k : ℕ) : x^(N+k) / ((N+k).factorial : ℝ) ≤
      (x^N / (N.factorial : ℝ)) * (1/2 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : x / ((N+k : ℕ) + 1 : ℝ) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((N+k : ℕ) + 1 : ℝ))]
      push_cast
      linarith only [cut,(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h := mul_le_mul ih hk (by positivity) (by positivity)
    rw [Nat.add_succ,Nat.factorial_succ,pow_succ x,pow_succ (1/2 : ℝ)]
    rw [div_mul_div_comm] at h
    push_cast at h ⊢
    rw [← mul_assoc (x^N / (N.factorial : ℝ))]
    refine le_trans ?_ h
    exact le_of_eq (by ring)

theorem p4Q2PZ37BGH_tail (f : ℕ → ℝ) (M x : ℝ) (N : ℕ)
    (hM : 0 ≤ M) (hx : 0 ≤ x) (cut : 2*x ≤ (N : ℝ)+1)
    (term : ∀ n ≥ N, |f n| ≤ M*(x^n / (n.factorial : ℝ))) :
    Summable (fun k => |f (N+k)|) ∧
      (∑' k, |f (N+k)|) ≤ 2*M*(x^N / (N.factorial : ℝ)) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (M*(x^N / (N.factorial : ℝ)))
  have le (k : ℕ) : |f (N+k)| ≤ M*(x^N / (N.factorial : ℝ)) * (1/2 : ℝ)^k := by
    rw [mul_assoc]
    exact (term _ (Nat.le_add_right N k)).trans
      (mul_le_mul_of_nonneg_left (p4Q2PZ37BGH_ratio x N hx cut k) hM)
  have hs := Summable.of_nonneg_of_le (fun k => abs_nonneg (f (N+k))) le h.summable
  exact ⟨hs,(hs.tsum_le_tsum le h.summable).trans_eq (h.tsum_eq.trans (by ring))⟩

theorem p4Q2PZ37BGH_remainder (f : ℕ → ℝ) (M B a D : ℝ) (N : ℕ)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (cut : 2*(6*B) ≤ (N : ℝ)+1)
    (term : ∀ n ≥ N, |f n| ≤ M*((6*B)^n / (n.factorial : ℝ)))
    (budget : 2*M*((6*B)^N / (N.factorial : ℝ)) ≤ a*D) :
    Summable (fun k => f (N+k)) ∧ |∑' k, f (N+k)| ≤ a*D := by
  obtain ⟨hs,hi⟩ := p4Q2PZ37BGH_tail f M (6*B) N hM (by positivity) cut term
  have hn : Summable (fun k => ‖f (N+k)‖) := by simpa only [Real.norm_eq_abs] using hs
  refine ⟨hn.of_norm,?_⟩
  have h := norm_tsum_le_tsum_norm hn
  simp only [Real.norm_eq_abs] at h
  exact h.trans (hi.trans budget)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_convolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_diagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_criterion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_words
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGH_remainder
