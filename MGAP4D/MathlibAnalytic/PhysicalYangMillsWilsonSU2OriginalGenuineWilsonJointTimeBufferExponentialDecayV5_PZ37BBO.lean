import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonCutoffEntropyYoshidaMixingV5_PZ37BBN
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bboProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Q" => p4Q2PZ37AYV_rate

/-- The degree-k term of the exponential series supplies the propagation envelope. -/
theorem p4Q2PZ37BBO_term (t : ℝ) (ht : 0 ≤ t) (r : ℕ) :
    (18 : ℝ)^r * (t^(r+1) / ((r+1).factorial : ℝ)) ≤
      Real.exp (36*t - ((r : ℝ)+1)/2) / 18 := by
  let k := r+1
  let f := fun j : ℕ => Real.exp (-(36*t)) * ((36*t)^j / (j.factorial : ℝ))
  have hs : HasSum f 1 := p4Q2PZ37BBM_mass 36 t
  have hf : f k ≤ 1 := by
    simpa only [Finset.sum_singleton] using
      (hs.summable.sum_le_tsum {k} (fun j _ => by unfold f; positivity)).trans_eq hs.tsum_eq
  have he : (36*t)^k / (k.factorial : ℝ) ≤ Real.exp (36*t) := by
    unfold f at hf
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _), one_mul] at hf
    exact hf
  have half : (1/2 : ℝ) ≤ Real.exp (-(1/2 : ℝ)) := by
    linarith only [Real.add_one_le_exp (-(1/2 : ℝ))]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) half k
  rw [← Real.exp_nat_mul] at hh
  have h := mul_le_mul he hh (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add, div_mul_eq_mul_div, ← mul_pow] at h
  dsimp only [k] at h
  rw [Nat.cast_add, Nat.cast_one, show 36*t*(1/2) = 18*t by ring,
    show 36*t + ((r : ℝ)+1)*(-(1/2)) = 36*t - ((r : ℝ)+1)/2 by ring,
    mul_pow, pow_succ (18 : ℝ)] at h
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 18)).mpr
  refine le_trans (le_of_eq ?_) h
  ring

/-- The Yoshida factor is bounded by an exponential in the block radius. -/
theorem p4Q2PZ37BBO_space (beta : ℝ) (hb : |beta| ≤ 1/6912) (d : ℕ) :
    (Q beta)^d * Q beta / (1-Q beta) ≤
      2 * Real.exp (-((d : ℝ)+1)/2) := by
  have hq : Q beta ≤ 1/2 := by unfold p4Q2PZ37AYV_rate; linarith only [hb]
  have h0 := p4Q2PZ37AYV_rate_nonneg beta
  have h : Q beta ≤ Real.exp (-(1/2 : ℝ)) := by
    linarith only [hq, Real.add_one_le_exp (-(1/2 : ℝ))]
  have hp := pow_le_pow_left₀ h0 h (d+1)
  rw [pow_succ (Q beta), ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one,
    show ((d : ℝ)+1)*(-(1/2)) = -((d : ℝ)+1)/2 by ring] at hp
  apply (div_le_iff₀ (by linarith only [hq] : 0 < 1-Q beta)).mpr
  have hmul := mul_le_mul_of_nonneg_left hq (Real.exp_pos (-((d : ℝ)+1)/2)).le
  exact hp.trans (by linarith only [hmul])

/-- Short and long heat-bath times give the same joint exponential envelope. -/
theorem p4Q2PZ37BBO_split (A B C t k l : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (hk : 0 ≤ k) (hl : 0 ≤ l) :
    min (A * Real.exp (-(7/40 : ℝ)*t))
      (B * Real.exp (36*t-k/2) + C * Real.exp (-l/2-(7/40 : ℝ)*t)) ≤
    (A+B+C) * Real.exp (-(7/80 : ℝ)*t - (7/11520 : ℝ)*min k l) := by
  let E := Real.exp (-(7/80 : ℝ)*t - (7/11520 : ℝ)*min k l)
  have he : 0 ≤ E := (Real.exp_pos _).le
  by_cases h : k ≤ 144*t
  · apply le_trans (min_le_left _ _)
    apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
    · linarith only [hb,hc]
    · apply Real.exp_le_exp.mpr
      linarith only [h,min_le_left k l]
  · apply le_trans (min_le_right _ _)
    have h1 : Real.exp (36*t-k/2) ≤ E := by
      apply Real.exp_le_exp.mpr
      linarith only [h,hk,min_le_left k l]
    have h2 : Real.exp (-l/2-(7/40 : ℝ)*t) ≤ E := by
      apply Real.exp_le_exp.mpr
      linarith only [hl,ht,min_le_right k l]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h1 hb)
      (mul_le_mul_of_nonneg_left h2 hc)) ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha]) he

/-- Simultaneous decay in heat-bath time and the smaller of the two buffers. -/
theorem p4Q2PZ37BBO_joint (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg)
    (u : L (Single beta S A)) (hu : 0 ≤ u)
    (hm : (∫ U, u U ∂Single beta S A) = 1)
    (hp : Integrable (fun U => Psi (u U)) (Single beta S A)) (t : NNReal)
    (F : Finset IE) (d : ℕ) (hD : Ball F d ⊆ S)
    (O : Cfg → ℝ) (hOc : Continuous O) (M : ℝ) (hM : 0 ≤ M)
    (hO : ∀ U, |O U| ≤ M) (hlocO : Local F O)
    (J : Finset IE) (H : Cfg → ℝ) (hc : Continuous H) (hl : Local J H)
    (hi : H =ᵐ[Single beta S A] (fun U => u U))
    (r : ℕ) (hd : Disjoint (Ball F d) (Ball J r)) :
    |(∫ U, T1 beta S A t u U * O U ∂Single beta S A) -
      (∫ U, O U ∂Single beta S A)| ≤
    (M * Real.sqrt (2 * Ent (Single beta S A) (fun U => u U)) +
      2*M*(J.card : ℝ)/18 +
      4*M*(F.card : ℝ)*Real.sqrt (2 * Ent (Single beta S A) (fun U => u U))) *
      Real.exp (-(7/80 : ℝ)*(t : ℝ) -
        (7/11520 : ℝ)*min ((r : ℝ)+1) ((d : ℝ)+1)) := by
  have hq : Q beta < 1 := by unfold p4Q2PZ37AYV_rate; linarith only [hb]
  have h := p4Q2PZ37BBN_entropy_yoshida beta S hS hb A u hu hm hp t F d hD hq O hOc
    M hM hO hlocO J H hc hl hi r hd
  let V := Real.sqrt (2 * Ent (Single beta S A) (fun U => u U))
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  refine le_trans h (le_trans ?_ (p4Q2PZ37BBO_split (M*V) (2*M*(J.card : ℝ)/18)
    (4*M*(F.card : ℝ)*V) t ((r : ℝ)+1) ((d : ℝ)+1)
    (by positivity) (by positivity) (by positivity) t.property (by positivity) (by positivity)))
  apply min_le_min
  · exact le_of_eq (mul_assoc _ _ _).symm
  · apply add_le_add
    · have h1 := mul_le_mul_of_nonneg_left (p4Q2PZ37BBO_term t t.property r)
        (show 0 ≤ 2*M*(J.card : ℝ) by positivity)
      refine le_trans (le_of_eq ?_) (le_trans h1 (le_of_eq ?_)) <;> ring
    · have h2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (p4Q2PZ37BBO_space beta hb d)
          (show 0 ≤ 2*M*(F.card : ℝ) by positivity))
        (show 0 ≤ V * Real.exp (-(7/40 : ℝ)*(t : ℝ)) by positivity)
      refine le_trans h2 (le_of_eq ?_)
      rw [show -((d : ℝ)+1)/2 - (7/40 : ℝ)*(t : ℝ) = -((d : ℝ)+1)/2 + (-(7/40 : ℝ)*(t : ℝ)) by ring, Real.exp_add]
      ring

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBO_term
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBO_space
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBO_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BBO_joint
