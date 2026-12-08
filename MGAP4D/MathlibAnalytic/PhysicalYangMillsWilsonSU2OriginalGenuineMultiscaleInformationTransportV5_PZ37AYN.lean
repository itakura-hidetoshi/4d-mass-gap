import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineDeterministicKLDataProcessingV5_PZ37AYM
import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Typed multiscale deterministic coarse graining. Each stage may have a
different measurable carrier. All laws arise by composition from the genuine
finite-volume Wilson regional laws. Ordinary data processing yields
non-increase, not strict contraction. Quantitative rates are separate explicit
hypotheses, with no assertion that a given physical blocking satisfies them.
No continuum or Hamiltonian spectral assertion. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section TypedChain
variable {X : ℕ → Type*}

def p4Q2PZ37AYN_chain (f : ∀ k : ℕ, X k → X (k+1)) :
    (k : ℕ) → X 0 → X k
  | 0 => id
  | k+1 => f k ∘ p4Q2PZ37AYN_chain f k

theorem p4Q2PZ37AYN_chain_zero (f : ∀ k : ℕ, X k → X (k+1)) :
    p4Q2PZ37AYN_chain f 0 = id := rfl

theorem p4Q2PZ37AYN_chain_succ (f : ∀ k : ℕ, X k → X (k+1)) (k : ℕ) :
    p4Q2PZ37AYN_chain f (k+1) = f k ∘ p4Q2PZ37AYN_chain f k := rfl

variable [∀ k : ℕ, MeasurableSpace (X k)]

theorem p4Q2PZ37AYN_chain_measurable (f : ∀ k : ℕ, X k → X (k+1))
    (hf : ∀ k, Measurable (f k)) (k : ℕ) :
    Measurable (p4Q2PZ37AYN_chain f k) := by
  induction k with
  | zero =>
    rw [p4Q2PZ37AYN_chain_zero]
    exact measurable_id
  | succ k ih =>
    rw [p4Q2PZ37AYN_chain_succ]
    exact (hf k).comp ih

theorem p4Q2PZ37AYN_chain_law_succ (mu : Measure (X 0))
    (f : ∀ k : ℕ, X k → X (k+1)) (hf : ∀ k, Measurable (f k)) (k : ℕ) :
    mu.map (p4Q2PZ37AYN_chain f (k+1)) =
      (mu.map (p4Q2PZ37AYN_chain f k)).map (f k) := by
  rw [p4Q2PZ37AYN_chain_succ,
    Measure.map_map (hf k) (p4Q2PZ37AYN_chain_measurable f hf k)]

theorem p4Q2PZ37AYN_chain_kl_step (mu nu : Measure (X 0))
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (f : ∀ k : ℕ, X k → X (k+1)) (hf : ∀ k, Measurable (f k)) (k : ℕ) :
    klDiv (mu.map (p4Q2PZ37AYN_chain f (k+1))) (nu.map (p4Q2PZ37AYN_chain f (k+1))) ≤
      klDiv (mu.map (p4Q2PZ37AYN_chain f k)) (nu.map (p4Q2PZ37AYN_chain f k)) := by
  rw [p4Q2PZ37AYN_chain_succ]
  exact p4Q2PZ37AYM_processing_comp mu nu _ (f k)
    (p4Q2PZ37AYN_chain_measurable f hf k) (hf k)

theorem p4Q2PZ37AYN_chain_kl_antitone (mu nu : Measure (X 0))
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (f : ∀ k : ℕ, X k → X (k+1)) (hf : ∀ k, Measurable (f k)) :
    Antitone (fun k => klDiv (mu.map (p4Q2PZ37AYN_chain f k))
      (nu.map (p4Q2PZ37AYN_chain f k))) :=
  antitone_nat_of_succ_le (p4Q2PZ37AYN_chain_kl_step mu nu f hf)

theorem p4Q2PZ37AYN_identity_no_loss (mu nu : Measure (X 0)) :
    klDiv (mu.map id) (nu.map id) = klDiv mu nu := by simp
end TypedChain

section Quantitative
theorem p4Q2PZ37AYN_rate_product (I q : ℕ → ℝ≥0∞)
    (h : ∀ k, I (k+1) ≤ q k * I k) (k : ℕ) :
    I k ≤ (∏ j ∈ Finset.range k, q j) * I 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      I (k+1) ≤ q k * I k := h k
      _ ≤ q k * ((∏ j ∈ Finset.range k, q j) * I 0) :=
        mul_le_mul_right ih _
      _ = (∏ j ∈ Finset.range (k+1), q j) * I 0 := by
        rw [Finset.prod_range_succ]
        ac_rfl

theorem p4Q2PZ37AYN_rate_uniform (I : ℕ → ℝ≥0∞) (q : ℝ≥0∞)
    (h : ∀ k, I (k+1) ≤ q * I k) (k : ℕ) :
    I k ≤ q^k * I 0 := by
  have h' := p4Q2PZ37AYN_rate_product I (fun _ => q) h k
  simpa using h'

theorem p4Q2PZ37AYN_loss_telescoping (I : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.range k, (I j - I (j+1))) = I 0 - I k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem p4Q2PZ37AYN_zero_persists (I : ℕ → ℝ≥0∞) (hI : Antitone I)
    (a b : ℕ) (hab : a ≤ b) (ha : I a = 0) : I b = 0 := by
  apply le_antisymm
  · rw [← ha]
    exact hI hab
  · exact bot_le
end Quantitative

section Physical
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Edge" => PeriodicHypercubicEdge
local notation "Haar" => normalizedCompactHaar G
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AYI_haar_probability
variable {n : ℕ} [NeZero n]
variable {L R : ℕ → Type*}
  [∀ k : ℕ, MeasurableSpace (L k)] [∀ k : ℕ, MeasurableSpace (R k)]
local notation "Cfg" => (Edge n → G)
local notation "Joint" => p4Q2PZ37AYJ_joint
local notation "Marg" => p4Q2PZ37AYJ_marginal
local notation "MI" => p4Q2PZ37AYJ_mutual_information
local notation "CI" => p4Q2PZ37AYM_coarse_information
local notation "Chain" => p4Q2PZ37AYN_chain

def p4Q2PZ37AYN_information (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → L 0) (g : (E → G) → R 0)
    (u : ∀ k : ℕ, L k → L (k+1)) (v : ∀ k : ℕ, R k → R (k+1))
    (k : ℕ) : ℝ≥0∞ :=
  CI beta D E (Chain u k ∘ f) (Chain v k ∘ g)
local notation "Info" => p4Q2PZ37AYN_information

theorem p4Q2PZ37AYN_information_zero (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → L 0) (g : (E → G) → R 0)
    (u : ∀ k : ℕ, L k → L (k+1)) (v : ∀ k : ℕ, R k → R (k+1)) :
    Info beta D E f g u v 0 = CI beta D E f g := rfl

theorem p4Q2PZ37AYN_information_step (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → L 0) (g : (E → G) → R 0)
    (u : ∀ k : ℕ, L k → L (k+1)) (v : ∀ k : ℕ, R k → R (k+1))
    (hf : Measurable f) (hg : Measurable g)
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) (k : ℕ) :
    Info beta D E f g u v (k+1) ≤ Info beta D E f g u v k := by
  unfold p4Q2PZ37AYN_information
  rw [p4Q2PZ37AYN_chain_succ,p4Q2PZ37AYN_chain_succ]
  exact p4Q2PZ37AYM_coarse_comp_le beta D E (Chain u k ∘ f) (Chain v k ∘ g)
    (u k) (v k) ((p4Q2PZ37AYN_chain_measurable u hu k).comp hf)
    ((p4Q2PZ37AYN_chain_measurable v hv k).comp hg) (hu k) (hv k)

theorem p4Q2PZ37AYN_information_antitone (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → L 0) (g : (E → G) → R 0)
    (u : ∀ k : ℕ, L k → L (k+1)) (v : ∀ k : ℕ, R k → R (k+1))
    (hf : Measurable f) (hg : Measurable g)
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) :
    Antitone (Info beta D E f g u v) :=
  antitone_nat_of_succ_le (p4Q2PZ37AYN_information_step beta D E f g u v hf hg hu hv)

theorem p4Q2PZ37AYN_information_le (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → L 0) (g : (E → G) → R 0)
    (u : ∀ k : ℕ, L k → L (k+1)) (v : ∀ k : ℕ, R k → R (k+1))
    (hf : Measurable f) (hg : Measurable g)
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) (k : ℕ) :
    Info beta D E f g u v k ≤ MI beta D E :=
  p4Q2PZ37AYM_coarse_le beta D E (Chain u k ∘ f) (Chain v k ∘ g)
    ((p4Q2PZ37AYN_chain_measurable u hu k).comp hf)
    ((p4Q2PZ37AYN_chain_measurable v hv k).comp hg)

theorem p4Q2PZ37AYN_information_finite (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (U : Cfg)
    (f : (D → G) → L 0) (g : (E → G) → R 0)
    (u : ∀ k : ℕ, L k → L (k+1)) (v : ∀ k : ℕ, R k → R (k+1))
    (hf : Measurable f) (hg : Measurable g)
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) (k : ℕ) :
    Info beta D E f g u v k ≠ ⊤ :=
  ((p4Q2PZ37AYN_information_le beta D E f g u v hf hg hu hv k).trans_lt
    (lt_top_iff_ne_top.mpr (p4Q2PZ37AYJ_mutual_information_finite beta D E hDE U))).ne

theorem p4Q2PZ37AYN_information_exponential (beta eta alpha : ℝ)
    (ha : 0 < alpha) (he : 0 < eta)
    (hb : |beta| ≤ p4Q2PZ37AWX_threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (U : Cfg)
    (d : ℕ) (hsep : p4Q2PZ37AXT_separated D E d)
    (f : (D → G) → L 0) (g : (E → G) → R 0)
    (u : ∀ k : ℕ, L k → L (k+1)) (v : ∀ k : ℕ, R k → R (k+1))
    (hf : Measurable f) (hg : Measurable g)
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) (k : ℕ) :
    Info beta D E f g u v k ≤
      ENNReal.ofReal ((4*((p4Q2PZ37AXU_anchorFaces D).card : ℝ)*(alpha/21))^2 *
        Real.exp (4*((p4Q2PZ37AXU_anchorFaces D).card : ℝ)*(alpha/21)) *
        Real.exp (-2*eta*(d : ℝ))) :=
  (p4Q2PZ37AYN_information_le beta D E f g u v hf hg hu hv k).trans
    (p4Q2PZ37AYJ_mutual_information_exponential beta eta alpha ha he hb D E hDE U d hsep)

theorem p4Q2PZ37AYN_information_loss (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (U : Cfg)
    (f : (D → G) → L 0) (g : (E → G) → R 0)
    (u : ∀ k : ℕ, L k → L (k+1)) (v : ∀ k : ℕ, R k → R (k+1))
    (hf : Measurable f) (hg : Measurable g)
    (hu : ∀ k, Measurable (u k)) (hv : ∀ k, Measurable (v k)) (k : ℕ) :
    (∀ j, 0 ≤ (Info beta D E f g u v j).toReal -
      (Info beta D E f g u v (j+1)).toReal) ∧
    (∑ j ∈ Finset.range k, ((Info beta D E f g u v j).toReal -
      (Info beta D E f g u v (j+1)).toReal)) =
        (Info beta D E f g u v 0).toReal - (Info beta D E f g u v k).toReal := by
  have hfinit := p4Q2PZ37AYN_information_finite beta D E hDE U f g u v hf hg hu hv
  constructor
  · intro j
    exact sub_nonneg.mpr ((ENNReal.toReal_le_toReal (hfinit (j+1)) (hfinit j)).2
      (p4Q2PZ37AYN_information_step beta D E f g u v hf hg hu hv j))
  · exact p4Q2PZ37AYN_loss_telescoping (fun j => (Info beta D E f g u v j).toReal) k

theorem p4Q2PZ37AYN_information_rate (beta : ℝ) (D E : Finset (Edge n))
    (f : (D → G) → L 0) (g : (E → G) → R 0)
    (u : ∀ k : ℕ, L k → L (k+1)) (v : ∀ k : ℕ, R k → R (k+1))
    (q : ℕ → ℝ≥0∞)
    (hq : ∀ j, Info beta D E f g u v (j+1) ≤ q j * Info beta D E f g u v j)
    (k : ℕ) :
    Info beta D E f g u v k ≤
      (∏ j ∈ Finset.range k, q j) * Info beta D E f g u v 0 :=
  p4Q2PZ37AYN_rate_product (Info beta D E f g u v) q hq k

end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_chain_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_chain_succ
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_chain_measurable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_chain_law_succ
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_chain_kl_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_chain_kl_antitone
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_identity_no_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_rate_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_rate_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_loss_telescoping
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_zero_persists
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_information
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_information_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_information_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_information_antitone
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_information_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_information_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_information_exponential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_information_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AYN_information_rate
