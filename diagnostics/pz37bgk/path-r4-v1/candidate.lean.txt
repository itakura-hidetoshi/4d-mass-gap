import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonOddReflectionBoundsV5_PZ37BGJ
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
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ComplexOrder Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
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

local notation "Site" => IntegerHypercubicVertex
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Ix" => (Fin 3 × Bool)
local notation "Pot" => (fun (v : Ix → G) (y : G) => ∑ i : Ix, chi (y * v i))

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Proj" => (fun (v : Ix → G) (g : G) => ∑ i : Ix, chi (g⁻¹ * v i))
local notation "Wt" => (fun (v : Ix → G) (b : ℝ) (y : G) => Real.exp (b * Pot v y))
local notation "Part" => (fun (v : Ix → G) (b : ℝ) => ∫ y : G, Wt v b y ∂DH)
local notation "Resp" => (fun (v : Ix → G) (g : G) (b : ℝ) =>
  (∫ y : G, chi (y*g) * Wt v b y ∂DH) / Part v b)
local notation "Term" => (fun (v : Ix → G) (g : G) (b : ℝ) (n : ℕ) =>
  (∫ y : G, chi (y*g) * ((b * Pot v y)^n / (Nat.factorial n : ℝ)) ∂DH) / Part v b)
local notation "Low" => (fun (v : Ix → G) (g : G) (b : ℝ) (N : ℕ) =>
  ∑ n ∈ Finset.filter (fun n => ¬ Even n) (Finset.range N), Term v g b n)

local notation "Num" => (fun (v : Ix → G) (g : G) (b : ℝ) =>
  ∫ y : G, chi (y*g) * Wt v b y ∂DH)

theorem p4Q2PZ37BGK_norm (x : G) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2 = 2 - 2 * chi x ∧
      ∃ u : G, (1 : Mat) - (x : Mat) = (r : ℂ) • (u : Mat) := by
  let X : Mat := x
  let Y : Mat := ((x⁻¹ : G) : Mat)
  have det : X.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp x.property).2
  have hi : X * Y = 1 := congrArg (fun t : G => (t : Mat)) (mul_inv_cancel x)
  have poly : X * X + 1 = X.trace • X := by
    rw [Matrix.det_fin_two] at det
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination -det
  have h : X + Y = X.trace • (1 : Mat) := by
    have e := congrArg (fun t : Mat => t * Y) poly
    simpa only [add_mul,mul_assoc,hi,mul_one,one_mul,smul_mul_assoc] using e
  let D : Mat := 1-X
  let r := Real.sqrt (2 - 2 * chi x)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 2 - 2 * chi x := Real.sq_sqrt (by
    linarith only [(abs_le.mp (p4Q2PZ37AWJ_char_abs x)).2])
  have tr : X.trace = 2 * (chi x : ℂ) := (p4Q2PZ37BDJ_char 0).2.2.2.2.1 x
  have cr : (r : ℂ)^2 = 2 - X.trace := by
    rw [tr,← Complex.ofReal_pow,hr2]
    push_cast
    ring
  have hd : D.det = (r : ℂ)^2 := by
    rw [cr]
    unfold D
    rw [Matrix.det_fin_two] at det ⊢
    simp [Matrix.trace,Fin.sum_univ_two]
    linear_combination det
  have hu : star D * D = (r : ℂ)^2 • (1 : Mat) := by
    have hy : star X = Y := rfl
    have hix : Y * X = 1 := congrArg (fun t : G => (t : Mat)) (inv_mul_cancel x)
    unfold D
    rw [star_sub,star_one,hy,sub_mul,one_mul,mul_sub,mul_one,hix,cr,sub_smul,
      ← h,show (2 : ℂ) • (1 : Mat) = 1+1 by rw [two_smul]]
    abel
  refine ⟨r,hr,hr2,?_⟩
  change ∃ u : G, D = (r : ℂ) • (u : Mat)
  by_cases he : r = 0
  · have ez : star D * D = 0 := by simpa [he] using hu
    have dz : D = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (show Matrix.trace (star D * D) = 0 by rw [ez,Matrix.trace_zero])
    exact ⟨1,by rw [dz,he,Complex.ofReal_zero,zero_smul]⟩
  have nz : (r : ℂ) ≠ 0 := by exact_mod_cast he
  let U : Mat := (r : ℂ)⁻¹ • D
  have mem : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · apply Matrix.mem_unitaryGroup_iff'.mpr
      unfold U
      have sr : star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by rw [← Complex.ofReal_inv,Complex.star_def,Complex.conj_ofReal]
      rw [star_smul,sr,smul_mul_assoc,mul_smul_comm,hu]
      simp only [smul_smul]
      rw [show (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * (r : ℂ)^2) = 1 by field_simp,one_smul]
    · unfold U
      rw [Matrix.det_smul,Fintype.card_fin,hd,← mul_pow,inv_mul_cancel₀ nz,one_pow]
  refine ⟨⟨U,mem⟩,?_⟩
  change D = (r : ℂ) • ((r : ℂ)⁻¹ • D)
  rw [smul_smul,mul_inv_cancel₀ nz,one_smul]

theorem p4Q2PZ37BGK_direction (g h : G) :
    ∃ (r : ℝ) (u : G), 0 ≤ r ∧ r^2 = 2 - 2*chi (g⁻¹*h) ∧
      ∀ y : G, chi (y*g) - chi (y*h) = r * chi (y*u) := by
  obtain ⟨r,hr,hr2,k,hk⟩ := p4Q2PZ37BGK_norm (g⁻¹*h)
  refine ⟨r,g*k,hr,hr2,fun y => ?_⟩
  have eq := congrArg (fun t : Mat => Matrix.trace (((y*g : G) : Mat)*t)) hk
  simp only [mul_sub,mul_one,Matrix.trace_sub,mul_smul_comm,Matrix.trace_smul,smul_eq_mul] at eq
  change Matrix.trace ((y*g : G) : Mat) - Matrix.trace ((y*g*(g⁻¹*h) : G) : Mat) =
    (r : ℂ) * Matrix.trace ((y*g*k : G) : Mat) at eq
  rw [show y*g*(g⁻¹*h) = y*h by group,mul_assoc y g k] at eq
  simp_rw [(p4Q2PZ37BDJ_char 0).2.2.2.2.1] at eq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,Complex.ofReal_mul]
  linear_combination (norm := ring) eq / 2

theorem p4Q2PZ37BGK_same (v : Ix → G) (g h : G) (b : ℝ) :
    |Resp v g b - Resp v h b| ≤ 2 * |b * (Proj v g - Proj v h)| := by
  obtain ⟨r,u,hr,_,hu⟩ := p4Q2PZ37BGK_direction g h
  have proj : Proj v g - Proj v h = r * Proj v u := by
    change (∑ i, chi (g⁻¹*v i)) - (∑ i, chi (h⁻¹*v i)) = r * ∑ i, chi (u⁻¹*v i)
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e (k : G) : chi (k⁻¹*v i) = chi ((v i)⁻¹*k) := by
      rw [← p4Q2PZ37BGH_inv (k⁻¹*v i),mul_inv_rev,inv_inv]
    rw [e g,e h,e u,hu]
  have hi (k : G) : Integrable (fun y : G => chi (y*k) * Wt v b y) DH :=
    ((p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)).mul
      (continuous_const.mul (p4Q2PZ37BGI_six v).1).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have resp : Resp v g b - Resp v h b = r * Resp v u b := by
    change Num v g b / Part v b - Num v h b / Part v b = r * (Num v u b / Part v b)
    rw [← sub_div,← mul_div_assoc]
    congr 1
    change (∫ y : G, chi (y*g) * Wt v b y ∂DH) -
      (∫ y : G, chi (y*h) * Wt v b y ∂DH) = r * ∫ y : G, chi (y*u) * Wt v b y ∂DH
    rw [← integral_sub (hi g) (hi h),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [← sub_mul,hu,mul_assoc]
  rw [resp,proj,mul_left_comm b r,abs_mul,abs_mul r,abs_of_nonneg hr,mul_left_comm 2 r]
  exact mul_le_mul_of_nonneg_left (p4Q2PZ37BGJ_control v u b) hr

theorem p4Q2PZ37BGK_mass (v : Ix → G) (g : G) (b : ℝ) :
    1 ≤ Part v b ∧ |Num v g b| ≤ Part v b := by
  obtain ⟨hc,hb,hz⟩ := p4Q2PZ37BGI_six v
  refine ⟨(p4Q2PZ37BGI_normalizer _ _ b hc hb hz).2.2,?_⟩
  have ca : Continuous (Wt v b) := (continuous_const.mul hc).rexp
  have cf : Continuous (fun y : G => chi (y*g) * Wt v b y) :=
    (p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)).mul ca
  have hi (f : G → ℝ) (h : Continuous f) : Integrable f DH :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine abs_integral_le_integral_abs.trans (integral_mono (hi _ cf).abs (hi _ ca) ?_)
  intro y
  change |chi (y*g) * Wt v b y| ≤ Wt v b y
  have hp : 0 < Wt v b y := Real.exp_pos _
  rw [abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right (p4Q2PZ37AWJ_char_abs _) hp.le).trans_eq (one_mul _)

theorem p4Q2PZ37BGK_weight (v w : Ix → G) (b d : ℝ) (hd : 0 ≤ d)
    (diff : ∀ y : G, |b * (Pot v y - Pot w y)| ≤ d)
    (X : G → ℝ) (hc : Continuous X) (hx : ∀ y, |X y| ≤ 1) :
    |(∫ y, X y * Wt v b y ∂DH) - (∫ y, X y * Wt w b y ∂DH)| ≤
      d*(Part v b + Part w b) := by
  have ca (u : Ix → G) : Continuous (Wt u b) :=
    (continuous_const.mul (p4Q2PZ37BGI_six u).1).rexp
  have hi (u : Ix → G) : Integrable (Wt u b) DH :=
    (ca u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf (u : Ix → G) : Integrable (fun y => X y * Wt u b y) DH :=
    (hc.mul (ca u)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h (y : G) : |X y * Wt v b y - X y * Wt w b y| ≤ d*(Wt v b y + Wt w b y) := by
    rw [← mul_sub]
    have eq : 2*(d/2) = d := by ring
    have e := p4Q2PZ37BGJ_point (b*Pot v y) (b*Pot w y) (X y) (d/2)
      (hx y) (by positivity) (by rw [eq,← mul_sub]; exact diff y)
    rw [eq] at e
    exact e
  rw [← integral_sub (hf v) (hf w)]
  change _ ≤ d*((∫ y, Wt v b y ∂DH) + ∫ y, Wt w b y ∂DH)
  rw [← integral_add (hi v) (hi w),← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono ((hf v).sub (hf w)).abs
    (((hi v).add (hi w)).const_mul d) h)

theorem p4Q2PZ37BGK_ratio (x y z w d : ℝ) (hz : 0 < z) (hw : 0 < w)
    (hx : |x| ≤ z) (hy : |y| ≤ w)
    (hn : |x-y| ≤ d*(z+w)) (hm : |z-w| ≤ d*(z+w)) :
    |x/z-y/w| ≤ 4*d := by
  have x1 : |x/z| ≤ 1 := by rw [abs_div,abs_of_pos hz,div_le_iff₀ hz,one_mul]; exact hx
  have y1 : |y/w| ≤ 1 := by rw [abs_div,abs_of_pos hw,div_le_iff₀ hw,one_mul]; exact hy
  have q : (x/z-y/w)*(z+w) = 2*(x-y) - (x/z+y/w)*(z-w) := by
    field_simp
    ring
  have s : |x/z+y/w| ≤ 2 := (abs_add_le _ _).trans (by linarith only [x1,y1])
  apply le_of_mul_le_mul_right _ (add_pos hz hw)
  rw [show |x/z-y/w| *(z+w) = |(x/z-y/w)*(z+w)| by rw [abs_mul,abs_of_pos (add_pos hz hw)],q]
  refine (abs_sub_le _ 0 _).trans ?_
  rw [sub_zero,zero_sub,abs_neg]
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul s hm (abs_nonneg _) (by norm_num))).trans_eq (by ring)

theorem p4Q2PZ37BGK_change (v w : Ix → G) (g : G) (b d : ℝ) (hd : 0 ≤ d)
    (diff : ∀ y : G, |b * (Pot v y - Pot w y)| ≤ d) :
    |Part v b - Part w b| ≤ d*(Part v b + Part w b) ∧
      |Resp v g b - Resp w g b| ≤ 4*d := by
  have den : |Part v b - Part w b| ≤ d*(Part v b + Part w b) := by
    simpa only [one_mul] using p4Q2PZ37BGK_weight v w b d hd diff
      (fun _ => 1) continuous_const (fun _ => by norm_num)
  obtain ⟨hv,hx⟩ := p4Q2PZ37BGK_mass v g b
  obtain ⟨hw,hy⟩ := p4Q2PZ37BGK_mass w g b
  exact ⟨den,p4Q2PZ37BGK_ratio _ _ _ _ d (zero_lt_one.trans_le hv)
    (zero_lt_one.trans_le hw) hx hy (p4Q2PZ37BGK_weight v w b d hd diff
      (fun y => chi (y*g)) (p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const))
      (fun y => p4Q2PZ37AWJ_char_abs _)) den⟩

theorem p4Q2PZ37BGK_joint (v w : Ix → G) (g h : G) (b d : ℝ) (hd : 0 ≤ d)
    (diff : ∀ y : G, |b * (Pot v y - Pot w y)| ≤ d) :
    |Resp v g b - Resp w h b| ≤ 2 * |b * (Proj v g - Proj v h)| + 4*d := by
  exact (abs_sub_le _ (Resp v h b) _).trans
    (add_le_add (p4Q2PZ37BGK_same v g h b) (p4Q2PZ37BGK_change v w h b d hd diff).2)

theorem p4Q2PZ37BGK_uniform (b a D : ℝ) (ha : 0 < a) (hd : 0 < D) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (v : Ix → G) (g : G), |Resp v g b - Low v g b N| ≤ a*D := by
  obtain ⟨N,hN,cut,budget⟩ := p4Q2PZ37BGI_cut 1 |b| a D ha hd zero_le_one (abs_nonneg _)
  refine ⟨N,hN,fun v g => ?_⟩
  obtain ⟨hc,hb,hz⟩ := p4Q2PZ37BGI_six v
  have hp : 1 ≤ Part v b := (p4Q2PZ37BGI_normalizer _ _ b hc hb hz).2.2
  have term (n : ℕ) (_hn : n ≥ 2) :
      |Term v g b n| ≤ 1*((6*|b|)^n / (n.factorial : ℝ)) := by
    have e := norm_integral_le_of_norm_le_const (μ := DH)
      (f := fun y => chi (y*g) * ((b*Pot v y)^n / (n.factorial : ℝ)))
      (Eventually.of_forall (p4Q2PZ37BGJ_majorant v g b n))
    simp only [Real.norm_eq_abs,probReal_univ,mul_one] at e
    change |(∫ y, chi (y*g) * ((b*Pot v y)^n / (n.factorial : ℝ)) ∂DH) / Part v b| ≤ _
    rw [abs_div,abs_of_pos (zero_lt_one.trans_le hp),one_mul]
    exact (div_le_self (abs_nonneg _) hp).trans e
  let f := Term v g b
  have parity : ∀ n, Even n → f n = 0 := p4Q2PZ37BGJ_even v g b
  have hs0 : HasSum f (Resp v g b) := p4Q2PZ37BGJ_series v g b
  obtain ⟨hs,ht⟩ := p4Q2PZ37BGH_remainder f 1 |b| a D N zero_le_one (abs_nonneg _) cut
    (fun n hn => term n (hN.trans hn)) budget
  have hs' : Summable (fun k => f (k+N)) := by simpa only [Nat.add_comm N] using hs
  have hf : Summable f := (summable_nat_add_iff N).mp hs'
  have e : (∑ n ∈ (Finset.range N).filter (fun n => ¬ Even n), f n) =
      ∑ n ∈ Finset.range N, f n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn h
    exact parity n (by by_contra he; exact h (Finset.mem_filter.mpr ⟨hn,he⟩))
  change |Resp v g b - ∑ n ∈ (Finset.range N).filter (fun n => ¬ Even n), f n| ≤ a*D
  rw [← hs0.tsum_eq]
  rw [e,← hf.sum_add_tsum_nat_add N,add_sub_cancel_left]
  simpa only [Nat.add_comm N] using ht

theorem p4Q2PZ37BGK_low (b a D : ℝ) (ha : 0 < a) (hd : 0 < D) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (v w : Ix → G) (g h : G) (C E : ℝ), 0 ≤ E →
      |b * (Proj v g - Proj v h)| ≤ a*C →
      (∀ y : G, |b * (Pot v y - Pot w y)| ≤ a*E) →
      |Low v g b N - Low w h b N| ≤ a*(2*C + 4*E + D) := by
  obtain ⟨N,hN,ht⟩ := p4Q2PZ37BGK_uniform b a (D/2) ha (by positivity)
  refine ⟨N,hN,?_⟩
  intro v w g h C E he hp hv
  have r := p4Q2PZ37BGK_joint v w g h b (a*E) (by positivity) hv
  have aux (x y z t : ℝ) (h1 : |x-y| ≤ a*(D/2)) (h2 : |z-t| ≤ a*(D/2))
      (h3 : |x-z| ≤ 2*(a*C) + 4*(a*E)) : |y-t| ≤ a*(2*C + 4*E + D) := by
    rw [abs_sub_comm] at h1
    exact (abs_sub_le y x t).trans ((add_le_add h1
      ((abs_sub_le x z t).trans (add_le_add h3 h2))).trans_eq (by ring))
  exact aux _ _ _ _ (ht v g) (ht w h) (r.trans
    (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num)) le_rfl))

theorem p4Q2PZ37BGK_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, |F l| ≤ C * Real.exp (-((2*m)*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (β : ℝ)
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (v w : Ix → G) (g h : G) (δ : ℝ), 0 ≤ δ ∧
        (∑ k ∈ s, if b k = l then F k else 0) = Resp v g β - Resp w h β ∧
        (∀ y : G, |β * (Pot v y - Pot w y)| ≤ δ) ∧
        2 * |β * (Proj v g - Proj v h)| + 4*δ ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (stay : ∀ k ∈ s, b k ∈ s) (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    a^3 * |∑ k ∈ s, F k| ≤ a*C*(A+2/m)^3 := by
  rw [p4Q2PZ37BGF_balance s F b stay]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ a^3)).trans ?_
  rw [Finset.mul_sum]
  refine p4Q2PZ37BGC_row s a A m ha haA hm i _ (a*C) (mul_nonneg ha.le hC) ?_
  intro l hl
  have h : |∑ k ∈ s, if b k = l then F k else 0| ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) := by
    rcases le_or_gt (Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) a with h | h
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((far l hl h l hl).2 rfl)]
        exact p4Q2PZ37BGF_tail _ C m a _ hC (mix l hl) h
      · intro k hk ne
        exact if_neg (fun e => ne ((far l hl h k hk).1 e))
    · obtain ⟨v,w,g,u,δ,hδ,e,hd,hp⟩ := near l hl h
      rw [e]
      exact (p4Q2PZ37BGK_joint v w g u β δ hδ hd).trans hp
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^3)).trans_eq (by ring)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_direction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_same
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_change
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_low
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGK_row
