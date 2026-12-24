import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResponseSharedLinkCutoffV5_PZ37BGI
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

theorem p4Q2PZ37BGJ_trace (x a : G) :
    chi (x*a) + chi (x⁻¹*a) = 2 * chi x * chi a := by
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
  have ht := congrArg (fun t : Mat => Matrix.trace (t * (a : Mat))) h
  simp only [add_mul,Matrix.trace_add,smul_mul_assoc,one_mul,Matrix.trace_smul,smul_eq_mul] at ht
  change Matrix.trace ((x*a : G) : Mat) + Matrix.trace ((x⁻¹*a : G) : Mat) =
    Matrix.trace (x : Mat) * Matrix.trace (a : Mat) at ht
  simp_rw [(p4Q2PZ37BDJ_char 0).2.2.2.2.1] at ht
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination (norm := ring) ht / 2

theorem p4Q2PZ37BGJ_reflection (v : Ix → G) (g : G) :
    ∃ T : G → G, MeasurePreserving T DH DH ∧
      ∀ y, chi (T y*g) = -chi (y*g) ∧
        Pot v y - Pot v (T y) = 2 * chi (y*g) * Proj v g := by
  obtain ⟨z,hz⟩ := p4Q2PZ37BGG_odd
  let T := fun y : G => z*(y*g)⁻¹*g⁻¹
  have hr : MeasurePreserving (fun y : G => y*g) DH DH := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 g
  have hp : MeasurePreserving T DH DH :=
    (normalizedCompactHaar_measurePreserving_mul_left_right G z g⁻¹).comp
      ((normalizedCompactHaar_measurePreserving_inv G).comp hr)
  refine ⟨T,hp,fun y => ⟨?_,?_⟩⟩
  · rw [show T y*g = z*(y*g)⁻¹ by unfold T; group,hz,p4Q2PZ37BGH_inv]
  · change (∑ i, chi (y*v i)) - (∑ i, chi (T y*v i)) = 2 * chi (y*g) * ∑ i, chi (g⁻¹*v i)
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show T y*v i = z*((y*g)⁻¹*(g⁻¹*v i)) by unfold T; group,hz,sub_neg_eq_add]
    have h := p4Q2PZ37BGJ_trace (y*g) (g⁻¹*v i)
    rwa [show y*g*(g⁻¹*v i) = y*v i by group] at h

theorem p4Q2PZ37BGJ_exp (x y : ℝ) (h : y ≤ x) :
    Real.exp x - Real.exp y ≤ (x-y)*Real.exp x := by
  rcases h.eq_or_lt with h|_h
  · rw [h,sub_self,sub_self,zero_mul]
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,sub_add_cancel] at e
  linarith

theorem p4Q2PZ37BGJ_point (x y u d : ℝ) (hu : |u| ≤ 1)
    (hd : 0 ≤ d) (hdiff : |x-y| ≤ 2*d) :
    |u * (Real.exp x - Real.exp y)| ≤ 2*d*(Real.exp x + Real.exp y) := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_
  rw [one_mul]
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact (p4Q2PZ37BGJ_exp x y h).trans (mul_le_mul (abs_le.mp hdiff).2
      (le_add_of_nonneg_right (Real.exp_pos y).le) (Real.exp_pos x).le (by positivity))
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    rw [abs_sub_comm] at hdiff
    exact (p4Q2PZ37BGJ_exp y x h).trans (mul_le_mul (abs_le.mp hdiff).2
      (le_add_of_nonneg_left (Real.exp_pos x).le) (Real.exp_pos y).le (by positivity))

theorem p4Q2PZ37BGJ_control (v : Ix → G) (g : G) (b : ℝ) :
    |Resp v g b| ≤ 2 * |b * Proj v g| := by
  obtain ⟨T,hT,ht⟩ := p4Q2PZ37BGJ_reflection v g
  let A := Wt v b
  let F := fun y : G => chi (y*g) * A y
  let d := |b * Proj v g|
  have hd : 0 ≤ d := abs_nonneg _
  obtain ⟨hc,hb,hz⟩ := p4Q2PZ37BGI_six v
  have hp : 0 < Part v b := lt_of_lt_of_le zero_lt_one
    (p4Q2PZ37BGI_normalizer _ _ b hc hb hz).2.2
  have ca : Continuous A := (continuous_const.mul hc).rexp
  have cf : Continuous F := (p4Q2PZ37AWJ_char_cont.comp
    (continuous_id.mul continuous_const)).mul ca
  have hi (f : G → ℝ) (h : Continuous f) : Integrable f DH :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (f : G → ℝ) (h : Continuous f) : (∫ y, f (T y) ∂DH) = ∫ y, f y ∂DH := by
    have e := integral_map_of_stronglyMeasurable (μ := DH) hT.measurable h.stronglyMeasurable
    rw [hT.map_eq] at e
    exact e.symm
  have bound (y : G) : |F y + F (T y)| ≤ 2*d*(A y + A (T y)) := by
    have diff : |b*Pot v y - b*Pot v (T y)| ≤ 2*d := by
      rw [← mul_sub,(ht y).2,show b*(2*chi (y*g)*Proj v g) =
        2*(b*Proj v g)*chi (y*g) by ring,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (mul_le_mul_of_nonneg_left (p4Q2PZ37AWJ_char_abs _) (by positivity)).trans_eq (mul_one _)
    unfold F
    rw [(ht y).1,neg_mul,← sub_eq_add_neg,← mul_sub]
    exact p4Q2PZ37BGJ_point _ _ _ d (p4Q2PZ37AWJ_char_abs _) hd diff
  have ia := hi A ca
  have iF := hi F cf
  have ia' : Integrable (fun y => A (T y)) DH := hT.integrable_comp_of_integrable ia
  have iF' : Integrable (fun y => F (T y)) DH := hT.integrable_comp_of_integrable iF
  have h : |∫ y, F y + F (T y) ∂DH| ≤ ∫ y, 2*d*(A y + A (T y)) ∂DH :=
    (abs_integral_le_integral_abs).trans (integral_mono (iF.add iF').abs
      ((ia.add ia').const_mul (2*d)) bound)
  rw [integral_add iF iF',integral_const_mul,integral_add ia ia',eq F cf,eq A ca,
      ← two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  change |(∫ y, F y ∂DH) / Part v b| ≤ 2*d
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  change |∫ y, F y ∂DH| ≤ 2*d*(∫ y, A y ∂DH)
  linarith only [h]

theorem p4Q2PZ37BGJ_majorant (v : Ix → G) (g : G) (b : ℝ) (n : ℕ) (y : G) :
    ‖chi (y*g) * ((b*Pot v y)^n / (n.factorial : ℝ))‖ ≤
      (6*|b|)^n / (n.factorial : ℝ) := by
  have h : |b*Pot v y| ≤ 6*|b| := by
    rw [abs_mul,mul_comm 6]
    exact mul_le_mul_of_nonneg_left ((p4Q2PZ37BGI_six v).2.1 y) (abs_nonneg _)
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
  exact (mul_le_mul (p4Q2PZ37AWJ_char_abs _) (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) h n) (by positivity)) (by positivity) zero_le_one).trans_eq (one_mul _)

theorem p4Q2PZ37BGJ_series (v : Ix → G) (g : G) (b : ℝ) :
    HasSum (Term v g b) (Resp v g b) := by
  let F := fun (n : ℕ) (y : G) => chi (y*g) * ((b*Pot v y)^n / (n.factorial : ℝ))
  have hc (n : ℕ) : Continuous (F n) :=
    (p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)).mul
      (((continuous_const.mul (p4Q2PZ37BGI_six v).1).pow n).div_const _)
  have lim (y : G) : HasSum (fun n => F n y) (chi (y*g) * Wt v b y) := by
    have e := NormedSpace.expSeries_div_hasSum_exp (b*Pot v y)
    rw [← Real.exp_eq_exp_ℝ] at e
    exact e.mul_left _
  have h := hasSum_integral_of_dominated_convergence (μ := DH) (F := F)
    (f := fun y => chi (y*g) * Wt v b y)
    (fun n _ => (6*|b|)^n / (n.factorial : ℝ))
    (fun n => (hc n).aestronglyMeasurable)
    (fun n => Eventually.of_forall (p4Q2PZ37BGJ_majorant v g b n))
    (Eventually.of_forall fun _ => NormedSpace.expSeries_div_summable (6*|b|))
    (integrable_const _) (Eventually.of_forall lim)
  exact h.div_const (Part v b)

theorem p4Q2PZ37BGJ_even (v : Ix → G) (g : G) (b : ℝ) (n : ℕ) (hn : Even n) :
    Term v g b n = 0 := by
  obtain ⟨z,hz⟩ := p4Q2PZ37BGG_odd
  have hp : MeasurePreserving (fun y : G => z*y) DH DH := by
    simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G z 1
  have h (y : G) : Pot v (z*y) = -Pot v y := by
    change (∑ i, chi (z*y*v i)) = -(∑ i, chi (y*v i))
    simp only [mul_assoc z y,hz,Finset.sum_neg_distrib]
  let F := fun y : G => chi (y*g) * ((b*Pot v y)^n / (n.factorial : ℝ))
  have hc : Continuous F :=
    (p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)).mul
      (((continuous_const.mul (p4Q2PZ37BGI_six v).1).pow n).div_const _)
  change (∫ y, F y ∂DH) / Part v b = 0
  rw [p4Q2PZ37BGG_anti DH _ hp F hc.stronglyMeasurable (by
    intro y
    unfold F
    rw [h,mul_neg,hn.neg_pow,mul_assoc z y,hz,neg_mul]),zero_div]

theorem p4Q2PZ37BGJ_cut (v : Ix → G) (g : G) (b a D : ℝ)
    (ha : 0 < a) (hd : 0 < D) :
    ∃ N : ℕ, 2 ≤ N ∧ |Resp v g b - Low v g b N| ≤ a*D := by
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
  obtain ⟨N,hN,_,e⟩ := p4Q2PZ37BGI_split (Term v g b) 1 |b| a D ha hd
    zero_le_one (abs_nonneg _) term (p4Q2PZ37BGJ_even v g b)
  rw [(p4Q2PZ37BGJ_series v g b).tsum_eq] at e
  exact ⟨N,hN,e⟩

theorem p4Q2PZ37BGJ_low (v : Ix → G) (g : G) (b a C D : ℝ)
    (ha : 0 < a) (hd : 0 < D) (projection : |b * Proj v g| ≤ a*C) :
    ∃ N : ℕ, 2 ≤ N ∧ |Resp v g b - Low v g b N| ≤ a*D ∧
      |Low v g b N| ≤ a*(2*C+D) := by
  obtain ⟨N,hN,h⟩ := p4Q2PZ37BGJ_cut v g b a D ha hd
  refine ⟨N,hN,h,?_⟩
  rw [abs_sub_comm] at h
  linarith only [p4Q2PZ37BGJ_control v g b,projection,
    (abs_sub_abs_le_abs_sub _ _).trans h]

theorem p4Q2PZ37BGJ_scalar (x t : ℝ) (hx : |x| ≤ 1) (ht : 128 ≤ t) :
    x^2 + 2*x - 5/32 ≤ (x-1/32)*Real.exp (t*(x-1/32)) := by
  have h := abs_le.mp hx
  by_cases e : x ≤ 1/32
  · have a := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ t by linarith) (sub_nonpos.mpr e))
    have q := mul_le_mul_of_nonpos_left a (sub_nonpos.mpr e)
    nlinarith [mul_nonneg (show 0 ≤ x+1 by linarith) (sub_nonneg.mpr e)]
  · have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t*(x-1/32)))
      (show 0 ≤ x-1/32 by linarith)
    have q := mul_le_mul_of_nonneg_right ht (sq_nonneg (x-1/32))
    nlinarith [sq_nonneg (x-9/254)]

theorem p4Q2PZ37BGJ_aligned (g : G) (b : ℝ) (hb : 128 ≤ 6*b) :
    1/32 ≤ Resp (fun _ => g) g b := by
  let X := fun y : G => chi (y*g)
  let v : Ix → G := fun _ => g
  let A := Wt v b
  let L := Real.exp (-(6*b)*(1/32))
  have c : Continuous X := p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  obtain ⟨hc,hv,hz⟩ := p4Q2PZ37BGI_six v
  have ca : Continuous A := (continuous_const.mul hc).rexp
  have hp : 0 < Part v b := zero_lt_one.trans_le
    (p4Q2PZ37BGI_normalizer _ _ b hc hv hz).2.2
  have h (y : G) : X y ^ 2 + 2 * X y - 5/32 ≤
      L * (X y * A y - (1/32)*A y) := by
    have he : Pot v y = 6 * X y := by
      change (∑ _i : Ix, X y) = 6 * X y
      norm_num [Fintype.card_prod]
    have hA : A y = Real.exp (b*(6*X y)) := by
      change Real.exp (b*Pot v y) = _
      rw [he]
    rw [hA,← sub_mul,mul_left_comm,show L = Real.exp (-(6*b)*(1/32)) from rfl,
      ← Real.exp_add,show -(6*b)*(1/32)+b*(6*X y) = 6*b*(X y-1/32) by ring]
    exact p4Q2PZ37BGJ_scalar _ _ (p4Q2PZ37AWJ_char_abs _) hb
  have hi (f : G → ℝ) (hf : Continuous f) : Integrable f DH :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ix := hi X c
  have ia := hi A ca
  have ixa := hi (fun y => X y * A y) (c.mul ca)
  have ix2 := hi (fun y => X y ^ 2) (c.pow 2)
  have h0 : (∫ y, X y ∂DH) = 0 := by simpa only [X,mul_one] using p4Q2PZ37BGG_haar g 1
  have h2 : (∫ y, X y ^ 2 ∂DH) = 1/4 := p4Q2PZ37BGH_diagonal g
  have e : (∫ y, X y ^ 2 + 2 * X y - 5/32 ∂DH) ≤
      ∫ y, L * (X y * A y - (1/32)*A y) ∂DH :=
    integral_mono ((ix2.add (ix.const_mul 2)).sub (integrable_const _))
      ((ixa.sub (ia.const_mul (1/32))).const_mul L) h
  have isq : Integrable (fun y => X y ^ 2 + 2*X y) DH := ix2.add (ix.const_mul 2)
  have it : Integrable (fun y => 2*X y) DH := ix.const_mul 2
  have iz : Integrable (fun y => (1/32)*A y) DH := ia.const_mul (1/32)
  rw [integral_sub isq (integrable_const _),
    integral_add ix2 it,integral_const_mul,h0,h2,integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_sub ixa iz,
    integral_const_mul] at e
  change 1/32 ≤ (∫ y, X y * A y ∂DH) / Part v b
  rw [le_div_iff₀ hp]
  change 1/32 * (∫ y, A y ∂DH) ≤ _
  by_contra! hn
  have q := mul_neg_of_pos_of_neg (show 0 < L from Real.exp_pos _) (sub_neg.mpr hn)
  linarith only [q,e]

theorem p4Q2PZ37BGJ_obstruction (g : G) (b a C D : ℝ) (hb : 128 ≤ 6*b)
    (small : a*(C+D) < 1/32) (N : ℕ)
    (tail : |Resp (fun _ => g) g b - Low (fun _ => g) g b N| ≤ a*D) :
    a*C < |Low (fun _ => g) g b N| := by
  have hpartial : Resp (fun _ => g) g b ≤ Low (fun _ => g) g b N + a*D :=
    sub_le_iff_le_add'.mp (abs_le.mp tail).2
  rw [mul_add] at small
  have h : a*C + a*D < Low (fun _ => g) g b N + a*D :=
    small.trans_le ((p4Q2PZ37BGJ_aligned g b hb).trans hpartial)
  have hl : a*C < Low (fun _ => g) g b N := lt_of_not_ge fun hn => (not_lt_of_ge (add_le_add hn le_rfl)) h
  exact hl.trans_le (le_abs_self _)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_reflection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_point
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_control
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_majorant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_low
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_scalar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_aligned
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGJ_obstruction
