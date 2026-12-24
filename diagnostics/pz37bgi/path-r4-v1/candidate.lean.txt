import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralHaarSecondMomentFactorialTailV5_PZ37BGH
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

theorem p4Q2PZ37BGI_shared (k v g : G) :
    (k*v)⁻¹*(k*g) = v⁻¹*g ∧ chi ((v*k)⁻¹*(g*k)) = chi (v⁻¹*g) := by
  constructor
  · group
  · rw [show (v*k)⁻¹*(g*k) = k⁻¹*(v⁻¹*g)*k by group]
    exact (p4Q2PZ37BDJ_char 0).2.2.2.1 k _

theorem p4Q2PZ37BGI_adjacent (x : Site) (U : IntegerHypercubicEdge → G) (v g : G) :
    let p : IntegerHypercubicPlaquette := (x, ⟨(1,2), by decide⟩)
    let q : IntegerHypercubicPlaquette := (x + integerHypercubicUnit 2, ⟨(1,2), by decide⟩)
    (∫ y : G, chi (y*(U (IR p 2)*g)) * chi (y*(U (IR q 0)*v)) ∂DH) =
      chi (v⁻¹*g)/4 := by
  intro p q
  have h : IR p 2 = IR q 0 := (p4Q2PZ37BGG_pair x).1
  rw [p4Q2PZ37BGH_mixed,h,(p4Q2PZ37BGI_shared _ _ _).1]

theorem p4Q2PZ37BGI_coordinates (b d : G) :
    |chi b - chi d| ≤ Real.sqrt (∑ k : Fin 4,
      (chi ((Quat k)⁻¹*b) - chi ((Quat k)⁻¹*d))^2) := by
  let u := fun k : Fin 4 => chi (Quat k)
  let t := fun k : Fin 4 => chi ((Quat k)⁻¹*b) - chi ((Quat k)⁻¹*d)
  have one : chi (1 : G) = 1 := by
    rw [(p4Q2PZ37BCO_character 1 1).1]
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    norm_num
  have hu : ∑ k, u k ^ 2 = 1 := by
    have h := p4Q2PZ37BGH_orbit 1 1
    simpa only [mul_one,p4Q2PZ37BGH_inv,one,u,pow_two] using h
  have ht : (∑ k, u k * t k) = chi b - chi d := by
    simp only [u,t,mul_sub,Finset.sum_sub_distrib]
    simpa only [mul_one] using congrArg₂ (· - ·) (p4Q2PZ37BGH_orbit b 1) (p4Q2PZ37BGH_orbit d 1)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u t
  rw [hu,one_mul,ht] at h
  exact Real.abs_le_sqrt h

theorem p4Q2PZ37BGI_linear (g h v w : G) (c d β a L : ℝ)
    (step : Real.sqrt (∑ k : Fin 4,
      (chi ((Quat k)⁻¹*(v⁻¹*g)) - chi ((Quat k)⁻¹*(w⁻¹*h)))^2) ≤ a*L) :
    |β*((∫ y : G, (chi (y*g) - c) * chi (y*v) ∂DH) -
      (∫ y : G, (chi (y*h) - d) * chi (y*w) ∂DH))| ≤ a*(|β| *L/4) :=
  p4Q2PZ37BGH_linear g h v w c d β a L ((p4Q2PZ37BGI_coordinates _ _).trans step)

theorem p4Q2PZ37BGI_six (v : Ix → G) :
    Continuous (Pot v) ∧ (∀ y, |Pot v y| ≤ 6) ∧ (∫ y : G, Pot v y ∂DH) = 0 := by
  have hc (i : Ix) : Continuous (fun y : G => chi (y*v i)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  refine ⟨continuous_finset_sum _ (fun i _ => hc i),fun y => ?_,?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (fun i _ => p4Q2PZ37AWJ_char_abs (y*v i))).trans ?_
    norm_num [Fintype.card_prod]
  · have h (i : Ix) : (∫ y : G, chi (y*v i) ∂DH) = 0 := by
      simpa only [mul_one] using p4Q2PZ37BGG_haar (v i) 1
    change (∫ y : G, ∑ i : Ix, chi (y*v i) ∂DH) = 0
    rw [integral_finset_sum _ (fun i _ => (hc i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp only [h,Finset.sum_const_zero]

theorem p4Q2PZ37BGI_wilson (v : Ix → G) (β : ℝ) :
    (∫ y : G, ∏ i : Ix, Real.exp (-β * specialUnitaryWilsonPlaquetteEnergy 2 (y*v i)) ∂DH) =
      Real.exp (-β*6) * ∫ y : G, Real.exp (β * Pot v y) ∂DH := by
  have e (y : G) : (∏ i : Ix, Real.exp (-β * specialUnitaryWilsonPlaquetteEnergy 2 (y*v i))) =
      Real.exp (-β*6) * Real.exp (β * Pot v y) := by
    simp_rw [← (p4Q2PZ37BDJ_char β).2.1]
    rw [← Real.exp_sum,← Real.exp_add]
    congr 1
    change (∑ i : Ix, -β * (1 - chi (y*v i))) = -β*6 + β * ∑ i : Ix, chi (y*v i)
    rw [← Finset.mul_sum,Finset.sum_sub_distrib]
    norm_num [Fintype.card_prod]
    ring
  simp_rw [e]
  exact integral_const_mul _ _

theorem p4Q2PZ37BGI_normalizer (V : G → ℝ) (K β : ℝ)
    (hc : Continuous V) (hb : ∀ y, |V y| ≤ K) (hz : (∫ y, V y ∂DH) = 0) :
    let Z := ∫ y, Real.exp (β*V y) ∂DH
    Real.exp (-(|β| * K)) ≤ Z ∧ Z ≤ Real.exp (|β| * K) ∧ 1 ≤ Z := by
  intro Z
  have hi (f : G → ℝ) (h : Continuous f) : Integrable f DH :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := hi (fun y => Real.exp (β*V y)) (continuous_const.mul hc).rexp
  have b (y : G) : |β*V y| ≤ |β| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg β)
  have c (r : ℝ) : (∫ _y : G, r ∂DH) = r := by rw [integral_const,probReal_univ,one_smul]
  unfold Z
  refine ⟨?_,?_,?_⟩
  · exact (c (Real.exp (-(|β| * K)))).symm.le.trans (integral_mono (integrable_const _) he
      (fun y => Real.exp_le_exp.mpr (abs_le.mp (b y)).1))
  · exact (integral_mono he (integrable_const (Real.exp (|β| * K)))
      (fun y => Real.exp_le_exp.mpr (abs_le.mp (b y)).2)).trans_eq (c _)
  · have hi' := (hi V hc).const_mul β
    have h := integral_mono (hi'.add (integrable_const (1 : ℝ))) he
      (fun y => Real.add_one_le_exp (β*V y))
    change (∫ y, β * V y + 1 ∂DH) ≤ _ at h
    rw [integral_add hi' (integrable_const _),integral_const_mul,hz,c,mul_zero,zero_add] at h
    exact h

theorem p4Q2PZ37BGI_derivative (f V : G → ℝ) (hf : Continuous f) (hv : Continuous V) :
    HasDerivAt (fun b : ℝ => ∫ y, f y * Real.exp (b*V y) ∂DH)
      (∫ y, f y * V y ∂DH) 0 := by
  let F := fun b : ℝ => fun y : G => f y * Real.exp (b*V y)
  let D := fun b : ℝ => fun y : G => f y * (Real.exp (b*V y) * V y)
  let B := fun y : G => |f y| * (Real.exp |V y| * |V y|)
  have cf (b : ℝ) : Continuous (F b) := hf.mul (continuous_const.mul hv).rexp
  have cd : Continuous (D 0) := hf.mul ((continuous_const.mul hv).rexp.mul hv)
  have cb : Continuous B := hf.abs.mul (hv.abs.rexp.mul hv.abs)
  have hs : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have bound (y : G) (b : ℝ) (hb : b ∈ Set.Ioo (-1 : ℝ) 1) : ‖D b y‖ ≤ B y := by
    have h : b * V y ≤ |V y| := calc
      _ ≤ |b * V y| := le_abs_self _
      _ = |b| * |V y| := abs_mul _ _
      _ ≤ 1 * |V y| := mul_le_mul_of_nonneg_right (abs_lt.mpr hb).le (abs_nonneg _)
      _ = _ := one_mul _
    simp only [D,B,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr h) (abs_nonneg _)) (abs_nonneg _)
  have hd (y : G) (b : ℝ) : HasDerivAt (fun x => F x y) (D b y) b := by
    simpa only [F,D,id_eq,one_mul] using
      ((((hasDerivAt_id b).mul_const (V y)).exp).const_mul (f y))
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := DH) (F := F) (F' := D) (bound := B) hs
    (Eventually.of_forall fun b => (cf b).aestronglyMeasurable)
    ((cf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    cd.aestronglyMeasurable (Eventually.of_forall bound)
    (cb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun y b _ => hd y b)).2
  simpa only [D,zero_mul,Real.exp_zero,one_mul] using h

theorem p4Q2PZ37BGI_quotient (f V : G → ℝ) (hf : Continuous f) (hv : Continuous V) :
    HasDerivAt (fun b : ℝ => (∫ y, f y * Real.exp (b*V y) ∂DH) /
      (∫ y, Real.exp (b*V y) ∂DH))
      ((∫ y, f y * V y ∂DH) - (∫ y, f y ∂DH) * (∫ y, V y ∂DH)) 0 := by
  have z := p4Q2PZ37BGI_derivative (fun _ => 1) V continuous_const hv
  simp only [one_mul] at z
  have h0 : (∫ y, Real.exp (0*V y) ∂DH) = 1 := by
    simp only [zero_mul,Real.exp_zero,integral_const,probReal_univ,one_smul]
  have h := (p4Q2PZ37BGI_derivative f V hf hv).fun_div z (show (∫ y, Real.exp (0*V y) ∂DH) ≠ 0 from ne_of_eq_of_ne h0 one_ne_zero)
  simpa only [zero_mul,Real.exp_zero,integral_const,probReal_univ,one_smul,mul_one,
    one_pow,div_one] using h

theorem p4Q2PZ37BGI_response (v : Ix → G) (g : G) (c : ℝ) :
    HasDerivAt (fun b : ℝ => (∫ y : G, (chi (y*g)-c) * Real.exp (b*Pot v y) ∂DH) /
      (∫ y : G, Real.exp (b*Pot v y) ∂DH))
      (∑ i : Ix, chi ((v i)⁻¹*g)/4) 0 := by
  have ct (k : G) : Continuous (fun y : G => chi (y*k)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  have hf : Continuous (fun y : G => chi (y*g)-c) := (ct g).sub continuous_const
  obtain ⟨hv,_,hz⟩ := p4Q2PZ37BGI_six v
  have h := p4Q2PZ37BGI_quotient _ _ hf hv
  rw [hz,mul_zero,sub_zero] at h
  have e : (∫ y : G, (chi (y*g)-c) * Pot v y ∂DH) = ∑ i : Ix, chi ((v i)⁻¹*g)/4 := by
    change (∫ y : G, (chi (y*g)-c) * (∑ i : Ix, chi (y*v i)) ∂DH) = _
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum (Finset.univ : Finset Ix)
      (f := fun i y => (chi (y*g)-c) * chi (y*v i)) (fun i _ => (hf.mul (ct (v i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp only [p4Q2PZ37BGH_center]
  rw [e] at h
  exact h

theorem p4Q2PZ37BGI_criterion (v w : Ix → G) (g h : G) (c d : ℝ) :
    HasDerivAt (fun b : ℝ => (∫ y : G, (chi (y*g)-c) * Real.exp (b*Pot v y) ∂DH) /
      (∫ y : G, Real.exp (b*Pot v y) ∂DH) -
      (∫ y : G, (chi (y*h)-d) * Real.exp (b*Pot w y) ∂DH) /
      (∫ y : G, Real.exp (b*Pot w y) ∂DH)) 0 0 ↔
      (∑ i : Ix, chi ((v i)⁻¹*g)/4) = ∑ i : Ix, chi ((w i)⁻¹*h)/4 := by
  have e := (p4Q2PZ37BGI_response v g c).sub (p4Q2PZ37BGI_response w h d)
  constructor
  · intro hz
    exact sub_eq_zero.mp (e.unique hz)
  · intro he
    rwa [he,sub_self] at e

theorem p4Q2PZ37BGI_obstruction (g : G) (c : ℝ) :
    HasDerivAt (fun b : ℝ => (∫ y : G, (chi (y*g)-c) * Real.exp (b*Pot (fun _ => g) y) ∂DH) /
      (∫ y : G, Real.exp (b*Pot (fun _ => g) y) ∂DH)) (3/2) 0 := by
  have h : chi (g⁻¹*g) / 4 = 1/4 := by
    rw [← p4Q2PZ37BGH_mixed]
    simpa only [pow_two] using p4Q2PZ37BGH_diagonal g
  have e := p4Q2PZ37BGI_response (fun _ => g) g c
  have a : (∑ _i : Ix, chi (g⁻¹*g)/4) = 3/2 := by
    simp only [h]
    norm_num [Fintype.card_prod]
  rw [a] at e
  exact e

theorem p4Q2PZ37BGI_cut (M B a D : ℝ) (ha : 0 < a) (hd : 0 < D)
    (hm : 0 ≤ M) (hb : 0 ≤ B) :
    ∃ N : ℕ, 2 ≤ N ∧ 2*(6*B) ≤ (N : ℝ)+1 ∧
      2*M*((6*B)^N / (N.factorial : ℝ)) ≤ a*D := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(6*B))
  let r := n + 2
  have hr : 2*(6*B) ≤ (r : ℝ)+1 := by
    unfold r
    push_cast
    linarith
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).const_mul (2*M*((6*B)^r / (r.factorial : ℝ)))
  rw [mul_zero] at h
  obtain ⟨k,hk⟩ := (h.eventually (gt_mem_nhds (mul_pos ha hd))).exists
  refine ⟨r+k,by unfold r; omega,?_,?_⟩
  · push_cast
    linarith only [hr,Nat.cast_nonneg (α := ℝ) k]
  · exact (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BGH_ratio (6*B) r (by positivity) hr k)
      (by positivity : 0 ≤ 2*M)).trans ((mul_assoc _ _ _).symm.le.trans hk.le)

theorem p4Q2PZ37BGI_split (f : ℕ → ℝ) (M B a D : ℝ) (ha : 0 < a) (hd : 0 < D)
    (hm : 0 ≤ M) (hb : 0 ≤ B)
    (term : ∀ n ≥ 2, |f n| ≤ M*((6*B)^n / (n.factorial : ℝ)))
    (parity : ∀ n, Even n → f n = 0) :
    ∃ N : ℕ, 2 ≤ N ∧ Summable f ∧
      |(∑' n, f n) - ∑ n ∈ (Finset.range N).filter (fun n => ¬ Even n), f n| ≤ a*D := by
  obtain ⟨N,hN,cut,budget⟩ := p4Q2PZ37BGI_cut M B a D ha hd hm hb
  obtain ⟨hs,ht⟩ := p4Q2PZ37BGH_remainder f M B a D N hm hb cut
    (fun n hn => term n (hN.trans hn)) budget
  have hs' : Summable (fun k => f (k+N)) := by simpa only [Nat.add_comm N] using hs
  have hf : Summable f := (summable_nat_add_iff N).mp hs'
  have e : (∑ n ∈ (Finset.range N).filter (fun n => ¬ Even n), f n) =
      ∑ n ∈ Finset.range N, f n := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn h
    exact parity n (by by_contra he; exact h (Finset.mem_filter.mpr ⟨hn,he⟩))
  refine ⟨N,hN,hf,?_⟩
  rw [e,← hf.sum_add_tsum_nat_add N,add_sub_cancel_left]
  simpa only [Nat.add_comm N] using ht

theorem p4Q2PZ37BGI_flow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → ℝ) (b : ι → ι) (l : ι) (hl : l ∈ s)
    (f : ℕ → ℝ) (M B a D : ℝ) (ha : 0 < a) (hd : 0 < D)
    (hm : 0 ≤ M) (hb : 0 ≤ B)
    (term : ∀ n ≥ 2, |f n| ≤ M*((6*B)^n / (n.factorial : ℝ)))
    (parity : ∀ n, Even n → f n = 0)
    (expand : (∑ k ∈ s, if b k = l then F k else 0) = ∑' n, f n) :
    let J := fun k => if b k = k then (0 : ℝ) else F k
    ∃ N : ℕ, 2 ≤ N ∧
      |F l - (J l - (∑ k ∈ s, if b k = l then J k else 0))| ≤
        |∑ n ∈ (Finset.range N).filter (fun n => ¬ Even n), f n| + a*D := by
  intro J
  obtain ⟨N,hN,_,h⟩ := p4Q2PZ37BGI_split f M B a D ha hd hm hb term parity
  refine ⟨N,hN,?_⟩
  have e := p4Q2PZ37BGF_flow s F b l hl
  change F l = J l - (∑ k ∈ s, if b k = l then J k else 0) + (∑ k ∈ s, if b k = l then F k else 0) at e
  rw [expand] at e
  rw [e,add_sub_cancel_left]
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans h))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_shared
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_adjacent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_coordinates
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_normalizer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_derivative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_quotient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_criterion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGI_flow
