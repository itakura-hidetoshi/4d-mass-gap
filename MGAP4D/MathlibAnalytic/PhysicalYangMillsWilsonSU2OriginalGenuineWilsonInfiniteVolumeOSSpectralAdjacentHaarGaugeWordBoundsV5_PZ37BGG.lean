import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLocalCancellationEntropyFluxV5_PZ37BGF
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
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "Site" => IntegerHypercubicVertex
local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Tip" => (fun e : IE => integerHypercubicShift (Prod.fst e) (Prod.snd e))
local notation "Src" => (fun s : Link => ite (Prod.snd s = true) (Prod.fst (Prod.fst s)) (Tip (Prod.fst s)))
local notation "Dst" => (fun s : Link => ite (Prod.snd s = true) (Tip (Prod.fst s)) (Prod.fst (Prod.fst s)))
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Gauge" => (fun (h : Site → G) (U : Cfg) (e : IE) => h (Prod.fst e) * U e * (h (Tip e))⁻¹)
local notation "Joins" => (fun (p : Walk) (a b : Site) =>
  List.foldr (fun (s : Link) (k : Site → Prop) (v : Site) => v = Src s ∧ k (Dst s))
    (fun v => v = b) p a)
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "W" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "Supp" => (fun p : Walk => List.toFinset (List.map Prod.fst p))
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))

set_option quotPrecheck false
local notation "NearP" => (fun (x : Site) (b : Bool) =>
  ((if b = true then x + integerHypercubicUnit 2 else x, ⟨(1,2), by decide⟩) : IntegerHypercubicPlaquette))
set_option quotPrecheck true
local notation "DH" => (normalizedCompactHaar G)

theorem p4Q2PZ37BGG_pair (x : Site) :
    IR (NearP x false) 2 = IR (NearP x true) 0 ∧
    ∀ b : Bool, NearP x (!(!b)) = NearP x b ∧ NearP x (!b) ≠ NearP x b := by
  have ne : NearP x true ≠ NearP x false := by
    intro h
    have e := congrArg (fun p : IntegerHypercubicPlaquette => p.1 2) h
    change x 2 + 1 = x 2 at e
    have er : (x 2 : ℝ) + 1 = (x 2 : ℝ) := by exact_mod_cast e
    linarith only [er]
  refine ⟨rfl,?_⟩
  intro b
  cases b with
  | false => exact ⟨rfl,ne⟩
  | true => exact ⟨rfl,Ne.symm ne⟩

theorem p4Q2PZ37BGG_swap (x : Site) (F : IntegerHypercubicPlaquette → ℝ) :
    (∑ b : Bool, F (NearP x b)) =
      ∑ b : Bool, (F (NearP x b) + F (NearP x (!b)))/2 := by
  exact p4Q2PZ37BGF_cancel Finset.univ (fun b => F (NearP x b)) Bool.not
    (fun _ _ => Finset.mem_univ _) (fun k _ => by cases k <;> rfl)

theorem p4Q2PZ37BGG_odd :
    ∃ z : G, ∀ y : G, chi (z*y) = -chi y := by
  obtain ⟨z,hz,_⟩ := p4Q2PZ37BCU_face
  refine ⟨z,fun y => ?_⟩
  rw [(p4Q2PZ37BCO_character (z*y) 1).1,(p4Q2PZ37BCO_character y 1).1]
  change (Matrix.trace ((z : Matrix (Fin 2) (Fin 2) ℂ) * (y : Matrix (Fin 2) (Fin 2) ℂ))).re / 2 = _
  rw [hz,neg_mul,one_mul,Matrix.trace_neg,Complex.neg_re,neg_div]

theorem p4Q2PZ37BGG_anti {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : X → X) (h : MeasurePreserving T μ μ) (f : X → ℝ)
    (hf : StronglyMeasurable f) (odd : ∀ x, f (T x) = -f x) :
    (∫ x, f x ∂μ) = 0 := by
  have e : (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
    rw [← integral_map_of_stronglyMeasurable h.measurable hf,h.map_eq]
  simp_rw [odd] at e
  rw [integral_neg] at e
  linarith

theorem p4Q2PZ37BGG_haar (g : G) (c : ℝ) :
    (∫ y : G, chi (y*g) * c ∂DH) = 0 := by
  obtain ⟨z,hz⟩ := p4Q2PZ37BGG_odd
  have hp : MeasurePreserving (fun y : G => z*y) DH DH := by
    simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G z 1
  refine p4Q2PZ37BGG_anti DH _ hp _ ?_ ?_
  · exact ((p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)).mul
      continuous_const).stronglyMeasurable
  · intro y
    rw [mul_assoc z y g,hz,neg_mul]

theorem p4Q2PZ37BGG_faces (x : Site) (U : Cfg) :
    let p := NearP x false
    let q := NearP x true
    let V := fun (y : G) (e : IE) => if e = IR p 0 then y else U e
    (∫ y : G, W (Face p) (V y) * W (Face q) (V y) ∂DH) = 0 := by
  let p := NearP x false
  let q := NearP x true
  let V := fun (y : G) (e : IE) => if e = IR p 0 then y else U e
  have h1 : IR p 1 ≠ IR p 0 := fun h => (by decide : (2 : Fin 4) ≠ 1) (congrArg Prod.snd h)
  have h3 : IR p 3 ≠ IR p 0 := fun h => (by decide : (2 : Fin 4) ≠ 1) (congrArg Prod.snd h)
  have k1 : IR q 1 ≠ IR p 0 := fun h => (by decide : (2 : Fin 4) ≠ 1) (congrArg Prod.snd h)
  have k3 : IR q 3 ≠ IR p 0 := fun h => (by decide : (2 : Fin 4) ≠ 1) (congrArg Prod.snd h)
  have k0 : IR q 0 ≠ IR p 0 := by
    intro h
    have e := congrArg (fun u : IE => u.1 2) h
    change x 2 + 1 = x 2 at e
    omega
  have h2 : IR p 2 ≠ IR p 0 := k0
  have k2 : IR q 2 ≠ IR p 0 := by
    intro h
    have e := congrArg (fun u : IE => u.1 2) h
    change x 2 + 1 + 1 = x 2 at e
    omega
  let g := U (IR p 1) * ((U (IR p 2))⁻¹ * (U (IR p 3))⁻¹)
  have eq (y : G) : W (Face p) (V y) * W (Face q) (V y) = chi (y*g) * W (Face q) U := by
    change chi (Hol (V y) (Face p)) * chi (Hol (V y) (Face q)) = chi (y*g) * chi (Hol U (Face q))
    rw [(p4Q2PZ37BCO_face p (V y)).2,(p4Q2PZ37BCO_face q (V y)).2,
      (p4Q2PZ37BCO_face q U).2]
    simp [p4Q2PZ37AYE_holonomy,V,g,h1,h2,h3,k0,k1,k2,k3,mul_assoc]
  change (∫ y : G, W (Face p) (V y) * W (Face q) (V y) ∂DH) = 0
  simp_rw [eq]
  exact p4Q2PZ37BGG_haar g _

theorem p4Q2PZ37BGG_gauge (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ)
    (p : Walk) (a b : Site) (hp : Joins p a b) (ne : a ≠ b)
    (q : IntegerHypercubicPlaquette) :
    (∫ U, W p U * W (Face q) U ∂μ) = 0 := by
  obtain ⟨z,hz⟩ := p4Q2PZ37BGG_odd
  let h : Site → G := fun v => if v = a then z else 1
  have ha : h a = z := if_pos rfl
  have he : h b = 1 := if_neg (Ne.symm ne)
  refine p4Q2PZ37BGG_anti μ _ (p4Q2PZ37BCP_invariant beta hb μ hi h) _
    ((p4Q2PZ37BCO_observable p).1.mul (p4Q2PZ37BCO_observable (Face q)).1).stronglyMeasurable ?_
  intro U
  rw [p4Q2PZ37BCO_closed (Face q) q.1 (p4Q2PZ37BCO_face q U).1 h U]
  change chi (Hol (Gauge h U) p) * W (Face q) U = -(chi (Hol U p) * W (Face q) U)
  rw [p4Q2PZ37BCO_transport h U p a b hp,ha,he,inv_one,mul_one,hz,neg_mul]

theorem p4Q2PZ37BGG_even (n : ℕ) (hn : Even n) (g : G) (v : Fin n → G) :
    (∫ y : G, chi (y*g) * (∏ i : Fin n, chi (y*v i)) ∂DH) = 0 := by
  obtain ⟨z,hz⟩ := p4Q2PZ37BGG_odd
  have hp : MeasurePreserving (fun y : G => z*y) DH DH := by
    simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G z 1
  have ct (k : G) : Continuous (fun y : G => chi (y*k)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  refine p4Q2PZ37BGG_anti DH _ hp _
    ((ct g).mul (continuous_finset_prod _ (fun i _ => ct (v i)))).stronglyMeasurable ?_
  intro y
  simp only [mul_assoc z y,hz,Finset.prod_neg,Finset.card_univ,Fintype.card_fin,hn.neg_one_pow,
    one_mul,neg_mul]

theorem p4Q2PZ37BGG_bound (n : ℕ) (g : G) (v : Fin n → G) :
    |∫ y : G, chi (y*g) * (∏ i : Fin n, chi (y*v i)) ∂DH| ≤ 1 := by
  let f := fun y : G => chi (y*g) * (∏ i : Fin n, chi (y*v i))
  have h (y : G) : ‖f y‖ ≤ 1 := by
    simp only [f,Real.norm_eq_abs,abs_mul,Finset.abs_prod]
    have p : (∏ i : Fin n, |chi (y*v i)|) ≤ ∏ _i : Fin n, (1 : ℝ) :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => p4Q2PZ37AWJ_char_abs _)
    rw [Finset.prod_const_one] at p
    exact (mul_le_mul (p4Q2PZ37AWJ_char_abs _) p
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := DH) (f := f) (Eventually.of_forall h)

theorem p4Q2PZ37BGG_count {ι : Type*} (t : Finset ι) (n : ℕ)
    (code : ι → Fin n → Fin 3 × Bool) (inj : Set.InjOn code ↑t) :
    t.card ≤ 6^n ∧ (t.card : ℝ) ≤ Real.exp (Real.log ((6 : ℝ)^n)) := by
  have h : t.card ≤ 6^n := by
    rw [← Finset.card_image_of_injOn inj]
    simpa [Fintype.card_fun] using Finset.card_le_univ (t.image code)
  refine ⟨h,?_⟩
  rw [Real.exp_log (by positivity)]
  exact_mod_cast h

theorem p4Q2PZ37BGG_suppression (n : ℕ) (β B : ℝ) (hB : 0 < B) (hb : |β| ≤ B)
    (g : G) (v : Fin n → G) :
    |(β^n / (n.factorial : ℝ)) * (∫ y : G, chi (y*g) * (∏ i : Fin n, chi (y*v i)) ∂DH)| ≤
      Real.exp (-(Real.log (n.factorial : ℝ) - Real.log (B^n))) := by
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [neg_sub,Real.exp_sub,Real.exp_log (pow_pos hB n),Real.exp_log hf,abs_mul,abs_div,
    abs_pow,abs_of_pos hf]
  exact (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb n) hf.le)
    (p4Q2PZ37BGG_bound n g v) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

theorem p4Q2PZ37BGG_residual {ι : Type*} (t : Finset ι) (n : ℕ)
    (code : ι → Fin n → Fin 3 × Bool) (inj : Set.InjOn code ↑t)
    (β B a H u : ℝ) (hB : 0 < B) (hb : |β| ≤ B) (ha : 0 < a) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (g : G) (v : Fin 3 × Bool → G) (c : ι → ℝ) (hc : ∀ j ∈ t, |c j| ≤ H*u)
    (gap : Real.log ((6 : ℝ)^n) - Real.log a ≤ Real.log (n.factorial : ℝ) - Real.log (B^n)) :
    |∑ j ∈ t, ((β^n / (n.factorial : ℝ)) *
      (∫ y : G, chi (y*g) * (∏ i : Fin n, chi (y*v (code j i))) ∂DH)) * c j| ≤ a*H*u := by
  refine p4Q2PZ37BGF_entropy t _ a _ _ H u ha hH hu (p4Q2PZ37BGG_count t n code inj).2 gap ?_
  intro j hj
  rw [abs_mul]
  exact mul_le_mul (p4Q2PZ37BGG_suppression n β B hB hb g (fun i => v (code j i)))
    (hc j hj) (abs_nonneg _) (Real.exp_pos _).le

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_odd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_anti
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_faces
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_suppression
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGG_residual
