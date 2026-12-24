import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResponseDifferencesUniformCutoffV5_PZ37BGK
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

local notation "IE" => IntegerHypercubicEdge
local notation "IP" => IntegerHypercubicPlaquette
local notation "Cfg" => (IE → G)
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "IH" => p4Q2PZ37AYE_holonomy
local notation "Act" => p4Q2PZ37AYE_action
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "IW" => p4Q2PZ37AYF_weight
local notation "SK" => p4Q2PZ37AYY_singleKernel
local notation "Tip" => (fun e : IE => integerHypercubicShift (Prod.fst e) (Prod.snd e))
local notation "Gauge" => (fun (h : Site → G) (U : Cfg) (e : IE) =>
  h (Prod.fst e) * U e * (h (Tip e))⁻¹)
local notation "Put" => (fun (U : Cfg) (e : IE) (y : G) (f : IE) => ite (f = e) y (U f))
local notation "Chart" => (fun (e : IE) (p : Ix → IP) (j : Ix → Fin 4) =>
  Function.Injective p ∧ Finset.image p Finset.univ = Inc (Singleton.singleton e) ∧ (fun i : Ix => IR (p i) (j i)) = (fun _i : Ix => e))
local notation "Stap" => (fun (U : Cfg) (p : IP) (j : Fin 4) =>
  ite (j = 0) (U (IR p 1) * (U (IR p 2))⁻¹ * (U (IR p 3))⁻¹)
    (ite (j = 1) ((U (IR p 2))⁻¹ * (U (IR p 3))⁻¹ * U (IR p 0))
    (ite (j = 2) ((U (IR p 1))⁻¹ * (U (IR p 0))⁻¹ * U (IR p 3))
    (U (IR p 2) * (U (IR p 1))⁻¹ * (U (IR p 0))⁻¹))))
local notation "Six" => (fun (U : Cfg) (p : Ix → IP) (j : Ix → Fin 4) (i : Ix) =>
  Stap U (p i) (j i))
local notation "Chord" => (fun (g h : G) => Real.sqrt (2 - 2 * chi (g⁻¹*h)))

theorem p4Q2PZ37BGL_boundary (p : IP) : Function.Injective (IR p) := by
  have h : p.2.1.1 < p.2.1.2 := p.2.2
  have a : IR p 0 ≠ IR p 2 := by
    intro e
    have k := congrArg (fun f : IE => f.1 p.2.1.2) e
    change p.1 p.2.1.2 = p.1 p.2.1.2 + (if p.2.1.2 = p.2.1.2 then 1 else 0) at k
    rw [if_pos rfl] at k
    have r : (p.1 p.2.1.2 : ℝ) = (p.1 p.2.1.2 : ℝ) + 1 := by exact_mod_cast k
    linarith
  have b : IR p 1 ≠ IR p 3 := by
    intro e
    have k := congrArg (fun f : IE => f.1 p.2.1.1) e
    change p.1 p.2.1.1 + (if p.2.1.1 = p.2.1.1 then 1 else 0) = p.1 p.2.1.1 at k
    rw [if_pos rfl] at k
    omega
  intro i j e
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (a e).elim
    | exact (a e.symm).elim
    | exact (b e).elim
    | exact (b e.symm).elim
    | exact (h.ne (congrArg Prod.snd e)).elim
    | exact (h.ne (congrArg Prod.snd e.symm)).elim

theorem p4Q2PZ37BGL_chart (e : IE) : ∃ (p : Ix → IP) (j : Ix → Fin 4), Chart e p j := by
  let s := p4Q2PZ37AWT_slots e.2
  let d := p4Q2PZ37AYE_decode e
  have inc : Inc {e} = s.image d := by
    simp only [p4Q2PZ37AYE_incident,Finset.singleton_biUnion,s,d]
  have edge (a : ↥s) : IR (d a.val) a.val.2 = e :=
    p4Q2PZ37AYE_boundary_decode e a.val.1 a.val.2 (Finset.mem_filter.mp a.property).2
  have eq : Fintype.card Ix = Fintype.card ↥s := by
    rw [Fintype.card_coe]
    unfold s
    rw [p4Q2PZ37AWT_slot_count]
    norm_num [Fintype.card_prod]
  let σ := Fintype.equivOfCardEq eq
  refine ⟨fun i => d (σ i).val,fun i => (σ i).val.2,?_,?_,funext (fun i => edge (σ i))⟩
  · intro i k h
    apply σ.injective
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun q : IP => q.2) h
    · apply p4Q2PZ37BGL_boundary (d (σ i).val)
      exact (edge (σ i)).trans ((edge (σ k)).symm.trans
        (congrArg (fun q : IP => IR q (σ k).val.2) h.symm))
  · rw [inc]
    ext q
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨_,(σ i).property,rfl⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,hi⟩ := σ.surjective ⟨a,ha⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg (fun t : ↥s => d t.val) hi⟩

theorem p4Q2PZ37BGL_face (U : Cfg) (p : IP) (j : Fin 4) (y : G) :
    chi (IH (Put U (IR p j) y) p) = chi (y * Stap U p j) := by
  have cyc (a b : G) : chi (a*b) = chi (b*a) := by
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (b*a) a).2
  have eq (a b c d : G) :
      chi (a*b*c⁻¹*d⁻¹) = chi (c*(b⁻¹*a⁻¹*d)) ∧
      chi (a*b*c⁻¹*d⁻¹) = chi (d*(c*b⁻¹*a⁻¹)) := by
    rw [← p4Q2PZ37BGH_inv (a*b*c⁻¹*d⁻¹)]
    simp only [mul_inv_rev,inv_inv,mul_assoc]
    exact ⟨(cyc d _).trans (by simp only [mul_assoc]),trivial⟩
  have hj := p4Q2PZ37BGL_boundary p
  fin_cases j
  · simp [p4Q2PZ37AYE_holonomy,hj.eq_iff,mul_assoc]
  · simpa [p4Q2PZ37AYE_holonomy,hj.eq_iff,mul_assoc] using
      cyc (U (IR p 0)) (y*(U (IR p 2))⁻¹*(U (IR p 3))⁻¹)
  · simpa [p4Q2PZ37AYE_holonomy,hj.eq_iff] using
      (eq (U (IR p 0)) (U (IR p 1)) y (U (IR p 3))).1
  · simpa [p4Q2PZ37AYE_holonomy,hj.eq_iff] using
      (eq (U (IR p 0)) (U (IR p 1)) (U (IR p 2)) y).2

theorem p4Q2PZ37BGL_action (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U : Cfg) (y : G) :
    Act (Inc {e}) (Put U e y) = 6 - Pot (Six U p j) y := by
  have hit (i : Ix) : chi (IH (Put U e y) (p i)) = chi (y * Six U p j i) := by
    have h := p4Q2PZ37BGL_face U (p i) (j i) y
    rwa [congrFun chart.2.2 i] at h
  have he (x : G) : specialUnitaryWilsonPlaquetteEnergy 2 x = 1 - chi x := by
    rw [(p4Q2PZ37BCO_character x 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  unfold p4Q2PZ37AYE_action
  rw [← chart.2.1,Finset.sum_image chart.1.injOn]
  simp_rw [he,hit]
  rw [Finset.sum_sub_distrib]
  have hcard : (∑ _i : Ix, (1 : ℝ)) = 6 := by norm_num [Fintype.card_prod]
  rw [hcard]

theorem p4Q2PZ37BGL_average (e : IE) (U : Cfg) (f : Cfg → ℝ) (hf : Continuous f) :
    Av {e} f U = ∫ y : G, f (Put U e y) ∂DH := by
  let D : Finset IE := {e}
  let i : ↥D := ⟨e,Finset.mem_singleton_self _⟩
  let ev := fun x : ↥D → G => x i
  have hp : MeasurePreserving ev (p4Q2PZ37AYF_haar D) DH := by
    refine ⟨measurable_pi_apply i,?_⟩
    change (Measure.pi (fun _ : ↥D => DH)).map (Function.eval i) = DH
    rw [Measure.pi_map_eval]
    simp
  have cont : Continuous (fun y : G => Put U e y) := by
    apply continuous_pi
    intro t
    by_cases h : t = e
    · simpa only [if_pos h] using (continuous_id : Continuous (fun y : G => y))
    · simpa only [if_neg h] using (continuous_const : Continuous (fun _y : G => U t))
  have eq (x : ↥D → G) : Patch D U x = Put U e (ev x) := by
    funext t
    by_cases h : t = e
    · subst t
      simp [p4Q2PZ37AYF_patch,D,ev,i]
    · have hn : t ∉ D := fun ht => h (Finset.mem_singleton.mp ht)
      simp only [p4Q2PZ37AYF_patch,dif_neg hn,if_neg h]
  have a := integral_map_of_stronglyMeasurable (μ := p4Q2PZ37AYF_haar D)
    hp.measurable (hf.comp cont).stronglyMeasurable
  rw [hp.map_eq] at a
  change (∫ x, f (Patch D U x) ∂p4Q2PZ37AYF_haar D) = _
  simp_rw [eq]
  exact a.symm

theorem p4Q2PZ37BGL_kernel (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U : Cfg) (b : ℝ) (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ V, f V ∂(SK b {e} U)) =
      (∫ y : G, f (Put U e y) * Wt (Six U p j) b y ∂DH) / Part (Six U p j) b := by
  let v := Six U p j
  let c := Real.exp (-b*6)
  have h (y : G) : IW b {e} (Put U e y) = c * Wt v b y := by
    unfold p4Q2PZ37AYF_weight
    rw [p4Q2PZ37BGL_action e p j chart U y]
    change Real.exp (-b*(6 - Pot v y)) = Real.exp (-b*6) * Real.exp (b*Pot v y)
    rw [← Real.exp_add]
    congr 1
    ring
  have h' (y : G) : f (Put U e y) * IW b {e} (Put U e y) =
      c * (f (Put U e y) * Wt v b y) := by rw [h,mul_left_comm]
  have hw := p4Q2PZ37AYF_weight_cont b {e}
  have hh : Continuous (fun V => f V * IW b {e} V) := hf.mul hw
  refine (p4Q2PZ37AYY_single_expectation b {e} U f hf).trans ?_
  unfold p4Q2PZ37AYF_conditional
  rw [p4Q2PZ37BGL_average e U _ hh,p4Q2PZ37BGL_average e U _ hw]
  simp_rw [h',h]
  rw [integral_const_mul,integral_const_mul,mul_div_mul_left _ _ (show c ≠ 0 from
    (Real.exp_pos _).ne')]

theorem p4Q2PZ37BGL_observe (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U : Cfg) (b : ℝ) (i : Ix) :
    (∫ V, chi (IH V (p i)) ∂(SK b {e} U)) = Resp (Six U p j) (Six U p j i) b := by
  have eq (y : G) : chi (IH (Put U e y) (p i)) = chi (y * Six U p j i) := by
    have k := p4Q2PZ37BGL_face U (p i) (j i) y
    rwa [congrFun chart.2.2 i] at k
  refine (p4Q2PZ37BGL_kernel e p j chart U b (fun V => chi (IH V (p i)))
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (p i)))).trans ?_
  simp_rw [eq]

theorem p4Q2PZ37BGL_transport (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U : Cfg) (h : Site → G) (y : G) :
    Pot (Six (Gauge h U) p j) (h e.1 * y * (h (Tip e))⁻¹) = Pot (Six U p j) y := by
  have eq : Gauge h (Put U e y) =
      Put (Gauge h U) e (h e.1 * y * (h (Tip e))⁻¹) := by
    funext t
    by_cases ht : t = e
    · subst t
      simp
    · simp only [if_neg ht]
  have a := p4Q2PZ37BCO_action (Inc {e}) h (Put U e y)
  rw [eq,p4Q2PZ37BGL_action e p j chart,p4Q2PZ37BGL_action e p j chart] at a
  linarith only [a]

theorem p4Q2PZ37BGL_chord (g h y : G) :
    |chi (y*g) - chi (y*h)| ≤ Chord g h := by
  obtain ⟨r,u,hr,hr2,hu⟩ := p4Q2PZ37BGK_direction g h
  change |chi (y*g) - chi (y*h)| ≤ Real.sqrt (2 - 2*chi (g⁻¹*h))
  rw [hu,abs_mul,abs_of_nonneg hr,← hr2,Real.sqrt_sq hr]
  exact (mul_le_mul_of_nonneg_left (p4Q2PZ37AWJ_char_abs _) hr).trans_eq (mul_one _)

theorem p4Q2PZ37BGL_shared (g h k l : G) :
    Chord (k*g*l) (k*h*l) = Chord g h := by
  have eq : (k*g*l)⁻¹*(k*h*l) = l⁻¹*(g⁻¹*h)*l := by group
  change Real.sqrt (2 - 2*chi ((k*g*l)⁻¹*(k*h*l))) = _
  rw [eq,(p4Q2PZ37BDJ_char 0).2.2.2.1]

theorem p4Q2PZ37BGL_external (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U V : Cfg) (h : Site → G) (b : ℝ)
    (s : Finset Ix) (outside : ∀ i, i ∉ s → Six U p j i = Six (Gauge h V) p j i) (y : G) :
    |b * (Pot (Six U p j) y - Pot (Six V p j) ((h e.1)⁻¹ * y * h (Tip e)))| ≤
      |b| * ∑ i ∈ s, Chord (Six U p j i) (Six (Gauge h V) p j i) := by
  have a := p4Q2PZ37BGL_transport e p j chart V h ((h e.1)⁻¹ * y * h (Tip e))
  rw [show h e.1 * ((h e.1)⁻¹ * y * h (Tip e)) * (h (Tip e))⁻¹ = y by group] at a
  rw [← a,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg b)
  let v := Six U p j
  let w := Six (Gauge h V) p j
  change |(∑ i, chi (y*v i)) - (∑ i, chi (y*w i))| ≤ ∑ i ∈ s, Chord (v i) (w i)
  rw [← Finset.sum_sub_distrib]
  have eq : (∑ i ∈ s, (chi (y*v i) - chi (y*w i))) =
      ∑ i, (chi (y*v i) - chi (y*w i)) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i _ hi
    have h' : v i = w i := outside i hi
    rw [h',sub_self]
  rw [← eq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    p4Q2PZ37BGL_chord (v i) (w i) y)

theorem p4Q2PZ37BGL_projection (v : Ix → G) (i k : Ix) (ne : i ≠ k) :
    let s := (Finset.univ.erase i).erase k
    Proj v (v i) - Proj v (v k) =
      (∑ l ∈ s, (chi ((v i)⁻¹*v l) - chi ((v k)⁻¹*v l))) ∧
    |Proj v (v i) - Proj v (v k)| ≤ 4 * Chord (v i) (v k) := by
  intro s
  let f := fun l => chi ((v i)⁻¹*v l) - chi ((v k)⁻¹*v l)
  have symm (x y : G) : chi (x⁻¹*y) = chi (y⁻¹*x) := by
    rw [← p4Q2PZ37BGH_inv (x⁻¹*y),mul_inv_rev,inv_inv]
  have pair : f i + f k = 0 := by
    unfold f
    rw [inv_mul_cancel,inv_mul_cancel,symm (v k) (v i)]
    ring
  have hk : k ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have eq : Proj v (v i) - Proj v (v k) = ∑ l ∈ s, f l := by
    change (∑ l, chi ((v i)⁻¹*v l)) - (∑ l, chi ((v k)⁻¹*v l)) = _
    rw [← Finset.sum_sub_distrib]
    change (∑ l, f l) = _
    have hi := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
    have hki := Finset.add_sum_erase (Finset.univ.erase i) f hk
    unfold s
    rw [← hi,← hki,← add_assoc,pair,zero_add]
  refine ⟨eq,?_⟩
  rw [eq]
  have card : s.card = 4 := by
    unfold s
    rw [Finset.card_erase_of_mem hk,Finset.card_erase_of_mem (Finset.mem_univ i)]
    norm_num [Fintype.card_prod]
  have h (l : Ix) : |f l| ≤ Chord (v i) (v k) := by
    unfold f
    rw [symm (v i) (v l),symm (v k) (v l)]
    exact p4Q2PZ37BGL_chord _ _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun l _ => h l)).trans ?_)
  rw [Finset.sum_const,card,nsmul_eq_mul]
  norm_num

theorem p4Q2PZ37BGL_adjacent (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U : Cfg) (b : ℝ) (i k : Ix) (ne : i ≠ k) :
    |(∫ V, chi (IH V (p i)) ∂(SK b {e} U)) - (∫ V, chi (IH V (p k)) ∂(SK b {e} U))| ≤
      8 * |b| * Chord (Six U p j i) (Six U p j k) := by
  let v := Six U p j
  rw [p4Q2PZ37BGL_observe e p j chart U b i,p4Q2PZ37BGL_observe e p j chart U b k]
  refine (p4Q2PZ37BGK_same v (v i) (v k) b).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (p4Q2PZ37BGL_projection v i k ne).2 (abs_nonneg b))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem p4Q2PZ37BGL_low (b a D : ℝ) (ha : 0 < a) (hd : 0 < D) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (v : Ix → G) (i k : Ix), i ≠ k →
      |Low v (v i) b N - Low v (v k) b N| ≤ 8 * |b| * Chord (v i) (v k) + a*D := by
  obtain ⟨N,hN,ht⟩ := p4Q2PZ37BGK_uniform b a (D/2) ha (by positivity)
  refine ⟨N,hN,?_⟩
  intro v i k ne
  have h : |Resp v (v i) b - Resp v (v k) b| ≤ 8 * |b| * Chord (v i) (v k) := by
    refine (p4Q2PZ37BGK_same v (v i) (v k) b).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BGL_projection v i k ne).2 (abs_nonneg b))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have h1 := ht v (v i)
  rw [abs_sub_comm] at h1
  exact (abs_sub_le _ (Resp v (v i) b) _).trans ((add_le_add h1
    ((abs_sub_le _ (Resp v (v k) b) _).trans (add_le_add h (ht v (v k))))).trans_eq (by ring))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_chart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_observe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_chord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_shared
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_external
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_adjacent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGL_low
