import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralOrientedStapleKernelGeometryV5_PZ37BGL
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


local notation "En" => (fun (g h : G) => 1 - chi (g⁻¹*h))
local notation "DeltaE" => (fun (v : Ix → G) (i k : Ix) =>
  ∑ l ∈ Finset.erase (Finset.erase Finset.univ i) k, (En (v k) (v l) - En (v i) (v l)))
local notation "DiffK" => (fun (e : IE) (p : Ix → IP) (b : ℝ) (i k : Ix) (U : Cfg) =>
  (∫ V, chi (IH V (p i)) ∂(SK b (Singleton.singleton e) U)) - (∫ V, chi (IH V (p k)) ∂(SK b (Singleton.singleton e) U)))

theorem p4Q2PZ37BGM_based (U : Cfg) (p : IP) (j : Fin 4) :
    ∃ t : G, U (IR p j) * Stap U p j =
      t⁻¹ * (if j = 0 ∨ j = 1 then IH U p else (IH U p)⁻¹) * t := by
  fin_cases j
  · exact ⟨1,by simp [p4Q2PZ37AYE_holonomy,mul_assoc]⟩
  · exact ⟨U (IR p 0),by simp [p4Q2PZ37AYE_holonomy,mul_assoc]⟩
  · exact ⟨U (IR p 3),by simp [p4Q2PZ37AYE_holonomy,mul_assoc]⟩
  · exact ⟨1,by simp [p4Q2PZ37AYE_holonomy,mul_assoc]⟩

theorem p4Q2PZ37BGM_loop (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U : Cfg) (i k : Ix) (t : G) :
    let v := Six U p j
    let H := fun l => U (IR (p l) (j l)) * v l
    (H i)⁻¹ * H k = (v i)⁻¹ * v k ∧
    1 - chi (t⁻¹ * ((H i)⁻¹ * H k) * t) = En (v i) (v k) := by
  intro v H
  have h : (H i)⁻¹ * H k = (v i)⁻¹ * v k := by
    unfold H
    rw [congrFun chart.2.2 i,congrFun chart.2.2 k]
    group
  exact ⟨h,by rw [h,(p4Q2PZ37BDJ_char 0).2.2.2.1]⟩

theorem p4Q2PZ37BGM_square (g h : G) :
    Chord g h ^ 2 = 2 * En g h := by
  have a := (le_abs_self _).trans (p4Q2PZ37AWJ_char_abs (g⁻¹*h))
  change Real.sqrt (2 - 2 * chi (g⁻¹*h)) ^ 2 = 2 * (1 - chi (g⁻¹*h))
  rw [Real.sq_sqrt (by linarith only [a] : 0 ≤ 2 - 2 * chi (g⁻¹*h))]
  ring

theorem p4Q2PZ37BGM_signed (v : Ix → G) (i k : Ix) (ne : i ≠ k) :
    Proj v (v i) - Proj v (v k) = DeltaE v i k := by
  rw [(p4Q2PZ37BGL_projection v i k ne).1]
  apply Finset.sum_congr rfl
  intro l _
  change _ = (1 - chi ((v k)⁻¹*v l)) - (1 - chi ((v i)⁻¹*v l))
  ring

theorem p4Q2PZ37BGM_response (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U : Cfg) (b : ℝ) (i k : Ix) (ne : i ≠ k) :
    |DiffK e p b i k U| ≤ 2 * |b * DeltaE (Six U p j) i k| := by
  let v := Six U p j
  change |(∫ V, chi (IH V (p i)) ∂(SK b (Singleton.singleton e) U)) - (∫ V, chi (IH V (p k)) ∂(SK b (Singleton.singleton e) U))| ≤ _
  rw [p4Q2PZ37BGL_observe e p j chart U b i,p4Q2PZ37BGL_observe e p j chart U b k]
  exact (p4Q2PZ37BGK_same v (v i) (v k) b).trans_eq
    (congrArg (fun z : ℝ => 2 * |b * z|) (p4Q2PZ37BGM_signed v i k ne))

theorem p4Q2PZ37BGM_low (b a D : ℝ) (ha : 0 < a) (hd : 0 < D) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ (v : Ix → G) (i k : Ix), i ≠ k →
      |Low v (v i) b N - Low v (v k) b N| ≤ 2 * |b * DeltaE v i k| + a*D := by
  obtain ⟨N,hN,ht⟩ := p4Q2PZ37BGK_uniform b a (D/2) ha (by positivity)
  refine ⟨N,hN,?_⟩
  intro v i k ne
  have h : |Resp v (v i) b - Resp v (v k) b| ≤ 2 * |b * DeltaE v i k| := by
    rw [← p4Q2PZ37BGM_signed v i k ne]
    exact p4Q2PZ37BGK_same v (v i) (v k) b
  have h1 := ht v (v i)
  rw [abs_sub_comm] at h1
  exact (abs_sub_le _ (Resp v (v i) b) _).trans ((add_le_add h1
    ((abs_sub_le _ (Resp v (v k) b) _).trans (add_le_add h (ht v (v k))))).trans_eq (by ring))


theorem p4Q2PZ37BGM_cont (p : IP) (j : Fin 4) :
    Continuous (fun U : Cfg => Stap U p j) := by
  fin_cases j <;> simp <;> fun_prop

theorem p4Q2PZ37BGM_rms (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (g h : Cfg → G) (hg : Continuous g) (hh : Continuous h) :
    Integrable (fun U => Chord (g U) (h U)) μ ∧
    (∫ U, Chord (g U) (h U) ∂μ) ≤ Real.sqrt (2 * ∫ U, En (g U) (h U) ∂μ) := by
  let d := fun U => Chord (g U) (h U)
  let f := fun U => En (g U) (h U)
  have hc : Continuous (fun U => chi ((g U)⁻¹*h U)) :=
    p4Q2PZ37AWJ_char_cont.comp (hg.inv.mul hh)
  have hd : Continuous d := (continuous_const.sub (continuous_const.mul hc)).sqrt
  have hf : Continuous f := continuous_const.sub hc
  have idd : Integrable d μ := hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iff' : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨idd,?_⟩
  let m := ∫ U, d U ∂μ
  have hle : (∫ U, (2*m)*d U ∂μ) ≤ ∫ U, 2*f U + m^2 ∂μ := by
    refine integral_mono (idd.const_mul _) ((iff'.const_mul _).add (integrable_const _)) ?_
    intro U
    change (2*m)*d U ≤ 2*f U + m^2
    have he : d U ^ 2 = 2*f U := p4Q2PZ37BGM_square _ _
    nlinarith only [he,sq_nonneg (d U - m)]
  rw [integral_add (iff'.const_mul _) (integrable_const _),integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul] at hle
  change 2*m*m ≤ 2*(∫ U, f U ∂μ) + m^2 at hle
  change m ≤ Real.sqrt (2*(∫ U, f U ∂μ))
  exact Real.le_sqrt_of_sq_le (by linarith only [hle])

theorem p4Q2PZ37BGM_mean (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j)
    (b : ℝ) (i k : Ix) (ne : i ≠ k) :
    |∫ U, DiffK e p b i k U ∂μ| ≤ (∫ U, |DiffK e p b i k U| ∂μ) ∧
    (∫ U, |DiffK e p b i k U| ∂μ) ≤
      8 * |b| * Real.sqrt (2 * ∫ U, En (Six U p j i) (Six U p j k) ∂μ) := by
  obtain ⟨hi,hr⟩ := p4Q2PZ37BGM_rms μ _ _ (p4Q2PZ37BGM_cont (p i) (j i))
    (p4Q2PZ37BGM_cont (p k) (j k))
  refine ⟨abs_integral_le_integral_abs,?_⟩
  have h : (∫ U, |DiffK e p b i k U| ∂μ) ≤
      ∫ U, 8 * |b| * Chord (Six U p j i) (Six U p j k) ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hi.const_mul _) (Filter.Eventually.of_forall fun U => p4Q2PZ37BGL_adjacent e p j chart U b i k ne)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))

theorem p4Q2PZ37BGM_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, |F l| ≤ C * Real.exp (-((2*m)*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (β : ℝ)
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (u v : Ix), Chart e p j ∧ u ≠ v ∧
        (∑ k ∈ s, if b k = l then F k else 0) = (∫ U, DiffK e p β u v U ∂μ) ∧
        8 * |β| * Real.sqrt (2 * ∫ U, En (Six U p j u) (Six U p j v) ∂μ) ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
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
    · obtain ⟨e,p,j,u,v,hc,ne,eq,hp⟩ := near l hl h
      rw [eq]
      exact ((p4Q2PZ37BGM_mean μ e p j hc β u v ne).1.trans
        (p4Q2PZ37BGM_mean μ e p j hc β u v ne).2).trans hp
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^3)).trans_eq (by ring)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_based
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_loop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_signed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_low
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_rms
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGM_row
