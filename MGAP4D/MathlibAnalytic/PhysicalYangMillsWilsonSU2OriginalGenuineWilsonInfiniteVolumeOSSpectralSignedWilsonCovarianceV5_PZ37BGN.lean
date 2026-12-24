import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralRelativeWilsonLoopEnergyRowsV5_PZ37BGM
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


local notation "SideE" => (fun (p : Ix → IP) (j : Ix → Fin 4) (i k u : Ix) (U : Cfg) =>
  ∑ l ∈ Finset.erase (Finset.erase Finset.univ i) k, En (Six U p j u) (Six U p j l))
local notation "Mom" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) =>
  ∫ U, (f U)^2 ∂μ)
local notation "CrossE" => (fun (μ : Measure Cfg) (f g : Cfg → ℝ) (c : ℝ) =>
  ∫ U, (f U - c)*(g U - c) ∂μ)

theorem p4Q2PZ37BGN_gauge (x y g h : G) :
    En (x*g*y) (x*h*y) = En g h := by
  have a := p4Q2PZ37BGM_square (x*g*y) (x*h*y)
  rw [p4Q2PZ37BGL_shared] at a
  linarith only [a,p4Q2PZ37BGM_square g h]

theorem p4Q2PZ37BGN_side (p : Ix → IP) (j : Ix → Fin 4) (i k u : Ix) :
    Continuous (SideE p j i k u) := by
  let F := fun (l : Ix) (U : Cfg) => En (Six U p j u) (Six U p j l)
  have hc (l : Ix) : Continuous (F l) :=
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp
      ((p4Q2PZ37BGM_cont (p u) (j u)).inv.mul (p4Q2PZ37BGM_cont (p l) (j l))))
  have hs (s : Finset Ix) : Continuous (fun U => ∑ l ∈ s, F l U) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (continuous_const : Continuous (fun _ : Cfg => (0 : ℝ)))
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hc a).add ih
  exact hs ((Finset.univ.erase i).erase k)

theorem p4Q2PZ37BGN_split (p : Ix → IP) (j : Ix → Fin 4) (i k : Ix) (U : Cfg) :
    DeltaE (Six U p j) i k = SideE p j i k k U - SideE p j i k i U := by
  let v := Six U p j
  let s := (Finset.univ.erase i).erase k
  change (∑ l ∈ s, (En (v k) (v l) - En (v i) (v l))) =
    (∑ l ∈ s, En (v k) (v l)) - (∑ l ∈ s, En (v i) (v l))
  rw [Finset.sum_sub_distrib]

theorem p4Q2PZ37BGN_swap (p : Ix → IP) (j : Ix → Fin 4) (i k : Ix)
    (T : Cfg → Cfg) (x y : Cfg → G)
    (hk : ∀ U, Six (T U) p j k = x U * Six U p j i * y U)
    (rest : ∀ U, ∀ l ∈ (Finset.univ.erase i).erase k,
      Six (T U) p j l = x U * Six U p j l * y U) (U : Cfg) :
    SideE p j i k k (T U) = SideE p j i k i U := by
  apply Finset.sum_congr rfl
  intro l hl
  exact (congrArg₂ (fun g h : G => En g h) (hk U) (rest U l hl)).trans
    (p4Q2PZ37BGN_gauge _ _ _ _)

theorem p4Q2PZ37BGN_mean (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (p : Ix → IP) (j : Ix → Fin 4) (i k : Ix) (T : Cfg → Cfg)
    (ht : MeasurePreserving T μ μ)
    (swap : ∀ U, SideE p j i k k (T U) = SideE p j i k i U) :
    (∫ U, SideE p j i k k U ∂μ) = (∫ U, SideE p j i k i U ∂μ) ∧
    (∫ U, DeltaE (Six U p j) i k ∂μ) = 0 := by
  let f := SideE p j i k k
  let g := SideE p j i k i
  have hf : Continuous f := p4Q2PZ37BGN_side p j i k k
  have hg : Continuous g := p4Q2PZ37BGN_side p j i k i
  have h : (∫ U, f U ∂μ) = ∫ U, g U ∂μ := by
    calc
      _ = ∫ U, f U ∂(Measure.map T μ) := by rw [ht.map_eq]
      _ = ∫ U, f (T U) ∂μ := integral_map ht.measurable.aemeasurable hf.measurable.aestronglyMeasurable
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall swap)
  refine ⟨h,?_⟩
  have he : (fun U => DeltaE (Six U p j) i k) = fun U => f U - g U :=
    funext (p4Q2PZ37BGN_split p j i k)
  rw [he,integral_sub (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),h,sub_self]

theorem p4Q2PZ37BGN_cov (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g) (c : ℝ) :
    Mom μ (fun U => f U - g U) =
      CrossE μ f f c + CrossE μ g g c - 2 * CrossE μ f g c := by
  let a := fun U => f U - c
  let b := fun U => g U - c
  have ha : Continuous a := hf.sub continuous_const
  have hb : Continuous b := hg.sub continuous_const
  have ia : Integrable (fun U => a U * a U) μ := (ha.mul ha).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ib : Integrable (fun U => b U * b U) μ := (hb.mul hb).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ic : Integrable (fun U => a U * b U) μ := (ha.mul hb).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  change (∫ U, (f U - g U)^2 ∂μ) = (∫ U, a U*a U ∂μ) + (∫ U, b U*b U ∂μ) -
    2 * (∫ U, a U*b U ∂μ)
  have iab : Integrable (fun U => a U * a U + b U * b U) μ := ia.add ib
  have i2 : Integrable (fun U => 2 * (a U * b U)) μ := ic.const_mul 2
  rw [← integral_add ia ib,← integral_const_mul,← integral_sub iab i2]
  apply integral_congr_ae
  filter_upwards with U
  change (f U - g U)^2 = a U*a U + b U*b U - 2*(a U*b U)
  unfold a b
  ring

theorem p4Q2PZ37BGN_identity (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (p : Ix → IP) (j : Ix → Fin 4) (i k : Ix) (c : ℝ) :
    let f := SideE p j i k k
    let g := SideE p j i k i
    Mom μ (fun U => DeltaE (Six U p j) i k) =
      CrossE μ f f c + CrossE μ g g c - 2 * CrossE μ f g c := by
  intro f g
  have he : (fun U => DeltaE (Six U p j) i k) = fun U => f U - g U :=
    funext (p4Q2PZ37BGN_split p j i k)
  exact (congrArg (fun h : Cfg → ℝ => Mom μ h) he).trans
    (p4Q2PZ37BGN_cov μ f g (p4Q2PZ37BGN_side p j i k k) (p4Q2PZ37BGN_side p j i k i) c)

theorem p4Q2PZ37BGN_budget (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (p : Ix → IP) (j : Ix → Fin 4) (i k : Ix) (c r : ℝ) :
    let f := SideE p j i k k
    let g := SideE p j i k i
    Mom μ (fun U => DeltaE (Six U p j) i k) ≤ r^2 ↔
      CrossE μ f f c + CrossE μ g g c - r^2 ≤ 2 * CrossE μ f g c := by
  intro f g
  have h : Mom μ (fun U => DeltaE (Six U p j) i k) =
      CrossE μ f f c + CrossE μ g g c - 2 * CrossE μ f g c :=
    p4Q2PZ37BGN_identity μ p j i k c
  constructor <;> intro ht <;> linarith only [ht,h]

theorem p4Q2PZ37BGN_rms (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f : Cfg → ℝ) (hf : Continuous f) :
    Integrable (fun U => |f U|) μ ∧
    (∫ U, |f U| ∂μ) ≤ Real.sqrt (Mom μ f) := by
  have hi := hf.abs.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hsq : Continuous (fun U => (f U)^2) := by fun_prop
  have hs := hsq.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  refine ⟨hi,?_⟩
  let m := ∫ U, |f U| ∂μ
  have hle : (∫ U, (2*m)*|f U| ∂μ) ≤ ∫ U, (f U)^2 + m^2 ∂μ := by
    refine integral_mono (hi.const_mul _) (hs.add (integrable_const _)) ?_
    intro U
    change (2*m)*|f U| ≤ (f U)^2 + m^2
    nlinarith only [sq_abs (f U),sq_nonneg (|f U| - m)]
  rw [integral_add hs (integrable_const _),integral_const_mul,integral_const,probReal_univ,one_smul] at hle
  change 2*m*m ≤ (∫ U, (f U)^2 ∂μ) + m^2 at hle
  change m ≤ Real.sqrt (∫ U, (f U)^2 ∂μ)
  exact Real.le_sqrt_of_sq_le (by linarith only [hle])

theorem p4Q2PZ37BGN_response (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j)
    (b : ℝ) (i k : Ix) (ne : i ≠ k) :
    (∫ U, |DiffK e p b i k U| ∂μ) ≤
      2 * |b| * Real.sqrt (Mom μ (fun U => DeltaE (Six U p j) i k)) := by
  let f := fun U => DeltaE (Six U p j) i k
  have hf : Continuous f := by
    have he : f = fun U => SideE p j i k k U - SideE p j i k i U :=
      funext (p4Q2PZ37BGN_split p j i k)
    rw [he]
    exact (p4Q2PZ37BGN_side p j i k k).sub (p4Q2PZ37BGN_side p j i k i)
  obtain ⟨hi,hr⟩ := p4Q2PZ37BGN_rms μ f hf
  have hp (U : Cfg) : |DiffK e p b i k U| ≤ 2 * |b| * |f U| := by
    refine (p4Q2PZ37BGM_response e p j chart U b i k ne).trans_eq ?_
    change 2 * |b * f U| = 2 * |b| * |f U|
    rw [abs_mul,← mul_assoc]
  have h : (∫ U, |DiffK e p b i k U| ∂μ) ≤ ∫ U, 2 * |b| * |f U| ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (hi.const_mul _) (Filter.Eventually.of_forall hp)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr (by positivity))

theorem p4Q2PZ37BGN_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, |F l| ≤ C * Real.exp (-((2*m)*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (β : ℝ)
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (u v : Ix), Chart e p j ∧ u ≠ v ∧
        (∑ k ∈ s, if b k = l then F k else 0) = (∫ U, DiffK e p β u v U ∂μ) ∧
        2 * |β| * Real.sqrt (Mom μ (fun U => DeltaE (Six U p j) u v)) ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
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
      exact (abs_integral_le_integral_abs.trans
        (p4Q2PZ37BGN_response μ e p j hc β u v ne)).trans hp
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^3)).trans_eq (by ring)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_side
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_cov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_rms
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGN_row
