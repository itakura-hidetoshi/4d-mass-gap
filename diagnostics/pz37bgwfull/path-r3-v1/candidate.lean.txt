import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralFiniteHaarPathAveragedSuppressionV5_PZ37BGV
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
set_option maxHeartbeats 3000000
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


local notation "Perm4" => Equiv.Perm (Fin 4)
local notation "Bits" => (Fin 4 → Bool)
local notation "Un" => integerHypercubicUnit
local notation "Position" => (fun (σ : Perm4) (b : Bits) (x : Site) =>
  (fun j => ite (b (Equiv.symm σ j) = true) (-x (Equiv.symm σ j)) (x (Equiv.symm σ j)) : Site))
local notation "Offset" => (fun (σ : Perm4) (b : Bits) (i : Fin 4) =>
  ite (b i = true) (-Un (σ i)) (0 : Site))
local notation "Move" => (fun (σ : Perm4) (b : Bits) (e : IE) =>
  ((Position σ b (Prod.fst e) + Offset σ b (Prod.snd e), σ (Prod.snd e)) : IE))
local notation "Field" => (fun (σ : Perm4) (b : Bits) (U : Cfg) (e : IE) =>
  ite (b (Prod.snd e) = true) ((U (Move σ b e))⁻¹) (U (Move σ b e)))
local notation "Area" => (fun (σ : Perm4) (b : Bits) (D : Finset IE) =>
  Finset.image (Move σ b) D)

local notation "RootE" => (((0 : Site), (0 : Fin 4)) : IE)
local notation "Fan" => (fun i : Ix =>
  ((ite (Prod.snd i = true) (-Un (Fin.succ (Prod.fst i))) (0 : Site),
    Subtype.mk ((0 : Fin 4), Fin.succ (Prod.fst i)) (Fin.succ_pos (Prod.fst i))) : IP))
local notation "Slot" => (fun i : Ix => ite (Prod.snd i = true) (2 : Fin 4) (0 : Fin 4))
local notation "Flag" => (fun (c : Bool) (d : Fin 4) => ite (d = 0) false c)
local notation "FlipIx" => (fun (τ : Equiv.Perm (Fin 3)) (c : Bool) (i : Ix) =>
  ((τ (Prod.fst i), ite (c = true) (Bool.not (Prod.snd i)) (Prod.snd i)) : Ix))


local notation "Single" => p4Q2PZ37AYY_single
local instance bgwProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball
local notation "Obs" => C(Cfg, ℝ)

local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "T2" => p4Q2PZ37BAA_semigroup
local notation "Embed" => p4Q2PZ37BAY_inclusion
local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "Pair" => (fun (b : ℝ) (t : NNReal) (S : Finset IE) (A : Cfg) (f g : Obs) =>
  ⟪I2[Single b S A] g, T2 b S A (t : ℝ) (I2[Single b S A] f)⟫_ℝ)

local notation "Hil[" μ "]" => (Lp ℝ (2 : ℝ≥0∞) μ)
local notation "DT(" n ")" => ((1/2 : ℝ) ^ (n : ℕ))
local notation "Q(" T "," x "," n ")" =>
  (DT(n)⁻¹ * ⟪x,x - T (Real.toNNReal DT(n)) x⟫_ℝ)
local notation "Heat(" T "," x ")" => (⨆ n : ℕ, Q(T,x,n))
local notation "ReadAt" => (fun (r : IE ≃ IE) (U : Cfg) (l : IE) => U (r l))
local notation "Arm" => (fun (a : Ix × Fin 3) =>
  ite (Prod.snd (Prod.fst a) = true)
    (ite (Prod.snd a = 0) ((-Un (Fin.succ (Prod.fst (Prod.fst a))) + Un 0,Fin.succ (Prod.fst (Prod.fst a))) : IE)
     (ite (Prod.snd a = 1) ((-Un (Fin.succ (Prod.fst (Prod.fst a))),0) : IE)
       ((-Un (Fin.succ (Prod.fst (Prod.fst a))),Fin.succ (Prod.fst (Prod.fst a))) : IE)))
    (ite (Prod.snd a = 0) ((Un 0,Fin.succ (Prod.fst (Prod.fst a))) : IE)
     (ite (Prod.snd a = 1) ((Un (Fin.succ (Prod.fst (Prod.fst a))),0) : IE)
       ((0,Fin.succ (Prod.fst (Prod.fst a))) : IE))))
local notation "Foot" => (fun r : IE ≃ IE => Finset.image (fun a => r (Arm a)) Finset.univ)
local notation "MixCfg" => (fun (U V : Cfg) (s : Finset IE) (e : IE) => ite (e ∈ s) (V e) (U e))


local notation "Lift" => (fun (b : ℝ) (S : Finset IE) (A : Cfg) =>
  ContinuousMap.toLp (2 : ℝ≥0∞) (Single b S A) ℝ)
local notation "CStep" => (fun (b : ℝ) (f : C(Cfg,ℝ)) (e : IE) =>
  p4Q2PZ37AZS_refreshMap b (Singleton.singleton e : Finset IE) f)
local notation "Gen" => p4Q2PZ37AZU_generator
local notation "Residual" => (fun (b : ℝ) (f : Obs) (e : IE) => f - CStep b f e)
local notation "CostQ" => (fun (b : ℝ) (μ : Measure Cfg) [h : IsProbabilityMeasure μ] (f : Obs) (e : IE) =>
  ‖I2[μ] (Residual b f e)‖^2)
local notation "Mask" => (fun D : Finset IE => fun A : Cfg => Patch D A (fun _ => 1))
local notation "Ext" => (fun D : Finset IE => MeasurableSpace.comap (Mask D) (inferInstance : MeasurableSpace Cfg))

local notation "WordR" => (fun (c : Bool) (x y z : G) =>
  ite (c = true) (x⁻¹ * y⁻¹ * z) (x * y⁻¹ * z⁻¹))
local notation "WE" => (fun (p : IP) (U : Cfg) => 1 - chi (IH U p))
local notation "ShiftR" => (fun (r : IE ≃ IE) (x : Site) =>
  Finset.image (fun l : IE => (Prod.fst l + x,Prod.snd l)) (Foot r))

local notation "CoefS" => (fun (i k u : Ix) =>
  ite (k = u) (4 : ℝ) (ite (u ∈ Finset.erase (Finset.erase Finset.univ i) k) 1 0))
local notation "SideS" => (fun (r : IE ≃ IE) (i k u : Ix) (U : Cfg) =>
  SideE Fan Slot i k u (ReadAt r U))

local notation "WingsT" => (fun (d : Fin 3) =>
  Finset.image Arm (Finset.filter (fun a : Ix × Fin 3 => Prod.fst (Prod.fst a) ≠ d) Finset.univ))
local notation "FullT" => (Finset.image Arm Finset.univ)
local notation "InvT" => (fun (c : Bool) (x : G) => ite (c = true) x⁻¹ x)

local notation "IdxU" => (Ix × Fin 3)
local notation "OppU" => (fun (i k : Ix) => decide (Prod.snd i ≠ Prod.snd k))
local notation "MateU" => (fun (i k : Ix) (a : IdxU) =>
  ((FlipIx (Equiv.swap (Prod.fst i) (Prod.fst k)) (OppU i k) (Prod.fst a),Prod.snd a) : IdxU))
local notation "RankU" => (fun a : IdxU =>
  2 * Fin.val (Prod.fst (Prod.fst a)) + ite (Prod.snd (Prod.fst a) = true) 1 0)
local notation "PairsU" => (fun (i k : Ix) =>
  Finset.filter (fun a : IdxU => RankU a < RankU (MateU i k a)) Finset.univ)
local notation "ActiveU" => (fun (i k : Ix) =>
  Finset.filter (fun a : IdxU => MateU i k a ≠ a) Finset.univ)
local notation "AxisU" => (fun (i k : Ix) =>
  Equiv.swap (Fin.succ (Prod.fst i)) (Fin.succ (Prod.fst k)))
local notation "MarkU" => (fun (i k : Ix) => Flag (OppU i k))
local notation "StepsU" => (fun (i k : Ix) =>
  Finset.product (PairsU i k) (Finset.univ : Finset (Fin 3)))
local notation "LinkU" => (fun (i k : Ix) (a : IdxU × Fin 3) =>
  Arm (ite (Prod.snd a = 1) (MateU i k (Prod.fst a)) (Prod.fst a)))
local notation "AtU" => (fun (e : IE) (x : Site) => ((Prod.fst e + x,Prod.snd e) : IE))
local notation "HaarU" => p4Q2PZ37AYF_haar
local notation "SymU" => (fun (v : Ix → G) (g : G) (b : ℝ) (n : ℕ) (y : G) =>
  chi (y*g)*((b*Pot v y)^n / (Nat.factorial n : ℝ)))


set_option quotPrecheck false
local notation "GoodV" => (fun (D : Finset IE) (T : Cfg → Cfg) =>
  Continuous T ∧ ∀ A : Cfg, ∃ S : (↥D → G) → (↥D → G),
    MeasurePreserving S (HaarU D) (HaarU D) ∧ ∀ x, T (Patch D A x) = Patch D A (S x))
set_option quotPrecheck true
local notation "PairV" => (fun (e d : IE) (H : G × G → G × G) (U : Cfg) (l : IE) =>
  ite (l = e) (Prod.fst (H (U e,U d))) (ite (l = d) (Prod.snd (H (U e,U d))) (U l)))
local notation "FirstV" => (fun z : G × G => (Prod.fst z * Prod.snd z,Prod.snd z))
local notation "MidV" => (fun (c : Bool) (z : G × G) =>
  (Prod.fst z,InvT c (Prod.fst z * (Prod.snd z)⁻¹)))
local notation "LastV" => (fun (c : Bool) (z : G × G) =>
  (InvT c ((InvT c (Prod.snd z))⁻¹ * Prod.fst z),Prod.snd z))
local notation "BlockV" => (fun (e d : IE) (c : Bool) =>
  PairV e d (LastV c) ∘ (PairV e d (MidV c) ∘ PairV e d FirstV))
local notation "EndV" => (fun (i k : Ix) (a : IdxU) =>
  BlockV (Arm a) (Arm (MateU i k a)) (MarkU i k (Prod.snd (Arm a))))
local notation "DomV" => (fun (i k : Ix) => Finset.image Arm (ActiveU i k))
local notation "SwapV" => (fun (i k : Ix) => Field (AxisU i k) (MarkU i k))
local notation "RateV" => (fun (i k : Ix) (b : ℝ) =>
  Real.exp (2*(Finset.card (Inc (DomV i k)) : ℝ)*|b|))

theorem p4Q2PZ37BGW_anti (i k : Ix) (U : Cfg) :
    DeltaE (Six (SwapV i k U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k := by
  obtain ⟨ρ,inv,h1,h2,ht⟩ := p4Q2PZ37BGV_symmetry i k
  have r := p4Q2PZ37BGO_reindex k i _ ρ inv h2 h1 ht U
  change (∑ l ∈ (Finset.univ.erase k).erase i, En (Six (SwapV i k U) Fan Slot i)
    (Six (SwapV i k U) Fan Slot l)) = ∑ l ∈ (Finset.univ.erase k).erase i,
      En (Six U Fan Slot k) (Six U Fan Slot l) at r
  have he : (Finset.univ.erase k).erase i = (Finset.univ.erase i).erase k := by
    ext l
    simp only [Finset.mem_erase,and_left_comm]
  rw [he] at r
  rw [p4Q2PZ37BGN_split Fan Slot i k (SwapV i k U),p4Q2PZ37BGN_split Fan Slot i k U,
    p4Q2PZ37BGO_reindex i k _ ρ inv h1 h2 ht U]
  exact (congrArg (fun z => SideE Fan Slot i k i U - z) r).trans (neg_sub _ _).symm

theorem p4Q2PZ37BGW_cont (i k : Ix) :
    Continuous (SwapV i k) ∧ Continuous (fun U => DeltaE (Six U Fan Slot) i k) := by
  constructor
  · apply continuous_pi
    intro e
    by_cases h : MarkU i k e.2 = true
    · simp only [h, if_true]
      exact (continuous_apply _).inv
    · simp only [h]
      exact continuous_apply _
  · simp_rw [p4Q2PZ37BGN_split Fan Slot i k]
    exact (p4Q2PZ37BGN_side Fan Slot i k k).sub (p4Q2PZ37BGN_side Fan Slot i k i)

theorem p4Q2PZ37BGW_split (μ : Measure Cfg) [IsProbabilityMeasure μ] (i k : Ix)
    (mp : MeasurePreserving (SwapV i k) μ μ) (w : Obs) :
    let d := fun U => DeltaE (Six U Fan Slot) i k
    2 * (∫ U, w U * d U ∂μ) = ∫ U, (w U - w (SwapV i k U)) * d U ∂μ := by
  intro d
  obtain ⟨ct,cd⟩ := p4Q2PZ37BGW_cont i k
  have int (u : Cfg → ℝ) (h : Continuous u) : Integrable u μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iw : Integrable (fun U => w U * d U) μ := int _ (w.continuous.mul cd)
  have it : Integrable (fun U => w (SwapV i k U) * d U) μ :=
    int _ ((w.continuous.comp ct).mul cd)
  have anti (U : Cfg) : d (SwapV i k U) = -d U := p4Q2PZ37BGW_anti i k U
  have z : (∫ U, w U * d U ∂μ) = -(∫ U, w (SwapV i k U) * d U ∂μ) := by
    calc
      _ = ∫ U, w U * d U ∂(μ.map (SwapV i k)) := by rw [mp.map_eq]
      _ = ∫ U, w (SwapV i k U) * d (SwapV i k U) ∂μ :=
        integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact iw.aestronglyMeasurable)
      _ = _ := by simp_rw [anti,mul_neg]; rw [integral_neg]
  simp_rw [sub_mul]
  rw [integral_sub iw it]
  linarith only [z]

theorem p4Q2PZ37BGW_cs (μ : Measure Cfg) [IsProbabilityMeasure μ] (f g : Cfg → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ U, f U * g U ∂μ)^2 ≤ Mom μ f * Mom μ g := by
  let A := Mom μ f
  let B := ∫ U, f U * g U ∂μ
  let D := Mom μ g
  have ha : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have hd : 0 ≤ D := integral_nonneg (fun _ => sq_nonneg _)
  have int (u : Cfg → ℝ) (h : Continuous u) : Integrable u μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have q (x y : ℝ) : 2*x*y*B ≤ x^2*A + y^2*D := by
    have i1 := int (fun U => (f U)^2) (hf.pow 2)
    have i2 := int (fun U => (g U)^2) (hg.pow 2)
    have i3 := int (fun U => f U * g U) (hf.mul hg)
    unfold A B D
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _)]
    refine integral_mono (i3.const_mul _) ((i1.const_mul _).add (i2.const_mul _)) ?_
    intro U
    change 2*x*y*(f U*g U) ≤ x^2*(f U)^2 + y^2*(g U)^2
    linarith only [sq_nonneg (x*f U-y*g U)]
  change B^2 ≤ A*D
  rcases ha.eq_or_lt with h|h
  · have z := q (D+1) B
    rw [← h] at z ⊢
    linarith only [z,sq_nonneg B,mul_nonneg hd (sq_nonneg B)]
  · apply le_of_mul_le_mul_left _ h
    linarith only [q B A]

theorem p4Q2PZ37BGW_bound (μ : Measure Cfg) [IsProbabilityMeasure μ] (i k : Ix)
    (mp : MeasurePreserving (SwapV i k) μ μ) (w : Obs) :
    let d := fun U => DeltaE (Six U Fan Slot) i k
    4 * (∫ U, w U * d U ∂μ)^2 ≤ Mom μ (fun U => w U - w (SwapV i k U)) * Mom μ d := by
  intro d
  obtain ⟨ct,cd⟩ := p4Q2PZ37BGW_cont i k
  have h := p4Q2PZ37BGW_cs μ (fun U => w U - w (SwapV i k U)) d
    (w.continuous.sub (w.continuous.comp ct)) cd
  have z := p4Q2PZ37BGW_split μ i k mp w
  change 2 * (∫ U, w U * d U ∂μ) = ∫ U, (w U - w (SwapV i k U)) * d U ∂μ at z
  rw [← z,mul_pow,show (2 : ℝ)^2 = 4 by norm_num] at h
  exact h

theorem p4Q2PZ37BGW_heat (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧
      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧
      (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧
      ∀ (J : Finset IE) (w : Obs), Local J w → ∀ i k : Ix,
        Mom μ (fun U => w U - w (SwapV i k U)) ≤ (384/95)*Heat(T,I2[μ] w) ∧
        (∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ)^2 ≤
          (96/95)*Heat(T,I2[μ] w)*Mom μ (fun U => DeltaE (Six U Fan Slot) i k) := by
  obtain ⟨μ,hp,D,T,hi,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,hh⟩ := p4Q2PZ37BGP_heat beta hb
  refine ⟨μ,hp,D,T,hi,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,?_⟩
  intro J w hw i k
  have mp : MeasurePreserving (SwapV i k) μ μ :=
    p4Q2PZ37BDB_invariant beta hb μ hi (AxisU i k) (MarkU i k)
  have v : Mom μ (fun U => w U - w (SwapV i k U)) ≤ (384/95)*Heat(T,I2[μ] w) := by
    linarith only [(hh J w hw).2 _ mp]
  refine ⟨v,?_⟩
  have q : 0 ≤ Mom μ (fun U => DeltaE (Six U Fan Slot) i k) := integral_nonneg (fun _ => sq_nonneg _)
  have z := (p4Q2PZ37BGW_bound μ i k mp w).trans (mul_le_mul_of_nonneg_right v q)
  linarith only [z]

theorem p4Q2PZ37BGW_paths (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k)
    (mp : MeasurePreserving (SwapV i k) μ μ) (w : Obs) (loc : Local FullT w) :
    let f : Obs := ⟨SideE Fan Slot i k k,p4Q2PZ37BGN_side Fan Slot i k k⟩
    4*(∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ)^2 ≤
      (((StepsU i k).card : ℝ) * ∑ t ∈ StepsU i k, 4 * RateV i k b * CostQ b μ w (LinkU i k t)) *
      ((if i.2 = k.2 then 18 else 27) *
      ∑ t ∈ StepsU i k, 4 * Real.exp ((if i.2 = k.2 then 112 else 144)*|b|) *
        CostQ b μ f (LinkU i k t)) := by
  intro f
  have v := p4Q2PZ37BGV_path b μ hi i k ne w loc
  exact (p4Q2PZ37BGW_bound μ i k mp w).trans (mul_le_mul v
    (p4Q2PZ37BGV_exchange b μ hi i k ne) (integral_nonneg (fun _ => sq_nonneg _))
    ((integral_nonneg (fun _ => sq_nonneg _)).trans v))

theorem p4Q2PZ37BGW_block {α : Type} (s : Finset α) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (i k : Ix) (w : α → Obs) :
    let d := fun U => DeltaE (Six U Fan Slot) i k
    (∑ l ∈ s, ((∫ U, w l U * SideE Fan Slot i k k U ∂μ) -
      (∫ U, w l U * SideE Fan Slot i k i U ∂μ))) =
      ∫ U, (∑ l ∈ s, w l U) * d U ∂μ := by
  intro d
  have int (l : α) (j : Ix) : Integrable (fun U => w l U * SideE Fan Slot i k j U) μ :=
    ((w l).continuous.mul (p4Q2PZ37BGN_side Fan Slot i k j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have it (l : α) : Integrable (fun U => w l U * d U) μ :=
    ((w l).continuous.mul (p4Q2PZ37BGW_cont i k).2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [Finset.sum_mul]
  have line (t : Finset α) : (∫ U, ∑ l ∈ t, w l U * d U ∂μ) =
      ∑ l ∈ t, ∫ U, w l U * d U ∂μ := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have ct : Continuous (fun U => ∑ l ∈ t, w l U * d U) := by
        have cd : Continuous d := (p4Q2PZ37BGW_cont i k).2
        fun_prop
      have jt := ct.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
      simp only [Finset.sum_insert ha]
      rw [integral_add (it a) jt,ih]
  rw [line]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_sub (int l k) (int l i)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun U => by
    change w l U * SideE Fan Slot i k k U - w l U * SideE Fan Slot i k i U = w l U * d U
    rw [← mul_sub]
    exact congrArg (fun x => w l U * x) (p4Q2PZ37BGN_split Fan Slot i k U).symm

theorem p4Q2PZ37BGW_upper (v : Ix → G) (g : G) (b : ℝ) :
    (∫ y : G, (1 - chi (y*g)) * Wt v b y ∂DH) / Part v b ≤ Real.exp (|b| * 6) := by
  obtain ⟨hc,hb,hz⟩ := p4Q2PZ37BGI_six v
  obtain ⟨_,_,bot⟩ := p4Q2PZ37BGI_normalizer (Pot v) 6 b hc hb hz
  have pos : 0 < Part v b := lt_of_lt_of_le zero_lt_one bot
  have cc : Continuous (fun y : G => chi (y*g)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  have cw : Continuous (Wt v b) := (continuous_const.mul hc).rexp
  let a := Real.exp (|b| * 6)
  have lo : (∫ y : G, (1 - chi (y*g)) * Wt v b y ∂DH) ≤ a := by
    have ia := cc.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
    have e : (∫ y : G, (1 - chi (y*g))*a ∂DH) = a := by
      simp_rw [sub_mul,one_mul]
      rw [integral_sub (integrable_const a) (ia.mul_const a),p4Q2PZ37BGG_haar,
        integral_const,probReal_univ,one_smul,sub_zero]
    have ca : Continuous (fun y : G => (1 - chi (y*g))*a) := (continuous_const.sub cc).mul continuous_const
    have cb : Continuous (fun y : G => (1 - chi (y*g))*Wt v b y) := (continuous_const.sub cc).mul cw
    refine le_trans (integral_mono (cb.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ca.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun y => ?_)) e.le
    have t : |b * Pot v y| ≤ |b| * 6 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg b)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp t).2)
      (sub_nonneg.mpr (abs_le.mp (p4Q2PZ37AWJ_char_abs _)).2)
  exact (div_le_iff₀ pos).mpr (lo.trans (le_mul_of_one_le_right (Real.exp_pos _).le bot))

theorem p4Q2PZ37BGW_wilson (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (q : IP) :
    Real.exp (-(12*|b|)) ≤ (∫ U, WE q U ∂μ) ∧ (∫ U, WE q U ∂μ) ≤ Real.exp (|b| * 6) := by
  refine ⟨p4Q2PZ37BGT_wilson b μ hi q,?_⟩
  let e := IR q 0
  obtain ⟨p,j,hp⟩ := p4Q2PZ37BGL_chart e
  have hc : Continuous (WE q) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont q))
  have h := p4Q2PZ37BBZ_integrate b {e} μ (WE q)
    (by rw [hi {e}]; exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hi {e}] at h
  rw [h.2]
  let a := Real.exp (|b| * 6)
  have eq : (∫ _U : Cfg, a ∂μ) = a := by rw [integral_const,probReal_univ,one_smul]
  refine le_trans (integral_mono h.1 (integrable_const a) (fun U => ?_)) eq.le
  change (∫ V, WE q V ∂(SK b {e} U)) ≤ a
  rw [p4Q2PZ37BGL_kernel e p j hp U b (WE q) hc]
  have hh (y : G) : WE q (Put U e y) = 1 - chi (y * Stap U q 0) :=
    congrArg (fun t : ℝ => 1-t) (p4Q2PZ37BGL_face U q 0 y)
  simp_rw [hh]
  exact p4Q2PZ37BGW_upper (Six U p j) (Stap U q 0) b

theorem p4Q2PZ37BGW_limit (b : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (b n) S ∘ₘ μ n = μ n) (q : ℕ → IP)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => ∫ U, WE (q n) U ∂(μ n)) atTop (𝓝 1) := by
  have hl : Tendsto (fun n => Real.exp (-(12*|b n|))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((Real.continuous_exp.tendsto _).comp (hb.abs.const_mul 12).neg)
  have hu : Tendsto (fun n => Real.exp (|b n| * 6)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((Real.continuous_exp.tendsto _).comp (hb.abs.mul_const 6))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => (p4Q2PZ37BGW_wilson _ _ (hi n) (q n)).1)
    (fun n => (p4Q2PZ37BGW_wilson _ _ (hi n) (q n)).2)

theorem p4Q2PZ37BGW_cov (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j)
    (i k : Ix) (ne : i ≠ k) (ε : ℝ) (he : ε ≤ 1)
    (hi : (∫ U, WE (p i) U ∂μ) ≤ ε) (hk : (∫ U, WE (p k) U ∂μ) ≤ ε)
    (u : Cfg → ℝ) (hu : Continuous u) (c L : ℝ) (hc : 0 < c) (bu : Mom μ u ≤ c)
    (witness : L*c ≤ (∫ U, u U * (WE (p i) U + WE (p k) U - 2*ε) ∂μ)^2) :
    let x := WE (p i)
    let y := WE (p k)
    L ≤ CrossE μ x x ε + CrossE μ y y ε + 2*CrossE μ x y ε ∧
    Mom μ (fun U => DeltaE (Six U p j) i k) ≤
      128*ε - 64*ε^2 - 16*L := by
  intro x y
  have cw (l : Ix) : Continuous (WE (p l)) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (p l)))
  have hi' (u v : Ix) : Integrable (fun U => (WE (p u) U - ε)*(WE (p v) U - ε)) μ :=
    (((cw u).sub continuous_const).mul ((cw v).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq : Mom μ (fun U => x U + y U - 2*ε) =
      CrossE μ x x ε + CrossE μ y y ε + 2*CrossE μ x y ε := by
    have ii : Integrable (fun U => (x U - ε)*(x U - ε) + (y U - ε)*(y U - ε)) μ :=
      (hi' i i).add (hi' k k)
    rw [← integral_add (hi' i i) (hi' k k),← integral_const_mul,
      ← integral_add ii ((hi' i k).const_mul 2)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun U => by dsimp [x,y]; ring
  have ct : Continuous (fun U => x U + y U - 2*ε) := ((cw i).add (cw k)).sub continuous_const
  have low : L ≤ Mom μ (fun U => x U + y U - 2*ε) := by
    apply le_of_mul_le_mul_right _ hc
    rw [mul_comm (Mom μ (fun U => x U + y U - 2*ε)) c]
    exact witness.trans ((p4Q2PZ37BGW_cs μ u _ hu ct).trans
      (mul_le_mul_of_nonneg_right bu (integral_nonneg (fun _ => sq_nonneg _))))
  rw [eq] at low
  refine ⟨low,(p4Q2PZ37BGV_cov μ e p j chart i k ne ε he hi hk).trans ?_⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left low (by norm_num)) _

theorem p4Q2PZ37BGW_entropy (μ : Measure Cfg) [IsProbabilityMeasure μ] (i k : Ix)
    (mp : MeasurePreserving (SwapV i k) μ μ) (w : Obs)
    (a b q R L D : ℝ) (ha : 0 < a) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < R) (hl : 0 < L) (hd : 0 < D)
    (budget : Mom μ (fun U => w U - w (SwapV i k U)) * Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤ 4*q)
    (gap : Real.log 4 + 2*Real.log L + Real.log R + 2*Real.log |b| - 2*Real.log a - Real.log D ≤
        -Real.log q) :
    b^2 * (∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ)^2 * (4*L^2*R) ≤ a^2 * D := by
  have z := (p4Q2PZ37BGW_bound μ i k mp w).trans budget
  have x : (∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ)^2 ≤ q := by linarith only [z]
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x (sq_nonneg b))
    (by positivity)) ((p4Q2PZ37BGU_entropy a b q R L D ha hb hq hr hl hd).mpr gap)

theorem p4Q2PZ37BGW_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (β : ℝ) (hb : |β| ≤ 1/6912) (r : ℕ) (u v c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (rate : 3*((2*m)*a) ≤ 7/23040) (pref : max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ)) ≤ C)
    (mix : ∀ l ∈ s, ∃ n : ℕ, (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) ≤ 3 * (n : ℝ) ∧ |F l| ≤ u*v ∧
      (r < n → |F l| ≤ c * Real.exp (-(7/23040 : ℝ)*((n-r : ℕ) : ℝ))))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (j k : Ix) (w : Obs),
        Mom μ (fun U => w U - w (SwapV j k U)) * Mom μ (fun U => DeltaE (Six U Fan Slot) j k) ≤
          4*(a*C*Real.exp (-(m*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))^2 ∧
        (∑ p ∈ s, if b p = l then F p else 0) = ∫ U, w U * DeltaE (Six U Fan Slot) j k ∂μ)
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (_stay : ∀ k ∈ s, b k ∈ s) (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    (∑ l ∈ s, a^3 * Real.exp ((m/2*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) *
      |∑ k ∈ s, if b k = l then F k else 0|) ≤ a*C*(A+2/(m/2))^3 := by
  refine p4Q2PZ37BGR_row s i F b a m C ha hC β hb r u v c hu hv rate pref mix ?_ far _stay A haA hm
  intro l hl h
  obtain ⟨j,k,w,budget,eq⟩ := near l hl h
  have mp : MeasurePreserving (SwapV j k) μ μ :=
    p4Q2PZ37BDB_invariant β hb μ hi (AxisU j k) (MarkU j k)
  have z := (p4Q2PZ37BGW_bound μ j k mp w).trans budget
  rw [← eq] at z
  refine ⟨1,|∑ k ∈ s, if b k = l then F k else 0| / 324,zero_le_one,?_,?_⟩
  · exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [show 324 * (1:ℝ) * (|∑ k ∈ s, if b k = l then F k else 0| / 324) =
      |∑ k ∈ s, if b k = l then F k else 0| by ring,sq_abs]
    linarith only [z]

theorem p4Q2PZ37BGW_tuned (a b R L D : ℕ → ℝ) (K : ℝ)
    (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (b n) S ∘ₘ μ n = μ n) (q : ℕ → IP)
    (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ᶠ n in atTop, 1 ≤ |b n|)
    (hr : ∀ᶠ n in atTop, Real.exp (12*|b n|) ≤ R n)
    (hl : ∀ᶠ n in atTop, 1 ≤ L n) (hd : ∀ᶠ n in atTop, D n ≤ K) :
    ∀ᶠ n in atTop, a n^2 * D n < b n^2 * (∫ U, WE (q n) U ∂(μ n)) * (4*L n^2*R n) :=
  p4Q2PZ37BGU_tuned a b (fun n => ∫ U, WE (q n) U ∂(μ n)) R L D K ha hb
    (Filter.Eventually.of_forall fun n => p4Q2PZ37BGT_wilson _ _ (hi n) (q n)) hr hl hd

theorem p4Q2PZ37BGW_two (b : ℝ) (hb : |b| ≤ 1/6912) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (w : Obs)
    (c r q : ℝ) (bd : ∀ U, |w U - c| ≤ r) (hr : 0 < r)
    (hq : Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤ q)
    (nz : (∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ) ≠ 0) :
    let M := ∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ
    let V := Mom μ (fun U => w U - w (SwapV i k U))
    max (-2 * Real.log r - Real.log q) (-Real.log (V*q/4)) ≤ -Real.log (M^2) := by
  intro M V
  have mp : MeasurePreserving (SwapV i k) μ μ :=
    p4Q2PZ37BDB_invariant b hb μ hi (AxisU i k) (MarkU i k)
  have v : 0 ≤ V := integral_nonneg (fun _ => sq_nonneg _)
  have z := (p4Q2PZ37BGW_bound μ i k mp w).trans (mul_le_mul_of_nonneg_left hq v)
  have h : M^2 ≤ V*q/4 := by linarith only [z]
  exact max_le (p4Q2PZ37BGV_exponent b hb μ hi i k w w.continuous c r bd hr q hq nz)
    (neg_le_neg (Real.log_le_log (sq_pos_of_ne_zero nz) h))

theorem p4Q2PZ37BGW_link (v : Ix → G) (g : G) (b c : ℝ) :
    Real.exp (-(12*|b|))/4 ≤
      (∫ y : G, (c - chi (y*g))^2 * Wt v b y ∂DH) / Part v b := by
  obtain ⟨hc,hb,hz⟩ := p4Q2PZ37BGI_six v
  obtain ⟨_,top,bot⟩ := p4Q2PZ37BGI_normalizer (Pot v) 6 b hc hb hz
  have pos : 0 < Part v b := lt_of_lt_of_le zero_lt_one bot
  have cc : Continuous (fun y : G => chi (y*g)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  have cw : Continuous (Wt v b) := (continuous_const.mul hc).rexp
  let a := Real.exp (-(|b| * 6))
  have mean : (∫ y : G, (c - chi (y*g))^2 ∂DH) = 1/4+c^2 := by
    have ii := cc.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
    have jj := (cc.pow 2).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
    have eq (y : G) : (c - chi (y*g))^2 = (chi (y*g))^2 - chi (y*g)*(2*c) + c^2 := by ring
    simp_rw [eq]
    have ik : Integrable (fun y : G => chi (y*g)*(2*c)) DH := ii.mul_const (2*c)
    have ij : Integrable (fun y : G => (chi (y*g))^2 - chi (y*g)*(2*c)) DH := jj.sub ik
    rw [integral_add ij (integrable_const (c^2)),
      integral_sub jj ik,p4Q2PZ37BGH_diagonal,p4Q2PZ37BGG_haar,
      integral_const,probReal_univ,one_smul,sub_zero]
  have ca : Continuous (fun y : G => (c - chi (y*g))^2) := (continuous_const.sub cc).pow 2
  have lo : (∫ y : G, (c - chi (y*g))^2 * a ∂DH) ≤
      ∫ y : G, (c - chi (y*g))^2 * Wt v b y ∂DH := by
    refine integral_mono ((ca.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((ca.mul cw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun y => ?_)
    have t : |b * Pot v y| ≤ |b| * 6 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg b)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp t).1) (sq_nonneg _)
  rw [integral_mul_const,mean] at lo
  apply (le_div_iff₀ pos).mpr
  refine (mul_le_mul_of_nonneg_left top (div_nonneg (Real.exp_pos _).le (by norm_num))).trans
    (le_trans ?_ lo)
  have e : Real.exp (-(12*|b|)) * Real.exp (|b| * 6) = a := by
    rw [← Real.exp_add,show -(12*|b|)+|b| * 6 = -(|b| * 6) by ring]
  linarith only [e,mul_nonneg (sq_nonneg c) (show 0 ≤ a from (Real.exp_pos _).le)]

theorem p4Q2PZ37BGW_variance (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (c : ℝ) :
    Real.exp (-(12*|b|))/4 ≤ Mom μ (fun U => WE (Fan i) U + WE (Fan k) U - c) := by
  have sep : ∀ x y : Ix, x ≠ y → ∀ j : Fin 4, IR (Fan y) j ≠ IR (Fan x) 1 := by decide +kernel
  let e := IR (Fan i) 1
  obtain ⟨p,j,hp⟩ := p4Q2PZ37BGL_chart e
  let f := fun U => (WE (Fan i) U + WE (Fan k) U - c)^2
  have cw (l : Ix) : Continuous (WE (Fan l)) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (Fan l)))
  have hc : Continuous f := (((cw i).add (cw k)).sub continuous_const).pow 2
  have h := p4Q2PZ37BBZ_integrate b {e} μ f
    (by rw [hi {e}]; exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hi {e}] at h
  change _ ≤ ∫ U, f U ∂μ
  rw [h.2]
  let a := Real.exp (-(12*|b|))/4
  have eq : (∫ _U : Cfg, a ∂μ) = a := by rw [integral_const,probReal_univ,one_smul]
  refine eq.ge.trans (integral_mono (integrable_const a) h.1 (fun U => ?_))
  change a ≤ (∫ V, f V ∂(SK b {e} U))
  rw [p4Q2PZ37BGL_kernel e p j hp U b f hc]
  have hh (y : G) : f (Put U e y) = (1 + WE (Fan k) U - c - chi (y * Stap U (Fan i) 1))^2 := by
    have fixed : WE (Fan k) (Put U e y) = WE (Fan k) U := by
      simp [p4Q2PZ37AYE_holonomy,e,sep i k ne]
    unfold f
    rw [fixed]
    have face : WE (Fan i) (Put U e y) = 1 - chi (y * Stap U (Fan i) 1) :=
      congrArg (fun t : ℝ => 1-t) (p4Q2PZ37BGL_face U (Fan i) 1 y)
    rw [face]
    ring
  simp_rw [hh]
  exact p4Q2PZ37BGW_link (Six U p j) (Stap U (Fan i) 1) b _

theorem p4Q2PZ37BGW_transfer (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, |F l| ≤ C * Real.exp (-((2*m)*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (j k : Ix) (w : Obs) (R P H : ℝ), MeasurePreserving (SwapV j k) μ μ ∧
        (∑ x ∈ s, if b x = l then F x else 0) =
          (∫ U, w U * DeltaE (Six U Fan Slot) j k ∂μ) + R ∧
        Mom μ (fun U => w U - w (SwapV j k U)) * Mom μ (fun U => DeltaE (Six U Fan Slot) j k) ≤
          4*(a*P*Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))^2 ∧
        |R| ≤ a*H*Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ∧ 0 ≤ P ∧ P + H ≤ C)
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (stay : ∀ k ∈ s, b k ∈ s) (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    (∀ l ∈ s, |(∑ k ∈ s, if b k = l then F k else 0)| ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) ∧
    a^3 * |∑ k ∈ s, F k| ≤ a*C*(A+2/m)^3 := by
  have bound (l : Fin 3 → ℤ) (hl : l ∈ s) :
      |(∑ k ∈ s, if b k = l then F k else 0)| ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) := by
    rcases le_or_gt (Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) a with h | h
    · have eq : (∑ k ∈ s, if b k = l then F k else 0) = F l := by
        rw [Finset.sum_eq_single_of_mem l hl]
        · exact if_pos ((far l hl h l hl).2 rfl)
        · intro k hk ne
          exact if_neg (fun e => ne ((far l hl h k hk).1 e))
      rw [eq]
      exact p4Q2PZ37BGF_tail _ C m a _ hC (mix l hl) h
    · obtain ⟨j,k,w,R,P,H,mp,eq,vq,rem,hp,cap⟩ := near l hl h
      have z := (p4Q2PZ37BGW_bound μ j k mp w).trans vq
      have y : |∫ U, w U * DeltaE (Six U Fan Slot) j k ∂μ| ≤ a*P*Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [sq_abs]
        linarith only [z]
      rw [eq]
      refine (abs_add_le _ _).trans ((add_le_add y rem).trans ?_)
      rw [← add_mul,← mul_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap ha.le) (Real.exp_pos _).le
  refine ⟨bound,?_⟩
  rw [p4Q2PZ37BGF_balance s F b stay]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity : 0 ≤ a^3)).trans ?_
  rw [Finset.mul_sum]
  refine p4Q2PZ37BGC_row s a A m ha haA hm i _ (a*C) (mul_nonneg ha.le hC) ?_
  intro l hl
  exact (mul_le_mul_of_nonneg_left (bound l hl) (by positivity : 0 ≤ a^3)).trans_eq (by ring)

theorem p4Q2PZ37BGW_floor (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (ε : ℝ) :
    let x := WE (Fan i)
    let y := WE (Fan k)
    (Real.exp (-(12*|b|))/4 - CrossE μ x x ε - CrossE μ y y ε)/2 ≤ CrossE μ x y ε := by
  intro x y
  have cw (l : Ix) : Continuous (WE (Fan l)) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (Fan l)))
  have hi' (u v : Ix) : Integrable (fun U => (WE (Fan u) U - ε)*(WE (Fan v) U - ε)) μ :=
    (((cw u).sub continuous_const).mul ((cw v).sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq : Mom μ (fun U => x U + y U - 2*ε) =
      CrossE μ x x ε + CrossE μ y y ε + 2*CrossE μ x y ε := by
    have ii : Integrable (fun U => (x U - ε)*(x U - ε) + (y U - ε)*(y U - ε)) μ :=
      (hi' i i).add (hi' k k)
    rw [← integral_add (hi' i i) (hi' k k),← integral_const_mul,
      ← integral_add ii ((hi' i k).const_mul 2)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun U => by dsimp [x,y]; ring
  have h : Real.exp (-(12*|b|))/4 ≤ Mom μ (fun U => x U + y U - 2*ε) :=
    p4Q2PZ37BGW_variance b μ hi i k ne (2*ε)
  rw [eq] at h
  linarith only [h]

theorem p4Q2PZ37BGW_mixed {ι : Type*} (t : Finset ι) (n : ℕ)
    (code : ι → Fin n → Fin 3 × Bool) (inj : Set.InjOn code ↑t)
    (β B a H u : ℝ) (hB : 0 < B) (hb : |β| ≤ B) (ha : 0 < a) (hH : 0 ≤ H) (hu : 0 ≤ u)
    (g : G) (v : Fin 3 × Bool → G) (c : ι → ℝ) (hc : ∀ j ∈ t, |c j| ≤ H*u)
    (gap : Real.log ((6 : ℝ)^n) - Real.log a ≤ Real.log (n.factorial : ℝ) - Real.log (B^n))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (i k : Ix)
    (mp : MeasurePreserving (SwapV i k) μ μ) (w : Obs) (P : ℝ) (hp : 0 ≤ P)
    (vq : Mom μ (fun U => w U - w (SwapV i k U)) * Mom μ (fun U => DeltaE (Six U Fan Slot) i k)
      ≤ 4*(a*P*u)^2) :
    |(∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ) + (∑ j ∈ t, ((β^n / (n.factorial : ℝ)) *
      (∫ y : G, chi (y*g) * (∏ i : Fin n, chi (y*v (code j i))) ∂DH)) * c j)| ≤ a*(P+H)*u := by
  have z := (p4Q2PZ37BGW_bound μ i k mp w).trans vq
  have y : |∫ U, w U * DeltaE (Six U Fan Slot) i k ∂μ| ≤ a*P*u := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [z]
  have r := p4Q2PZ37BGG_residual t n code inj β B a H u hB hb ha hH hu g v c hc gap
  exact (abs_add_le _ _).trans ((add_le_add y r).trans_eq (by ring))

theorem p4Q2PZ37BGW_odd (b : ℝ) (hb : |b| ≤ 1/6912) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (N : ℕ)
    (w : Cfg → ℝ) (sym : ∀ U, w (SwapV i k U) = w U)
    (meas : AEStronglyMeasurable (fun U => w U *
      (Low (Six U Fan Slot) (Six U Fan Slot k) b N - Low (Six U Fan Slot) (Six U Fan Slot i) b N)) μ) (f : Obs) :
    let g := fun U => w U *
      (Low (Six U Fan Slot) (Six U Fan Slot k) b N - Low (Six U Fan Slot) (Six U Fan Slot i) b N)
    let d := fun U => DeltaE (Six U Fan Slot) i k
    4*((∫ U, f U * d U ∂μ) + (∫ U, g U ∂μ))^2 ≤
      Mom μ (fun U => f U - f (SwapV i k U)) * Mom μ d := by
  intro g d
  have zero : (∫ U, g U ∂μ) = 0 := (p4Q2PZ37BGV_odd b hb μ hi i k N w sym meas).2
  rw [zero,add_zero]
  exact p4Q2PZ37BGW_bound μ i k (p4Q2PZ37BDB_invariant b hb μ hi (AxisU i k) (MarkU i k)) f

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_anti
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_cs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_heat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_paths
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_cov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_tuned
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_link
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGW_odd
