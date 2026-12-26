import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralAutomaticPeriodicCutIteratedAngleV1_PZ37BHX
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
import Mathlib.MeasureTheory.Integral.Pi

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
local instance bhyProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "RatioX" => (fun (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) (U : Cfg) =>
  IW b D (T U) / IW b D U)
local notation "LossX" => (fun (b : ℝ) (μ : Measure Cfg) (D : Finset IE) (T : Cfg → Cfg)
  (f : Obs) (e : IE) => ∫ U, max (1 - RatioX b D T U) 0 * (Residual b f e (T U))^2 ∂μ)
local notation "BillX" => (fun (b : ℝ) (μ : Measure Cfg) [h : IsProbabilityMeasure μ]
  (D : Finset IE) (P Q : Cfg → Cfg) (f : Obs) (e : IE) =>
  4 * CostQ b μ f e + 2 * (LossX b μ D P f e + LossX b μ D Q f e))
local notation "TermX" => (fun (μ : Measure Cfg) (i k : Ix) (w : Obs) =>
  (∫ U, w U * SideE Fan Slot i k k U ∂μ) - (∫ U, w U * SideE Fan Slot i k i U ∂μ))
local notation "GridX" => (Fin 3 → ℤ)
set_option quotPrecheck false
local notation "DistX" => (fun (l i : GridX) =>
  (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))
set_option quotPrecheck true
local notation "DecayX" => (fun (l i : GridX) (m a : ℝ) => Real.exp (-(m*a)*DistX l i))

local notation "KeysX" => (Ix × Ix)
local notation "SubX" => (fun (s : Finset ℕ) (p : ℕ → KeysX) (q : KeysX) =>
  Finset.filter (fun n => p n = q) s)
local notation "GroupX" => (fun (s : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (q : KeysX) =>
  ∑ n ∈ SubX s p q, w n)

set_option quotPrecheck false
local notation "NearX" => (fun (μ : Measure Cfg) (M a C u : ℝ) =>
  ∃ (t : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (L : KeysX → ℝ) (R H : ℝ),
    M = (∑ n ∈ t, TermX μ (Prod.fst (p n)) (Prod.snd (p n)) (w n)) + R ∧
    (∀ q, 0 ≤ L q) ∧
    (∀ q : KeysX, MeasurePreserving (SwapV (Prod.fst q) (Prod.snd q)) μ μ ∧
      ∃ g : Cfg → ℝ, (∀ U, g (SwapV (Prod.fst q) (Prod.snd q) U) = g U) ∧
        ∀ U, |(GroupX t p w q) U - g U| ≤ a*(L q*u)) ∧
    |R| ≤ a*H*u ∧ 12*(∑ q, L q) + H ≤ C)
set_option quotPrecheck true
set_option quotPrecheck false
local notation "RowX" => (fun (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX) (a m : ℝ) =>
  ∑ l ∈ s, a^3 * Real.exp ((m/2*a)*DistX l i) * |∑ k ∈ s, if b k = l then F k else 0|)
set_option quotPrecheck true

local notation "TouchY" => (fun (D : Finset IE) (e : IE) =>
  Finset.filter (fun p => e ∈ Finset.image (IR p) Finset.univ) (Inc D))
local notation "SumY" => (fun (S : Finset IP) (U : Cfg) => ∑ p ∈ S, WE p U)
local notation "GapY" => (fun (v : Ix → G) (x : G) => 6 - Pot v x)
local notation "AvgY" => (fun (v : Ix → G) (b : ℝ) =>
  (∫ y : G, GapY v y * Wt v b y ∂DH) / Part v b)
local notation "BumpY" => (fun (t : ℝ) (y : G) =>
  min 1 (max 0 (t - Real.sqrt (2 - 2 * chi y))))


local notation "CoordZ" => (fun (x : G) (k : Fin 4) => chi (Quat k*x))
local notation "KZ" => (fun b : ℝ => Real.log (2*b*(9*b)^4))
local notation "ErrZ" => (fun b : ℝ => (6 + KZ b)/b)
local notation "AnchorZ" => (fun (v : Ix → G) (i : Ix) => ∑ l : Ix, En (v i) (v l))

local notation "RadA" => (fun v : Ix → G => Real.sqrt (∑ i : Ix, ∑ j : Ix, chi ((v i)⁻¹*v j)))
local notation "MinA" => (fun v : Ix → G => 6 - RadA v)
local notation "CA" => ((2 : ℝ) + 24 * Real.exp 1)
local notation "WA" => (fun (t : ℝ) (y : G) => Real.exp (t * chi y))

local notation "BoxB" => (fun (D : Finset IE) (b : ℝ) (x : Subtype (fun e : IE => e ∈ D) → G) =>
  ∏ i : Subtype (fun e : IE => e ∈ D), BumpY (1/b) (x i))
local notation "EdgeB" => (fun D : Finset IE =>
  Finset.filter (fun p => ¬ Finset.image (IR p) Finset.univ ⊆ D) (Inc D))
local notation "BoundB" => (fun (D : Finset IE) (b : ℝ) =>
  (Finset.card (Inc D) : ℝ) * (8*(1/b)^2) + 2*(Finset.card (EdgeB D) : ℝ))
local notation "FreeB" => (fun (D : Finset IE) (b : ℝ) =>
  b*BoundB D b + (Finset.card D : ℝ)*KZ b)
local notation "JumpB" => (fun (D : Finset IE) (T : Cfg → Cfg) (U : Cfg) =>
  SumY (Inc D) (T U) - SumY (Inc D) U)
local notation "LoadB" => (fun (b : ℝ) (μ : Measure Cfg) [h : IsProbabilityMeasure μ]
  (i k : Ix) (P Q : IdxU → Fin 3 → Cfg → Cfg) (f : Obs) (z : IdxU × Fin 3) =>
  BillX b μ (DomV i k) (P (Prod.fst z) (Prod.snd z)) (Q (Prod.fst z) (Prod.snd z)) f (LinkU i k z))
local notation "VolB" => (fun (μ : Measure Cfg) (b : ℝ) =>
  128*((∫ U, MinA (Six U Fan Slot) ∂μ) + CA/b))

local notation "FiberB" => (fun (s : Finset GridX) (b : GridX → GridX) (l : GridX) =>
  Finset.filter (fun k => b k = l) s)
local notation "IndexB" => (fun (s : Finset GridX) (b : GridX → GridX) (l : GridX) (c : GridX → ℕ) =>
  Finset.image c (FiberB s b l))
local notation "TermB" => (fun (μ : Measure Cfg) (p : ℕ → KeysX) (w : ℕ → Obs) (n : ℕ) =>
  ∫ U, w n U * DeltaE (Six U Fan Slot) (Prod.fst (p n)) (Prod.snd (p n)) ∂μ)

local notation "ZD" => (fun (b : ℝ) (D : Finset IE) (U : Cfg) =>
  Real.exp (b*(SumY (Inc D) U - 2*(Finset.card (Inc D) : ℝ))))
local notation "DD" => (fun (i k : Ix) (U : Cfg) => DeltaE (Six U Fan Slot) i k)
local notation "FitD" => (fun (μ : Measure Cfg) (f z : Cfg → ℝ) =>
  (∫ U, f U * z U ∂μ) / Mom μ z)
local notation "ErrD" => (fun (μ : Measure Cfg) (f z : Cfg → ℝ) (U : Cfg) =>
  f U - FitD μ f z * z U)
local notation "PriceD" => (fun (β : ℝ) (μ : Measure Cfg) (i k : Ix) (f : Obs) =>
  Real.sqrt (Mom μ (ErrD μ f (ZD β (DomV i k))) * Mom μ (DD i k)))
local notation "RestD" => (fun (μ : Measure Cfg) (F : GridX → ℝ) (c : GridX → ℕ)
  (p : ℕ → KeysX) (w : ℕ → Obs) (k : GridX) => F k - TermB μ p w (c k))
local notation "BillD" => (fun (β : ℝ) (μ : Measure Cfg) (s : Finset GridX)
  (F : GridX → ℝ) (b : GridX → GridX) (l : GridX) (c : GridX → ℕ)
  (p : ℕ → KeysX) (w : ℕ → Obs) =>
  (∑ q : KeysX, PriceD β μ (Prod.fst q) (Prod.snd q) (GroupX (IndexB s b l c) p w q)) +
    |∑ k ∈ FiberB s b l, RestD μ F c p w k|)


local notation "PE" => (fun (r : Cfg → ℝ) (T : Cfg → Cfg) (f : Cfg → ℝ) (U : Cfg) =>
  (f U + r U*f (T U))/(1+r U))
local notation "CE" => (fun (r : Cfg → ℝ) (T : Cfg → Cfg) (f : Cfg → ℝ) (U : Cfg) =>
  (r U*(f U + f (T U)))/(1+r U))
local notation "DE" => (fun (r : Cfg → ℝ) (T : Cfg → Cfg) (f : Cfg → ℝ) (U : Cfg) =>
  (f U - r U*f (T U))/(1+r U))
local notation "BareE" => (fun (β : ℝ) (D : Finset IE) (p : IP) (U : Cfg) =>
  WE p U * (1-ZD β D U))
local notation "PhiE" => (fun (μ : Measure Cfg) (i k : Ix) (f : Cfg → ℝ) =>
  ∫ U, f U * DD i k U ∂μ)
local notation "LossE" => (fun (μ : Measure Cfg) (r : Cfg → ℝ) (T : Cfg → Cfg)
  (f : Cfg → ℝ) (i k : Ix) => Real.sqrt (Mom μ (DE r T f) * Mom μ (DD i k)))

local notation "RateC" => (fun b : ℝ => 8*(1/b)^2 + (2/3)*KZ b/b)

local notation "CubeC" => (fun n : ℕ => Fintype.piFinset (fun _ : Fin 4 => Finset.Ico (0 : ℤ) (n : ℤ)))
local notation "LinksC" => (fun n : ℕ => Finset.product (CubeC n) (Finset.univ : Finset (Fin 4)))
local notation "FreeH" => (fun (D : Finset IE) (b s : ℝ) =>
  b*BoundB D s + (Finset.card D : ℝ)*KZ s)
local notation "RateH" => (fun b s : ℝ => 8*(1/s)^2 + (2/3)*KZ s/b)
local notation "NodeH" => (IP × Ix)
local notation "FluxH" => (fun (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix)
    (w : ℕ → ℝ) (z : NodeH) =>
    ∑ e ∈ S, ((ite ((p e,i e) = z) (w e) 0) - (ite ((p e,j e) = z) (w e) 0)))
local notation "NetH" => (fun (μ : Measure Cfg) (S : Finset ℕ) (p : ℕ → IP)
    (i j : ℕ → Ix) (w : ℕ → ℝ) =>
    ∑ e ∈ S, w e * PhiE μ (i e) (j e) (WE (p e)))
local notation "CostH" => (fun b : ℝ => 16*Real.sqrt (RateC b*(6*RateC b+CA/b)))


local notation "RI" => (fun b : ℝ => RateH b (Real.sqrt (24*b/5)))
local notation "CI" => (fun b : ℝ => 16*Real.sqrt (RI b*(6*RI b+CA/b)))
local notation "NodesI" => (fun (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) =>
  Finset.image (fun e => (p e,i e)) S ∪ Finset.image (fun e => (p e,j e)) S)
local notation "SideI" => (fun (μ : Measure Cfg) (p : IP) (i j : Ix) (w : ℝ) =>
  (∫ U, (w*WE p U)*SideE Fan Slot i j j U ∂μ) -
    (∫ U, (w*WE p U)*SideE Fan Slot i j i U ∂μ))
local notation "BlockI" => (fun (μ : Measure Cfg) (S : Finset ℕ) (p : ℕ → IP)
    (i j : ℕ → Ix) (w : ℕ → ℝ) => ∑ e ∈ S, SideI μ (p e) (i e) (j e) (w e))
local notation "FlowI" => (Ix → Ix → ℝ)
local notation "DivI" => (fun (F : FlowI) (u : Ix) => (∑ v : Ix, F u v) - ∑ v : Ix, F v u)
local notation "CutI" => (fun (F : FlowI) (u v : Ix) => (DivI F u - DivI F v)/12)
local notation "CyclesI" => (fun (F : FlowI) (u v : Ix) => F u v - CutI F u v)
local notation "MatrixI" => (fun (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix)
    (w : ℕ → ℝ) (q : IP) (u v : Ix) =>
    ∑ e ∈ S, ite ((p e,i e) = (q,u)) (ite (j e = v) (w e) 0) 0)


local notation "EdgesJ" => Finset (Ix × Ix)
local notation "PotJ" => (Ix → ℝ)
local notation "GradJ" => (fun (A : EdgesJ) (f : PotJ) (u v : Ix) =>
  ite ((u,v) ∈ A) (f u-f v) 0)
local notation "LapJ" => (fun (A : EdgesJ) (f : PotJ) => DivI (GradJ A f))
local notation "NormJ" => (fun F : FlowI => ∑ u : Ix, ∑ v : Ix, F u v ^ 2)
local notation "SqJ" => (fun f : PotJ => ∑ u : Ix, f u ^ 2)
set_option quotPrecheck false
local notation "OnJ" => (fun (A : EdgesJ) (F : FlowI) => ∀ u v : Ix, (u,v) ∉ A → F u v = 0)
local notation "GapJ" => (fun (A : EdgesJ) (c : ℝ) =>
  ∀ f : PotJ, c * NormJ (GradJ A f) ≤ SqJ (LapJ A f))
set_option quotPrecheck true

local notation "WingK" => (fun (μ : Measure Cfg) (p : IP) (i j u : Ix) =>
  ∫ U, WE p U * SideE Fan Slot i j u U ∂μ)
local notation "RawK" => (fun (μ : Measure Cfg) (S : Finset ℕ) (p : ℕ → IP)
    (i j : ℕ → Ix) (a b : ℕ → ℝ) => ∑ e ∈ S,
    (a e * WingK μ (p e) (i e) (j e) (j e) - b e * WingK μ (p e) (i e) (j e) (i e)))
local notation "ErrK" => (fun (μ : Measure Cfg) (S : Finset ℕ) (p : ℕ → IP)
    (i j : ℕ → Ix) (a b : ℕ → ℝ) => ∑ e ∈ S, (a e-b e)/2 *
    (WingK μ (p e) (i e) (j e) (j e) + WingK μ (p e) (i e) (j e) (i e)))
local notation "MaskK" => (fun F : FlowI =>
    Finset.filter (fun z : Ix × Ix => F (Prod.fst z) (Prod.snd z) ≠ 0) Finset.univ)
local notation "GainK" => (fun (β : ℝ) (μ : Measure Cfg) (p : IP) (i j : Ix) (T : Cfg → Cfg) =>
    Mom μ (CE (RatioX β (DomV i j) T) T (BareE β (DomV i j) p)))
local notation "PriceK" => (fun (β : ℝ) (μ : Measure Cfg) (p : IP) (i j : Ix) (T : Cfg → Cfg) =>
    ite (i = j) (0:ℝ) (12*Real.exp (-β*(ite (Prod.snd i = Prod.snd j) 56 72)) +
      Real.sqrt ((Mom μ (BareE β (DomV i j) p)-GainK β μ p i j T)*(128*(6*RI β+CA/β)))))


local notation "HeatL" => (fun (β : ℝ) (U : Cfg) =>
  Real.exp (3*β) * Part (Six U Fan Slot) (β/2) / Part (Six U Fan Slot) β)
local notation "SumL" => (fun U : Cfg => ∑ i : Ix, WE (Fan i) U)

local notation "CostL" => (fun (β : ℝ) (μ : Measure Cfg) (S : Finset ℕ)
    (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ) (o : Ix) (T : Ix → Cfg → Cfg) =>
    ∑ z ∈ NodesI S p i j, |FluxH S p i j w z| *
      PriceK β μ (Prod.fst z) (Prod.snd z) o (T (Prod.snd z)))

local notation "QM" => (fun t : ℝ => ∫ y : G, Real.exp (-(t*(1-chi y))) ∂DH)
local notation "DM" => (fun (b : ℝ) (U : Cfg) => Real.exp (b/2*MinA (Six U Fan Slot)))

local notation "LN" => (fun t : ℝ => Real.log (QM t))
local notation "CN" => Real.exp (24*(18*CA+1))

local notation "VO" => (fun L : ℕ => Fin 4 → ZMod L)
local notation "EO" => (fun L : ℕ => VO L × Fin 4)
local notation "UpO" => (fun (L : ℕ) (x : VO L) (i d : Fin 4) =>
  x d + ite (d = i) 1 0)
local notation "MirO" => (fun (L : ℕ) (k : Fin 4) (h : ZMod L) (x : VO L) (d : Fin 4) =>
  ite (d = k) (h+h-x d) (x d))
local notation "BaseO" => (fun (L : ℕ) (k : Fin 4) (h : ZMod L) (x : VO L) =>
  MirO L k h (UpO L x k))
local notation "TurnO" => (fun (L : ℕ) (k : Fin 4) (h : ZMod L) (U : EO L → G) (e : EO L) =>
  ite (Prod.snd e = k) ((U (BaseO L k h (Prod.fst e),k))⁻¹)
    (U (MirO L k h (Prod.fst e),Prod.snd e)))
local notation "FaceO" => (fun (L : ℕ) (U : EO L → G) (x : VO L) (i j : Fin 4) =>
  U (x,i) * U (UpO L x i,j) * (U (UpO L x j,i))⁻¹ * (U (x,j))⁻¹)
local notation "GaugeO" => (fun (L : ℕ) (g : VO L → G) (U : EO L → G) (e : EO L) =>
  g (Prod.fst e) * U e * (g (UpO L (Prod.fst e) (Prod.snd e)))⁻¹)

local notation "LineO" => (fun (L : ℕ) (x : VO L) (n : ℕ) (i : Fin 4) =>
  ite (i = 0) (n : ZMod L) (x i))
local notation "PathO" => (fun (L : ℕ) (U : EO L → G) (x : VO L) (n : ℕ) =>
  List.prod (List.map (fun m => U (LineO L x m,0)) (List.range n)))
local notation "PlaneP" => (Fin 6)
local notation "AxisP" => (![0,0,0,1,1,2] : Fin 6 → Fin 4)
local notation "SideP" => (![1,2,3,2,3,3] : Fin 6 → Fin 4)
local notation "HPi" => (fun (ι : Type) [Fintype ι] => Measure.pi fun _ : ι => DH)
local notation "TreeP" => (fun (L : ℕ) [NeZero L] (e : EO L) =>
  Prod.snd e = 0 ∧ ZMod.val (Prod.fst e 0) + 1 < L)
local notation "ArcP" => (fun (L : ℕ) (a : ZMod L) (n : ℕ) =>
  Finset.image (fun i : ℕ => a + (i : ZMod L)) (Finset.range n))

local notation "RQ" => (fun (L : ℕ) [NeZero L] => {e : EO L // ¬TreeP L e})
local notation "SQ" => (fun (L : ℕ) [NeZero L] =>
  Finset.filter (fun i : RQ L => Prod.snd (Subtype.val i) ≠ 0 ∧
    0 < ZMod.val (Prod.fst (Subtype.val i) 0)) Finset.univ)
local notation "FillQ" => (fun (L : ℕ) [NeZero L] (x : RQ L → G) (e : EO L) =>
  dite (¬TreeP L e) (fun h => x (Subtype.mk e h)) (fun _ => (1 : G)))
local notation "WQ" => (fun (L : ℕ) (U : EO L → G) (p : VO L × PlaneP) =>
  1-chi (FaceO L U (Prod.fst p) (AxisP (Prod.snd p)) (SideP (Prod.snd p))))
local notation "AQ" => (fun (L : ℕ) [NeZero L] (U : EO L → G) =>
  ∑ p : VO L × PlaneP, WQ L U p)
local notation "ZQ" => (fun (L : ℕ) [NeZero L] (t : ℝ) =>
  ∫ U, Real.exp (-(t*AQ L U)) ∂HPi (EO L))
local notation "ColQ" => (fun L : ℕ => Fin 3 → ZMod L)
local notation "RowQ" => (fun L : ℕ => Fin (L-1) × ColQ L × Fin 3)

local notation "ClosedQ" => (fun (L : ℕ) [NeZero L] (n : ℕ) (k : Fin 4) (s : Bool)
    (e : EO L) => ite (s = true)
      (ite (Prod.snd e = k) (ZMod.val (Prod.fst e k) < n) (ZMod.val (Prod.fst e k) ≤ n))
      (n ≤ ZMod.val (Prod.fst e k) ∨ (Prod.snd e ≠ k ∧ ZMod.val (Prod.fst e k) = 0)))
local notation "AllQ" => (fun (L : ℕ) (P : EO L → Prop) (x : VO L) (i j : Fin 4) =>
  P (x,i) ∧ P (UpO L x i,j) ∧ P (UpO L x j,i) ∧ P (x,j))
local notation "InQ" => (fun (L : ℕ) (P : EO L → Prop) (z : VO L × PlaneP) =>
  AllQ L P (Prod.fst z) (AxisP (Prod.snd z)) (SideP (Prod.snd z)))

local notation "EdgeR" => (fun (L : ℕ) (k : Fin 4) (e : EO L) =>
  ((ite (Prod.snd e = k) (BaseO L k 0 (Prod.fst e)) (MirO L k 0 (Prod.fst e)),Prod.snd e) : EO L))

local notation "LossR" => (fun (x y : Ix → ℝ) =>
  (8*(∑ i, ∑ j, (x i-y j)^2) +
   12*(∑ a : Fin 3, ((x (a,true)-x (a,false))^2+(y (a,true)-y (a,false))^2)))/120)
local notation "NormR" => (fun (x y : Ix → ℝ) => (∑ i, (x i)^2)+(∑ i, (y i)^2))

local notation "GRS" => (Bool × Ix)
local notation "RotS" => (fun (g : GRS) (i : Ix) =>
  ((Prod.fst (Prod.snd g) + ite (Prod.fst g = true) (-(Prod.fst i)) (Prod.fst i),
    Bool.xor (Prod.snd (Prod.snd g)) (Prod.snd i)) : Ix))
local notation "CompS" => (fun (g h : GRS) =>
  ((Bool.xor (Prod.fst g) (Prod.fst h),RotS g (Prod.snd h)) : GRS))
local notation "GenS" => (fun (i j : Ix) =>
  ((decide (Prod.fst i ≠ Prod.fst j),
    ite (Prod.fst i = Prod.fst j) (0 : Fin 3) (Prod.fst i + Prod.fst j),OppU i j) : GRS))

local notation "PairsS" => (Finset.filter (fun p : Ix × Ix => Prod.fst p ≠ Prod.snd p) Finset.univ)
local notation "StepS" => (fun (p : Ix × Ix) (g : GRS) => CompS (GenS (Prod.fst p) (Prod.snd p)) g)
local notation "FlipS" => (fun (i : Ix) => ((Prod.fst i,Bool.not (Prod.snd i)) : Ix))

local notation "InvH" => (fun g : GRS =>
  ((Prod.fst g,ite (Prod.fst g = true) (Prod.fst (Prod.snd g)) (-(Prod.fst (Prod.snd g))),
    Prod.snd (Prod.snd g)) : GRS))
local notation "BackH" => (fun (g : GRS) (a : IdxU) => ((RotS (InvH g) (Prod.fst a),Prod.snd a) : IdxU))
local notation "BitH" => (fun (g : GRS) (a : IdxU) =>
  ite (Prod.snd a = 1) false (Prod.snd (Prod.snd g)))
set_option quotPrecheck false
local notation "LawH" => (fun (T : GRS → Cfg → Cfg) =>
  (∀ g, GoodV FullT (T g)) ∧ (∀ U, T (false,0,false) U = U) ∧
  (∀ g h U, T g (T h U) = T (CompS g h) U))
set_option quotPrecheck true
local notation "ExH" => (fun (T : GRS → Cfg → Cfg) (p : Ix × Ix) =>
  T (GenS (Prod.fst p) (Prod.snd p)))

local notation "WH" => (fun (b : ℝ) (T : GRS → Cfg → Cfg) (U : Cfg) (g : GRS) =>
  IW b FullT (T g U))
local notation "AvgH" => (fun (b : ℝ) (T : GRS → Cfg → Cfg) (f : Cfg → ℝ) (U : Cfg) =>
  (∑ g, WH b T U g * f (T g U))/(∑ g, WH b T U g))
local notation "LossH" => (fun (b : ℝ) (T : GRS → Cfg → Cfg) (f : Cfg → ℝ) (U : Cfg) =>
  (∑ p ∈ PairsS, (f U - PE (RatioX b FullT (ExH T p)) (ExH T p) f U)^2)/30)

local notation "DifH" => (fun (w x : GRS → ℝ) (g h : GRS) =>
  (x g - (x g + w h/w g*x h)/(1+w h/w g))^2)
local notation "BalH" => (fun (w : GRS → ℝ) (E : ℝ) =>
  (∑ i : Ix, w (false,i)) ≤ E*(∑ i : Ix, w (true,i)) ∧
  (∑ i : Ix, w (true,i)) ≤ E*(∑ i : Ix, w (false,i)))

local notation "VarU" => (fun (b : ℝ) (μ : Measure Cfg) (T : GRS → Cfg → Cfg)
  (f : Cfg → ℝ) => Mom μ (fun U => f U-AvgH b T f U))
local notation "NextU" => (fun (b : ℝ) (T : GRS → Cfg → Cfg) (f : Cfg → ℝ) (p : Ix × Ix) =>
  PE (RatioX b FullT (ExH T p)) (ExH T p) f)

local notation "OddU" => (fun j : Fin 3 => ((true,j,false) : GRS))

local notation "DiffU" => (fun (a : Ix → G) (j : Fin 3) (p : Ix) =>
  Chord (a p) (a (j-Prod.fst p,Prod.snd p)))

local notation "TouchW" => (fun (L : ℕ) (x : VO L) (i j : Fin 4) (t : VO L) =>
  ((Set.univ : Set (Fin 4)) ⊆ (setOf fun d => x d = t d ∨ (d ≠ i ∧ d ≠ j ∧ x d = t d + 1))))
local notation "RefW" => (fun (L : ℕ) (k : Fin 4) (h : ZMod L) (x : VO L) (i j : Fin 4) =>
  ite (i = k ∨ j = k) (BaseO L k h x) (MirO L k h x))

set_option quotPrecheck false
local notation "FX" => (fun L : ℕ => VO L × PlaneP)
local notation "MX" => (fun L : ℕ => Finset (FX L))
local notation "RX" => (fun (L : ℕ) (k : Fin 4) (p : FX L) =>
  ((RefW L k 0 p.1 (AxisP p.2) (SideP p.2),p.2) : FX L))
local notation "PX" => (fun (L : ℕ) [NeZero L] (n : ℕ) (k : Fin 4) (s : Bool) =>
  InQ L (ClosedQ L n k s))
local notation "CopyX" => (fun {α : Type} [DecidableEq α] (R : α → α) (P : α → Prop)
  [DecidablePred P] (M : Finset α) => M.filter P ∪ (M.filter P).image R)
local notation "CoefX" => (fun {α : Type} [DecidableEq α] (M : Finset α) (p : α) =>
  if p ∈ M then (1/2 : ℝ) else 1)
local notation "BX" => (fun L : ℕ => VO L × (Fin 4 → Fin (L+1)))
local notation "VolX" => (fun (L : ℕ) (b : BX L) => ∏ d, (b.2 d).val)
local notation "OccX" => (fun (L : ℕ) (M : MX L) (t : VO L) =>
  ∃ p ∈ M, TouchW L p.1 (AxisP p.2) (SideP p.2) t)
local notation "ValidX" => (fun (L : ℕ) [NeZero L] (M : MX L) (b : BX L) =>
  ∀ t : VO L, (∀ d, (t d - b.1 d).val < (b.2 d).val) → OccX L M t)
local notation "BoxesX" => (fun (L : ℕ) [NeZero L] (M : MX L) =>
  Finset.univ.filter (ValidX L M))
local notation "RankX" => (fun (L : ℕ) [NeZero L] (M : MX L) =>
  (BoxesX L M).sup (VolX L))
local notation "TrX" => (fun (L : ℕ) (a : VO L) (p : FX L) => ((p.1-a,p.2) : FX L))
local notation "ActX" => (fun (L : ℕ) [NeZero L] (M : MX L) (U : EO L → G) =>
  ∑ p, CoefX M p * WQ L U p)
local notation "ZX" => (fun (L : ℕ) [NeZero L] (b : ℝ) (M : MX L) =>
  ∫ U, Real.exp (-(b * ActX L M U)) ∂HPi (EO L))
local notation "FreeX" => (fun (L : ℕ) [NeZero L] (b : ℝ) (M : MX L) =>
  Real.log (ZX L b M) - Real.log (ZX L b ∅))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "StripY" => (fun L : ℕ => (PlaneP × Fin L × Fin L) × (Fin L ⊕ Fin (L-1)))
local notation "RimY" => (fun L : ℕ => StripY L ⊕ (Fin 12 × Fin L × Fin L × Fin L))
local notation "FieldY" => (fun (L : ℕ) (D : Finset IE) (E : EO L ≃ ↥D) (x : ↥D → G) (e : EO L) => x (E e))
local notation "FracY" => (fun r : ℝ => (1-r)/(1+r))
local notation "AmpY" => (fun (b : ℝ) (i j : Ix) => Real.exp ((if i.2 = j.2 then 112 else 144)*|b|))
local notation "TailY" => (fun (f r : Cfg → ℝ) (t : ℝ) (U : Cfg) =>
  if t < |Real.log (r U)| then (f U)^2 else 0)
set_option quotPrecheck true

theorem p4Q2PZ37BHY_edge (L : ℕ) [NeZero L] (D : Finset IE) (E : EO L ≃ ↥D)
    (s t : Finset IP) (ds : Disjoint s t) (inc : Inc D = s ∪ t)
    (F : RimY L ≃ ↥t) (H : (↥s ⊕ StripY L) ≃ FX L)
    (inside : ∀ p ∈ s, ∀ j, IR p j ∈ D)
    (A : Cfg) (x : ↥D → G)
    (matchFace : ∀ p : ↥s, WE p.val (Patch D A x) = WQ L (FieldY L D E x) (H (.inl p))) :
    ∀ B : Cfg, ∃ (f : RimY L → ℝ) (g : StripY L → ℝ) (u : ℝ),
      SumY (Inc D) (Patch D B x) = u + ∑ i, f i ∧
      ActX L ∅ (FieldY L D E x) = u + ∑ i, g i ∧
      (∀ i, 0 ≤ f i ∧ f i ≤ 2) ∧ (∀ i, 0 ≤ g i ∧ g i ≤ 2) := by
  intro B
  let U := Patch D B x
  let V := FieldY L D E x
  have bd (q : G) : 0 ≤ 1-chi q ∧ 1-chi q ≤ 2 := by
    obtain ⟨a,b⟩ := abs_le.mp (p4Q2PZ37AWJ_char_abs q)
    constructor <;> linarith
  refine ⟨fun i => WE (F i).val U, fun i => WQ L V (H (.inr i)), SumY s U,?_,?_,
    fun _ => bd _,fun _ => bd _⟩
  · rw [inc]
    change (∑ p ∈ s ∪ t, WE p U) = (∑ p ∈ s, WE p U) + _
    rw [Finset.sum_union ds]
    apply congrArg ((∑ p ∈ s, WE p U) + ·)
    exact (Finset.sum_attach t (fun i => WE i U)).symm.trans
      (Equiv.sum_comp F (fun i => WE i.val U)).symm
  · have eq : ActX L ∅ V = ∑ p, WQ L V p := by simp
    rw [eq,← Equiv.sum_comp H (WQ L V),Fintype.sum_sum_type]
    apply congrArg (· + ∑ i : StripY L, WQ L V (H (.inr i)))
    refine Eq.trans ?_ (Finset.sum_attach s (fun i => WE i U))
    apply Finset.sum_congr rfl
    intro p _
    exact (matchFace p).symm.trans (p4Q2PZ37BHS_interior D x A B p.val (inside _ p.property))

theorem p4Q2PZ37BHY_pull (L : ℕ) [NeZero L] (D : Finset IE) (E : EO L ≃ ↥D)
    (b : ℝ) (M : MX L) :
    (∫ x, Real.exp (-(b * ActX L M (FieldY L D E x))) ∂HaarU D) = ZX L b M := by
  have mp : MeasurePreserving (FieldY L D E) (HaarU D) (HPi (EO L)) :=
    p4Q2PZ37BHR_haar E (fun _ => false)
  have eq := integral_map_of_stronglyMeasurable (μ := HaarU D) mp.measurable
    (p4Q2PZ37BHX_cont L b M).stronglyMeasurable
  rw [mp.map_eq] at eq
  exact eq.symm

theorem p4Q2PZ37BHY_mark (L : ℕ) [NeZero L] (M : MX L) (U : EO L → G) :
    ActX L M U = ActX L ∅ U - (∑ p ∈ M, WQ L U p)/2 := by
  have eq : (∑ p ∈ M, WQ L U p) = ∑ p : FX L, if p ∈ M then WQ L U p else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [eq,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : p ∈ M <;> simp [h]
  ring

theorem p4Q2PZ37BHY_localZ (L : ℕ) [NeZero L] (D : Finset IE) (E : EO L ≃ ↥D)
    (b : ℝ) (J : Finset ℕ) (τ : ℕ → Cfg → Cfg) (d : ℕ → Finset IP)
    (sep : Set.PairwiseDisjoint (↑J : Set ℕ) d) (six : ∀ j ∈ J, (d j).card = 6)
    (ev : ∀ j ∈ J, ∀ U, SumL (τ j U) = SumY (d j) U)
    (inside : ∀ p ∈ J.biUnion d, ∀ j, IR p j ∈ D)
    (A : Cfg) (h : IP → FX L) (inj : Set.InjOn h (↑(J.biUnion d) : Set IP))
    (matchFace : ∀ x p, p ∈ J.biUnion d → WE p (Patch D A x) = WQ L (FieldY L D E x) (h p)) :
    let Z := fun x => ActX L ∅ (FieldY L D E x)
    ∃ M : MX L, (M.card : ℝ) ≤ 6*(J.card : ℝ) ∧
      ∃ R : (↥D → G) → ℝ, Continuous R ∧
        (∀ B x, (∏ j ∈ J, Real.exp (b/2*SumL (τ j (Patch D B x)))) = R x) ∧
        (∫ x, R x*Real.exp (-b*Z x) ∂HaarU D)/(∫ x, Real.exp (-b*Z x) ∂HaarU D) =
          Real.exp (FreeX L b M) := by
  intro Z
  let M := (J.biUnion d).image h
  let S := fun x => ∑ p ∈ M, WQ L (FieldY L D E x) p
  have c (e : EO L) : Continuous (fun x => FieldY L D E x e) := continuous_apply _
  have cs : Continuous S := continuous_finset_sum _ fun _ _ =>
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp
      ((((c _).mul (c _)).mul (c _).inv).mul (c _).inv))
  refine ⟨M,?_,fun x => Real.exp (b/2*S x),(continuous_const.mul cs).rexp,?_,?_⟩
  · have eq : M.card = 6*J.card := (Finset.card_image_of_injOn inj).trans
      (p4Q2PZ37BHS_stars J τ d sep six ev b A).1
    exact_mod_cast eq.le
  · intro B x
    rw [(p4Q2PZ37BHS_stars J τ d sep six ev b (Patch D B x)).2]
    apply congrArg (fun z => Real.exp (b/2*z))
    unfold S M
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl fun p hp =>
      (p4Q2PZ37BHS_interior D x B A p (inside p hp)).trans (matchFace x p hp)
  · have eq (x) : Real.exp (b/2*S x)*Real.exp (-b*Z x) =
        Real.exp (-(b*ActX L M (FieldY L D E x))) := by
      rw [← Real.exp_add]
      apply congrArg Real.exp
      have a : ActX L M (FieldY L D E x) = Z x - S x/2 :=
        p4Q2PZ37BHY_mark L M (FieldY L D E x)
      exact (show b/2*S x + -b*Z x = -(b*(Z x-S x/2)) by ring).trans
        (congrArg (fun t => -(b*t)) a.symm)
    have num : (∫ x, Real.exp (b/2*S x)*Real.exp (-b*Z x) ∂HaarU D) = ZX L b M :=
      (integral_congr_ae (Filter.Eventually.of_forall eq)).trans (p4Q2PZ37BHY_pull L D E b M)
    have den : (∫ x, Real.exp (-b*Z x) ∂HaarU D) = ZX L b ∅ := by
      simp_rw [neg_mul]
      exact p4Q2PZ37BHY_pull L D E b ∅
    refine (congrArg₂ (fun u v : ℝ => u/v) num den).trans ?_
    change ZX L b M / ZX L b ∅ = Real.exp (Real.log (ZX L b M) - Real.log (ZX L b ∅))
    rw [Real.exp_sub,Real.exp_log (p4Q2PZ37BHX_pos L b M),Real.exp_log (p4Q2PZ37BHX_pos L b ∅)]

theorem p4Q2PZ37BHY_ratio (r C : ℝ) (hr : 0 < r) (hi : r ≤ C) (lo : 1/r ≤ C) :
    |FracY r| ≤ (C-1)/(1+C) := by
  have hc := hr.trans_le hi
  rw [abs_div,abs_of_pos (show 0 < 1+r by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := (div_le_iff₀ hr).mp lo
  rcases le_total r 1 with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    nlinarith
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    nlinarith

theorem p4Q2PZ37BHY_odd (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) (f : Cfg → ℝ)
    (cf : Continuous f) (anti : ∀ U, f (T U) = -f U)
    (k : Cfg → ℝ) (mk : Measurable k) (hk : MemLp k 2 μ)
    (fixk : ∀ᵐ U ∂μ, k (T U) = k U)
    (split : Mom μ f = Mom μ (fun U => f U-k U) + Mom μ k) :
    Mom μ k ≤ Mom μ (fun U => FracY (RatioX b D T U)*f U) := by
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq cf.measurable.aestronglyMeasurable).mpr
    (p4Q2PZ37BHD_int μ _ (cf.pow 2))
  obtain ⟨_,_,_,best⟩ := p4Q2PZ37BHE_invariant b μ hi D T ht inv f cf.measurable hf
  have u := (best k mk hk fixk).2.1
  have v := (best (fun _ => 0) measurable_const (memLp_const 0)
    (Filter.Eventually.of_forall fun _ => rfl)).1
  simp only [sub_zero] at v
  have eq : PE (RatioX b D T) T f = fun U => FracY (RatioX b D T U)*f U := by
    funext U
    let r := RatioX b D T U
    change (f U + r * f (T U))/(1+r) = (1-r)/(1+r)*f U
    rw [anti]
    ring
  rw [← eq]
  linarith only [u,v,split]

theorem p4Q2PZ37BHY_weight (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f r : Cfg → ℝ) (cf : Continuous f) (cr : Continuous r) (pr : ∀ U, 0 < r U)
    (C : ℝ) (up : ∀ U, r U ≤ C) (low : ∀ U, 1/r U ≤ C) :
    Mom μ (fun U => FracY (r U)*f U) ≤ ((C-1)/(1+C))^2*Mom μ f := by
  have c : Continuous (fun U => FracY (r U)*f U) :=
    ((continuous_const.sub cr).div (continuous_const.add cr)
      (fun U => (add_pos zero_lt_one (pr U)).ne')).mul cf
  rw [← integral_const_mul]
  refine integral_mono (p4Q2PZ37BHD_int μ _ (c.pow 2))
    (p4Q2PZ37BHD_int μ _ (continuous_const.mul (cf.pow 2))) ?_
  intro U
  change (FracY (r U)*f U)^2 ≤ ((C-1)/(1+C))^2*(f U)^2
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact sq_le_sq.mpr ((p4Q2PZ37BHY_ratio _ _ (pr U) (up U) (low U)).trans (le_abs_self _))

theorem p4Q2PZ37BHY_DD (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ T : GRS → Cfg → Cfg, LawH T ∧ ∀ i j : Ix, i ≠ j →
      Mom μ (AvgH b T (DD i j)) ≤ ((AmpY b i j-1)/(1+AmpY b i j))^2 * Mom μ (DD i j) := by
  obtain ⟨T,law,gen⟩ := p4Q2PZ37BHT_generators
  refine ⟨T,law,?_⟩
  intro i j ne
  obtain ⟨ht,inv,anti,_⟩ := gen i j ne
  let f := DD i j
  let k := AvgH b T f
  have cf : Continuous f := (p4Q2PZ37BGW_cont i j).2
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq cf.measurable.aestronglyMeasurable).mpr
    (p4Q2PZ37BHD_int μ _ (cf.pow 2))
  obtain ⟨mk,hk,fixk,_⟩ := p4Q2PZ37BHU_project b μ hi T law f cf.measurable hf
  have split := (p4Q2PZ37BHU_best b μ hi T law f cf.measurable hf (fun _ => 0)
    measurable_const (memLp_const 0) (fun _ => Filter.Eventually.of_forall fun _ => rfl)).1
  simp only [sub_zero] at split
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b (DomV i j) (T (GenS i j)) ht.1
  refine (p4Q2PZ37BHY_odd b μ hi _ _ ht inv f cf anti k mk hk
    (Filter.Eventually.of_forall (fixk _)) split).trans
      (p4Q2PZ37BHY_weight μ f _ cf cr pr _ ?_ ?_)
  · exact fun U => (p4Q2PZ37BGU_support i j ne (T (GenS i j) U) U b).2.2.2
  · intro U
    rw [one_div,← p4Q2PZ37BHE_ratio b _ _ inv U]
    exact (p4Q2PZ37BGU_support i j ne (T (GenS i j) (T (GenS i j) U)) (T (GenS i j) U) b).2.2.2

theorem p4Q2PZ37BHY_tail (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f r : Cfg → ℝ) (cf : Continuous f) (cr : Continuous r) (pr : ∀ U, 0 < r U)
    (t : ℝ) :
    Integrable (TailY f r t) μ ∧
    Real.exp t * (∫ U, TailY f r t U ∂μ) ≤ ∫ U, Real.exp |Real.log (r U)| * (f U)^2 ∂μ := by
  have c := (cr.log (fun U => (pr U).ne')).abs
  have it : Integrable (TailY f r t) μ := by
    have s : MeasurableSet {U | t < |Real.log (r U)|} := measurableSet_lt measurable_const c.measurable
    exact (p4Q2PZ37BHD_int μ _ (cf.pow 2)).indicator s
  refine ⟨it,?_⟩
  rw [← integral_const_mul]
  refine integral_mono (it.const_mul _) (p4Q2PZ37BHD_int μ _ (c.rexp.mul (cf.pow 2))) ?_
  intro U
  change Real.exp t * (if t < |Real.log (r U)| then (f U)^2 else 0) ≤ Real.exp |Real.log (r U)| * (f U)^2
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h.le) (sq_nonneg _)
  · rw [mul_zero]
    positivity

theorem p4Q2PZ37BHY_words {α : Type} [Fintype α] (g : Bool × GRS → Equiv.Perm α) :
    ∃ h : ℕ, ∀ w : List (Bool × GRS), ∃ v : List (Bool × GRS),
      v.length ≤ h ∧ (v.map g).prod = (w.map g).prod := by
  let F := fun w : List (Bool × GRS) => (w.map g).prod
  let S := Set.range F
  have rep : ∀ a : ↥S, ∃ v, F v = a.val := fun a => a.property
  choose V hv using rep
  refine ⟨Finset.univ.sup (fun a => (V a).length),fun w => ?_⟩
  let a : ↥S := ⟨F w,w,rfl⟩
  exact ⟨V a,Finset.le_sup (f := fun z => (V z).length) (Finset.mem_univ a),hv a⟩

theorem p4Q2PZ37BHY_path {H : Type} [NormedAddCommGroup H] {ι : Type}
    (T : ι → H → H) (p q : H) (iso : ∀ i x y, ‖T i x-T i y‖ = ‖x-y‖)
    (fix : ∀ i, T i p = p ∨ T i q = q) (w : List ι) :
    ‖p - w.foldr T p‖ ≤ 2*(w.length : ℝ)*‖p-q‖ := by
  have tri (x y z : H) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x-y) (y-z)
  induction w with
  | nil => simp
  | cons i w ih =>
    have step : ‖p-T i p‖ ≤ 2*‖p-q‖ := by
      rcases fix i with a|a
      · rw [a,sub_self,norm_zero]
        positivity
      · have b := iso i q p
        rw [a,norm_sub_rev q p] at b
        linarith [tri p q (T i p)]
    rw [List.foldr_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have h := tri p (T i p) (T i (w.foldr T p))
    rw [iso] at h
    linarith

theorem p4Q2PZ37BHY_angle {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) (orth : inner ℝ q (p-q) = 0)
    (h K : ℝ) (pos : 0 < 4*h^2*K)
    (cover : ‖p‖^2 ≤ 4*h^2*K*‖p-q‖^2) :
    ‖q‖^2 ≤ (1-1/(4*h^2*K))*‖p‖^2 := by
  have e := norm_add_sq_real q (p-q)
  rw [show q+(p-q) = p by abel,orth] at e
  have l : 1/(4*h^2*K)*‖p‖^2 ≤ ‖p-q‖^2 := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ pos).mpr (by rwa [mul_comm])
  linarith

theorem p4Q2PZ37BHY_fixed (b : ℝ) (T : GRS → Cfg → Cfg)
    (R : Obs → Obs) (step : ∀ f : Obs, ∃ p ∈ PairsS, ⇑(R f) = NextU b T (⇑f) p)
    (f : Obs) (U : Cfg) (fixed : ∀ g, T g U = U) (n : ℕ) :
    (R^[n] f) U = f U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨p,_,h⟩ := step (R^[n] f)
    rw [h]
    let r := RatioX b FullT (ExH T p) U
    change ((R^[n] f) U + r*(R^[n] f) (T (GenS p.1 p.2) U))/(1+r) = f U
    rw [fixed,ih]
    have pr : 0 < r := div_pos (Real.exp_pos _) (Real.exp_pos _)
    apply (div_eq_iff (by positivity : 1+r ≠ 0)).mpr
    ring

theorem p4Q2PZ37BHY_spatial (b : ℝ) (T : GRS → Cfg → Cfg)
    (R : Obs → Obs) (step : ∀ f : Obs, ∃ p ∈ PairsS, ⇑(R f) = NextU b T (⇑f) p)
    (f : Obs) (τ : Cfg → Cfg) (U : Cfg) (fixed : ∀ g, T g U = U)
    (sep : f (τ U) ≠ f U) (n : ℕ) :
    ⇑(R^[n] f) ≠ (⇑f) ∘ τ := by
  intro e
  exact sep ((congrFun e U).symm.trans (p4Q2PZ37BHY_fixed b T R step f U fixed n))

theorem p4Q2PZ37BHY_scale (b a m S E : ℝ) (k : ℕ)
    (small : 48*m*a ≤ 1) (gap : Real.log 2 ≤ E-S)
    (long : 1 ≤ (k : ℝ)*((2/15)/(1+Real.exp (52*Real.sqrt 3*|b|)))) :
    12*m*a ≤ (1-(1-(2/15)/(1+Real.exp (52*Real.sqrt 3*|b|)))^k)*(1-Real.exp (S-E)) := by
  let δ := (2/15)/(1+Real.exp (52*Real.sqrt 3*|b|))
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have pos : 0 ≤ 1-δ := by
    simpa only [pow_one] using (p4Q2PZ37BHX_decay b 1).1
  change 1 ≤ (k : ℝ)*δ at long
  have t : 2 ≤ (1+δ)^k := by
    have e := one_add_mul_le_pow (by linarith : -2 ≤ δ) k
    linarith
  have r : (1-δ)^k * (1+δ)^k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg pos (by positivity)) (by nlinarith)
  have u : (1-δ)^k ≤ 1/2 := by
    linarith [mul_le_mul_of_nonneg_left t (pow_nonneg pos k)]
  have v : Real.exp (S-E) ≤ 1/2 := by
    rw [show S-E = -(E-S) by ring,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((Real.log_le_iff_le_exp (by norm_num)).mp gap)
  exact le_trans (by linarith : 12*m*a ≤ 1/2*(1/2)) (mul_le_mul (by linarith : 1/2 ≤ 1-(1-δ)^k)
    (by linarith) (by norm_num) (by linarith))

theorem p4Q2PZ37BHY_mix (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (M : ℝ) (align : ∀ᶠ n in atTop, (∫ U, DM (β n) U ∂(μ n)) ≤ M)
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (x : ℕ → ℝ), DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ 
        |F n l| ≤ L ∧ (r < t → t-r ≤ k ∧ x k = F n l ∧ |x 0| ≤ L ∧ ∀ d,
          ∃ (u v w E S : ℝ) (D : Finset ℕ) (cost : ℕ → ℝ) (k' : ℕ),
            (x d)^2 = u+v ∧ (x (d+1))^2 = u+w ∧
            w ≤ (1-(2/15)/(1+Real.exp (52*Real.sqrt 3*|β n|)))^k' * v ∧
            u ≤ ∑ i ∈ D, cost i ∧ (D.card : ℝ) ≤ Real.exp S ∧
            (∀ i ∈ D, cost i ≤ Real.exp (-E)*(x d)^2) ∧
            48*m*a n ≤ 1 ∧ Real.log 2 ≤ E-S ∧
            1 ≤ (k' : ℝ)*((2/15)/(1+Real.exp (52*Real.sqrt 3*|β n|)))))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n → ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (g d : ℕ → ℝ),
        ∀ T : Ix → Ix → Cfg → Cfg, (∀ r j, GoodV (DomV j r) (T r j) ∧ Function.Involutive (T r j) ∧
            ∀ U, DD j r (T r j U) = -DD j r U) →
          ∃ r : Ix, |(∑ t ∈ s n, if b n t = l then F n t else 0) - RawK (μ n) S p u v g d| +
            (|ErrK (μ n) S p u v g d| + CostL (β n) (μ n) S p u v (fun e => (g e+d e)/2) r (T r)) ≤ a n*C*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, ∀ j k : Ix, Mom (μ n) (fun U => WE (Fan j) U-WE (Fan k) U) ≤ (16/(β n)^2)*(Real.exp CA*M)) ∧
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BHX_mix β μ hi s i F b a m C A L B hL cap hm hC ha scale localData M align ?_ far near
  filter_upwards [mix] with n hn
  intro l hl h
  obtain ⟨t,r,k,x,sep,rad,raw,tail⟩ := hn l hl h
  refine ⟨t,r,k,x,sep,rad,raw,fun e => ?_⟩
  obtain ⟨dist,eq,start,loss⟩ := tail e
  refine ⟨dist,eq,start,fun d => ?_⟩
  obtain ⟨u,v,w,E,S,D,c,j,first,second,step,cover,count,energy,small,gap,long⟩ := loss d
  exact ⟨u,v,w,E,S,D,c,j,first,second,step,cover,count,energy,
    p4Q2PZ37BHY_scale (β n) (a n) m S E j small gap long⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_mark
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_localZ
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_odd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_DD
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_words
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_angle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_spatial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHY_mix
