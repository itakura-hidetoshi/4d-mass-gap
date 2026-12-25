import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralFiniteExchangeNetworkTrialObstacleV5_PZ37BHH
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
local instance bhiProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHI_cont (p : IP) : Continuous (WE p) :=
  continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))

theorem p4Q2PZ37BHI_nodes (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) :
    ∀ e ∈ S, (p e,i e) ∈ NodesI S p i j ∧ (p e,j e) ∈ NodesI S p i j := by
  intro e he
  exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩

theorem p4Q2PZ37BHI_side (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (p : IP) (i j : Ix) (w : ℝ) :
    SideI μ p i j w = w * PhiE μ i j (WE p) := by
  let f : Obs := ⟨fun U => w*WE p U,continuous_const.mul (p4Q2PZ37BHI_cont p)⟩
  have h := p4Q2PZ37BGW_block ({0} : Finset ℕ) μ i j (fun _ => f)
  simp only [Finset.sum_singleton] at h
  refine h.trans ?_
  change (∫ U, w*WE p U*DD i j U ∂μ) = w * ∫ U, WE p U*DD i j U ∂μ
  simp_rw [mul_assoc w]
  rw [integral_const_mul]

theorem p4Q2PZ37BHI_block (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ) (o : Ix) :
    BlockI μ S p i j w = NetH μ S p i j w ∧
    BlockI μ S p i j w = ∑ z ∈ NodesI S p i j, FluxH S p i j w z * PhiE μ z.2 o (WE z.1) := by
  have h : BlockI μ S p i j w = NetH μ S p i j w :=
    Finset.sum_congr rfl fun e _ => p4Q2PZ37BHI_side μ (p e) (i e) (j e) (w e)
  exact ⟨h,h.trans (p4Q2PZ37BHH_wilson μ S _ p i j w (p4Q2PZ37BHI_nodes S p i j) o)⟩

theorem p4Q2PZ37BHI_incidence (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix)
    (w : ℕ → ℝ) (q : IP) (u : Ix) :
    DivI (MatrixI S p i j w q) u = FluxH S p i j w (q,u) := by
  change (∑ v : Ix, ∑ e ∈ S, if (p e,i e) = (q,u) then (if j e = v then w e else 0) else 0) -
    (∑ v : Ix, ∑ e ∈ S, if (p e,i e) = (q,v) then (if j e = u then w e else 0) else 0) = _
  conv_lhs =>
    lhs
    rw [Finset.sum_comm]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  by_cases hp : p e = q
  · by_cases hi : i e = u <;> by_cases hj : j e = u <;> simp [hp,hi,hj]
  · simp [hp]

theorem p4Q2PZ37BHI_total (F : FlowI) : (∑ u : Ix, DivI F u) = 0 := by
  change (∑ u : Ix, ((∑ v : Ix, F u v) - ∑ v : Ix, F v u)) = 0
  rw [Finset.sum_sub_distrib,Finset.sum_comm,sub_self]

theorem p4Q2PZ37BHI_cut (F : FlowI) (u : Ix) :
    DivI (CutI F) u = DivI F u ∧ DivI (CyclesI F) u = 0 := by
  have n : Fintype.card Ix = 6 := by decide
  have aux (d : Ix → ℝ) (hd : (∑ v : Ix, d v) = 0) :
      (∑ v : Ix, (d u - d v)/12) - (∑ v : Ix, (d v - d u)/12) = d u := by
    rw [← Finset.sum_div,← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      hd,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
    push_cast
    ring
  have h : DivI (CutI F) u = DivI F u := aux (DivI F) (p4Q2PZ37BHI_total F)
  refine ⟨h,?_⟩
  change (∑ v : Ix, (F u v-CutI F u v)) - (∑ v : Ix, (F v u-CutI F v u)) = 0
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  change (∑ v : Ix, CutI F u v) - (∑ v : Ix, CutI F v u) =
    (∑ v : Ix, F u v) - ∑ v : Ix, F v u at h
  linarith only [h]

theorem p4Q2PZ37BHI_pairing (F : FlowI) (f : Ix → ℝ) :
    (∑ u : Ix, ∑ v : Ix, F u v*(f u-f v)) = ∑ u : Ix, DivI F u*f u := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  simp only [sub_mul,Finset.sum_mul,Finset.sum_sub_distrib]

theorem p4Q2PZ37BHI_cycle (F : FlowI) (f : Ix → ℝ) :
    (∑ u : Ix, ∑ v : Ix, CyclesI F u v*(f u-f v)) = 0 ∧
    (∑ u : Ix, ∑ v : Ix, F u v*(f u-f v)) =
      ∑ u : Ix, ∑ v : Ix, CutI F u v*(f u-f v) := by
  rw [p4Q2PZ37BHI_pairing,p4Q2PZ37BHI_pairing,p4Q2PZ37BHI_pairing]
  exact ⟨Finset.sum_eq_zero fun u _ => by rw [(p4Q2PZ37BHI_cut F u).2,zero_mul],
    Finset.sum_congr rfl fun u _ => by rw [(p4Q2PZ37BHI_cut F u).1]⟩

theorem p4Q2PZ37BHI_energy (F : FlowI) :
    (∑ u : Ix, ∑ v : Ix, F u v^2) =
      (∑ u : Ix, ∑ v : Ix, CyclesI F u v^2) + (∑ u : Ix, ∑ v : Ix, CutI F u v^2) := by
  have z := (p4Q2PZ37BHI_cycle F (DivI F)).1
  have e (u v : Ix) : F u v^2 = CyclesI F u v^2 + CutI F u v^2 +
      CyclesI F u v*(DivI F u-DivI F v)/6 := by
    change F u v^2 = (F u v - (DivI F u-DivI F v)/12)^2 +
      ((DivI F u-DivI F v)/12)^2 + (F u v - (DivI F u-DivI F v)/12)*(DivI F u-DivI F v)/6
    ring
  calc
    _ = ∑ u : Ix, ∑ v : Ix, (CyclesI F u v^2 + CutI F u v^2 +
        CyclesI F u v*(DivI F u-DivI F v)/6) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => e u v
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.sum_div,z,zero_div,add_zero]

theorem p4Q2PZ37BHI_local (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (p : IP) : (∫ U, WE p U ∂μ) ≤ RI β ∧ RI β ≤ RateC β := by
  have opt := p4Q2PZ37BHH_optimal β hb
  exact ⟨p4Q2PZ37BHH_local β hb _ opt.1 μ hi p (symm p),opt.2 β hb⟩

theorem p4Q2PZ37BHI_Q (b : ℝ) (hb : 1 ≤ b)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ) (i k : Ix) :
    (∫ U, MinA (Six U Fan Slot) ∂μ) ≤ 6*RI b ∧
    Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤ 128*(6*RI b+CA/b) := by
  have bp : 0 < b := by linarith
  have z := (p4Q2PZ37BHA_wilson b bp μ hi RootE Fan Slot p4Q2PZ37BGO_chart).1
  rw [integral_finset_sum _ (fun l _ => p4Q2PZ37BHC_mean μ (Fan l))] at z
  have u := z.trans (Finset.sum_le_sum (fun l _ =>
    (p4Q2PZ37BHI_local b hb μ hi symm (Fan l)).1))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    show Fintype.card Ix = 6 by decide] at u
  push_cast at u
  exact ⟨u,(p4Q2PZ37BHA_Q b bp μ hi i k).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left u _) (by norm_num))⟩

theorem p4Q2PZ37BHI_variance (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (p : IP) :
    let x := ∫ U, WE p U ∂μ
    CrossE μ (WE p) (WE p) x = Mom μ (WE p) - x^2 ∧
      CrossE μ (WE p) (WE p) x ≤ 2*RI β - x^2 := by
  intro x
  have h := p4Q2PZ37BHD_quad μ (WE p) (fun _ => 1) (p4Q2PZ37BHI_cont p) continuous_const x
  have eq : CrossE μ (WE p) (WE p) x = Mom μ (WE p) - x^2 := by
    change (∫ U, (WE p U-x)*(WE p U-x) ∂μ) = _
    change (∫ U, (WE p U-x*1)^2 ∂μ) = Mom μ (WE p) - 2*x*(∫ U, WE p U*1 ∂μ) +
      x^2*(∫ _ : Cfg, (1:ℝ)^2 ∂μ) at h
    simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul] at h
    simp only [← sq]
    change (∫ U, (WE p U-x)^2 ∂μ) = Mom μ (WE p) - 2*x*x + x^2 at h
    rw [h]
    ring
  have m := (p4Q2PZ37BHF_energy β (zero_le_one.trans hb) μ ∅ p).2
  exact ⟨eq,eq.trans_le (by have loc := (p4Q2PZ37BHI_local β hb μ hi symm p).1; linarith only [m,loc])⟩

theorem p4Q2PZ37BHI_covariance (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (p q : IP) :
    let x := ∫ U, WE p U ∂μ
    let V := 2*RI β-x^2
    let cov := CrossE μ (WE p) (WE q) x
    |cov| ≤ V ∧
    Mom μ (fun U => WE p U-WE q U) =
      CrossE μ (WE p) (WE p) x + CrossE μ (WE q) (WE q) x - 2*cov ∧
    Mom μ (fun U => WE p U-WE q U) ≤ 2*V-2*cov := by
  intro x V cov
  have a : CrossE μ (WE p) (WE p) x ≤ V := (p4Q2PZ37BHI_variance β hb μ hi symm p).2
  have b : CrossE μ (WE q) (WE q) x ≤ V := by
    have h := (p4Q2PZ37BHI_variance β hb μ hi symm q).2
    rw [← symm p q] at h
    exact h
  have eq := p4Q2PZ37BGN_cov μ (WE p) (WE q) (p4Q2PZ37BHI_cont p) (p4Q2PZ37BHI_cont q) x
  refine ⟨?_,eq,?_⟩
  · let f := fun U => WE p U-x
    let g := fun U => WE q U-x
    have ap : Mom μ f ≤ V := by
      change (∫ U, (WE p U-x)^2 ∂μ) ≤ V
      simp_rw [sq]
      exact a
    have bp : Mom μ g ≤ V := by
      change (∫ U, (WE q U-x)^2 ∂μ) ≤ V
      simp_rw [sq]
      exact b
    have pos (k : Cfg → ℝ) : 0 ≤ Mom μ k := integral_nonneg fun _ => sq_nonneg _
    have vp := (pos f).trans ap
    have cs : cov^2 ≤ Mom μ f * Mom μ g := p4Q2PZ37BGW_cs μ f g
      ((p4Q2PZ37BHI_cont p).sub continuous_const) ((p4Q2PZ37BHI_cont q).sub continuous_const)
    have sqc : cov^2 ≤ V^2 := cs.trans ((mul_le_mul ap bp (pos g) vp).trans_eq (sq V).symm)
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt sqc).trans_eq (Real.sqrt_sq vp))
  · rw [eq]
    change CrossE μ (WE p) (WE p) x + CrossE μ (WE q) (WE q) x - 2*cov ≤ 2*V-2*cov
    linarith only [a,b]

theorem p4Q2PZ37BHI_faces (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (p q : IP) (i j : Ix) :
    let x := ∫ U, WE p U ∂μ
    |PhiE μ i j (WE p)-PhiE μ i j (WE q)| ≤
      Real.sqrt ((2*(2*RI β-x^2)-2*CrossE μ (WE p) (WE q) x)*(128*(6*RI β+CA/β))) := by
  intro x
  have a := (p4Q2PZ37BHI_covariance β hb μ hi symm p q).2.2
  have b := (p4Q2PZ37BHI_Q β hb μ hi symm i j).2
  have pos (k : Cfg → ℝ) : 0 ≤ Mom μ k := integral_nonneg fun _ => sq_nonneg _
  exact (p4Q2PZ37BHH_faces μ i j p q).trans
    (Real.sqrt_le_sqrt (mul_le_mul a b (pos _) ((pos _).trans a)))

theorem p4Q2PZ37BHI_transfer (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (i k : Ix) (ne : i ≠ k) (p : IP) :
    let B := 6*RI β + CA/β
    |PhiE μ i k (WE p)| ≤ 16*Real.sqrt (RI β * B) ∧
    ∃ T : Cfg → Cfg, GoodV (DomV i k) T ∧ Function.Involutive T ∧
      (∀ U, DD i k (T U) = -DD i k U) ∧
      |PhiE μ i k (WE p)| ≤ 12*Real.exp (-β*(if i.2 = k.2 then 56 else 72)) +
        16*Real.sqrt ((RI β - Mom μ (CE (RatioX β (DomV i k) T) T (BareE β (DomV i k) p))/2) * B) := by
  intro B
  obtain ⟨T,ht,inv,anti⟩ := p4Q2PZ37BHE_exchange i k
  have bp : 0 ≤ β := zero_le_one.trans hb
  have loc := (p4Q2PZ37BHI_local β hb μ hi symm p).1
  have q : Mom μ (DD i k) ≤ 128*B := (p4Q2PZ37BHI_Q β hb μ hi symm i k).2
  have pos (f : Cfg → ℝ) : 0 ≤ Mom μ f := integral_nonneg fun _ => sq_nonneg _
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  constructor
  · have e := (p4Q2PZ37BHF_energy β bp μ (DomV i k) p).2
    have h := p4Q2PZ37BGW_cs μ (WE p) (DD i k) cp (p4Q2PZ37BGW_cont i k).2
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt h).trans
      (p4Q2PZ37BHF_sqrt _ _ _ _ (pos _) (pos _) (e.trans (mul_le_mul_of_nonneg_left loc (by norm_num))) q))
  · refine ⟨T,ht,inv,anti,?_⟩
    let D := DomV i k
    let r := RatioX β D T
    let g := BareE β D p
    let v := fun U => WE p U * ZD β D U
    have e : Mom μ (DE r T g) ≤ 2 * (∫ U, WE p U ∂μ) - Mom μ (CE r T g) :=
      (p4Q2PZ37BHF_residual β bp μ hi D T ht inv p).2
    obtain ⟨_,loss,small⟩ := p4Q2PZ37BHE_transfer β μ hi i k ne T ht inv anti p
    have l : LossE μ r T g i k ≤ 16*Real.sqrt ((RI β - Mom μ (CE r T g)/2)*B) :=
      p4Q2PZ37BHF_sqrt _ _ _ _ (pos _) (pos _) (by linarith only [loc,e]) q
    have z := (abs_add_le (PhiE μ i k v) (PhiE μ i k (WE p) - PhiE μ i k v)).trans
      (add_le_add small (loss.trans l))
    rw [show PhiE μ i k v + (PhiE μ i k (WE p) - PhiE μ i k v) = PhiE μ i k (WE p) by ring] at z
    exact z

theorem p4Q2PZ37BHI_near (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (S : Finset ℕ) (A : Finset NodeH) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ)
    (cover : ∀ e ∈ S, (p e,i e) ∈ A ∧ (p e,j e) ∈ A) (M : ℝ) :
    |M| ≤ |M-NetH μ S p i j w| + (∑ z ∈ A, |FluxH S p i j w z|)*CI β := by
  let o : Ix := (0,false)
  let X := NetH μ S p i j w
  have bound (z : NodeH) : |PhiE μ z.2 o (WE z.1)| ≤ CI β := by
    by_cases h : z.2 = o
    · rw [h]
      have d := (p4Q2PZ37BHG_block μ o o o z.1 1 1 1).2
      have zero : PhiE μ o o (WE z.1) = 0 := by linarith only [d]
      rw [zero,abs_zero]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    exact (p4Q2PZ37BHI_transfer β hb μ hi symm z.2 o h z.1).1
  have h : |X| ≤ (∑ z ∈ A, |FluxH S p i j w z|)*CI β := by
    unfold X
    rw [p4Q2PZ37BHH_wilson μ S A p i j w cover o,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro z _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bound z) (abs_nonneg _)
  exact (congrArg abs (sub_add_cancel M X).symm).trans_le
    ((abs_add_le _ _).trans (add_le_add le_rfl h))

theorem p4Q2PZ37BHI_residual (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (i j : Ix) (ne : i ≠ j) (T : Cfg → Cfg) (ht : GoodV (DomV i j) T)
    (inv : Function.Involutive T) (anti : ∀ U, DD i j (T U) = -DD i j U) (p : IP) :
    let D := DomV i j
    let r := RatioX β D T
    let g := BareE β D p
    let J := Mom μ (CE r T g)
    Mom μ (DE r T g) = Mom μ g-J ∧
      |PhiE μ i j (WE p)| ≤ 12*Real.exp (-β*(if i.2 = j.2 then 56 else 72)) +
        Real.sqrt ((Mom μ g-J)*(128*(6*RI β+CA/β))) := by
  intro D r g J
  have cg : Continuous g := (p4Q2PZ37BHI_cont p).mul (continuous_const.sub (p4Q2PZ37BHD_Z β D).1)
  have eq : Mom μ (DE r T g) = Mom μ g-J :=
    eq_sub_of_add_eq (p4Q2PZ37BHF_gain β μ hi D T ht inv g cg).1.symm
  refine ⟨eq,?_⟩
  let v := fun U => WE p U * ZD β D U
  obtain ⟨_,loss,small⟩ := p4Q2PZ37BHE_transfer β μ hi i j ne T ht inv anti p
  have l : LossE μ r T g i j ≤ Real.sqrt ((Mom μ g-J)*(128*(6*RI β+CA/β))) := by
    rw [← eq]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BHI_Q β hb μ hi symm i j).2 (integral_nonneg fun _ => sq_nonneg _))
  have z := (abs_add_le (PhiE μ i j v) (PhiE μ i j (WE p) - PhiE μ i j v)).trans
    (add_le_add small (loss.trans l))
  rw [show PhiE μ i j v + (PhiE μ i j (WE p) - PhiE μ i j v) = PhiE μ i j (WE p) by ring] at z
  exact z

theorem p4Q2PZ37BHI_boundary (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ) :
    |BlockI μ S p i j w| ≤ (∑ z ∈ NodesI S p i j, |FluxH S p i j w z|)*CI β := by
  have h := p4Q2PZ37BHI_near β hb μ hi symm S _ p i j w (p4Q2PZ37BHI_nodes S p i j)
    (BlockI μ S p i j w)
  rw [show BlockI μ S p i j w - NetH μ S p i j w = 0 from
    sub_eq_zero.mpr (p4Q2PZ37BHI_block μ S p i j w (0,false)).1,abs_zero,zero_add] at h
  exact h

theorem p4Q2PZ37BHI_far (x c m a d t r B rate0 : ℝ)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (ha : 0 ≤ a) (sep : d ≤ 3*t)
    (radius : a*r ≤ B) (rate : 6*m*a ≤ rate0)
    (raw : |x| ≤ c) (tail : r < t → |x| ≤ c*Real.exp (-rate0*(t-r))) :
    |x| ≤ c*Real.exp (6*m*B) * Real.exp (-((2*m)*a)*d) := by
  rw [mul_assoc,← Real.exp_add]
  have u := mul_le_mul_of_nonneg_left sep (mul_nonneg hm ha)
  have v := mul_le_mul_of_nonneg_left radius hm
  rcases le_or_gt t r with h|h
  · refine raw.trans (le_mul_of_one_le_right hc (Real.one_le_exp_iff.mpr ?_))
    linarith only [u,v,mul_le_mul_of_nonneg_left h (mul_nonneg hm ha)]
  · refine (tail h).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc)
    linarith only [u,v,mul_le_mul_of_nonneg_right rate (sub_nonneg.mpr h.le)]

theorem p4Q2PZ37BHI_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ t r rate0 : ℝ, DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ 6*m*a n ≤ rate0 ∧
        |F n l| ≤ L ∧ (r < t → |F n l| ≤ L*Real.exp (-rate0*(t-r))))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        |(∑ t ∈ s n, if b n t = l then F n t else 0) - BlockI (μ n) S p u v w| +
          (∑ z ∈ NodesI S p u v, |FluxH S p u v w z|)*CI (β n) ≤ a n*C*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have bd : ∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3 := by
    filter_upwards [localData,mix,far,near] with n hg hmix hfar hnear
    refine p4Q2PZ37BHD_row (β n) (μ n) (hi n) (s n) (i n) (F n) (b n)
      Encodable.encode Encodable.encode_injective (fun _ => default) (fun _ => 0)
      (a n) m C A (scale n).1 hC (scale n).2 hm ?_
    intro l hl
    right
    rcases le_or_gt (DecayX l (i n) m (a n)) (a n) with h|h
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((hfar l hl h l hl).2 rfl)]
        obtain ⟨t,r,d,sep,radius,rate,raw,tail⟩ := hmix l hl h
        have env := p4Q2PZ37BHI_far (F n l) L m (a n) (DistX l (i n)) t r B d
          hL hm.le (scale n).1.le sep radius rate raw tail
        exact p4Q2PZ37BGF_tail _ C m (a n) _ hC
          (env.trans (mul_le_mul_of_nonneg_right cap (Real.exp_pos _).le)) h
      · intro k hk' ne
        exact if_neg (fun e => ne ((hfar l hl h k hk').1 e))
    obtain ⟨S,p,u,v,w,loss⟩ := hnear l hl h
    let M := ∑ t ∈ s n, if b n t = l then F n t else 0
    let X := BlockI (μ n) S p u v w
    have bdX := p4Q2PZ37BHI_boundary (β n) hg.1 (μ n) (hi n) hg.2 S p u v w
    exact (congrArg abs (sub_add_cancel M X).symm).trans_le
      ((abs_add_le _ _).trans ((add_le_add le_rfl bdX).trans loss))
  have pos (n : ℕ) : 0 ≤ RowX (s n) (i n) (F n) (b n) (a n) m := by
    have h := (scale n).1
    apply Finset.sum_nonneg
    intro l _
    positivity
  have lim : Tendsto (fun n => a n*C*(A+2/(m/2))^3) atTop (𝓝 0) := by
    simpa using (ha.mul_const C).mul_const ((A+2/(m/2))^3)
  exact ⟨bd,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Filter.Eventually.of_forall pos) bd⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_nodes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_side
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_incidence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_cycle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_Q
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_covariance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_faces
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_far
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHI_uniform
