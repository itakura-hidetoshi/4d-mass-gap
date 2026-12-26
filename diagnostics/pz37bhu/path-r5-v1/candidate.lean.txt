import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralRealExchangeProjectionParityMixingV5_PZ37BHT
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
local instance bhuProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHU_map (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (V : Cfg → Cfg) (cv : Continuous V) (inv : ∀ U, V (T U) = U) :
    μ.map V = μ.withDensity (fun U => ENNReal.ofReal (RatioX β D T U)) := by
  let r := RatioX β D T
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  let d := fun U => ENNReal.ofReal (r U)
  have md : Measurable d := cr.measurable.ennreal_ofReal
  have lt : ∀ᵐ U ∂μ, d U < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq (U : Cfg) : (d U).toReal = r U := ENNReal.toReal_ofReal (pr U).le
  have m : μ.withDensity d Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ U, ENNReal.ofReal (r U) ∂μ) = 1
    have one : (∫ U, r U ∂μ) = 1 := p4Q2PZ37BHD_first β μ hi D T ht
    rw [← ofReal_integral_eq_lintegral_ofReal (p4Q2PZ37BHD_int μ r cr)
      (Filter.Eventually.of_forall fun U => (pr U).le),one,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure (μ.withDensity d) := ⟨m⟩
  change μ.map V = μ.withDensity d
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have h := p4Q2PZ37BGX_change β μ hi D T ht.1 ht.2
    ⟨fun U => f (V U),f.continuous.comp cv⟩
  change (∫ U, f (V (T U))*r U ∂μ) = ∫ U, f (V U) ∂μ at h
  simp_rw [show ∀ x, V (T x) = x from inv] at h
  have mf : StronglyMeasurable (fun x => f x) := f.continuous.stronglyMeasurable
  rw [integral_map_of_stronglyMeasurable cv.measurable mf,
    integral_withDensity_eq_integral_toReal_smul md lt,← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    change f U * r U = (d U).toReal • f U
    rw [eq,smul_eq_mul,mul_comm])

theorem p4Q2PZ37BHU_change (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (V : Cfg → Cfg) (cv : Continuous V) (inv : ∀ U, V (T U) = U)
    (rev : ∀ U, T (V U) = U) (f : Cfg → ℝ) (mf : Measurable f) :
    (∫ U, f (T U) * RatioX β D T U ∂μ) = ∫ U, f U ∂μ := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  have md := cr.measurable.ennreal_ofReal
  have lt : ∀ᵐ U ∂μ, ENNReal.ofReal (RatioX β D T U) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h := integral_map_of_stronglyMeasurable (μ := μ) cv.measurable
    (mf.comp ht.1.measurable).stronglyMeasurable
  rw [p4Q2PZ37BHU_map β μ hi D T ht V cv inv,
    integral_withDensity_eq_integral_toReal_smul md lt] at h
  change (∫ U, (ENNReal.ofReal (RatioX β D T U)).toReal • f (T U) ∂μ) =
    ∫ U, f (T (V U)) ∂μ at h
  simp_rw [show ∀ x, T (V x) = x from rev] at h
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)) h
  rw [ENNReal.toReal_ofReal (pr U).le,smul_eq_mul,mul_comm]


theorem p4Q2PZ37BHU_L2 (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (V : Cfg → Cfg) (cv : Continuous V) (inv : ∀ U, V (T U) = U)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ) :
    MemLp (fun U => f (V U)) 2 μ := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  have md := cr.measurable.ennreal_ofReal
  have lt : ∀ᵐ U ∂μ, ENNReal.ofReal (RatioX β D T U) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : Integrable (fun U => f U ^ 2) (μ.map V) := by
    rw [p4Q2PZ37BHU_map β μ hi D T ht V cv inv,
      integrable_withDensity_iff_integrable_smul' md lt]
    have h (U : Cfg) : (ENNReal.ofReal (RatioX β D T U)).toReal • (f U)^2 =
        RatioX β D T U * (f U)^2 := by rw [ENNReal.toReal_ofReal (pr U).le,smul_eq_mul]
    simp_rw [h]
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cr.continuousOn
    exact hf.integrable_sq.bdd_mul cr.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => hC U (Set.mem_univ _))
  exact (memLp_two_iff_integrable_sq (mf.comp cv.measurable).aestronglyMeasurable).mpr
    ((integrable_map_measure (mf.pow_const 2).aestronglyMeasurable cv.measurable.aemeasurable).mp e)

theorem p4Q2PZ37BHU_inv (T : GRS → Cfg → Cfg) (law : LawH T) (g : GRS) :
    (∀ U, T (InvH g) (T g U) = U) ∧ ∀ U, T g (T (InvH g) U) = U := by
  have e : ∀ h : GRS, CompS (InvH h) h = (false,0,false) ∧
      CompS h (InvH h) = (false,0,false) := by decide +kernel
  constructor
  · intro U
    rw [law.2.2,(e g).1,law.2.1]
  · intro U
    rw [law.2.2,(e g).2,law.2.1]

theorem p4Q2PZ37BHU_pull (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (V : Cfg → Cfg) (cv : Continuous V) (inv : ∀ U, V (T U) = U)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : Integrable f μ) :
    Integrable (fun U => f (V U)) μ := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  have md := cr.measurable.ennreal_ofReal
  have lt : ∀ᵐ U ∂μ, ENNReal.ofReal (RatioX β D T U) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : Integrable f (μ.map V) := by
    rw [p4Q2PZ37BHU_map β μ hi D T ht V cv inv,
      integrable_withDensity_iff_integrable_smul' md lt]
    have h (U : Cfg) : (ENNReal.ofReal (RatioX β D T U)).toReal • f U =
        RatioX β D T U * f U := by rw [ENNReal.toReal_ofReal (pr U).le,smul_eq_mul]
    simp_rw [h]
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cr.continuousOn
    exact hf.bdd_mul cr.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => hC U (Set.mem_univ _))
  exact (integrable_map_measure mf.aestronglyMeasurable cv.measurable.aemeasurable).mp e

theorem p4Q2PZ37BHU_integrate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : GRS → Cfg → Cfg) (law : LawH T)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : Integrable f μ) :
    (∫ U, (∑ g, WH b T U g * f (T g U))/IW b FullT U ∂μ) = 12*∫ U, f U ∂μ := by
  have eq (U) : (∑ g, WH b T U g * f (T g U))/IW b FullT U =
      ∑ g, f (T g U)*RatioX b FullT (T g) U := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro g _
    change WH b T U g * f (T g U) / IW b FullT U =
      f (T g U)*(WH b T U g / IW b FullT U)
    ring
  simp_rw [eq]
  rw [integral_finset_sum]
  · calc
      _ = ∑ _g : GRS, (∫ U, f U ∂μ) :=
        Finset.sum_congr rfl fun g _ => p4Q2PZ37BHU_change b μ hi FullT (T g)
          (law.1 g) (T (InvH g)) (law.1 _).1 (p4Q2PZ37BHU_inv T law g).1
          (p4Q2PZ37BHU_inv T law g).2 f mf
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,p4Q2PZ37BHS_action.1,nsmul_eq_mul]
        norm_num
  · intro g _
    have a := p4Q2PZ37BHU_pull b μ hi FullT (T (InvH g)) (law.1 _) (T g) (law.1 _).1
      (p4Q2PZ37BHU_inv T law g).2 f mf hf
    have c := (p4Q2PZ37BGX_ratio b FullT (T g) (law.1 g).1).1
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    have e (U) : f (T g U)*RatioX b FullT (T g) U = RatioX b FullT (T g) U*f (T g U) := mul_comm _ _
    simp_rw [e]
    exact a.bdd_mul c.aestronglyMeasurable (Filter.Eventually.of_forall fun U => hC U (Set.mem_univ _))

theorem p4Q2PZ37BHU_project (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : GRS → Cfg → Cfg) (law : LawH T)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ) :
    Measurable (AvgH b T f) ∧ MemLp (AvgH b T f) 2 μ ∧ (∀ h U, AvgH b T f (T h U) = AvgH b T f U) ∧
    (∀ U, ∑ g, WH b T U g * (f (T g U)-AvgH b T f U) = 0) ∧
    ∀ U, AvgH b T (AvgH b T f) U = AvgH b T f U := by
  have pos (U) : 0 < ∑ g, WH b T U g :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have perm (h : GRS) (v : GRS → ℝ) : (∑ g, v (CompS g h)) = ∑ g, v g := by
    let e : GRS ≃ GRS := ⟨fun g => CompS g h,fun g => CompS g (InvH h),
      fun g => (p4Q2PZ37BHT_table.2.2.2 g h).1,fun g => (p4Q2PZ37BHT_table.2.2.2 g h).2⟩
    exact Equiv.sum_comp e v
  have inv (h U) : AvgH b T f (T h U) = AvgH b T f U := by
    have hcomp : ∀ (g : GRS) (V : Cfg), T g (T h V) = T (CompS g h) V := fun g V => law.2.2 g h V
    simp only [hcomp]
    exact congrArg₂ (fun x y : ℝ => x/y)
      (perm h (fun g => WH b T U g * f (T g U))) (perm h (WH b T U))
  let a := fun g U => WH b T U g / (∑ h, WH b T U h)
  have c (g) : Continuous (fun U => WH b T U g) :=
    (p4Q2PZ37AYF_weight_cont b FullT).comp (law.1 g).1
  have ca (g) : Continuous (a g) :=
    (c g).div (continuous_finset_sum _ fun h _ => c h) (fun U => (pos U).ne')
  let y := fun g U => a g U * f (T g U)
  have my (g) : Measurable (y g) := (ca g).measurable.mul (mf.comp (law.1 g).1.measurable)
  have ly (g) : MemLp (y g) 2 μ := by
    have l := p4Q2PZ37BHU_L2 b μ hi FullT (T (InvH g)) (law.1 _) (T g) (law.1 _).1
      (p4Q2PZ37BHU_inv T law g).2 f mf hf
    refine l.norm.mono' (my g).aestronglyMeasurable (Filter.Eventually.of_forall fun U => ?_)
    change ‖a g U * f (T g U)‖ ≤ ‖f (T g U)‖
    have nn : 0 ≤ a g U := div_nonneg (Real.exp_pos _).le (pos U).le
    have le : a g U ≤ 1 := (div_le_one (pos U)).mpr
      (Finset.single_le_sum (f := fun h => WH b T U h) (fun i _ => (Real.exp_pos _).le)
        (Finset.mem_univ g))
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg nn]
    exact mul_le_of_le_one_left (norm_nonneg _) le
  have eq : AvgH b T f = fun U => ∑ g, y g U := by
    funext U
    simp only [y,a,Finset.sum_div,div_mul_eq_mul_div]
  have sums (s : Finset GRS) : Measurable (fun U => ∑ g ∈ s, y g U) ∧
      MemLp (fun U => ∑ g ∈ s, y g U) 2 μ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨measurable_const,memLp_const (0 : ℝ)⟩
    | @insert g s ng ih =>
      simp only [Finset.sum_insert ng]
      exact ⟨(my g).add ih.1,(ly g).add ih.2⟩
  refine ⟨eq.symm ▸ (sums Finset.univ).1,eq.symm ▸ (sums Finset.univ).2,inv,?_,?_⟩
  · intro U
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
    have t (x y : ℝ) (hy : 0 < y) : x - y*(x/y) = 0 := by
      rw [mul_comm y,div_mul_cancel₀ _ hy.ne',sub_self]
    exact t _ _ (pos U)
  · intro U
    change (∑ g, WH b T U g * AvgH b T f (T g U))/(∑ g, WH b T U g) = _
    simp_rw [inv]
    rw [← Finset.sum_mul]
    exact mul_div_cancel_left₀ _ (pos U).ne'
theorem p4Q2PZ37BHU_orthogonal (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : GRS → Cfg → Cfg) (law : LawH T)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ)
    (k : Cfg → ℝ) (mk : Measurable k) (hk : MemLp k 2 μ)
    (inv : ∀ g, ∀ᵐ U ∂μ, k (T g U) = k U) :
    (∫ U, (f U-AvgH b T f U)*k U ∂μ) = 0 := by
  obtain ⟨ma,ha,ia,zero,_⟩ := p4Q2PZ37BHU_project b μ hi T law f mf hf
  let h := fun U => (f U-AvgH b T f U)*k U
  have e := p4Q2PZ37BHU_integrate b μ hi T law h ((mf.sub ma).mul mk)
    ((hf.sub ha).integrable_mul hk)
  have z : (∫ U, (∑ g, WH b T U g*h (T g U))/IW b FullT U ∂μ) = 0 := by
    refine Eq.trans ?_ (integral_zero (μ := μ) Cfg ℝ)
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr inv] with U hu
    unfold h
    simp only [ia,hu,← mul_assoc,← Finset.sum_mul,zero,zero_mul,zero_div]
  rw [e] at z
  exact (mul_eq_zero.mp z).resolve_left (by norm_num)

theorem p4Q2PZ37BHU_best (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : GRS → Cfg → Cfg) (law : LawH T)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ)
    (k : Cfg → ℝ) (mk : Measurable k) (hk : MemLp k 2 μ)
    (inv : ∀ g, ∀ᵐ U ∂μ, k (T g U) = k U) :
    Mom μ (fun U => f U-k U) = Mom μ (fun U => f U-AvgH b T f U) +
      Mom μ (fun U => AvgH b T f U-k U) ∧
    (Mom μ (fun U => f U-k U) = Mom μ (fun U => f U-AvgH b T f U) ↔ AvgH b T f =ᵐ[μ] k) := by
  obtain ⟨ma,ha,ia,_⟩ := p4Q2PZ37BHU_project b μ hi T law f mf hf
  let x := fun U => f U-AvgH b T f U
  let y := fun U => AvgH b T f U-k U
  have cx : MemLp x 2 μ := hf.sub ha
  have cy : MemLp y 2 μ := ha.sub hk
  have orth := p4Q2PZ37BHU_orthogonal b μ hi T law f mf hf y (ma.sub mk) cy (by
    intro g
    filter_upwards [inv g] with U hu
    unfold y
    rw [ia,hu])
  have e (U) : (f U-k U)^2 = (x U)^2 + (y U)^2 + 2*(x U*y U) := by unfold x y; ring
  have a := cx.integrable_sq
  have d := cy.integrable_sq
  have eq : (∫ U, (f U-k U)^2 ∂μ) = (∫ U, (x U)^2 ∂μ) + (∫ U, (y U)^2 ∂μ) := by
    simp_rw [e]
    have s : Integrable (fun U => x U ^ 2 + y U ^ 2) μ := a.add d
    have t : Integrable (fun U => 2 * (x U*y U)) μ := (cx.integrable_mul cy).const_mul 2
    rw [integral_add s t,integral_add a d,integral_const_mul]
    change (∫ U, x U*y U ∂μ) = 0 at orth
    rw [orth,mul_zero,add_zero]
  refine ⟨eq,?_⟩
  change (∫ U, (f U-k U)^2 ∂μ) = (∫ U, (x U)^2 ∂μ) ↔ _
  rw [eq,add_eq_left,integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) d]
  constructor
  · intro he
    filter_upwards [he] with U hu
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hu)
  · intro he
    filter_upwards [he] with U hu
    change (AvgH b T f U-k U)^2 = 0
    exact (sq_eq_zero_iff.mpr (sub_eq_zero.mpr hu))

local notation "VarU" => (fun (b : ℝ) (μ : Measure Cfg) (T : GRS → Cfg → Cfg)
  (f : Cfg → ℝ) => Mom μ (fun U => f U-AvgH b T f U))
local notation "NextU" => (fun (b : ℝ) (T : GRS → Cfg → Cfg) (f : Cfg → ℝ) (p : Ix × Ix) =>
  PE (RatioX b FullT (ExH T p)) (ExH T p) f)

theorem p4Q2PZ37BHU_budget (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : GRS → Cfg → Cfg) (law : LawH T)
    (inv : ∀ i j : Ix, i ≠ j → Function.Involutive (T (GenS i j)))
    (f : Cfg → ℝ) (cf : Continuous f) :
    ∃ p ∈ PairsS, Continuous (NextU b T f p) ∧
      (∫ U, LossH b T f U ∂μ) ≤ VarU b μ T f - VarU b μ T (NextU b T f p) := by
  let P := NextU b T f
  let D := fun p U => (f U-P p U)^2
  let d := fun p => ∫ U, D p U ∂μ
  have cont (p) : Continuous (P p) := by
    obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b FullT (ExH T p) (law.1 _).1
    exact (cf.add (cr.mul (cf.comp (law.1 _).1))).div
      (continuous_const.add cr) (fun U => (add_pos zero_lt_one (pr U)).ne')
  have card : (PairsS).card = 30 := by decide +kernel
  obtain ⟨p,hp,mx⟩ := Finset.exists_max_image PairsS d (Finset.card_pos.mp (by omega))
  refine ⟨p,hp,cont p,?_⟩
  have av : (∫ U, LossH b T f U ∂μ) ≤ d p := by
    change (∫ U, (∑ q ∈ PairsS, D q U)/30 ∂μ) ≤ d p
    rw [integral_div,integral_finset_sum]
    · have h : (∑ q ∈ PairsS, d q) ≤ ∑ _q ∈ PairsS, d p := Finset.sum_le_sum mx
      rw [Finset.sum_const,card,nsmul_eq_mul] at h
      change (∑ q ∈ PairsS, d q)/30 ≤ d p
      norm_num at h
      linarith
    · exact fun q _ => p4Q2PZ37BHD_int μ _ ((cf.sub (cont q)).pow 2)
  have lp (q : Cfg → ℝ) (cq : Continuous q) : MemLp q 2 μ :=
    (memLp_two_iff_integrable_sq cq.measurable.aestronglyMeasurable).mpr
      (p4Q2PZ37BHD_int μ _ (cq.pow 2))
  have hf := lp f cf
  obtain ⟨ck,ik,_⟩ := p4Q2PZ37BHT_project b T law f cf
  have hk : MemLp (AvgH b T f) 2 μ := lp _ ck
  have iv : Function.Involutive (ExH T p) := inv p.1 p.2 (Finset.mem_filter.mp hp).2
  have u := (p4Q2PZ37BHE_invariant b μ hi FullT (ExH T p) (law.1 _) iv f cf.measurable hf).2.2.2
    _ ck.measurable hk (Filter.Eventually.of_forall fun U => ik _ U)
  have v := (p4Q2PZ37BHU_best b μ hi T law (P p) (cont p).measurable
    (lp _ (cont p)) _ ck.measurable hk (fun g => Filter.Eventually.of_forall (ik g))).1
  have u₀ := u.1
  change VarU b μ T f = d p + Mom μ (fun U => P p U-AvgH b T f U) at u₀
  have w : VarU b μ T (P p) ≤ Mom μ (fun U => P p U-AvgH b T f U) :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans_eq v.symm
  exact av.trans (le_sub_iff_add_le.mpr ((add_le_add le_rfl w).trans_eq u₀.symm))

theorem p4Q2PZ37BHU_three (q : Fin 3 → G) :
    (∑ p : Fin 3 × Fin 3, Chord (q p.1) (q p.2)^2) ≤ 18 := by
  have h : (∑ i, ∑ j, chi ((q i)⁻¹*q j)) =
      ∑ k : Fin 4, (∑ i, CoordZ (q i) k)^2 := by
    simp_rw [← p4Q2PZ37BGZ_orbit]
    calc
      _ = ∑ i, ∑ k : Fin 4, ∑ j, CoordZ (q i) k * CoordZ (q j) k :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum,← Finset.sum_mul,sq]
  rw [Fintype.sum_prod_type]
  have e (x y : G) : Chord x y ^ 2 = 2 - 2*chi (x⁻¹*y) := by
    rw [p4Q2PZ37BGM_square]
    ring
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [h]
  have a : 0 ≤ ∑ k : Fin 4, (∑ i, CoordZ (q i) k)^2 := by positivity
  norm_num
  linarith

theorem p4Q2PZ37BHU_seven (q : Fin 7 → G) :
    (∑ p : Fin 7 × Fin 7, Chord (q p.1) (q p.2)^2) ≤ 98 - 2*(∑ k : Fin 4, (∑ i, CoordZ (q i) k)^2) := by
  have h : (∑ i, ∑ j, chi ((q i)⁻¹*q j)) =
      ∑ k : Fin 4, (∑ i, CoordZ (q i) k)^2 := by
    simp_rw [← p4Q2PZ37BGZ_orbit]
    calc
      _ = ∑ i, ∑ k : Fin 4, ∑ j, CoordZ (q i) k * CoordZ (q j) k :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum,← Finset.sum_mul,sq]
  rw [Fintype.sum_prod_type]
  have e (x y : G) : Chord x y ^ 2 = 2 - 2*chi (x⁻¹*y) := by
    rw [p4Q2PZ37BGM_square]
    ring
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [h]
  norm_num

theorem p4Q2PZ37BHU_energy (v x y : Fin 3 → ℝ)
    (hv : ∑ j, v j ^ 2 ≤ 20*180) (hx : ∑ j, x j ^ 2 ≤ 16*144)
    (hy : ∑ j, y j ^ 2 ≤ 16*144) :
    (∑ j, (v j+x j+y j)) ≤ 3*(52*Real.sqrt 3) := by
  have c (f : Fin 3 → ℝ) : (∑ i, f i)^2 ≤ 3*∑ i, f i ^ 2 := by
    simp [Fin.sum_univ_succ]
    nlinarith [sq_nonneg (f 0-f 1),sq_nonneg (f 0-f 2),sq_nonneg (f 1-f 2)]
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have h := Real.sqrt_nonneg 3
  have av : (∑ j, v j) ≤ 60*Real.sqrt 3 := by nlinarith [c v]
  have ax : (∑ j, x j) ≤ 48*Real.sqrt 3 := by nlinarith [c x]
  have ay : (∑ j, y j) ≤ 48*Real.sqrt 3 := by nlinarith [c y]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  linarith

local notation "OddU" => (fun j : Fin 3 => ((true,j,false) : GRS))

theorem p4Q2PZ37BHU_parity (b : ℝ) (T : GRS → Cfg → Cfg) (law : LawH T)
    (bd : ∀ U, (∑ j, |Act (Inc FullT) (T (OddU j) U) - Act (Inc FullT) U|) ≤
      3*(52*Real.sqrt 3)) (U : Cfg) :
    BalH (WH b T U) (Real.exp (52*Real.sqrt 3*|b|)) := by
  let C := 52*Real.sqrt 3*|b|
  let W := WH b T U
  have lower (g : GRS) : 3*W g ≤ Real.exp C * ∑ j, W (CompS (OddU j) g) := by
    let V := T g U
    let d := fun j => Act (Inc FullT) (T (OddU j) V) - Act (Inc FullT) V
    have point (j) : (C-|d j| * |b|+1)*W g ≤ Real.exp C * W (CompS (OddU j) g) := by
      have h : b*d j ≤ |d j| * |b| := by
        rw [mul_comm,← abs_mul]
        exact le_abs_self _
      have p : C-|d j| * |b|+1 ≤ Real.exp (C-b*d j) :=
        le_trans (by linarith : C-|d j| * |b|+1 ≤ C-b*d j+1) (Real.add_one_le_exp _)
      refine (mul_le_mul_of_nonneg_right p (Real.exp_pos _).le).trans_eq ?_
      change Real.exp (C-b*d j) * Real.exp (-b*Act (Inc FullT) V) =
        Real.exp C * Real.exp (-b*Act (Inc FullT) (T (CompS (OddU j) g) U))
      rw [← Real.exp_add,← Real.exp_add,← law.2.2]
      unfold d V
      congr 1
      ring
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => point j
    rw [← Finset.sum_mul,← Finset.mul_sum] at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ W g from (Real.exp_pos _).le)) h
    have t : (∑ j, |d j|)*|b| ≤ 3*(52*Real.sqrt 3)*|b| :=
      mul_le_mul_of_nonneg_right (bd V) (abs_nonneg _)
    have tt : (∑ j, |d j| * |b|) ≤ 3*C := by
      rw [← Finset.sum_mul]
      unfold C
      linarith only [t]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const]
    norm_num
    linarith only [tt]
  have perm (j : Fin 3) (a : Bool) :
      (∑ i : Ix, W (CompS (OddU j) (a,i))) = ∑ i : Ix, W (!a,i) := by
    have inv : ∀ k : Fin 3, ∀ i : Ix, RotS (OddU k) (RotS (OddU k) i) = i := by decide +kernel
    let e : Ix ≃ Ix := ⟨RotS (OddU j),RotS (OddU j),inv j,inv j⟩
    cases a
    · exact Equiv.sum_comp e (fun i => W (true,i))
    · exact Equiv.sum_comp e (fun i => W (false,i))
  have side (a : Bool) : (∑ i : Ix, W (a,i)) ≤ Real.exp C * ∑ i : Ix, W (!a,i) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i => fun _ => lower (a,i)
    rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_comm] at h
    have e : (∑ j, ∑ i : Ix, W (CompS (OddU j) (a,i))) =
        3 * ∑ i : Ix, W (!a,i) := by
      refine (Finset.sum_congr rfl (fun j _ => perm j a)).trans ?_
      rw [Finset.sum_const]
      norm_num
    rw [e] at h
    linarith only [h]
  exact ⟨side false,side true⟩

theorem p4Q2PZ37BHU_rate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : GRS → Cfg → Cfg) (law : LawH T)
    (inv : ∀ i j : Ix, i ≠ j → Function.Involutive (T (GenS i j)))
    (bd : ∀ U, (∑ j, |Act (Inc FullT) (T (OddU j) U) - Act (Inc FullT) U|) ≤
      3*(52*Real.sqrt 3)) (m a : ℝ)
    (scale : 90*m*a*(1+Real.exp (52*Real.sqrt 3*|b|)) ≤ 1)
    (f : Cfg → ℝ) (cf : Continuous f) :
    ∃ p ∈ PairsS, Continuous (NextU b T f p) ∧
      12*m*a*VarU b μ T f ≤ VarU b μ T f - VarU b μ T (NextU b T f p) := by
  obtain ⟨p,hp,c,h⟩ := p4Q2PZ37BHU_budget b μ hi T law inv f cf
  have r : 12*m*a ≤ (2/15)/(1+Real.exp (52*Real.sqrt 3*|b|)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [scale]
  have t := p4Q2PZ37BHT_dissipation b μ hi T law f cf _ (Real.exp_pos _).le
    (p4Q2PZ37BHU_parity b T law bd)
  have v : 0 ≤ VarU b μ T f := integral_nonneg fun _ => sq_nonneg _
  exact ⟨p,hp,c,(mul_le_mul_of_nonneg_right r v).trans (t.trans h)⟩

theorem p4Q2PZ37BHU_cell (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n)
    (k : Fin 4) (x : VO L) (i j : Fin 4) (ne : i ≠ j)
    (t : ZMod L) (ht : t.val < n)
    (touch : x k = t ∨ (k ≠ i ∧ k ≠ j ∧ x k = t+1)) :
    AllQ L (ClosedQ L n k true) x i j ∧
      ((if k = i ∨ k = j then -x k-1 else -x k) = -t-1 ∨
        (k ≠ i ∧ k ≠ j ∧ -x k = -t-1+1)) := by
  have u : (t+1).val = t.val+1 := by
    have e : t+1 = ((t.val+1 : ℕ) : ZMod L) := by rw [Nat.cast_succ,ZMod.natCast_zmod_val]
    rw [e,ZMod.val_natCast_of_lt (by omega)]
  rcases touch with e | ⟨a,b,e⟩
  · by_cases a : k = i
    · subst i
      simp [ne,Ne.symm ne,e,ht,u]
      omega
    by_cases b : k = j
    · subst j
      simp [a,Ne.symm a,e,ht,u]
      omega
    simp [a,b,Ne.symm a,Ne.symm b,e,ht.le]
  · constructor
    · simp [a,b,Ne.symm a,Ne.symm b,e,u,ht]
    · left
      rw [if_neg (not_or.mpr ⟨a,b⟩),e]
      ring

theorem p4Q2PZ37BHU_cut {κ X A : Type} [DecidableEq κ] [MeasurableSpace A]
    (L : ℕ) [NeZero L] (a : ZMod L) (n : ℕ) (hn : 0 < n) (hl : 2*n ≤ L)
    (B : Finset κ) (hb : B.Nonempty) (occ : X → ZMod L → κ → Prop)
    (x y z : X) (rank : X → ℕ) (w F : X → ℝ) (ν : Measure A)
    (full : ∀ i ∈ ArcP L a n, ∀ j ∈ B, occ x i j)
    (keep : ∀ i ∈ ArcP L a n, ∀ j ∈ B, occ x i j →
      occ y i j ∧ occ y (a+(n:ZMod L)+(a+n)-1-i) j)
    (best : rank x = ((ArcP L a n) ×ˢ B).card)
    (bound : (∀ i ∈ ArcP L a (2*n), ∀ j ∈ B, occ y i j) →
      ((ArcP L a (2*n)) ×ˢ B).card ≤ rank y)
    (mass : 2*w x = w y+w z) (f g : A → ℝ) (Z : ℝ) (hz : 0 < Z)
    (ff : Integrable (fun u => f u*f u) ν) (gg : Integrable (fun u => g u*g u) ν)
    (fg : Integrable (fun u => f u*g u) ν)
    (uy : (∫ u, f u*f u ∂ν) = Z*Real.exp (F y))
    (uz : (∫ u, g u*g u ∂ν) = Z*Real.exp (F z))
    (ux : (∫ u, f u*g u ∂ν) = Z*Real.exp (F x)) :
    ∃ (y z : X) (f g : A → ℝ), rank x < rank y ∧ 2*w x = w y+w z ∧
      Integrable (fun u => f u*f u) ν ∧ Integrable (fun u => g u*g u) ν ∧
      Integrable (fun u => f u*g u) ν ∧
      (∫ u, f u*f u ∂ν) = Real.exp (F y) ∧ (∫ u, g u*g u ∂ν) = Real.exp (F z) ∧
      (∫ u, f u*g u ∂ν) = Real.exp (F x) := by
  have h := p4Q2PZ37BHR_rank L a n hn hl B hb (occ x) (occ y) full keep _ _ best bound
  obtain ⟨p,q,t⟩ := p4Q2PZ37BHR_cut ν f g Z _ _ _ hz ff gg fg uy uz ux
  exact ⟨y,z,p,q,h,mass,t⟩

theorem p4Q2PZ37BHU_Hilbert (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : GRS → Cfg → Cfg) (law : LawH T) :
    ∃ P : (Lp ℝ 2 μ) → (Lp ℝ 2 μ), ∀ f,
      (⇑(P f) =ᵐ[μ] AvgH b T (⇑f)) ∧ P (P f) = P f ∧
      (∀ g U, AvgH b T (⇑f) (T g U) = AvgH b T (⇑f) U) ∧
      ∀ k : Lp ℝ 2 μ, (∀ g, ∀ᵐ U ∂μ, k (T g U) = k U) →
        (∫ U, (f U-P f U)*k U ∂μ) = 0 := by
  have m (f : Lp ℝ 2 μ) : Measurable (⇑f) := (Lp.stronglyMeasurable f).measurable
  have h (f : Lp ℝ 2 μ) := p4Q2PZ37BHU_project b μ hi T law (⇑f) (m f) (Lp.memLp f)
  let P := fun f : Lp ℝ 2 μ => (h f).2.1.toLp (AvgH b T (⇑f))
  have e (f : Lp ℝ 2 μ) : ⇑(P f) =ᵐ[μ] AvgH b T (⇑f) := (h f).2.1.coeFn_toLp
  refine ⟨P,fun f => ⟨e f,?_,(h f).2.2.1,?_⟩⟩
  · have z := p4Q2PZ37BHU_best b μ hi T law (⇑(P f)) (m _) (Lp.memLp _)
      _ (h f).1 (h f).2.1 (fun g => Filter.Eventually.of_forall ((h f).2.2.1 g))
    have zero : Mom μ (fun U => P f U-AvgH b T (⇑f) U) = 0 := by
      refine Eq.trans ?_ (integral_zero (μ := μ) Cfg ℝ)
      apply integral_congr_ae
      filter_upwards [e f] with U hu
      exact sq_eq_zero_iff.mpr (sub_eq_zero.mpr hu)
    have le := (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans_eq z.1.symm
    have same := z.2.mp (le_antisymm (zero.le.trans (integral_nonneg fun _ => sq_nonneg _)) le)
    exact Lp.ext ((e (P f)).trans (same.trans (e f).symm))
  · intro k hk
    refine Eq.trans ?_ (p4Q2PZ37BHU_orthogonal b μ hi T law (⇑f) (m _) (Lp.memLp _)
      (⇑k) (m _) (Lp.memLp _) hk)
    apply integral_congr_ae
    filter_upwards [e f] with U hu
    exact congrArg (fun t : ℝ => (f U-t)*k U) hu

theorem p4Q2PZ37BHU_iterate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ (T : GRS → Cfg → Cfg) (R : Obs → Obs), LawH T ∧
      (∀ f : Obs, (∃ p ∈ PairsS, ⇑(R f) = NextU b T (⇑f) p) ∧
        (∫ U, LossH b T (⇑f) U ∂μ) ≤ VarU b μ T (⇑f) - VarU b μ T (⇑(R f))) ∧
      ∀ (f : Obs) (n : ℕ), VarU b μ T (⇑(R^[n] f)) ≤
        (1-(2/15)/(1+Real.exp (112*|b|)))^n * VarU b μ T (⇑f) := by
  obtain ⟨T,law,gen,rate⟩ := p4Q2PZ37BHT_fixed b μ hi
  have step (f : Obs) : ∃ g : Obs, (∃ p ∈ PairsS, ⇑g = NextU b T (⇑f) p) ∧
      (∫ U, LossH b T (⇑f) U ∂μ) ≤ VarU b μ T (⇑f) - VarU b μ T (⇑g) := by
    obtain ⟨p,hp,c,h⟩ := p4Q2PZ37BHU_budget b μ hi T law
      (fun i j ne => (gen i j ne).1) (⇑f) f.continuous
    exact ⟨⟨_,c⟩,⟨p,hp,rfl⟩,h⟩
  choose R hr using step
  refine ⟨T,R,law,hr,?_⟩
  intro f n
  let d := (2/15)/(1+Real.exp (112*|b|))
  have pos : 0 ≤ 1-d := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (by linarith [Real.exp_pos (112*|b|)]))
  have one (g : Obs) : VarU b μ T (⇑(R g)) ≤ (1-d)*VarU b μ T (⇑g) := by
    have h : d*VarU b μ T (⇑g) ≤ VarU b μ T (⇑g)-VarU b μ T (⇑(R g)) :=
      (rate g g.continuous).trans (hr g).2
    linarith only [h]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (one _).trans (mul_le_mul_of_nonneg_left ih pos)

theorem p4Q2PZ37BHU_layer (q : Fin 7 → G) (s : Finset (Fin 7 × Fin 7)) (hs : s.card = 32) :
    (∑ p ∈ s, Chord (q p.1) (q p.2))^2 ≤
      32*(72+2*∑ i, Chord 1 (q i)^2) := by
  let d := fun p : Fin 7 × Fin 7 => Chord (q p.1) (q p.2)
  let a := fun k : Fin 4 => ∑ i, CoordZ (q i) k
  have one : chi (1 : G) = 1 := by
    rw [(p4Q2PZ37BCO_character 1 1).1]
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    norm_num
  have sq1 : (∑ k : Fin 4, CoordZ 1 k ^ 2) = 1 := by
    have h := p4Q2PZ37BGZ_orbit 1 1
    rw [inv_one,mul_one,one] at h
    simpa only [sq] using h
  have dot : (∑ k, CoordZ 1 k*a k) = ∑ i, chi (q i) := by
    unfold a
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [p4Q2PZ37BGZ_orbit,inv_one,one_mul]
  have z : 0 ≤ ∑ k, (a k^2+CoordZ 1 k^2-2*(CoordZ 1 k*a k)) :=
    Finset.sum_nonneg fun k _ => by nlinarith [sq_nonneg (a k-CoordZ 1 k)]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,dot,sq1] at z
  have co (x : G) : Chord 1 x ^ 2 = 2-2*chi x := by
    rw [p4Q2PZ37BGM_square]
    change 2*(1-chi ((1:G)⁻¹*x)) = _
    rw [inv_one,one_mul]
    ring
  have h : (∑ p ∈ s, d p ^ 2) ≤ 98 - 2*∑ k, a k^2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg (d i))).trans (p4Q2PZ37BHU_seven q)
  let t := ∑ p ∈ s, d p
  have cs : 0 ≤ ∑ p ∈ s, (1024*d p^2 - 64*t*d p + t^2) :=
    Finset.sum_nonneg fun p _ => by nlinarith [sq_nonneg (32*d p-t)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_const,hs,nsmul_eq_mul] at cs
  change t^2 ≤ _
  simp only [co,Finset.sum_sub_distrib,← Finset.mul_sum]
  norm_num at cs ⊢
  unfold t at cs ⊢
  linarith

theorem p4Q2PZ37BHU_layers (q : Fin 3 → Fin 7 → G) (s : Fin 3 → Finset (Fin 7 × Fin 7))
    (hs : ∀ j, (s j).card = 32) (budget : (∑ j, ∑ i, Chord 1 (q j i)^2) ≤ 36) :
    (∑ j, ((∑ p ∈ s j, Chord (q j p.1) (q j p.2))/2)^2) ≤ 16*144 := by
  have h (j) : ((∑ p ∈ s j, Chord (q j p.1) (q j p.2))/2)^2 ≤
      8*(72+2*∑ i, Chord 1 (q j i)^2) := by
    linarith only [p4Q2PZ37BHU_layer (q j) (s j) (hs j)]
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  norm_num at budget ⊢
  linarith only [budget]

local notation "DiffU" => (fun (a : Ix → G) (j : Fin 3) (p : Ix) =>
  Chord (a p) (a (j-Prod.fst p,Prod.snd p)))

theorem p4Q2PZ37BHU_axes (a : Ix → G) :
    (∑ j : Fin 3, ∑ p : Ix, DiffU a j p ^ 2) ≤ 36 := by
  have side (c : Bool) : (∑ i : Fin 3, ∑ j : Fin 3, DiffU a j (i,c) ^ 2) ≤ 18 := by
    have h := p4Q2PZ37BHU_three (fun i => a (i,c))
    rw [Fintype.sum_prod_type] at h
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro i _
    let e : Fin 3 ≃ Fin 3 := ⟨fun j => j-i,fun j => j+i,fun j => sub_add_cancel j i,
      fun j => add_sub_cancel_right j i⟩
    exact Equiv.sum_comp e (fun j => Chord (a (i,c)) (a (j,c)) ^ 2)
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Finset.sum_add_distrib]
  exact (add_le_add (side true) (side false)).trans (by norm_num)

theorem p4Q2PZ37BHU_vertical (a : Ix → G) (v : Fin 3 → ℝ)
    (h : ∀ j, |v j| ≤ 5*∑ p, DiffU a j p) :
    (∑ j, v j ^ 2) ≤ 20*180 := by
  have one (j : Fin 3) : v j ^ 2 ≤ 100*∑ p, DiffU a j p ^ 2 := by
    let s := Finset.univ.filter (fun p : Ix => j-p.1 ≠ p.1)
    have size : ∀ i : Fin 3, (Finset.univ.filter (fun p : Ix => i-p.1 ≠ p.1)).card = 4 :=
      by decide +kernel
    let t := ∑ p ∈ s, DiffU a j p
    have eq : t = ∑ p, DiffU a j p := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p hp out
      have z : j-p.1 = p.1 := by
        by_contra ne
        exact out (Finset.mem_filter.mpr ⟨hp,ne⟩)
      have e : (j-p.1,p.2) = p := Prod.ext z rfl
      change Chord (a p) (a (j-p.1,p.2)) = 0
      rw [e]
      have u : chi (1 : G) = 1 := by
        rw [(p4Q2PZ37BCO_character 1 1).1]
        change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
        norm_num
      simp only [inv_mul_cancel,u]
      norm_num
    have cs : 0 ≤ ∑ p ∈ s, (16*DiffU a j p^2 - 8*t*DiffU a j p + t^2) :=
      Finset.sum_nonneg fun p _ => by nlinarith [sq_nonneg (4*DiffU a j p-t)]
    have card : s.card = 4 := size j
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_const,card,nsmul_eq_mul] at cs
    have b : (∑ p ∈ s, DiffU a j p^2) ≤ ∑ p, DiffU a j p^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
    have k : |v j| ≤ 5*t := by rw [eq]; exact h j
    have m := pow_le_pow_left₀ (abs_nonneg _) k 2
    rw [sq_abs] at m
    norm_num at cs
    unfold t at cs m
    linarith only [b,m,cs]
  refine (Finset.sum_le_sum fun j _ => one j).trans ?_
  rw [← Finset.mul_sum]
  linarith only [p4Q2PZ37BHU_axes a]

theorem p4Q2PZ37BHU_aggregate (a : Ix → G) (q : Bool → Fin 3 → Fin 7 → G)
    (s : Bool → Fin 3 → Finset (Fin 7 × Fin 7)) (hs : ∀ c j, (s c j).card = 32)
    (arms : Bool → Ix → G)
    (disp : ∀ c j, (∑ i, Chord 1 (q c j i)^2) = ∑ p, DiffU (arms c) j p ^ 2)
    (v z : Fin 3 → ℝ) (vert : ∀ j, |v j| ≤ 5*∑ p, DiffU a j p)
    (faces : ∀ j, |z j| ≤ |v j| +
      (∑ p ∈ s false j, Chord (q false j p.1) (q false j p.2))/2 +
      (∑ p ∈ s true j, Chord (q true j p.1) (q true j p.2))/2) :
    (∑ j, |z j|) ≤ 3*(52*Real.sqrt 3) := by
  have b (c) : (∑ j, ∑ i, Chord 1 (q c j i)^2) ≤ 36 := by
    simp_rw [disp]
    exact p4Q2PZ37BHU_axes (arms c)
  have h := p4Q2PZ37BHU_vertical a (fun j => |v j|) (by
    intro j
    rw [abs_abs]
    exact vert j)
  exact (Finset.sum_le_sum fun j _ => faces j).trans
    (p4Q2PZ37BHU_energy _ _ _ h (p4Q2PZ37BHU_layers _ _ (hs false) (b false))
      (p4Q2PZ37BHU_layers _ _ (hs true) (b true)))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_change
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_L2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_inv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_integrate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_best
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_three
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_seven
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_parity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_cell
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_Hilbert
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_layers
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_axes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_vertical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHU_aggregate
