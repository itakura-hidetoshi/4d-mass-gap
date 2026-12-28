import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralEndpointTransportWeightedDescentV1_PZ37BIZ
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
set_option maxHeartbeats 12000000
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
local instance bjaProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

set_option quotPrecheck false
local notation "MidZ" => (fun i : Ix => Arm (i,1))
local notation "SixZ" => (Finset.image MidZ Finset.univ)
local notation "EndZ" => (fun (U : Cfg) (i : Ix) (j : Fin 3) => InvT i.2 (U (Arm (i,j))))
local notation "LabZ" => (fun (U : Cfg) (i : Ix) => EndZ U i 0)
local notation "BaseZ" => (fun (U : Cfg) (i : Ix) => EndZ U i 2)
local notation "PhiZ" => (fun (a b : G) (x : G) => a*x⁻¹*b⁻¹)
local notation "PermZ" => (fun (g : GRS) (i : Ix) => RotS (InvH g) i)
local notation "ChartZ" => (fun (a b : Ix → G) (y : Ix → G) (i : Ix) => PhiZ (a i) (b i) (y i))
local notation "DoZ" => (fun (a b : Ix → G) (g : GRS) (y : Ix → G) =>
  ChartZ (fun i => (b i)⁻¹) (fun i => (a i)⁻¹) (fun i => ChartZ a b y (PermZ g i)))
local notation "StarZ" => (fun n : ℕ => Fin n × (Fin 3 → Fin (n-1)))
local notation "CenterZ" => (fun (n : ℕ) (z : StarZ n) =>
  (Fin.cons (2*(z.1.val : ℤ)) (fun j => 2*((z.2 j).val : ℤ)+1) : Site))
local notation "FaceZ" => (fun (n : ℕ) (z : StarZ n) (i : Ix) =>
  ((CenterZ n z + (Fan i).1,(Fan i).2) : IP))
set_option quotPrecheck true


local notation "PlanesD" => PeriodicHypercubicAxisPair
local notation "InD" => (fun (L : ℕ) (x : Site) => Set.range x ⊆ Set.Ico (0 : ℤ) (L : ℤ))
local notation "CoreD" => (fun (L : ℕ) (p : IP) =>
  InD L (Prod.fst p) ∧ Prod.fst p (Prod.fst (Subtype.val (Prod.snd p)))+1 < (L : ℤ) ∧
  Prod.fst p (Prod.snd (Subtype.val (Prod.snd p)))+1 < (L : ℤ))
local notation "MoveD" => (fun (z : Site) (U : Cfg) (l : IE) => U (z+Prod.fst l,Prod.snd l))


local notation "HideE" => (fun (U : Cfg) (l : IE) => ite (Prod.snd l = 0) (1 : G) (U l))
local notation "ProjE" => (fun (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) => PE (RatioX b D T) T)


local notation "OuterV" => (((-Un 1 - Un 1 : Site), (0 : Fin 4)) : IE)
local notation "MarkedV" => (fun (c : Bool) (l : IE) => l = OuterV ∨ l = MidZ (0,c))
local notation "TestV" => (fun (c : Bool) (g : G) (l : IE) => ite (MarkedV c l) g (1 : G))
local notation "ChangeV" => (fun (c : Bool) (p : IP) =>
  decide (MarkedV c (IR p 0)) ≠ decide (MarkedV c (IR p 2)))
local notation "SwitchV" => (GenS (0,false) (0,true))

local notation "Zv" => (fun g : G => Subtype.val g 0 0)
local notation "Wv" => (fun g : G => Subtype.val g 0 1)
local notation "Lv" => (fun (x y : ℂ) (t : ℝ) => x*(Real.cos t : ℂ)+y*(Real.sin t : ℂ))
local notation "Mv" => (fun (i j : ℕ) (g : G) =>
  (Zv g * star (Zv g))^i * (Wv g * star (Wv g))^j)
local notation "RateBIV" => (fun (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) (V : Cfg) =>
  RatioX b D T V/(1+RatioX b D T V))

local notation "LeftY" => (fun (e : IE) (g : G) (U : Cfg) (l : IE) =>
  ite (l = e) (g * U l) (U l))

local notation "ShiftBiz" => (fun (a : Site) (e : IE) => ((Prod.fst e + a, Prod.snd e) : IE))
local notation "ZoneZ" => (fun a : Site => Finset.image (ShiftBiz a) SixZ)
local notation "JumpZ" => (fun (z : Site) (A : Cfg → Cfg) (U : Cfg) (l : IE) =>
  A (fun e : IE => U (ShiftBiz z e)) (Prod.fst l-z,Prod.snd l))
local notation "NbrJ" => p4Q2PZ37AZC_neighbors
local notation "RateJ" => p4Q2PZ37AYV_rate
local notation "ReachJ" => p4Q2PZ37AYV_reach
local notation "BdryJ" => p4Q2PZ37AZD_boundary
local notation "RefJ" => p4Q2PZ37AZF_refresh
local notation "HaloJ" => (fun e : IE => NbrJ e ∪
  (Finset.biUnion (Inc (Singleton.singleton e : Finset IE)) p4Q2PZ37AXY_boundary))

theorem p4Q2PZ37BJA_buffer (F : Finset IE) (n : ℕ) :
    ∃ S : Finset IE, (∀ e ∈ S, e.2 = 0) ∧ (∀ e ∈ F, e.2 = 0 → e ∈ S) ∧
      ∀ A B : Cfg, (∀ l : IE, l.2 ≠ 0 → A l = B l) →
        ∀ e ∈ F, ∀ k < n, ¬ ReachJ S (BdryJ S A B) k e := by
  induction n generalizing F with
  | zero =>
    refine ⟨F.filter (fun e => e.2 = 0),fun _ h => (Finset.mem_filter.mp h).2,
      fun _ h t => Finset.mem_filter.mpr ⟨h,t⟩,?_⟩
    intro A B _ e _ k hk
    omega
  | succ n ih =>
    let J := F ∪ F.biUnion HaloJ
    obtain ⟨S,t,inc,h⟩ := ih J
    refine ⟨S,t,fun e he => inc e (Finset.mem_union_left _ he),?_⟩
    intro A B eq e he k hk r
    have sub : ∀ f ∈ HaloJ e, f ∈ J :=
      fun f hf => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,hf⟩)
    cases k with
    | zero =>
      obtain ⟨_,f,hf,out,ne⟩ := Finset.mem_filter.mp r
      exact ne (eq f (fun a => out (inc f (sub f (Finset.mem_union_left _ hf)) a)))
    | succ k =>
      obtain ⟨f,_,c,hr⟩ := r
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero c)
      obtain ⟨i,j⟩ := Finset.mem_filter.mp hp
      exact h A B eq f (sub f (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,i,j⟩)))
        k (by omega) hr

theorem p4Q2PZ37BJA_mix (b : ℝ) (hb : |b| < 1/72) (F : Finset IE) (n : ℕ)
    (f : Obs) (loc : Local F f) :
    ∃ S : Finset IE, (∀ e ∈ S, e.2 = 0) ∧ ∀ U : Cfg,
      |RefJ b S f U - RefJ b S f (HideE U)| ≤
        (2*‖f‖)*(F.card * ((RateJ b)^n * RateJ b / (1-RateJ b))) := by
  obtain ⟨S,t,inc,h⟩ := p4Q2PZ37BJA_buffer F n
  refine ⟨S,t,?_⟩
  intro U
  have a : ∀ l : IE, l.2 ≠ 0 → U l = HideE U l := fun _ e => (if_neg e).symm
  have q := p4Q2PZ37AYV_rate_lt_one b hb
  have nn := p4Q2PZ37AYV_rate_nonneg b
  obtain ⟨γ,_,u,v,g⟩ := p4Q2PZ37AZD_genuine_spatial_comparison b S U (HideE U) q
  refine (p4Q2PZ37AZE_coupling_observable b S F U (HideE U) γ u v f f.continuous ‖f‖
    (norm_nonneg _) (fun V => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm V) loc).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← nsmul_eq_mul,← Finset.sum_const (s := F)]
  apply Finset.sum_le_sum
  intro e he
  by_cases m : e ∈ S
  · exact g e n m (h U (HideE U) a e he)
  have eq := a e (fun z => m (inc e he z))
  rw [p4Q2PZ37AZD_real_exterior b S U (HideE U) γ u v e m,if_neg (not_not.mpr eq)]
  exact div_nonneg (mul_nonneg (pow_nonneg nn _) nn) (sub_nonneg.mpr q.le)

theorem p4Q2PZ37BJA_refresh (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset IE) (hi : SK b S ∘ₘ μ = μ)
    (h : Cfg → ℝ) (mh : Measurable h) (ih : Integrable h μ)
    (ext : ∀ U V : Cfg, (∀ e ∉ S, U e = V e) → h U = h V) (f : Obs) :
    (∫ U, h U * f U ∂μ) = ∫ U, h U * RefJ b S f U ∂μ := by
  let w := fun U => h U * f U
  have iw : Integrable w μ := by
    have a : Integrable (fun U => f U * h U) μ :=
      ih.bdd_mul f.continuous.aestronglyMeasurable
        (show ∀ᵐ U ∂μ, ‖f U‖ ≤ ‖f‖ from Eventually.of_forall fun U => f.norm_coe_le_norm U)
    exact a.congr (Eventually.of_forall fun U => mul_comm _ _)
  have i : Integrable w (SK b S ∘ₘ μ) := by rw [hi]; exact iw
  have j := ProbabilityTheory.Kernel.integral_comp (κ := Kernel.const Unit μ)
    (η := SK b S) (a := ()) (f := w) i
  change (∫ U, w U ∂(SK b S ∘ₘ μ)) = ∫ U, ∫ V, w V ∂Single b S U ∂μ at j
  rw [hi] at j
  refine j.trans (integral_congr_ae (Eventually.of_forall fun U => ?_))
  have hp : Continuous (Patch S U) :=
    (p4Q2PZ37AYF_patch_cont S).comp (continuous_const.prodMk continuous_id)
  have mw : StronglyMeasurable w := (mh.mul f.continuous.measurable).stronglyMeasurable
  unfold p4Q2PZ37AZF_refresh p4Q2PZ37AYY_single
  dsimp only
  rw [integral_map_of_stronglyMeasurable hp.measurable mw,
    integral_map_of_stronglyMeasurable hp.measurable f.continuous.stronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact congrArg (fun z => z * f (Patch S U x)) (ext (Patch S U x) U
    (fun e he => by simp only [p4Q2PZ37AYF_patch,dif_neg he]))

theorem p4Q2PZ37BJA_pair (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset IE) (hi : SK b S ∘ₘ μ = μ)
    (x : Lp ℝ 2 μ) (h : Cfg → ℝ) (mh : Measurable h) (eq : ⇑x =ᵐ[μ] h)
    (ext : ∀ U V : Cfg, (∀ e ∉ S, U e = V e) → h U = h V) (f : Obs) :
    ⟪x,I2[μ] f⟫_ℝ = ⟪x,I2[μ] (⟨RefJ b S f,p4Q2PZ37AZF_refresh_cont b S f f.continuous⟩ : Obs)⟫_ℝ := by
  have j (u : Obs) : ⟪x,I2[μ] u⟫_ℝ = ∫ U, h U * u U ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [eq,ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) u] with U a d
    change (I2[μ] u) U * x U = h U * u U
    rw [a,d,mul_comm]
  rw [j,j]
  exact p4Q2PZ37BJA_refresh b μ S hi h mh
    (((Lp.memLp x).integrable (by norm_num)).congr eq) ext f

theorem p4Q2PZ37BJA_tail (b : ℝ) (hb : |b| < 1/72) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (x : Lp ℝ 2 μ)
    (tail : ∀ S : Finset IE, (∀ e ∈ S, e.2 = 0) →
      ∃ h : Cfg → ℝ, Measurable h ∧ ⇑x =ᵐ[μ] h ∧
        ∀ U V : Cfg, (∀ e ∉ S, U e = V e) → h U = h V)
    (q : condExpL2 ℝ ℝ m.property x = 0) : x = 0 := by
  apply p4Q2PZ37BIX_joint μ
  intro F f loc
  rw [inner_zero_right,real_inner_comm]
  let K : Obs →L[ℝ] ℝ := (innerSL ℝ x).comp (I2[μ])
  change K f = 0
  have c : Continuous HideE := by
    apply continuous_pi
    intro l
    by_cases h : l.2 = 0
    · simp only [h,ite_true]
      exact continuous_const
    simp only [h,ite_false]
    exact continuous_apply _
  have bound (n : ℕ) : |K f| ≤ ‖K‖ * ((2*‖f‖)*(F.card *
      ((RateJ b)^n * RateJ b / (1-RateJ b)))) := by
    obtain ⟨S,t,est⟩ := p4Q2PZ37BJA_mix b hb F n f loc
    obtain ⟨h,mh,eq,ext⟩ := tail S t
    let u : Obs := ⟨RefJ b S f,p4Q2PZ37AZF_refresh_cont b S f f.continuous⟩
    let v : Obs := ⟨u ∘ HideE,u.continuous.comp c⟩
    have mg : Measurable[m.val] (⇑v) := by
      rw [space]
      exact u.continuous.measurable.comp (show Measurable[MeasurableSpace.comap HideE
        (inferInstance : MeasurableSpace Cfg)] HideE from measurable_iff_comap_le.mpr le_rfl)
    have ah : AEStronglyMeasurable[m.val] (⇑(I2[μ] v)) μ :=
      ⟨v,mg.stronglyMeasurable,ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) v⟩
    have z := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property x (I2[μ] v) ah
    rw [q] at z
    change ⟪(0 : Lp ℝ 2 μ),I2[μ] v⟫_ℝ = K v at z
    rw [inner_zero_left] at z
    have e : K f = K (u-v) := by
      rw [map_sub,← z,sub_zero]
      exact p4Q2PZ37BJA_pair b μ S (hi S) x h mh eq ext f
    rw [e,← Real.norm_eq_abs]
    refine (K.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have nn := p4Q2PZ37AYV_rate_nonneg b
    have d := sub_pos.mpr (p4Q2PZ37AYV_rate_lt_one b hb)
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro U
    rw [Real.norm_eq_abs]
    exact est U
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (p4Q2PZ37AYV_rate_nonneg b)
    (p4Q2PZ37AYV_rate_lt_one b hb)
  have lim := (((((t.mul_const (RateJ b)).div_const (1-RateJ b)).const_mul (F.card : ℝ)).const_mul
    (2*‖f‖)).const_mul ‖K‖)
  have a := ge_of_tendsto lim (Eventually.of_forall bound)
  simpa using a

theorem p4Q2PZ37BJA_descent (b : ℝ) (hb : |b| < 1/72) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (x : Lp ℝ 2 μ)
    (tail : ∀ S : Finset IE, (∀ e ∈ S, e.2 = 0) →
      ∃ h : Cfg → ℝ, Measurable h ∧ ⇑x =ᵐ[μ] h ∧
        ∀ U V : Cfg, (∀ e ∉ S, U e = V e) → h U = h V) :
    (condExpL2 ℝ ℝ m.property x).val = x := by
  letI : Fact (m.val ≤ (inferInstance : MeasurableSpace Cfg)) := ⟨m.property⟩
  let g := condExpL2 ℝ ℝ m.property x
  have q : condExpL2 ℝ ℝ m.property (x-g.val) = 0 := by
    rw [map_sub,show condExpL2 ℝ ℝ m.property g.val = g from
      Submodule.orthogonalProjection_mem_subspace_eq_self g]
    exact sub_self g
  symm
  apply sub_eq_zero.mp
  refine p4Q2PZ37BJA_tail b hb μ hi m space (x-g.val) ?_ q
  intro S t
  obtain ⟨h,mh,r,ext⟩ := tail S t
  have sm : AEStronglyMeasurable[m.val] (⇑g.val) μ := g.property
  obtain ⟨u,mu,eu⟩ := sm
  have k : Measurable[m.val] u := mu.measurable
  refine ⟨fun U => h U - u U,mh.sub (k.mono m.property le_rfl),?_,?_⟩
  · filter_upwards [Lp.coeFn_sub x g.val,r,eu] with U a c d
    change (x-g.val) U = x U - g.val U at a
    rw [a,c,d]
  intro U V e
  change h U - u U = h V - u V
  rw [ext U V e]
  have hid : HideE V = HideE U := by
    funext l
    by_cases p : l.2 = 0
    · simp [p]
    simp only [if_neg p]
    exact (e l (fun z => p (t l z))).symm
  rw [space] at k
  obtain ⟨s,_,hs⟩ := k (measurableSet_singleton (u U))
  have mem : U ∈ HideE ⁻¹' s := by rw [hs]; exact rfl
  have ne : V ∈ HideE ⁻¹' s := by
    change HideE V ∈ s
    rw [hid]
    exact mem
  rw [hs] at ne
  have eq : u V = u U := ne
  rw [eq]

theorem p4Q2PZ37BJA_kernel (b : ℝ) (hb : |b| < 1/72) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (A : Cfg → Cfg) (ha : GoodV SixZ A) (ia : Function.Involutive A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (x : Lp ℝ 2 μ) (fix : ∀ z : Site, ∀ᵐ U ∂μ, x (JumpZ z A U) = x U)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (q : condExpL2 ℝ ℝ m.property x = 0) : x = 0 := by
  refine p4Q2PZ37BJA_tail b hb μ hi m space x ?_ q
  intro S t
  obtain ⟨h,mh,rep,ext,_⟩ := p4Q2PZ37BIZ_descend b μ hi A ha ia act x fix S x
    (Lp.stronglyMeasurable x).measurable EventuallyEq.rfl
  refine ⟨h,mh,rep,fun U V e => ext U V ?_⟩
  intro l hl
  exact e l (hl.elim id (fun a z => a (t l z)))

theorem p4Q2PZ37BJA_actual (b : ℝ) (hb : |b| < 1/72) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ (m : Set.Iic (inferInstance : MeasurableSpace Cfg)) (A : Cfg → Cfg)
      (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
      m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
      GoodV SixZ A ∧
      (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ i, GoodV (D i) (T i)) ∧ (∀ i, Function.Involutive (T i)) ∧
      (∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2)) ∧
      (∀ i, ∃ z : Site, T i = (fun U l => A (fun e => U (e.1+z,e.2)) (l.1-z,l.2))) ∧
      ∀ x : Lp ℝ 2 μ, (∀ i, ∀ᵐ U ∂μ, x (T i U) = x U) →
        condExpL2 ℝ ℝ m.property x = 0 → x = 0 := by
  obtain ⟨m,space⟩ := p4Q2PZ37BIE_spacetime
  obtain ⟨A,D,T,ha,act,good,inv,cover,only⟩ := p4Q2PZ37BIJ_family
  have ia : Function.Involutive A := by
    obtain ⟨i,e⟩ := cover 0
    have u : T i = A := by funext U; simpa only [sub_zero] using e U
    rw [← u]
    exact inv i
  refine ⟨m,A,D,T,space,ha,act,good,inv,cover,?_,?_⟩
  · intro i
    obtain ⟨z,h⟩ := only i
    refine ⟨z,?_⟩
    rw [h]
    simp only [neg_neg,sub_eq_add_neg]
  intro x h q
  refine p4Q2PZ37BJA_kernel b hb μ hi A ha ia act x ?_ m space q
  intro z
  obtain ⟨i,e⟩ := cover z
  have eq : JumpZ z A = T i := by
    funext U
    have u := e (fun l => U (l.1+z,l.2))
    simp only [sub_add_cancel] at u
    exact u.symm
  rw [eq]
  exact h i

theorem p4Q2PZ37BJA_hidden (μ : Measure Cfg)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (T : Cfg → Cfg) (mp : Measure.QuasiMeasurePreserving T μ μ)
    (hid : ∀ U, HideE (T U) = HideE U) (g : lpMeas ℝ ℝ m.val 2 μ) :
    ∀ᵐ U ∂μ, g.val (T U) = g.val U := by
  have sm : AEStronglyMeasurable[m.val] (⇑g.val) μ := g.property
  obtain ⟨f,mf,ef⟩ := sm
  have k : Measurable[m.val] f := mf.measurable
  rw [space] at k
  filter_upwards [ef,mp.ae ef] with U h j
  rw [j,h]
  obtain ⟨s,_,hs⟩ := k (measurableSet_singleton (f U))
  have mem : U ∈ HideE ⁻¹' s := by rw [hs]; exact rfl
  have ne : T U ∈ HideE ⁻¹' s := by
    change HideE (T U) ∈ s
    rw [hid]
    exact mem
  rw [hs] at ne
  exact ne

theorem p4Q2PZ37BJA_words (b : ℝ) (hb : |b| < 1/72) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ (m : Set.Iic (inferInstance : MeasurableSpace Cfg)) (A : Cfg → Cfg)
      (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
      m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
      GoodV SixZ A ∧
      (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ i, GoodV (D i) (T i)) ∧ (∀ i, Function.Involutive (T i)) ∧
      (∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2)) ∧
      (∀ i, ∃ z : Site, T i = (fun U l => A (fun e => U (e.1+z,e.2)) (l.1-z,l.2))) ∧
      ∃ P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ,
        (∀ i f, ⇑(P i f) =ᵐ[μ] ProjE b (D i) (T i) (⇑f)) ∧
        (∀ x : Lp ℝ 2 μ, (∀ i, ∀ᵐ U ∂μ, x (T i U) = x U) ↔
          (condExpL2 ℝ ℝ m.property x).val = x) ∧
        (∀ (F : Finset IE) (f : Obs), Local F f → ∀ ε : ℝ, 0 < ε →
          ∃ l : List ℕ, ‖l.foldr (fun i z => P i z) (I2[μ] f) -
            (condExpL2 ℝ ℝ m.property (I2[μ] f)).val‖ < ε) ∧
        ∀ S : Finset (Lp ℝ 2 μ), ∃ M : ℕ, ∀ x ∈ S, condExpL2 ℝ ℝ m.property x = 0 →
          ∃ l : List ℕ, l.length ≤ M ∧ ‖l.foldr (fun i z => P i z) x‖ ≤ ‖x‖/2 := by
  obtain ⟨m,A,D,T,space,ha,act,good,inv,cover,only,ker⟩ := p4Q2PZ37BJA_actual b hb μ hi
  obtain ⟨P,rep,idem,sym,fixed,_⟩ := p4Q2PZ37BIE_family b μ hi D T good inv
  have spatial (i : ℕ) (g : lpMeas ℝ ℝ m.val 2 μ) : P i g.val = g.val := by
    apply (fixed i _).mpr
    have qm : Measure.QuasiMeasurePreserving (T i) μ μ := by
      refine ⟨(good i).1.measurable,?_⟩
      rw [p4Q2PZ37BHE_map b μ hi _ _ (good i) (inv i)]
      exact withDensity_absolutelyContinuous _ _
    refine p4Q2PZ37BJA_hidden μ m space (T i) qm ?_ g
    obtain ⟨z,ez⟩ := only i
    intro U
    funext l
    by_cases h : l.2 = 0
    · simp [h]
    simp only [if_neg h,ez]
    refine (p4Q2PZ37BHE_out SixZ A ha (fun e : IE => U (e.1+z,e.2)) (l.1-z,l.2) ?_).trans ?_
    · intro mem
      obtain ⟨j,_,e⟩ := Finset.mem_image.mp mem
      have t : ∀ k : Ix, (MidZ k).2 = 0 := by decide +kernel
      exact h ((congrArg Prod.snd e).symm.trans (t j))
    · change U (l.1-z+z,l.2) = U l
      rw [sub_add_cancel]
  have pk : ∀ x, (∀ i, P i x = x) → condExpL2 ℝ ℝ m.property x = 0 → x = 0 :=
    fun x fx => ker x (fun i => (fixed i x).mp (fx i))
  have cls := (p4Q2PZ37BIC_L2 μ m P spatial).mpr pk
  have orth (x : Lp ℝ 2 μ) (q : condExpL2 ℝ ℝ m.property x = 0)
      (y : Lp ℝ 2 μ) (fy : ∀ i, P i y = y) : ⟪y,x⟫_ℝ = 0 := by
    have mem : y ∈ lpMeas ℝ ℝ m.val 2 μ := by
      rw [← (cls y).mp fy]
      exact (condExpL2 ℝ ℝ m.property y).property
    have h := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property x y mem
    rw [q] at h
    change ⟪(0 : Lp ℝ 2 μ),y⟫_ℝ = ⟪x,y⟫_ℝ at h
    rw [inner_zero_left] at h
    rw [real_inner_comm,← h]
  refine ⟨m,A,D,T,space,ha,act,good,inv,cover,only,P,rep,?_,?_,?_⟩
  · intro x
    exact (forall_congr' (fun i => (fixed i x).symm)).trans (cls x)
  · intro F f _ ε he
    let x := I2[μ] f
    letI : Fact (m.val ≤ (inferInstance : MeasurableSpace Cfg)) := ⟨m.property⟩
    let g := condExpL2 ℝ ℝ m.property x
    have q : condExpL2 ℝ ℝ m.property (x-g.val) = 0 := by
      rw [map_sub,show condExpL2 ℝ ℝ m.property g.val = g from
        Submodule.orthogonalProjection_mem_subspace_eq_self g]
      exact sub_self g
    obtain ⟨y,L,fy,h,_,_,lim⟩ := p4Q2PZ37BIP_strong P sym idem x
    have eq : y = g.val := by
      have a := orth _ q (y-g.val) (fun i => by rw [map_sub,fy,spatial])
      have b := h (y-g.val) (fun i => by rw [map_sub,fy,spatial])
      apply sub_eq_zero.mp
      rw [inner_sub_right] at a b
      have u : ⟪y-g.val,y-g.val⟫_ℝ = 0 := by
        rw [inner_sub_right]
        exact sub_eq_zero.mpr ((sub_eq_zero.mp b).symm.trans (sub_eq_zero.mp a))
      exact inner_self_eq_zero.mp u
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp lim ε he).exists
    rw [eq,dist_eq_norm] at hn
    exact ⟨L n,hn⟩
  intro S
  have sel (x : Lp ℝ 2 μ) : ∃ l : List ℕ, condExpL2 ℝ ℝ m.property x = 0 →
      ‖l.foldr (fun i z => P i z) x‖ ≤ ‖x‖/2 := by
    by_cases q : condExpL2 ℝ ℝ m.property x = 0
    · obtain ⟨l,h⟩ := p4Q2PZ37BIM_half P sym idem x (orth x q)
      exact ⟨l,fun _ => h⟩
    exact ⟨[],fun e => (q e).elim⟩
  choose l h using sel
  exact ⟨S.sup (fun x => (l x).length),fun x hx q =>
    ⟨l x,Finset.le_sup (f := fun x => (l x).length) hx,h x q⟩⟩

theorem p4Q2PZ37BJA_split (g : G) (i j : Fin 2) (x y : ℂ) :
    2 * g.val 0 i * g.val 1 j * x * y =
      (g.val 0 i * g.val 1 j + g.val 0 j * g.val 1 i) * x * y +
      (if i = j then 0 else if i = 0 then 1 else -1) * x * y := by
  have d := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  rw [Matrix.det_fin_two] at d
  by_cases eq : i = j
  · subst j
    rw [if_pos rfl]
    ring
  rw [if_neg eq]
  by_cases h : i = 0
  · rw [if_pos h,h,show j = 1 by omega]
    linear_combination (x*y)*d
  rw [if_neg h,show i = 1 by omega,show j = 0 by omega]
  linear_combination -(x*y)*d

theorem p4Q2PZ37BJA_transition (g : G) (i j : ℕ) (s t : ℂ) :
    let a := g.val 0 0
    let b := g.val 0 1
    let c := g.val 1 0
    let d := g.val 1 1
    let u := a*s+b*t
    let v := c*s+d*t
    let z := u^i*v^j
    ((i:ℂ)+j+2)*a*z*v =
      ((i:ℂ)+1)*a*z*v + ((j:ℂ)+1)*c*z*u + ((j:ℂ)+1)*t*z ∧
    ((i:ℂ)+j+2)*b*z*v =
      ((i:ℂ)+1)*b*z*v + ((j:ℂ)+1)*d*z*u - ((j:ℂ)+1)*s*z := by
  intro a b c d u v z
  have det : a*d-b*c = 1 := by
    have h := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
    rw [Matrix.det_fin_two] at h
    exact h
  have e : a*v-c*u = t := by unfold u v; linear_combination t*det
  have h : b*v-d*u = -s := by unfold u v; linear_combination -s*det
  constructor
  · linear_combination (((j:ℂ)+1)*z)*e
  linear_combination (((j:ℂ)+1)*z)*h

theorem p4Q2PZ37BJA_current (b : ℝ) (D : Finset IE) (U V : Cfg) :
    (1-2/(1+IW b D V/IW b D U)) + (1-2/(1+IW b D U/IW b D V)) = 0 ∧
    (1-2/(1+IW b D V/IW b D U)) =
      (IW b D V-IW b D U)/(IW b D V+IW b D U) := by
  have a : 0 < IW b D U := Real.exp_pos _
  have c : 0 < IW b D V := Real.exp_pos _
  have e : 1 + IW b D V/IW b D U = (IW b D V+IW b D U)/IW b D U := by field_simp; ring
  have h : 1 + IW b D U/IW b D V = (IW b D V+IW b D U)/IW b D V := by field_simp
  rw [e,h,div_div_eq_mul_div,div_div_eq_mul_div]
  constructor <;> field_simp <;> ring

theorem p4Q2PZ37BJA_four (b : ℝ) (J : Finset ℕ) (t : ℕ → ℝ) (σ : ℕ → ℕ)
    (k : ℕ) (code : ↥J → Fin k → Fin 6)
    (state : ↥J → ℕ → ℕ) (step : ℕ → ℕ → Fin 6 → ℕ)
    (start : ∀ i j, state i 0 = state j 0)
    (advance : ∀ i (a : Fin k), state i (a.val+1) = step a.val (state i a.val) (code i a))
    (last : ∀ i, state i k = i.val)
    (loop : ∀ i : ↥J, (∃ a, 4 ≤ (code i a).val) →
      ∃ (D : Finset IE) (U V : Cfg),
        t i.val = 1-2/(1+IW b D V/IW b D U) ∧
        t (σ i.val) = 1-2/(1+IW b D U/IW b D V)) :
    ((J.filter (fun o => 0 < t o+t (σ o))).card : ℝ) ≤ Real.exp (k*Real.log 4) := by
  let S := J.filter (fun o => 0 < t o+t (σ o))
  let lift : ↥S → ↥J := fun i => ⟨i.val,(Finset.mem_filter.mp i.property).1⟩
  have small (i : ↥S) (a : Fin k) : (code (lift i) a).val < 4 := by
    have h : ¬ 4 ≤ (code (lift i) a).val := by
      intro e
      obtain ⟨D,U,V,p,q⟩ := loop (lift i) ⟨a,e⟩
      have zero := (p4Q2PZ37BJA_current b D U V).1
      have pos : 0 < t (lift i).val+t (σ (lift i).val) := (Finset.mem_filter.mp i.property).2
      rw [p,q] at pos
      exact (ne_of_gt pos) zero
    omega
  let enc : ↥S → Fin k → Fin 4 := fun i a => ⟨_,small i a⟩
  have inj : Function.Injective enc := by
    intro i j h
    have e : lift i = lift j := by
      apply p4Q2PZ37BIN_decode J k code state step start advance last
      funext a
      have v := congrArg (fun u : Fin 4 => u.val) (congrFun h a)
      exact Fin.ext v
    have v := congrArg (fun u : ↥J => u.val) e
    exact Subtype.ext v
  have bound : S.card ≤ 4^k := by simpa using Fintype.card_le_of_injective enc inj
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4)]
  change (S.card : ℝ) ≤ _
  exact_mod_cast bound

theorem p4Q2PZ37BJA_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (large : ∀ᶠ n in atTop, 1 ≤ β n)
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (f g : Cfg → ℝ) (W : ℕ → (Cfg → ℝ) → Prop),
        DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ t-r ≤ ((2*k : ℕ) : ℝ) ∧
        Continuous f ∧ Continuous g ∧ F n l = (∫ U, f U*g U ∂(μ n)) ∧
        Mom (μ n) f*Mom (μ n) g ≤ L^2 ∧ W 0 f ∧
        (∀ j < k, (fun (b : ℝ) (μ : Measure Cfg) (g : Cfg → ℝ) (r : ℝ) (W : ℕ → (Cfg → ℝ) → Prop) (j : ℕ) => ∀ h, W j h → Continuous h → ∃ (s : Finset ℕ) (w v : ℕ → ℝ), s.Nonempty ∧ (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧ r*Mom μ h ≤ ∑ i ∈ s, w i*v i ∧ ∀ i ∈ s, ∃ (D E : Finset IE) (T R : Cfg → Cfg), GoodV D T ∧ Function.Involutive T ∧ (∀ U, g (T U) = g U) ∧ GoodV E R ∧ Function.Involutive R ∧ (∀ U, g (R U) = g U) ∧ (let p := ProjE b D T h; let q := ProjE b E R p; (let ρ := RatioX b D T; 4*v i ≤ ∫ U, min 1 (ρ U)*(h U-h (T U))^2 ∂μ) ∧ W (j+1) q)) (β n) (μ n) g (24*m*a n) W j))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n → ∀ k ∈ s n, b n k = l ↔ k = l)
    (stat : ∀ᶠ n in atTop, ∀ z : Site, MeasurePreserving (MoveD z) (μ n) (μ n))
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        (∀ o ∈ NodesI S p u v, o.1.2.val.1 = 0) ∧
        |(∑ t ∈ s n, if b n t = l then F n t else 0)-BlockI (μ n) S p u v w| ≤ a n*C*DecayX l (i n) m (a n)/2 ∧
        ∃ (k : NodeH → ℕ) (δ : ℝ), (∀ z ∈ NodesI S p u v, ∃ (J : Finset ℕ) (t : ℕ → ℝ),
          DivI (CutI (MatrixI S p u v w z.1)) z.2 ≤ ∑ j ∈ J, t j ∧ ∃ σ : ℕ → ℕ, (∀ i ∈ J, σ i ∈ J) ∧ Function.Involutive σ ∧
          ∃ (code : ↥J → Fin (k z) → Fin 6) (state : ↥J → ℕ → ℕ)
          (step : ℕ → ℕ → Fin 6 → ℕ),
          (∀ i j, state i 0 = state j 0) ∧
          (∀ i (a : Fin (k z)), state i (a.val+1) = step a.val (state i a.val) (code i a)) ∧
          (∀ i, state i (k z) = i.val) ∧
          (∀ i : ↥J, (∃ a, 4 ≤ (code i a).val) →
            ∃ (D : Finset IE) (U V : Cfg),
        t i.val = 1-2/(1+IW (β n) D V/IW (β n) D U) ∧
        t (σ i.val) = 1-2/(1+IW (β n) D U/IW (β n) D V)) ∧
          ∀ o ∈ J, 0 < t o+t (σ o) → ∃ (L : ℕ → Finset IE) (T : ℕ → Cfg → Cfg) (x : ℕ → Lp ℝ 2 (μ n)) (w : ℕ → ℕ) (N : ℕ),
        (∀ i, GoodV (L i) (T i)) ∧ (∀ i, Function.Involutive (T i)) ∧
        ‖x 0‖^2 ≤ 1 ∧ (∀ j ≤ N, ⇑(x (j+1)) =ᵐ[(μ n)] ProjE (β n) (L (w j)) (T (w j)) (⇑(x j))) ∧
        ∃ r c : ℝ, (k z)*Real.log 4+δ ≤ N*r ∧
        (∀ j < N, r*‖x j‖^2 ≤ ‖x j-x (j+1)‖^2) ∧
        (∀ j < N, x j = 0 → x N = 0) ∧
        t o ≤ (∫ V, RateBIV (β n) (L (w N)) (T (w N)) V * (x N V)^2 ∂(μ n)) + c ∧
        t (σ o) ≤ -(∫ V, RateBIV (β n) (L (w N)) (T (w N)) V * (x N V*x N (T (w N) V)) ∂(μ n)) - c) ∧
          ((NodesI S p u v).card : ℝ)*Real.exp (-δ)*(1024*(4*CN)) ≤ (β n)^2*(a n*C*DecayX l (i n) m (a n))) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BIX_spatial β μ hi s i F b a m C A L B hL cap hm hC ha scale large mix far stat ?_
  filter_upwards [near] with n h
  intro l hl dec
  obtain ⟨S,p,u,v,w,time,err,k,δ,bd,cap'⟩ := h l hl dec
  refine ⟨S,p,u,v,w,time,err,fun z => (k z)*Real.log 4,δ,?_,cap'⟩
  intro z hz
  obtain ⟨J,t,flow,σ,stable,rev,code,state,step,start,advance,last,loop,each⟩ := bd z hz
  exact ⟨J,t,flow,σ,stable,rev,
    p4Q2PZ37BJA_four (β n) J t σ (k z) code state step start advance last loop,each⟩



end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_buffer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_refresh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_descent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_actual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_hidden
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_words
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_transition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_current
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJA_spatial
