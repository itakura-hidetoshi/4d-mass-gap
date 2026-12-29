import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWeightedBoxExchangeObstructionV1_PZ37BJS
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
local instance bjtProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "ColorE" => (fun z : Site => fun d : Fin 3 =>
  Fin.ofNat 4 (Int.toNat (z (Fin.succ d) % 4)))
local notation "FarE" => (fun (z w : Site) => ∃ d : Fin 4, z d+3 < w d ∨ w d+3 < z d)

local notation "CF" => (Fin 3 → Fin 4)


open scoped Classical

local notation "TaxiI" => (fun z w : Site =>
  Int.natAbs (z 1-w 1) + Int.natAbs (z 2-w 2) + Int.natAbs (z 3-w 3))
local notation "AdjI" => (fun z w : Site => z 0 = w 0 ∧ z ≠ w ∧ TaxiI z w ≤ 3)

local notation "VecJJ" => (fun (z w : Site) (d : Fin 3) => z (Fin.succ d) - w (Fin.succ d))
local notation "KeyJJ" => (fun a b c : ℕ => 10*(a+b+c) + max a (max b c))
local notation "KindJJ" => (fun z w : Site => KeyJJ (Int.natAbs (z 1-w 1))
  (Int.natAbs (z 2-w 2)) (Int.natAbs (z 3-w 3)))
local notation "KindsJJ" => ({11,21,22,31,32,33} : Finset ℕ)
local notation "CostJJ" => (fun a : ℕ => a-3+(3-a))
local notation "BoxJJ" => (fun key : ℕ => Finset.filter (fun n : ℕ =>
  n ≠ 171 ∧ CostJJ (n/49) + CostJJ (n/7%7) + CostJJ (n%7) ≤ 3 ∧
  KeyJJ (CostJJ (n/49)) (CostJJ (n/7%7)) (CostJJ (n%7)) = key) (Finset.range 343))

local notation "BudgetJJ" => (fun a : ℕ → ℝ =>
  6*a 11 + 12*a 21 + 6*a 22 + 8*a 31 + 24*a 32 + 6*a 33)

local notation "CentreL" => (fun i : Ix => -(Prod.fst (MidZ i)))

local notation "PointM" => (fun (z : Site) (i : Ix) => z + CentreL i)
local notation "FlipM" => (fun i : Ix => PermZ SwitchV i)
local notation "FixM" => (fun (A : Set Site) (g : Equiv.Perm Site) => Set.EqOn g id (Aᶜ))
local notation "StarM" => (fun z : Site => Set.range (PointM z))

local notation "PartM" => (fun (F : Finset ℕ) (b : ℕ → ℕ) (k : ℕ) =>
  Finset.filter (fun i => b i = k) F)
local notation "SumM" => (fun {H : Type} [AddCommMonoid H] (F : Finset ℕ) (b : ℕ → ℕ)
    (r : ℕ → H) (k : ℕ) => ∑ i ∈ PartM F b k, r i)
local notation "FluxM" => (fun (w : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (i j : ℕ) =>
  A i j*w i - A j i*w j)

local notation "EvenN" => (fun (n : ℕ) (d : Fin 4) => ite (d = 1) ((2:ℤ)*n) 0)
local notation "OddN" => (fun (n : ℕ) (d : Fin 4) => ite (d = 1) ((2:ℤ)*n+1) 0)
local notation "EdgeN" => (fun n : ℕ => ((EvenN n,0) : IE))
local notation "ReflN" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →ₗ[ℝ] H) (x : H) => (2:ℝ) • P x - x)

local notation "RampN" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (n : ℕ) => ∑ i ∈ Finset.range (n+1), (2*(i:ℝ)) • X i)

local notation "SideO" => (fun n : ℕ => PointM (EvenN n) (1,true))
local notation "StarO" => (fun (z : ℕ ≃ Site) (n : ℕ) (j : Ix) => Equiv.symm z (PointM (EvenN n) j))

local notation "LinO" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (F : Finset ℕ) (c : ℕ → ℝ) => ∑ i ∈ F, c i • X i)

local notation "DirP" => (fun a : Fin 4 => ((ite (Fin.val a < 2) 1 2, decide (Fin.val a % 2 = 0)) : Ix))
local notation "RayP" => (fun (z : ℕ ≃ Site) (a : Fin 4) (n : ℕ) => StarO z n (DirP a))

local notation "AvgQ" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (n : ℕ) => (1 / ((n:ℝ)+1)) • ∑ j ∈ Finset.range (n+1), X j)

local notation "VecR" => (fun (x y z : ℤ) (d : Fin 4) =>
  ite (d = 0) (0:ℤ) (ite (d = 1) x (ite (d = 2) y z)))
local notation "PutR" => (fun (a : Fin 3) (x u v : ℤ) =>
  ite (a = 0) (VecR x (2*u) (2*v)) (ite (a = 1) (VecR (2*u) x (2*v)) (VecR (2*u) (2*v) x)))
local notation "CtrR" => (fun (a : Fin 3) (t u v : ℤ) => PutR a (2*t-1) u v)
local notation "TileR" => (fun (N : ℕ) (p : Site) =>
  ∃ i j k : Fin N, p = VecR (2*(i:ℤ)) (2*(j:ℤ)) (2*(k:ℤ)))
local notation "HitR" => (fun (N : ℕ) (z p : Site) => TileR N p ∧ (p,(0:Fin 4)) ∈ ZoneZ z)
local notation "InR" => (fun (N : ℕ) (x : Fin 3 × Fin (N-1) × Fin N × Fin N) =>
  CtrR (Prod.fst x) ((Fin.val (Prod.fst (Prod.snd x)) : ℤ)+1)
    (Fin.val (Prod.fst (Prod.snd (Prod.snd x)))) (Fin.val (Prod.snd (Prod.snd (Prod.snd x)))))
local notation "OutR" => (fun (N : ℕ) (x : Fin 3 × Bool × Fin N × Fin N) =>
  CtrR (Prod.fst x) (ite (Prod.fst (Prod.snd x) = true) (N:ℤ) 0)
    (Fin.val (Prod.fst (Prod.snd (Prod.snd x)))) (Fin.val (Prod.snd (Prod.snd (Prod.snd x)))))

local notation "GridR" => (fun N : ℕ => Finset.image
  (fun x : Fin N × Fin N × Fin N => VecR (2*(Fin.val (Prod.fst x):ℤ))
    (2*(Fin.val (Prod.fst (Prod.snd x)):ℤ)) (2*(Fin.val (Prod.snd (Prod.snd x)):ℤ))) Finset.univ)

local notation "AtR" => (fun (z : Site) (i : Ix) => ShiftBiz z (MidZ i))

local notation "CutR" => (fun (N : ℕ) (z : Site) =>
  Finset.filter (fun p : Site => (p,(0:Fin 4)) ∈ ZoneZ z) (GridR N))


local notation "SingleR" => (fun (w : Obs) (f : C(G,ℝ)) (p : Site) =>
  (ContinuousMap.mk (fun U => w U * f (U (p,0))) (Continuous.mul (ContinuousMap.continuous w)
    (Continuous.comp (ContinuousMap.continuous f) (continuous_apply (p,(0:Fin 4))))) : Obs))


local notation "SumR" => (fun (N : ℕ) (w : Obs) (f : C(G,ℝ)) =>
  ∑ p ∈ GridR N, SingleR w f p)


local notation "WtS" => (fun (b : ℝ) (p : Site) => IW b {(p,(0:Fin 4))})
local notation "LoS" => (fun b : ℝ => Real.exp (-(48*|b|)))

local notation "TestS" => (fun (b : ℝ) (p : Site) (f : C(G,ℝ)) =>
  (ContinuousMap.mk (fun U : Cfg => f (U (p,0)) / WtS b p U)
    (Continuous.div (Continuous.comp (ContinuousMap.continuous f) (continuous_apply (p,(0:Fin 4))))
      (p4Q2PZ37AYF_weight_cont b {(p,0)}) (fun U => Real.exp_ne_zero (-b * Act (Inc {(p,0)}) U))) : Obs))

local notation "ScoreS" => (fun (b : ℝ) (w : Obs) (f : C(G,ℝ)) (p : Site) => w * TestS b p f)


local notation "RoadS" => (fun (r p : Site) =>
  ∃ L : Cfg → G, Continuous L ∧
    Set.EqOn (fun z : Cfg × Cfg => L (Prod.fst z)) (fun z => L (Prod.snd z))
      (setOf (fun z : Cfg × Cfg => HideE (Prod.fst z) = HideE (Prod.snd z))) ∧
    (fun (h : Site → G) (U : Cfg) => L (Gauge h U)) =
      (fun h U => h r*L U*(h p)⁻¹))


local notation "BoxS" => (fun (N : ℕ) (t : ℕ) => Finset.image
  (fun a : Fin N × Fin N × Fin N =>
    VecR ((2*(Fin.val (Prod.fst a))+t:ℕ):ℤ)
      ((2*(Fin.val (Prod.fst (Prod.snd a)))+t:ℕ):ℤ)
      ((2*(Fin.val (Prod.snd (Prod.snd a)))+t:ℕ):ℤ)) Finset.univ)


local notation "LoopS" => (fun (p : IP) (U : Cfg) => chi (IH U p))

local notation "EdgesS" => (fun (p : IP) => Finset.image (IR p) Finset.univ)

local notation "CovS" => (fun (μ : ProbabilityMeasure Cfg) (p q : IP) =>
  (∫ U, LoopS q U * LoopS p U ∂(μ : Measure Cfg)) -
    (∫ U, LoopS q U ∂(μ : Measure Cfg))*(∫ U, LoopS p U ∂(μ : Measure Cfg)))

local notation "FarS" => (fun (p : IP) (n : ℕ) =>
  (((fun i : Fin 4 => Prod.fst p i + ite (i = 1) ((n:ℤ)+2) 0),Prod.snd p) : IP))

local notation "FluxS" => (fun (b : ℝ) (D : Finset IE) (U V : Cfg) =>
  IW b D U * (1-2/(1+IW b D V/IW b D U)))

local notation "CoeffS" => (fun (b : ℝ) (D : Finset IE) (U : Cfg) (p : IP) (k : ℕ) =>
  LoopS p U * (2/3:ℝ)^k / (2*IW b D U))


local notation "PairsT" => (fun N : ℕ => Finset.product (BoxS N 0) (BoxS N 1))
local notation "StepT" => (fun t : ℕ => VecR t t t)
local notation "RoadT" => (fun (r p : Site) =>
  ∃ L : Cfg → G, Continuous L ∧ L 1 = 1 ∧
    Set.EqOn (fun z : Cfg × Cfg => L (Prod.fst z)) (fun z => L (Prod.snd z))
      (setOf (fun z : Cfg × Cfg => HideE (Prod.fst z) = HideE (Prod.snd z))) ∧
    (fun (h : Site → G) (U : Cfg) => L (Gauge h U)) =
      (fun h U => h r*L U*(h p)⁻¹))

theorem p4Q2PZ37BJT_road (r p : Site) (d : Fin 4) (hd : d ≠ 0)
    (a : RoadT r p) (n : ℕ) : RoadT r (p+n • Un d) := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    obtain ⟨L,c,one,ex,t⟩ := ih
    let q := p+n • Un d
    rw [succ_nsmul,← add_assoc]
    refine ⟨fun U => L U*U (q,d),c.mul (continuous_apply _),?_,?_,?_⟩
    · change L 1 * (1:G) = 1
      rw [one,mul_one]
    · rintro ⟨U,V⟩ e
      change HideE U = HideE V at e
      change L U*U (q,d) = L V*V (q,d)
      have b := congrFun e (q,d)
      change ite (d = 0) (1:G) (U (q,d)) = ite (d = 0) (1:G) (V (q,d)) at b
      rw [if_neg hd,if_neg hd] at b
      rw [show L U = L V from ex (show (U,V) ∈ {z : Cfg × Cfg | HideE z.1 = HideE z.2} from e),b]
    · funext h U
      change L (Gauge h U)*Gauge h U (q,d) = h r*(L U*U (q,d))*(h (q+Un d))⁻¹
      rw [show L (Gauge h U) = h r*L U*(h q)⁻¹ from congrFun (congrFun t h) U]
      change h r*L U*(h q)⁻¹*(h q*U (q,d)*(h (q+Un d))⁻¹) =
        h r*(L U*U (q,d))*(h (q+Un d))⁻¹
      group


theorem p4Q2PZ37BJT_paths (N t : ℕ) (p : Site) (hp : p ∈ BoxS N t) (r : Site) :
    RoadT r (p+r) := by
  obtain ⟨⟨i,j,k⟩,_,rfl⟩ := Finset.mem_image.mp hp
  have base : RoadT r r := by
    refine ⟨fun _ => 1,continuous_const,rfl,by intro z hz; rfl,?_⟩
    funext h U
    simp
  have eq (x y z : ℕ) : VecR x y z + r = r+x • Un 1+y • Un 2+z • Un 3 := by
    funext d
    fin_cases d <;> simp [integerHypercubicUnit] <;> ring
  change RoadT r (VecR ((2*i.val+t:ℕ):ℤ) ((2*j.val+t:ℕ):ℤ) ((2*k.val+t:ℕ):ℤ)+r)
  rw [eq]
  exact p4Q2PZ37BJT_road _ _ 3 (by decide) (p4Q2PZ37BJT_road _ _ 2 (by decide)
    (p4Q2PZ37BJT_road _ _ 1 (by decide) base _) _) _


theorem p4Q2PZ37BJT_box (N t : ℕ) :
    BoxS N t = (GridR N).image (fun p => p+StepT t) := by
  rw [Finset.image_image]
  apply congrArg (fun f : Fin N × Fin N × Fin N → Site => Finset.image f Finset.univ)
  funext a d
  fin_cases d <;> simp [Function.comp_apply]

theorem p4Q2PZ37BJT_size (N t : ℕ) : (BoxS N t).card = N^3 := by
  rw [p4Q2PZ37BJT_box,Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  exact (p4Q2PZ37BJR_grid N).1

theorem p4Q2PZ37BJT_disjoint (N : ℕ) : Disjoint (BoxS N 0) (BoxS N 1) := by
  rw [p4Q2PZ37BJT_box,p4Q2PZ37BJT_box,Finset.disjoint_left]
  intro x a b
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨q,hq,e⟩ := Finset.mem_image.mp b
  obtain ⟨i,hi⟩ := p4Q2PZ37BJS_even N p hp 1
  obtain ⟨j,hj⟩ := p4Q2PZ37BJS_even N q hq 1
  have h := congrFun e 1
  norm_num at h
  omega

theorem p4Q2PZ37BJT_probe :
    ∃ f : C(G,ℝ), (∀ h x : G, f (h*x*h⁻¹) = f x) ∧
      (∫ x, f x ∂DH) = 0 ∧ 0 < ∫ x, (f x)^2 ∂DH := by
  let w : G := ⟨-1,by
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · exact ⟨by simp,by simp⟩
    · norm_num [Matrix.det_fin_two,Matrix.one_apply]⟩
  let c := ∫ x, chi x ∂DH
  let f : C(G,ℝ) := ⟨fun x => chi x-c,p4Q2PZ37AWJ_char_cont.sub continuous_const⟩
  refine ⟨f,fun h x => congrArg (fun a => a-c) (p4Q2PZ37BCO_character x h).2,?_,?_⟩
  · change (∫ x, chi x-c ∂DH) = 0
    rw [integral_sub (p4Q2PZ37AWJ_char_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp [c]
  letI : Measure.IsHaarMeasure DH := by unfold normalizedCompactHaar; infer_instance
  have it := (f.continuous.pow 2).integrable_of_hasCompactSupport (μ := DH)
    (HasCompactSupport.of_compactSpace _)
  have nn : ∀ᵐ x ∂DH, 0 ≤ (f x)^2 := Eventually.of_forall fun _ => sq_nonneg _
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) ?_
  intro e
  have eq := (integral_eq_zero_iff_of_nonneg_ae nn it).mp e.symm
  have all (x : G) : chi x = c := by
    by_contra h
    have op : IsOpen {y : G | (f y)^2 ≠ 0} := isOpen_ne_fun (f.continuous.pow 2) continuous_const
    exact (op.measure_pos DH ⟨x,pow_ne_zero 2 (sub_ne_zero.mpr h)⟩).ne' (ae_iff.mp eq)
  have t := (all 1).trans (all w).symm
  rw [(p4Q2PZ37BCO_character 1 1).1,(p4Q2PZ37BCO_character w 1).1] at t
  change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 =
    (Matrix.trace (-1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 at t
  norm_num at t

local notation "PathT" => (fun (L R : Site → Cfg → G) (U : Cfg) (p : Site) =>
  L p U*U (p,0)*(R p U)⁻¹)
local notation "HolT" => (fun (L R : Site → Cfg → G) (e : Site × Site) (U : Cfg) =>
  PathT L R U (Prod.fst e)*(PathT L R U (Prod.snd e))⁻¹)

theorem p4Q2PZ37BJT_transport (N : ℕ) :
    ∃ L R : Site → Cfg → G, (∀ p, Continuous (L p) ∧ Continuous (R p)) ∧
      (∀ p, L p 1 = 1 ∧ R p 1 = 1) ∧
      (∀ p U V, HideE U = HideE V → L p U = L p V ∧ R p U = R p V) ∧
      ∀ p ∈ BoxS N 0 ∪ BoxS N 1, ∀ (h : Site → G) (U : Cfg),
        PathT L R (Gauge h U) p = h 0*PathT L R U p*(h (Un 0))⁻¹ := by
  let S := BoxS N 0 ∪ BoxS N 1
  have get (p : Site) (r : Site) : ∃ L : Cfg → G, Continuous L ∧ L 1 = 1 ∧
      (∀ U V : Cfg, HideE U = HideE V → L U = L V) ∧
      (p ∈ S → ∀ h U, L (Gauge h U) = h r*L U*(h (p+r))⁻¹) := by
    by_cases hp : p ∈ S
    · have a : RoadT r (p+r) := by
        rcases Finset.mem_union.mp hp with e|e
        · exact p4Q2PZ37BJT_paths N 0 p e r
        · exact p4Q2PZ37BJT_paths N 1 p e r
      obtain ⟨L,c,o,u,v⟩ := a
      refine ⟨L,c,o,?_,fun _ h U => congrFun (congrFun v h) U⟩
      intro U V e
      exact u (show (U,V) ∈ {z : Cfg × Cfg | HideE z.1 = HideE z.2} from e)
    exact ⟨fun _ => 1,continuous_const,rfl,fun _ _ _ => rfl,fun e => (hp e).elim⟩
  choose T c one ex tr using get
  let L := fun p => T p 0
  let R := fun p => T p (Un 0)
  refine ⟨L,R,fun p => ⟨c _ _,c _ _⟩,fun p => ⟨one _ _,one _ _⟩,
    fun p U V e => ⟨ex _ _ U V e,ex _ _ U V e⟩,?_⟩
  intro p hp h U
  change L p (Gauge h U)*Gauge h U (p,0)*(R p (Gauge h U))⁻¹ =
    h 0*(L p U*U (p,0)*(R p U)⁻¹)*(h (Un 0))⁻¹
  dsimp only [L,R]
  rw [tr p 0 hp,tr p (Un 0) hp,add_zero]
  change _ * (h p*U (p,0)*(h (p+Un 0))⁻¹) * _ = _
  group

theorem p4Q2PZ37BJT_hide (p : Site) (U V : Cfg)
    (e : ∀ l : IE, l ≠ (p,0) → U l = V l) : HideE U = HideE V := by
  funext l
  by_cases hl : l.2 = 0
  · simp [hl]
  simp only [if_neg hl,e l (fun t => hl (congrArg Prod.snd t))]

theorem p4Q2PZ37BJT_chart (L R : Site → Cfg → G)
    (ex : ∀ p U V, HideE U = HideE V → L p U = L p V ∧ R p U = R p V)
    (p q : Site) (ne : p ≠ q) (j : Site) (hj : j = p ∨ j = q) (U : Cfg) :
    ∃ g : G → G, Continuous g ∧ MeasurePreserving g DH DH ∧
      ∀ V : Cfg, (∀ l : IE, l ≠ (j,0) → V l = U l) → HolT L R (p,q) V = g (V (j,0)) := by
  rcases hj with rfl|rfl
  · let a := L j U
    let d := PathT L R U q * R j U
    refine ⟨fun y => a*y*d⁻¹,(continuous_const.mul continuous_id).mul continuous_const,
      normalizedCompactHaar_measurePreserving_mul_left_right G a d⁻¹,?_⟩
    intro V e
    have h := p4Q2PZ37BJT_hide j V U e
    change (L j V*V (j,0)*(R j V)⁻¹)*(L q V*V (q,0)*(R q V)⁻¹)⁻¹ = _
    rw [(ex j V U h).1,(ex j V U h).2,(ex q V U h).1,(ex q V U h).2,
      e (q,0) (fun t => ne (congrArg Prod.fst t).symm)]
    dsimp only [a,d]
    group
  · let a := PathT L R U p * R j U
    let d := L j U
    have m : MeasurePreserving (fun y => a*y*d⁻¹) DH DH :=
      normalizedCompactHaar_measurePreserving_mul_left_right G a d⁻¹
    refine ⟨fun y => a*y⁻¹*d⁻¹,(continuous_const.mul continuous_id.inv).mul continuous_const,
      m.comp (normalizedCompactHaar_measurePreserving_inv G),?_⟩
    intro V e
    have h := p4Q2PZ37BJT_hide j V U e
    change (L p V*V (p,0)*(R p V)⁻¹)*(L j V*V (j,0)*(R j V)⁻¹)⁻¹ = _
    rw [(ex j V U h).1,(ex j V U h).2,(ex p V U h).1,(ex p V U h).2,
      e (p,0) (fun t => ne (congrArg Prod.fst t))]
    dsimp only [a,d]
    group


theorem p4Q2PZ37BJT_refresh (b : ℝ) (p : Site) (Z : Cfg → G) (cZ : Continuous Z)
    (chart : ∀ U : Cfg, ∃ g : G → G, Continuous g ∧ MeasurePreserving g DH DH ∧
      ∀ V : Cfg, (∀ l : IE, l ≠ (p,0) → V l = U l) → Z V = g (V (p,0)))
    (f : C(G,ℝ)) (U : Cfg) :
    RefJ b {(p,0)} (fun V => f (Z V)/WtS b p V) U =
      (∫ y, f y ∂DH) * RefJ b {(p,0)} (TestS b p 1) U := by
  obtain ⟨g,c,m,e⟩ := chart U
  let a : C(G,ℝ) := ⟨fun y => f (g y),f.continuous.comp c⟩
  have h := integral_map_of_stronglyMeasurable (μ := DH) m.measurable f.continuous.stronglyMeasurable
  rw [m.map_eq] at h
  have eq : (∫ y, f y ∂DH) = ∫ y, a y ∂DH := h
  rw [eq,← p4Q2PZ37BJS_cancel b p a U]
  let D : Finset IE := {(p,0)}
  have cf : Continuous (fun V : Cfg => f (Z V)/WtS b p V) :=
    (f.continuous.comp cZ).div (p4Q2PZ37AYF_weight_cont b D) (fun _ => (Real.exp_pos _).ne')
  change (∫ V, f (Z V)/WtS b p V ∂Single b D U) = ∫ V, TestS b p a V ∂Single b D U
  rw [p4Q2PZ37AYY_single_expectation b D U _ cf,
    p4Q2PZ37AYY_single_expectation b D U _ (TestS b p a).continuous]
  unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYF_average
  apply congrArg (fun x : ℝ => x / Av D (IW b D) U)
  apply integral_congr_ae
  filter_upwards with x
  have t : Z (Patch D U x) = g (Patch D U x (p,0)) :=
    e _ (fun l hl => by rw [p4Q2PZ37AYF_patch,dif_neg (show l ∉ D by simpa [D] using hl)])
  rw [t]
  rfl

theorem p4Q2PZ37BJT_correct (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (p : Site) (Z : Cfg → G) (cZ : Continuous Z)
    (chart : ∀ U : Cfg, ∃ g : G → G, Continuous g ∧ MeasurePreserving g DH DH ∧
      ∀ V : Cfg, (∀ l : IE, l ≠ (p,0) → V l = U l) → Z V = g (V (p,0)))
    (h : Cfg → ℝ) (mh : Measurable h) (ih : Integrable h μ)
    (ex : ∀ U V : Cfg, (∀ l : IE, l ≠ (p,0) → U l = V l) → h U = h V)
    (f : C(G,ℝ)) :
    (∫ U, h U * (f (Z U)/WtS b p U) ∂μ) =
      (∫ U, h U * (1/WtS b p U) ∂μ) * (∫ g, f g ∂DH) := by
  have aux := p4Q2PZ37BJA_refresh b μ {(p,0)} (hi _) h mh ih
    (fun U V e => ex U V fun l hl => e l (by simpa using hl))
  let u : Obs := ⟨fun V => f (Z V)/WtS b p V,(f.continuous.comp cZ).div
      (p4Q2PZ37AYF_weight_cont b {(p,0)}) (fun _ => (Real.exp_pos _).ne')⟩
  refine (aux u).trans ?_
  change _ = (∫ U, h U * TestS b p 1 U ∂μ) * _
  rw [aux (TestS b p 1),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with U
  have a : RefJ b {(p,0)} u U = _ := p4Q2PZ37BJT_refresh b p Z cZ chart f U
  rw [a]
  ring

theorem p4Q2PZ37BJT_moment (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ)
    (p : Site) (Z : Cfg → G) (cZ : Continuous Z)
    (chart : ∀ U : Cfg, ∃ g : G → G, Continuous g ∧ MeasurePreserving g DH DH ∧
      ∀ V : Cfg, (∀ l : IE, l ≠ (p,0) → V l = U l) → Z V = g (V (p,0)))
    (h : Cfg → ℝ) (mh : Measurable h) (ih : Integrable h μ)
    (ex : ∀ U V : Cfg, (∀ l : IE, l ≠ (p,0) → U l = V l) → h U = h V)
    (f : C(G,ℝ)) :
    (∫ U, h U * f (Z U) ∂μ) = (∫ U, h U ∂μ) * (∫ g, f g ∂DH) := by
  simpa [p4Q2PZ37AYF_weight] using p4Q2PZ37BJT_correct 0 μ hi p Z cZ chart h mh ih ex f

theorem p4Q2PZ37BJT_orth (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (w : Obs) (hw : ∀ U V : Cfg, HideE U = HideE V → w U = w V)
    (f : C(G,ℝ)) (hf : (∫ g, f g ∂DH) = 0) (p : Site)
    (Z : Cfg → G) (cZ : Continuous Z)
    (chart : ∀ U : Cfg, ∃ g : G → G, Continuous g ∧ MeasurePreserving g DH DH ∧
      ∀ V : Cfg, (∀ l : IE, l ≠ (p,0) → V l = U l) → Z V = g (V (p,0))) :
    condExpL2 ℝ ℝ m.property (I2[μ] (w * (⟨fun U => f (Z U),f.continuous.comp cZ⟩ : Obs))) = 0 := by
  let x := I2[μ] (w * (⟨fun U => f (Z U),f.continuous.comp cZ⟩ : Obs))
  let g := condExpL2 ℝ ℝ m.property x
  have sm : AEStronglyMeasurable[m.val] (⇑g.val) μ := g.property
  obtain ⟨h,mh,eh⟩ := sm
  have k : Measurable[m.val] h := mh.measurable
  have meas : Measurable h := k.mono m.property le_rfl
  rw [space] at k
  have ih : Integrable h μ := ((Lp.memLp g.val).integrable (by norm_num)).congr eh
  have int : Integrable (fun U => w U*h U) μ :=
    ih.bdd_mul w.continuous.aestronglyMeasurable
      (show ∀ᵐ U ∂μ, ‖w U‖ ≤ ‖w‖ from Eventually.of_forall fun U => w.norm_coe_le_norm U)
  have ext (U V : Cfg) (e : ∀ l : IE, l ≠ (p,0) → U l = V l) :
      w U*h U = w V*h V := by
    have a : HideE U = HideE V := by
      funext l
      by_cases hl : l.2 = 0
      · simp [hl]
      simp only [if_neg hl,e l (fun t => hl (congrArg Prod.snd t))]
    obtain ⟨s,_,hs⟩ := k (measurableSet_singleton (h U))
    have q : U ∈ HideE ⁻¹' s := by rw [hs]; exact rfl
    have r : V ∈ HideE ⁻¹' s := by change HideE V ∈ s; rw [← a]; exact q
    rw [hs] at r
    change h V = h U at r
    rw [r,hw U V a]
  have z := p4Q2PZ37BJT_moment μ hi p Z cZ chart _ (w.continuous.measurable.mul meas) int ext f
  rw [hf,mul_zero] at z
  have e := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property x g.val g.property
  change ⟪g.val,g.val⟫_ℝ = ⟪x,g.val⟫_ℝ at e
  have aux : ⟪x,g.val⟫_ℝ = 0 := by
    rw [MeasureTheory.L2.inner_def,← z]
    apply integral_congr_ae
    filter_upwards [eh,ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ)
      (w * (⟨fun U => f (Z U),f.continuous.comp cZ⟩ : Obs))] with U a b
    change g.val U * x U = w U*h U*f (Z U)
    change x U = w U*f (Z U) at b
    rw [a,b]
    ring
  exact Subtype.ext (show g.val = 0 from inner_self_eq_zero.mp (e.trans aux))


theorem p4Q2PZ37BJT_family (N : ℕ) (f : C(G,ℝ)) (conj : ∀ h x : G, f (h*x*h⁻¹) = f x) :
    ∃ (Z : Site × Site → Cfg → G) (X : Site × Site → Obs),
      (∀ e, Continuous (Z e)) ∧ (∀ e U, X e U = f (Z e U)) ∧
      (∀ e : Site × Site, ∀ U V : Cfg, HideE U = HideE V → U (e.1,0) = V (e.1,0) → U (e.2,0) = V (e.2,0) →
        X e U = X e V) ∧
      (∀ e : Site × Site, ∀ U : Cfg, HideE U = 1 → X e U = f (U (e.1,0)*(U (e.2,0))⁻¹)) ∧
      (∀ e ∈ PairsT N, ∀ h U, X e (Gauge h U) = X e U) ∧
      ∀ e ∈ PairsT N, ∀ j : Site, j = e.1 ∨ j = e.2 → ∀ U : Cfg,
        ∃ g : G → G, Continuous g ∧ MeasurePreserving g DH DH ∧
          ∀ V : Cfg, (∀ l : IE, l ≠ (j,0) → V l = U l) → Z e V = g (V (j,0)) := by
  obtain ⟨L,R,c,o,ex,tr⟩ := p4Q2PZ37BJT_transport N
  have path (p : Site) : Continuous (fun U => PathT L R U p) :=
    ((c p).1.mul (continuous_apply _)).mul (c p).2.inv
  have cz (e : Site × Site) : Continuous (HolT L R e) := (path e.1).mul (path e.2).inv
  let X := fun e => (⟨fun U => f (HolT L R e U),f.continuous.comp (cz e)⟩ : Obs)
  refine ⟨HolT L R,X,cz,fun _ _ => rfl,?_,?_,?_,?_⟩
  · rintro ⟨p,q⟩ U V d a b
    have eq (j : Site) (h : U (j,0) = V (j,0)) : PathT L R U j = PathT L R V j := by
      change L j U*U (j,0)*(R j U)⁻¹ = L j V*V (j,0)*(R j V)⁻¹
      rw [(ex j U V d).1,(ex j U V d).2,h]
    change f (PathT L R U p*(PathT L R U q)⁻¹) = f (PathT L R V p*(PathT L R V q)⁻¹)
    rw [eq p a,eq q b]
  · rintro ⟨p,q⟩ U h
    have d : HideE U = HideE 1 := h.trans (by funext l; simp)
    have eq (j : Site) : PathT L R U j = U (j,0) := by
      change L j U*U (j,0)*(R j U)⁻¹ = _
      rw [(ex j U 1 d).1,(ex j U 1 d).2,(o j).1,(o j).2,one_mul,inv_one,mul_one]
    change f (PathT L R U p*(PathT L R U q)⁻¹) = _
    rw [eq,eq]
  · rintro ⟨p,q⟩ he h U
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp he
    change f (PathT L R (Gauge h U) p*(PathT L R (Gauge h U) q)⁻¹) =
      f (PathT L R U p*(PathT L R U q)⁻¹)
    rw [tr p (Finset.mem_union_left _ hp),tr q (Finset.mem_union_right _ hq)]
    exact p4Q2PZ37BJR_gauge f conj _ _ _ _
  · rintro ⟨p,q⟩ he j hj
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp he
    exact p4Q2PZ37BJT_chart L R ex p q (fun e => Finset.disjoint_left.mp
      (p4Q2PZ37BJT_disjoint N) hp (e.symm ▸ hq)) j hj


theorem p4Q2PZ37BJT_variance (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (N : ℕ) (f : C(G,ℝ)) (hf : (∫ g, f g ∂DH) = 0)
    (Z : Site × Site → Cfg → G) (X : Site × Site → Obs)
    (cz : ∀ e, Continuous (Z e)) (val : ∀ e U, X e U = f (Z e U))
    (ex : ∀ e : Site × Site, ∀ U V : Cfg, HideE U = HideE V → U (e.1,0) = V (e.1,0) →
      U (e.2,0) = V (e.2,0) → X e U = X e V)
    (chart : ∀ e ∈ PairsT N, ∀ j : Site, j = e.1 ∨ j = e.2 → ∀ U : Cfg,
        ∃ g : G → G, Continuous g ∧ MeasurePreserving g DH DH ∧
          ∀ V : Cfg, (∀ l : IE, l ≠ (j,0) → V l = U l) → Z e V = g (V (j,0)))
    (w : Obs) (hw : ∀ U V : Cfg, HideE U = HideE V → w U = w V)
    (S : Finset (Site × Site)) (sub : S ⊆ PairsT N) :
    condExpL2 ℝ ℝ m.property (I2[μ] (w * ∑ e ∈ S, X e)) = 0 ∧
    ‖I2[μ] (w * ∑ e ∈ S, X e)‖^2 = (S.card:ℝ) * ((∫ U, (w U)^2 ∂μ) * (∫ g, (f g)^2 ∂DH)) := by
  rw [Finset.mul_sum,map_sum]
  constructor
  · rw [map_sum]
    apply Finset.sum_eq_zero
    intro e he
    have a : X e = (⟨fun U => f (Z e U),f.continuous.comp (cz e)⟩ : Obs) :=
      ContinuousMap.ext (val e)
    rw [a]
    exact p4Q2PZ37BJT_orth μ hi m space w hw f hf e.1 (Z e) (cz e)
      (chart e (sub he) _ (Or.inl rfl))
  rw [← real_inner_self_eq_norm_sq,sum_inner,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro e he
  rw [inner_sum,Finset.sum_eq_single_of_mem e he]
  · rw [p4Q2PZ37BJR_inner]
    have h := p4Q2PZ37BJT_moment μ hi e.1 (Z e) (cz e) (chart e (sub he) _ (Or.inl rfl))
      _ (w.continuous.pow 2).measurable (p4Q2PZ37BHD_int μ _ (w.continuous.pow 2))
      (fun U V a => congrArg (fun x : ℝ => x^2) (hw U V (p4Q2PZ37BJT_hide _ U V a)))
      (⟨fun g => (f g)^2,f.continuous.pow 2⟩ : C(G,ℝ))
    refine Eq.trans ?_ h
    apply integral_congr_ae
    filter_upwards with U
    change w U*X e U*(w U*X e U) = (w U)^2*(f (Z e U))^2
    rw [val]
    ring
  · intro d hd ne
    have dis := Finset.disjoint_left.mp (p4Q2PZ37BJT_disjoint N)
    obtain ⟨a,b⟩ := Finset.mem_product.mp (sub he)
    obtain ⟨c,k⟩ := Finset.mem_product.mp (sub hd)
    obtain ⟨j,hj,u,v⟩ : ∃ j, (j = e.1 ∨ j = e.2) ∧ d.1 ≠ j ∧ d.2 ≠ j := by
      by_cases h : d.1 = e.1
      · exact ⟨e.2,Or.inr rfl,fun t => dis (t ▸ c) b,fun t => ne (Prod.ext h t)⟩
      exact ⟨e.1,Or.inl rfl,h,fun t => dis a (t ▸ k)⟩
    let l := fun U => (w U)^2 * X d U
    have cl : Continuous l := (w.continuous.pow 2).mul (X d).continuous
    have z := p4Q2PZ37BJT_moment μ hi j (Z e) (cz e) (chart e (sub he) _ hj)
      l cl.measurable (p4Q2PZ37BHD_int μ _ cl)
      (fun U V h => by
        have r := p4Q2PZ37BJT_hide j U V h
        dsimp only [l]
        rw [hw U V r,ex d U V r (h _ (fun t => u (congrArg Prod.fst t)))
          (h _ (fun t => v (congrArg Prod.fst t)))]) f
    rw [hf,mul_zero] at z
    rw [p4Q2PZ37BJR_inner,← z]
    apply integral_congr_ae
    filter_upwards with U
    change w U*X e U*(w U*X d U) = (w U)^2*X d U*f (Z e U)
    rw [val e]
    ring

local notation "CoreT" => (fun N : ℕ => Finset.image (InR N) Finset.univ)
local notation "RimT" => (fun N : ℕ => Finset.image (OutR N) Finset.univ)
local notation "TwiceT" => (fun S : Finset Site =>
  Finset.image (fun z => z+StepT 0) S ∪ Finset.image (fun z => z+StepT 1) S)

theorem p4Q2PZ37BJT_twice (S : Finset Site) :
    (TwiceT S).card ≤ 2*S.card := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

theorem p4Q2PZ37BJT_shift (p z r : Site) :
    (p+r,(0:Fin 4)) ∈ ZoneZ z ↔ (p,(0:Fin 4)) ∈ ZoneZ (z-r) := by
  rw [p4Q2PZ37BJM_incidence,p4Q2PZ37BJM_incidence]
  constructor
  · rintro ⟨i,e⟩
    refine ⟨i,?_⟩
    change p+r+CentreL i = z at e
    change p+CentreL i = z-r
    rw [← e]
    abel
  · rintro ⟨i,e⟩
    refine ⟨i,?_⟩
    change p+CentreL i = z-r at e
    change p+r+CentreL i = z
    rw [add_right_comm,e,sub_add_cancel]

theorem p4Q2PZ37BJT_inactive (N : ℕ) (z : Site) (a : z ∉ TwiceT (CoreT N))
    (b : z ∉ TwiceT (RimT N)) (p : Site) (hp : p ∈ BoxS N 0 ∪ BoxS N 1) :
    (p,(0:Fin 4)) ∉ ZoneZ z := by
  obtain ⟨t,ht,e⟩ : ∃ t : ℕ, (t = 0 ∨ t = 1) ∧ p ∈ BoxS N t := by
    rcases Finset.mem_union.mp hp with h|h
    · exact ⟨0,Or.inl rfl,h⟩
    exact ⟨1,Or.inr rfl,h⟩
  rw [p4Q2PZ37BJT_box] at e
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp e
  intro h
  have lift (S : Finset Site) (m : z-StepT t ∈ S) : z ∈ TwiceT S := by
    rcases ht with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,m,sub_add_cancel _ _⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,m,sub_add_cancel _ _⟩)
  exact b (lift _ ((p4Q2PZ37BJR_cover N _ q ⟨((p4Q2PZ37BJR_grid N).2 q).mp hq,
    (p4Q2PZ37BJT_shift _ _ _).mp h⟩).resolve_left (fun m => a (lift _ m))))

theorem p4Q2PZ37BJT_flat (N t : ℕ) (ht : t = 0 ∨ t = 1) (z : Site)
    (hz : z ∉ TwiceT (RimT N)) (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (good : GoodV (ZoneZ z) (JumpZ z A)) (U : Cfg) (h : HideE U = 1) (f : G → ℝ) :
    (∑ p ∈ BoxS N t, f (JumpZ z A U (p,0))) = ∑ p ∈ BoxS N t, f (U (p,0)) := by
  let r := StepT t
  let y := z-r
  let T := JumpZ z A
  let D := fun p : Site => f (T U (p+r,0))-f (U (p+r,0))
  have no : y ∉ RimT N := by
    intro m
    apply hz
    rcases ht with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,m,sub_add_cancel _ _⟩)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,m,sub_add_cancel _ _⟩)
  rw [p4Q2PZ37BJT_box,Finset.sum_image (fun _ _ _ _ e => add_right_cancel e),
    Finset.sum_image (fun _ _ _ _ e => add_right_cancel e),← sub_eq_zero,← Finset.sum_sub_distrib]
  change (∑ p ∈ GridR N, D p) = 0
  have sub : CutR N y ⊆ GridR N := Finset.filter_subset (fun p : Site => (p,(0:Fin 4)) ∈ ZoneZ y) _
  have eq : (∑ p ∈ CutR N y, D p) = ∑ p ∈ GridR N, D p := by
    apply Finset.sum_subset sub
    intro p hp out
    have ne : (p+r,(0:Fin 4)) ∉ ZoneZ z := fun t => out (Finset.mem_filter.mpr
      ⟨hp,(p4Q2PZ37BJT_shift p z r).mp t⟩)
    exact sub_eq_zero.mpr (congrArg f (p4Q2PZ37BHE_out _ _ good U _ ne))
  rw [← eq]
  by_cases a : y ∈ CoreT N
  · obtain ⟨i,ne,e⟩ := p4Q2PZ37BJR_inside N y a
    have tr (j : Ix) : ((AtR y j).1+r,(0:Fin 4)) = AtR z j := by
      apply Prod.ext
      · change (MidZ j).1+(z-r)+r = (MidZ j).1+z
        abel
      exact ((show ∀ l : Ix, (MidZ l).2 = 0 by decide +kernel) j).symm
    have val (j : Ix) : D (AtR y j).1 = f (U (AtR z (FlipM j)))-f (U (AtR z j)) := by
      change f (T U ((AtR y j).1+r,0))-f (U ((AtR y j).1+r,0)) = _
      rw [tr j]
      exact congrArg (fun x => f x-f (U (AtR z j))) (p4Q2PZ37BJR_flat A ha act z U h j)
    rw [e,Finset.sum_pair ne,val,val,(show ∀ j : Ix, FlipM (FlipM j) = j by decide +kernel) i]
    ring
  have empty : CutR N y = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hp
    exact no ((p4Q2PZ37BJR_cover N y p ⟨((p4Q2PZ37BJR_grid N).2 p).mp u,v⟩).resolve_left a)
  rw [empty,Finset.sum_empty]


local notation "FillT" => (fun (U V : Cfg) (l : IE) => ite (Prod.snd l = 0) (V l) (U l))

theorem p4Q2PZ37BJT_window (d : Obs) (invar : ∀ h U, d (Gauge h U) = d U)
    (flat : ∀ U, HideE U = 1 → d U = 0) :
    ∃ w : Obs, w 1 = 1 ∧ (∀ U V, HideE U = HideE V → w U = w V) ∧
      (∀ h U, w (Gauge h U) = w U) ∧ ∀ U, w U ≠ 0 → |d U| < 1 := by
  have c : Continuous (fun t : Cfg × Cfg => FillT t.1 t.2) := by
    apply continuous_pi
    intro l
    by_cases a : l.2 = 0
    · simp only [a,ite_true]
      exact (continuous_apply l).comp continuous_snd
    simp only [a,ite_false]
    exact (continuous_apply l).comp continuous_fst
  let F : C(Cfg × Cfg,ℝ) := ⟨_,d.continuous.comp c⟩
  let M := F.curry
  have val (U V : Cfg) : M U V = d (FillT U V) := rfl
  let w : Obs := ⟨fun U => max (1-‖M U‖) 0,(continuous_const.sub M.continuous.norm).max continuous_const⟩
  have inv (h : Site → G) (U : Cfg) : ‖M (Gauge h U)‖ ≤ ‖M U‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro V
    let W : Cfg := fun l => (h l.1)⁻¹*V l*h (Tip l)
    have e : FillT (Gauge h U) V = Gauge h (FillT U W) := by
      funext l
      change ite (l.2 = 0) (V l) (Gauge h U l) =
        h l.1*(ite (l.2 = 0) (W l) (U l))*(h (Tip l))⁻¹
      split
      · dsimp only [W]
        group
      rfl
    rw [val,e,invar,← val]
    exact (M U).norm_coe_le_norm W
  refine ⟨w,?_,?_,?_,?_⟩
  · have e : M 1 = 0 := by
      ext V
      rw [val]
      exact flat _ (by funext l; by_cases a : l.2 = 0 <;> simp [a])
    change max (1-‖M 1‖) 0 = 1
    simp [e]
  · intro U V h
    have e : M U = M V := by
      ext W
      rw [val,val]
      apply congrArg d
      funext l
      have eq := congrFun h l
      by_cases a : l.2 = 0 <;> simp [a] at eq ⊢
      exact eq
    change max (1-‖M U‖) 0 = max (1-‖M V‖) 0
    rw [e]
  · intro h U
    have e : Gauge (fun p => (h p)⁻¹) (Gauge h U) = U := by
      funext l
      change (h l.1)⁻¹*(h l.1*U l*(h (Tip l))⁻¹)*((h (Tip l))⁻¹)⁻¹ = U l
      group
    have t := inv (fun p => (h p)⁻¹) (Gauge h U)
    rw [e] at t
    change max (1-‖M (Gauge h U)‖) 0 = max (1-‖M U‖) 0
    rw [le_antisymm (inv h U) t]
  intro U h
  have t : ‖M U‖ < 1 := by
    by_contra! a
    exact h (max_eq_right (sub_nonpos.mpr a))
  have e := (M U).norm_coe_le_norm U
  rw [val,show FillT U U = U by funext l; simp,Real.norm_eq_abs] at e
  exact e.trans_lt t

theorem p4Q2PZ37BJT_fixed (A : Cfg → Cfg) (z : Site) (good : GoodV (ZoneZ z) (JumpZ z A))
    (U : Cfg) : HideE (JumpZ z A U) = HideE U := by
  funext l
  by_cases hl : l.2 = 0
  · simp [hl]
  simp only [if_neg hl]
  exact p4Q2PZ37BHE_out _ _ good U l (fun t => hl (p4Q2PZ37BJD_zone _ _ t).1)

theorem p4Q2PZ37BJT_localize (N : ℕ) (f : C(G,ℝ)) (X : Site × Site → Obs)
    (flat : ∀ e : Site × Site, ∀ U : Cfg, HideE U = 1 → X e U = f (U (e.1,0)*(U (e.2,0))⁻¹))
    (inv : ∀ e ∈ PairsT N, ∀ h U, X e (Gauge h U) = X e U)
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (good : ∀ z, GoodV (ZoneZ z) (JumpZ z A)) :
    ∃ w : Obs, w 1 = 1 ∧ (∀ U V, HideE U = HideE V → w U = w V) ∧
      (∀ h U, w (Gauge h U) = w U) ∧
      ∀ z ∈ TwiceT (CoreT N) \ TwiceT (RimT N), ∀ U, w U ≠ 0 →
      |(∑ e ∈ PairsT N, X e) U - (∑ e ∈ PairsT N, X e) (JumpZ z A U)| < 1 := by
  let Y := ∑ e ∈ PairsT N, X e
  let F := TwiceT (CoreT N) \ TwiceT (RimT N)
  let g := fun z U => |Y U - Y (JumpZ z A U)|
  have cg (z : Site) : Continuous (g z) :=
    (Y.continuous.sub (Y.continuous.comp (good z).1)).abs
  let d : Obs := ⟨fun U => ∑ z ∈ F, g z U,continuous_finset_sum _ (fun z _ => cg z)⟩
  have y (h : Site → G) (U : Cfg) : Y (Gauge h U) = Y U := by
    dsimp only [Y]
    rw [ContinuousMap.sum_apply,ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun e he => inv e he h U
  have gd (h : Site → G) (U : Cfg) : d (Gauge h U) = d U := by
    apply Finset.sum_congr rfl
    intro z _
    change |Y (Gauge h U)-Y (JumpZ z A (Gauge h U))| = |Y U-Y (JumpZ z A U)|
    rw [y,p4Q2PZ37BJS_translate A ha act,y]
  have yf (U : Cfg) (h : HideE U = 1) : Y U =
      ∑ p ∈ BoxS N 0, ∑ q ∈ BoxS N 1, f (U (p,0)*(U (q,0))⁻¹) := by
    change (∑ e ∈ (BoxS N 0 ×ˢ BoxS N 1), X e) U = _
    rw [ContinuousMap.sum_apply,Finset.sum_product]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => flat (p,q) U h
  have df (U : Cfg) (h : HideE U = 1) : d U = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have no := (Finset.mem_sdiff.mp hz).2
    let V := JumpZ z A U
    have a : Y V = Y U := by
      rw [yf V ((p4Q2PZ37BJT_fixed A z (good z) U).trans h),yf U h]
      refine Eq.trans (Finset.sum_congr rfl fun p _ =>
        p4Q2PZ37BJT_flat N 1 (Or.inr rfl) z no A ha act (good z) U h
          (fun x => f (V (p,0)*x⁻¹))) ?_
      rw [Finset.sum_comm,Finset.sum_comm (s := BoxS N 0)]
      exact Finset.sum_congr rfl fun q _ => p4Q2PZ37BJT_flat N 0 (Or.inl rfl) z no A ha act
        (good z) U h (fun x => f (x*(U (q,0))⁻¹))
    change |Y U-Y V| = 0
    rw [a,sub_self,abs_zero]
  obtain ⟨w,o,hw,gw,b⟩ := p4Q2PZ37BJT_window d gd df
  refine ⟨w,o,hw,gw,?_⟩
  intro z hz U hu
  have le : g z U ≤ d U := Finset.single_le_sum (f := fun j => g j U) (fun j _ => abs_nonneg _) hz
  exact (le.trans (le_abs_self _)).trans_lt (b U hu)


local notation "MovedT" => (fun (N : ℕ) (z : Site) => Finset.filter
  (fun e : Site × Site => (Prod.fst e,(0:Fin 4)) ∈ ZoneZ z ∨ (Prod.snd e,(0:Fin 4)) ∈ ZoneZ z)
  (PairsT N))

theorem p4Q2PZ37BJT_moved (N : ℕ) (z : Site) : (MovedT N z).card ≤ 12*N^3 := by
  let s : Finset Site := (ZoneZ z).image Prod.fst
  have b : s.card ≤ 6 := Finset.card_image_le.trans (Finset.card_image_le.trans
    (Finset.card_image_le.trans (show (Finset.univ : Finset Ix).card ≤ 6 by decide)))
  have sub : MovedT N z ⊆ (s ×ˢ BoxS N 1) ∪ (BoxS N 0 ×ˢ s) := by
    intro e he
    obtain ⟨h,a⟩ := Finset.mem_filter.mp he
    obtain ⟨u,v⟩ := Finset.mem_product.mp h
    rcases a with a|a
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst a,v⟩)
    exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨u,Finset.mem_image_of_mem Prod.fst a⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_product,Finset.card_product,p4Q2PZ37BJT_size,p4Q2PZ37BJT_size]
  nlinarith [Nat.mul_le_mul_right (N^3) b]

theorem p4Q2PZ37BJT_drop {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →ₗ[ℝ] H) (idem : ∀ x, P (P x) = P x) (sym : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (x y : H) (fix : P (x-y) = x-y) : ‖x-P x‖^2 ≤ ‖y‖^2 := by
  have e : x-P x = y-P y := by
    rw [map_sub] at fix
    calc
      _ = (x-y)-(P x-P y)+(y-P y) := by abel
      _ = _ := by rw [fix,sub_self,zero_add]
  have h := sym y (P y)
  rw [idem] at h
  rw [e,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_comm y (P y),← h,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  linarith [sq_nonneg ‖P y‖]

theorem p4Q2PZ37BJT_residual (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : Cfg → Cfg) (z : Site) (good : GoodV (ZoneZ z) (JumpZ z A))
    (qm : Measure.QuasiMeasurePreserving (JumpZ z A) μ μ)
    (P : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (rep : ∀ x, ⇑(P x) =ᵐ[μ] ProjE 0 (ZoneZ z) (JumpZ z A) (⇑x))
    (idem : ∀ x, P (P x) = P x) (sym : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (N : ℕ) (X : Site × Site → Obs)
    (ex : ∀ e : Site × Site, ∀ U V : Cfg, HideE U = HideE V → U (e.1,0) = V (e.1,0) →
      U (e.2,0) = V (e.2,0) → X e U = X e V)
    (w : Obs) (hw : ∀ U V, HideE U = HideE V → w U = w V) :
    let x := I2[μ] (w * ∑ e ∈ PairsT N, X e)
    ‖x-P x‖^2 ≤ ‖I2[μ] (w * ∑ e ∈ MovedT N z, X e)‖^2 := by
  let S := PairsT N
  let M := MovedT N z
  let T := JumpZ z A
  let u := w * ∑ e ∈ S \ M, X e
  have sub : M ⊆ S := fun _ h => (Finset.mem_filter.mp h).1
  have same (U : Cfg) : u (T U) = u U := by
    have h := p4Q2PZ37BJT_fixed A z good U
    change w (T U)*(∑ e ∈ S \ M, X e) (T U) = w U*(∑ e ∈ S \ M, X e) U
    rw [hw (T U) U h,ContinuousMap.sum_apply,ContinuousMap.sum_apply]
    apply congrArg (fun a : ℝ => w U*a)
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp he
    exact ex e _ _ h
      (p4Q2PZ37BHE_out _ _ good U _ (fun t => b (Finset.mem_filter.mpr ⟨a,Or.inl t⟩)))
      (p4Q2PZ37BHE_out _ _ good U _ (fun t => b (Finset.mem_filter.mpr ⟨a,Or.inr t⟩)))
  apply p4Q2PZ37BJT_drop P idem sym
  change P (I2[μ] (w * ∑ e ∈ S, X e)-I2[μ] (w * ∑ e ∈ M, X e)) = _
  have eq : I2[μ] (w * ∑ e ∈ S, X e)-I2[μ] (w * ∑ e ∈ M, X e) = I2[μ] u := by
    rw [← map_sub,← mul_sub,← Finset.sum_sdiff_eq_sub sub]
  rw [eq]
  apply Lp.ext
  let x := I2[μ] u
  have hx : ⇑x =ᵐ[μ] ⇑u := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) u
  filter_upwards [hx,qm.ae hx,rep x] with U a b e
  change P x U = (x U + RatioX 0 (ZoneZ z) T U*x (T U))/(1+RatioX 0 (ZoneZ z) T U) at e
  have one : RatioX 0 (ZoneZ z) T U = 1 := by simp [p4Q2PZ37AYF_weight]
  change x (T U) = u (T U) at b
  change P x U = x U
  rw [e,one,b,same,a]
  ring

theorem p4Q2PZ37BJT_scale (γ V : ℝ) (hg : 0 < γ) (hv : 0 < V) :
    ∃ N : ℕ, 0 < N ∧
      ((TwiceT (RimT N)).card:ℝ) * (12*(N:ℝ)^3*V) + ((TwiceT (CoreT N)).card:ℝ)
        < γ*((PairsT N).card:ℝ)*V := by
  obtain ⟨N,h⟩ := exists_nat_gt ((144*V+6)/(γ*V))
  have p : 0 < (N:ℝ) := lt_trans (by positivity) h
  have hn : 0 < N := by exact_mod_cast p
  have a := p4Q2PZ37BJT_twice (RimT N)
  have c := p4Q2PZ37BJT_twice (CoreT N)
  rw [(p4Q2PZ37BJR_count N).2.1] at a
  rw [(p4Q2PZ37BJR_count N).1] at c
  have ar : ((TwiceT (RimT N)).card:ℝ) ≤ 2*(6*(N:ℝ)^2) := by exact_mod_cast a
  have cr : ((TwiceT (CoreT N)).card:ℝ) ≤ 2*(3*(N:ℝ)*(N:ℝ)^2) := by
    exact_mod_cast (c.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.sub_le N 1)))))
  refine ⟨N,hn,?_⟩
  have card : (PairsT N).card = N^3*N^3 := by
    change (BoxS N 0 ×ˢ BoxS N 1).card = _
    rw [Finset.card_product,p4Q2PZ37BJT_size,p4Q2PZ37BJT_size]
  rw [card,Nat.cast_mul,Nat.cast_pow]
  have d := mul_lt_mul_of_pos_right ((div_lt_iff₀ (mul_pos hg hv)).mp h) (pow_pos p 5)
  have q : (N:ℝ)^3 ≤ (N:ℝ)^5 := pow_le_pow_right₀ (by exact_mod_cast hn) (by decide)
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right ar
    (show 0 ≤ 12*(N:ℝ)^3*V by positivity)) cr) ?_
  linarith only [d,q]

theorem p4Q2PZ37BJT_trial (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (good : ∀ z, GoodV (ZoneZ z) (JumpZ z A))
    (qm : ∀ z, Measure.QuasiMeasurePreserving (JumpZ z A) μ μ)
    (P : Site → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (rep : ∀ z x, ⇑(P z x) =ᵐ[μ] ProjE 0 (ZoneZ z) (JumpZ z A) (⇑x))
    (idem : ∀ z x, P z (P z x) = P z x) (sym : ∀ z x y, ⟪P z x,y⟫_ℝ = ⟪x,P z y⟫_ℝ)
    (γ : ℝ) (hg : 0 < γ) :
    ∃ (u : Obs) (M : ℝ), (∀ h U, u (Gauge h U) = u U) ∧
        condExpL2 ℝ ℝ m.property (I2[μ] u) = 0 ∧ I2[μ] u ≠ 0 ∧
        (∀ F : Finset Site, (∑ z ∈ F, ‖I2[μ] u-P z (I2[μ] u)‖^2) ≤ M) ∧ M < γ*‖I2[μ] u‖^2 := by
  obtain ⟨f,conj,hf,hv⟩ := p4Q2PZ37BJT_probe
  let V := ∫ g, (f g)^2 ∂DH
  obtain ⟨N,hn,scale⟩ := p4Q2PZ37BJT_scale γ V hg hv
  obtain ⟨Z,X,cz,val,ex,flat,inv,chart⟩ := p4Q2PZ37BJT_family N f conj
  obtain ⟨w,one,hw,gw,close⟩ := p4Q2PZ37BJT_localize N f X flat inv A ha act good
  let S := PairsT N
  let I := TwiceT (CoreT N)
  let B := TwiceT (RimT N)
  let W := ∫ U, (w U)^2 ∂μ
  have hp : 0 < W := by
    have nn : ∀ᵐ U ∂μ, 0 ≤ (w U)^2 := Eventually.of_forall fun _ => sq_nonneg _
    refine lt_of_le_of_ne (integral_nonneg_of_ae nn) ?_
    intro e
    have a := (integral_eq_zero_iff_of_nonneg_ae nn (p4Q2PZ37BHD_int μ _ (w.continuous.pow 2))).mp e.symm
    have q := p4Q2PZ37BIJ_full 0 μ hi {U | (w U)^2 = 0}
      (isClosed_eq (w.continuous.pow 2) continuous_const) a 1
    change (w 1)^2 = 0 at q
    rw [one,one_pow] at q
    exact one_ne_zero q
  let Y := ∑ e ∈ S, X e
  let u := w * Y
  let x := I2[μ] u
  let K := 12*(N:ℝ)^3*(W*V)
  let M := (B.card:ℝ)*K+(I.card:ℝ)*W
  have vr := p4Q2PZ37BJT_variance μ hi m space N f hf Z X cz val ex chart w hw
  obtain ⟨orth,norm⟩ := vr S (Finset.Subset.refl _)
  have strict : M < γ*‖x‖^2 := by
    change ‖x‖^2 = (S.card:ℝ)*(W*V) at norm
    rw [norm]
    have t := mul_lt_mul_of_pos_right scale hp
    change ((B.card:ℝ)*(12*(N:ℝ)^3*V)+(I.card:ℝ))*W < γ*(S.card:ℝ)*V*W at t
    dsimp only [M,K]
    linarith only [t]
  refine ⟨u,M,?_,orth,?_,?_,strict⟩
  · intro h U
    change w (Gauge h U)*(∑ e ∈ S, X e) (Gauge h U) = w U*(∑ e ∈ S, X e) U
    rw [gw,ContinuousMap.sum_apply,ContinuousMap.sum_apply]
    exact congrArg (fun a => w U*a) (Finset.sum_congr rfl fun e he => inv e he h U)
  · intro e
    change x = 0 at e
    rw [e,norm_zero] at strict
    have nn : 0 ≤ M := by dsimp only [M,K]; positivity
    linarith
  intro F
  apply p4Q2PZ37BJR_sum F B I K W (by dsimp only [K]; positivity) hp.le
  intro z
  have d := p4Q2PZ37BJT_residual μ A z (good z) (qm z) (P z) (rep z) (idem z) (sym z) N X ex w hw
  have sub : MovedT N z ⊆ S := fun _ h => (Finset.mem_filter.mp h).1
  have cost : ‖x-P z x‖^2 ≤ ((MovedT N z).card:ℝ)*(W*V) := d.trans_eq (vr _ sub).2
  split
  · exact cost.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast p4Q2PZ37BJT_moved N z)
      (mul_nonneg hp.le hv.le))
  next nb =>
    split
    next ii =>
      have bound (U : Cfg) : |u U-u (JumpZ z A U)| ≤ |w U| * (2*1) := by
        let T := JumpZ z A
        change |w U*Y U-w (T U)*Y (T U)| ≤ _
        rw [hw (T U) U (p4Q2PZ37BJT_fixed A z (good z) U),← mul_sub,abs_mul]
        by_cases zero : w U = 0
        · simp [zero]
        exact mul_le_mul_of_nonneg_left ((close z (Finset.mem_sdiff.mpr ⟨ii,nb⟩) U zero).le.trans
          (by norm_num)) (abs_nonneg _)
      simpa only [one_pow,one_mul] using p4Q2PZ37BJR_cost μ (ZoneZ z) (JumpZ z A) (qm z)
        (P z) (rep z) w u 1 bound
    next ni =>
      have e : MovedT N z = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        obtain ⟨mem,t⟩ := Finset.mem_filter.mp hl
        obtain ⟨a,b⟩ := Finset.mem_product.mp mem
        exact t.elim (p4Q2PZ37BJT_inactive N z ni nb _ (Finset.mem_union_left _ a))
          (p4Q2PZ37BJT_inactive N z ni nb _ (Finset.mem_union_right _ b))
      rw [e,Finset.card_empty,Nat.cast_zero,zero_mul] at cost
      exact cost

theorem p4Q2PZ37BJT_actual (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ) :
    ∃ (m : Set.Iic (inferInstance : MeasurableSpace Cfg)) (A : Cfg → Cfg)
      (P : Site → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ),
      m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
      GoodV SixZ A ∧ (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ z x, ⇑(P z x) =ᵐ[μ] ProjE 0 (ZoneZ z) (JumpZ z A) (⇑x)) ∧
      (∀ z x, P z (P z x) = P z x) ∧ (∀ z x y, ⟪P z x,y⟫_ℝ = ⟪x,P z y⟫_ℝ) ∧
      (∀ y, (∀ z, P z y = y) ↔ (condExpL2 ℝ ℝ m.property y).val = y) ∧
      ∀ γ : ℝ, 0 < γ → ∃ (u : Obs) (M : ℝ), (∀ h U, u (Gauge h U) = u U) ∧
        condExpL2 ℝ ℝ m.property (I2[μ] u) = 0 ∧ I2[μ] u ≠ 0 ∧
        (∀ F : Finset Site, (∑ z ∈ F, ‖I2[μ] u-P z (I2[μ] u)‖^2) ≤ M) ∧ M < γ*‖I2[μ] u‖^2 := by
  obtain ⟨m,A,_,T₀,space,ha,act,_,inv₀,cover,_,_⟩ := p4Q2PZ37BJA_actual 0 (by norm_num) μ hi
  have ia : Function.Involutive A := by
    obtain ⟨i,e⟩ := cover 0
    have u : T₀ i = A := by funext U; simpa only [sub_zero] using e U
    rw [← u]
    exact inv₀ i
  let z : ℕ ≃ Site := Classical.choice (inferInstance : Nonempty (ℕ ≃ Site))
  let D := fun i => ZoneZ (z i)
  let T := fun i => JumpZ (z i) A
  have good (i : ℕ) : GoodV (D i) (T i) := by
    have h := p4Q2PZ37BIJ_translate SixZ (z i) A ha ia
    simp only [neg_neg,← sub_eq_add_neg] at h
    exact h.1
  have inv (i : ℕ) : Function.Involutive (T i) := by
    obtain ⟨j,e⟩ := cover (z i)
    have eq : T i = T₀ j := by
      funext U
      have h := e (fun l => U (l.1+z i,l.2))
      simp only [sub_add_cancel] at h
      exact h.symm
    rw [eq]
    exact inv₀ j
  obtain ⟨P,rep,idem,sym,fixed,_⟩ := p4Q2PZ37BIE_family 0 μ hi D T good inv
  have qm (i : ℕ) : Measure.QuasiMeasurePreserving (T i) μ μ := by
    refine ⟨(good i).1.measurable,?_⟩
    rw [p4Q2PZ37BHE_map 0 μ hi _ _ (good i) (inv i)]
    exact withDensity_absolutelyContinuous _ _
  have hid (i : ℕ) (U : Cfg) : HideE (T i U) = HideE U := by
    funext l
    by_cases h : l.2 = 0
    · simp [h]
    simp only [if_neg h]
    exact p4Q2PZ37BHE_out _ _ (good i) U l (fun t => h (p4Q2PZ37BJD_zone _ _ t).1)
  have pk : ∀ x, (∀ i, P i x = x) → condExpL2 ℝ ℝ m.property x = 0 → x = 0 :=
    by
      intro x fx
      refine p4Q2PZ37BJA_kernel 0 (by norm_num) μ hi A ha ia act x ?_ m space
      intro w
      obtain ⟨i,rfl⟩ := z.surjective w
      exact (fixed i x).mp (fx i)
  have spatial (i : ℕ) (g : lpMeas ℝ ℝ m.val 2 μ) : P i g.val = g.val :=
    (fixed i _).mpr (p4Q2PZ37BJA_hidden μ m space (T i) (qm i) (hid i) g)
  have cls := (p4Q2PZ37BIC_L2 μ m P spatial).mpr pk
  let Q := fun a : Site => P (z.symm a)
  have r (a : Site) (x : Lp ℝ 2 μ) :
      ⇑(Q a x) =ᵐ[μ] ProjE 0 (ZoneZ a) (JumpZ a A) (⇑x) := by
    obtain ⟨i,rfl⟩ := z.surjective a
    dsimp only [Q]
    rw [z.symm_apply_apply]
    exact rep i x
  refine ⟨m,A,Q,space,ha,act,r,fun a => idem (z.symm a),fun a => sym (z.symm a),?_,
    p4Q2PZ37BJT_trial μ hi m space A ha act (z.surjective.forall.mpr good)
      (z.surjective.forall.mpr qm) Q r (fun a => idem (z.symm a)) (fun a => sym (z.symm a))⟩
  intro y
  rw [← cls y]
  constructor
  · intro hy i
    have e := hy (z i)
    dsimp only [Q] at e
    rw [z.symm_apply_apply] at e
    exact e
  exact fun hy a => hy (z.symm a)




theorem p4Q2PZ37BJT_recovery {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Site → H →ₗ[ℝ] H) (E : Submodule ℝ H)
    (idem : ∀ z x, P z (P z x) = P z x) (sym : ∀ z x y, ⟪P z x,y⟫_ℝ = ⟪x,P z y⟫_ℝ)
    (γ : ℝ) :
    (∀ x ∈ E, ∃ F : Finset Site, γ*‖x‖^2 ≤ ∑ z ∈ F, ‖x-P z x‖^2) ↔
    (∀ x ∈ E, ∃ (F : Finset Site) (v : Site → H), (∀ z ∈ F, P z (v z) = 0) ∧
      γ*‖x‖^2 ≤ ∑ z ∈ F, (2*⟪x,v z⟫_ℝ-‖v z‖^2)) := by
  have aux (x : H) (z : Site) (y : H) (hy : P z y = 0) :
      2*⟪x,y⟫_ℝ-‖y‖^2 = ‖x-P z x‖^2 - ‖x-P z x-y‖^2 := by
    have h : ⟪P z x,y⟫_ℝ = 0 := by rw [sym,hy,inner_zero_right]
    rw [norm_sub_sq_real (x-P z x) y,inner_sub_left,h]
    ring
  constructor
  · intro h x hx
    obtain ⟨F,f⟩ := h x hx
    have kill (z : Site) : P z (x-P z x) = 0 := by rw [map_sub,idem,sub_self]
    refine ⟨F,fun z => x-P z x,fun z _ => kill z,f.trans ?_⟩
    apply Finset.sum_le_sum
    intro z _
    rw [aux _ _ _ (kill z),sub_self,norm_zero]
    simp
  intro h x hx
  obtain ⟨F,v,k,a⟩ := h x hx
  refine ⟨F,a.trans (Finset.sum_le_sum fun z hz => ?_)⟩
  rw [aux _ _ _ (k z hz)]
  exact sub_le_self _ (sq_nonneg _)

theorem p4Q2PZ37BJT_example {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Site → H →ₗ[ℝ] H) (z : Site) (idem : ∀ x, P z (P z x) = P z x)
    (v : H) (ne : P z v ≠ v) :
    (LinearMap.ker (P z) ≠ ⊥) ∧
    ∀ x ∈ LinearMap.ker (P z), (∑ i ∈ ({z} : Finset Site), ‖x-P i x‖^2) = ‖x‖^2 := by
  have h : v-P z v ∈ LinearMap.ker (P z) := by rw [LinearMap.mem_ker,map_sub,idem,sub_self]
  constructor
  · intro e
    rw [e,Submodule.mem_bot] at h
    exact ne (sub_eq_zero.mp h).symm
  intro x hx
  rw [Finset.sum_singleton,LinearMap.mem_ker.mp hx,sub_zero]

theorem p4Q2PZ37BJT_layer (b : ℝ) (hb : |b| ≤ 1/6912) (μ : ProbabilityMeasure Cfg)
    (hd : p4Q2PZ37AYG_cylinderDLR b μ) (n k : ℕ)
    (D : (Fin k → Fin 6) → Finset IE) (U V : (Fin k → Fin 6) → Cfg)
    (p : (Fin k → Fin 6) → IP) :
    |∑ i : Fin k → Fin 6, CoeffS b (D i) (U i) (p i) k * FluxS b (D i) (U i) (V i) *
        CovS μ (p i) (FarS (p i) (n+k))| ≤ 8*(1/16:ℝ)^n*(1/4:ℝ)^k := by
  calc
    _ ≤ ∑ _i : Fin k → Fin 6, (2/3:ℝ)^k * (8*(1/16:ℝ)^(n+k)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (p4Q2PZ37BJS_coeff b _ _ _ _ k) (p4Q2PZ37BJS_mix b hb μ hd _ _)
        (abs_nonneg _) (by positivity)
    _ = 8*(1/16:ℝ)^n*(1/4:ℝ)^k := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,pow_add]
      rw [show (1/4:ℝ) = 6*(2/3)*(1/16) by norm_num,mul_pow,mul_pow]
      ring

theorem p4Q2PZ37BJT_tail (a : ℝ) (ha : 0 < a) (F : ℕ → ℝ)
    (bd : ∀ k, |F k| ≤ 8*a*(1/4:ℝ)^k) (l : ℕ) :
    Summable (fun k => F (l+k)) ∧ |∑' k, F (l+k)| ≤ (32/3)*a*(1/4:ℝ)^l := by
  let C := 8*a*(1/4:ℝ)^l
  have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left C
  have h (k : ℕ) : ‖F (l+k)‖ ≤ C*(1/4:ℝ)^k := by
    rw [Real.norm_eq_abs]
    exact (bd _).trans_eq (by dsimp only [C]; rw [pow_add]; ring)
  have s := Summable.of_norm_bounded hs.summable h
  refine ⟨s,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm s.norm).trans ((s.norm.tsum_le_tsum h hs.summable).trans ?_)
  rw [hs.tsum_eq,show (32/3)*a*(1/4:ℝ)^l = C*(4/3) by dsimp only [C]; ring]
  exact mul_le_mul_of_nonneg_left (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) ha.le) (by positivity))

theorem p4Q2PZ37BJT_uniform (a : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ (b : ℝ), |b| ≤ 1/6912 → ∀ μ : ProbabilityMeasure Cfg,
      p4Q2PZ37AYG_cylinderDLR b μ →
      ∀ (D : (k : ℕ) → (Fin k → Fin 6) → Finset IE)
        (U V : (k : ℕ) → (Fin k → Fin 6) → Cfg) (p : (k : ℕ) → (Fin k → Fin 6) → IP),
      let F := fun k : ℕ => ∑ i : Fin k → Fin 6,
        CoeffS b (D k i) (U k i) (p k i) k * FluxS b (D k i) (U k i) (V k i) *
          CovS μ (p k i) (FarS (p k i) (n+k))
      Summable F ∧ |∑' k, F k| ≤ (32/3)*a ∧
        ∀ l : ℕ, |(∑' k, F k) - ∑ k ∈ Finset.range l, F k| ≤ (32/3)*a*(1/4:ℝ)^l := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/16:ℝ) < 1)
  refine ⟨n,?_⟩
  intro b hb μ hd D U V p F
  have h (k : ℕ) : |F k| ≤ 8*a*(1/4:ℝ)^k :=
    (p4Q2PZ37BJT_layer b hb μ hd n k (D k) (U k) (V k) (p k)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn.le (by norm_num)) (by positivity))
  have e : Summable F ∧ |∑' k, F k| ≤ (32/3)*a := by
    simpa using p4Q2PZ37BJT_tail a ha F h 0
  refine ⟨e.1,e.2,?_⟩
  intro l
  have t := e.1.sum_add_tsum_nat_add l
  have eq : (∑' k, F k) - ∑ k ∈ Finset.range l, F k = ∑' k, F (l+k) := by
    rw [← t,add_sub_cancel_left]
    exact tsum_congr fun k => congrArg F (Nat.add_comm k l)
  rw [eq]
  exact (p4Q2PZ37BJT_tail a ha F h l).2

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_road
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_paths
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_size
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_probe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_hide
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_chart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_refresh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_correct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_orth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_twice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_inactive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_flat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_localize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_moved
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_actual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_recovery
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_example
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJT_uniform
