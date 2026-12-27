import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTransportObstructionWilsonDriftV1_PZ37BIT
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
local instance biuProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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


theorem p4Q2PZ37BIU_circle :
    ∃ g : ℝ → G, Continuous g ∧ ∀ t, chi (g t) = Real.cos t := by
  let z := fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)
  let X := fun t : ℝ => (!![z t,0;0,star (z t)] : Matrix (Fin 2) (Fin 2) ℂ)
  have mem (t : ℝ) : X t ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    let w := z t
    have hz : w * star w = 1 := by
      unfold w z
      rw [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
        ← Complex.exp_add,mul_neg,add_neg_cancel,Complex.exp_zero]
    have hz' : star w*w = 1 := (mul_comm _ _).trans hz
    change w * (starRingEnd ℂ) w = 1 at hz
    change (starRingEnd ℂ) w * w = 1 at hz'
    change (!![w,0;0,star w] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · apply Matrix.mem_unitaryGroup_iff'.mpr
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,hz,hz']
    · simp [Matrix.det_fin_two,hz]
  refine ⟨fun t => ⟨X t,mem t⟩,?_,?_⟩
  · apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X,z] <;> fun_prop
  intro t
  rw [(p4Q2PZ37BCO_character _ 1).1]
  change (Matrix.trace (X t)).re / 2 = _
  simp [X,Matrix.trace,Fin.sum_univ_two,z,Complex.exp_re]

theorem p4Q2PZ37BIU_flip (b : ℝ) (hb : b ≠ 0) :
    ∃ (u : G) (U : Cfg),
      (∀ g : G, (u*g).val = -g.val) ∧
      let T := fun V : Cfg => Put V RootE (u*V RootE)
      RatioX b {RootE} T U ≠ 1 ∧
      ¬ (∀ᶠ V in 𝓝 U, RatioX b {RootE} T V = RatioX b {RootE} T U) := by
  obtain ⟨u,neg⟩ := p4Q2PZ37BIP_centre
  obtain ⟨g,cg,hg⟩ := p4Q2PZ37BIU_circle
  let A : Cfg := fun _ => 1
  let V := fun t => Put A RootE (g t)
  let T := fun W : Cfg => Put W RootE (u*W RootE)
  have cv : Continuous V := by
    apply continuous_pi
    intro e
    by_cases h : e = RootE
    · simpa [V,h] using cg
    · simpa [V,h] using (continuous_const : Continuous (fun _ : ℝ => A e))
  have act (y : G) : Act (Inc {RootE}) (Put A RootE y) = 6 - 6 * chi y := by
    rw [p4Q2PZ37BGL_action RootE Fan Slot p4Q2PZ37BGO_chart A y]
    have one (i : Ix) : Six A Fan Slot i = 1 := by simp [A]
    simp only [one,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    norm_num
  have eq (t : ℝ) : RatioX b {RootE} T (V t) = Real.exp ((-12*b)*Real.cos t) := by
    have e : T (V t) = Put A RootE (u*g t) := by
      funext l
      by_cases h : l = RootE <;> simp [T,V,h]
    have n : chi (u*g t) = -chi (g t) := by
      rw [(p4Q2PZ37BCO_character _ 1).1,(p4Q2PZ37BCO_character (g t) 1).1]
      simp [neg,neg_div]
    change Real.exp (-b * Act (Inc {RootE}) (T (V t))) /
      Real.exp (-b * Act (Inc {RootE}) (Put A RootE (g t))) = _
    rw [e,act,act,n,hg,← Real.exp_sub]
    congr 1
    ring
  let a := Real.pi/4
  have sn : Real.sin a ≠ 0 := by unfold a; rw [Real.sin_pi_div_four]; positivity
  have cs : Real.cos a ≠ 0 := by unfold a; rw [Real.cos_pi_div_four]; positivity
  refine ⟨u,V a,neg,?_,?_⟩
  · change RatioX b {RootE} T (V a) ≠ 1
    rw [eq,Ne,Real.exp_eq_one_iff]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hb) cs
  intro h
  have same : Real.cos =ᶠ[𝓝 a] fun _ => Real.cos a := by
    filter_upwards [cv.continuousAt.eventually h] with t ht
    change RatioX b {RootE} T (V t) = RatioX b {RootE} T (V a) at ht
    rw [eq,eq,Real.exp_eq_exp] at ht
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (-12:ℝ) ≠ 0) hb) ht
  have d := (Real.hasDerivAt_cos a).congr_of_eventuallyEq same.symm
  exact (neg_ne_zero.mpr sn) (d.unique (hasDerivAt_const a (Real.cos a)))

theorem p4Q2PZ37BIU_barrier (b : ℝ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (good : ∀ i, GoodV (D i) (T i)) (inv : ∀ i, Function.Involutive (T i))
    (i : ℕ) (U : Cfg) (neq : RatioX b (D i) (T i) U ≠ 1)
    (varies : ¬ (∀ᶠ V in 𝓝 U, RatioX b (D i) (T i) V = RatioX b (D i) (T i) U)) :
    let f : Obs := ⟨RatioX b (D i) (T i),(p4Q2PZ37BGX_ratio b _ _ (good i).1).1⟩
    let B := (fun (i : ℕ) (g : Cfg → Cfg → ℝ) (U V : Cfg) =>
      let r := RatioX b (D i) (T i)
      (max (r V-r U) 0*g U (T i V) + max (r U-r V) 0*g (T i U) V +
      (min (r U) (r V)+r U*r V)*g (T i U) (T i V)) / (max (r U) (r V)+r U*r V))
    let g : ℕ → Cfg → Cfg → ℝ := Nat.rec (motive := fun _ => Cfg → Cfg → ℝ)
      (fun U V => |f U-f V|) (fun n h U V => max (h U V) (B (Nat.unpair n).1 h U V))
    ¬ (∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ V in 𝓝 U, ∀ n, g n U V ≤ g N U V + ε) := by
  intro f B g tail
  apply varies
  refine p4Q2PZ37BIT_obstruction b D T good inv f i U ?_ tail
  intro e
  let r := RatioX b (D i) (T i)
  change r U = RatioX b (D i) (T i) (T i U) at e
  rw [p4Q2PZ37BHE_ratio b _ _ (inv i)] at e
  have p : 0 < r U := (p4Q2PZ37BGX_ratio b _ _ (good i).1).2 U
  have z : r U * r U = 1 := by
    conv_lhs => rhs; rw [e]
    exact mul_inv_cancel₀ p.ne'
  apply neq
  change r U = 1
  nlinarith

theorem p4Q2PZ37BIU_words {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (S : Finset H) :
    let W := {z : H | ∃ x ∈ S, ∃ l : List ℕ, z = l.foldr (fun i w => P i w) x}
    let E := Submodule.span ℝ W
    (∀ x ∈ S, x ∈ E) ∧ (∀ i, ∀ z ∈ E, P i z ∈ E) ∧
    ∀ F : Submodule ℝ H, (∀ x ∈ S, x ∈ F) → (∀ i, ∀ z ∈ F, P i z ∈ F) → E ≤ F := by
  intro W E
  refine ⟨fun x hx => Submodule.subset_span (show x ∈ W from ⟨x,hx,[],rfl⟩),?_,?_⟩
  · intro i
    have a : E ≤ E.comap (P i) := by
      apply Submodule.span_le.mpr
      rintro z ⟨x,hx,l,rfl⟩
      exact Submodule.subset_span (show P i (l.foldr (fun j w => P j w) x) ∈ W from
        ⟨x,hx,i::l,rfl⟩)
    exact fun _ hz => a hz
  intro F inc step
  apply Submodule.span_le.mpr
  rintro z ⟨x,hx,l,rfl⟩
  induction l with
  | nil => exact inc x hx
  | cons i l ih => exact step i _ ih

theorem p4Q2PZ37BIU_kernel (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (good : ∀ i, GoodV (D i) (T i)) (inv : ∀ i, Function.Involutive (T i))
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (cover : ∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2))
    (approx : ∀ (F : Finset IE) (f : Obs), Local F f → ∀ ε : ℝ, 0 < ε →
      ∃ (S : Finset Obs) (z : Lp ℝ 2 μ), ‖I2[μ] f - z‖ < ε ∧
        z ∈ Submodule.span ℝ ((I2[μ]) '' (↑S : Set Obs)) ∧
      ∀ i, ∀ g ∈ S, ∃ h : Obs, (∀ U, h U = ProjE b (D i) (T i) g U) ∧
        I2[μ] h ∈ Submodule.span ℝ ((I2[μ]) '' (↑S : Set Obs)))
    (x : Lp ℝ 2 μ) (fix : ∀ i, ∀ᵐ U ∂μ, x (T i U) = x U)
    (q : condExpL2 ℝ ℝ m.property x = 0) : x = 0 := by
  classical
  by_contra nx
  have pos : 0 < ‖x‖/4 := div_pos (norm_pos_iff.mpr nx) (by norm_num)
  obtain ⟨F,f,loc,d⟩ := p4Q2PZ37BIG_local μ x (‖x‖/4) pos
  obtain ⟨S,z,dz,mem,step⟩ := approx F f loc _ pos
  obtain ⟨P,rep,idem,sym,fixed,_⟩ := p4Q2PZ37BIE_family b μ hi D T good inv
  obtain ⟨y,L,fy,orth,_,_,lim⟩ := p4Q2PZ37BIP_strong P sym idem z
  have fx := fun i => (fixed i x).mpr (fix i)
  have o := orth (x-y) (fun i => by rw [map_sub,fx,fy])
  have h : ‖x-y‖ ≤ ‖x-z‖ := by
    have e := norm_sub_sq_real (x-y) (z-y)
    rw [sub_sub_sub_cancel_right,o] at e
    nlinarith [sq_nonneg ‖z-y‖,norm_nonneg (x-z)]
  have near : ‖x-y‖ ≤ ‖x‖/2 := by
    have tri := dist_triangle x (I2[μ] f) z
    simp only [dist_eq_norm] at tri
    linarith
  refine nx ((p4Q2PZ37BIN_kernel b μ hi m space D T good inv A ha act cover x fix q).mpr
    ⟨y,fun i => (fixed i y).mp (fy i),?_,near⟩)
  let J := S.image (I2[μ])
  let E := Submodule.span ℝ (↑J : Set (Lp ℝ 2 μ))
  have eq : (↑J : Set (Lp ℝ 2 μ)) = (I2[μ]) '' (↑S : Set Obs) := Finset.coe_image
  have st (i) (z) (hz : z ∈ J) : P i z ∈ E := by
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h,u,v⟩ := step i g hg
    rw [p4Q2PZ37BIJ_step b μ hi _ _ (good i) (inv i) _ (rep i) g h u]
    unfold E
    rwa [eq]
  obtain ⟨_,closed,stable⟩ := p4Q2PZ37BIT_span P J st
  have all (l : List ℕ) : l.foldr (fun i w => P i w) z ∈ E := by
    induction l with
    | nil => unfold E; rwa [eq]
    | cons i l ih => exact stable i _ ih
  have hy : y ∈ E := closed.mem_of_tendsto lim (Eventually.of_forall fun n => all (L n))
  have incl : E ≤ LinearMap.range (I2[μ]).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro z hz
    rw [eq] at hz
    obtain ⟨g,_,rfl⟩ := hz
    exact ⟨g,rfl⟩
  obtain ⟨g,rfl⟩ := incl hy
  exact ⟨g,g.continuous,ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) g⟩

theorem p4Q2PZ37BIU_frame {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    (A : Set H) (E : Submodule ℝ H) (dense : (E : Set H) ⊆ closure A)
    (S : Finset ℕ) (a : ℝ)
    (lower : ∀ x ∈ A, (S.card : ℝ)*a*‖x‖^2 ≤ ∑ i ∈ S, ‖x-P i x‖^2) :
    ∀ x ∈ E, (S.card : ℝ)*a*‖x‖^2 ≤ ∑ i ∈ S, ‖x-P i x‖^2 := by
  have cp (i : ℕ) : Continuous (P i) := by
    have b : ∀ x, ‖P i x‖ ≤ 1*‖x‖ := by
      intro x
      rw [one_mul]
      nlinarith only [p4Q2PZ37BIF_loss P sym idem x i,sq_nonneg ‖x-P i x‖,norm_nonneg x]
    exact ((P i).mkContinuous 1 b).continuous
  have c : IsClosed {x : H | (S.card : ℝ)*a*‖x‖^2 ≤ ∑ i ∈ S, ‖x-P i x‖^2} :=
    isClosed_le (continuous_const.mul (continuous_id.norm.pow 2))
      (continuous_finset_sum _ fun i _ => (continuous_id.sub (cp i)).norm.pow 2)
  exact fun _ hx => closure_minimal (fun x hx => lower x hx) c (dense hx)

theorem p4Q2PZ37BIU_greedy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    (E : Submodule ℝ H) (stable : ∀ i, ∀ x ∈ E, P i x ∈ E)
    (S : ℕ → Finset ℕ) (ne : ∀ j, (S j).Nonempty) (a : ℝ) (_ha : 0 < a)
    (frame : ∀ j, ∀ x ∈ E, ((S j).card : ℝ)*a*‖x‖^2 ≤ ∑ i ∈ S j, ‖x-P i x‖^2)
    (x : H) (hx : x ∈ E) :
    ∃ (y : ℕ → H) (w : ℕ → ℕ), y 0 = x ∧
      (∀ j, w j ∈ S j ∧ y (j+1) = P (w j) (y j)) ∧
      ∀ N : ℕ, ‖y N‖^2 ≤ Real.exp (-(N*a))*‖x‖^2 ∧
        (y N = 0 ∨ N*a ≤ ∑ j ∈ Finset.range N, ‖y j-y (j+1)‖^2/‖y j‖^2) := by
  have sel (j : ℕ) (z : H) : ∃ i ∈ S j, ∀ k ∈ S j, ‖z-P k z‖^2 ≤ ‖z-P i z‖^2 :=
    (S j).exists_max_image (fun i => ‖z-P i z‖^2) (ne j)
  choose π mem best using sel
  let y : ℕ → H := Nat.rec (motive := fun _ => H) x (fun j z => P (π j z) z)
  let w := fun j => π j (y j)
  have step (j) : y (j+1) = P (w j) (y j) := rfl
  have inside (j) : y j ∈ E := by
    induction j with
    | zero => exact hx
    | succ j ih => exact stable _ _ ih
  refine ⟨y,w,rfl,fun j => ⟨mem _ _,step j⟩,?_⟩
  intro N
  by_cases e : y N = 0
  · exact ⟨by simp only [e,norm_zero,zero_pow (by decide : 2 ≠ 0)]; positivity,Or.inl e⟩
  have nz (j) (hj : j ≤ N) : y j ≠ 0 := by
    intro z
    apply e
    clear e
    induction hj with
    | refl => exact z
    | step _ ih => rw [step,ih,map_zero]
  have sum : (N:ℝ)*a ≤ ∑ j ∈ Finset.range N, ‖y j-y (j+1)‖^2/‖y j‖^2 := by
    have l := Finset.sum_le_sum (s := Finset.range N) (f := fun _ => a)
      (g := fun j => ‖y j-y (j+1)‖^2/‖y j‖^2) (by
        intro j hj
        have b := (frame j _ (inside j)).trans (Finset.sum_le_sum (best j (y j)))
        rw [Finset.sum_const,nsmul_eq_mul,mul_assoc] at b
        have cp : 0 < ((S j).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (ne j)
        apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr (nz j (Finset.mem_range.mp hj).le)) 2)).mpr
        rw [step]
        exact le_of_mul_le_mul_left b cp)
    simpa using l
  refine ⟨(p4Q2PZ37BIS_decay P sym idem y w N (fun j _ => step j)).trans ?_,Or.inr sum⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg sum)) (sq_nonneg _)

theorem p4Q2PZ37BIU_moments :
    let M := fun (i j : ℕ) (g : G) =>
      (g.val 0 0 * star (g.val 0 0))^i * (g.val 0 1 * star (g.val 0 1))^j
    let H := fun i j => ∫ g, M i j g ∂DH
    (∀ i j : ℕ, ((i:ℂ)+1)*H i (j+1) = ((j:ℂ)+1)*H (i+1) j) →
      ∀ i j : ℕ, ((i+j+1).factorial : ℂ)*H i j = (i.factorial : ℂ)*j.factorial := by
  intro M H bal
  have cont (i j : ℕ) : Continuous (M i j) := by
    have c (k : Fin 2) : Continuous (fun g : G => g.val 0 k) :=
      (continuous_apply k).comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
    exact ((c 0).mul (c 0).star).pow i |>.mul (((c 1).mul (c 1).star).pow j)
  have m (i j) : Integrable (M i j) DH :=
    (cont i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have add (i j) : H (i+1) j + H i (j+1) = H i j :=
    p4Q2PZ37BIT_moment i j (m _ _) (m _ _)
  intro i
  induction i with
  | zero =>
    intro j
    induction j with
    | zero =>
      simp [H,M]
      exact one_smul ℝ (1 : ℂ)
    | succ j ih =>
      rw [Nat.zero_add,Nat.factorial_succ (j+1),Nat.factorial_succ j]
      rw [Nat.zero_add,Nat.factorial_succ j] at ih
      push_cast at ih ⊢
      have e : ((j:ℂ)+1+1)*H 0 (j+1) = ((j:ℂ)+1)*H 0 j := by
        have b := bal 0 j
        push_cast at b
        linear_combination b + ((j:ℂ)+1)*add 0 j
      linear_combination (((j:ℂ)+1)*(j.factorial:ℂ))*e + ((j:ℂ)+1)*ih
  | succ i ih =>
    intro j
    rw [Nat.succ_add,Nat.factorial_succ (i+j+1),Nat.factorial_succ i]
    push_cast
    have e : ((i:ℂ)+j+1+1)*H (i+1) j = ((i:ℂ)+1)*H i j := by
      linear_combination -(bal i j) + ((i:ℂ)+1)*add i j
    linear_combination (((i+j+1).factorial:ℂ))*e + ((i:ℂ)+1)*ih j

theorem p4Q2PZ37BIU_leak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    (i : ℕ) (x y v : H) (orth : ⟪y,v⟫_ℝ = 0) :
    |⟪P i x,v⟫_ℝ| ≤ (‖x-y‖ + ‖y-P i y‖)*‖v‖ := by
  have z : ‖P i (x-y)‖ ≤ ‖x-y‖ := by
    nlinarith [p4Q2PZ37BIF_loss P sym idem (x-y) i,sq_nonneg ‖x-y-P i (x-y)‖,norm_nonneg (x-y)]
  have d : ‖P i x-y‖ ≤ ‖x-y‖ + ‖y-P i y‖ := by
    rw [map_sub] at z
    rw [norm_sub_rev y (P i y)]
    have tri := dist_triangle (P i x) (P i y) y
    simp only [dist_eq_norm] at tri
    exact tri.trans (add_le_add z le_rfl)
  have e := abs_real_inner_le_norm (P i x-y) v
  rw [inner_sub_left,orth,sub_zero] at e
  exact e.trans (mul_le_mul_of_nonneg_right d (norm_nonneg _))

theorem p4Q2PZ37BIU_total {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : Set H) (dense : Dense A) (v : ℕ → H)
    (approx : A ⊆ closure (Submodule.span ℝ (Set.range v) : Set H))
    (x : H) (zero : ∀ i, ⟪x,v i⟫_ℝ = 0) : x = 0 := by
  let Z := {y : H | ⟪x,y⟫_ℝ = 0}
  have c : IsClosed Z := isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have s : (Submodule.span ℝ (Set.range v) : Set H) ⊆ Z := by
    intro y hy
    change ⟪x,y⟫_ℝ = 0
    induction hy using Submodule.span_induction with
    | mem y h => obtain ⟨i,rfl⟩ := h; exact zero i
    | zero => simp
    | add y z _ _ a b => rw [inner_add_right,a,b,add_zero]
    | smul r y _ h => rw [real_inner_smul_right,h,mul_zero]
  have a : A ⊆ Z := approx.trans (closure_minimal s c)
  have e : ⟪x,x⟫_ℝ = 0 := closure_minimal a c (dense x)
  exact inner_self_eq_zero.mp e

theorem p4Q2PZ37BIU_exchange (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T) (it : Function.Involutive T)
    (x y : Lp ℝ 2 μ) (step : ⇑y =ᵐ[μ] ProjE b D T (⇑x)) :
    (∫ V, (IW b D (T V)/(IW b D V+IW b D (T V)))*(x V-x (T V))^2 ∂μ) =
      2*‖x-y‖^2 := by
  let r := RatioX b D T
  obtain ⟨cr,pos⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  have mx : Measurable (⇑x) := (Lp.stronglyMeasurable x).measurable
  have xt := p4Q2PZ37BHE_L2 b μ hi D T ht it (⇑x) mx (Lp.memLp x)
  have ii : Integrable (fun U => (x U-x (T U))^2) μ := ((Lp.memLp x).sub xt).integrable_sq
  let a := fun U => r U/(1+r U)
  have ca : Continuous a := cr.div (continuous_const.add cr) (fun U => (add_pos zero_lt_one (pos U)).ne')
  let w := fun U => x U*(a U*(x U-x (T U)))
  have mw : Measurable w := mx.mul (ca.measurable.mul (mx.sub (mx.comp ht.1.measurable)))
  have iw : Integrable w μ := by
    have z : Integrable (fun U => x U*(x U-y U)) μ := by
      have i := ((Lp.memLp x).sub (Lp.memLp y)).integrable_sq
      have j := (((Lp.memLp x).integrable_sq.add i).sub (Lp.memLp y).integrable_sq).div_const 2
      refine j.congr (Eventually.of_forall fun U => ?_)
      change (x U^2 + (x U-y U)^2-y U^2)/2 = _
      ring
    apply z.congr
    filter_upwards [step] with V h
    rw [h]
    have hp : 0 < r V := pos V
    change x V*(x V-(x V+r V*x (T V))/(1+r V)) = x V*(r V/(1+r V)*(x V-x (T V)))
    field_simp
    ring
  have pair (V) : w (T V)*r V+w V = a V*(x V-x (T V))^2 := by
    have he : r (T V) = (r V)⁻¹ := p4Q2PZ37BHE_ratio b D T it V
    have hp : 0 < r V := pos V
    unfold w a
    rw [he,it V]
    field_simp
    ring
  have ia : Integrable (fun V => a V*(x V-x (T V))^2) μ := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ca.continuousOn
    exact ii.bdd_mul ca.aestronglyMeasurable (Eventually.of_forall fun U => hC U (Set.mem_univ _))
  have jt : Integrable (fun U => w (T U)*r U) μ := by
    refine (ia.sub iw).congr (Eventually.of_forall fun V => ?_)
    exact (eq_sub_of_add_eq (pair V)).symm
  have eq : (∫ U, w (T U)*r U ∂μ) = ∫ U, w U ∂μ :=
    p4Q2PZ37BHE_change b μ hi D T ht it w mw
  have dr : (∫ U, w U ∂μ) = ‖x-y‖^2 := by
    obtain ⟨h,k⟩ := p4Q2PZ37BIT_drift b μ hi D T ht it x y step
    exact h.trans k
  rw [← dr,two_mul]
  conv_rhs => lhs; rw [← eq]
  rw [← integral_add jt iw]
  apply integral_congr_ae
  refine Eventually.of_forall fun V => ?_
  refine Eq.trans ?_ (pair V).symm
  have p : 0 < IW b D V := Real.exp_pos _
  have coef : IW b D (T V)/(IW b D V+IW b D (T V)) = a V := by
    change IW b D (T V)/(IW b D V+IW b D (T V)) =
      (IW b D (T V)/IW b D V)/(1+IW b D (T V)/IW b D V)
    have sum : 1 + IW b D (T V)/IW b D V = (IW b D V+IW b D (T V))/IW b D V := by
      rw [add_div,div_self p.ne']
    have q : 0 < IW b D (T V) := Real.exp_pos _
    rw [sum]
    apply (eq_div_iff (div_pos (add_pos p q) p).ne').mpr
    rw [← mul_div_assoc,div_mul_cancel₀ _ (add_pos p q).ne']
  exact congrArg (fun c => c*(x V-x (T V))^2) coef

theorem p4Q2PZ37BIU_entropy (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (k : ℕ) (δ t : ℝ)
    (data : ∃ (L : ℕ → Finset IE) (T : ℕ → Cfg → Cfg) (x : ℕ → Lp ℝ 2 μ) (w : ℕ → ℕ) (N : ℕ),
        (∀ i, GoodV (L i) (T i)) ∧ (∀ i, Function.Involutive (T i)) ∧
        ‖x 0‖^2 ≤ 1 ∧ (∀ j ≤ N, ⇑(x (j+1)) =ᵐ[μ] ProjE b (L (w j)) (T (w j)) (⇑(x j))) ∧
        (x N = 0 ∨ k*Real.log 6+δ ≤ ∑ j ∈ Finset.range N, ‖x j-x (j+1)‖^2/‖x j‖^2) ∧
        2*t ≤ (∫ V, (IW b (L (w N)) (T (w N) V)/(IW b (L (w N)) V+IW b (L (w N)) (T (w N) V)))*
          (x N V-x N (T (w N) V))^2 ∂μ)) :
    t ≤ Real.exp (-(k*Real.log 6+δ)) := by
  obtain ⟨L,T,x,w,N,good,inv,cap,step,gap,le⟩ := data
  rw [p4Q2PZ37BIU_exchange b μ hi _ _ (good _) (inv _) _ _ (step N le_rfl)] at le
  have drop := (p4Q2PZ37BIT_drift b μ hi _ _ (good _) (inv _) _ _ (step N le_rfl)).2
  have upper : t ≤ ‖x N‖^2 := by linarith [sq_nonneg ‖x (N+1)‖]
  refine upper.trans ?_
  rcases gap with z|gap
  · rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact (Real.exp_pos _).le
  obtain ⟨P,rep,idem,sym,_⟩ := p4Q2PZ37BIE_family b μ hi L T good inv
  have path (j) (hj : j < N) : x (j+1) = P (w j) (x j) :=
    Lp.ext ((step j hj.le).trans (rep _ _).symm)
  refine (p4Q2PZ37BIS_decay P sym idem x w N path).trans ?_
  exact (mul_le_mul_of_nonneg_left cap (Real.exp_pos _).le).trans
    (by rw [mul_one]; exact Real.exp_le_exp.mpr (neg_le_neg gap))

theorem p4Q2PZ37BIU_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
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
        ∃ (k : NodeH → ℕ) (δ : ℝ), (∀ z ∈ NodesI S p u v, ∃ (J : Finset ℕ) (t : ℕ → ℝ), DivI (CutI (MatrixI S p u v w z.1)) z.2 ≤ ∑ j ∈ J, t j ∧ ∃ (code : ↥J → Fin (k z) → Fin 6) (state : ↥J → ℕ → ℕ) (step : ℕ → ℕ → Fin 6 → ℕ),
          (∀ i j, state i 0 = state j 0) ∧ (∀ i (a : Fin (k z)), state i (a.val+1) = step a.val (state i a.val) (code i a)) ∧
          (∀ i, state i (k z) = i.val) ∧ ∃ σ : ℕ → ℕ, (∀ i ∈ J, σ i ∈ J) ∧ Function.Involutive σ ∧
          ∀ o ∈ J, t o + t (σ o) ≤ 0 ∨ ∃ (L : ℕ → Finset IE) (T : ℕ → Cfg → Cfg) (x : ℕ → Lp ℝ 2 (μ n)) (w : ℕ → ℕ) (N : ℕ),
        (∀ i, GoodV (L i) (T i)) ∧ (∀ i, Function.Involutive (T i)) ∧
        ‖x 0‖^2 ≤ 1 ∧ (∀ j ≤ N, ⇑(x (j+1)) =ᵐ[(μ n)] ProjE (β n) (L (w j)) (T (w j)) (⇑(x j))) ∧
        (x N = 0 ∨ (k z)*Real.log 6+δ ≤ ∑ j ∈ Finset.range N, ‖x j-x (j+1)‖^2/‖x j‖^2) ∧
        2*((t o+t (σ o))/2) ≤ (∫ V, (IW (β n) (L (w N)) (T (w N) V)/
          (IW (β n) (L (w N)) V+IW (β n) (L (w N)) (T (w N) V)))*(x N V-x N (T (w N) V))^2 ∂(μ n))) ∧
          ((NodesI S p u v).card : ℝ)*Real.exp (-δ)*(1024*(4*CN)) ≤ (β n)^2*(a n*C*DecayX l (i n) m (a n))) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BIL_spatial β μ hi s i F b a m C A L B hL cap hm hC ha scale large ?_ far stat ?_
  · filter_upwards [mix] with n h
    intro l hl dec
    obtain ⟨t,r,k,f,g,W,sep,radius,dist,cf,cg,eq,start,init,gen⟩ := h l hl dec
    refine ⟨t,r,k,f,g,W,sep,radius,dist,cf,cg,eq,start,init,?_⟩
    intro j hj y wy cy
    obtain ⟨I,w,v,ne,pos,mass,avg,steps⟩ := gen j hj y wy cy
    refine ⟨I,w,v,ne,pos,mass,avg,?_⟩
    intro o ho
    obtain ⟨D,E,T,R,ht,it,ft,hr,ir,fr,loss,stay⟩ := steps o ho
    have drop := p4Q2PZ37BIO_residual (β n) (μ n) (hi n) D E T R ht it hr ir y cy
    have balance := p4Q2PZ37BIP_balance (β n) (μ n) (hi n) D T ht it y cy
    have low := p4Q2PZ37BIQ_lower (β n) (μ n) D T ht y cy
    refine ⟨D,E,T,R,ht,it,ft,hr,ir,fr,?_,stay⟩
    let ρ := RatioX (β n) D T
    have bound : 4*v o ≤ 2*(2*Mom (μ n) (fun U => (ρ U/(1+ρ U))*(y U-y (T U)))) :=
      (le_trans loss low).trans (le_of_eq (congrArg (fun x : ℝ => 2*x) (Eq.symm balance)))
    exact (add_le_add le_rfl (show v o ≤ Mom (μ n) (fun U => (ρ U/(1+ρ U))*(y U-y (T U))) by linarith only [bound])).trans drop
  filter_upwards [near] with n h
  intro l hl dec
  obtain ⟨S,p,u,v,w,time,err,k,δ,bd,cap'⟩ := h l hl dec
  refine ⟨S,p,u,v,w,time,err,fun z => k z*Real.log 6,fun z => k z*Real.log 6+δ,δ,?_,cap'⟩
  intro z hz
  obtain ⟨J,t,flow,code,state,step,start,advance,last,σ,stable,rev,each⟩ := bd z hz
  have div := (p4Q2PZ37BII_cycle S p u v w z.1 z.2).1
  refine ⟨le_rfl,J,fun i => (t i+t (σ i))/2,
    div.symm.le.trans (flow.trans (p4Q2PZ37BIQ_pair J σ t stable rev).le),?_,?_⟩
  · have inj := p4Q2PZ37BIN_decode J (k z) code state step start advance last
    have count : J.card ≤ 6^(k z) := by simpa using Fintype.card_le_of_injective code inj
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 6)]
    exact_mod_cast count
  intro o ho
  rcases each o ho with neg|expansion
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg neg (by norm_num)) (Real.exp_pos _).le
  exact p4Q2PZ37BIU_entropy (β n) (μ n) (hi n) (k z) δ _ expansion


end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_circle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_barrier
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_words
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_greedy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_leak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIU_spatial
