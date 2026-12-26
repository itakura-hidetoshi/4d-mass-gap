import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralStaplePartitionDefectSharpBoundaryV5_PZ37BHM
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
local instance bhnProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHN_reflect {X : Type} [MeasurableSpace X] (ν : Measure X)
    (f g : X → ℝ) (ff : Integrable (fun x => f x*f x) ν)
    (gg : Integrable (fun x => g x*g x) ν) (fg : Integrable (fun x => f x*g x) ν)
    (a b c : ℝ) (ha : (∫ x, f x*f x ∂ν) = Real.exp a)
    (hb : (∫ x, g x*g x ∂ν) = Real.exp b)
    (hc : (∫ x, f x*g x ∂ν) = Real.exp c) : 2*c ≤ a+b := by
  let u := Real.exp a
  let v := Real.exp c
  have h : 0 ≤ ∫ x, (v*v)*(f x*f x) + (u*u)*(g x*g x) -
      (2*u*v)*(f x*g x) ∂ν := by
    apply integral_nonneg
    intro x
    change (0:ℝ) ≤ (v*v)*(f x*f x)+(u*u)*(g x*g x)-(2*u*v)*(f x*g x)
    linarith only [sq_nonneg (v*f x-u*g x)]
  have isum : Integrable (fun x => (v*v)*(f x*f x)+(u*u)*(g x*g x)) ν :=
    (ff.const_mul (v*v)).add (gg.const_mul (u*u))
  rw [integral_sub isum (fg.const_mul (2*u*v)),
    integral_add (ff.const_mul (v*v)) (gg.const_mul (u*u)),integral_const_mul,
    integral_const_mul,integral_const_mul,ha,hb,hc] at h
  apply Real.exp_le_exp.mp
  rw [two_mul,Real.exp_add,Real.exp_add]
  apply le_of_mul_le_mul_left _ (Real.exp_pos a)
  unfold u v at h
  linarith only [h]

theorem p4Q2PZ37BHN_chess {X : Type} [Fintype X] (F w : X → ℝ) (rank : X → ℕ)
    (P V : ℝ) (hv : 0 < V) (hp : 0 ≤ P)
    (top : ∀ x, F x ≤ P)
    (step : ∀ x, 0 < F x → 4*w x < V →
      ∃ y z, rank x < rank y ∧ 2*F x ≤ F y+F z ∧ 2*w x = w y+w z)
    (hn : ∀ x, 0 ≤ w x) (d : X) :
    F d ≤ 4*P/V*w d := by
  classical
  let H := fun x => F x - 4*P/V*w x
  have un : (Finset.univ : Finset X).Nonempty := ⟨d,Finset.mem_univ _⟩
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ H un
  let A := Finset.univ.filter (fun x => H x = H u)
  obtain ⟨x,hx,best⟩ := Finset.exists_max_image A rank
    (show A.Nonempty from ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)
  have eq : H x = H u := (Finset.mem_filter.mp hx).2
  have maxH (y : X) : H y ≤ H x := (hu y (Finset.mem_univ _)).trans_eq eq.symm
  apply sub_nonpos.mp
  refine (maxH d).trans ?_
  by_contra! bad
  have pos : 0 < F x := lt_of_le_of_lt (mul_nonneg (by positivity : 0 ≤ 4*P/V) (hn x))
    (sub_pos.mp bad)
  have small : 4*w x < V := by
    by_contra! h
    have e : P ≤ 4*P/V*w x := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hv]
      linarith only [mul_le_mul_of_nonneg_left h hp]
    exact (not_lt_of_ge ((top x).trans e)) (sub_pos.mp bad)
  obtain ⟨y,z,hr,hs,hw⟩ := step x pos small
  have m : 2*H x ≤ H y+H z := by
    unfold H
    linarith only [hs,congrArg (fun t : ℝ => 4*P/V*t) hw]
  have mem : y ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    linarith only [m,maxH z,maxH y,eq]⟩
  exact (not_lt_of_ge (best y mem)) hr

theorem p4Q2PZ37BHN_double (t : ℝ) (ht : 0 < t) :
    0 < QM t ∧ LN t ≤ CA + LN (2*t) := by
  let v := fun _ : Ix => (1 : G)
  have r : RadA v = 6 := by
    change Real.sqrt (∑ i : Ix, ∑ j : Ix, chi ((v i)⁻¹*v j)) = 6
    rw [show (∑ i : Ix, ∑ j : Ix, chi ((v i)⁻¹*v j)) = (6:ℝ)^2 by
      norm_num [v,p4Q2PZ37BHA_one,Fintype.card_prod],Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]
  obtain ⟨cp,hd,hz⟩ := p4Q2PZ37BGI_six v
  have pos (s : ℝ) : 0 < Part v s :=
    zero_lt_one.trans_le (p4Q2PZ37BGI_normalizer _ 6 s cp hd hz).2.2
  have qp (s : ℝ) : 0 < QM s := by
    have h := pos (s/6)
    rw [p4Q2PZ37BHM_axis,r,show s/6*6=s by ring] at h
    exact pos_of_mul_pos_right h (Real.exp_pos _).le
  refine ⟨qp t,?_⟩
  have h := (div_le_iff₀ (pos (t/3))).mp
    (p4Q2PZ37BHM_compare (t/3) (by positivity) v).2
  change Real.exp (3*(t/3))*Part v (t/3/2) ≤
    Real.exp CA * Real.exp (t/3/2*(6-RadA v))*Part v (t/3) at h
  rw [p4Q2PZ37BHM_axis,p4Q2PZ37BHM_axis,r,sub_self,mul_zero,Real.exp_zero,mul_one,
    show t/3/2*6=t by ring,show t/3*6=2*t by ring,show 3*(t/3)=t by ring,
    ← mul_assoc,← Real.exp_add,← two_mul,mul_left_comm (Real.exp CA)] at h
  have z := le_of_mul_le_mul_left h (Real.exp_pos (2*t))
  apply Real.exp_le_exp.mp
  change Real.exp (Real.log (QM t)) ≤ Real.exp (CA+Real.log (QM (2*t)))
  rwa [Real.exp_add,Real.exp_log (qp t),Real.exp_log (qp (2*t))]

theorem p4Q2PZ37BHN_scale (b : ℝ) (hb : 0 < b) :
    LN (b/2) ≤ 6*CA + LN (32*b) := by
  have h := (p4Q2PZ37BHN_double (b/2) (by positivity)).2
  rw [show 2*(b/2)=b by ring] at h
  have g (s : ℝ) (hs : 0 < s) : LN (s*b) ≤ CA + LN (2*s*b) := by
    rw [mul_assoc]
    exact (p4Q2PZ37BHN_double _ (mul_pos hs hb)).2
  have z := (p4Q2PZ37BHN_double b hb).2
  have w := g 2 (by norm_num)
  have x := g 4 (by norm_num)
  have y := g 8 (by norm_num)
  have u := g 16 (by norm_num)
  simp only [show (2:ℝ)*2=4 by norm_num,show (2:ℝ)*4=8 by norm_num,
    show (2:ℝ)*8=16 by norm_num,show (2:ℝ)*16=32 by norm_num] at w x y u
  linarith only [h,z,w,x,y,u]

theorem p4Q2PZ37BHN_pressure (b L lo hi : ℝ) (hb : 0 < b) (hl : 1 ≤ L)
    (lower : (3*L^4+L^3)*LN (32*b) ≤ lo)
    (upper : hi ≤ 3*(L^4-L^3)*LN (b/2)) :
    (hi-lo)/L^4 ≤ 18*CA + 4*|LN (32*b)|/L := by
  have hL : 0 < L := by linarith
  have m := mul_le_mul_of_nonneg_left (p4Q2PZ37BHN_scale b hb)
    (show 0 ≤ 3*(L^4-L^3) by
      have h := mul_le_mul_of_nonneg_left hl (pow_nonneg hL.le 3)
      linarith)
  have a := mul_le_mul_of_nonneg_left (neg_le_abs (LN (32*b))) (pow_nonneg hL.le 3)
  have e : 0 ≤ CA*L^3 := by positivity
  rw [div_le_iff₀ (by positivity : 0 < L^4),add_mul,
    show 4*|LN (32*b)|/L*L^4=4*|LN (32*b)| * L^3 by
      rw [div_mul_eq_mul_div,div_eq_iff hL.ne']
      ring]
  linarith only [lower,upper,m,a,e]

theorem p4Q2PZ37BHN_stars {X : Type} [Fintype X] (F w : X → ℝ) (rank : X → ℕ)
    (b L lo hi : ℝ) (hb : 0 < b) (hl : 1 ≤ L) (large : 4*|LN (32*b)| ≤ L)
    (lower : (3*L^4+L^3)*LN (32*b) ≤ lo)
    (upper : hi ≤ 3*(L^4-L^3)*LN (b/2)) (hp : lo ≤ hi)
    (top : ∀ x, F x ≤ hi-lo)
    (step : ∀ x, 0 < F x → 4*w x < L^4 →
      ∃ y z, rank x < rank y ∧ 2*F x ≤ F y+F z ∧ 2*w x = w y+w z)
    (hn : ∀ x, 0 ≤ w x) (d : X) (k : ℕ) (hd : w d ≤ 6*k) :
    Real.exp (F d) ≤ CN^k := by
  have hL : 0 < L := by linarith
  have z := p4Q2PZ37BHN_chess F w rank (hi-lo) (L^4) (by positivity) (sub_nonneg.mpr hp)
    top step hn d
  have y := p4Q2PZ37BHN_pressure b L lo hi hb hl lower upper
  have c : (hi-lo)/L^4 ≤ 18*CA+1 := y.trans (add_le_add le_rfl ((div_le_iff₀ hL).mpr
    (by simpa using large)))
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have a := mul_le_mul_of_nonneg_right c (hn d)
  have u := mul_le_mul_of_nonneg_left hd (show 0 ≤ 18*CA+1 by positivity)
  rw [mul_div_assoc] at z
  linarith only [z,a,u]

theorem p4Q2PZ37BHN_expand (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (I : Finset ℕ) (Y : ℕ → Cfg → ℝ) (cy : ∀ i, Continuous (Y i))
    (t C : ℝ) (ht : 0 ≤ t)
    (W : Cfg → ℝ) (cw : Continuous W) (D : ℝ)
    (mix : ∀ J ⊆ I, (∫ U, W U * ∏ j ∈ J, Y j U ∂μ) ≤ D*C^J.card) :
    (∫ U, W U * ∏ j ∈ I, (1+t*Y j U) ∂μ) ≤ D*(1+t*C)^I.card := by
  induction I using Finset.induction_on generalizing W D with
  | empty => simpa using mix ∅ (Finset.empty_subset _)
  | @insert i I h ih =>
    let V := fun U => W U*Y i U
    let R := fun U => ∏ j ∈ I, (1+t*Y j U)
    have cv : Continuous V := cw.mul (cy i)
    have cr : Continuous R := continuous_finset_prod _ fun j _ =>
      continuous_const.add (continuous_const.mul (cy j))
    have a := ih W cw D (fun J hj => mix J (hj.trans (Finset.subset_insert _ _)))
    have b := ih V cv (D*C) (by
      intro J hj
      have z := mix (insert i J) (Finset.insert_subset_insert i hj)
      have ne : i ∉ J := fun e => h (hj e)
      simp only [Finset.prod_insert ne,Finset.card_insert_of_notMem ne,pow_succ] at z
      simp only [V,mul_assoc]
      rw [mul_comm C (C^J.card)]
      exact z)
    have eq (U : Cfg) : W U * ∏ j ∈ insert i I, (1+t*Y j U) =
        W U*R U + t*(V U*R U) := by
      rw [Finset.prod_insert h]
      unfold R V
      ring
    simp_rw [eq]
    rw [integral_add (p4Q2PZ37BHD_int μ (fun U => W U*R U) (cw.mul cr))
      ((p4Q2PZ37BHD_int μ (fun U => V U*R U) (cv.mul cr)).const_mul t),integral_const_mul,
      Finset.card_insert_of_notMem h,pow_succ]
    refine (add_le_add a (mul_le_mul_of_nonneg_left b ht)).trans_eq ?_
    ring

theorem p4Q2PZ37BHN_transfer (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (I : Finset ℕ) (ne : I.Nonempty) (Y : ℕ → Cfg → ℝ) (cy : ∀ i, Continuous (Y i))
    (t C B M : ℝ) (ht : 0 < t) (hc : 0 ≤ C)
    (bd : ∀ i ∈ I, ∀ U, 0 ≤ t*Y i U ∧ t*Y i U ≤ 1)
    (stat : ∀ i ∈ I, (∫ U, Y i U ∂μ) = M)
    (cost : B ≤ I.card*t*C)
    (mix : ∀ J ⊆ I, (∫ U, ∏ j ∈ J, Y j U ∂μ) ≤ Real.exp B*C^J.card) :
    M ≤ 4*C := by
  let S := fun U => ∑ i ∈ I, Y i U
  let R := fun U => ∏ i ∈ I, (1+t*Y i U)
  let a : ℝ := t/2*I.card*M
  have cs : Continuous S := continuous_finset_sum _ fun i _ => cy i
  have cr : Continuous R := continuous_finset_prod _ fun i _ =>
    continuous_const.add (continuous_const.mul (cy i))
  have mean : (∫ U, S U ∂μ) = I.card*M := by
    unfold S
    rw [integral_finset_sum _ (fun i _ => p4Q2PZ37BHD_int μ _ (cy i)),
      Finset.sum_congr rfl stat,Finset.sum_const,nsmul_eq_mul]
  have point (U : Cfg) : Real.exp a * (t/2*S U + (1-a)) ≤ R U := by
    have e : Real.exp a * (t/2*S U + (1-a)) ≤ Real.exp (t/2*S U) := by
      rw [show t/2*S U + (1-a) = (t/2*S U-a)+1 by ring]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add,show a+(t/2*S U-a)=t/2*S U by ring]
    refine e.trans ?_
    unfold S R
    rw [Finset.mul_sum,Real.exp_sum]
    refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) ?_
    intro i h
    obtain ⟨l,u⟩ := bd i h U
    have z : 1 ≤ (1+t*Y i U)*Real.exp (-(t/2*Y i U)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
        (show 0 ≤ 1+t*Y i U by linarith only [l]))
      nlinarith only [mul_nonneg l (sub_nonneg.mpr u)]
    rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul] at z
    exact z
  have h := integral_mono
    ((((p4Q2PZ37BHD_int μ S cs).const_mul (t/2)).add
      (integrable_const (1-a))).const_mul (Real.exp a)) (p4Q2PZ37BHD_int μ R cr) point
  change (∫ U, Real.exp a * (t/2*S U + (1-a)) ∂μ) ≤ _ at h
  rw [integral_const_mul,integral_add ((p4Q2PZ37BHD_int μ S cs).const_mul _)
    (integrable_const _),integral_const_mul,mean,integral_const,probReal_univ,one_smul,
    show t/2*(I.card*M)+(1-a)=1 by unfold a; ring,mul_one] at h
  have p : (∫ U, R U ∂μ) ≤ Real.exp B*(1+t*C)^I.card := by
    simpa only [one_mul,R] using p4Q2PZ37BHN_expand μ I Y cy t C ht.le
      (fun _ => 1) continuous_const (Real.exp B) (by simpa only [one_mul] using mix)
  have q : 1+t*C ≤ Real.exp (t*C) := by rw [add_comm]; exact Real.add_one_le_exp _
  have z := (h.trans p).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) q I.card) (Real.exp_pos B).le)
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp] at z
  have n : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
  apply le_of_mul_le_mul_left _ (mul_pos n ht)
  unfold a at z
  linarith only [z,cost]

theorem p4Q2PZ37BHN_box {X A : Type} [Fintype X] [MeasurableSpace A]
    (ν : Measure A) (F w : X → ℝ) (rank : X → ℕ)
    (b L lo hi : ℝ) (hb : 0 < b) (hl : 1 ≤ L) (large : 4*|LN (32*b)| ≤ L)
    (surface : 36864*b ≤ L*Real.exp (-(6*b)))
    (lower : (3*L^4+L^3)*LN (32*b) ≤ lo)
    (upper : hi ≤ 3*(L^4-L^3)*LN (b/2)) (hp : lo ≤ hi)
    (top : ∀ x, F x ≤ hi-lo) (hn : ∀ x, 0 ≤ w x)
    (cut : ∀ x, 0 < F x → 4*w x < L^4 →
      ∃ (y z : X) (f g : A → ℝ), rank x < rank y ∧ 2*w x = w y+w z ∧
      Integrable (fun u => f u*f u) ν ∧ Integrable (fun u => g u*g u) ν ∧
      Integrable (fun u => f u*g u) ν ∧
      (∫ u, f u*f u ∂ν) = Real.exp (F y) ∧ (∫ u, g u*g u ∂ν) = Real.exp (F z) ∧
      (∫ u, f u*g u ∂ν) = Real.exp (F x))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (dlr : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (I : Finset ℕ) (many : L^4 ≤ 256*(I.card : ℝ))
    (τ : ℕ → Cfg → Cfg) (ct : ∀ i, Continuous (τ i))
    (stat : ∀ i ∈ I, MeasurePreserving (τ i) μ μ)
    (patch : ∀ J ⊆ I, ∃ d, w d ≤ 6*(J.card : ℝ) ∧
      (∫ U, ∏ j ∈ J, Real.exp (b/2*SumL (τ j U)) ∂μ) ≤
        Real.exp (144*b*L^3)*Real.exp (F d)) :
    (∫ U, HeatL b U ∂μ) ≤ 4*CN ∧ (∫ U, DM b U ∂μ) ≤ 4*CN ∧
    ∀ i j : Ix, Mom μ (fun U => WE (Fan i) U - WE (Fan j) U) ≤ (16/b^2)*(4*CN) := by
  have c : Continuous SumL := by
    let e := (Fintype.equivFinOfCardEq (show Fintype.card Ix = 6 by decide)).symm
    have eq : SumL = fun U => WE (Fan (e 0)) U + (WE (Fan (e 1)) U +
        (WE (Fan (e 2)) U + (WE (Fan (e 3)) U + (WE (Fan (e 4)) U + WE (Fan (e 5)) U)))) :=
      funext fun U => p4Q2PZ37BHL_six e (fun i => WE (Fan i) U)
    rw [eq]
    have w (i : Fin 6) := p4Q2PZ37BHI_cont (Fan (e i))
    exact (w 0).add ((w 1).add ((w 2).add ((w 3).add ((w 4).add (w 5)))))
  let t := Real.exp (-(6*b))
  let Y := fun (i : ℕ) (U : Cfg) => Real.exp (b/2*SumL (τ i U))
  have ht : 0 < t := Real.exp_pos _
  have hL : 0 < L := by linarith
  have n : 0 < (I.card : ℝ) := by linarith only [many,pow_pos hL 4]
  have ne : I.Nonempty := Finset.card_pos.mp (by exact_mod_cast n)
  have cost : 144*b*L^3 ≤ I.card*t*CN := by
    have a := mul_le_mul_of_nonneg_right surface (pow_nonneg hL.le 3)
    have d := mul_le_mul_of_nonneg_right many ht.le
    have h : 1 ≤ CN := Real.one_le_exp_iff.mpr (by positivity)
    refine le_trans ?_ (le_mul_of_one_le_right (mul_pos n ht).le h)
    unfold t at d ⊢
    linarith only [a,d]
  have step : ∀ x, 0 < F x → 4*w x < L^4 →
      ∃ y z, rank x < rank y ∧ 2*F x ≤ F y+F z ∧ 2*w x = w y+w z := by
    intro x a d
    obtain ⟨y,z,f,g,e,r,ff,gg,fg,u,v,s⟩ := cut x a d
    exact ⟨y,z,e,p4Q2PZ37BHN_reflect ν f g ff gg fg _ _ _ u v s,r⟩
  have z : (∫ U, HeatL b U ∂μ) ≤ 4*CN := by
    rw [← p4Q2PZ37BHL_dlr b μ dlr]
    refine p4Q2PZ37BHN_transfer μ I ne Y (fun i => (continuous_const.mul (c.comp (ct i))).rexp)
      t CN (144*b*L^3) _ ht (Real.exp_pos _).le ?_ ?_ cost ?_
    · intro i _ U
      refine ⟨mul_nonneg ht.le (Real.exp_pos _).le,?_⟩
      have sum : SumL (τ i U) ≤ 12 := by
        calc
          _ ≤ ∑ _ : Ix, (2:ℝ) := by
            apply Finset.sum_le_sum
            intro j _
            change 1-chi (IH (τ i U) (Fan j)) ≤ 2
            linarith only [(abs_le.mp (p4Q2PZ37AWJ_char_abs (IH (τ i U) (Fan j)))).1]
          _ = 12 := by norm_num [Fintype.card_prod]
      change Real.exp (-(6*b))*Real.exp (b/2*SumL (τ i U)) ≤ 1
      rw [← Real.exp_add,Real.exp_le_one_iff]
      linarith only [mul_le_mul_of_nonneg_left sum hb.le]
    · intro i h
      have mp := stat i h
      have cf : Continuous (fun U => Real.exp (b/2*SumL U)) := (continuous_const.mul c).rexp
      have v := integral_map_of_stronglyMeasurable (μ := μ) mp.measurable cf.stronglyMeasurable
      rw [mp.map_eq] at v
      exact v.symm
    · intro J h
      obtain ⟨d,hd,v⟩ := patch J h
      exact v.trans (mul_le_mul_of_nonneg_left
        (p4Q2PZ37BHN_stars F w rank b L lo hi hb hl large lower upper hp top step hn d J.card hd)
        (Real.exp_pos _).le)
  exact ⟨z,(p4Q2PZ37BHM_moment b hb μ dlr).1.trans z,fun i j =>
    (p4Q2PZ37BHL_second b hb μ dlr i j).trans (mul_le_mul_of_nonneg_left z (by positivity))⟩

theorem p4Q2PZ37BHN_loss (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ) :
    let p := PE (RatioX β D T) T f
    Mom μ f - Mom μ p = Mom μ (fun U => f U-p U) ∧
    PE (RatioX β D T) T p = p := by
  intro p
  obtain ⟨_,_,same,h⟩ := p4Q2PZ37BHE_invariant β μ hi D T ht inv f mf hf
  constructor
  · have e := (h (fun _ => 0) measurable_const (MemLp.zero) (Filter.Eventually.of_forall
      (fun _ => rfl))).1
    apply sub_eq_iff_eq_add.mpr
    simpa only [sub_zero,p] using e
  · funext U
    have z : 0 < RatioX β D T U := (p4Q2PZ37BGX_ratio β D T ht.1).2 U
    change (p U + RatioX β D T U*p (T U))/(1+RatioX β D T U) = p U
    have q : p (T U) = p U := same U
    rw [q,div_eq_iff (by positivity : 1+RatioX β D T U ≠ 0)]
    ring

theorem p4Q2PZ37BHN_axial (t : ℝ) (a b : G) :
    (∫ y : G, Real.exp (-(t*(1-chi (a*y*b)))) ∂DH) = QM t := by
  have mp := normalizedCompactHaar_measurePreserving_mul_left_right G a b
  have cf : Continuous (fun y : G => Real.exp (-(t*(1-chi y)))) :=
    (continuous_const.mul (continuous_const.sub p4Q2PZ37AWJ_char_cont)).neg.rexp
  have z := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable cf.stronglyMeasurable
  rw [mp.map_eq] at z
  exact z.symm

theorem p4Q2PZ37BHN_patch {X : Type} [MeasurableSpace X] (ν : Measure X)
    (f g Y : X → ℝ) (B : ℝ)
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hfy : Integrable (fun x => Y x*f x) ν) (hgy : Integrable (fun x => Y x*g x) ν)
    (pf : 0 < ∫ x, f x ∂ν) (pg : 0 < ∫ x, g x ∂ν)
    (py : ∀ x, 0 ≤ Y x) (pos : ∀ x, 0 ≤ g x)
    (bd : ∀ x, f x ≤ Real.exp B*g x ∧ g x ≤ Real.exp B*f x) :
    (∫ x, Y x*f x ∂ν)/(∫ x, f x ∂ν) ≤
      Real.exp (2*B)*((∫ x, Y x*g x ∂ν)/(∫ x, g x ∂ν)) := by
  have a := integral_mono hg (hf.const_mul (Real.exp B)) (fun x => (bd x).2)
  have b : (∫ x, Y x*f x ∂ν) ≤ ∫ x, Real.exp B*(Y x*g x) ∂ν := by
    apply integral_mono hfy (hgy.const_mul _)
    intro x
    exact (mul_le_mul_of_nonneg_left (bd x).1 (py x)).trans_eq (mul_left_comm _ _ _)
  change (∫ x, g x ∂ν) ≤ ∫ x, Real.exp B*f x ∂ν at a
  rw [integral_const_mul] at a b
  rw [two_mul,Real.exp_add,← mul_div_assoc,div_le_div_iff₀ pf pg]
  have u : 0 ≤ ∫ x, Y x*g x ∂ν := integral_nonneg (fun x => mul_nonneg (py x) (pos x))
  refine (mul_le_mul b a pg.le (mul_nonneg (Real.exp_pos _).le u)).trans_eq ?_
  ring

theorem p4Q2PZ37BHN_mix (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (x : ℕ → ℝ), DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ 
        |F n l| ≤ L ∧ (r < t → t-r ≤ k ∧ x k = F n l ∧ |x 0| ≤ L ∧ ∀ d,
          ∃ (D : Finset IE) (T : Cfg → Cfg) (f : Cfg → ℝ),
            GoodV D T ∧ Function.Involutive T ∧ Measurable f ∧ MemLp f 2 (μ n) ∧
            (x d)^2 = Mom (μ n) f ∧
            (x (d+1))^2 ≤ Mom (μ n) (PE (RatioX (β n) D T) T f) ∧
            12*m*a n*(x d)^2 ≤ Mom (μ n) (fun U => f U - PE (RatioX (β n) D T) T f U)))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (g d : ℕ → ℝ),
        ∀ T : Ix → Ix → Cfg → Cfg,
          (∀ r j, GoodV (DomV j r) (T r j) ∧ Function.Involutive (T r j) ∧
            ∀ U, DD j r (T r j U) = -DD j r U) →
          ∃ r : Ix, |(∑ t ∈ s n, if b n t = l then F n t else 0) - RawK (μ n) S p u v g d| +
            (|ErrK (μ n) S p u v g d| + CostL (β n) (μ n) S p u v (fun e => (g e+d e)/2) r (T r))
              ≤ a n*C*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BHL_uniform β μ hi s i F b a m C A L B hL cap hm hC ha scale localData ?_ far near
  filter_upwards [mix] with n hn
  intro l hl h
  obtain ⟨t,r,k,x,sep,rad,raw,tail⟩ := hn l hl h
  refine ⟨t,r,k,x,sep,rad,raw,fun e => ?_⟩
  obtain ⟨dist,eq,start,loss⟩ := tail e
  refine ⟨dist,eq,start,fun d => ?_⟩
  obtain ⟨D,T,f,ht,inv,mf,hf,hx,hy,hz⟩ := loss d
  have q := (p4Q2PZ37BHN_loss (β n) (μ n) (hi n) D T ht inv f mf hf).1
  exact (hz.trans_eq q.symm).trans (sub_le_sub hx.ge hy)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_chess
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_double
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_pressure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_stars
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_expand
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_axial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHN_mix
