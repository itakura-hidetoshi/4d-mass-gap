import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSideNetworkOptimizedBoundaryV5_PZ37BHI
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
local instance bhjProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHJ_exact (F : FlowI) :
    NormJ (CutI F) = SqJ (DivI F)/12 := by
  have h := p4Q2PZ37BHI_pairing (CutI F) (DivI F)
  have d : DivI (CutI F) = DivI F := funext fun u => (p4Q2PZ37BHI_cut F u).1
  rw [d] at h
  have e (u v : Ix) : CutI F u v ^ 2 =
      CutI F u v * (DivI F u-DivI F v) / 12 := by
    change ((DivI F u-DivI F v)/12)^2 = (DivI F u-DivI F v)/12*(DivI F u-DivI F v)/12
    ring
  calc
    _ = ∑ u : Ix, ∑ v : Ix, CutI F u v * (DivI F u-DivI F v) / 12 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => e u v
    _ = _ := by
      simp only [← Finset.sum_div,h,← sq]

theorem p4Q2PZ37BHJ_green (A : EdgesJ) (f : PotJ) :
    NormJ (GradJ A f) = ∑ u : Ix, LapJ A f u * f u := by
  refine Eq.trans ?_ (p4Q2PZ37BHI_pairing (GradJ A f) f)
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  change (if (u,v) ∈ A then f u-f v else 0)^2 =
    (if (u,v) ∈ A then f u-f v else 0)*(f u-f v)
  split <;> simp [sq]

theorem p4Q2PZ37BHJ_zero (F : FlowI) (h : NormJ F = 0) :
    ∀ u v, F u v = 0 := by
  intro u v
  have t (i : Ix) : 0 ≤ ∑ j : Ix, F i j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a : F u v^2 ≤ ∑ j : Ix, F u j^2 :=
    Finset.single_le_sum (f := fun j => F u j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ v)
  have b : (∑ j : Ix, F u j^2) ≤ NormJ F :=
    Finset.single_le_sum (f := fun i => ∑ j : Ix, F i j^2) (fun i _ => t i) (Finset.mem_univ u)
  exact sq_eq_zero_iff.mp (le_antisymm ((a.trans b).trans_eq h) (sq_nonneg _))

theorem p4Q2PZ37BHJ_kernel (A : EdgesJ) (f : PotJ) (h : LapJ A f = 0) :
    ∀ u v : Ix, (u,v) ∈ A → f u = f v := by
  have e := p4Q2PZ37BHJ_green A f
  rw [h] at e
  have z : NormJ (GradJ A f) = 0 := e.trans (Finset.sum_eq_zero fun _ _ => zero_mul _)
  intro u v huv
  have hz := p4Q2PZ37BHJ_zero _ z u v
  change (if (u,v) ∈ A then f u-f v else 0) = 0 at hz
  exact sub_eq_zero.mp ((if_pos huv).symm.trans hz)

theorem p4Q2PZ37BHJ_orth (A : EdgesJ) (F : FlowI) (hf : OnJ A F)
    (f : PotJ) (h : LapJ A f = 0) : (∑ u : Ix, DivI F u * f u) = 0 := by
  rw [← p4Q2PZ37BHI_pairing]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  by_cases e : (u,v) ∈ A
  · rw [p4Q2PZ37BHJ_kernel A f h u v e,sub_self,mul_zero]
  · rw [hf u v e,zero_mul]

theorem p4Q2PZ37BHJ_linear (A : EdgesJ) :
    ∃ L : PotJ →ₗ[ℝ] PotJ, ∀ f, L f = LapJ A f := by
  refine ⟨{ toFun := LapJ A
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro f g
    have add (u v : Ix) : GradJ A (f+g) u v = GradJ A f u v + GradJ A g u v := by
      change (if (u,v) ∈ A then (f u+g u)-(f v+g v) else 0) =
        (if (u,v) ∈ A then f u-f v else 0)+(if (u,v) ∈ A then g u-g v else 0)
      split <;> ring
    funext u
    change (∑ v : Ix, GradJ A (f+g) u v) - (∑ v : Ix, GradJ A (f+g) v u) =
      ((∑ v : Ix, GradJ A f u v)-(∑ v : Ix, GradJ A f v u)) +
      ((∑ v : Ix, GradJ A g u v)-(∑ v : Ix, GradJ A g v u))
    simp only [add,Finset.sum_add_distrib]
    ring
  · intro c f
    have mul (u v : Ix) : GradJ A (c • f) u v = c * GradJ A f u v := by
      change (if (u,v) ∈ A then c*f u-c*f v else 0) =
        c*(if (u,v) ∈ A then f u-f v else 0)
      split <;> ring
    funext u
    change (∑ v : Ix, GradJ A (c • f) u v) - (∑ v : Ix, GradJ A (c • f) v u) =
      c*((∑ v : Ix, GradJ A f u v)-(∑ v : Ix, GradJ A f v u))
    simp only [mul,← Finset.mul_sum]
    ring

theorem p4Q2PZ37BHJ_poisson (A : EdgesJ) (F : FlowI) (hf : OnJ A F) :
    ∃ f : PotJ, LapJ A f = DivI F := by
  obtain ⟨L,hL⟩ := p4Q2PZ37BHJ_linear A
  let M : LinearMap.range L →ₗ[ℝ] LinearMap.range L :=
    L.rangeRestrict.comp (LinearMap.range L).subtype
  have annih (x : PotJ) (h : L x = 0) (y : PotJ) : (∑ u : Ix, L y u*x u) = 0 := by
    rw [hL y]
    exact p4Q2PZ37BHJ_orth A (GradJ A y) (fun _ _ e => if_neg e) x ((hL x).symm.trans h)
  have z (x : PotJ) (hx : SqJ x = 0) : x = 0 := by
    funext u
    have k : (x u)^2 ≤ SqJ x :=
      Finset.single_le_sum (f := fun v => x v^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ u)
    exact sq_eq_zero_iff.mp (le_antisymm (k.trans_eq hx) (sq_nonneg _))
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero M).mpr
    intro y hy
    have e : L y.val = 0 := congrArg Subtype.val hy
    obtain ⟨x,hx⟩ := y.property
    have a := annih y.val e x
    rw [hx] at a
    exact Subtype.ext (z y.val (by simpa only [sq] using a))
  have sur : Function.Surjective M := (LinearMap.injective_iff_surjective).mp inj
  obtain ⟨y,hy⟩ := sur (L.rangeRestrict (DivI F))
  have eq : L y.val = L (DivI F) := congrArg Subtype.val hy
  let w := DivI F - y.val
  have hw : L w = 0 := by rw [show w = DivI F-y.val from rfl,map_sub,eq,sub_self]
  have b := p4Q2PZ37BHJ_orth A F hf w ((hL w).symm.trans hw)
  obtain ⟨f,hf'⟩ := y.property
  have c := annih w hw f
  rw [hf'] at c
  have zw : w = 0 := by
    apply z
    change (∑ u : Ix, (DivI F u-y.val u)^2) = 0
    have point (u : Ix) : (DivI F u-y.val u)^2 = DivI F u*w u - y.val u*w u := by
      change (DivI F u-y.val u)^2 = DivI F u*(DivI F u-y.val u) - y.val u*(DivI F u-y.val u)
      ring
    simp_rw [point]
    rw [Finset.sum_sub_distrib,b,c,sub_zero]
  exact ⟨f,(hL f).symm.trans (hf'.trans (sub_eq_zero.mp zw).symm)⟩


theorem p4Q2PZ37BHJ_project (A : EdgesJ) (F : FlowI) (hf : OnJ A F)
    (f : PotJ) (eq : LapJ A f = DivI F) :
    let H := GradJ A f
    let Z := fun u v => F u v - H u v
    OnJ A H ∧ OnJ A Z ∧ (∀ u, DivI Z u = 0) ∧
      (∑ u : Ix, ∑ v : Ix, Z u v*H u v) = 0 ∧ NormJ F = NormJ H + NormJ Z := by
  intro H Z
  have a : OnJ A H := fun _ _ e => if_neg e
  have b : OnJ A Z := fun u v e => by
    change F u v - H u v = 0
    rw [hf u v e,a u v e,sub_zero]
  have d (u : Ix) : DivI Z u = 0 := by
    have e : (∑ v : Ix, H u v) - (∑ v : Ix, H v u) =
        (∑ v : Ix, F u v) - ∑ v : Ix, F v u := congrFun eq u
    change (∑ v : Ix, (F u v-H u v)) - (∑ v : Ix, (F v u-H v u)) = 0
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
    linarith only [e]
  have orth : (∑ u : Ix, ∑ v : Ix, Z u v*H u v) = 0 := by
    have p := p4Q2PZ37BHI_pairing Z f
    refine Eq.trans ?_ (p.trans (Finset.sum_eq_zero fun u _ => by rw [d u,zero_mul]))
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases e : (u,v) ∈ A
    · exact congrArg (fun x : ℝ => Z u v*x) (if_pos e)
    · rw [b u v e,zero_mul,zero_mul]
  refine ⟨a,b,d,orth,?_⟩
  have point (u v : Ix) : F u v^2 = H u v^2 + Z u v^2 + 2*(Z u v*H u v) := by
    unfold Z
    ring
  calc
    _ = ∑ u : Ix, ∑ v : Ix, (H u v^2 + Z u v^2 + 2*(Z u v*H u v)) :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => point u v
    _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,orth,mul_zero,add_zero]

theorem p4Q2PZ37BHJ_unique (A : EdgesJ) (f g : PotJ) (h : LapJ A f = LapJ A g) :
    GradJ A f = GradJ A g := by
  obtain ⟨L,hL⟩ := p4Q2PZ37BHJ_linear A
  have e : LapJ A (f-g) = 0 := by
    rw [← hL,map_sub,hL,hL,h,sub_self]
  funext u v
  change (if (u,v) ∈ A then f u-f v else 0) = (if (u,v) ∈ A then g u-g v else 0)
  split
  · rename_i huv
    have k : f u-g u = f v-g v := p4Q2PZ37BHJ_kernel A (f-g) e u v huv
    linarith only [k]
  · rfl

theorem p4Q2PZ37BHJ_threshold (A : EdgesJ) (f : PotJ) (u v : Ix) :
    2*|GradJ A f u v| ≤ ∑ i : Ix, |LapJ A f i| := by
  let H := GradJ A f
  let t := max (f u) (f v)
  let s := fun i : Ix => if t ≤ f i then (1 : ℝ) else -1
  have pos (i j : Ix) : 0 ≤ H i j*(s i-s j) := by
    change 0 ≤ (if (i,j) ∈ A then f i-f j else 0)*
      ((if t ≤ f i then (1 : ℝ) else -1)-(if t ≤ f j then 1 else -1))
    split_ifs <;> linarith
  have e : 2*|H u v| = H u v*(s u-s v) := by
    by_cases edge : (u,v) ∈ A
    · have hu : H u v = f u-f v := if_pos edge
      rw [hu]
      rcases lt_trichotomy (f u) (f v) with h|h|h
      · have a : s u = -1 := if_neg (not_le_of_gt (h.trans_le (le_max_right _ _)))
        have b : s v = 1 := if_pos (max_le h.le le_rfl)
        rw [a,b,abs_of_neg (sub_neg.mpr h)]
        ring
      · rw [h,sub_self,abs_zero,mul_zero,zero_mul]
      · have a : s v = -1 := if_neg (not_le_of_gt (h.trans_le (le_max_left _ _)))
        have b : s u = 1 := if_pos (max_le le_rfl h.le)
        rw [a,b,abs_of_pos (sub_pos.mpr h)]
        ring
    · rw [show H u v = 0 from if_neg edge,abs_zero,mul_zero,zero_mul]
  refine e.trans_le ?_
  calc
    _ ≤ ∑ j : Ix, H u j*(s u-s j) :=
      Finset.single_le_sum (f := fun j => H u j*(s u-s j)) (fun j _ => pos u j) (Finset.mem_univ v)
    _ ≤ ∑ i : Ix, ∑ j : Ix, H i j*(s i-s j) :=
      Finset.single_le_sum (f := fun i => ∑ j : Ix, H i j*(s i-s j))
        (fun i _ => Finset.sum_nonneg fun j _ => pos i j) (Finset.mem_univ u)
    _ = ∑ i : Ix, DivI H i*s i := p4Q2PZ37BHI_pairing H s
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      change DivI H i*(if t ≤ f i then (1:ℝ) else -1) ≤ |DivI H i|
      split
      · rw [mul_one]
        exact le_abs_self _
      · rw [mul_neg_one]
        exact neg_le_abs _

theorem p4Q2PZ37BHJ_gap (A : EdgesJ) : GapJ A (1/54) := by
  intro f
  let b := LapJ A f
  have n : Fintype.card Ix = 6 := by decide
  have cs : (∑ i : Ix, |b i|)^2 ≤ 6*SqJ b := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ix)
      (fun _ => (1:ℝ)) (fun i => |b i|)
    simpa only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul,
      mul_one,Nat.cast_ofNat] using h
  have h (u v : Ix) : GradJ A f u v ^ 2 ≤ (6*SqJ b)/4 := by
    have a := (pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _))
      (p4Q2PZ37BHJ_threshold A f u v) 2).trans cs
    rw [mul_pow,sq_abs] at a
    linarith only [a]
  have k : NormJ (GradJ A f) ≤ ∑ _u : Ix, ∑ _v : Ix, (6*SqJ b)/4 :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => h u v
  simp only [Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul,Nat.cast_ofNat] at k
  change 1/54*NormJ (GradJ A f) ≤ SqJ b
  linarith only [k]

theorem p4Q2PZ37BHJ_hodge (A : EdgesJ) (F : FlowI) (hf : OnJ A F) :
    ∃ f : PotJ, LapJ A f = DivI F ∧
      (∀ g : PotJ, LapJ A g = DivI F → GradJ A g = GradJ A f) ∧
      NormJ (GradJ A f) ≤ 54*SqJ (DivI F) ∧
      ∀ c : ℝ, 0 < c → GapJ A c → NormJ (GradJ A f) ≤ SqJ (DivI F)/c := by
  obtain ⟨f,hf'⟩ := p4Q2PZ37BHJ_poisson A F hf
  refine ⟨f,hf',fun g hg => p4Q2PZ37BHJ_unique A g f (hg.trans hf'.symm),?_,?_⟩
  · have h := p4Q2PZ37BHJ_gap A f
    rw [hf'] at h
    linarith only [h]
  · intro c hc gap
    rw [le_div_iff₀ hc,mul_comm,← hf']
    exact gap f


local notation "StarJ" => (fun (i u _v : Ix) => ite (i = u) (1 : ℝ) 0)
local notation "FaceJ" => (fun p : IP => Finset.image (IR p) Finset.univ)

theorem p4Q2PZ37BHJ_star (i u : Ix) :
    DivI (StarJ i) u = if i = u then 5 else -1 := by
  change (∑ _v : Ix, if i = u then (1:ℝ) else 0) -
    (∑ v : Ix, if i = v then (1:ℝ) else 0) = _
  have n : Fintype.card Ix = 6 := by decide
  by_cases h : i = u <;> norm_num [h,n]

theorem p4Q2PZ37BHJ_fan (μ : Measure Cfg) [IsProbabilityMeasure μ] (i o : Ix) :
    let p := Fan i
    (∑ v : Ix, SideI μ p i v 1) =
      6*PhiE μ i o (WE p) - ∑ v : Ix, PhiE μ v o (WE p) := by
  intro p
  have h (v : Ix) : SideI μ p i v 1 = PhiE μ i o (WE p)-PhiE μ v o (WE p) := by
    rw [p4Q2PZ37BHI_side,one_mul]
    exact eq_sub_of_add_eq (p4Q2PZ37BHG_triangle μ i v o _ (p4Q2PZ37BHI_cont p))
  simp_rw [h]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    show Fintype.card Ix = 6 by decide,nsmul_eq_mul]
  norm_num

theorem p4Q2PZ37BHJ_adjacent (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (i j : Ix) (ne : i ≠ j) :
    let x := ∫ U, WE (Fan i) U ∂μ
    let V := 2*RI β-x^2
    Real.exp (-(12*|β|))/8-V ≤ CrossE μ (WE (Fan i)) (WE (Fan j)) x ∧
    Mom μ (fun U => WE (Fan i) U-WE (Fan j) U) ≤ 4*V-Real.exp (-(12*|β|))/4 := by
  intro x V
  have h := p4Q2PZ37BGW_floor β μ hi i j ne x
  have v : CrossE μ (WE (Fan i)) (WE (Fan i)) x ≤ V :=
    (p4Q2PZ37BHI_variance β hb μ hi symm (Fan i)).2
  have w : CrossE μ (WE (Fan j)) (WE (Fan j)) x ≤ V := by
    have a := (p4Q2PZ37BHI_variance β hb μ hi symm (Fan j)).2
    rw [← symm (Fan i) (Fan j)] at a
    exact a
  have d : Mom μ (fun U => WE (Fan i) U-WE (Fan j) U) ≤
      2*V-2*CrossE μ (WE (Fan i)) (WE (Fan j)) x :=
    (p4Q2PZ37BHI_covariance β hb μ hi symm (Fan i) (Fan j)).2.2
  constructor <;> linarith only [h,v,w,d]

theorem p4Q2PZ37BHJ_local (p : IP) : Local (FaceJ p) (WE p) := by
  intro U V h
  have e (j : Fin 4) : U (IR p j) = V (IR p j) :=
    h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  change 1-chi (IH U p) = 1-chi (IH V p)
  simp only [p4Q2PZ37AYE_holonomy,e]

theorem p4Q2PZ37BHJ_static (β : ℝ) (hb : |β| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (J K : Finset IE) (f g : Obs) (hf : Local J f) (hg : Local K g)
    (bf : ∀ U, |f U| ≤ 2) (bg : ∀ U, |g U| ≤ 2)
    (k : ℕ) (hk : 0 < k) (hd : Disjoint (Ball K (k-1)) J) :
    |(∫ U, f U*g U ∂μ) - (∫ U, f U ∂μ)*(∫ U, g U ∂μ)| ≤
      8*((1+4*(K.card:ℝ))*Real.sqrt (2*Real.log 2)+(J.card:ℝ)/9) *
        Real.exp (-(7/23040 : ℝ)*(k:ℝ)) := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A := fun _ : ℕ => (1 : Cfg)
  obtain ⟨c,hc,lim⟩ := p4Q2PZ37BCE_scalar β hb J K f g hf hg 2 2 (by norm_num)
    (by norm_num) bf bg 0 k hk hd S A hs
  have eq (n : ℕ) : Pair β 0 (S n) (A n) f g = ∫ U, (f*g) U ∂Single β (S n) (A n) := by
    let m := Single β (S n) (A n)
    change ⟪I2[m] g,T2 β (S n) (A n) 0 (I2[m] f)⟫_ℝ = _
    rw [p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := m) (𝕜 := ℝ) f,
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := m) (𝕜 := ℝ) g] with U h₁ h₂
    change (I2[m] f) U * (I2[m] g) U = f U*g U
    rw [h₁,h₂]
  have l := (p4Q2PZ37BCE_static β hb μ hi (f*g) S A hs).sub
    ((p4Q2PZ37BCE_static β hb μ hi f S A hs).mul (p4Q2PZ37BCE_static β hb μ hi g S A hs))
  simp_rw [eq] at lim
  have e := tendsto_nhds_unique l lim
  change |(∫ U, (f*g) U ∂μ) - (∫ U, f U ∂μ)*(∫ U, g U ∂μ)| ≤ _
  rw [e]
  norm_num at hc ⊢
  exact hc

theorem p4Q2PZ37BHJ_distance (β : ℝ) (hb : |β| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (p q : IP) (k : ℕ) (hk : 0 < k) (sep : Disjoint (Ball (FaceJ q) (k-1)) (FaceJ p)) :
    |(∫ U, WE p U*WE q U ∂μ) - (∫ U, WE p U ∂μ)*(∫ U, WE q U ∂μ)| ≤
      8*((1+4*((FaceJ q).card:ℝ))*Real.sqrt (2*Real.log 2)+((FaceJ p).card:ℝ)/9) *
        Real.exp (-(7/23040 : ℝ)*(k:ℝ)) := by
  have bound (p : IP) (U : Cfg) : |WE p U| ≤ 2 := by
    change |1-chi (IH U p)| ≤ 2
    obtain ⟨a,b⟩ := abs_le.mp (p4Q2PZ37AWJ_char_abs (IH U p))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact p4Q2PZ37BHJ_static β hb μ hi _ _ ⟨_,p4Q2PZ37BHI_cont p⟩ ⟨_,p4Q2PZ37BHI_cont q⟩
    (p4Q2PZ37BHJ_local p) (p4Q2PZ37BHJ_local q) (bound p) (bound q) k hk sep

theorem p4Q2PZ37BHJ_rate (a rate : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (ha : ∀ n, 0 < a n) (lim : Tendsto (fun n => rate n/a n) atTop (𝓝 ρ)) :
    ∀ᶠ n in atTop, 6*(ρ/12)*a n ≤ rate n := by
  filter_upwards [lim.eventually (lt_mem_nhds (show 6*(ρ/12) < ρ by linarith))] with n h
  exact (le_div_iff₀ (ha n)).mp (le_of_lt h)


end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_green
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_orth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_poisson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_threshold
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_hodge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_star
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_fan
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_adjacent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_static
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_distance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHJ_rate
