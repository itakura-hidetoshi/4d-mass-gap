import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralOrientedWilsonIncidenceMovingProjectionV1_PZ37BHW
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
local instance bhxProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHX_small (L : ℕ) [NeZero L] (M : MX L)
    (small : 4*M.card < L^4) : ¬∀ t : VO L, OccX L M t := by
  let a := (![2,1,1,0,0,0] : PlaneP → Fin 4)
  let b := (![3,3,2,3,2,1] : PlaneP → Fin 4)
  have axes : ∀ j : PlaneP, ∀ d : Fin 4, d ≠ AxisP j → d ≠ SideP j →
      (d = a j ∧ d ≠ b j) ∨ (d = b j ∧ d ≠ a j) := by
    unfold a b
    decide +kernel
  let corners : FX L → Bool × Bool → VO L := fun p u d =>
    if d = AxisP p.2 ∨ d = SideP p.2 then p.1 d else
      if d = a p.2 then (if u.1 then p.1 d - 1 else p.1 d)
      else (if u.2 then p.1 d - 1 else p.1 d)
  intro full
  have sub : (Finset.univ : Finset (VO L)) ⊆ M.biUnion (fun f => Finset.univ.image (corners f)) := by
    intro t _
    obtain ⟨p,hp,ht⟩ := full t
    let bit := fun d : Fin 4 => decide (p.1 d ≠ t d)
    refine Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr
      ⟨(bit (a p.2),bit (b p.2)),Finset.mem_univ _,?_⟩⟩
    funext d
    have h : p.1 d = t d ∨ (d ≠ AxisP p.2 ∧ d ≠ SideP p.2 ∧ p.1 d = t d+1) :=
      ht (Set.mem_univ d)
    have e : (if bit d then p.1 d - 1 else p.1 d) = t d := by
      unfold bit
      by_cases q : p.1 d = t d
      · simp [q]
      · simp [(h.resolve_left q).2.2]
    by_cases r : d = AxisP p.2 ∨ d = SideP p.2
    · simp only [corners,if_pos r]
      exact h.resolve_right fun s => r.elim s.1 s.2.1
    rcases axes p.2 d (not_or.mp r).1 (not_or.mp r).2 with ⟨u,_⟩|⟨u,v⟩
    · simp only [corners,if_neg r,← u]
      exact e
    · simp only [corners,if_neg r,if_neg v,← u]
      exact e
  have h := (Finset.card_le_card sub).trans (p4Q2PZ37BHV_cover M corners)
  rw [Finset.card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin] at h
  exact (Nat.not_le.mpr small) h

theorem p4Q2PZ37BHX_box (L : ℕ) [NeZero L] (M : MX L)
    (ne : M.Nonempty) (small : 4*M.card < L^4) :
    ∃ (b : BX L) (k : Fin 4), ValidX L M b ∧ RankX L M = VolX L b ∧
      (∀ d, 0 < (b.2 d).val) ∧ (b.2 k).val < L := by
  obtain ⟨p,hp⟩ := ne
  let u : BX L := (p.1,fun _ => ⟨1,by have := NeZero.pos L; omega⟩)
  have hu : u ∈ BoxesX L M := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro t h
    refine ⟨p,hp,?_⟩
    intro d _
    left
    have v : (t d-p.1 d).val < 1 := h d
    have z : (t d-p.1 d).val = 0 := by omega
    have l : t d-p.1 d = 0 := by
      rw [← ZMod.natCast_zmod_val (t d-p.1 d),z,Nat.cast_zero]
    exact (sub_eq_zero.mp l).symm
  obtain ⟨b,hb,top⟩ := Finset.exists_max_image (BoxesX L M) (VolX L) ⟨u,hu⟩
  have val := (Finset.mem_filter.mp hb).2
  have pos : 0 < VolX L b := lt_of_lt_of_le (by simp [u] : 0 < VolX L u) (top u hu)
  have hpos (d : Fin 4) : 0 < (b.2 d).val := by
    by_contra! bad
    have z : VolX L b = 0 := Finset.prod_eq_zero (Finset.mem_univ d) (Nat.eq_zero_of_le_zero bad)
    exact pos.ne' z
  have pick : ∃ k, (b.2 k).val < L := by
    by_contra! all
    exact p4Q2PZ37BHX_small L M small (fun t => val t fun d => (ZMod.val_lt _).trans_le (all d))
  obtain ⟨k,hk⟩ := pick
  exact ⟨b,k,val,le_antisymm (Finset.sup_le top) (Finset.le_sup (f := VolX L) hb),hpos,hk⟩

theorem p4Q2PZ37BHX_translate (L : ℕ) [NeZero L] (M : MX L) (b : BX L)
    (valid : ValidX L M b) (t : VO L) (inside : ∀ d, (t d).val < (b.2 d).val) :
    OccX L (M.image (TrX L b.1)) t := by
  obtain ⟨p,hp,hit⟩ := valid (t+b.1) (by simpa using inside)
  refine ⟨TrX L b.1 p,Finset.mem_image_of_mem _ hp,?_⟩
  intro d _
  change p.1 d - b.1 d = t d ∨
    (d ≠ AxisP p.2 ∧ d ≠ SideP p.2 ∧ p.1 d - b.1 d = t d + 1)
  have h : p.1 d = t d + b.1 d ∨
    (d ≠ AxisP p.2 ∧ d ≠ SideP p.2 ∧ p.1 d = t d + b.1 d + 1) := hit (Set.mem_univ d)
  rcases h with h|⟨a,c,h⟩
  · exact .inl (by rw [h,add_sub_cancel_right])
  · exact .inr ⟨a,c,by rw [h]; abel⟩

theorem p4Q2PZ37BHX_half (L : ℕ) [NeZero L] (m : ℕ) (hm : 2*m ≤ L)
    (z : ZMod L) (hz : (z - (-(m : ZMod L))).val < 2*m) :
    z.val < m ∨ (-(z+1)).val < m := by
  let i := (z - (-(m : ZMod L))).val
  have hi : i < 2*m := hz
  have e : (i : ZMod L) = z + m := by unfold i; rw [ZMod.natCast_zmod_val,sub_neg_eq_add]
  rcases Classical.em (i < m) with h|h
  · right
    have a : ((m-(i+1) : ℕ) : ZMod L) = -(z+1) := by
      rw [Nat.cast_sub (by omega : i+1 ≤ m),Nat.cast_add,Nat.cast_one,e]
      abel
    rw [← a,ZMod.val_natCast_of_lt (by omega)]
    omega
  left
  have a : ((i-m : ℕ) : ZMod L) = z := by
    rw [Nat.cast_sub (by omega : m ≤ i),e,add_sub_cancel_right]
  rw [← a,ZMod.val_natCast_of_lt (by omega)]
  omega

theorem p4Q2PZ37BHX_grow (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n)
    (M : MX L) (b : BX L) (k : Fin 4)
    (valid : ValidX L M b) (best : RankX L M = VolX L b)
    (pos : ∀ d, 0 < (b.2 d).val) (short : (b.2 k).val < L) :
    RankX L M < RankX L (CopyX (RX L k) (PX L n k true) (M.image (TrX L b.1))) := by
  let m := min (b.2 k).val n
  have hm : 2*m ≤ L := by unfold m; omega
  have big : (b.2 k).val < 2*m := by have := pos k; unfold m; omega
  let a : VO L := fun d => if d = k then -(m : ZMod L) else 0
  let w : Fin 4 → Fin (L+1) := fun d => if d = k then ⟨2*m,by omega⟩ else b.2 d
  let Y := CopyX (RX L k) (PX L n k true) (M.image (TrX L b.1))
  have more : VolX L b < VolX L (a,w) := by
    change (∏ d, (b.2 d).val) < ∏ d, (w d).val
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ (fun d => (w d).val) (Finset.mem_univ k)]
    have q : (∏ d ∈ Finset.univ.erase k, (w d).val) =
        ∏ d ∈ Finset.univ.erase k, (b.2 d).val :=
      Finset.prod_congr rfl fun d hd => by simp [w,(Finset.mem_erase.mp hd).1]
    rw [q]
    exact Nat.mul_lt_mul_of_pos_right (by simpa [w] using big)
      (Finset.prod_pos fun d _ => pos d)
  have good : ValidX L Y (a,w) := by
    intro t ht
    have other (d : Fin 4) (hd : d ≠ k) : (t d).val < (b.2 d).val := by
      simpa [a,w,hd] using ht d
    have get (s : VO L) (u : (s k).val < m) (eq : ∀ d, d ≠ k → s d = t d) :
        OccX L Y s ∧ OccX L Y (BaseO L k 0 s) := by
      apply p4Q2PZ37BHW_cells L n hl k _ s (u.trans_le (min_le_right _ _))
      apply p4Q2PZ37BHX_translate L M b valid
      intro d
      by_cases h : d = k
      · subst d
        exact u.trans_le (min_le_left _ _)
      · rw [eq d h]
        exact other d h
    rcases p4Q2PZ37BHX_half L m hm (t k) (by simpa [a,w] using ht k) with h|h
    · exact (get t h (fun _ _ => rfl)).1
    · have u := (get (BaseO L k 0 t) (by simpa using h) (by intro d hd; simp [hd])).2
      rwa [(p4Q2PZ37BHO_mirror L k 0 t).2.1] at u
  rw [best]
  exact more.trans_le (Finset.le_sup (f := VolX L)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,good⟩))

theorem p4Q2PZ37BHX_faces (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n) (k : Fin 4) :
    Function.Involutive (RX L k) ∧
    (∀ p, PX L n k true p ∨ PX L n k false p) ∧
    (∀ p, PX L n k true (RX L k p) ↔ PX L n k false p) ∧
    ∀ p, PX L n k true p → PX L n k false p → RX L k p = p := by
  have ne : ∀ d : PlaneP, AxisP d ≠ SideP d := by decide +kernel
  obtain ⟨_,flip,fix⟩ := p4Q2PZ37BHR_mirror L n hl k
  refine ⟨?_,fun p => p4Q2PZ37BHQ_side L n k p.1 _ _ (ne p.2),?_,?_⟩
  · rintro ⟨x,d⟩
    obtain ⟨a,b,_⟩ := p4Q2PZ37BHO_mirror L k 0 x
    by_cases h : AxisP d = k ∨ SideP d = k <;> simp only [h,if_true,if_false,a,b]
  · rintro ⟨x,d⟩
    suffices ∀ (P N : EO L → Prop), (∀ e, P (EdgeR L k e) ↔ N e) →
        ∀ i j : Fin 4, i ≠ j →
        (AllQ L P (RefW L k 0 x i j) i j ↔ AllQ L N x i j) from
      this (ClosedQ L n k true) (ClosedQ L n k false) flip (AxisP d) (SideP d) (ne d)
    intro P N fl i j ij
    obtain ⟨_,_,up,off⟩ := p4Q2PZ37BHO_mirror L k 0 x
    have a := fl (x,i)
    have b := fl (UpO L x i,j)
    have c := fl (UpO L x j,i)
    have e := fl (x,j)
    by_cases u : i = k
    · subst i
      simp only [true_or,if_true,if_neg (Ne.symm ij),up,(off j (Ne.symm ij)).2] at a b c e ⊢
      constructor
      · rintro ⟨s,t,v,w⟩
        exact ⟨a.mp s,b.mp w,c.mp v,e.mp t⟩
      · rintro ⟨s,t,v,w⟩
        exact ⟨a.mpr s,e.mpr w,c.mpr v,b.mpr t⟩
    by_cases v : j = k
    · subst j
      simp only [or_true,if_true,if_neg u,up,(off i u).2] at a b c e ⊢
      constructor
      · rintro ⟨s,t,r,w⟩
        exact ⟨a.mp r,b.mp t,c.mp s,e.mp w⟩
      · rintro ⟨s,t,r,w⟩
        exact ⟨c.mpr r,b.mpr t,a.mpr s,e.mpr w⟩
    have h : ¬(i = k ∨ j = k) := not_or.mpr ⟨u,v⟩
    simp only [if_neg h,if_neg u,if_neg v,(off i u).1,(off j v).1] at a b c e ⊢
    exact and_congr a (and_congr b (and_congr c e))
  · rintro ⟨x,d⟩ hp hn
    have u := ((p4Q2PZ37BHQ_seam L n k (x,AxisP d)).mp ⟨hp.1,hn.1⟩).1
    have v := ((p4Q2PZ37BHQ_seam L n k (x,SideP d)).mp ⟨hp.2.2.2,hn.2.2.2⟩).1
    change AxisP d ≠ k at u
    change SideP d ≠ k at v
    have e := congrArg Prod.fst (fix (x,AxisP d) ⟨hp.1,hn.1⟩)
    simp only [if_neg u] at e
    simp only [u,v,or_self,if_false,e]

theorem p4Q2PZ37BHX_copy {α : Type} [DecidableEq α] (R : α → α)
    (P N : α → Prop) [DecidablePred P] (rev : Function.Involutive R)
    (all : ∀ p, P p ∨ N p) (flip : ∀ p, P (R p) ↔ N p)
    (fix : ∀ p, P p → N p → R p = p) (M : Finset α) (p : α) :
    p ∈ CopyX R P M ↔ if P p then p ∈ M else R p ∈ M := by
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro (⟨m,h⟩|⟨q,⟨m,h⟩,rfl⟩)
    · rwa [if_pos h]
    by_cases g : P (R q)
    · rw [if_pos g,fix q h ((flip q).mp g)]
      exact m
    rwa [if_neg g,rev q]
  · by_cases h : P p
    · rw [if_pos h]
      exact fun m => .inl ⟨m,h⟩
    rw [if_neg h]
    exact fun m => .inr ⟨R p,⟨m,(flip p).mpr ((all p).resolve_left h)⟩,rev p⟩

theorem p4Q2PZ37BHX_mass {α : Type} [Fintype α] [DecidableEq α] (R : α → α)
    (P N : α → Prop) [DecidablePred P] [DecidablePred N] (rev : Function.Involutive R)
    (all : ∀ p, P p ∨ N p) (flip : ∀ p, P (R p) ↔ N p)
    (fix : ∀ p, P p → N p → R p = p) (M : Finset α) :
    2*(M.card : ℝ) = ((CopyX R P M).card : ℝ) + ((CopyX R N M).card : ℝ) := by
  let f := fun (S : Finset α) (p : α) => if p ∈ S then (1 : ℝ) else 0
  have count (S : Finset α) : (∑ p, f S p) = (S.card : ℝ) := by
    unfold f
    rw [← Finset.sum_filter]
    simp
  have back (p : α) : N (R p) ↔ P p := by rw [← flip (R p),rev p]
  have e (p : α) : f M p + f M (R p) = f (CopyX R P M) p + f (CopyX R N M) p := by
    unfold f
    simp only [p4Q2PZ37BHX_copy R P N rev all flip fix M p,
      p4Q2PZ37BHX_copy R N P rev (fun q => (all q).symm) back (fun q h a => fix q a h) M p]
    by_cases a : P p
    · by_cases b : N p
      · simp only [if_pos a,if_pos b,fix p a b]
      simp only [if_pos a,if_neg b]
    simp only [if_neg a,if_pos ((all p).resolve_left a)]
    exact add_comm _ _
  have h := Finset.sum_congr (show (Finset.univ : Finset α) = Finset.univ from rfl) (fun p _ => e p)
  let E : α ≃ α := ⟨R,R,rev,rev⟩
  have eq : (∑ p, f M (R p)) = ∑ p, f M p := Equiv.sum_comp E (f M)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,eq,count,count,count] at h
  rwa [two_mul]

theorem p4Q2PZ37BHX_pair {α : Type} [Fintype α] [DecidableEq α] (R : α → α)
    (P N : α → Prop) [DecidablePred P] [DecidablePred N] (rev : Function.Involutive R)
    (all : ∀ p, P p ∨ N p) (flip : ∀ p, P (R p) ↔ N p)
    (fix : ∀ p, P p → N p → R p = p) (M : Finset α) (A B : α → ℝ) (mirror : ∀ p, B p = A (R p)) :
    let w := fun p => if P p then (if N p then CoefX M p/2 else CoefX M p) else 0
    (∑ p, w p * A p) + (∑ p, w p * B p) = ∑ p, CoefX (CopyX R P M) p * A p := by
  intro w
  let E : α ≃ α := ⟨R,R,rev,rev⟩
  have h : (∑ p, w p * B p) = ∑ p, w (R p) * A p := by
    refine Eq.trans ?_ (Equiv.sum_comp E (fun p => w (R p) * A p))
    refine Finset.sum_congr rfl (fun p _ => ?_)
    change w p * B p = w (R (R p)) * A (R p)
    rw [rev p,mirror p]
  rw [h,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  have u : w p + w (R p) = if P p then CoefX M p else CoefX M (R p) :=
    p4Q2PZ37BHW_shared R P N (CoefX M) all flip rev fix p
  rw [← add_mul,u]
  have m := p4Q2PZ37BHX_copy R P N rev all flip fix M p
  by_cases a : P p <;> simp [m,a]

theorem p4Q2PZ37BHX_integrals (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n)
    (k : Fin 4) (b : ℝ) (M : MX L) :
    let p := fun e => ClosedQ L n k true e ∧ ClosedQ L n k false e
    ∃ f g : (Subtype p → G) → ℝ,
      ZX L b M = (∫ u, f u*g u ∂HPi (Subtype p)) ∧
      ZX L b (CopyX (RX L k) (PX L n k true) M) = (∫ u, f u*f u ∂HPi (Subtype p)) ∧
      ZX L b (CopyX (RX L k) (PX L n k false) M) = ∫ u, g u*g u ∂HPi (Subtype p) := by
  intro p
  let P := PX L n k true
  let N := PX L n k false
  let R := RX L k
  let T := TurnO L k 0
  let w := fun z => if P z then (if N z then CoefX M z/2 else CoefX M z) else 0
  let v := fun z => if N z then (if P z then CoefX M z/2 else CoefX M z) else 0
  let H := fun U => ∑ z, w z * WQ L U z
  let K := fun U => ActX L M U - H U
  let Z := fun F : (EO L → G) → ℝ => ∫ U, Real.exp (-(b*F U)) ∂HPi (EO L)
  obtain ⟨rev,all,flip,fix⟩ := p4Q2PZ37BHX_faces L n hl k
  have back (z : FX L) : N (R z) ↔ P z := (flip (R z)).symm.trans (by rw [rev z])
  have mirror (U : EO L → G) (z : FX L) : WQ L (T U) z = WQ L U (R z) := by
    have ne : ∀ i : PlaneP, AxisP i ≠ SideP i := by decide +kernel
    exact p4Q2PZ37BHO_face L k 0 U z.1 _ _ (ne z.2)
  have neg (U : EO L → G) : K U = ∑ z, v z * WQ L U z := by
    unfold K H
    change (∑ z, CoefX M z * WQ L U z) - _ = _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    have cover : P z ∨ N z := all z
    unfold v w
    split_ifs <;> first | ring1 | tauto
  have y : (fun U => H U + H (T U)) = ActX L (CopyX R P M) :=
    funext fun U => p4Q2PZ37BHX_pair R P N rev all flip fix M _ _ (mirror U)
  have z : (fun U => K (T U)+K U) = ActX L (CopyX R N M) := by
    funext U
    rw [add_comm,neg,neg]
    exact p4Q2PZ37BHX_pair R N P rev (fun q => (all q).symm) back
      (fun q h a => fix q a h) M _ _ (mirror U)
  obtain ⟨f,g,x',y',z'⟩ := p4Q2PZ37BHS_replicate L n hl k b (CoefX M)
  exact ⟨f,g,x',(congrArg Z y.symm).trans y',(congrArg Z z.symm).trans z'⟩

theorem p4Q2PZ37BHX_cont (L : ℕ) [NeZero L] (b : ℝ) (M : MX L) :
    Continuous (fun U : EO L → G => Real.exp (-(b*ActX L M U))) := by
  have c (e : EO L) : Continuous (fun U : EO L → G => U e) := continuous_apply e
  have a : Continuous (ActX L M) := continuous_finset_sum _ fun _ _ =>
    continuous_const.mul (continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp
      ((((c _).mul (c _)).mul (c _).inv).mul (c _).inv)))
  exact (continuous_const.mul a).neg.rexp

theorem p4Q2PZ37BHX_pos (L : ℕ) [NeZero L] (b : ℝ) (M : MX L) : 0 < ZX L b M := by
  have a := (p4Q2PZ37BHX_cont L b M).integrable_of_hasCompactSupport (μ := HPi (EO L))
    (HasCompactSupport.of_compactSpace _)
  apply lt_of_le_of_ne (integral_nonneg fun _ => (Real.exp_pos _).le)
  intro e
  have z := (integral_eq_zero_iff_of_nonneg (fun _ => (Real.exp_pos _).le) a).mp e.symm
  obtain ⟨x,hx⟩ := z.exists
  exact (Real.exp_pos _).ne' hx

theorem p4Q2PZ37BHX_shift (L : ℕ) [NeZero L] (b : ℝ) (M : MX L) (a : VO L) :
    (M.image (TrX L a)).card = M.card ∧ ZX L b M = ZX L b (M.image (TrX L a)) := by
  let E : FX L ≃ FX L := ⟨TrX L a,fun p => (p.1+a,p.2),
    fun p => by simp,fun p => by simp⟩
  let J : EO L ≃ EO L := ⟨fun e => (e.1-a,e.2),fun e => (e.1+a,e.2),
    fun e => by simp,fun e => by simp⟩
  let T := fun (U : EO L → G) e => U (J e)
  have mp : MeasurePreserving T (HPi (EO L)) (HPi (EO L)) :=
    p4Q2PZ37BHR_haar J (fun _ => false)
  refine ⟨Finset.card_image_of_injective _ E.injective,?_⟩
  have up (x : VO L) (i : Fin 4) : UpO L x i - a = UpO L (x-a) i := by
    funext d
    change x d + (if d = i then 1 else 0) - a d = x d - a d + _
    abel
  have act (U : EO L → G) : ActX L M (T U) = ActX L (M.image (TrX L a)) U := by
    refine Eq.trans ?_ (Equiv.sum_comp E (fun p => CoefX (M.image (TrX L a)) p * WQ L U p))
    apply Finset.sum_congr rfl
    intro p _
    have m : E p ∈ M.image (TrX L a) ↔ p ∈ M := by
      constructor
      · intro h
        obtain ⟨q,hq,h⟩ := Finset.mem_image.mp h
        exact (E.injective h) ▸ hq
      · exact fun h => Finset.mem_image_of_mem _ h
    have face : WQ L (T U) p = WQ L U (E p) := by
      simp only [T,J,E,Equiv.coe_fn_mk,up]
    rw [face]
    simp only [m]
  have eq := integral_map_of_stronglyMeasurable (μ := HPi (EO L)) mp.measurable
    (p4Q2PZ37BHX_cont L b M).stronglyMeasurable
  rw [mp.map_eq] at eq
  exact eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun u =>
    congrArg (fun t => Real.exp (-(b*t))) (act u)))

theorem p4Q2PZ37BHX_cut (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n)
    (b : ℝ) (M : MX L) (gain : 0 < FreeX L b M) (small : 4*(M.card : ℝ) < (L:ℝ)^4) :
    ∃ (Y Z : MX L) (f g : (EO L → G) → ℝ), RankX L M < RankX L Y ∧
      2*(M.card : ℝ) = (Y.card : ℝ) + (Z.card : ℝ) ∧
      Integrable (fun u => f u*f u) (HPi (EO L)) ∧ Integrable (fun u => g u*g u) (HPi (EO L)) ∧
      Integrable (fun u => f u*g u) (HPi (EO L)) ∧
      (∫ u, f u*f u ∂HPi (EO L)) = Real.exp (FreeX L b Y) ∧
      (∫ u, g u*g u ∂HPi (EO L)) = Real.exp (FreeX L b Z) ∧
      (∫ u, f u*g u ∂HPi (EO L)) = Real.exp (FreeX L b M) := by
  have ne : M.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at gain
    exact (lt_irrefl (0:ℝ)) (by simpa only [sub_self] using gain)
  obtain ⟨d,k,v,top,pos,short⟩ := p4Q2PZ37BHX_box L M ne (by exact_mod_cast small)
  let B := M.image (TrX L d.1)
  let Y := CopyX (RX L k) (PX L n k true) B
  let Z := CopyX (RX L k) (PX L n k false) B
  obtain ⟨card,eq⟩ := p4Q2PZ37BHX_shift L b M d.1
  obtain ⟨rev,all,flip,fix⟩ := p4Q2PZ37BHX_faces L n hl k
  have mass : 2*(M.card : ℝ) = (Y.card : ℝ) + (Z.card : ℝ) := by
    rw [← card]
    exact p4Q2PZ37BHX_mass _ _ _ rev all flip fix B
  let p := fun e => ClosedQ L n k true e ∧ ClosedQ L n k false e
  let π := fun (U : EO L → G) (e : Subtype p) => U e.val
  have hp : MeasurePreserving π (HPi (EO L)) (HPi (Subtype p)) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : EO L => DH) p)
  obtain ⟨f,g,hx,hy,hz⟩ := p4Q2PZ37BHX_integrals L n hl k b B
  exact p4Q2PZ37BHW_common _ _ π hp (fun S : MX L => S.card) (RankX L) (ZX L b)
    (ZX L b ∅) (p4Q2PZ37BHX_pos L b ∅) M Y Z
    (p4Q2PZ37BHX_grow L n hl M d k v top pos short) mass (p4Q2PZ37BHX_pos L b)
    f g (eq.trans hx) hy hz

theorem p4Q2PZ37BHX_top (L : ℕ) [NeZero L] (b : ℝ) (hb : 0 < b) :
    Real.log (ZQ L b) ≤ Real.log (ZQ L (b/2)) ∧
    ∀ M : MX L, FreeX L b M ≤ Real.log (ZQ L (b/2))-Real.log (ZQ L b) := by
  have z : ZX L b ∅ = ZQ L b := by simp
  have full : ZX L b Finset.univ = ZQ L (b/2) := by
    apply integral_congr_ae
    filter_upwards with U
    change Real.exp (-(b * ∑ p, CoefX (Finset.univ : MX L) p * WQ L U p)) =
      Real.exp (-(b/2 * ∑ p, WQ L U p))
    simp only [Finset.mem_univ,if_true,← Finset.mul_sum]
    ring_nf
  have upper (M : MX L) : Real.log (ZX L b M) ≤ Real.log (ZQ L (b/2)) := by
    rw [← full]
    apply Real.log_le_log (p4Q2PZ37BHX_pos L b M)
    have integ (S : MX L) := (p4Q2PZ37BHX_cont L b S).integrable_of_hasCompactSupport
      (μ := HPi (EO L)) (HasCompactSupport.of_compactSpace _)
    refine integral_mono (integ M) (integ Finset.univ) ?_
    intro U
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply mul_le_mul_of_nonneg_left _ hb.le
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _)))
    by_cases e : p ∈ M <;> norm_num [e]
  refine ⟨by rw [← z]; exact upper ∅,fun M => ?_⟩
  change Real.log (ZX L b M) - Real.log (ZX L b ∅) ≤ _
  rw [z]
  exact sub_le_sub (upper M) le_rfl

theorem p4Q2PZ37BHX_second (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n)
    (b : ℝ) (hb : 0 < b) (large : 4*|LN (32*b)| ≤ L)
    (surface : 36864*b ≤ L*Real.exp (-(6*b)))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (dlr : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (I : Finset ℕ) (many : (L:ℝ)^4 ≤ 256*(I.card : ℝ))
    (τ : ℕ → Cfg → Cfg) (ct : ∀ i, Continuous (τ i))
    (stat : ∀ i ∈ I, MeasurePreserving (τ i) μ μ)
    (D : Finset IE) (Z : (↥D → G) → ℝ) (cz : Continuous Z) (hb1 : 1 ≤ b)
    (pos : 0 < ∫ x, Real.exp (-b*Z x) ∂HaarU D)
    (edge : ∀ A x,
      let V := (PlaneP × Fin L × Fin L) × (Fin L ⊕ Fin (L-1))
      let W := V ⊕ (Fin 12 × Fin L × Fin L × Fin L)
      ∃ (f : W → ℝ) (g : V → ℝ) (u : ℝ), SumY (Inc D) (Patch D A x) = u + ∑ i, f i ∧
        Z x = u + ∑ i, g i ∧ (∀ i, 0 ≤ f i ∧ f i ≤ 2) ∧ (∀ i, 0 ≤ g i ∧ g i ≤ 2))
    (localZ : ∀ J ⊆ I, ∃ d : MX L, (d.card : ℝ) ≤ 6*(J.card : ℝ) ∧
      ∃ R : (↥D → G) → ℝ, Continuous R ∧
        (∀ A x, (∏ j ∈ J, Real.exp (b/2*SumL (τ j (Patch D A x)))) = R x) ∧
        (∫ x, R x*Real.exp (-b*Z x) ∂HaarU D)/(∫ x, Real.exp (-b*Z x) ∂HaarU D) =
          Real.exp (FreeX L b d)) :
    (∫ U, HeatL b U ∂μ) ≤ 4*CN ∧ (∫ U, DM b U ∂μ) ≤ 4*CN ∧
    ∀ i j : Ix, Mom μ (fun U => WE (Fan i) U - WE (Fan j) U) ≤ (16/b^2)*(4*CN) := by
  obtain ⟨hp,top⟩ := p4Q2PZ37BHX_top L b hb
  exact p4Q2PZ37BHQ_box (HPi (EO L)) (FreeX L b) (fun M : MX L => M.card)
    (RankX L) L b hb large surface hp top (fun _ => Nat.cast_nonneg _)
    (p4Q2PZ37BHX_cut L n hl b) μ dlr I many τ ct stat D Z cz hb1 pos edge localZ

theorem p4Q2PZ37BHX_iterate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ (T : GRS → Cfg → Cfg) (R : Obs → Obs), LawH T ∧
      (∀ f : Obs, (∃ p ∈ PairsS, ⇑(R f) = NextU b T (⇑f) p) ∧
        (∫ U, LossH b T (⇑f) U ∂μ) ≤ VarU b μ T (⇑f) - VarU b μ T (⇑(R f))) ∧
      ∀ (f : Obs) (n : ℕ), VarU b μ T (⇑(R^[n] f)) ≤
        (1-(2/15)/(1+Real.exp (52*Real.sqrt 3*|b|)))^n * VarU b μ T (⇑f) := by
  obtain ⟨T,law,inv,_,bd⟩ := p4Q2PZ37BHW_amplitude
  have step (f : Obs) : ∃ g : Obs, (∃ p ∈ PairsS, ⇑g = NextU b T (⇑f) p) ∧
      (∫ U, LossH b T (⇑f) U ∂μ) ≤ VarU b μ T (⇑f) - VarU b μ T (⇑g) := by
    obtain ⟨p,hp,c,h⟩ := p4Q2PZ37BHU_budget b μ hi T law
      inv (⇑f) f.continuous
    exact ⟨⟨_,c⟩,⟨p,hp,rfl⟩,h⟩
  choose R hr using step
  refine ⟨T,R,law,hr,?_⟩
  intro f n
  let d := (2/15)/(1+Real.exp (52*Real.sqrt 3*|b|))
  have pos : 0 ≤ 1-d := sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
    (by linarith [Real.exp_pos (52*Real.sqrt 3*|b|)]))
  have one (g : Obs) : VarU b μ T (⇑(R g)) ≤ (1-d)*VarU b μ T (⇑g) := by
    have h : d*VarU b μ T (⇑g) ≤ VarU b μ T (⇑g)-VarU b μ T (⇑(R g)) :=
      (p4Q2PZ37BHT_dissipation b μ hi T law (⇑g) g.continuous _
        (Real.exp_pos _).le (p4Q2PZ37BHU_parity b T law bd)).trans (hr g).2
    linarith only [h]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (one _).trans (mul_le_mul_of_nonneg_left ih pos)

theorem p4Q2PZ37BHX_blocks (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ (T : GRS → Cfg → Cfg) (R : Obs → Obs), LawH T ∧
      ∀ (f : Obs) (k d : ℕ),
        (∑ i ∈ Finset.range (k*d), ∫ U, LossH b T (⇑(R^[i] f)) U ∂μ) ≤
          VarU b μ T (⇑f) - VarU b μ T (⇑(R^[k*d] f)) ∧
        VarU b μ T (⇑(R^[k*d] f)) ≤
          ((1-(2/15)/(1+Real.exp (52*Real.sqrt 3*|b|)))^k)^d * VarU b μ T (⇑f) := by
  obtain ⟨T,R,law,step,rate⟩ := p4Q2PZ37BHX_iterate b μ hi
  refine ⟨T,R,law,fun f k d => ⟨?_,by rw [← pow_mul]; exact rate f _⟩⟩
  generalize k*d = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Function.iterate_succ_apply']
    exact (add_le_add ih (step (R^[n] f)).2).trans (by linarith)

theorem p4Q2PZ37BHX_common {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P Q : H → H) (p : ∀ z, inner ℝ (P z) (z-P z) = 0)
    (q : ∀ z, inner ℝ (Q z) (z-Q z) = 0) (x : H) :
    Q (P x) = x ↔ P x = x ∧ Q x = x := by
  have split (u z : H) (h : inner ℝ u (z-u) = 0) : ‖z‖^2 = ‖u‖^2+‖z-u‖^2 := by
    have k := norm_add_sq_real u (z-u)
    rw [show u+(z-u) = z by abel,h] at k
    linarith
  constructor
  · intro e
    have a := split _ _ (p x)
    have b := split _ _ (q (P x))
    rw [e] at b
    have z : ‖x-P x‖ = 0 := by nlinarith [sq_nonneg ‖P x-x‖]
    have u := (sub_eq_zero.mp (norm_eq_zero.mp z)).symm
    exact ⟨u,by rwa [u] at e⟩
  · rintro ⟨a,b⟩
    rwa [a]

theorem p4Q2PZ37BHX_angle {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) (c : ℝ) (orth : inner ℝ q (p-q) = 0)
    (angle : |inner ℝ q p| ≤ c * ‖q‖ * ‖p‖) :
    ‖q‖^2 ≤ c^2 * ‖p‖^2 := by
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at orth
  rw [sub_eq_zero.mp orth,abs_of_nonneg (sq_nonneg _)] at angle
  by_cases h : ‖q‖ = 0
  · rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have pos := lt_of_le_of_ne (norm_nonneg q) (Ne.symm h)
  have t : ‖q‖ ≤ c*‖p‖ := (mul_le_mul_iff_right₀ pos).mp (by
    nlinarith only [angle])
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg q) t 2

theorem p4Q2PZ37BHX_entropy (u x E S : ℝ) (D : Finset ℕ) (cost : ℕ → ℝ)
    (cover : u ≤ ∑ i ∈ D, cost i) (count : (D.card : ℝ) ≤ Real.exp S)
    (energy : ∀ i ∈ D, cost i ≤ Real.exp (-E)*x^2) :
    u ≤ Real.exp (S-E)*x^2 := by
  apply cover.trans
  refine (Finset.sum_le_sum energy).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,sub_eq_add_neg,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right count (by positivity)

theorem p4Q2PZ37BHX_decay (b : ℝ) (k : ℕ) :
    0 ≤ (1-(2/15)/(1+Real.exp (52*Real.sqrt 3*|b|)))^k ∧
    (1-(2/15)/(1+Real.exp (52*Real.sqrt 3*|b|)))^k ≤ 1 := by
  have pos : 0 ≤ 1-(2/15)/(1+Real.exp (52*Real.sqrt 3*|b|)) :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
      (by linarith [Real.exp_pos (52*Real.sqrt 3*|b|)]))
  exact ⟨pow_nonneg pos _,pow_le_one₀ pos (sub_le_self _ (by positivity))⟩

theorem p4Q2PZ37BHX_mix (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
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
            12*m*a n ≤ (1-(1-(2/15)/(1+Real.exp (52*Real.sqrt 3*|β n|)))^k')*(1-Real.exp (S-E))))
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
  refine p4Q2PZ37BHW_mix β μ hi s i F b a m C A L B hL cap hm hC ha scale localData M align ?_ far near
  filter_upwards [mix] with n hn
  intro l hl h
  obtain ⟨t,r,k,x,sep,rad,raw,tail⟩ := hn l hl h
  refine ⟨t,r,k,x,sep,rad,raw,fun e => ?_⟩
  obtain ⟨dist,eq,start,loss⟩ := tail e
  refine ⟨dist,eq,start,fun d => ?_⟩
  obtain ⟨u,v,w,E,S,D,c,j,first,second,step,cover,count,energy,rate⟩ := loss d
  obtain ⟨pos,le⟩ := p4Q2PZ37BHX_decay (β n) j
  exact ⟨u,v,w,_,_,pos,le,first,second,step,p4Q2PZ37BHX_entropy u (x d) E S D c
    cover count energy,rate⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_small
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_translate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_half
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_grow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_faces
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_copy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_integrals
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_pos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_top
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_blocks
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_common
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_angle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHX_mix
