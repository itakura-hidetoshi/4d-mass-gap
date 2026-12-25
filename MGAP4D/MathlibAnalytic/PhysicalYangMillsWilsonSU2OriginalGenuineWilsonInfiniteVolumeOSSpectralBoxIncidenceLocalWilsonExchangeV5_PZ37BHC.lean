import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralFinitePatchPressureBoundaryExchangeV5_PZ37BHB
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
local instance bhcProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "AxesC" => PeriodicHypercubicAxisPair
local notation "CubeC" => (fun n : ℕ => Fintype.piFinset (fun _ : Fin 4 => Finset.Ico (0 : ℤ) (n : ℤ)))
local notation "LinksC" => (fun n : ℕ => Finset.product (CubeC n) (Finset.univ : Finset (Fin 4)))
local notation "WallC" => (fun (n : ℕ) (i : Fin 4) => Fintype.piFinset
  (fun k : Fin 4 => ite (k = i) ({-1} : Finset ℤ) (Finset.Ico 0 (n : ℤ))))
local notation "CoreC" => (fun (n : ℕ) (i j : Fin 4) => Fintype.piFinset
  (fun k : Fin 4 => Finset.Ico (0 : ℤ) (ite (k = i ∨ k = j) ((n : ℤ)-1) (n : ℤ))))
local notation "OuterC" => (fun (n : ℕ) (i j : Fin 4) => CubeC n ∪ WallC n i ∪ WallC n j)
local notation "ShiftC" => integerHypercubicShift
local notation "RateC" => (fun b : ℝ => 8*(1/b)^2 + (2/3)*KZ b/b)

theorem p4Q2PZ37BHC_wall (n : ℕ) (hn : 0 < n) (i : Fin 4) (x : Site) :
    x ∈ CubeC n ∨ ShiftC x i ∈ CubeC n ↔ x ∈ CubeC n ∪ WallC n i := by
  simp only [Finset.mem_union,Fintype.mem_piFinset,Finset.mem_Ico,
    integerHypercubicShift,Pi.add_apply,integerHypercubicUnit]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    by_cases a : x i = -1
    · right
      intro k
      by_cases e : k = i
      · simp [e,a]
      · simpa [e] using h k
    left
    intro k
    by_cases e : k = i
    · subst k
      have t := h i
      simp at t
      omega
    simpa [e] using h k
  · rintro (h|h)
    · exact Or.inl h
    right
    intro k
    by_cases e : k = i
    · subst k
      have t := h i
      simp at t
      simp [t,hn]
    simpa [e] using h k

theorem p4Q2PZ37BHC_core (n : ℕ) (i j : Fin 4) (x : Site) :
    x ∈ CoreC n i j ↔ x ∈ CubeC n ∧ ShiftC x i ∈ CubeC n ∧ ShiftC x j ∈ CubeC n := by
  simp only [Fintype.mem_piFinset,Finset.mem_Ico,integerHypercubicShift,
    Pi.add_apply,integerHypercubicUnit]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩ <;> intro k <;> specialize h k <;> split_ifs at * <;> omega
  · rintro ⟨h,a,c⟩ k
    specialize h k
    specialize a k
    specialize c k
    split_ifs at * <;> omega

theorem p4Q2PZ37BHC_fiber (n : ℕ) (hn : 0 < n) (a : AxesC) (x : Site) :
    ((x,a) ∈ Inc (LinksC n) ↔ x ∈ OuterC n a.val.1 a.val.2) ∧
    ((x,a) ∈ Inc (LinksC n) \ EdgeB (LinksC n) ↔ x ∈ CoreC n a.val.1 a.val.2) := by
  have h : (x,a) ∈ Inc (LinksC n) ↔ ∃ k : Fin 4, IR (x,a) k ∈ LinksC n := by
    rw [p4Q2PZ37AYE_incident_mem]
    constructor
    · rintro ⟨e,he,k,rfl⟩
      exact ⟨k,he⟩
    · rintro ⟨k,hk⟩
      exact ⟨_,hk,k,rfl⟩
  have t : Finset.image (IR (x,a)) Finset.univ ⊆ LinksC n ↔
      ∀ k : Fin 4, IR (x,a) k ∈ LinksC n := by simp [Finset.subset_iff]
  have u := p4Q2PZ37BHC_wall n hn a.val.1 x
  have v := p4Q2PZ37BHC_wall n hn a.val.2 x
  rw [Finset.mem_union] at u v
  have mem (y : Site) (i : Fin 4) : (y,i) ∈ LinksC n ↔ y ∈ CubeC n := by
    exact ⟨fun he => (Finset.mem_product.mp he).1,
      fun he => Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩⟩
  have e0 : IR (x,a) 0 ∈ LinksC n ↔ x ∈ CubeC n := mem x a.val.1
  have e1 : IR (x,a) 1 ∈ LinksC n ↔ ShiftC x a.val.1 ∈ CubeC n := mem (ShiftC x a.val.1) a.val.2
  have e2 : IR (x,a) 2 ∈ LinksC n ↔ ShiftC x a.val.2 ∈ CubeC n := mem (ShiftC x a.val.2) a.val.1
  have e3 : IR (x,a) 3 ∈ LinksC n ↔ x ∈ CubeC n := mem x a.val.2
  have ex : (x,a) ∈ Inc (LinksC n) ↔ x ∈ CubeC n ∨
      ShiftC x a.val.1 ∈ CubeC n ∨ ShiftC x a.val.2 ∈ CubeC n := by
    rw [h]
    constructor
    · rintro ⟨k,hk⟩
      fin_cases k
      · exact Or.inl (e0.mp hk)
      · exact Or.inr (Or.inl (e1.mp hk))
      · exact Or.inr (Or.inr (e2.mp hk))
      · exact Or.inl (e3.mp hk)
    · rintro (hx|hx|hx)
      · exact ⟨0,e0.mpr hx⟩
      · exact ⟨1,e1.mpr hx⟩
      · exact ⟨2,e2.mpr hx⟩
  constructor
  · rw [ex,Finset.mem_union,Finset.mem_union,← u]
    constructor
    · rintro (a0|a1|a2)
      · exact Or.inl (Or.inl a0)
      · exact Or.inl (Or.inr a1)
      · exact (v.mp (Or.inr a2)).elim (fun w => Or.inl (Or.inl w)) Or.inr
    · rintro ((a0|a1)|a2)
      · exact Or.inl a0
      · exact Or.inr (Or.inl a1)
      · exact (v.mpr (Or.inr a2)).elim Or.inl (fun w => Or.inr (Or.inr w))
  · rw [Finset.mem_sdiff,Finset.mem_filter,t,p4Q2PZ37BHC_core]
    constructor
    · rintro ⟨hi,hnc⟩
      have all : ∀ k : Fin 4, IR (x,a) k ∈ LinksC n :=
        Classical.byContradiction fun z => hnc ⟨hi,z⟩
      exact ⟨e0.mp (all 0),e1.mp (all 1),e2.mp (all 2)⟩
    · rintro ⟨hx,hy,hz⟩
      refine ⟨ex.mpr (Or.inl hx),fun z => z.2 ?_⟩
      intro k
      fin_cases k
      · exact e0.mpr hx
      · exact e1.mpr hy
      · exact e2.mpr hz
      · exact e3.mpr hx

theorem p4Q2PZ37BHC_cards (n : ℕ) (i j : Fin 4) (ne : i ≠ j) :
    (CubeC n).card = n^4 ∧ (OuterC n i j).card = n^4+2*n^3 ∧
      (CoreC n i j).card = n^2*(n-1)^2 := by
  have c : (CubeC n).card = n^4 := by simp [Fintype.card_piFinset,Int.card_Ico]
  have w (l : Fin 4) : (WallC n l).card = n^3 := by
    fin_cases l <;> simp [Fintype.card_piFinset,Fin.prod_univ_four,Int.card_Ico] <;> ring
  have d (l : Fin 4) : Disjoint (CubeC n) (WallC n l) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h := Fintype.mem_piFinset.mp hx l
    have g := Fintype.mem_piFinset.mp hy l
    simp at h g
    omega
  have e : Disjoint (WallC n i) (WallC n j) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    have h := Fintype.mem_piFinset.mp hx i
    have g := Fintype.mem_piFinset.mp hy i
    simp [ne] at h g
    omega
  refine ⟨c,?_,?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d j,e⟩),
      Finset.card_union_of_disjoint (d i),c,w,w]
    ring
  · have z : ((n : ℤ)-1).toNat = n-1 := by omega
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim |
      (simp [Fintype.card_piFinset,Fin.prod_univ_four,Int.card_Ico,z]; ring)

theorem p4Q2PZ37BHC_total (s : Finset IP) (f : AxesC → Finset Site) (m : ℕ)
    (hf : ∀ a x, (x,a) ∈ s ↔ x ∈ f a) (hc : ∀ a, (f a).card = m) :
    s.card = 6*m := by
  let g := fun a : AxesC => (f a).product ({a} : Finset AxesC)
  have eq : s = Finset.univ.biUnion g := by
    ext ⟨x,a⟩
    simp [g,hf]
  have d : (↑(Finset.univ : Finset AxesC) : Set AxesC).PairwiseDisjoint g := by
    intro a _ b _ ne
    refine Finset.disjoint_left.mpr fun x hx hy => ne ?_
    exact (Finset.mem_singleton.mp (Finset.mem_product.mp hx).2).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hy).2)
  have h : Fintype.card AxesC = 6 := by decide
  rw [eq,Finset.card_biUnion d]
  simp [g,hc,h]

theorem p4Q2PZ37BHC_box (n : ℕ) (hn : 0 < n) :
    (LinksC n).card = 4*n^4 ∧ (Inc (LinksC n)).card = 6*(n^4+2*n^3) ∧
    (EdgeB (LinksC n)).card + 6*n^2 = 24*n^3 := by
  have h (a : AxesC) := p4Q2PZ37BHC_cards n a.val.1 a.val.2 (ne_of_lt a.property)
  have u := p4Q2PZ37BHC_total (Inc (LinksC n)) (fun a => OuterC n a.val.1 a.val.2)
    _ (fun a x => (p4Q2PZ37BHC_fiber n hn a x).1) (fun a => (h a).2.1)
  have v := p4Q2PZ37BHC_total (Inc (LinksC n) \ EdgeB (LinksC n))
    (fun a => CoreC n a.val.1 a.val.2) _ (fun a x => (p4Q2PZ37BHC_fiber n hn a x).2)
    (fun a => (h a).2.2)
  have sub : EdgeB (LinksC n) ⊆ Inc (LinksC n) := Finset.filter_subset _ _
  have q := Finset.card_sdiff_add_card_eq_card sub
  rw [v,u] at q
  refine ⟨?_,u,?_⟩
  · change (CubeC n ×ˢ (Finset.univ : Finset (Fin 4))).card = _
    rw [Finset.card_product,(p4Q2PZ37BHC_cards n 0 1 (by decide)).1]
    simp [mul_comm]
  · have id : 6*(n^2*(n-1)^2)+24*n^3 = 6*(n^4+2*n^3)+6*n^2 := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
      ring
    omega

theorem p4Q2PZ37BHC_ratio (n : ℕ) (hn : 0 < n) :
    2*((EdgeB (LinksC n)).card : ℝ)/(LinksC n).card = 12/(n : ℝ)-3/(n : ℝ)^2 := by
  obtain ⟨d,_,e⟩ := p4Q2PZ37BHC_box n hn
  have t : ((EdgeB (LinksC n)).card : ℝ) + 6*n^2 = 24*(n : ℝ)^3 := by exact_mod_cast e
  rw [d,show ((EdgeB (LinksC n)).card : ℝ) = 24*(n : ℝ)^3-6*n^2 by linarith]
  push_cast
  field_simp
  ring

theorem p4Q2PZ37BHC_mean (μ : Measure Cfg) [IsProbabilityMeasure μ] (p : IP) :
    Integrable (WE p) μ := by
  have h : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37BHC_local (b : ℝ) (hb : 1 ≤ b)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (p : IP) (symm : ∀ q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ) :
    (∫ U, WE p U ∂μ) ≤ RateC b := by
  let w := ∫ U, WE p U ∂μ
  have bp : 0 < b := by linarith
  have kn : 0 ≤ KZ b := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_pow₀ (by linarith)))
  by_contra! bad
  have pos : 0 < w - RateC b := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := exists_nat_gt (8/(w-RateC b))
  have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
  obtain ⟨d,h,e⟩ := p4Q2PZ37BHC_box n (by exact_mod_cast np)
  have t : ((EdgeB (LinksC n)).card : ℝ) + 6*n^2 = 24*(n : ℝ)^3 := by exact_mod_cast e
  have z := p4Q2PZ37BHB_dlr (LinksC n) b hb μ hi
  rw [integral_finset_sum _ (fun q _ => p4Q2PZ37BHC_mean μ q),
      Finset.sum_congr rfl (fun q _ => (symm q).symm),Finset.sum_const,nsmul_eq_mul] at z
  change ((Inc (LinksC n)).card : ℝ) * (∫ U, WE p U ∂μ) ≤
    (b*(((Inc (LinksC n)).card : ℝ)*(8*(1/b)^2) + 2*((EdgeB (LinksC n)).card : ℝ)) +
    ((LinksC n).card : ℝ)*KZ b)/b at z
  rw [d,h] at z
  push_cast at z
  have a := (div_lt_iff₀ pos).mp hn
  have c := mul_lt_mul_of_pos_right a (show 0 < 6*(n : ℝ)^3*b by positivity)
  have l := (le_div_iff₀ bp).mp z
  dsimp only [w] at c
  have u := mul_nonneg (show 0 ≤ 12*(n : ℝ)^3 by positivity)
    (sub_nonneg.mpr (show 8*(1/b)^2 ≤ (∫ U, WE p U ∂μ) by
      have r : 0 ≤ (2/3)*KZ b/b := by positivity
      exact le_trans (le_add_of_nonneg_right r) bad.le))
  have v : 2/3*KZ b/b*b = 2/3*KZ b := div_mul_cancel₀ _ bp.ne'
  linarith only [l,c,congrArg (fun x : ℝ => x*b) t,mul_nonneg u bp.le,
    congrArg (fun x : ℝ => 6*(n : ℝ)^4*x) v, show 0 ≤ (n : ℝ)^2*b by positivity]

theorem p4Q2PZ37BHC_symmetry (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (tr : ∀ (x : Site) (a : AxesC), ∃ T : Cfg → Cfg, MeasurePreserving T μ μ ∧
      ∀ U, WE (x,a) U = WE (0,a) (T U))
    (rot : ∀ a c : AxesC, ∃ T : Cfg → Cfg, MeasurePreserving T μ μ ∧
      ∀ U, WE (0,a) U = WE (0,c) (T U)) (p q : IP) :
    (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ := by
  have eq (s t : IP) (h : ∃ T : Cfg → Cfg, MeasurePreserving T μ μ ∧
      ∀ U, WE s U = WE t (T U)) : (∫ U, WE s U ∂μ) = ∫ U, WE t U ∂μ := by
    obtain ⟨T,ht,hT⟩ := h
    simp_rw [hT]
    have hme : AEStronglyMeasurable (WE t) (Measure.map T μ) := by
      rw [ht.map_eq]
      exact (p4Q2PZ37BHC_mean μ t).aestronglyMeasurable
    rw [← integral_map ht.measurable.aemeasurable hme,ht.map_eq]
  exact (eq p _ (tr p.1 p.2)).trans ((eq _ _ (rot p.2 q.2)).trans (eq q _ (tr q.1 q.2)).symm)

theorem p4Q2PZ37BHC_Q (b : ℝ) (hb : 1 ≤ b)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ) (i k : Ix) :
    (∫ U, MinA (Six U Fan Slot) ∂μ) ≤ 6*RateC b ∧
    Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤ 128*(6*RateC b+CA/b) := by
  have bp : 0 < b := by linarith
  have z := (p4Q2PZ37BHA_wilson b bp μ hi RootE Fan Slot p4Q2PZ37BGO_chart).1
  rw [integral_finset_sum _ (fun l _ => p4Q2PZ37BHC_mean μ (Fan l))] at z
  have u := z.trans (Finset.sum_le_sum (fun l _ =>
    p4Q2PZ37BHC_local b hb μ hi (Fan l) (symm _)))
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    show Fintype.card Ix = 6 by decide] at u
  push_cast at u
  exact ⟨u,(p4Q2PZ37BHA_Q b bp μ hi i k).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left u _) (by norm_num))⟩

theorem p4Q2PZ37BHC_drop (b : ℝ) (hb : 0 ≤ b) (D : Finset IE)
    (T : Cfg → Cfg) (U : Cfg) :
    -(b*JumpB D T U) ≤ b*SumY (Inc D) U ∧
    -(b*JumpB D T U) ≤ 2*b*(Inc D).card := by
  have h : 0 ≤ SumY (Inc D) (T U) := Finset.sum_nonneg fun p _ =>
    sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _))
  have t : SumY (Inc D) U ≤ ∑ _p ∈ Inc D, (2 : ℝ) := by
    exact Finset.sum_le_sum fun p _ => by linarith [(abs_le.mp (p4Q2PZ37AWJ_char_abs (IH U p))).1]
  rw [Finset.sum_const,nsmul_eq_mul] at t
  constructor <;> linarith [mul_nonneg hb h,mul_le_mul_of_nonneg_left t hb]

theorem p4Q2PZ37BHC_gap (a b : ℝ) (_ha : 0 < a) (hb : 1 ≤ b) (N : ℕ)
    (hN : N ≤ 27) :
    max (Real.log 27) (2*b*72) - Real.log a ≤ 144*b - Real.log a ∧
    (N : ℝ) ≤ Real.exp (Real.log 27) := by
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 27)]
  exact ⟨by have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 27); rw [max_eq_right (by linarith : Real.log 27 ≤ 2*b*72)]; linarith,by exact_mod_cast hN⟩

theorem p4Q2PZ37BHC_path (b : ℝ) (hb : 1 ≤ b) (i k : Ix) (ne : i ≠ k) :
    (StepsU i k).card ≤ 27 ∧ ∀ (T : Cfg → Cfg) (U : Cfg), |b*JumpB (DomV i k) T U| ≤ 144*b := by
  have bp : 0 ≤ b := by linarith
  have sub : DomV i k ⊆ FullT := Finset.image_mono Arm (Finset.subset_univ _)
  have s : Inc (DomV i k) ⊆ Inc FullT := by
    intro p hp
    obtain ⟨e,he,j,hj⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
    exact (p4Q2PZ37AYE_incident_mem _ _).mpr ⟨e,sub he,j,hj⟩
  constructor
  · rw [(p4Q2PZ37BGU_pairs i k ne).2.2.2.2.2.2.2]
    split <;> decide
  intro T U
  have c := Finset.card_le_card s
  rw [(p4Q2PZ37BGT_geometry U U b).1.2.1] at c
  have d : ((Inc (DomV i k)).card : ℝ) ≤ 72 := by exact_mod_cast c
  have h := (p4Q2PZ37BHC_drop b bp (DomV i k) T U).2
  have g := (p4Q2PZ37BHC_drop b bp (DomV i k) (fun _ => U) (T U)).2
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left d bp],
    by linarith [mul_le_mul_of_nonneg_left d bp]⟩

theorem p4Q2PZ37BHC_row (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (hb : 1 ≤ β)
    (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX)
    (c : GridX → ℕ) (inj : Function.Injective c) (p : ℕ → KeysX) (w : ℕ → Obs)
    (R : GridX → ℝ) (a m C A : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (haA : a ≤ A) (hm : 0 < m)
    (mix : ∀ l ∈ s, DecayX l i m a ≤ a → |F l| ≤ C * Real.exp (-((2*m)*a)*DistX l i))
    (far : ∀ l ∈ s, DecayX l i m a ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (near : ∀ l ∈ s, a < DecayX l i m a →
      (∀ k ∈ FiberB s b l, F k = TermB μ p w (c k) + R k) ∧
      ∃ (L : KeysX → ℝ) (H E S : ℝ), 0 ≤ H ∧ (∀ q, 0 ≤ L q) ∧ (∑ q, L q) + H ≤ C ∧
        ((FiberB s b l).card : ℝ) ≤ Real.exp S ∧ S - Real.log a ≤ E ∧
        (∀ k ∈ FiberB s b l, |R k| ≤ Real.exp (-E)*(H*DecayX l i m a)) ∧
        ∀ q : KeysX, q.1 ≠ q.2 →
          let f := GroupX (IndexB s b l c) p w q
          Local FullT f ∧ ∃ J : ℝ, 0 ≤ J ∧
            J^2*VolB μ β ≤ (L q*DecayX l i m a)^2 ∧
            (∀ z ∈ StepsU q.1 q.2, ∃ r : ℝ, (∀ U, |Residual β f (LinkU q.1 q.2 z) U| ≤ r) ∧
              4*CostQ β μ f (LinkU q.1 q.2 z) + 4*r^2 ≤ (Real.exp (-(144*β - Real.log a))*J)^2) ∧
            ∀ U, |f U| * (144*β) ≤ Real.exp (-(144*β - Real.log a))*J) :
    RowX s i F b a m ≤ a*C*(A+2/(m/2))^3 := by
  apply p4Q2PZ37BHB_row β μ hi (by linarith) s i F b c inj p w R a m C A ha hC haA hm mix far
  intro l hl hn
  obtain ⟨rep,L,H,E,S,hH,hL,bd,ct,gap,res,weights⟩ := near l hl hn
  refine ⟨rep,L,H,E,S,hH,hL,bd,ct,gap,res,?_⟩
  intro q ne
  obtain ⟨loc,J,hJ,vol,steps,amp⟩ := weights q ne
  have path := p4Q2PZ37BHC_path β hb q.1 q.2 ne
  have g := p4Q2PZ37BHC_gap a β ha hb _ path.1
  refine ⟨loc,J,144*β-Real.log a,Real.log 27,2*β*72,hJ,by linarith,vol,g.2,g.1,steps,?_⟩
  intro T _ _ U
  exact ⟨fun _ => by linarith [(abs_le.mp (path.2 T U)).1],
    (mul_le_mul_of_nonneg_left (path.2 T U) (abs_nonneg _)).trans (amp (T U))⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_wall
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_core
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_cards
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_symmetry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_Q
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHC_row
