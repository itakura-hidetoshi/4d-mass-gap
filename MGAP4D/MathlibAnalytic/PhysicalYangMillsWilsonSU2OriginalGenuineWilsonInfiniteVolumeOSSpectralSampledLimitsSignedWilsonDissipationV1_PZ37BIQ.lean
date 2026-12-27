import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralStrongStoppedWordsWilsonEndpointV1_PZ37BIP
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
local instance biqProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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



section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
  (idem : ∀ i z, P i (P i z) = P i z)
include sym idem

theorem p4Q2PZ37BIQ_directions (x : ℕ → H)
    (orth : ∀ n y, (∀ i, P i y = y) → ⟪y,x n⟫_ℝ = 0)
    (nz : ∀ n, x n ≠ 0)
    (small : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ i, ‖x n-P i (x n)‖ < ε*‖x n‖) :
    ¬ IsCompact (closure (Set.range (fun n => ‖x n‖⁻¹ • x n))) := by
  let u := fun n => ‖x n‖⁻¹ • x n
  have unit (n : ℕ) : ‖u n‖ = 1 := by
    have pos := norm_pos_iff.mpr (nz n)
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ pos.ne']
  have avoid : ∀ z ∈ closure (Set.range u), ¬ ∀ i, P i z = z := by
    intro z hz fix
    have un : closure (Set.range u) ⊆ {w : H | ‖w‖ = 1} :=
      closure_minimal (by rintro _ ⟨n,rfl⟩; exact unit n) (isClosed_eq continuous_norm continuous_const)
    have per : closure (Set.range u) ⊆ {w : H | ⟪z,w⟫_ℝ = 0} := by
      refine closure_minimal ?_ (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      rintro _ ⟨n,rfl⟩
      change ⟪z,‖x n‖⁻¹ • x n⟫_ℝ = 0
      rw [real_inner_smul_right,orth n z fix,mul_zero]
    have e : ⟪z,z⟫_ℝ = 0 := per hz
    rw [real_inner_self_eq_norm_sq,show ‖z‖ = 1 from un hz] at e
    norm_num at e
  intro ck
  obtain ⟨_,ε,he,d⟩ := p4Q2PZ37BII_detect P sym idem _ ck avoid
  obtain ⟨n,h⟩ := small ε he
  obtain ⟨i,_,hi⟩ := d (u n) (subset_closure (Set.mem_range_self n))
  have pos := norm_pos_iff.mpr (nz n)
  change ε ≤ ‖‖x n‖⁻¹ • x n-P i (‖x n‖⁻¹ • x n)‖ at hi
  rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_eq_div] at hi
  exact (h i).not_ge ((le_div_iff₀ pos).mp hi)

end

theorem p4Q2PZ37BIQ_net {ι : Type} (g : ι → Obs) (B : ℝ)
    (bd : ∀ n U, |g n U| ≤ B)
    (sample : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Cfg, ∀ V, ∃ U ∈ S,
      ∀ n, |g n U-g n V| < ε) (ε : ℝ) (he : 0 < ε) :
    ∃ K : Finset Obs, ∀ n, ∃ h ∈ K, ‖g n-h‖ < ε := by
  classical
  obtain ⟨S,hs⟩ := sample (ε/5) (by positivity)
  obtain ⟨t,ft,cover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_Icc (a := -B) (b := B)).totallyBounded (ε/5) (by positivity)
  letI := ft.fintype
  have grid (n : ι) (u : ↥S) : ∃ a : ↥t, |g n u.val-a.val| < ε/5 := by
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (cover (abs_le.mp (bd n u.val)))
    obtain ⟨mem,d⟩ := Set.mem_iUnion.mp ha
    exact ⟨⟨a,mem⟩,by simpa only [Metric.mem_ball,Real.dist_eq] using d⟩
  choose code hc using grid
  let pick : Set.range code → ι := fun z => Classical.choose z.property
  letI : Fintype (Set.range code) := Fintype.ofFinite _
  refine ⟨Finset.univ.image (fun z => g (pick z)),fun n => ?_⟩
  let z : Set.range code := ⟨code n,n,rfl⟩
  let m := pick z
  have eq : code m = code n := Classical.choose_spec z.property
  refine ⟨g m,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,?_⟩
  refine lt_of_le_of_lt ?_ (show 4*ε/5 < ε by linarith)
  apply (ContinuousMap.norm_le _ (by positivity : 0 ≤ 4*ε/5)).mpr
  intro V
  obtain ⟨U,mem,h⟩ := hs V
  let u : ↥S := ⟨U,mem⟩
  have a := hc n u
  have b := hc m u
  rw [eq] at b
  change |g n U-(code n u).val| < ε/5 at a
  change |g m U-(code n u).val| < ε/5 at b
  rw [ContinuousMap.sub_apply,Real.norm_eq_abs]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_lt.mp a).1,(abs_lt.mp a).2,(abs_lt.mp b).1,
    (abs_lt.mp b).2,(abs_lt.mp (h n)).1,(abs_lt.mp (h n)).2,
    (abs_lt.mp (h m)).1,(abs_lt.mp (h m)).2]

theorem p4Q2PZ37BIQ_limit (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (g : ℕ → Obs) (B : ℝ) (bd : ∀ n U, |g n U| ≤ B)
    (sample : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Cfg, ∀ V, ∃ U ∈ S,
      ∀ n, |g n U-g n V| < ε)
    (x : Lp ℝ 2 μ) (lim : Tendsto (fun n => I2[μ] (g n)) atTop (𝓝 x)) :
    ∃ h : Cfg → ℝ, Continuous h ∧ ⇑x =ᵐ[μ] h := by
  have c : IsCompact (closure (Set.range g)) := by
    apply p4Q2PZ37BIG_compact g
    intro ε he
    obtain ⟨K,h⟩ := p4Q2PZ37BIQ_net g B bd sample ε he
    refine ⟨K,K.finite_toSet.isCompact,fun n => ?_⟩
    obtain ⟨v,hv,d⟩ := h n
    exact ⟨v,hv,by rw [dist_eq_norm]; exact d⟩
  have mem : x ∈ (I2[μ]) '' closure (Set.range g) :=
    (c.image (I2[μ]).continuous).isClosed.mem_of_tendsto lim
      (Eventually.of_forall fun n => ⟨g n,subset_closure (Set.mem_range_self n),rfl⟩)
  obtain ⟨v,_,rfl⟩ := mem
  exact ⟨v,v.continuous,ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) v⟩

theorem p4Q2PZ37BIQ_kernel (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (good : ∀ i, GoodV (D i) (T i)) (inv : ∀ i, Function.Involutive (T i))
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (cover : ∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2))
    (sample : ∀ (F : Finset IE) (f : Obs), Local F f →
      ∀ ε : ℝ, 0 < ε → ∃ S : Finset Cfg, ∀ V, ∃ U ∈ S, ∀ L : List ℕ,
        let g := L.foldr (fun i y => ProjE b (D i) (T i) y) (⇑f)
        |g U-g V| < ε)
    (x : Lp ℝ 2 μ) (fix : ∀ i, ∀ᵐ U ∂μ, x (T i U) = x U)
    (q : condExpL2 ℝ ℝ m.property x = 0) : x = 0 := by
  refine p4Q2PZ37BIP_kernel b μ hi m space D T good inv A ha act cover ?_ x fix q
  intro P rep F f loc y L _ lim
  let W := fun R : List ℕ => R.foldr (fun i h => ProjE b (D i) (T i) h) (⇑f)
  have word (R : List ℕ) : ∃ g : Obs, (⇑g = W R) ∧
      I2[μ] g = R.foldr (fun i h => P i h) (I2[μ] f) := by
    induction R with
    | nil => exact ⟨f,rfl,rfl⟩
    | cons i R ih =>
      obtain ⟨g,eg,eq⟩ := ih
      let h : Obs := ⟨_,p4Q2PZ37BIE_cont b _ _ (good i) g g.continuous⟩
      refine ⟨h,?_,?_⟩
      · change ProjE b (D i) (T i) (⇑g) = ProjE b (D i) (T i) (W R)
        rw [eg]
      rw [List.foldr_cons,← eq]
      exact (p4Q2PZ37BIJ_step b μ hi _ _ (good i) (inv i) _ (rep i) g h (fun _ => rfl)).symm
  choose g eg eq using word
  refine p4Q2PZ37BIQ_limit μ (fun n => g (L n)) ‖f‖ ?_ ?_ y ?_
  · intro n U
    rw [eg]
    exact p4Q2PZ37BIM_bound b D T good f ‖f‖ (fun V => by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm V) (L n) U
  · intro ε he
    obtain ⟨S,hS⟩ := sample F f loc ε he
    refine ⟨S,fun V => ?_⟩
    obtain ⟨U,hu,h⟩ := hS V
    refine ⟨U,hu,fun n => ?_⟩
    rw [eg]
    exact h (L n)
  simp only [eq]
  exact lim

theorem p4Q2PZ37BIQ_transport (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (good : ∀ i, GoodV (D i) (T i)) (inv : ∀ i, Function.Involutive (T i))
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (cover : ∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2))
    (cost : ∀ (F : Finset IE) (f : Obs), Local F f → ∃ d : Cfg → Cfg → ℝ,
      (∀ i U V, let r := RatioX b (D i) (T i)
        max (r V-r U) 0*d U (T i V) + max (r U-r V) 0*d (T i U) V +
        (min (r U) (r V)+r U*r V)*d (T i U) (T i V) ≤ (max (r U) (r V)+r U*r V)*d U V) ∧
      (∀ U V, |f U-f V| ≤ d U V) ∧
      ∀ U ε, 0 < ε → ∃ O : Set Cfg, IsOpen O ∧ U ∈ O ∧ ∀ V ∈ O, d U V < ε)
    (x : Lp ℝ 2 μ) (fix : ∀ i, ∀ᵐ U ∂μ, x (T i U) = x U)
    (q : condExpL2 ℝ ℝ m.property x = 0) : x = 0 := by
  refine p4Q2PZ37BIQ_kernel b μ hi m space D T good inv A ha act cover ?_ x fix q
  intro F f loc
  obtain ⟨d,c,h,s⟩ := cost F f loc
  exact p4Q2PZ37BIL_uniform b D T good d c f h s

theorem p4Q2PZ37BIQ_phase (n : ℕ) (hn : 0 < n) :
    ∃ (u : G) (z : ℂ), z^n = -1 ∧ z*star z = 1 ∧
      ∀ (g : G) (j : Fin 2), (u*g).val 0 j = z*g.val 0 j := by
  let t := Real.pi / (n : ℝ)
  let z := Complex.exp ((t:ℂ)*Complex.I)
  have ez : z^n = -1 := by
    unfold z
    rw [← Complex.exp_nat_mul]
    have e : (n:ℂ)*((t:ℂ)*Complex.I) = (Real.pi:ℂ)*Complex.I := by
      unfold t
      push_cast
      field_simp
    rw [e,Complex.exp_pi_mul_I]
  have hz : z * star z = 1 := by
    unfold z
    rw [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      ← Complex.exp_add,mul_neg,add_neg_cancel,Complex.exp_zero]
  have hz' : star z*z = 1 := (mul_comm _ _).trans hz
  change z * (starRingEnd ℂ) z = 1 at hz
  change (starRingEnd ℂ) z * z = 1 at hz'
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![z,0;0,star z]
  have hx : X ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · apply Matrix.mem_unitaryGroup_iff'.mpr
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,hz,hz']
    · simp [X,Matrix.det_fin_two,hz]
  refine ⟨⟨X,hx⟩,z,ez,hz,fun g j => ?_⟩
  change (X*g.val) 0 j = _
  simp [X,Matrix.mul_apply,Fin.sum_univ_two]

theorem p4Q2PZ37BIQ_haar (a n : ℕ) (hn : 0 < n) (j k : Fin 2)
    (c : Continuous (fun g : G => (g.val 0 j)^(a+n) * star ((g.val 0 k)^a))) :
    (∫ g : G, (g.val 0 j)^(a+n) * star ((g.val 0 k)^a) ∂DH) = 0 := by
  obtain ⟨u,z,ez,hz,act⟩ := p4Q2PZ37BIQ_phase n hn
  let F := fun g : G => (g.val 0 j)^(a+n) * star ((g.val 0 k)^a)
  have neg (g : G) : F (u*g) = -F g := by
    have one : z^a * star (z^a) = 1 := by rw [star_pow,← mul_pow,hz,one_pow]
    unfold F
    rw [act,act,mul_pow,mul_pow,star_mul,pow_add z,ez]
    linear_combination -((g.val 0 j)^(a+n) * star ((g.val 0 k)^a)) * one
  have mp : MeasurePreserving (fun y => u*y) DH DH := by
    simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G u 1
  have e := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable c.stronglyMeasurable
  rw [mp.map_eq] at e
  change (∫ g, F g ∂DH) = ∫ g, F (u*g) ∂DH at e
  simp_rw [neg] at e
  rw [integral_neg] at e
  change (∫ g, F g ∂DH) = 0
  linear_combination (1/2 : ℂ) * e

theorem p4Q2PZ37BIQ_lower (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T)
    (h : Cfg → ℝ) (ch : Continuous h) :
    let r := RatioX b D T
    (∫ U, min 1 (r U)*(h U-h (T U))^2 ∂μ) ≤
      2*(∫ U, r U/(1+r U)*(h U-h (T U))^2 ∂μ) := by
  intro r
  obtain ⟨cr,pos⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  have cd : Continuous (fun U => (h U-h (T U))^2) := (ch.sub (ch.comp ht.1)).pow 2
  have a : Integrable (fun U => min 1 (r U)*(h U-h (T U))^2) μ :=
    ((continuous_const.min cr).mul cd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have d : Integrable (fun U => r U/(1+r U)*(h U-h (T U))^2) μ :=
    ((cr.div (continuous_const.add cr) (fun U => (add_pos zero_lt_one (pos U)).ne')).mul cd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  refine integral_mono a (d.const_mul 2) fun U => ?_
  change min 1 (r U)*(h U-h (T U))^2 ≤ 2*(r U/(1+r U)*(h U-h (T U))^2)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hr : 0 < r U := pos U
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 1+r U)]
  rcases le_total 1 (r U) with ha|ha
  · rw [min_eq_left ha]; linarith
  rw [min_eq_right ha]
  nlinarith

theorem p4Q2PZ37BIQ_chain (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (h : ℕ → Cfg → ℝ) (d : ℕ → ℝ) (k : ℕ)
    (moves : ∀ j < k, ∃ (D E : Finset IE) (T R : Cfg → Cfg),
      GoodV D T ∧ Function.Involutive T ∧ GoodV E R ∧ Function.Involutive R ∧
      Continuous (h j) ∧ h (j+1) = ProjE b E R (ProjE b D T (h j)) ∧
      4*d j*Mom μ (h j) ≤ ∫ U, min 1 (RatioX b D T U)*(h j U-h j (T U))^2 ∂μ) :
    Mom μ (h k) ≤ Real.exp (-(∑ j ∈ Finset.range k, d j))*Mom μ (h 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun j hj => moves j (Nat.lt_succ_of_lt hj))
    obtain ⟨D,E,T,R,ht,it,hr,ir,ch,eq,loss⟩ := moves k (Nat.lt_succ_self _)
    have l := p4Q2PZ37BIQ_lower b μ D T ht (h k) ch
    have bal := p4Q2PZ37BIP_balance b μ hi D T ht it (h k) ch
    have drop := p4Q2PZ37BIO_residual b μ hi D E T R ht it hr ir (h k) ch
    have nn : 0 ≤ Mom μ (h k) := integral_nonneg fun _ => sq_nonneg _
    have est : Mom μ (h (k+1)) ≤ Real.exp (-d k)*Mom μ (h k) := by
      rw [eq]
      let ρ := RatioX b D T
      have bound : 4*d k*Mom μ (h k) ≤ 2*(2*Mom μ (fun U => (ρ U/(1+ρ U))*(h k U-h k (T U)))) :=
        (le_trans loss l).trans (le_of_eq (congrArg (fun x : ℝ => 2*x) (Eq.symm bal)))
      have e : Mom μ (ProjE b E R (ProjE b D T (h k))) +
          Mom μ (fun U => (ρ U/(1+ρ U))*(h k U-h k (T U))) ≤ Mom μ (h k) := drop
      linarith only [e,bound,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-d k)) nn]
    rw [Finset.sum_range_succ,neg_add,Real.exp_add,mul_comm _ (Real.exp (-d k)),mul_assoc]
    exact est.trans (mul_le_mul_of_nonneg_left prev (Real.exp_pos _).le)

theorem p4Q2PZ37BIQ_pair (J : Finset ℕ) (σ : ℕ → ℕ) (t : ℕ → ℝ)
    (stable : ∀ i ∈ J, σ i ∈ J) (rev : Function.Involutive σ) :
    (∑ i ∈ J, t i) = ∑ i ∈ J, (t i+t (σ i))/2 := by
  have e : (∑ i ∈ J, t (σ i)) = ∑ i ∈ J, t i := by
    refine Finset.sum_bij (fun i _ => σ i) stable ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ h => rev.injective h
    exact fun j hj => ⟨σ j,stable j hj,rev j⟩
  rw [← Finset.sum_div,Finset.sum_add_distrib,e]
  ring

theorem p4Q2PZ37BIQ_flux (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (J : Finset ℕ) (k : ℕ) (code : ↥J → Fin k → Fin 6)
    (state : ↥J → ℕ → ℕ) (step : ℕ → ℕ → Fin 6 → ℕ)
    (start : ∀ i j, state i 0 = state j 0)
    (advance : ∀ i (a : Fin k), state i (a.val+1) = step a.val (state i a.val) (code i a))
    (last : ∀ i, state i k = i.val) (t : ℕ → ℝ) (δ : ℝ)
    (σ : ℕ → ℕ)
    (cost : ∀ i ∈ J, ∃ (D : Finset IE) (U : ℕ → Cfg) (h : ℕ → Cfg → ℝ) (d : ℕ → ℝ),
      Mom μ (h 0) ≤ 1 ∧ (∀ j < k, ∃ (D E : Finset IE) (T R : Cfg → Cfg),
      GoodV D T ∧ Function.Involutive T ∧ GoodV E R ∧ Function.Involutive R ∧
      Continuous (h j) ∧ h (j+1) = ProjE b E R (ProjE b D T (h j)) ∧
      4*d j*Mom μ (h j) ≤ ∫ U, min 1 (RatioX b D T U)*(h j U-h j (T U))^2 ∂μ) ∧
      k*Real.log 6+δ ≤ b*(Act (Inc D) (U k)-Act (Inc D) (U 0)) + ∑ j ∈ Finset.range k, d j ∧
      (t i+t (σ i))/2 ≤ Mom μ (h k)*(∏ j ∈ Finset.range k, IW b D (U (j+1))/IW b D (U j))) :
    (J.card : ℝ) ≤ Real.exp (k*Real.log 6) ∧
      ∀ i ∈ J, (t i+t (σ i))/2 ≤ Real.exp (-(k*Real.log 6+δ)) := by
  have inj := p4Q2PZ37BIN_decode J k code state step start advance last
  have count : J.card ≤ 6^k := by simpa using Fintype.card_le_of_injective code inj
  constructor
  · rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 6)]
    exact_mod_cast count
  intro i hi'
  obtain ⟨D,U,h,d,cap,moves,gap,w⟩ := cost i hi'
  rw [p4Q2PZ37BIP_path] at w
  have loss := p4Q2PZ37BIQ_chain b μ hi h d k moves
  have bd := loss.trans (mul_le_of_le_one_right (Real.exp_pos _).le cap)
  refine w.trans ((mul_le_mul_of_nonneg_right bd (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [gap])

theorem p4Q2PZ37BIQ_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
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
          ∀ o ∈ J, ∃ (D : Finset IE) (U : ℕ → Cfg) (h : ℕ → Cfg → ℝ) (d : ℕ → ℝ),
      Mom (μ n) (h 0) ≤ 1 ∧ (∀ j < (k z), ∃ (D E : Finset IE) (T R : Cfg → Cfg),
      GoodV D T ∧ Function.Involutive T ∧ GoodV E R ∧ Function.Involutive R ∧
      Continuous (h j) ∧ h (j+1) = ProjE (β n) E R (ProjE (β n) D T (h j)) ∧
      4*d j*Mom (μ n) (h j) ≤ ∫ U, min 1 (RatioX (β n) D T U)*(h j U-h j (T U))^2 ∂(μ n)) ∧
      (k z)*Real.log 6+δ ≤ (β n)*(Act (Inc D) (U (k z))-Act (Inc D) (U 0)) + ∑ j ∈ Finset.range (k z), d j ∧
      (t o+t (σ o))/2 ≤ Mom (μ n) (h (k z))*(∏ j ∈ Finset.range (k z), IW (β n) D (U (j+1))/IW (β n) D (U j))) ∧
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
  refine ⟨le_rfl,J,fun i => (t i+t (σ i))/2,?_,p4Q2PZ37BIQ_flux (β n) (μ n) (hi n)
    J (k z) code state step start advance last t δ σ each⟩
  exact div.symm.le.trans (flow.trans (p4Q2PZ37BIQ_pair J σ t stable rev).le)

theorem p4Q2PZ37BIQ_logChain (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (h : ℕ → Cfg → ℝ) (d : ℕ → ℝ) (k : ℕ)
    (moves : ∀ j < k, ∃ (D E : Finset IE) (T R : Cfg → Cfg),
      GoodV D T ∧ Function.Involutive T ∧ GoodV E R ∧ Function.Involutive R ∧
      Continuous (h j) ∧ h (j+1) = ProjE b E R (ProjE b D T (h j)) ∧
      2*(1-Real.exp (-d j))*Mom μ (h j) ≤ ∫ U, (RatioX b D T U/(1+RatioX b D T U))*(h j U-h j (T U))^2 ∂μ) :
    Mom μ (h k) ≤ Real.exp (-(∑ j ∈ Finset.range k, d j))*Mom μ (h 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun j hj => moves j (Nat.lt_succ_of_lt hj))
    obtain ⟨D,E,T,R,ht,it,hr,ir,ch,eq,loss⟩ := moves k (Nat.lt_succ_self _)
    have bal := p4Q2PZ37BIP_balance b μ hi D T ht it (h k) ch
    have drop := p4Q2PZ37BIO_residual b μ hi D E T R ht it hr ir (h k) ch
    have est : Mom μ (h (k+1)) ≤ Real.exp (-d k)*Mom μ (h k) := by
      rw [eq]
      let ρ := RatioX b D T
      have bound : 2*(1-Real.exp (-d k))*Mom μ (h k) ≤ 2*Mom μ (fun U => (ρ U/(1+ρ U))*(h k U-h k (T U))) :=
        loss.trans (le_of_eq (Eq.symm bal))
      have e : Mom μ (ProjE b E R (ProjE b D T (h k))) +
          Mom μ (fun U => (ρ U/(1+ρ U))*(h k U-h k (T U))) ≤ Mom μ (h k) := drop
      linarith only [e,bound]
    rw [Finset.sum_range_succ,neg_add,Real.exp_add,mul_comm _ (Real.exp (-d k)),mul_assoc]
    exact est.trans (mul_le_mul_of_nonneg_left prev (Real.exp_pos _).le)

theorem p4Q2PZ37BIQ_signed (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (J : Finset ℕ) (k : ℕ) (code : ↥J → Fin k → Fin 6)
    (state : ↥J → ℕ → ℕ) (step : ℕ → ℕ → Fin 6 → ℕ)
    (start : ∀ i j, state i 0 = state j 0)
    (advance : ∀ i (a : Fin k), state i (a.val+1) = step a.val (state i a.val) (code i a))
    (last : ∀ i, state i k = i.val) (t : ℕ → ℝ) (δ : ℝ)
    (σ : ℕ → ℕ)
    (cost : ∀ i ∈ J, t i + t (σ i) ≤ 0 ∨ ∃ (N : ℕ) (D : Finset IE) (U : ℕ → Cfg) (h : ℕ → Cfg → ℝ) (d : ℕ → ℝ),
      Mom μ (h 0) ≤ 1 ∧ (∀ j < N, ∃ (D E : Finset IE) (T R : Cfg → Cfg),
      GoodV D T ∧ Function.Involutive T ∧ GoodV E R ∧ Function.Involutive R ∧
      Continuous (h j) ∧ h (j+1) = ProjE b E R (ProjE b D T (h j)) ∧
      2*(1-Real.exp (-d j))*Mom μ (h j) ≤ ∫ U, (RatioX b D T U/(1+RatioX b D T U))*(h j U-h j (T U))^2 ∂μ) ∧
      k*Real.log 6+δ ≤ b*(Act (Inc D) (U k)-Act (Inc D) (U 0)) + ∑ j ∈ Finset.range N, d j ∧
      (t i+t (σ i))/2 ≤ Mom μ (h N)*(∏ j ∈ Finset.range k, IW b D (U (j+1))/IW b D (U j))) :
    (J.card : ℝ) ≤ Real.exp (k*Real.log 6) ∧
      ∀ i ∈ J, (t i+t (σ i))/2 ≤ Real.exp (-(k*Real.log 6+δ)) := by
  have inj := p4Q2PZ37BIN_decode J k code state step start advance last
  have count : J.card ≤ 6^k := by simpa using Fintype.card_le_of_injective code inj
  constructor
  · rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 6)]
    exact_mod_cast count
  intro i hi'
  rcases cost i hi' with neg|⟨N,D,U,h,d,cap,moves,gap,w⟩
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg neg (by norm_num)) (Real.exp_pos _).le
  rw [p4Q2PZ37BIP_path] at w
  have loss := p4Q2PZ37BIQ_logChain b μ hi h d N moves
  have bd := loss.trans (mul_le_of_le_one_right (Real.exp_pos _).le cap)
  refine w.trans ((mul_le_mul_of_nonneg_right bd (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [gap])

theorem p4Q2PZ37BIQ_competition (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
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
          ∀ o ∈ J, t o + t (σ o) ≤ 0 ∨ ∃ (N : ℕ) (D : Finset IE) (U : ℕ → Cfg) (h : ℕ → Cfg → ℝ) (d : ℕ → ℝ),
      Mom (μ n) (h 0) ≤ 1 ∧ (∀ j < N, ∃ (D E : Finset IE) (T R : Cfg → Cfg),
      GoodV D T ∧ Function.Involutive T ∧ GoodV E R ∧ Function.Involutive R ∧
      Continuous (h j) ∧ h (j+1) = ProjE (β n) E R (ProjE (β n) D T (h j)) ∧
      2*(1-Real.exp (-d j))*Mom (μ n) (h j) ≤ ∫ U, (RatioX (β n) D T U/(1+RatioX (β n) D T U))*(h j U-h j (T U))^2 ∂(μ n)) ∧
      (k z)*Real.log 6+δ ≤ (β n)*(Act (Inc D) (U (k z))-Act (Inc D) (U 0)) + ∑ j ∈ Finset.range N, d j ∧
      (t o+t (σ o))/2 ≤ Mom (μ n) (h N)*(∏ j ∈ Finset.range (k z), IW (β n) D (U (j+1))/IW (β n) D (U j))) ∧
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
  refine ⟨le_rfl,J,fun i => (t i+t (σ i))/2,?_,p4Q2PZ37BIQ_signed (β n) (μ n) (hi n)
    J (k z) code state step start advance last t δ σ each⟩
  exact div.symm.le.trans (flow.trans (p4Q2PZ37BIQ_pair J σ t stable rev).le)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_directions
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_net
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_phase
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_spatial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_logChain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_signed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIQ_competition
