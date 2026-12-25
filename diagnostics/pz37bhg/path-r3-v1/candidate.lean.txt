import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonProjectionGainSignedBlocksV5_PZ37BHF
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
local instance bhgProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHG_dual (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) (f : Cfg → ℝ)
    (cf : Continuous f) (hf : ∀ U, 0 ≤ f U) (t : ℝ) :
    let r := RatioX β D T
    2*t*(∫ U, f U ∂μ) ≤ Mom μ (CE r T f) + t^2*(1 + Mom μ r) := by
  intro r
  let c := CE r T f
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  have cc : Continuous c := (cr.mul (cf.add (cf.comp ht.1))).div
    (continuous_const.add cr) (fun U => (add_pos zero_lt_one (pr U)).ne')
  have pair := p4Q2PZ37BHE_pair r T inv pr (p4Q2PZ37BHE_ratio β D T inv) f
  have eg : (fun U => f U - 1*c U) = DE r T f := funext fun U => by
    rw [one_mul]
    exact (pair U).2.2.1
  have quad := p4Q2PZ37BHD_quad μ f c cf cc 1
  rw [eg] at quad
  have gain : Mom μ f = Mom μ (DE r T f) + Mom μ c :=
    (p4Q2PZ37BHF_gain β μ hi D T ht inv f cf).1
  have cross : (∫ U, f U*c U ∂μ) = Mom μ c := by linarith only [quad,gain]
  have ratio : (∫ U, r (T U) ∂μ) = Mom μ r := by
    have h := p4Q2PZ37BHE_change β μ hi D T ht inv (fun U => r (T U)) (cr.comp ht.1).measurable
    have e : (fun U => r (T (T U)) * r U) = fun U => (r U)^2 := funext fun U => by
      rw [inv U,sq]
    exact h.symm.trans (congrArg (fun z : Cfg → ℝ => ∫ U, z U ∂μ) e)
  have it := p4Q2PZ37BHD_int μ (fun U => r (T U)) (cr.comp ht.1)
  have ic := p4Q2PZ37BHD_int μ (fun U => f U*c U) (cf.mul cc)
  have ia : Integrable (fun U => 1+r (T U)) μ := (integrable_const (1 : ℝ)).add it
  have h : (∫ U, 2*t*f U ∂μ) ≤ ∫ U, f U*c U + t^2*(1+r (T U)) ∂μ := by
    refine integral_mono ((p4Q2PZ37BHD_int μ f cf).const_mul _) (ic.add (ia.const_mul _)) ?_
    intro U
    change 2*t*f U ≤ f U*c U + t^2*(1+r (T U))
    have b : 0 < 1+r (T U) := add_pos zero_lt_one (pr _)
    have e : c U * (1+r (T U)) = f U + f (T U) := by
      have rr : r (T U) = (r U)⁻¹ := p4Q2PZ37BHE_ratio β D T inv U
      rw [rr]
      change r U*(f U+f (T U))/(1+r U)*(1+(r U)⁻¹) = _
      have hp : 0 < r U := pr U
      field_simp
      ring
    apply le_of_mul_le_mul_right _ b
    linarith only [congrArg (fun z : ℝ => f U*z) e, mul_nonneg (hf U) (hf (T U)),
      sq_nonneg (f U-t*(1+r (T U)))]
  rw [integral_const_mul,integral_add ic (ia.const_mul _),integral_const_mul,
    integral_add (integrable_const (1 : ℝ)) it,integral_const,probReal_univ,one_smul,cross,ratio] at h
  exact h

theorem p4Q2PZ37BHG_mean (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (p : IP) :
    Real.exp (-(12*|β|)) - 2*Real.exp (-β*((Inc D).card : ℝ)) ≤
      ∫ U, BareE β D p U ∂μ := by
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  have cz := (p4Q2PZ37BHD_Z β D).1
  have iz := p4Q2PZ37BHD_int μ (ZD β D) cz
  have cg : Continuous (BareE β D p) := cp.mul (continuous_const.sub cz)
  have h : (∫ U, WE p U - 2 * ZD β D U ∂μ) ≤ ∫ U, BareE β D p U ∂μ := by
    refine integral_mono ((p4Q2PZ37BHD_int μ (WE p) cp).sub (iz.const_mul 2))
      (p4Q2PZ37BHD_int μ _ cg) ?_
    intro U
    change WE p U - 2 * ZD β D U ≤ WE p U * (1 - ZD β D U)
    have w : WE p U ≤ 2 := by
      change 1 - chi (IH U p) ≤ 2
      linarith only [(abs_le.mp (p4Q2PZ37AWJ_char_abs (IH U p))).1]
    linarith only [mul_le_mul_of_nonneg_right w ((p4Q2PZ37BHD_Z β D).2.1 U).le]
  rw [integral_sub (p4Q2PZ37BHD_int μ _ cp) (iz.const_mul 2),integral_const_mul] at h
  exact (sub_le_sub (p4Q2PZ37BGW_wilson β μ hi p).1
    (mul_le_mul_of_nonneg_left (p4Q2PZ37BHDP_dlr β μ hi D) (by norm_num))).trans h

theorem p4Q2PZ37BHG_floor (β : ℝ) (hb : 0 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) (p : IP) :
    let r := RatioX β D T
    let g := BareE β D p
    let N := ((Inc D).card : ℝ)
    let L := max 0 (Real.exp (-(12*|β|)) - 2*Real.exp (-β*N))
    L^2/(1+Real.exp (2*β*N)) ≤ Mom μ (CE r T g) ∧
    (∫ U, g U ∂μ)^2/(1+Mom μ r) ≤ Mom μ (CE r T g) := by
  intro r g N L
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  have cg : Continuous g := cp.mul (continuous_const.sub (p4Q2PZ37BHD_Z β D).1)
  have hg (U : Cfg) : 0 ≤ g U :=
    mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _)))
      (sub_nonneg.mpr ((p4Q2PZ37BHD_mass β hb D μ).2 U))
  let x := ∫ U, g U ∂μ
  let y := 1+Mom μ r
  have hy : 0 < y := add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg fun _ => sq_nonneg _)
  have h : 2*(x/y)*x ≤ Mom μ (CE r T g) + (x/y)^2*y :=
    p4Q2PZ37BHG_dual β μ hi D T ht inv g cg hg (x/y)
  have b : x^2/y ≤ Mom μ (CE r T g) := by
    have eq : x^2/y = 2*(x/y)*x - (x/y)^2*y := by field_simp; ring
    rw [eq]
    exact sub_le_iff_le_add.mpr h
  have low : L ≤ x := max_le (integral_nonneg hg) (p4Q2PZ37BHG_mean β μ hi D p)
  have up : y ≤ 1 + Real.exp (2*β*N) := add_le_add le_rfl
    (p4Q2PZ37BHD_second β μ hi D T ht (2*β*N) (fun U => (p4Q2PZ37BHC_drop β hb D T U).2)).2.2
  have hl : L^2 ≤ x^2 := pow_le_pow_left₀ (show 0 ≤ L from le_max_left _ _) low 2
  have hd : x^2/(1+Real.exp (2*β*N)) ≤ x^2/y :=
    div_le_div_of_nonneg_left (sq_nonneg x) hy up
  exact ⟨(div_le_div_of_nonneg_right hl (hy.le.trans up)).trans (hd.trans b),b⟩

theorem p4Q2PZ37BHG_edge (v : Ix → G) (i k : Ix) :
    DeltaE v i k = Proj v (v i) - Proj v (v k) := by
  by_cases h : i = k
  · subst k
    simp
  rw [(p4Q2PZ37BGL_projection v i k h).1]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem p4Q2PZ37BHG_triangle (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (i j k : Ix) (f : Cfg → ℝ) (cf : Continuous f) :
    PhiE μ i j f + PhiE μ j k f = PhiE μ i k f := by
  change (∫ U, f U*DD i j U ∂μ) + (∫ U, f U*DD j k U ∂μ) = _
  rw [← integral_add (p4Q2PZ37BHD_int μ (fun U => f U*DD i j U) (cf.mul (p4Q2PZ37BGW_cont i j).2))
    (p4Q2PZ37BHD_int μ (fun U => f U*DD j k U) (cf.mul (p4Q2PZ37BGW_cont j k).2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  let v := Six U Fan Slot
  change f U*DeltaE v i j + f U*DeltaE v j k = f U*DeltaE v i k
  rw [p4Q2PZ37BHG_edge,p4Q2PZ37BHG_edge,p4Q2PZ37BHG_edge]
  ring

theorem p4Q2PZ37BHG_block (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (i j k : Ix) (p : IP) (v w z : ℝ) :
    let X := fun a b : Ix => PhiE μ a b (WE p)
    v*X i j + w*X j k - z*X i k = (v-z)*X i j + (w-z)*X j k ∧
      X i j + X j k - X i k = 0 := by
  intro X
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  have h : X i j + X j k = X i k := p4Q2PZ37BHG_triangle μ i j k _ cp
  rw [← h]
  constructor <;> ring

theorem p4Q2PZ37BHG_paths (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (p : IP)
    (i j k : Ix) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (T : Ix → Ix → Cfg → Cfg)
    (ht : ∀ a b, GoodV (DomV a b) (T a b))
    (inv : ∀ a b, Function.Involutive (T a b))
    (anti : ∀ a b U, DD a b (T a b U) = -DD a b U) :
    let X := fun a b : Ix => PhiE μ a b (DE (RatioX β (DomV a b) (T a b)) (T a b)
      (BareE β (DomV a b) p))
    let E := fun a b : Ix => 12*Real.exp (-β*(if a.2 = b.2 then 56 else 72))
    |X i j + X j k - X i k| ≤ E i j + E j k + E i k := by
  intro X E
  let W := fun a b : Ix => PhiE μ a b (WE p)
  let Y := fun a b : Ix => PhiE μ a b (fun U => WE p U * ZD β (DomV a b) U)
  have h (a b : Ix) (ne : a ≠ b) : W a b - Y a b = X a b ∧ |Y a b| ≤ E a b := by
    have t := p4Q2PZ37BHE_transfer β μ hi a b ne (T a b) (ht a b) (inv a b) (anti a b) p
    exact ⟨t.1,t.2.2⟩
  have zero : W i j + W j k - W i k = 0 := (p4Q2PZ37BHG_block μ i j k p 1 1 1).2
  have eq : X i j + X j k - X i k = -(Y i j + Y j k) + Y i k := by
    linarith only [zero,(h i j ij).1,(h j k jk).1,(h i k ik).1]
  rw [eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h i k ik).2)
  rw [abs_neg]
  exact (abs_add_le _ _).trans (add_le_add (h i j ij).2 (h j k jk).2)

theorem p4Q2PZ37BHG_slope (a β : ℕ → ℝ) (l : ℝ)
    (ha : ∀ n, 0 < a n) (lim : Tendsto a atTop (𝓝 0))
    (hl : 1/56 < l) (ratio : Tendsto (fun n => β n / (-Real.log (a n))) atTop (𝓝 l)) :
    ∃ κ : ℝ, 1/56 < κ ∧ (∀ᶠ n in atTop, κ*(-Real.log (a n)) ≤ β n) ∧
      ∀ᶠ n in atTop, (Real.log 18 - Real.log (a n) ≤ β n*56) ∧
        (Real.log 27 - Real.log (a n) ≤ β n*72) := by
  obtain ⟨κ,hk,h⟩ := exists_between hl
  have sl : ∀ᶠ n in atTop, κ*(-Real.log (a n)) ≤ β n := by
    filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      ratio.eventually (lt_mem_nhds h)] with n hn rn
    exact (le_div_iff₀ (neg_pos.mpr (Real.log_neg (ha n) hn))).mp (le_of_lt rn)
  exact ⟨κ,hk,sl,p4Q2PZ37BHE_steps a β κ ha lim sl hk⟩

theorem p4Q2PZ37BHG_far (x c m a d t r rate0 : ℝ)
    (hc : 0 ≤ c) (hm : 0 ≤ m) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (sep : d ≤ 3*t) (rate : 6*m*a ≤ rate0)
    (mix : |x| ≤ c*Real.exp (-(rate0*t-r))) :
    |x| ≤ c*Real.exp r * Real.exp (-((2*m)*a)*d) := by
  rw [mul_assoc,← Real.exp_add]
  refine mix.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc)
  linarith only [mul_le_mul_of_nonneg_left sep (mul_nonneg hm ha),mul_le_mul_of_nonneg_right rate ht]

theorem p4Q2PZ37BHG_uniform (a β : ℕ → ℝ) (μ : ℕ → Measure Cfg)
    [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (ha : ∀ n, 0 < a n) (lim : Tendsto a atTop (𝓝 0))
    (κ : ℝ) (hk : 1/56 < κ) (slope : ∀ᶠ n in atTop, κ*(-Real.log (a n)) ≤ β n) :
    ∃ T : Ix → Ix → Cfg → Cfg,
      (∀ i j, GoodV (DomV i j) (T i j)) ∧ (∀ i j, Function.Involutive (T i j)) ∧
      (∀ i j U, DD i j (T i j U) = -DD i j U) ∧
      ∀ᶠ n in atTop, ∀ (p : IP) (i j k : Ix), i ≠ j → j ≠ k → i ≠ k →
        let X := fun u v : Ix => PhiE (μ n) u v (DE (RatioX (β n) (DomV u v) (T u v)) (T u v)
          (BareE (β n) (DomV u v) p))
        |X i j + X j k - X i k| ≤ a n := by
  choose T ht inv anti using p4Q2PZ37BHE_exchange
  refine ⟨T,ht,inv,anti,?_⟩
  have h (N : ℝ) (hn : 56 ≤ N) : ∀ᶠ n in atTop, 36*Real.exp (-(β n)*N) ≤ a n := by
    have u := p4Q2PZ37BHE_exponent a β 36 N κ 1 (by norm_num) (by linarith) ha lim slope
      (by nlinarith [mul_nonneg (show 0 ≤ κ by linarith) (sub_nonneg.mpr hn)])
    simpa only [Real.rpow_one] using u
  filter_upwards [h 56 le_rfl,h 72 (by norm_num)] with n h₁ h₂
  intro p i j k ij jk ik X
  have cap (u v : Ix) :
      12*Real.exp (-(β n)*(if u.2 = v.2 then 56 else 72)) ≤ a n/3 := by
    split
    · linarith only [h₁]
    · linarith only [h₂]
  exact (p4Q2PZ37BHG_paths (β n) (μ n) (hi n) p i j k ij jk ik T ht inv anti).trans
    ((add_le_add (add_le_add (cap i j) (cap j k)) (cap i k)).trans_eq (by ring))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_edge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_triangle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_paths
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_slope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_far
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHG_uniform
