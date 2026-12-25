import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSupportHodgeWilsonCovarianceGapV5_PZ37BHJ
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
local instance bhkProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHK_full (f : PotJ) :
    SqJ (LapJ Finset.univ f) = 12 * NormJ (GradJ Finset.univ f) := by
  let H := GradJ Finset.univ f
  have d (u : Ix) : DivI H u = 12*f u-2*∑ v : Ix, f v := by
    have n : Fintype.card Ix = 6 := by decide
    change (∑ v : Ix, H u v) - (∑ v : Ix, H v u) = _
    simp only [H,Finset.mem_univ,if_true,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,n,nsmul_eq_mul,Nat.cast_ofNat]
    ring
  have e : CutI H = H := by
    funext u v
    change (DivI H u-DivI H v)/12 = H u v
    rw [d,d]
    simp only [H,Finset.mem_univ,if_true]
    ring
  have k := p4Q2PZ37BHJ_exact H
  rw [e] at k
  change SqJ (DivI H) = 12 * NormJ H
  linarith only [k]

theorem p4Q2PZ37BHK_star (A : EdgesJ) (o : Ix)
    (h : ∀ u v : Ix, (u,v) ∈ A → u = o) (F : FlowI) (hf : OnJ A F) :
    SqJ (DivI F) = NormJ F + DivI F o ^ 2 - F o o ^ 2 := by
  have row (u v : Ix) : F u v = if u = o then F o v else 0 := by
    by_cases e : u = o
    · rw [if_pos e,e]
    · rw [if_neg e]
      exact hf u v (fun k => e (h u v k))
  have col (u : Ix) : (∑ v : Ix, F v u) = F o u := by
    calc
      _ = ∑ v : Ix, if v = o then F o u else 0 := Finset.sum_congr rfl fun v _ => row v u
      _ = _ := by simp
  have point (u : Ix) : DivI F u ^ 2 = F o u ^ 2 +
      (if u = o then DivI F o ^ 2 - F o o ^ 2 else 0) := by
    by_cases e : u = o
    · rw [if_pos e,e]
      ring
    · rw [if_neg e]
      have z : ∑ v : Ix, F u v = 0 :=
        Finset.sum_eq_zero fun v _ => hf u v (fun k => e (h u v k))
      change ((∑ v : Ix, F u v) - (∑ v : Ix, F v u))^2 = _
      rw [z,col]
      ring
  have norm : NormJ F = ∑ v : Ix, F o v ^ 2 := by
    apply Finset.sum_eq_single o
    · intro u _ e
      exact Finset.sum_eq_zero fun v _ => by rw [row u v,if_neg e]; norm_num
    · simp
  change (∑ u : Ix, DivI F u ^ 2) = _
  rw [Finset.sum_congr (rfl : (Finset.univ : Finset Ix) = Finset.univ) (fun u _ => point u),Finset.sum_add_distrib,norm]
  simp [sub_eq_add_neg,add_assoc]

theorem p4Q2PZ37BHK_spokes (A : EdgesJ) (o : Ix)
    (h : ∀ u v : Ix, (u,v) ∈ A → u = o) : GapJ A 1 := by
  intro f
  let H := GradJ A f
  have e := p4Q2PZ37BHK_star A o h H (fun _ _ k => if_neg k)
  have z : H o o = 0 := by simp [H]
  change 1 * NormJ H ≤ SqJ (DivI H)
  rw [e,z,one_mul]
  linarith only [sq_nonneg (DivI H o)]

theorem p4Q2PZ37BHK_mask (A : EdgesJ) (F : FlowI) (hf : OnJ A F)
    (f : PotJ) (eq : LapJ A f = DivI F) :
    NormJ (GradJ A f) ≤ ((∑ u : Ix, ∑ v : Ix,
      if (u,v) ∈ A ∧ u ≠ v then (1:ℝ) else 0)* (3/2)) * SqJ (DivI F) := by
  let H := GradJ A f
  have n : Fintype.card Ix = 6 := by decide
  have cs : (∑ i : Ix, |DivI F i|)^2 ≤ 6*SqJ (DivI F) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ix)
      (fun _ => (1:ℝ)) (fun i => |DivI F i|)
    simpa only [one_mul,one_pow,sq_abs,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul,
      mul_one,Nat.cast_ofNat] using h
  have onH := (p4Q2PZ37BHJ_project A F hf f eq).1
  rw [mul_assoc]
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  by_cases e : (u,v) ∈ A ∧ u ≠ v
  · rw [if_pos e]
    have a := p4Q2PZ37BHJ_threshold A f u v
    rw [eq] at a
    have b := (pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) a 2).trans cs
    rw [mul_pow,sq_abs] at b
    linarith only [b]
  · rw [if_neg e,zero_mul]
    have z : H u v = 0 := by
      by_cases d : u = v
      · simp [H,d]
      · exact onH u v fun k => e ⟨k,d⟩
    change H u v ^ 2 ≤ 0
    rw [z]
    norm_num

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

theorem p4Q2PZ37BHK_raw (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (a b : ℕ → ℝ) :
    let w := fun e => (a e+b e)/2
    RawK μ S p i j a b = BlockI μ S p i j w + ErrK μ S p i j a b := by
  intro w
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have side (x : IP) (u v : Ix) (r : ℝ) :
      SideI μ x u v r = r*WingK μ x u v v-r*WingK μ x u v u := by
    simp only [mul_assoc r,integral_const_mul]
  rw [side]
  unfold w
  ring

theorem p4Q2PZ37BHK_solve (F : FlowI) :
    ∃ f : PotJ, LapJ (MaskK F) f = DivI F ∧
      NormJ (GradJ (MaskK F) f) ≤ 54*SqJ (DivI F) := by
  have h : OnJ (MaskK F) F := by
    intro u v k
    by_contra e
    exact k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  obtain ⟨f,eq,_,b,_⟩ := p4Q2PZ37BHJ_hodge _ F h
  exact ⟨f,eq,b⟩

theorem p4Q2PZ37BHK_flux (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (a b : ℕ → ℝ) :
    let w := fun e => (a e+b e)/2
    let M := MatrixI S p i j w
    ∃ f : IP → PotJ, ∀ q : IP,
      (∀ u : Ix, LapJ (MaskK (M q)) (f q) u = FluxH S p i j w (q,u)) ∧
      NormJ (GradJ (MaskK (M q)) (f q)) ≤ 54 * ∑ u : Ix, FluxH S p i j w (q,u)^2 := by
  intro w M
  choose f eq bd using fun q : IP => p4Q2PZ37BHK_solve (M q)
  refine ⟨f,fun q => ?_⟩
  have d (u : Ix) : DivI (M q) u = FluxH S p i j w (q,u) :=
    p4Q2PZ37BHI_incidence S p i j w q u
  refine ⟨fun u => (congrFun (eq q) u).trans (d u),?_⟩
  have k := bd q
  change NormJ (GradJ (MaskK (M q)) (f q)) ≤ 54 * ∑ u : Ix, DivI (M q) u ^ 2 at k
  simp_rw [d] at k
  exact k

theorem p4Q2PZ37BHK_price (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ) (i j : Ix) :
    ∃ T : Cfg → Cfg, GoodV (DomV i j) T ∧ Function.Involutive T ∧
      (∀ U, DD i j (T U) = -DD i j U) ∧
      ∀ p : IP, |PhiE μ i j (WE p)| ≤ PriceK β μ p i j T := by
  obtain ⟨T,ht,inv,anti⟩ := p4Q2PZ37BHE_exchange i j
  refine ⟨T,ht,inv,anti,fun p => ?_⟩
  change |PhiE μ i j (WE p)| ≤ if i = j then (0:ℝ) else
    12*Real.exp (-β*(if i.2 = j.2 then 56 else 72)) +
      Real.sqrt ((Mom μ (BareE β (DomV i j) p)-GainK β μ p i j T)*(128*(6*RI β+CA/β)))
  by_cases e : i = j
  · rw [if_pos e]
    subst j
    have h := p4Q2PZ37BHG_triangle μ i i i _ (p4Q2PZ37BHI_cont p)
    have z : PhiE μ i i (WE p) = 0 := by linarith only [h]
    rw [z,abs_zero]
  · rw [if_neg e]
    exact (p4Q2PZ37BHI_residual β hb μ hi symm i j e T ht inv anti p).2

theorem p4Q2PZ37BHK_boundary (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (a b : ℕ → ℝ) (o : Ix) :
    let w := fun e => (a e+b e)/2
    let M := MatrixI S p i j w
    ∃ (f : IP → PotJ) (T : Ix → Cfg → Cfg),
      (∀ q u, LapJ (MaskK (M q)) (f q) u = FluxH S p i j w (q,u)) ∧
      (∀ u, GoodV (DomV u o) (T u) ∧ Function.Involutive (T u) ∧ ∀ U, DD u o (T u U) = -DD u o U) ∧
      |RawK μ S p i j a b| ≤ |ErrK μ S p i j a b| +
        ∑ z ∈ NodesI S p i j, |LapJ (MaskK (M z.1)) (f z.1) z.2| *
          PriceK β μ z.1 z.2 o (T z.2) := by
  intro w M
  obtain ⟨f,hf⟩ := p4Q2PZ37BHK_flux S p i j a b
  choose T ht inv hanti hT using fun u => p4Q2PZ37BHK_price β hb μ hi symm u o
  refine ⟨f,T,fun q => (hf q).1,fun u => ⟨ht u,inv u,hanti u⟩,?_⟩
  have eq : RawK μ S p i j a b = ErrK μ S p i j a b + BlockI μ S p i j w :=
    (p4Q2PZ37BHK_raw μ S p i j a b).trans (add_comm _ _)
  rw [eq,(p4Q2PZ37BHI_block μ S p i j w o).2]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  refine Finset.sum_le_sum fun z _ => ?_
  rw [abs_mul,(hf z.1).1 z.2]
  exact mul_le_mul_of_nonneg_left (hT z.2 z.1) (abs_nonneg _)

theorem p4Q2PZ37BHK_nonneg (p : IP) (U : Cfg) : 0 ≤ WE p U := by
  exact sub_nonneg.mpr (abs_le.mp (p4Q2PZ37AWJ_char_abs (IH U p))).2

theorem p4Q2PZ37BHK_cross (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ) (p q : IP) :
    let x := ∫ U, WE p U ∂μ;
    -(x^2) ≤ CrossE μ (WE p) (WE q) x ∧
      -(RI β ^ 2) ≤ CrossE μ (WE p) (WE q) x := by
  intro x
  have a := (p4Q2PZ37BHI_variance β hb μ hi symm p).1
  have b := (p4Q2PZ37BHI_variance β hb μ hi symm q).1
  rw [← symm p q] at b
  have c := (p4Q2PZ37BHI_covariance β hb μ hi symm p q).2.1
  have d := p4Q2PZ37BGN_cov μ (WE p) (WE q) (p4Q2PZ37BHI_cont p) (p4Q2PZ37BHI_cont q) 0
  have m (r : IP) : CrossE μ (WE r) (WE r) 0 = Mom μ (WE r) := by
    simp only [sub_zero,sq]
  rw [m,m] at d
  have z : 0 ≤ CrossE μ (WE p) (WE q) 0 :=
    integral_nonneg fun U => mul_nonneg (sub_nonneg.mpr (p4Q2PZ37BHK_nonneg p U))
      (sub_nonneg.mpr (p4Q2PZ37BHK_nonneg q U))
  have lower : -(x^2) ≤ CrossE μ (WE p) (WE q) x := by
    unfold x
    linarith only [a,b,c,d,z]
  have xp : 0 ≤ x := integral_nonneg (p4Q2PZ37BHK_nonneg p)
  have le : x ≤ RI β := (p4Q2PZ37BHI_local β hb μ hi symm p).1
  exact ⟨lower,(neg_le_neg (pow_le_pow_left₀ xp le 2)).trans lower⟩

theorem p4Q2PZ37BHK_adjacent (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (i j : Ix) (ne : i ≠ j) :
    let x := ∫ U, WE (Fan i) U ∂μ
    let V := 2*RI β-x^2
    max (Real.exp (-(12*|β|))/8-V) (-(x^2)) ≤ CrossE μ (WE (Fan i)) (WE (Fan j)) x ∧
    Mom μ (fun U => WE (Fan i) U-WE (Fan j) U) ≤
      min (4*V-Real.exp (-(12*|β|))/4) (4*RI β) := by
  intro x V
  have a := p4Q2PZ37BHJ_adjacent β hb μ hi symm i j ne
  have b := (p4Q2PZ37BHK_cross β hb μ hi symm (Fan i) (Fan j)).1
  have d := (p4Q2PZ37BHI_covariance β hb μ hi symm (Fan i) (Fan j)).2.2
  exact ⟨max_le a.1 b,le_min a.2 (by linarith only [d,b])⟩

theorem p4Q2PZ37BHK_excess (μ : Measure Cfg) [IsProbabilityMeasure μ] (p q : IP) (t : ℝ) :
    Mom μ (fun U => WE p U-WE q U) ≤
      t*((∫ U, WE p U ∂μ)+(∫ U, WE q U ∂μ)) +
      ∫ U, (max 0 (WE p U*(WE p U-t)) + max 0 (WE q U*(WE q U-t))) ∂μ := by
  let E := fun (r : IP) (U : Cfg) => max 0 (WE r U*(WE r U-t))
  have ce (r : IP) : Continuous (E r) := continuous_const.max
    ((p4Q2PZ37BHI_cont r).mul ((p4Q2PZ37BHI_cont r).sub continuous_const))
  have cp := p4Q2PZ37BHI_cont p
  have cq := p4Q2PZ37BHI_cont q
  have im := p4Q2PZ37BHD_int μ (fun U => t*(WE p U+WE q U)) (continuous_const.mul (cp.add cq))
  have ie := p4Q2PZ37BHD_int μ (fun U => E p U+E q U) ((ce p).add (ce q))
  change Mom μ (fun U => WE p U-WE q U) ≤ t*((∫ U, WE p U ∂μ)+(∫ U, WE q U ∂μ)) +
    ∫ U, (E p U+E q U) ∂μ
  rw [← integral_add (p4Q2PZ37BHD_int μ _ cp) (p4Q2PZ37BHD_int μ _ cq),
    ← integral_const_mul,← integral_add im ie]
  apply integral_mono (p4Q2PZ37BHD_int μ (fun U => (WE p U-WE q U)^2) ((cp.sub cq).pow 2))
    (im.add ie)
  intro U
  change (WE p U-WE q U)^2 ≤ t*(WE p U+WE q U)+(E p U+E q U)
  have e (r : IP) : WE r U*(WE r U-t) ≤ E r U := le_max_right _ _
  linarith only [e p,e q,mul_nonneg (p4Q2PZ37BHK_nonneg p U) (p4Q2PZ37BHK_nonneg q U)]

theorem p4Q2PZ37BHK_quadratic (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ) (p q : IP) (D : ℝ)
    (tail : (∫ U, (max 0 (WE p U*(WE p U-RI β)) + max 0 (WE q U*(WE q U-RI β))) ∂μ)
      ≤ D*RI β^2) :
    Mom μ (fun U => WE p U-WE q U) ≤ (2+D)*RI β^2 := by
  have a := (p4Q2PZ37BHI_local β hb μ hi symm p).1
  have b := (p4Q2PZ37BHI_local β hb μ hi symm q).1
  have pos : 0 ≤ RI β := (integral_nonneg (μ := μ) (p4Q2PZ37BHK_nonneg p)).trans a
  exact (p4Q2PZ37BHK_excess μ p q (RI β)).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add a b) pos) tail).trans_eq (by ring))

theorem p4Q2PZ37BHK_rate (a m θ : ℝ) (ha : 0 < a) (hm : 0 < m) (hp : 0 < θ)
    (loss : θ ≤ 1-6*m*a) :
    0 < -Real.log θ ∧ 6*m*a ≤ -Real.log θ := by
  have e := Real.log_le_sub_one_of_pos hp
  have h : 6*m*a ≤ -Real.log θ := by linarith only [e,loss]
  exact ⟨lt_of_lt_of_le (by positivity) h,h⟩

theorem p4Q2PZ37BHK_iterate (x : ℕ → ℝ) (θ : ℝ) (hp : 0 < θ)
    (step : ∀ k, |x (k+1)| ≤ θ*|x k|) (n : ℕ) :
    |x n| ≤ |x 0| * Real.exp (Real.log θ*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (step n).trans ((mul_le_mul_of_nonneg_left ih hp.le).trans_eq ?_)
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,Real.exp_log hp]
    ring

theorem p4Q2PZ37BHK_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r θ : ℝ) (k : ℕ) (x : ℕ → ℝ), DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ 0 < θ ∧ θ ≤ 1-6*m*a n ∧
        |F n l| ≤ L ∧ (r < t → t-r ≤ k ∧ x k = F n l ∧ |x 0| ≤ L ∧ ∀ d, |x (d+1)| ≤ θ*|x d|))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        |(∑ t ∈ s n, if b n t = l then F n t else 0) - BlockI (μ n) S p u v w| +
          (∑ z ∈ NodesI S p u v, |FluxH S p u v w z|)*CI (β n) ≤ a n*C*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BHI_uniform β μ hi s i F b a m C A L B hL cap hm hC ha scale localData ?_ far near
  filter_upwards [mix] with n hn
  intro l hl h
  obtain ⟨t,r,θ,k,x,sep,radius,hp,loss,raw,tail⟩ := hn l hl h
  obtain ⟨pos,rate⟩ := p4Q2PZ37BHK_rate (a n) m θ (scale n).1 hm hp loss
  refine ⟨t,r,-Real.log θ,sep,radius,rate,raw,fun e => ?_⟩
  obtain ⟨dist,eq,start,step⟩ := tail e
  rw [← eq,neg_neg]
  exact (p4Q2PZ37BHK_iterate x θ hp step k).trans
    (mul_le_mul start (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left dist (neg_pos.mp pos).le)) (Real.exp_pos _).le hL)

theorem p4Q2PZ37BHK_balanced (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (a b : ℕ → ℝ)
    (balance : ∀ z ∈ NodesI S p i j, FluxH S p i j (fun e => (a e+b e)/2) z = 0) :
    RawK μ S p i j a b = ErrK μ S p i j a b := by
  let w := fun e => (a e+b e)/2
  have eq : BlockI μ S p i j w = 0 :=
    (p4Q2PZ37BHI_block μ S p i j w (0,false)).2.trans
      (Finset.sum_eq_zero fun z hz => by rw [show FluxH S p i j w z = 0 from balance z hz,zero_mul])
  exact (p4Q2PZ37BHK_raw μ S p i j a b).trans (by rw [eq,zero_add])

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_full
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_star
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_spokes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_mask
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_raw
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_solve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_price
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_adjacent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_excess
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_quadratic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHK_balanced
