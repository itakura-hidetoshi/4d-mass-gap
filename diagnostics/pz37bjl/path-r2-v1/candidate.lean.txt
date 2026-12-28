import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSharedEdgeProjectionBarrierV1_PZ37BJK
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
local instance bjlProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BJL_centres : Function.Injective CentreL := by
  intro i j h
  have tab : ∀ a b : Ix, (∀ d : Fin 4, CentreL a d = CentreL b d) → a = b := by
    decide +kernel
  apply Classical.byContradiction
  intro hn
  exact hn (tab i j (congrFun h))

theorem p4Q2PZ37BJL_origin (z : Site) :
    ((0 : Site),(0 : Fin 4)) ∈ ZoneZ z ↔ ∃ j : Ix, z = CentreL j := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := Finset.mem_image.mp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    have u : (MidZ j).1 + z = 0 := congrArg Prod.fst e
    refine ⟨j,?_⟩
    calc
      z = -(MidZ j).1 + ((MidZ j).1 + z) := by rw [← add_assoc,neg_add_cancel,zero_add]
      _ = _ := by rw [u,add_zero]
  · rintro ⟨j,rfl⟩
    refine Finset.mem_image.mpr ⟨MidZ j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
    exact Prod.ext (add_neg_cancel (MidZ j).1)
      ((show ∀ i : Ix, (MidZ i).2 = 0 by decide +kernel) j)

theorem p4Q2PZ37BJL_star (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ) :
    ∃ (A : Cfg → Cfg) (z : ℕ ≃ Site) (P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ),
      GoodV SixZ A ∧ (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ i f, ⇑(P i f) =ᵐ[μ] ProjE 0 (ZoneZ (z i)) (JumpZ (z i) A) (⇑f)) ∧
      (∀ i y, P i (P i y) = P i y) ∧ (∀ i y v, ⟪P i y,v⟫_ℝ = ⟪y,P i v⟫_ℝ) ∧
      ∃ (x : Lp ℝ 2 μ) (k : Ix → ℕ), ‖x‖ = 1 ∧ Function.Injective k ∧
        (∀ j, z (k j) = CentreL j) ∧
        (∀ b, P b x ≠ x → ∃ j, k j = b) ∧
        (∃ j, x-P (k j) x ≠ 0) ∧
        ∀ j h, j ≠ h → P (k h) (x-P (k j) x) =
          (x-P (k j) x) - (1/2:ℝ) • (x-P (k h) x) := by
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
  obtain ⟨x,cx,nx,fx⟩ := p4Q2PZ37BJC_edge 0 μ hi m space 0
  have ex : ∃ i, P i x ≠ x := by
    by_contra! h
    rw [pk x h cx,norm_zero] at nx
    exact zero_ne_one nx
  obtain ⟨i,mi⟩ := ex
  let l : IE := (0,0)
  have li : l ∈ D i := by
    by_contra h
    exact mi ((fixed i x).mpr (fx _ (qm i) (hid i)
      (fun U => p4Q2PZ37BHE_out _ _ (good i) U l h)))
  have cross (a b : ℕ) (ab : z a ≠ z b) (la : l ∈ D a) (lb : l ∈ D b) :
      P b (x-P a x) = (x-P a x) - (1/2:ℝ) • (x-P b x) := by
    have h : ∀ᵐ U ∂μ, x (T a (T b U)) = x (T a U) := by
      have r := fx (fun U => T a (T b (T a U))) ((qm a).comp ((qm b).comp (qm a)))
        (fun U => (hid a _).trans ((hid b _).trans (hid a U)))
        (fun U => (p4Q2PZ37BJK_absorb A ha act _ _ ab (good b) l la lb (T a U)).trans
          (congrFun (inv a U) l))
      filter_upwards [(qm a).ae r] with U e
      change x (T a (T b (T a (T a U)))) = x (T a U) at e
      rw [inv a U] at e
      exact e
    have val : ∀ᵐ U ∂μ, ((2:ℝ) • P a x - x : Lp ℝ 2 μ) U = x (T a U) := by
      filter_upwards [Lp.coeFn_sub ((2:ℝ) • P a x) x,Lp.coeFn_smul (2:ℝ) (P a x),rep a x]
        with U e g r
      have one : RatioX 0 (D a) (T a) U = 1 := by
        change IW 0 (D a) (T a U)/IW 0 (D a) U = 1
        simp [p4Q2PZ37AYF_weight]
      change P a x U = (x U + RatioX 0 (D a) (T a) U * x (T a U))/(1+RatioX 0 (D a) (T a) U) at r
      rw [one] at r
      rw [e,Pi.sub_apply,g,Pi.smul_apply,smul_eq_mul,r]
      ring
    have eq : P b ((2:ℝ) • P a x - x) = (2:ℝ) • P a x - x := by
      apply (fixed b _).mpr
      filter_upwards [val,(qm b).ae val,h] with U e f g
      exact f.trans (g.trans e.symm)
    rw [map_sub,map_smul] at eq
    rw [map_sub]
    calc
      _ = (1/2:ℝ) • P b x - (1/2:ℝ) • ((2:ℝ) • P b (P a x) - P b x) := by module
      _ = _ := by rw [eq]; module
  let k : Ix → ℕ := fun j => z.symm (CentreL j)
  have ck (j : Ix) : z (k j) = CentreL j := z.apply_symm_apply _
  have inj : Function.Injective k := fun j h e =>
    p4Q2PZ37BJL_centres ((ck j).symm.trans ((congrArg z e).trans (ck h)))
  have mem (j : Ix) : l ∈ D (k j) := by
    change l ∈ ZoneZ (z (k j))
    rw [ck]
    exact (p4Q2PZ37BJL_origin _).mpr ⟨j,rfl⟩
  have coverL (b : ℕ) (memb : l ∈ D b) : ∃ j, k j = b := by
    obtain ⟨j,hj⟩ := (p4Q2PZ37BJL_origin (z b)).mp memb
    exact ⟨j,z.injective ((ck j).trans hj.symm)⟩
  obtain ⟨j,hj⟩ := coverL i li
  refine ⟨A,z,P,ha,act,rep,idem,sym,x,k,nx,inj,ck,?_,⟨j,?_⟩,?_⟩
  · intro b hn
    apply coverL
    by_contra e
    exact hn ((fixed b x).mpr (fx _ (qm b) (hid b)
      (fun U => p4Q2PZ37BHE_out _ _ (good b) U l e)))
  · rw [hj]
    exact sub_ne_zero.mpr (Ne.symm mi)
  · intro b c ne
    exact cross _ _ (fun e => ne (inj (z.injective e))) (mem b) (mem c)

theorem p4Q2PZ37BJL_permutations (S : Subgroup (Equiv.Perm (Option Ix)))
    (gen : ∀ i : Ix, Equiv.swap none (some i) ∈ S) :
    ∀ σ : Equiv.Perm (Option Ix), σ ∈ S := by
  have allSwap (a b : Option Ix) (ne : a ≠ b) : Equiv.swap a b ∈ S := by
    cases a with
    | none =>
      cases b with
      | none => exact (ne rfl).elim
      | some j => exact gen j
    | some i =>
      cases b with
      | none => rw [Equiv.swap_comm]; exact gen i
      | some j =>
        have e : Equiv.swap (some i) (some j) =
            Equiv.swap none (some i) * Equiv.swap none (some j) * Equiv.swap none (some i) := by
          have tab : ∀ x y : Ix, some x ≠ some y → ∀ z : Option Ix,
              Equiv.swap (some x) (some y) z =
              Equiv.swap none (some x) (Equiv.swap none (some y) (Equiv.swap none (some x) z)) := by
            decide +kernel
          exact Equiv.ext (tab i j ne)
        rw [e]
        exact S.mul_mem (S.mul_mem (gen i) (gen j)) (gen i)
  intro σ
  refine σ.swap_induction_on S.one_mem ?_
  intro π i j ne hp
  exact S.mul_mem (allSwap i j ne) hp

theorem p4Q2PZ37BJL_gram {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Ix → H →ₗ[ℝ] H) (sym : ∀ i a b, ⟪P i a,b⟫_ℝ = ⟪a,P i b⟫_ℝ)
    (y : Ix → H) (ker : ∀ i, P i (y i) = 0)
    (cross : ∀ i j, i ≠ j → P j (y i) = y i - (1/2:ℝ) • y j)
    (nz : ∃ i, y i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, ‖y i‖^2 = t) ∧
      ∀ i j, i ≠ j → 2*⟪y i,y j⟫_ℝ = t := by
  obtain ⟨k,hk⟩ := nz
  have pair (i j : Ix) (e : i ≠ j) : 2*⟪y i,y j⟫_ℝ = ‖y i‖^2 := by
    have a := sym i (y i) (y j)
    rw [ker,cross j i (Ne.symm e),inner_zero_left,inner_sub_right,inner_smul_right,
      real_inner_self_eq_norm_sq] at a
    linarith
  have eq (i : Ix) : ‖y i‖^2 = ‖y k‖^2 := by
    by_cases e : i = k
    · rw [e]
    rw [← pair i k e,← pair k i (Ne.symm e),real_inner_comm (y i) (y k)]
  exact ⟨_,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk),eq,fun i j e => (pair i j e).trans (eq i)⟩

theorem p4Q2PZ37BJL_action {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Ix → H →ₗ[ℝ] H) (idem : ∀ i v, P i (P i v) = P i v) (x : H)
    (cross : ∀ i j, i ≠ j → P j (x-P i x) = (x-P i x) - (1/2:ℝ) • (x-P j x))
    (t : ℝ) (pos : 0 < t) (diag : ∀ i, ‖x-P i x‖^2 = t)
    (off : ∀ i j, i ≠ j → 2*⟪x-P i x,x-P j x⟫_ℝ = t) :
    ∃ X : Option Ix → H, X none = x ∧ Function.Injective X ∧
      ∀ i : Ix, ∀ j, (2:ℝ) • P i (X j) - X j = X (Equiv.swap none (some i) j) := by
  let X : Option Ix → H := fun j => match j with
    | none => x
    | some i => (2:ℝ) • P i x - x
  have sep (i : Ix) : X none ≠ X (some i) := by
    intro e
    have h : x-P i x = 0 := by
      calc
        _ = (1/2:ℝ) • (X none - X (some i)) := by
          change x-P i x = (1/2:ℝ) • (x-((2:ℝ) • P i x-x))
          module
        _ = 0 := by rw [e,sub_self,smul_zero]
    have d := diag i
    rw [h,norm_zero] at d
    linarith
  refine ⟨X,rfl,?_,?_⟩
  · intro i j e
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some b => exact (sep b e).elim
    | some a =>
      cases j with
      | none => exact (sep a e.symm).elim
      | some b =>
        by_contra ne
        have h := off a b (fun q => ne (congrArg some q))
        change (2:ℝ) • P a x-x = (2:ℝ) • P b x-x at e
        have eq : P a x = P b x := by
          calc
            _ = (1/2:ℝ) • (((2:ℝ) • P a x-x)+x) := by module
            _ = _ := by rw [e]; module
        rw [eq,real_inner_self_eq_norm_sq,diag] at h
        linarith
  · intro i j
    cases j with
    | none => rw [Equiv.swap_apply_left]
    | some a =>
      by_cases e : a = i
      · subst a
        rw [Equiv.swap_apply_right]
        change (2:ℝ) • P i ((2:ℝ) • P i x-x) - ((2:ℝ) • P i x-x) = x
        rw [map_sub,map_smul,idem]
        module
      rw [Equiv.swap_apply_of_ne_of_ne (by simp : some a ≠ none) (by simpa using e : some a ≠ some i)]
      change (2:ℝ) • P i ((2:ℝ) • P a x-x) - ((2:ℝ) • P a x-x) = (2:ℝ) • P a x-x
      have h := cross a i e
      rw [map_sub] at h
      have q : P i ((2:ℝ) • P a x-x) = (2:ℝ) • P a x-x := by
        rw [map_sub,map_smul]
        calc
          _ = P i x - (2:ℝ) • (P i x-P i (P a x)) := by module
          _ = _ := by rw [h]; module
      rw [q]
      module

theorem p4Q2PZ37BJL_signed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : Ix → H) (t : ℝ) (diag : ∀ i, ‖y i‖^2 = t)
    (off : ∀ i j, i ≠ j → 2*⟪y i,y j⟫_ℝ = t) (c : Ix → ℝ) :
    2*‖∑ i, c i • y i‖^2 = t*((∑ i, (c i)^2)+(∑ i, c i)^2) := by
  have row (i : Ix) : 2*⟪y i,∑ j, c j • y j⟫_ℝ = t*(c i+∑ j, c j) := by
    calc
      _ = ∑ j, ((if j = i then t*c j else 0)+t*c j) := by
        rw [inner_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_right]
        by_cases e : j = i
        · subst j
          rw [if_pos rfl,real_inner_self_eq_norm_sq,diag]
          ring
        rw [if_neg e]
        linear_combination c j * off i j (Ne.symm e)
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp [mul_add]
  rw [← real_inner_self_eq_norm_sq,sum_inner,Finset.mul_sum]
  calc
    _ = ∑ i, t*((c i)^2+c i*(∑ j, c j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left]
      linear_combination c i * row i
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← sq]

theorem p4Q2PZ37BJL_block {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Ix → H →ₗ[ℝ] H) (y : Ix → H) (ker : ∀ i, P i (y i) = 0)
    (cross : ∀ i j, i ≠ j → P j (y i) = y i - (1/2:ℝ) • y j)
    (c : Ix → ℝ) (j : Ix) :
    (∑ i, c i • y i) - P j (∑ i, c i • y i) =
      ((c j + ∑ i, c i)/2) • y j := by
  rw [map_sum,← Finset.sum_sub_distrib]
  calc
    _ = ∑ i, (((if i = j then c i else 0)+c i)/2) • y j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      by_cases e : i = j
      · subst i
        rw [ker,if_pos rfl]
        module
      rw [cross i j e,if_neg e]
      module
    _ = _ := by rw [← Finset.sum_smul,← Finset.sum_div,Finset.sum_add_distrib]; simp

theorem p4Q2PZ37BJL_modes {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Ix → H →ₗ[ℝ] H) (y : Ix → H) (ker : ∀ i, P i (y i) = 0)
    (cross : ∀ i j, i ≠ j → P j (y i) = y i - (1/2:ℝ) • y j)
    (c : Ix → ℝ) (zero : ∑ i, c i = 0) :
    (∑ j, ((∑ i, c i • y i) - P j (∑ i, c i • y i))) =
      (1/2:ℝ) • (∑ i, c i • y i) ∧
    (∑ j, ((∑ i, y i) - P j (∑ i, y i))) = (7/2:ℝ) • (∑ i, y i) := by
  constructor
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [p4Q2PZ37BJL_block P y ker cross c j,zero]
    module
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := p4Q2PZ37BJL_block P y ker cross (fun _ => 1) j
    have card : Fintype.card Ix = 6 := by decide +kernel
    norm_num [card] at h
    rw [map_sum]
    exact h

theorem p4Q2PZ37BJL_dissipation {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y : Ix → H) (t : ℝ) (ht : 0 ≤ t) (diag : ∀ i, ‖y i‖^2 = t)
    (off : ∀ i j, i ≠ j → 2*⟪y i,y j⟫_ℝ = t) (c : Ix → ℝ) :
    (1/2:ℝ)*(∑ i, ‖c i • y i‖^2) ≤ ‖∑ i, c i • y i‖^2 := by
  have e : (∑ i, ‖c i • y i‖^2) = t*∑ i, (c i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,diag,mul_comm]
  rw [e]
  have h := p4Q2PZ37BJL_signed y t diag off c
  rw [mul_add] at h
  linarith [mul_nonneg ht (sq_nonneg (∑ i, c i))]

theorem p4Q2PZ37BJL_transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    [CompleteSpace H] (x : H) (orth : ∀ y, (∀ i, P i y = y) → ⟪y,x⟫_ℝ = 0)
    (ρ : ℝ) (small : ρ < 1/2)
    (blocks : ∀ (n : ℕ) (v : H), ∃ (m : ℕ) (Y : ℕ → H) (D : ℕ → ℝ),
      (∑ k ∈ Finset.range m, Y k) = (∑ i ∈ Finset.range n, (v-P i v)) ∧
      (∑ k ∈ Finset.range m, D k) = (∑ i ∈ Finset.range n, ‖v-P i v‖^2) ∧
      (∀ k ∈ Finset.range m, D k/2 ≤ ‖Y k‖^2) ∧
      -(ρ * ∑ k ∈ Finset.range m, D k) ≤
        ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, if k = l then 0 else ⟪Y k,Y l⟫_ℝ)
    (M : ℝ) (cap : ∀ F : Finset ℕ, (∑ i ∈ F, ‖x-P i x‖^2) ≤ M) : (1/2-ρ)*‖x‖^2 ≤ M := by
  refine p4Q2PZ37BJH_gap P sym idem x orth _ (sub_pos.mpr small) ?_ M cap
  intro n v
  obtain ⟨m,Y,D,e,d,h,c⟩ := blocks n v
  rw [← e,← d]
  have a := Finset.sum_le_sum h
  rw [← Finset.sum_div] at a
  have b : ‖∑ k ∈ Finset.range m, Y k‖^2 =
      (∑ k ∈ Finset.range m, ‖Y k‖^2) +
      ∑ k ∈ Finset.range m, ∑ l ∈ Finset.range m, if k = l then 0 else ⟪Y k,Y l⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,sum_inner,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have eq : ‖Y k‖^2 = ∑ l ∈ Finset.range m, if k = l then ‖Y l‖^2 else 0 := by simp [hk]
    rw [inner_sum,eq,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases q : k = l
    · subst l
      rw [if_pos rfl,if_pos rfl,add_zero,real_inner_self_eq_norm_sq]
    rw [if_neg q,if_neg q,zero_add]
  linarith only [a,b,c]

theorem p4Q2PZ37BJL_escape {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (C : ℝ)
    (test : ∀ n : ℕ, ∃ x : H, (∀ y, (∀ i, P i y = y) → ⟪y,x⟫_ℝ = 0) ∧
      (n:ℝ) ≤ ‖x‖^2 ∧ ∀ F : Finset ℕ, (∑ i ∈ F, ‖x-P i x‖^2) ≤ C) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ x : H, (∀ y, (∀ i, P i y = y) → ⟪y,x⟫_ℝ = 0) →
      ∀ M : ℝ, (∀ F : Finset ℕ, (∑ i ∈ F, ‖x-P i x‖^2) ≤ M) → δ*‖x‖^2 ≤ M := by
  rintro ⟨δ,pos,gap⟩
  obtain ⟨n,h⟩ := exists_nat_gt (C/δ)
  obtain ⟨x,o,l,u⟩ := test n
  exact (not_lt.mpr (gap x o C u)) ((div_lt_iff₀ pos).mp h |>.trans_le
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left l pos.le))

theorem p4Q2PZ37BJL_perturb {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : Finset ℕ) (r s : ℕ → H) (a b : ℝ) (lt : b < a)
    (base : a*Real.sqrt (∑ i ∈ F, ‖s i‖^2) ≤ ‖∑ i ∈ F, r i‖)
    (err : ‖∑ i ∈ F, (r i-s i)‖ ≤ b*Real.sqrt (∑ i ∈ F, ‖s i‖^2)) :
    0 < (a-b)^2 ∧ (a-b)^2*(∑ i ∈ F, ‖s i‖^2) ≤ ‖∑ i ∈ F, s i‖^2 := by
  rw [Finset.sum_sub_distrib] at err
  have h := norm_sub_norm_le (∑ i ∈ F, r i) (∑ i ∈ F, s i)
  have e : (a-b)*Real.sqrt (∑ i ∈ F, ‖s i‖^2) ≤ ‖∑ i ∈ F, s i‖ := by linarith
  have q := mul_self_le_mul_self (mul_nonneg (sub_pos.mpr lt).le (Real.sqrt_nonneg _)) e
  rw [← sq,← sq,mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖s i‖)] at q
  exact ⟨sq_pos_of_pos (sub_pos.mpr lt),q⟩

theorem p4Q2PZ37BJL_beta (s t β K : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hb : |β| ≤ 1/6912) (hk : 0 ≤ K)
    (localBound : |t-s| ≤ K*|β| * Real.sqrt (s*t)) :
    |(t-s)/((1+t)*(1+s))| ≤ K/27648 := by
  refine (p4Q2PZ37BJK_logistic s t hs ht).trans ?_
  apply (div_le_iff₀ (by positivity : 0 < 4*Real.sqrt (s*t))).mpr
  refine localBound.trans ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hk) (Real.sqrt_nonneg (s*t))
  linarith

theorem p4Q2PZ37BJL_radial (i j : ℕ) (u : G) :
    (((i:ℂ)+1)*((j:ℂ)+1)*((i:ℂ)+j+1)) *
      ((∫ g, Mv (i+j) 0 (g*u) ∂DH) -
      (∫ g, Mv i 0 (g*u) ∂DH)*(∫ g, Mv j 0 (g*u) ∂DH)) = (i:ℂ)*j := by
  have a := p4Q2PZ37BJJ_degree i 0 u
  have b := p4Q2PZ37BJJ_degree j 0 u
  have c := p4Q2PZ37BJJ_degree (i+j) 0 u
  have z (n : ℕ) : n.choose 0 = 1 := by simp
  simp only [Nat.add_zero,z,Nat.cast_one,Nat.cast_add,mul_one] at a b c
  have d := congrArg₂ (fun x y : ℂ => x*y) a b
  change ((i:ℂ)+1)*(∫ g, Mv i 0 (g*u) ∂DH)*(((j:ℂ)+1)*(∫ g, Mv j 0 (g*u) ∂DH)) = 1*1 at d
  linear_combination ((i:ℂ)+1)*((j:ℂ)+1)*c - ((i:ℂ)+j+1)*d

theorem p4Q2PZ37BJL_balance (b : ℝ) (D : Finset IE) (U : ℕ → Cfg)
    (c : ℕ → ℕ → ℝ) (bal : ∀ i j, c i j * IW b D (U i) = c j i * IW b D (U j))
    (F : Finset ℕ) :
    (∑ i ∈ F, ∑ j ∈ F, c i j * (IW b D (U i)*(1-2/(1+IW b D (U j)/IW b D (U i))))) = 0 := by
  let T := fun i j => c i j * (IW b D (U i)*(1-2/(1+IW b D (U j)/IW b D (U i))))
  have skew (i j : ℕ) : T i j = -T j i := by
    have p : 0 < IW b D (U i) := Real.exp_pos _
    have q : 0 < IW b D (U j) := Real.exp_pos _
    unfold T
    rw [← mul_assoc,bal i j,← mul_assoc]
    have h : 1-2/(1+IW b D (U j)/IW b D (U i)) =
        -(1-2/(1+IW b D (U i)/IW b D (U j))) := by
      have aux (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
          1-2/(1+y/x) = -(1-2/(1+x/y)) := by
        rw [show 1+y/x = (x+y)/x by field_simp,show 1+x/y = (y+x)/y by field_simp,
          add_comm y x]
        have hp := add_pos hx hy
        field_simp
        ring
      exact aux _ _ p q
    rw [h,mul_neg]
  have e : (∑ i ∈ F, ∑ j ∈ F, T i j) = -(∑ i ∈ F, ∑ j ∈ F, T i j) := by
    conv_rhs => rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => skew i j
  change (∑ i ∈ F, ∑ j ∈ F, T i j) = 0
  linarith

theorem p4Q2PZ37BJL_tuned (a F : ℕ → ℝ) (b : ℕ → ℝ) (C E : ℝ)
    (ha : ∀ n, 0 < a n) (hc : 0 ≤ C) (hb : ∀ n, |b n| ≤ 1/6912)
    (data : ∀ᶠ n in atTop, ∃ (u : ℕ → ℝ) (v : ℕ → Fin 6 → ℝ) (d L k N : ℕ) (r : ℝ)
        (D : Finset IE) (U : ℕ → Cfg) (c : ℕ → ℕ → ℝ) (B : ℕ → ℕ → ℝ) (K : ℕ → ℕ → ℝ) (m : ℕ → ℝ) (M W : ℝ),
      u 0 ≤ E ∧ 0 ≤ E ∧ (∀ m, u (m+1) ≤ ∑ j, v m j) ∧
      (∀ m, 0 ≤ u m) ∧ (∀ m j, v m j ≤ 72*|b n| * u m) ∧
      (1/16:ℝ)^d ≤ a n*(15/16) ∧
      (k:ℝ)*Real.log 4 + Real.log (1/a n) ≤ N*r ∧
      (∀ i j, B i j * IW (b n) D (U i) = B j i * IW (b n) D (U j)) ∧
      (∀ i j, 0 ≤ K i j ∧ |c j i-c i j| ≤ K i j * |IW (b n) D (U j)-IW (b n) D (U i)|) ∧
      (∀ i, 0 ≤ m i) ∧ (∀ l, (∑ i ∈ Finset.range l, m i) ≤ M) ∧
      (∀ i j, (|c i j| + K i j * IW (b n) D (U j)) *
        ((IW (b n) D (U j)-IW (b n) D (U i))^2/
         (IW (b n) D (U j)+IW (b n) D (U i))) ≤ m i*m j) ∧
      M^2 ≤ W*6^k ∧
      W ≤ 2*C*(2/3:ℝ)^k * Real.exp (-(N*r)) ∧
      (∀ᶠ l in atTop, |F n - ( ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, (B i j+c i j) * (IW (b n) D (U i)*
        (1-2/(1+IW (b n) D (U j)/IW (b n) D (U i)))))| ≤ ∑ j ∈ Finset.range L, u (d+j))) :
    ∀ᶠ n in atTop, |F n| ≤ a n*(C+E) := by
  apply p4Q2PZ37BJK_tuned a F b C E ha hc hb
  filter_upwards [data] with n hn
  obtain ⟨u,v,d,L,k,N,r,D,U,c,B,K,m,M,W,init,en,step,pos,branch,depth,energy,
    bal,lip,mm,ms,dom,cap,bd,tail⟩ := hn
  refine ⟨u,v,d,L,k,N,r,D,U,c,K,W,init,en,step,pos,branch,depth,energy,lip,?_,bd,?_⟩
  · intro l
    have h := ms l
    have hl : 0 ≤ ∑ i ∈ Finset.range l, m i := Finset.sum_nonneg fun i _ => mm i
    refine le_trans ?_ cap
    calc
      _ ≤ ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, m i*m j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => dom i j
      _ = (∑ i ∈ Finset.range l, m i)^2 := by
        rw [sq,Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ M^2 := by rw [sq,sq]; exact mul_self_le_mul_self hl h
  · filter_upwards [tail] with l h
    have split (i j : ℕ) (x : ℝ) : (B i j + c i j)*x = B i j*x+c i j*x := add_mul _ _ _
    simp only [split,Finset.sum_add_distrib] at h
    rw [p4Q2PZ37BJL_balance (b n) D U B bal,zero_add] at h
    exact h

theorem p4Q2PZ37BJL_actual (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ) :
    ∃ (A : Cfg → Cfg) (z : ℕ ≃ Site) (P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ),
      GoodV SixZ A ∧ (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ i f, ⇑(P i f) =ᵐ[μ] ProjE 0 (ZoneZ (z i)) (JumpZ (z i) A) (⇑f)) ∧
      ∃ (x : Lp ℝ 2 μ) (k : Ix → ℕ) (X : Option Ix → Lp ℝ 2 μ),
        Function.Injective k ∧ (∀ j, z (k j) = CentreL j) ∧
        X none = x ∧ Function.Injective X ∧
        (∀ i : Ix, ∀ j, (2:ℝ) • P (k i) (X j) - X j = X (Equiv.swap none (some i) j)) ∧
        ∀ c : Ix → ℝ,
          (1/2:ℝ)*(∑ i, ‖c i • (x-P (k i) x)‖^2) ≤ ‖∑ i, c i • (x-P (k i) x)‖^2 := by
  obtain ⟨A,z,P,ha,act,rep,idem,sym,x,k,_,inj,ck,_,nz,cross⟩ := p4Q2PZ37BJL_star μ hi
  let Q := fun i => P (k i)
  let y := fun i => x-Q i x
  have ker (i : Ix) : Q i (y i) = 0 := by
    change P (k i) (x-P (k i) x) = 0
    rw [map_sub,idem,sub_self]
  obtain ⟨t,ht,diag,off⟩ := p4Q2PZ37BJL_gram Q (fun i => sym (k i)) y ker cross nz
  obtain ⟨X,o,hX,h⟩ := p4Q2PZ37BJL_action Q (fun i => idem (k i)) x cross t ht diag off
  exact ⟨A,z,P,ha,act,rep,x,k,X,inj,ck,o,hX,h,p4Q2PZ37BJL_dissipation y t ht.le diag off⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_centres
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_origin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_star
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_permutations
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_signed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_modes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_dissipation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_escape
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_perturb
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_beta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_radial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_tuned
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJL_actual
