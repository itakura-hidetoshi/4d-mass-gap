import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDDSpatialTransportFluxV1_PZ37BIC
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
local instance bidProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BID_inc (D : Finset IE) (p : IP) :
    p ∈ Inc D ↔ ∃ j, IR p j ∈ D := by
  unfold p4Q2PZ37AYE_incident
  constructor
  · intro h
    obtain ⟨e,he,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact ⟨a.2,by rw [p4Q2PZ37AYE_boundary_decode e a.1 a.2 (Finset.mem_filter.mp ha).2]; exact he⟩
  rintro ⟨j,h⟩
  refine Finset.mem_biUnion.mpr ⟨_,h,Finset.mem_image.mpr ⟨(p.2,j),?_,?_⟩⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    fin_cases j <;> rfl
  · fin_cases j <;> simp [p4Q2PZ37AYE_decode,integerHypercubicPlaquetteBoundaryEdge,
      integerHypercubicShift,integerHypercubicPlaquetteFirstAxis,integerHypercubicPlaquetteSecondAxis]

theorem p4Q2PZ37BID_planes :
    ∃ K : PlaneP ≃ PlanesD, ∀ k, (K k).val = (AxisP k,SideP k) := by
  have lt : ∀ k : PlaneP, AxisP k < SideP k := by decide +kernel
  let f := fun k : PlaneP => (⟨(AxisP k,SideP k),lt k⟩ : PlanesD)
  have inj : ∀ i j, f i = f j → i = j := by
    have a : ∀ i j : PlaneP, (AxisP i,SideP i) = (AxisP j,SideP j) → i = j := by decide +kernel
    exact fun i j h => a i j (congrArg Subtype.val h)
  have sur : ∀ a : PlanesD, ∃ i, f i = a := by
    have t : ∀ a : PlanesD, ∃ i : PlaneP, (AxisP i,SideP i) = a.val := by decide +kernel
    intro a
    obtain ⟨i,h⟩ := t a
    exact ⟨i,Subtype.ext h⟩
  exact ⟨Equiv.ofBijective f ⟨fun {_ _} => inj _ _,sur⟩,fun _ => rfl⟩

theorem p4Q2PZ37BID_slice (L : ℕ) [NeZero L] (D : Finset IE)
    (box : ∀ l : IE, l ∈ D ↔ InD L l.1) (a : PlanesD) :
    Nonempty (((Fin L ⊕ Fin (L-1)) × Fin L × Fin L) ≃
      {x : Site // InD L x ∧ ¬CoreD L (x,a)}) ∧
    Nonempty ((((Fin L ⊕ Fin (L-1)) ⊕ (Fin L ⊕ Fin L)) × Fin L × Fin L) ≃
      {x : Site // (x,a) ∈ Inc D ∧ ¬CoreD L (x,a)}) := by
  let σ := (Equiv.swap (1 : Fin 4) a.val.2).trans (Equiv.swap 0 a.val.1)
  have e : σ 0 = a.val.1 ∧ σ 1 = a.val.2 := by
    have tab : ∀ v : PlanesD,
        let u := (Equiv.swap (1 : Fin 4) v.val.2).trans (Equiv.swap 0 v.val.1)
        u 0 = v.val.1 ∧ u 1 = v.val.2 := by decide +kernel
    exact tab a
  let R := fun t : ℤ => 0 ≤ t ∧ t < L
  have q (x : Site) : InD L x ↔
      (R (x a.val.1) ∧ R (x a.val.2)) ∧ R (x (σ 2)) ∧ R (x (σ 3)) := by
    change (Set.range x ⊆ Set.Ico (0 : ℤ) (L : ℤ)) ↔ _
    rw [Set.range_subset_iff]
    change (∀ d, R (x d)) ↔ _
    refine ⟨fun h => ⟨⟨h _,h _⟩,h _,h _⟩,?_⟩
    rintro ⟨⟨h,i⟩,j,k⟩ d
    obtain ⟨m,rfl⟩ := σ.surjective d
    fin_cases m
    · exact (e.1.symm ▸ h : R (x (σ 0)))
    · exact (e.2.symm ▸ i : R (x (σ 1)))
    · exact j
    · exact k
  have inc (x : Site) : (x,a) ∈ Inc D ↔ InD L x ∨ InD L (x+Un a.val.1) ∨ InD L (x+Un a.val.2) := by
    rw [p4Q2PZ37BID_inc]
    constructor
    · rintro ⟨j,h⟩
      replace h := (box _).mp h
      fin_cases j
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    rintro (h|h|h)
    · exact ⟨0,(box _).mpr h⟩
    · exact ⟨1,(box _).mpr h⟩
    · exact ⟨2,(box _).mpr h⟩
  obtain ⟨⟨u⟩,⟨v⟩⟩ := p4Q2PZ37BHZ_rim L σ
  have ne : a.val.1 ≠ a.val.2 := ne_of_lt a.property
  have z (j : Fin 4) (h : j ≠ 0) (g : j ≠ 1) :
      σ j ≠ a.val.1 ∧ σ j ≠ a.val.2 :=
    ⟨fun r => h (σ.injective (r.trans e.1.symm)),fun r => g (σ.injective (r.trans e.2.symm))⟩
  have b := z 2 (by decide) (by decide)
  have c := z 3 (by decide) (by decide)
  constructor
  · refine ⟨u.trans (Equiv.subtypeEquivRight fun x => ?_)⟩
    simp only [e.1,e.2,q,R]
    omega
  refine ⟨v.trans (Equiv.subtypeEquivRight fun x => ?_)⟩
  simp only [inc,e.1,e.2,q,R,Pi.add_apply,integerHypercubicUnit,
    ne,Ne.symm ne,b.1,b.2,c.1,c.2,ite_true,ite_false,add_zero]
  omega

theorem p4Q2PZ37BID_join (K : PlaneP ≃ PlanesD) (P : IP → Prop) :
    Nonempty ((Σ k : PlaneP, {x : Site // P (x,K k)}) ≃ {p : IP // P p}) := by
  let f := fun w : (Σ k : PlaneP, {x : Site // P (x,K k)}) =>
    (⟨(w.2.val,K w.1),w.2.property⟩ : {p : IP // P p})
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · rintro ⟨k,x⟩ ⟨l,y⟩ h
    have eq : k = l := K.injective (congrArg (fun z => z.val.2) h)
    subst l
    have hx : x = y := Subtype.ext (congrArg (fun z => z.val.1) h)
    subst y
    rfl
  rintro ⟨⟨x,a⟩,h⟩
  obtain ⟨k,ek⟩ := K.surjective a
  have transport : P (x,a) = P (x,K k) := propext (by rw [ek])
  refine ⟨⟨k,⟨x,Eq.mp transport h⟩⟩,Subtype.ext ?_⟩
  exact Prod.ext rfl ek

theorem p4Q2PZ37BID_boundary (L : ℕ) [NeZero L] (D : Finset IE)
    (box : ∀ l : IE, l ∈ D ↔ InD L l.1) (K : PlaneP ≃ PlanesD) :
    Nonempty (StripY L ≃ {p : IP // InD L p.1 ∧ ¬CoreD L p}) ∧
    Nonempty (RimY L ≃ {p : IP // p ∈ Inc D ∧ ¬CoreD L p}) := by
  constructor
  · obtain ⟨j⟩ := p4Q2PZ37BID_join K (fun p => InD L p.1 ∧ ¬CoreD L p)
    let V := (Fin L ⊕ Fin (L-1)) × Fin L × Fin L
    have h : Fintype.card (StripY L) = Fintype.card (Σ _k : PlaneP, V) := by
      simp [V,Fintype.card_sigma]
      ring
    exact ⟨((Fintype.equivOfCardEq h).trans (Equiv.sigmaCongrRight fun k =>
      Classical.choice (p4Q2PZ37BID_slice L D box (K k)).1)).trans j⟩
  obtain ⟨j⟩ := p4Q2PZ37BID_join K (fun p => p ∈ Inc D ∧ ¬CoreD L p)
  let V := ((Fin L ⊕ Fin (L-1)) ⊕ (Fin L ⊕ Fin L)) × Fin L × Fin L
  have h : Fintype.card (RimY L) = Fintype.card (Σ _k : PlaneP, V) := by
    simp [V,Fintype.card_sigma]
    ring
  exact ⟨((Fintype.equivOfCardEq h).trans (Equiv.sigmaCongrRight fun k =>
    Classical.choice (p4Q2PZ37BID_slice L D box (K k)).2)).trans j⟩

theorem p4Q2PZ37BID_glue (L : ℕ) [NeZero L] (D : Finset IE) (E : EO L ≃ ↥D)
    (edge : ∀ x i, (E (x,i)).val = ((fun d => ((x d).val : ℤ)),i))
    (box : ∀ l : IE, l ∈ D ↔ InD L l.1) :
    ∃ (s t : Finset IP) (_F : RimY L ≃ ↥t) (H : (↥s ⊕ StripY L) ≃ FX L),
      Disjoint s t ∧ Inc D = s ∪ t ∧ (∀ p, p ∈ s ↔ CoreD L p) ∧
      (∀ p ∈ s, ∀ j, IR p j ∈ D) ∧ ∀ A x (p : ↥s),
        WE p.val (Patch D A x) = WQ L (FieldY L D E x) (H (.inl p)) := by
  obtain ⟨K,tab⟩ := p4Q2PZ37BID_planes
  obtain ⟨⟨u⟩,⟨v⟩⟩ := p4Q2PZ37BID_boundary L D box K
  let s := (Inc D).filter (CoreD L)
  let t := (Inc D).filter fun p => ¬CoreD L p
  have hs (p : IP) : p ∈ s ↔ CoreD L p := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
    exact (p4Q2PZ37BID_inc D p).mpr ⟨0,(box _).mpr h.1⟩
  let F := v.trans (Equiv.subtypeEquivRight (show ∀ p, (p ∈ Inc D ∧ ¬CoreD L p) ↔ p ∈ t from
    fun p => by unfold t; rw [Finset.mem_filter]))
  let Q := {p : IP // InD L p.1}
  let h := fun w : (↥s ⊕ StripY L) => Sum.elim
    (fun p : ↥s => (⟨p.val,((hs p.val).mp p.property).1⟩ : Q))
    (fun a => (⟨(u a).val,(u a).property.1⟩ : Q)) w
  have bij : Function.Bijective h := by
    constructor
    · rintro (p|a) (q|b) e
      · have same := congrArg Subtype.val e
        have vals : p.val = q.val := same
        exact congrArg Sum.inl (Subtype.ext vals)
      · have eq : p.val = (u b).val := congrArg Subtype.val e
        exact False.elim ((u b).property.2 (eq ▸ (hs p.val).mp p.property))
      · have eq : q.val = (u a).val := congrArg Subtype.val e.symm
        exact False.elim ((u a).property.2 (eq ▸ (hs q.val).mp q.property))
      · have same := congrArg Subtype.val e
        have vals : (u a).val = (u b).val := same
        exact congrArg Sum.inr (u.injective (Subtype.ext vals))
    rintro ⟨p,hp⟩
    by_cases c : CoreD L p
    · exact ⟨.inl ⟨p,(hs p).mpr c⟩,rfl⟩
    obtain ⟨b,hb⟩ := u.surjective ⟨p,hp,c⟩
    have vals := congrArg Subtype.val hb
    refine ⟨.inr b,Subtype.ext ?_⟩
    exact vals
  let w : Q ≃ FX L := {
    toFun := fun p => (fun d => ((p.val.1 d).toNat : ZMod L),K.symm p.val.2)
    invFun := fun a => ⟨(fun d => ((a.1 d).val : ℤ),K a.2),by
      rintro _ ⟨d,rfl⟩
      change 0 ≤ ((a.1 d).val : ℤ) ∧ ((a.1 d).val : ℤ) < (L : ℤ)
      exact ⟨Int.natCast_nonneg _,by exact_mod_cast (a.1 d).val_lt⟩⟩
    left_inv := by
      intro p
      refine Subtype.ext (Prod.ext (funext fun d => ?_) (K.apply_symm_apply _))
      change (((((p.val.1 d).toNat : ZMod L).val) : ℤ)) = p.val.1 d
      have r := p.property (Set.mem_range_self d)
      change 0 ≤ p.val.1 d ∧ p.val.1 d < (L : ℤ) at r
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    right_inv := fun a => Prod.ext (funext fun d => by
      change (((((a.1 d).val : ℤ).toNat) : ZMod L)) = a.1 d
      rw [Int.toNat_natCast,ZMod.natCast_zmod_val]) (K.symm_apply_apply _) }
  have useCore (p : IP) (hp : p ∈ s) := by
    have e : p.2.val = (AxisP (K.symm p.2),SideP (K.symm p.2)) := by
      rw [← tab,K.apply_symm_apply]
    obtain ⟨a,b,c⟩ := (hs p).mp hp
    rw [e] at b c
    exact p4Q2PZ37BIC_interior L D E edge p (K.symm p.2) e (fun d => a (Set.mem_range_self d)) b c
  refine ⟨s,t,F,(Equiv.ofBijective h bij).trans w,?_,?_,hs,
    fun p hp => (useCore p hp).1,fun A x p => (useCore p.val p.property).2 A x⟩
  · exact Finset.disjoint_left.mpr fun p hp ht => (Finset.mem_filter.mp ht).2 ((hs p).mp hp)
  ext p
  simp only [s,t,Finset.mem_union,Finset.mem_filter]
  tauto

theorem p4Q2PZ37BID_pack (n : ℕ) (hn : 2 ≤ n) (μ : Measure Cfg)
    (stat : ∀ z : Site, MeasurePreserving (MoveD z) μ μ) :
    ∃ (I : Finset ℕ) (τ : ℕ → Cfg → Cfg) (d : ℕ → Finset IP),
      ((2*n : ℕ) : ℝ)^4 ≤ 256*(I.card : ℝ) ∧ (∀ j, Continuous (τ j)) ∧
      (∀ j ∈ I, MeasurePreserving (τ j) μ μ) ∧ Set.PairwiseDisjoint (↑I : Set ℕ) d ∧
      (∀ j ∈ I, (d j).card = 6) ∧ (∀ j ∈ I, ∀ p ∈ d j, CoreD (2*n) p) ∧
      ∀ j ∈ I, ∀ U, SumL (τ j U) = SumY (d j) U := by
  obtain ⟨many,inj,bd⟩ := p4Q2PZ37BHZ_stars n hn
  let N := Fintype.card (StarZ n)
  let I := Finset.range N
  let e := (Fintype.equivFin (StarZ n)).symm
  let z := fun j : ℕ => if h : j < N then e ⟨j,h⟩ else
    (⟨0,by omega⟩,fun _ => ⟨0,by omega⟩)
  let f := fun j => FaceZ n (z j)
  have fi (j) : Function.Injective (f j) := fun {i l} h =>
    congrArg Prod.snd (show (z j,i) = (z j,l) from inj h)
  refine ⟨I,fun j => MoveD (CenterZ n (z j)),fun j => Finset.univ.image (f j),?_,
    fun _ => continuous_pi fun _ => continuous_apply _,fun _ _ => stat _,?_,?_,?_,?_⟩
  · unfold I N
    rw [Finset.card_range]
    exact_mod_cast many
  · intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hp
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hq
    have eq : (z i,a) = (z j,b) := inj (ha.trans hb.symm)
    have he := congrArg Prod.fst eq
    change z i = z j at he
    unfold z at he
    rw [dif_pos (Finset.mem_range.mp hi),dif_pos (Finset.mem_range.mp hj)] at he
    exact ne (congrArg Fin.val (e.injective he))
  · intro j _
    rw [Finset.card_image_of_injective _ (fi j),Finset.card_univ]
    decide
  · intro j _ p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    have a (k) : 0 ≤ (f j i).1 k ∧ (f j i).1 k+1 < ((2*n : ℕ) : ℤ) := by
      have h := bd (z j) i k
      unfold f
      omega
    exact ⟨Set.range_subset_iff.mpr fun k => ⟨(a k).1,by have := (a k).2; omega⟩,(a _).2,(a _).2⟩
  intro j _ U
  change _ = ∑ p ∈ Finset.univ.image (f j), WE p U
  rw [Finset.sum_image (fi j).injOn]
  exact Finset.sum_congr rfl fun i _ => p4Q2PZ37BIC_translate n (z j) U i

theorem p4Q2PZ37BID_moment (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (dlr : ∀ D : Finset IE, SK b D ∘ₘ μ = μ)
    (stat : ∀ z : Site, MeasurePreserving (MoveD z) μ μ) :
    (∫ U, Real.exp (b*SumL U/2) ∂μ) ≤ 4*CN := by
  have pos := Real.exp_pos (-(6*b))
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2:ℝ) (max (4*|LN (32*b)|) (36864*b/Real.exp (-(6*b)))))
  obtain ⟨h,g⟩ := max_lt_iff.mp hn
  obtain ⟨a,c⟩ := max_lt_iff.mp g
  have nn : 2 ≤ n := by exact_mod_cast h.le
  letI : NeZero (2*n) := ⟨by omega⟩
  obtain ⟨D,E,edge,box⟩ := p4Q2PZ37BIC_edges (2*n)
  obtain ⟨s,t,F,H,ds,inc,hs,inside,eq⟩ := p4Q2PZ37BID_glue (2*n) D E edge
    (fun l => by
      change l ∈ D ↔ Set.range l.1 ⊆ Set.Ico (0 : ℤ) ((2*n : ℕ) : ℤ)
      rw [Set.range_subset_iff]
      exact box l)
  obtain ⟨I,τ,d,many,ct,pr,sep,six,sub,ev⟩ := p4Q2PZ37BID_pack n nn μ stat
  have large : 4*|LN (32*b)| ≤ ((2*n : ℕ) : ℝ) := by push_cast; linarith only [a,h]
  have surf : 36864*b ≤ ((2*n : ℕ) : ℝ)*Real.exp (-(6*b)) := by
    apply (div_le_iff₀ pos).mp
    push_cast
    linarith only [c,h]
  have mul (U : Cfg) : b*SumL U/2 = b/2*SumL U := by ring
  simp_rw [mul]
  refine p4Q2PZ37BIB_box (2*n) n rfl b (by linarith) large surf μ dlr I many τ ct pr D E hb
    s t ds inc F H inside (fun _ => 1) d sep six (fun j hj p hp => (hs p).mpr (sub j hj p hp))
    ev (eq _) ?_ ?_
  · have cont (l : EO (2*n)) : Continuous (fun x => FieldY (2*n) D E x l) := continuous_apply _
    exact continuous_finset_sum _ fun _ _ => continuous_const.mul
      (continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp
        ((((cont _).mul (cont _)).mul (cont _).inv).mul (cont _).inv)))
  simp only [neg_mul]
  rw [p4Q2PZ37BHY_pull (2*n) D E b ∅]
  exact p4Q2PZ37BHX_pos _ _ _

theorem p4Q2PZ37BID_time (p : IP) (hp : p ∈ Inc SixZ) : p.2.val.1 = 0 := by
  have tab : ∀ q ∈ Inc SixZ, q.2.val.1 = 0 := by decide +kernel
  exact tab p hp

theorem p4Q2PZ37BID_face (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (dlr : ∀ D : Finset IE, SK b D ∘ₘ μ = μ)
    (stat : ∀ z : Site, MeasurePreserving (MoveD z) μ μ)
    (p : IP) (hp : p.2.val.1 = 0) :
    (∫ U, Real.exp (b*WE p U/2) ∂μ) ≤ 4*CN := by
  have ex : ∀ a : PlanesD, a.val.1 = 0 → ∃ i : Ix, (Fan i).1 = 0 ∧ (Fan i).2 = a := by
    decide +kernel
  obtain ⟨i,h0,hi⟩ := ex p.2 hp
  let V := MoveD p.1
  have same (U : Cfg) : WE p U = WE (Fan i) (V U) := by
    have h (j : Fin 4) : V U (IR (Fan i) j) = U (IR p j) := by
      have m : (Fan i).2.val = p.2.val := congrArg Subtype.val hi
      have m1 := congrArg Prod.fst m
      have m2 := congrArg Prod.snd m
      change (Fan i).2.val.1 = p.2.val.1 at m1
      change (Fan i).2.val.2 = p.2.val.2 at m2
      have a : p.1+(Fan i).1 = p.1 := by rw [h0,add_zero]
      fin_cases j
      · change U (p.1+(Fan i).1,(Fan i).2.val.1) = U (p.1,p.2.val.1)
        rw [a,m1]
      · change U (p.1+((Fan i).1+Un (Fan i).2.val.1),(Fan i).2.val.2) =
          U (p.1+Un p.2.val.1,p.2.val.2)
        rw [← add_assoc,a,m1,m2]
      · change U (p.1+((Fan i).1+Un (Fan i).2.val.2),(Fan i).2.val.1) =
          U (p.1+Un p.2.val.2,p.2.val.1)
        rw [← add_assoc,a,m1,m2]
      · change U (p.1+(Fan i).1,(Fan i).2.val.2) = U (p.1,p.2.val.2)
        rw [a,m2]
    symm
    change 1-chi (V U (IR (Fan i) 0)*V U (IR (Fan i) 1)*(V U (IR (Fan i) 2))⁻¹*
      (V U (IR (Fan i) 3))⁻¹) = _
    rw [h,h,h,h]
    rfl
  let Y := fun U => Real.exp (b*SumL U/2)
  have cy : Continuous Y := ((continuous_const.mul (continuous_finset_sum _ fun k _ =>
    p4Q2PZ37BHI_cont (Fan k))).div_const 2).rexp
  have eq := integral_map_of_stronglyMeasurable (μ := μ) (stat p.1).measurable cy.stronglyMeasurable
  rw [(stat p.1).map_eq] at eq
  have cp : Continuous (fun U => Real.exp (b*WE p U/2)) :=
    ((continuous_const.mul (p4Q2PZ37BHI_cont p)).div_const 2).rexp
  have cv : Continuous V := continuous_pi fun _ => continuous_apply _
  refine le_trans (b := ∫ U, Y (V U) ∂μ)
    (integral_mono (p4Q2PZ37BHD_int μ _ cp) (p4Q2PZ37BHD_int μ _ (cy.comp cv)) ?_)
    (eq.ge.trans (p4Q2PZ37BID_moment b hb μ dlr stat))
  intro U
  change Real.exp (b*WE p U/2) ≤ Real.exp (b*SumL (V U)/2)
  rw [same]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun k => WE (Fan k) (V U)) (fun _ _ => p4Q2PZ37BHK_nonneg _ _)
      (Finset.mem_univ i)) (by linarith)) (by norm_num))

theorem p4Q2PZ37BID_uniform :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : ℝ), 1 ≤ b →
      ∀ (μ : Measure Cfg) [IsProbabilityMeasure μ],
      (∀ D : Finset IE, SK b D ∘ₘ μ = μ) →
      (∀ z : Site, MeasurePreserving (MoveD z) μ μ) →
      ∀ i j : Ix, i ≠ j → ∃ T : Cfg → Cfg, GoodV SixZ T ∧ Function.Involutive T ∧
        Mom μ (PE (RatioX b SixZ T) T (DD i j)) ≤ (1-δ)*Mom μ (DD i j) := by
  obtain ⟨δ,h,u⟩ := p4Q2PZ37BIC_uniform (4*CN) (by positivity)
  exact ⟨δ,h,fun b hb μ _ dlr stat => u b hb μ dlr (p4Q2PZ37BID_moment b hb μ dlr stat)
    (fun p hp => p4Q2PZ37BID_face b hb μ dlr stat p (p4Q2PZ37BID_time p hp))⟩

theorem p4Q2PZ37BID_kernel (μ : Measure Cfg)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (fix : ∀ i (g : lpMeas ℝ ℝ m.val 2 μ), P i g.val = g.val)
    (sym : ∀ i (x y : Lp ℝ 2 μ), ⟪x,P i y⟫_ℝ = ⟪P i x,y⟫_ℝ)
    (span : ∀ x : Lp ℝ 2 μ, condExpL2 ℝ ℝ m.property x = 0 →
      ∃ (S : Finset ℕ) (g : ℕ → Lp ℝ 2 μ), ‖x - ∑ i ∈ S, (g i-P i (g i))‖ ≤ ‖x‖/2) :
    ∀ f : Lp ℝ 2 μ, (∀ i, P i f = f) ↔ (condExpL2 ℝ ℝ m.property f).val = f := by
  apply (p4Q2PZ37BIC_L2 μ m P fix).mpr
  intro f h q
  obtain ⟨S,g,bd⟩ := span f q
  let y := ∑ i ∈ S, (g i-P i (g i))
  have z : ⟪f,y⟫_ℝ = 0 := by
    unfold y
    rw [inner_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [inner_sub_right,sym,h,sub_self]
  have t := real_inner_le_norm f (f-y)
  rw [inner_sub_right,z,sub_zero,real_inner_self_eq_norm_sq] at t
  have b : ‖f-y‖ ≤ ‖f‖/2 := bd
  apply norm_eq_zero.mp
  nlinarith only [norm_nonneg f,t,mul_le_mul_of_nonneg_left b (norm_nonneg f)]

theorem p4Q2PZ37BID_floor (μ : Measure Cfg)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (fix : ∀ i (g : lpMeas ℝ ℝ m.val 2 μ), P i g.val = g.val)
    (f : Lp ℝ 2 μ) (S : Finset ℕ) (C : ℝ) (hc : 0 ≤ C)
    (frame : ∀ x : Lp ℝ 2 μ, condExpL2 ℝ ℝ m.property x = 0 →
      ∃ g : ℕ → Lp ℝ 2 μ, (∑ i ∈ S, ‖g i‖^2) ≤ C*‖x‖^2 ∧
        ‖x‖^2 ≤ ∑ i ∈ S, ⟪x-P i x,g i⟫_ℝ) :
    ‖f-(condExpL2 ℝ ℝ m.property f).val‖^2 ≤ C*(∑ i ∈ S, ‖f-P i f‖^2) := by
  letI : Fact (m.val ≤ (inferInstance : MeasurableSpace Cfg)) := ⟨m.property⟩
  let q := condExpL2 ℝ ℝ m.property f
  let x := f-q.val
  have e : condExpL2 ℝ ℝ m.property q.val = q :=
    Submodule.orthogonalProjection_mem_subspace_eq_self q
  have z : condExpL2 ℝ ℝ m.property x = 0 := by
    unfold x
    rw [map_sub,e]
    exact sub_self q
  obtain ⟨g,hg,h⟩ := frame x z
  have b : ‖x‖^2 ≤ ∑ i ∈ S, ‖f-P i f‖*‖g i‖ := by
    refine h.trans (Finset.sum_le_sum fun i _ => ?_)
    have a : x-P i x = f-P i f := by unfold x; rw [map_sub,fix i q]; abel
    rw [a]
    exact real_inner_le_norm _ _
  let R := ∑ i ∈ S, ‖f-P i f‖^2
  have nn : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have c := (pow_le_pow_left₀ (sq_nonneg _) b 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖f-P i f‖) (fun i => ‖g i‖)).trans
      (mul_le_mul_of_nonneg_left hg nn))
  change ‖x‖^2 ≤ C*R
  by_cases a : ‖x‖^2 = 0
  · rw [a]
    exact mul_nonneg hc nn
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm a))
  calc
    _ = (‖x‖^2)^2 := (sq _).symm
    _ ≤ R*(C*‖x‖^2) := c
    _ = _ := by ring

theorem p4Q2PZ37BID_score (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : Finset ℕ) (Y : ℕ → Cfg → ℝ) (h e : Cfg → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (cy : ∀ i ∈ A, Continuous (Y i)) (ch : Continuous h) (ce : Continuous e)
    (err : Mom μ e ≤ Mom μ h/2)
    (hit : ∀ U, ∃ i ∈ A, (A.card : ℝ)*(2*r)*((h U)^2-(e U)^2) ≤ (Y i U)^2) :
    (A.card : ℝ)*(r*Mom μ h) ≤ ∑ i ∈ A, Mom μ (Y i) := by
  have iy (i) (hi : i ∈ A) : Integrable (fun U => (Y i U)^2) μ :=
    p4Q2PZ37BHD_int μ _ ((cy i hi).pow 2)
  have ih : Integrable (fun U => (h U)^2) μ := p4Q2PZ37BHD_int μ _ (ch.pow 2)
  have ie : Integrable (fun U => (e U)^2) μ := p4Q2PZ37BHD_int μ _ (ce.pow 2)
  have bd : (∫ U, (A.card : ℝ)*(2*r)*((h U)^2-(e U)^2) ∂μ) ≤
      ∫ U, ∑ i ∈ A, (Y i U)^2 ∂μ := by
    refine integral_mono ((ih.sub ie).const_mul _) (integrable_finset_sum _ iy) ?_
    intro U
    obtain ⟨i,hi,hb⟩ := hit U
    exact hb.trans (Finset.single_le_sum (f := fun j => (Y j U)^2) (fun _ _ => sq_nonneg _) hi)
  rw [integral_const_mul,integral_sub ih ie,integral_finset_sum _ iy] at bd
  refine le_trans ?_ bd
  have a := mul_le_mul_of_nonneg_left err (show 0 ≤ (A.card : ℝ)*r by positivity)
  change (A.card : ℝ)*(r*Mom μ h) ≤ (A.card : ℝ)*(2*r)*(Mom μ h-Mom μ e)
  linarith only [a]

theorem p4Q2PZ37BID_iterate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (f g : Cfg → ℝ) (cg : Continuous g)
    (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (W : ℕ → (Cfg → ℝ) → Prop) (start : W 0 f)
    (cont : ∀ j h, W j h → Continuous h)
    (gen : ∀ j < k, ∀ h, W j h →
      ∃ (A : Finset ℕ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
        let score := fun i => Mom μ (fun U => min 1 (RatioX b (D i) (T i) U)*(h U-h (T i U)))
        A.Nonempty ∧ (∀ i ∈ A, GoodV (D i) (T i) ∧ Function.Involutive (T i) ∧
          ∀ U, g (T i U) = g U) ∧
        (let Y := fun i U => min 1 (RatioX b (D i) (T i) U)*(h U-h (T i U))
         (∀ i ∈ A, Continuous (Y i)) ∧ ∃ e : Cfg → ℝ, Continuous e ∧
           Mom μ e ≤ Mom μ h/2 ∧ ∀ U, ∃ i ∈ A,
             (A.card : ℝ)*(8*r)*((h U)^2-(e U)^2) ≤ (Y i U)^2) ∧
        ∀ i ∈ A, (∀ l ∈ A, score l ≤ score i) →
          W (j+1) (PE (RatioX b (D i) (T i)) (T i) h)) :
    ∃ h, W k h ∧ (∫ U, f U*g U ∂μ) = (∫ U, h U*g U ∂μ) ∧
      Mom μ h ≤ Real.exp (-r*k)*Mom μ f := by
  refine p4Q2PZ37BIC_regenerate b μ hi f g cg r k W start cont ?_
  intro j hj h wh
  obtain ⟨A,D,T,ne,valid,⟨cy,e,ce,err,hit⟩,next⟩ := gen j hj h wh
  refine ⟨A,D,T,ne,valid,?_,next⟩
  refine p4Q2PZ37BID_score μ A _ h e (4*r) (by positivity) cy (cont j h wh) ce err ?_
  rw [show 2*(4*r)=8*r by ring]
  exact hit

theorem p4Q2PZ37BID_mass (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (dlr : ∀ D : Finset IE, SK b D ∘ₘ μ = μ)
    (stat : ∀ z : Site, MeasurePreserving (MoveD z) μ μ)
    (i j : Ix) (ne : i ≠ j) (big : 32*(4*CN) ≤ b) :
    2/(15*Real.exp 24) ≤ b^2*Mom μ (DD i j) := by
  exact p4Q2PZ37BIC_mass b hb μ dlr i j ne _ (p4Q2PZ37BID_moment b hb μ dlr stat) big

theorem p4Q2PZ37BID_cost (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (dlr : ∀ D : Finset IE, SK b D ∘ₘ μ = μ)
    (stat : ∀ z : Site, MeasurePreserving (MoveD z) μ μ)
    (p : IP) (hp : p.2.val.1 = 0) (i j : Ix) :
    |PhiE μ i j (WE p)| ≤ 256*(4*CN)/b^2 := by
  exact p4Q2PZ37BIC_cost b (by linarith) μ p i j _ (p4Q2PZ37BID_moment b hb μ dlr stat)
    (p4Q2PZ37BID_face b hb μ dlr stat p hp)

theorem p4Q2PZ37BID_flux (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (dlr : ∀ D : Finset IE, SK b D ∘ₘ μ = μ)
    (stat : ∀ z : Site, MeasurePreserving (MoveD z) μ μ)
    (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ)
    (time : ∀ z ∈ NodesI S p i j, z.1.2.val.1 = 0) :
    |BlockI μ S p i j w| ≤ (∑ z ∈ NodesI S p i j, |FluxH S p i j w z|)*(256*(4*CN)/b^2) := by
  exact p4Q2PZ37BIC_flux b (by linarith) μ S p i j w _ (p4Q2PZ37BID_moment b hb μ dlr stat)
    fun z hz => p4Q2PZ37BID_face b hb μ dlr stat z.1 (time z hz)

theorem p4Q2PZ37BID_budget (b x y M a : ℝ) (hb : 1 ≤ b)
    (rep : x ≤ a/2) (flow : y*(512*M) ≤ b^2*a) :
    x+y*(256*M/b^2) ≤ a := by
  have h : 0 < b := by linarith
  rw [← mul_div_assoc]
  have t : y*(256*M)/b^2 ≤ a/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [flow])
  linarith only [t,rep]

theorem p4Q2PZ37BID_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (f : ℕ → Cfg → ℝ) (g : Cfg → ℝ),
        DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ t-r ≤ k ∧
        (∀ j, Continuous (f j)) ∧ Continuous g ∧ F n l = (∫ U, f 0 U*g U ∂(μ n)) ∧
        Mom (μ n) (f 0)*Mom (μ n) g ≤ L^2 ∧
        ∀ j < k, ∃ (P : Finset ℕ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg) (q : ℕ),
          let score := fun h => Mom (μ n) (fun U => min 1 (RatioX (β n) (D h) (T h) U)*(f j U-f j (T h U)))
          q ∈ P ∧ (∀ h ∈ P, score h ≤ score q) ∧
          GoodV (D q) (T q) ∧ Function.Involutive (T q) ∧ (∀ U, g (T q U) = g U) ∧
          f (j+1) = PE (RatioX (β n) (D q) (T q)) (T q) (f j) ∧
          (let Y := fun h U => min 1 (RatioX (β n) (D h) (T h) U)*(f j U-f j (T h U))
           (∀ h ∈ P, Continuous (Y h)) ∧ ∃ e : Cfg → ℝ, Continuous e ∧
             Mom (μ n) e ≤ Mom (μ n) (f j)/2 ∧ ∀ U, ∃ h ∈ P,
               (P.card : ℝ)*(2*(48*m*a n))*((f j U)^2-(e U)^2) ≤ (Y h U)^2))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (stat : ∀ᶠ n in atTop, ∀ z : Site, MeasurePreserving (MoveD z) (μ n) (μ n))
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        (∀ z ∈ NodesI S p u v, z.1.2.val.1 = 0) ∧
        |(∑ t ∈ s n, if b n t = l then F n t else 0) - BlockI (μ n) S p u v w| ≤
          a n*C*DecayX l (i n) m (a n)/2 ∧
        (∑ z ∈ NodesI S p u v, |FluxH S p u v w z|)*(512*(4*CN)) ≤
          (β n)^2*(a n*C*DecayX l (i n) m (a n))) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BIC_spatial β μ hi s i F b a m C A L B hL cap hm hC ha scale localData ?_ far (4*CN) ?_
  · filter_upwards [mix] with n hn
    intro l hl h
    obtain ⟨t,r,k,f,g,sep,rad,dist,cf,cg,eq,start,step⟩ := hn l hl h
    refine ⟨t,r,k,f,g,sep,rad,dist,cf,cg,eq,start,?_⟩
    intro j hj
    obtain ⟨P,D,T,q,hq,best,ht,inv,fix,u,cy,e,ce,err,hit⟩ := step j hj
    refine ⟨P,D,T,q,hq,best,ht,inv,fix,u,?_⟩
    have hpos := (scale n).1
    exact p4Q2PZ37BID_score (μ n) P _ (f j) e (48*m*a n) (by positivity) cy (cf j) ce err hit
  filter_upwards [near,stat,localData] with n hn hs hd
  intro l hl h
  obtain ⟨S,p,u,v,w,time,rep,flow⟩ := hn l hl h
  exact ⟨S,p,u,v,w,p4Q2PZ37BID_moment _ hd.1 _ (hi n) hs,
    fun z hz => p4Q2PZ37BID_face _ hd.1 _ (hi n) hs z.1 (time z hz),
    p4Q2PZ37BID_budget _ _ _ _ _ hd.1 rep flow⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_inc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_planes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_slice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_join
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_glue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_pack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_score
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BID_spatial
