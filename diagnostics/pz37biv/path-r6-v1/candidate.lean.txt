import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralFiniteSpansWilsonResidualsV1_PZ37BIU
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
local instance bivProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BIV_faces :
    (∀ p ∈ Inc SixZ, ∀ c, ¬ MarkedV c (IR p 1) ∧ ¬ MarkedV c (IR p 3)) ∧
    ((Inc SixZ).filter (ChangeV true)).card = 5 ∧
    ((Inc SixZ).filter (ChangeV false)).card = 7 := by
  decide +kernel

theorem p4Q2PZ37BIV_action (c : Bool) (g : G) :
    Act (Inc SixZ) (TestV c g) = (if c then 5 else 7)*(1-chi g) := by
  obtain ⟨side,l,r⟩ := p4Q2PZ37BIV_faces
  have one : chi 1 = 1 := by
    rw [(p4Q2PZ37BCO_character 1 1).1]
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    norm_num [Matrix.trace,Fin.sum_univ_two]
  rw [p4Q2PZ37BGY_action]
  have eq (p) (hp : p ∈ Inc SixZ) :
      WE p (TestV c g) = if ChangeV c p then 1-chi g else 0 := by
    obtain ⟨h,k⟩ := side p hp c
    have iv : chi (g⁻¹) = chi g := p4Q2PZ37BGH_inv g
    let A := MarkedV c (IR p 0)
    let B := MarkedV c (IR p 2)
    have l1 : TestV c g (IR p 1) = 1 := if_neg h
    have l3 : TestV c g (IR p 3) = 1 := if_neg k
    change 1-chi (TestV c g (IR p 0)*TestV c g (IR p 1)*(TestV c g (IR p 2))⁻¹*
      (TestV c g (IR p 3))⁻¹) = _
    rw [l1,l3,mul_one,inv_one,mul_one]
    change 1-chi ((if A then g else 1)*(if B then g else 1)⁻¹) =
      if decide A ≠ decide B then 1-chi g else 0
    by_cases a : A <;> by_cases b : B <;> simp [a,b,one,iv]
  change (∑ p ∈ Inc SixZ, WE p (TestV c g)) = _
  rw [Finset.sum_congr rfl eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  cases c
  · rw [r]; norm_num
  · rw [l]; norm_num

theorem p4Q2PZ37BIV_swap (T : Cfg → Cfg) (ht : GoodV SixZ T)
    (act : ∀ U i, Six (T U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (g : G) : T (TestV true g) = TestV false g := by
  let U := TestV true g
  have off (l) (hl : l ∉ SixZ) : T U l = U l := p4Q2PZ37BHE_out _ _ ht U l hl
  obtain ⟨a,b⟩ := p4Q2PZ37BIC_labels U (T U) off
  have tab : ∀ i : Ix, ¬ MarkedV true (Arm (i,0)) ∧ ¬ MarkedV true (Arm (i,2)) ∧
      (MarkedV true (MidZ (PermZ SwitchV i)) ↔ MarkedV false (MidZ i)) := by decide +kernel
  have lab (i) : LabZ U i = 1 := by
    have h : U (Arm (i,0)) = 1 := if_neg (tab i).1
    change InvT i.2 (U (Arm (i,0))) = 1
    rw [h]
    simp
  have base (i) : BaseZ U i = 1 := by
    have h : U (Arm (i,2)) = 1 := if_neg (tab i).2.1
    change InvT i.2 (U (Arm (i,2))) = 1
    rw [h]
    simp
  funext l
  by_cases m : l ∈ SixZ
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    have e := act U i
    rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,a,b] at e
    change LabZ U i*(T U (MidZ i))⁻¹*(BaseZ U i)⁻¹ =
      LabZ U (PermZ SwitchV i)*(U (MidZ (PermZ SwitchV i)))⁻¹*(BaseZ U (PermZ SwitchV i))⁻¹ at e
    rw [lab i,lab (PermZ SwitchV i),base i,base (PermZ SwitchV i)] at e
    have same : T U (MidZ i) = U (MidZ (PermZ SwitchV i)) :=
      inv_injective (mul_left_cancel (mul_right_cancel e))
    exact same.trans (if_congr (tab i).2.2 rfl rfl)
  have no (c : Bool) : l ≠ MidZ (0,c) :=
    fun h => m (Finset.mem_image.mpr ⟨(0,c),Finset.mem_univ _,h.symm⟩)
  have same : MarkedV true l ↔ MarkedV false l :=
    or_congr Iff.rfl (iff_of_false (no true) (no false))
  exact (off l m).trans (if_congr same rfl rfl)

theorem p4Q2PZ37BIV_ratio (b : ℝ) (T : Cfg → Cfg) (ht : GoodV SixZ T)
    (act : ∀ U i, Six (T U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (g : G) : RatioX b SixZ T (TestV true g) = Real.exp ((-2*b)*(1-chi g)) := by
  change Real.exp (-b * Act (Inc SixZ) (T (TestV true g))) /
    Real.exp (-b * Act (Inc SixZ) (TestV true g)) = _
  rw [p4Q2PZ37BIV_swap T ht act,p4Q2PZ37BIV_action,p4Q2PZ37BIV_action,← Real.exp_sub]
  congr 1
  norm_num
  ring

theorem p4Q2PZ37BIV_local (b : ℝ) (hb : b ≠ 0) :
    ∃ (T : Cfg → Cfg) (U : Cfg), GoodV SixZ T ∧ Function.Involutive T ∧
      (∀ W i, Six (T W) Fan Slot i = Six W Fan Slot (PermZ SwitchV i)) ∧
      RatioX b SixZ T U ≠ 1 ∧ ¬ (∀ᶠ V in 𝓝 U, RatioX b SixZ T V = RatioX b SixZ T U) := by
  obtain ⟨R,good,act,_,_,inv⟩ := p4Q2PZ37BHZ_action
  let T := R SwitchV
  obtain ⟨g,cg,hg⟩ := p4Q2PZ37BIU_circle
  let V := fun t => TestV true (g t)
  have cv : Continuous V := by
    apply continuous_pi
    intro l
    by_cases h : MarkedV true l
    · have e : (fun t => V t l) = g := funext fun _ => if_pos h
      rw [e]
      exact cg
    · have e : (fun t => V t l) = fun _ => (1 : G) := funext fun _ => if_neg h
      rw [e]
      exact continuous_const
  have eq (t) : RatioX b SixZ T (V t) = Real.exp ((-2*b)*(1-Real.cos t)) := by
    rw [show V t = TestV true (g t) from rfl,p4Q2PZ37BIV_ratio b T (good _) (act _) _,hg]
  let a := Real.pi/2
  refine ⟨T,V a,good _,inv _ _,act _,?_,?_⟩
  · rw [eq,Ne,Real.exp_eq_one_iff]
    unfold a
    rw [Real.cos_pi_div_two,sub_zero,mul_one]
    exact mul_ne_zero (by norm_num) hb
  intro h
  have same : Real.cos =ᶠ[𝓝 a] fun _ => Real.cos a := by
    filter_upwards [cv.continuousAt.eventually h] with t ht
    change RatioX b SixZ T (V t) = RatioX b SixZ T (V a) at ht
    rw [eq,eq,Real.exp_eq_exp] at ht
    have z := mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2:ℝ) ≠ 0) hb) ht
    linarith
  have d := (Real.hasDerivAt_cos a).congr_of_eventuallyEq same.symm
  have e := d.unique (hasDerivAt_const a (Real.cos a))
  unfold a at e
  rw [Real.sin_pi_div_two] at e
  norm_num at e

theorem p4Q2PZ37BIV_sector {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (idem : ∀ i z, P i (P i z) = P i z)
    (S : Finset H) (I : Finset ℕ)
    (comm : ∀ i ∈ I, ∀ j ∈ I, ∀ z, P i (P j z) = P j (P i z)) :
    ∃ J : Finset H, S ⊆ J ∧ (∀ i ∈ I, ∀ x ∈ J, P i x ∈ J) ∧
      FiniteDimensional ℝ (Submodule.span ℝ (↑J : Set H)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨S,Finset.Subset.refl _,by simp,FiniteDimensional.span_of_finite ℝ S.finite_toSet⟩
  | @insert i I _ ih =>
    obtain ⟨J,inc,stable,_⟩ := ih (fun j hj k hk => comm j (Finset.mem_insert_of_mem hj) k
      (Finset.mem_insert_of_mem hk))
    let K := J ∪ J.image (P i)
    refine ⟨K,fun _ hx => Finset.mem_union_left _ (inc hx),?_,FiniteDimensional.span_of_finite ℝ K.finite_toSet⟩
    intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rcases Finset.mem_union.mp hx with h|h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      rw [idem]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    rcases Finset.mem_union.mp hx with h|h
    · exact Finset.mem_union_left _ (stable j hj _ h)
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    rw [comm j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (stable j hj _ hy))

theorem p4Q2PZ37BIV_orthogonal  (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (good : ∀ i, GoodV (D i) (T i)) (inv : ∀ i, Function.Involutive (T i))
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (cover : ∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2))
    (x : Lp ℝ 2 μ) (fix : ∀ i, ∀ᵐ U ∂μ, x (T i U) = x U)
    (q : condExpL2 ℝ ℝ m.property x = 0)
    (E : Submodule ℝ (Lp ℝ 2 μ)) (closed : IsClosed (E : Set (Lp ℝ 2 μ)))
    (stable : ∀ i, ∀ u ∈ E, ∀ v : Lp ℝ 2 μ, ⇑v =ᵐ[μ] ProjE b (D i) (T i) (⇑u) → v ∈ E)
    (reg : ∀ v ∈ E, (∀ i, ∀ᵐ U ∂μ, v (T i U) = v U) →
      ∃ f : Cfg → ℝ, Continuous f ∧ ⇑v =ᵐ[μ] f)
    (z : Lp ℝ 2 μ) (hz : z ∈ E) : ⟪x,z⟫_ℝ = 0 := by
  obtain ⟨P,rep,idem,sym,fixed,_⟩ := p4Q2PZ37BIE_family b μ hi D T good inv
  obtain ⟨y,L,fy,orth,_,_,lim⟩ := p4Q2PZ37BIP_strong P sym idem z
  have all (l : List ℕ) : l.foldr (fun i w => P i w) z ∈ E := by
    induction l with
    | nil => exact hz
    | cons i l ih => exact stable i _ ih _ (rep i _)
  have hy : y ∈ E := closed.mem_of_tendsto lim (Eventually.of_forall fun n => all (L n))
  have yy := fun i => (fixed i y).mp (fy i)
  have a := p4Q2PZ37BIJ_smooth b μ hi m space D T good inv A ha act cover x fix q
    (fun _ => y) (fun _ _ => yy) (reg y hy yy)
  change ‖x‖^2 + ‖y‖^2 = ‖x-y‖^2 at a
  rw [norm_sub_sq_real] at a
  have h := orth x (fun i => (fixed i x).mpr (fix i))
  rw [inner_sub_right] at h
  linarith

theorem p4Q2PZ37BIV_kernel  (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (good : ∀ i, GoodV (D i) (T i)) (inv : ∀ i, Function.Involutive (T i))
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (cover : ∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2))
    (x : Lp ℝ 2 μ) (fix : ∀ i, ∀ᵐ U ∂μ, x (T i U) = x U)
    (q : condExpL2 ℝ ℝ m.property x = 0)
    (detect : x ≠ 0 → ∃ E : Submodule ℝ (Lp ℝ 2 μ), IsClosed (E : Set (Lp ℝ 2 μ)) ∧
      (∀ i, ∀ u ∈ E, ∀ v : Lp ℝ 2 μ, ⇑v =ᵐ[μ] ProjE b (D i) (T i) (⇑u) → v ∈ E) ∧
      (∀ v ∈ E, (∀ i, ∀ᵐ U ∂μ, v (T i U) = v U) →
        ∃ f : Cfg → ℝ, Continuous f ∧ ⇑v =ᵐ[μ] f) ∧
      ∃ z ∈ E, ⟪x,z⟫_ℝ ≠ 0) : x = 0 := by
  by_contra h
  obtain ⟨E,c,s,r,z,hz,nz⟩ := detect h
  exact nz (p4Q2PZ37BIV_orthogonal b μ hi m space D T good inv A ha act cover x fix q E c s r z hz)

theorem p4Q2PZ37BIV_word  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    (x : H) (l : List ℕ) (d : ℝ)
    (cap : ∀ i ∈ l, ‖x-P i x‖ ≤ d) :
    ‖x-l.foldr (fun i z => P i z) x‖ ≤ (l.length:ℝ)*d := by
  induction l with
  | nil => simp
  | cons i l ih =>
    let z := l.foldr (fun i w => P i w) x
    have b : ‖P i (x-z)‖ ≤ ‖x-z‖ := by
      nlinarith only [p4Q2PZ37BIF_loss P sym idem (x-z) i,sq_nonneg ‖x-z-P i (x-z)‖,norm_nonneg (x-z)]
    rw [map_sub] at b
    have tri := dist_triangle x (P i x) (P i z)
    simp only [dist_eq_norm] at tri
    have a : ‖x-z‖ ≤ (l.length:ℝ)*d := ih fun k hk => cap k (List.mem_cons_of_mem _ hk)
    change ‖x-P i z‖ ≤ ((i::l).length:ℝ)*d
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [cap i (List.mem_cons_self ..)]

theorem p4Q2PZ37BIV_frame  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    (S : Finset ℕ) (ne : S.Nonempty) (N : ℕ) (x : H)
    (half : ∃ l : List ℕ, l.length ≤ N ∧ (∀ i ∈ l, i ∈ S) ∧
      ‖l.foldr (fun i z => P i z) x‖ ≤ ‖x‖/2) :
    ‖x‖^2 ≤ 4*(N:ℝ)^2*(∑ i ∈ S, ‖x-P i x‖^2) := by
  obtain ⟨l,len,inc,small⟩ := half
  obtain ⟨i,hi,best⟩ := S.exists_max_image (fun j => ‖x-P j x‖) ne
  have move := p4Q2PZ37BIV_word P sym idem x l _ (fun j hj => best j (inc j hj))
  have a := move.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr len) (norm_nonneg _))
  have tri := norm_add_le (x-l.foldr (fun i z => P i z) x) (l.foldr (fun i z => P i z) x)
  rw [sub_add_cancel] at tri
  have l1 : ‖x‖ ≤ 2*(N:ℝ)*‖x-P i x‖ := by linarith
  have l2 : ‖x-P i x‖^2 ≤ ∑ j ∈ S, ‖x-P j x‖^2 :=
    Finset.single_le_sum (f := fun j => ‖x-P j x‖^2) (fun _ _ => sq_nonneg _) hi
  refine (pow_le_pow_left₀ (norm_nonneg _) l1 2).trans ?_
  rw [mul_pow,mul_pow]
  norm_num
  exact mul_le_mul_of_nonneg_left l2 (by positivity)

local notation "Zv" => (fun g : G => Subtype.val g 0 0)
local notation "Wv" => (fun g : G => Subtype.val g 0 1)
local notation "Lv" => (fun (x y : ℂ) (t : ℝ) => x*(Real.cos t : ℂ)+y*(Real.sin t : ℂ))
local notation "Mv" => (fun (i j : ℕ) (g : G) =>
  (Zv g * star (Zv g))^i * (Wv g * star (Wv g))^j)
local notation "Dv" => (fun (i j : ℕ) (q z w : ℂ) =>
  (((((i:ℂ)+1)*z^i*(w*q))*(star w)^(j+1) +
    z^(i+1)*(((j:ℂ)+1)*(star w)^j*(-star z)*(q))) * (w^j*(star z)^i) +
    z^(i+1)*(star w)^(j+1)*(((j:ℂ)*w^(j-1)*(-z*star q))*(star z)^i +
      w^j*((i:ℂ)*(star z)^(i-1)*(star w*star q)))))

theorem p4Q2PZ37BIV_rotation (q : ℂ) (hq : q*star q = 1) (t : ℝ) :
    ∃ u : G, ∀ g : G, Zv (g*u) = Lv (Zv g) (Wv g*q) t ∧
      Wv (g*u) = Lv (Wv g) (-Zv g*star q) t := by
  let c : ℂ := Real.cos t
  let s : ℂ := Real.sin t
  have cs : c^2+s^2 = 1 := by
    unfold c s
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hc : star c = c := Complex.conj_ofReal _
  have hs : star s = s := Complex.conj_ofReal _
  change (starRingEnd ℂ) c = c at hc
  change (starRingEnd ℂ) s = s at hs
  change q*(starRingEnd ℂ) q = 1 at hq
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![c,-star q*s;q*s,c]
  have hx : X ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · apply Matrix.mem_unitaryGroup_iff'.mpr
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X,Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply,hc,hs]
      · linear_combination cs + s^2*hq
      · ring
      · ring
      · linear_combination cs + s^2*hq
    · rw [Matrix.det_fin_two]
      simp [X]
      linear_combination cs + s^2*hq
  refine ⟨⟨X,hx⟩,fun g => ?_⟩
  change (g.val*X) 0 0 = Zv g*c+Wv g*q*s ∧ (g.val*X) 0 1 = Wv g*c+ -Zv g*star q*s
  constructor <;> simp [X,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

local instance : ContinuousSMul ℝ ℂ := by
  constructor
  change Continuous (fun p : ℝ × ℂ => p.1 • p.2)
  simp only [Complex.real_smul]
  fun_prop

theorem p4Q2PZ37BIV_diff (F D : ℝ → G → ℂ)
    (cf : ∀ t, Continuous (F t)) (cd : Continuous (fun p : ℝ × G => D p.1 p.2))
    (hd : ∀ g t, HasDerivAt (fun s => F s g) (D t g) t)
    (fixed : ∀ t, (∫ g, F t g ∂DH) = ∫ g, F 0 g ∂DH) :
    (∫ g, D 0 g ∂DH) = 0 := by
  have hs : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1) |>.prod
    (isCompact_univ : IsCompact (Set.univ : Set G))).exists_bound_of_continuousOn cd.continuousOn
  have bound (g : G) (t : ℝ) (ht : t ∈ Set.Ioo (-1:ℝ) 1) : ‖D t g‖ ≤ C :=
    hC (t,g) ⟨⟨ht.1.le,ht.2.le⟩,Set.mem_univ _⟩
  have c0 : Continuous (D 0) := cd.comp (continuous_const.prodMk continuous_id)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := DH) (F := F) (F' := D) (bound := fun _ => C) hs
    (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    ((cf 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    c0.aestronglyMeasurable (Eventually.of_forall bound)
    (integrable_const C) (Eventually.of_forall fun g t _ => hd g t)).2
  exact h.unique ((hasDerivAt_const (0:ℝ) (∫ g, F 0 g ∂DH)).congr_of_eventuallyEq
    (Eventually.of_forall fixed))

theorem p4Q2PZ37BIV_ward (i j : ℕ) (q : ℂ) (hq : q*star q = 1) :
    (∫ g : G, Dv i j q (Zv g) (Wv g) ∂DH) = 0 := by
  let F := fun (t : ℝ) (g : G) => ((Lv (Zv g) (Wv g*q) t)^(i+1)*(Lv (star (Wv g)) (-star (Zv g)*q) t)^(j+1))*((Lv (Wv g) (-Zv g*star q) t)^j*(Lv (star (Zv g)) (star (Wv g)*star q) t)^i)
  let D := fun (t : ℝ) (g : G) =>
    (((((i+1):ℕ) : ℂ) * (Lv (Zv g) (Wv g*q) t)^((i+1)-1) * (Zv g * (-(Real.sin t : ℂ)) + (Wv g*q) * (Real.cos t : ℂ)))*(Lv (star (Wv g)) (-star (Zv g)*q) t)^(j+1) + (Lv (Zv g) (Wv g*q) t)^(i+1)*((((j+1):ℕ) : ℂ) * (Lv (star (Wv g)) (-star (Zv g)*q) t)^((j+1)-1) * (star (Wv g) * (-(Real.sin t : ℂ)) + (-star (Zv g)*q) * (Real.cos t : ℂ))))*
      ((Lv (Wv g) (-Zv g*star q) t)^j*(Lv (star (Zv g)) (star (Wv g)*star q) t)^i) +
    ((Lv (Zv g) (Wv g*q) t)^(i+1)*(Lv (star (Wv g)) (-star (Zv g)*q) t)^(j+1))*
      ((((j:ℕ) : ℂ) * (Lv (Wv g) (-Zv g*star q) t)^(j-1) * (Wv g * (-(Real.sin t : ℂ)) + (-Zv g*star q) * (Real.cos t : ℂ)))*(Lv (star (Zv g)) (star (Wv g)*star q) t)^i + (Lv (Wv g) (-Zv g*star q) t)^j*(((i:ℕ) : ℂ) * (Lv (star (Zv g)) (star (Wv g)*star q) t)^(i-1) * (star (Zv g) * (-(Real.sin t : ℂ)) + (star (Wv g)*star q) * (Real.cos t : ℂ))))
  have coord (k : Fin 2) : Continuous (fun g : G => g.val 0 k) :=
    (continuous_apply k).comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
  have cz : Continuous Zv := coord 0
  have cw : Continuous Wv := coord 1
  have cF : Continuous (fun p : ℝ × ℂ × ℂ => ((Lv (p.2.1) (p.2.2*q) p.1)^(i+1)*(Lv (star (p.2.2)) (-star (p.2.1)*q) p.1)^(j+1))*((Lv (p.2.2) (-p.2.1*star q) p.1)^j*(Lv (star (p.2.1)) (star (p.2.2)*star q) p.1)^i)) := by
    dsimp only
    fun_prop
  have cD : Continuous (fun p : ℝ × ℂ × ℂ => (((((i+1):ℕ) : ℂ) * (Lv (p.2.1) (p.2.2*q) p.1)^((i+1)-1) * (p.2.1 * (-(Real.sin p.1 : ℂ)) + (p.2.2*q) * (Real.cos p.1 : ℂ)))*(Lv (star (p.2.2)) (-star (p.2.1)*q) p.1)^(j+1) + (Lv (p.2.1) (p.2.2*q) p.1)^(i+1)*((((j+1):ℕ) : ℂ) * (Lv (star (p.2.2)) (-star (p.2.1)*q) p.1)^((j+1)-1) * (star (p.2.2) * (-(Real.sin p.1 : ℂ)) + (-star (p.2.1)*q) * (Real.cos p.1 : ℂ))))*
      ((Lv (p.2.2) (-p.2.1*star q) p.1)^j*(Lv (star (p.2.1)) (star (p.2.2)*star q) p.1)^i) +
    ((Lv (p.2.1) (p.2.2*q) p.1)^(i+1)*(Lv (star (p.2.2)) (-star (p.2.1)*q) p.1)^(j+1))*
      ((((j:ℕ) : ℂ) * (Lv (p.2.2) (-p.2.1*star q) p.1)^(j-1) * (p.2.2 * (-(Real.sin p.1 : ℂ)) + (-p.2.1*star q) * (Real.cos p.1 : ℂ)))*(Lv (star (p.2.1)) (star (p.2.2)*star q) p.1)^i + (Lv (p.2.2) (-p.2.1*star q) p.1)^j*(((i:ℕ) : ℂ) * (Lv (star (p.2.1)) (star (p.2.2)*star q) p.1)^(i-1) * (star (p.2.1) * (-(Real.sin p.1 : ℂ)) + (star (p.2.2)*star q) * (Real.cos p.1 : ℂ))))) := by
    dsimp only
    fun_prop
  have xy := cz.prodMk cw
  have cf (t : ℝ) : Continuous (F t) := by
    have ha := (continuous_const : Continuous (fun _ : G => t)).prodMk xy
    have h := cF.comp ha
    exact h
  have cd : Continuous (fun p : ℝ × G => D p.1 p.2) := by
    have ht : Continuous (fun p : ℝ × G => p.1) := continuous_fst
    have hg : Continuous (fun p : ℝ × G => p.2) := continuous_snd
    have ha := ht.prodMk (xy.comp hg)
    have h := cD.comp ha
    exact h
  have hd (g : G) (t : ℝ) : HasDerivAt (fun r => F r g) (D t g) t := by
    have rot (x y : ℂ) : HasDerivAt (Lv x y)
        (x * (-(Real.sin t : ℂ)) + y * (Real.cos t : ℂ)) t := by
      simpa only [Complex.ofReal_neg] using
        (((Real.hasDerivAt_cos t).ofReal_comp.const_mul x).add
          ((Real.hasDerivAt_sin t).ofReal_comp.const_mul y))
    exact (((rot (Zv g) (Wv g*q)).pow (i+1)).mul
      ((rot (star (Wv g)) (-star (Zv g)*q)).pow (j+1))).mul
        (((rot (Wv g) (-Zv g*star q)).pow j).mul ((rot (star (Zv g)) (star (Wv g)*star q)).pow i))
  have fixed (t) : (∫ g, F t g ∂DH) = ∫ g, F 0 g ∂DH := by
    obtain ⟨u,eq⟩ := p4Q2PZ37BIV_rotation q hq t
    have mp : MeasurePreserving (fun y => y*u) DH DH := by
      simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 u
    have e := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable (cf 0).stronglyMeasurable
    rw [mp.map_eq] at e
    refine Eq.trans ?_ e.symm
    apply integral_congr_ae
    refine Eventually.of_forall fun g => ?_
    change F t g = F 0 (g*u)
    unfold F
    rw [(eq g).1,(eq g).2]
    simp only [Real.cos_zero,Real.sin_zero,Complex.ofReal_one,Complex.ofReal_zero,
      mul_one,mul_zero,add_zero,Complex.star_def,map_add,map_mul,map_neg,
      Complex.conj_ofReal,Complex.conj_conj]
  have eq := p4Q2PZ37BIV_diff F D cf cd hd fixed
  refine Eq.trans ?_ eq
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only [D]
  simp only [Real.cos_zero,Real.sin_zero,Complex.ofReal_one,Complex.ofReal_zero,
    mul_one,mul_zero,add_zero,neg_zero,zero_add,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  ring

theorem p4Q2PZ37BIV_balance (i j : ℕ) :
    ((i:ℂ)+1)*(∫ g, Mv i (j+1) g ∂DH) = ((j:ℂ)+1)*(∫ g, Mv (i+1) j g ∂DH) := by
  have c (k : Fin 2) : Continuous (fun g : G => Subtype.val g 0 k) :=
    (continuous_apply k).comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
  have m (i j : ℕ) : Integrable (Mv i j) DH :=
    (((c 0).mul (c 0).star).pow i |>.mul (((c 1).mul (c 1).star).pow j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let d := fun (q : ℂ) (g : G) => Dv i j q (Zv g) (Wv g)
  have idg (q : ℂ) : Integrable (d q) DH := by
    have dc : Continuous (fun p : ℂ × ℂ => Dv i j q p.1 p.2) := by
      dsimp only
      fun_prop
    have pair := (c 0).prodMk (c 1)
    have cont := dc.comp pair
    have co : Continuous (d q) := cont
    exact co.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a : (∫ g, d 1 g ∂DH) = 0 := p4Q2PZ37BIV_ward i j 1 (by simp)
  have b : (∫ g, d Complex.I g ∂DH) = 0 := p4Q2PZ37BIV_ward i j Complex.I (by simp)
  have e : (∫ g, d 1 g - Complex.I * d Complex.I g ∂DH) =
      ∫ g, 2 * (((i:ℂ)+1)*Mv i (j+1) g - ((j:ℂ)+1)*Mv (i+1) j g) ∂DH := by
    apply integral_congr_ae
    refine Eventually.of_forall fun g => ?_
    unfold d
    simp only [Complex.star_def,map_one,Complex.conj_I,mul_pow,pow_succ]
    ring_nf
    simp [Complex.I_sq]
    ring
  have pull (r : ℂ) (f : G → ℂ) :
      (∫ g, r * f g ∂DH) = r * ∫ g, f g ∂DH := by
    change (∫ g, r • f g ∂DH) = r • ∫ g, f g ∂DH
    rw [integral_smul]
  rw [integral_sub (idg 1) ((idg Complex.I).const_mul Complex.I),pull,
    a,b,pull,integral_sub ((m i (j+1)).const_mul _) ((m (i+1) j).const_mul _),
    pull,pull] at e
  linear_combination (-1/2 : ℂ) * e

theorem p4Q2PZ37BIV_norm (i j : ℕ) :
    ((i+j+1).factorial : ℂ)*(∫ g, Mv i j g ∂DH) = (i.factorial : ℂ)*j.factorial := by
  exact p4Q2PZ37BIU_moments p4Q2PZ37BIV_balance i j

local notation "RateBIV" => (fun (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) (V : Cfg) =>
  RatioX b D T V/(1+RatioX b D T V))

theorem p4Q2PZ37BIV_signed (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T) (it : Function.Involutive T)
    (x y : Lp ℝ 2 μ) (step : ⇑y =ᵐ[μ] ProjE b D T (⇑x)) :
    (∫ V, RateBIV b D T V * (x V)^2 ∂μ) -
      (∫ V, RateBIV b D T V * (x V*x (T V)) ∂μ) = ‖x-y‖^2 := by
  let r := RatioX b D T
  obtain ⟨cr,pos⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  have mx : Measurable (⇑x) := (Lp.stronglyMeasurable x).measurable
  have xt := p4Q2PZ37BHE_L2 b μ hi D T ht it (⇑x) mx (Lp.memLp x)
  have ii : Integrable (fun U => (x U-x (T U))^2) μ := ((Lp.memLp x).sub xt).integrable_sq
  let a := fun U => r U/(1+r U)
  have ca : Continuous a := cr.div (continuous_const.add cr) (fun U => (add_pos zero_lt_one (pos U)).ne')
  have ix := (Lp.memLp x).integrable_sq
  have cross : Integrable (fun V => x V*x (T V)) μ := by
    refine (((ix.add xt.integrable_sq).sub ii).div_const 2).congr (Eventually.of_forall fun V => ?_)
    change (x V^2+x (T V)^2-(x V-x (T V))^2)/2 = x V*x (T V)
    ring
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn ca.continuousOn
  have mul (f : Cfg → ℝ) (h : Integrable f μ) : Integrable (fun V => a V*f V) μ :=
    h.bdd_mul ca.aestronglyMeasurable (Eventually.of_forall fun U => hC U (Set.mem_univ _))
  have u : Integrable (fun V => a V*x V^2) μ := mul _ ix
  have v := mul _ cross
  obtain ⟨eq,loss⟩ := p4Q2PZ37BIT_drift b μ hi D T ht it x y step
  rw [← loss,← eq]
  change (∫ V, a V*x V^2 ∂μ) - (∫ V, a V*(x V*x (T V)) ∂μ) =
    ∫ V, x V*(a V*(x V-x (T V))) ∂μ
  rw [← integral_sub u v]
  apply integral_congr_ae
  refine Eventually.of_forall fun V => ?_
  dsimp only
  ring

theorem p4Q2PZ37BIV_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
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
        (t o+t (σ o))/2 ≤ (∫ V, RateBIV (β n) (L (w N)) (T (w N)) V * (x N V)^2 ∂(μ n)) -
          (∫ V, RateBIV (β n) (L (w N)) (T (w N)) V * (x N V*x N (T (w N) V)) ∂(μ n))) ∧
          ((NodesI S p u v).card : ℝ)*Real.exp (-δ)*(1024*(4*CN)) ≤ (β n)^2*(a n*C*DecayX l (i n) m (a n))) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BIU_spatial β μ hi s i F b a m C A L B hL cap hm hC ha scale large mix far stat ?_
  filter_upwards [near] with n h
  intro l hl dec
  obtain ⟨S,p,u,v,w,time,err,k,δ,bd,cap'⟩ := h l hl dec
  refine ⟨S,p,u,v,w,time,err,k,δ,?_,cap'⟩
  intro z hz
  obtain ⟨J,t,flow,code,state,step,start,advance,last,σ,stable,rev,each⟩ := bd z hz
  refine ⟨J,t,flow,code,state,step,start,advance,last,σ,stable,rev,?_⟩
  intro o ho
  rcases each o ho with neg|⟨L,T,x,q,N,good,inv,initial,path,gap,pair⟩
  · exact Or.inl neg
  refine Or.inr ⟨L,T,x,q,N,good,inv,initial,path,gap,?_⟩
  have dr := p4Q2PZ37BIV_signed (β n) (μ n) (hi n) (L (q N)) (T (q N))
    (good _) (inv _) (x N) (x (N+1)) (path N le_rfl)
  have ex := p4Q2PZ37BIU_exchange (β n) (μ n) (hi n) (L (q N)) (T (q N))
    (good _) (inv _) (x N) (x (N+1)) (path N le_rfl)
  rw [ex]
  exact mul_le_mul_of_nonneg_left (pair.trans_eq dr) (by norm_num)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_faces
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_sector
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_rotation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_diff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_ward
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_signed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIV_spatial
