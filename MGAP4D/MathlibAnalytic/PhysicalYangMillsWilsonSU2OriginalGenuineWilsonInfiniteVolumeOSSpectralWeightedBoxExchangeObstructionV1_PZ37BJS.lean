import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralBoxExchangeObstructionV1_PZ37BJR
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
local instance bjsProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "PointM" => (fun (z : Site) (i : Ix) => z + CentreL i)
local notation "FlipM" => (fun i : Ix => PermZ SwitchV i)
local notation "FixM" => (fun (A : Set Site) (g : Equiv.Perm Site) => Set.EqOn g id (Aᶜ))
local notation "StarM" => (fun z : Site => Set.range (PointM z))

local notation "PartM" => (fun (F : Finset ℕ) (b : ℕ → ℕ) (k : ℕ) =>
  Finset.filter (fun i => b i = k) F)
local notation "SumM" => (fun {H : Type} [AddCommMonoid H] (F : Finset ℕ) (b : ℕ → ℕ)
    (r : ℕ → H) (k : ℕ) => ∑ i ∈ PartM F b k, r i)
local notation "FluxM" => (fun (w : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (i j : ℕ) =>
  A i j*w i - A j i*w j)

local notation "EvenN" => (fun (n : ℕ) (d : Fin 4) => ite (d = 1) ((2:ℤ)*n) 0)
local notation "OddN" => (fun (n : ℕ) (d : Fin 4) => ite (d = 1) ((2:ℤ)*n+1) 0)
local notation "EdgeN" => (fun n : ℕ => ((EvenN n,0) : IE))
local notation "ReflN" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →ₗ[ℝ] H) (x : H) => (2:ℝ) • P x - x)

local notation "RampN" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (n : ℕ) => ∑ i ∈ Finset.range (n+1), (2*(i:ℝ)) • X i)

local notation "SideO" => (fun n : ℕ => PointM (EvenN n) (1,true))
local notation "StarO" => (fun (z : ℕ ≃ Site) (n : ℕ) (j : Ix) => Equiv.symm z (PointM (EvenN n) j))

local notation "LinO" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (F : Finset ℕ) (c : ℕ → ℝ) => ∑ i ∈ F, c i • X i)

local notation "DirP" => (fun a : Fin 4 => ((ite (Fin.val a < 2) 1 2, decide (Fin.val a % 2 = 0)) : Ix))
local notation "RayP" => (fun (z : ℕ ≃ Site) (a : Fin 4) (n : ℕ) => StarO z n (DirP a))

local notation "AvgQ" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (n : ℕ) => (1 / ((n:ℝ)+1)) • ∑ j ∈ Finset.range (n+1), X j)

local notation "VecR" => (fun (x y z : ℤ) (d : Fin 4) =>
  ite (d = 0) (0:ℤ) (ite (d = 1) x (ite (d = 2) y z)))
local notation "PutR" => (fun (a : Fin 3) (x u v : ℤ) =>
  ite (a = 0) (VecR x (2*u) (2*v)) (ite (a = 1) (VecR (2*u) x (2*v)) (VecR (2*u) (2*v) x)))
local notation "CtrR" => (fun (a : Fin 3) (t u v : ℤ) => PutR a (2*t-1) u v)
local notation "TileR" => (fun (N : ℕ) (p : Site) =>
  ∃ i j k : Fin N, p = VecR (2*(i:ℤ)) (2*(j:ℤ)) (2*(k:ℤ)))
local notation "HitR" => (fun (N : ℕ) (z p : Site) => TileR N p ∧ (p,(0:Fin 4)) ∈ ZoneZ z)
local notation "InR" => (fun (N : ℕ) (x : Fin 3 × Fin (N-1) × Fin N × Fin N) =>
  CtrR (Prod.fst x) ((Fin.val (Prod.fst (Prod.snd x)) : ℤ)+1)
    (Fin.val (Prod.fst (Prod.snd (Prod.snd x)))) (Fin.val (Prod.snd (Prod.snd (Prod.snd x)))))
local notation "OutR" => (fun (N : ℕ) (x : Fin 3 × Bool × Fin N × Fin N) =>
  CtrR (Prod.fst x) (ite (Prod.fst (Prod.snd x) = true) (N:ℤ) 0)
    (Fin.val (Prod.fst (Prod.snd (Prod.snd x)))) (Fin.val (Prod.snd (Prod.snd (Prod.snd x)))))

local notation "GridR" => (fun N : ℕ => Finset.image
  (fun x : Fin N × Fin N × Fin N => VecR (2*(Fin.val (Prod.fst x):ℤ))
    (2*(Fin.val (Prod.fst (Prod.snd x)):ℤ)) (2*(Fin.val (Prod.snd (Prod.snd x)):ℤ))) Finset.univ)

local notation "AtR" => (fun (z : Site) (i : Ix) => ShiftBiz z (MidZ i))

local notation "CutR" => (fun (N : ℕ) (z : Site) =>
  Finset.filter (fun p : Site => (p,(0:Fin 4)) ∈ ZoneZ z) (GridR N))


local notation "SingleR" => (fun (w : Obs) (f : C(G,ℝ)) (p : Site) =>
  (ContinuousMap.mk (fun U => w U * f (U (p,0))) (Continuous.mul (ContinuousMap.continuous w)
    (Continuous.comp (ContinuousMap.continuous f) (continuous_apply (p,(0:Fin 4))))) : Obs))


local notation "SumR" => (fun (N : ℕ) (w : Obs) (f : C(G,ℝ)) =>
  ∑ p ∈ GridR N, SingleR w f p)


local notation "WtS" => (fun (b : ℝ) (p : Site) => IW b {(p,(0:Fin 4))})
local notation "LoS" => (fun b : ℝ => Real.exp (-(48*|b|)))

theorem p4Q2PZ37BJS_range (D : Finset IE) (U : Cfg) :
    0 ≤ Act (Inc D) U ∧ Act (Inc D) U ≤ 48*D.card := by
  have cnt : (Inc D).card ≤ D.card * 24 := by
    unfold p4Q2PZ37AYE_incident
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _e ∈ D, 24 := by
        apply Finset.sum_le_sum
        intro e _
        exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          (show (Finset.univ : Finset (PlanesD × Fin 4)).card ≤ 24 by decide +kernel))
      _ = _ := by simp
  have he (x : G) : specialUnitaryWilsonPlaquetteEnergy 2 x = 1 - chi x := by
    rw [(p4Q2PZ37BCO_character x 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  have bd (V : Cfg) : 0 ≤ Act (Inc D) V ∧ Act (Inc D) V ≤ 48*D.card := by
    unfold p4Q2PZ37AYE_action
    simp only [he]
    constructor
    · exact Finset.sum_nonneg fun p _ => sub_nonneg.mpr (abs_le.mp (p4Q2PZ37AWJ_char_abs _)).2
    calc
      _ ≤ ∑ _p ∈ Inc D, (2:ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        linarith only [(abs_le.mp (p4Q2PZ37AWJ_char_abs (IH V p))).1]
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have h : ((Inc D).card : ℝ) ≤ D.card * (24:ℝ) := by exact_mod_cast cnt
        linarith
  exact bd U

theorem p4Q2PZ37BJS_weights (b : ℝ) (p : Site) (U : Cfg) :
    LoS b ≤ WtS b p U ∧ LoS b ≤ (WtS b p U)⁻¹ := by
  let D : Finset IE := {(p,0)}
  obtain ⟨a,c⟩ := p4Q2PZ37BJS_range D U
  have d : Act (Inc D) U ≤ 48 := by simpa [D] using c
  have h : |(-b)*Act (Inc D) U| ≤ 48*|b| := by
    rw [abs_mul,abs_neg,abs_of_nonneg a,mul_comm]
    exact mul_le_mul_of_nonneg_right d (abs_nonneg _)
  change _ ≤ Real.exp (-b*Act (Inc D) U) ∧ _ ≤ (Real.exp (-b*Act (Inc D) U))⁻¹
  rw [← Real.exp_neg,Real.exp_le_exp,Real.exp_le_exp]
  exact ⟨(abs_le.mp h).1,neg_le_neg (abs_le.mp h).2⟩

theorem p4Q2PZ37BJS_even (N : ℕ) (p : Site) (hp : p ∈ GridR N) (d : Fin 4) :
    ∃ x : ℤ, p d = 2*x := by
  obtain ⟨i,j,k,rfl⟩ := ((p4Q2PZ37BJR_grid N).2 p).mp hp
  fin_cases d
  · exact ⟨0,by norm_num⟩
  · exact ⟨i,rfl⟩
  · exact ⟨j,rfl⟩
  · exact ⟨k,rfl⟩

theorem p4Q2PZ37BJS_separate (N : ℕ) (p q : Site) (hp : p ∈ GridR N) (hq : q ∈ GridR N)
    (s : IP) (i j : Fin 4) (e : IR s i = (p,0)) (f : IR s j = (q,0)) : p = q := by
  let d := s.2.val.2
  have nd : d ≠ 0 := (show ∀ r : PlanesD, r.val.2 ≠ 0 by decide +kernel) s.2
  have alt (k : Fin 4) (x : Site) (g : IR s k = (x,0)) :
      x = s.1 ∨ x = integerHypercubicShift s.1 d := by
    fin_cases k <;> simp [integerHypercubicPlaquetteBoundaryEdge,integerHypercubicPlaquetteFirstAxis,
      integerHypercubicPlaquetteSecondAxis,show s.2.val.2 ≠ 0 from nd] at g <;>
      first | exact Or.inl g.1.symm | exact Or.inr g.1.symm
  obtain ⟨u,hu⟩ := p4Q2PZ37BJS_even N p hp d
  obtain ⟨v,hv⟩ := p4Q2PZ37BJS_even N q hq d
  have step : integerHypercubicShift s.1 d d = s.1 d + 1 := by
    simp [integerHypercubicShift,integerHypercubicUnit]
  rcases alt i p e with r|r <;> rcases alt j q f with t|t <;>
    rw [r] at hu <;> rw [t] at hv <;> first | exact r.trans t.symm | omega

theorem p4Q2PZ37BJS_local (b : ℝ) (N : ℕ) (p q : Site) (hp : p ∈ GridR N) (hq : q ∈ GridR N)
    (ne : q ≠ p) (U V : Cfg) (same : ∀ l : IE, l ≠ (p,0) → U l = V l) :
    WtS b q U = WtS b q V := by
  change IW b {(q,0)} U = IW b {(q,0)} V
  unfold p4Q2PZ37AYF_weight p4Q2PZ37AYE_action
  congr 2
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨l,hl,i,e⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hs
  have h (j : Fin 4) : U (IR s j) = V (IR s j) :=
    same _ (fun f => ne (p4Q2PZ37BJS_separate N q p hq hp s i j
      (e.trans (Finset.mem_singleton.mp hl)) f))
  simp only [p4Q2PZ37AYE_holonomy,h]

local notation "TestS" => (fun (b : ℝ) (p : Site) (f : C(G,ℝ)) =>
  (ContinuousMap.mk (fun U : Cfg => f (U (p,0)) / WtS b p U)
    (Continuous.div (Continuous.comp (ContinuousMap.continuous f) (continuous_apply (p,(0:Fin 4))))
      (p4Q2PZ37AYF_weight_cont b {(p,0)}) (fun U => Real.exp_ne_zero (-b * Act (Inc {(p,0)}) U))) : Obs))
local notation "ScoreS" => (fun (b : ℝ) (w : Obs) (f : C(G,ℝ)) (p : Site) => w * TestS b p f)

theorem p4Q2PZ37BJS_cancel (b : ℝ) (p : Site) (f : C(G,ℝ)) (U : Cfg) :
    RefJ b {(p,0)} (TestS b p f) U =
      (∫ g, f g ∂DH) * RefJ b {(p,0)} (TestS b p 1) U := by
  let D : Finset IE := {(p,0)}
  have aux (g : C(G,ℝ)) : RefJ b D (TestS b p g) U =
      (∫ y, g y ∂DH) / Av D (IW b D) U := by
    change (∫ V, TestS b p g V ∂Single b D U) = _
    rw [p4Q2PZ37AYY_single_expectation b D U _ (TestS b p g).continuous]
    have eq : (fun V => TestS b p g V * IW b D V) = fun V => g (V (p,0)) :=
      funext fun V => div_mul_cancel₀ _ (show IW b D V ≠ 0 from (Real.exp_pos _).ne')
    unfold p4Q2PZ37AYF_conditional
    rw [eq]
    have a := p4Q2PZ37BJR_refresh (p,0) g U
    change (∫ V, g (V (p,0)) ∂Single 0 D U) = _ at a
    have cs : Continuous (fun V : Cfg => g (V (p,0))) := g.continuous.comp (continuous_apply _)
    rw [p4Q2PZ37AYY_single_expectation 0 D U _ cs] at a
    unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYF_average at a
    letI : IsProbabilityMeasure (HaarU D) := by
      change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
      infer_instance
    simp only [p4Q2PZ37AYF_weight,neg_zero,zero_mul,Real.exp_zero,mul_one,integral_const,
      probReal_univ,one_smul,div_one] at a
    exact congrArg (fun x : ℝ => x / Av D (IW b D) U) a
  rw [aux f,aux 1]
  simp [div_eq_mul_inv]

theorem p4Q2PZ37BJS_moment (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (p : Site) (h : Cfg → ℝ) (mh : Measurable h) (ih : Integrable h μ)
    (ex : ∀ U V : Cfg, (∀ l : IE, l ≠ (p,0) → U l = V l) → h U = h V)
    (f : C(G,ℝ)) :
    (∫ U, h U * (f (U (p,0))/WtS b p U) ∂μ) =
      (∫ U, h U * (1/WtS b p U) ∂μ) * (∫ g, f g ∂DH) := by
  have aux := p4Q2PZ37BJA_refresh b μ {(p,0)} (hi _) h mh ih
    (fun U V e => ex U V fun l hl => e l (by simpa using hl))
  refine (aux (TestS b p f)).trans ?_
  change _ = (∫ U, h U * TestS b p 1 U ∂μ) * _
  rw [aux (TestS b p 1),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with U
  rw [p4Q2PZ37BJS_cancel]
  ring

theorem p4Q2PZ37BJS_orth (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (w : Obs) (hw : ∀ U V : Cfg, HideE U = HideE V → w U = w V)
    (f : C(G,ℝ)) (hf : (∫ g, f g ∂DH) = 0) (p : Site) :
    condExpL2 ℝ ℝ m.property (I2[μ] (ScoreS b w f p)) = 0 := by
  let x := I2[μ] (ScoreS b w f p)
  let g := condExpL2 ℝ ℝ m.property x
  have sm : AEStronglyMeasurable[m.val] (⇑g.val) μ := g.property
  obtain ⟨h,mh,eh⟩ := sm
  have k : Measurable[m.val] h := mh.measurable
  have meas : Measurable h := k.mono m.property le_rfl
  rw [space] at k
  have ih : Integrable h μ := ((Lp.memLp g.val).integrable (by norm_num)).congr eh
  have int : Integrable (fun U => w U*h U) μ :=
    ih.bdd_mul w.continuous.aestronglyMeasurable
      (show ∀ᵐ U ∂μ, ‖w U‖ ≤ ‖w‖ from Eventually.of_forall fun U => w.norm_coe_le_norm U)
  have ext (U V : Cfg) (e : ∀ l : IE, l ≠ (p,0) → U l = V l) :
      w U*h U = w V*h V := by
    have a : HideE U = HideE V := by
      funext l
      by_cases hl : l.2 = 0
      · simp [hl]
      simp only [if_neg hl,e l (fun t => hl (congrArg Prod.snd t))]
    obtain ⟨s,_,hs⟩ := k (measurableSet_singleton (h U))
    have q : U ∈ HideE ⁻¹' s := by rw [hs]; exact rfl
    have r : V ∈ HideE ⁻¹' s := by change HideE V ∈ s; rw [← a]; exact q
    rw [hs] at r
    change h V = h U at r
    rw [r,hw U V a]
  have z := p4Q2PZ37BJS_moment b μ hi p _ (w.continuous.measurable.mul meas) int ext f
  rw [hf,mul_zero] at z
  have e := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property x g.val g.property
  change ⟪g.val,g.val⟫_ℝ = ⟪x,g.val⟫_ℝ at e
  have aux : ⟪x,g.val⟫_ℝ = 0 := by
    rw [MeasureTheory.L2.inner_def,← z]
    apply integral_congr_ae
    filter_upwards [eh,ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ)
      (ScoreS b w f p)] with U a bb
    change g.val U * x U = w U*h U*(f (U (p,0))/WtS b p U)
    change x U = w U*(f (U (p,0))/WtS b p U) at bb
    rw [a,bb]
    ring
  exact Subtype.ext (show g.val = 0 from inner_self_eq_zero.mp (e.trans aux))


theorem p4Q2PZ37BJS_off (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (w : Obs) (hw : ∀ U V : Cfg, HideE U = HideE V → w U = w V)
    (f : C(G,ℝ)) (hf : (∫ g, f g ∂DH) = 0) (p : Site) (u : Obs)
    (ex : ∀ U V : Cfg, (∀ l : IE, l ≠ (p,0) → U l = V l) → u U = u V) :
    ⟪I2[μ] (ScoreS b w f p),I2[μ] u⟫_ℝ = 0 := by
  have c := w.continuous.mul u.continuous
  have a := p4Q2PZ37BJS_moment b μ hi p _ c.measurable (p4Q2PZ37BHD_int μ _ c)
    (fun U V e => by
      have d : HideE U = HideE V := by
        funext l
        by_cases hl : l.2 = 0
        · simp [hl]
        simp only [if_neg hl,e l (fun t => hl (congrArg Prod.snd t))]
      change w U*u U = w V*u V
      rw [hw _ _ d,ex _ _ e]) f
  rw [hf,mul_zero] at a
  rw [p4Q2PZ37BJR_inner,← a]
  apply integral_congr_ae
  filter_upwards with U
  change w U*(f (U (p,0))/WtS b p U)*u U = w U*u U*(f (U (p,0))/WtS b p U)
  ring

theorem p4Q2PZ37BJS_diag (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (w : Obs) (hw : ∀ U V : Cfg, HideE U = HideE V → w U = w V)
    (f : C(G,ℝ)) (p : Site) :
    LoS b * ((∫ U, (w U)^2 ∂μ) * (∫ g, (f g)^2 ∂DH)) ≤
      ⟪I2[μ] (ScoreS b w f p),I2[μ] (SingleR w f p)⟫_ℝ ∧
    LoS b * ⟪I2[μ] (ScoreS b w f p),I2[μ] (ScoreS b w f p)⟫_ℝ ≤
      ⟪I2[μ] (ScoreS b w f p),I2[μ] (SingleR w f p)⟫_ℝ := by
  have c := w.continuous.pow 2
  have a := p4Q2PZ37BJS_moment b μ hi p _ c.measurable (p4Q2PZ37BHD_int μ _ c)
    (fun U V e => by
      apply congrArg (fun x : ℝ => x^2)
      apply hw
      funext l
      by_cases hl : l.2 = 0
      · simp [hl]
      simp only [if_neg hl,e l (fun t => hl (congrArg Prod.snd t))])
    (⟨fun g => (f g)^2,f.continuous.pow 2⟩ : C(G,ℝ))
  rw [p4Q2PZ37BJR_inner,p4Q2PZ37BJR_inner]
  constructor
  · rw [← mul_assoc]
    have t : LoS b * (∫ U, (w U)^2 ∂μ) ≤ ∫ U, (w U)^2*(1/WtS b p U) ∂μ := by
      rw [← integral_const_mul]
      have cw : Continuous (fun U => (w U)^2*(1/WtS b p U)) :=
        c.mul (continuous_const.div (p4Q2PZ37AYF_weight_cont b {(p,0)}) (fun _ => (Real.exp_pos _).ne'))
      refine integral_mono ((p4Q2PZ37BHD_int μ _ c).const_mul _) (p4Q2PZ37BHD_int μ _ cw) ?_
      intro U
      change LoS b * (w U)^2 ≤ (w U)^2*(1/WtS b p U)
      rw [one_div,mul_comm]
      exact mul_le_mul_of_nonneg_left (p4Q2PZ37BJS_weights b p U).2 (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_right t (integral_nonneg fun g => sq_nonneg (f g))).trans (le_of_eq ?_)
    refine a.symm.trans ?_
    apply integral_congr_ae
    filter_upwards with U
    change (w U)^2*((f (U (p,0)))^2/WtS b p U) =
      w U*(f (U (p,0))/WtS b p U)*(w U*f (U (p,0)))
    ring
  · rw [← integral_const_mul]
    let y := ScoreS b w f p
    let x := SingleR w f p
    refine integral_mono ((p4Q2PZ37BHD_int μ _ (y.continuous.mul y.continuous)).const_mul _)
      (p4Q2PZ37BHD_int μ _ (y.continuous.mul x.continuous)) ?_
    intro U
    change LoS b*(y U*y U) ≤ y U*x U
    have e : x U = y U*WtS b p U := by
      change w U*f (U (p,0)) = w U*(f (U (p,0))/WtS b p U)*WtS b p U
      rw [mul_assoc,div_mul_cancel₀ _ (show WtS b p U ≠ 0 from (Real.exp_pos _).ne')]
    rw [e,← mul_assoc (y U) (y U),mul_comm (LoS b)]
    exact mul_le_mul_of_nonneg_left (p4Q2PZ37BJS_weights b p U).1 (mul_self_nonneg _)

theorem p4Q2PZ37BJS_dual {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (c A : ℝ) (hc : 0 < c) (ha : c*A ≤ ⟪y,x⟫_ℝ)
    (hy : c*⟪y,y⟫_ℝ ≤ ⟪y,x⟫_ℝ) : c^2*A ≤ ‖x‖^2 := by
  have h : 0 ≤ ⟪x-c • y,x-c • y⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; positivity
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm y x,real_inner_self_eq_norm_sq] at h
  linarith only [h,mul_le_mul_of_nonneg_left ha hc.le,mul_le_mul_of_nonneg_left hy hc.le]

theorem p4Q2PZ37BJS_variance (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (w : Obs) (hw : ∀ U V : Cfg, HideE U = HideE V → w U = w V)
    (f : C(G,ℝ)) (hf : (∫ g, f g ∂DH) = 0) (N : ℕ)
    (g : lpMeas ℝ ℝ m.val 2 μ) :
    (LoS b)^2*((GridR N).card * ((∫ U, (w U)^2 ∂μ) * (∫ a, (f a)^2 ∂DH))) ≤
      ‖I2[μ] (SumR N w f)-g.val‖^2 := by
  let S := GridR N
  let X := fun p => I2[μ] (SingleR w f p)
  let Y := fun p => I2[μ] (ScoreS b w f p)
  have row (p : Site) (hp : p ∈ S) :
      ⟪Y p,(∑ q ∈ S, X q)-g.val⟫_ℝ = ⟪Y p,X p⟫_ℝ ∧
      ⟪Y p,∑ q ∈ S, Y q⟫_ℝ = ⟪Y p,Y p⟫_ℝ := by
    have h := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property (Y p) g.val g.property
    have hy : condExpL2 ℝ ℝ m.property (Y p) = 0 := p4Q2PZ37BJS_orth b μ hi m space w hw f hf p
    rw [hy] at h
    have zero : ⟪Y p,g.val⟫_ℝ = 0 := h.symm.trans (inner_zero_left _)
    have inv (U V : Cfg) (e : ∀ l : IE, l ≠ (p,0) → U l = V l) : w U = w V := by
      apply hw
      funext l
      by_cases hl : l.2 = 0
      · simp [hl]
      simp only [if_neg hl,e l (fun t => hl (congrArg Prod.snd t))]
    rw [inner_sub_right,zero,sub_zero,inner_sum,inner_sum]
    constructor
    · apply Finset.sum_eq_single_of_mem p hp
      intro q _ ne
      apply p4Q2PZ37BJS_off b μ hi w hw f hf p (SingleR w f q)
      intro U V e
      change w U*f (U (q,0)) = w V*f (V (q,0))
      rw [inv U V e,e (q,0) (fun t => ne (congrArg Prod.fst t))]
    · apply Finset.sum_eq_single_of_mem p hp
      intro q hq ne
      apply p4Q2PZ37BJS_off b μ hi w hw f hf p (ScoreS b w f q)
      intro U V e
      change w U*(f (U (q,0))/WtS b q U) = w V*(f (V (q,0))/WtS b q V)
      rw [inv U V e,e (q,0) (fun t => ne (congrArg Prod.fst t)),p4Q2PZ37BJS_local b N p q hp hq ne U V e]
  change _ ≤ ‖I2[μ] (∑ p ∈ S, SingleR w f p)-g.val‖^2
  rw [map_sum]
  apply p4Q2PZ37BJS_dual _ (∑ p ∈ S, Y p) _ _ (Real.exp_pos _)
  · rw [sum_inner,← nsmul_eq_mul,← Finset.sum_const,Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => ((p4Q2PZ37BJS_diag b μ hi w hw f p).1.trans_eq (row p hp).1.symm)
  · rw [sum_inner,sum_inner,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    rw [(row p hp).1,(row p hp).2]
    exact (p4Q2PZ37BJS_diag b μ hi w hw f p).2

theorem p4Q2PZ37BJS_cost (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (T : Cfg → Cfg) (qm : Measure.QuasiMeasurePreserving T μ μ)
    (P : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (rep : ∀ x, ⇑(P x) =ᵐ[μ] ProjE β D T (⇑x))
    (w u : Obs) (K : ℝ) (bound : ∀ U, |u U-u (T U)| ≤ |w U| * (2*K)) :
    ‖I2[μ] u-P (I2[μ] u)‖^2 ≤ 4*K^2 * ∫ U, (w U)^2 ∂μ := by
  let x := I2[μ] u
  have hx : ⇑x =ᵐ[μ] ⇑u := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) u
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,← integral_const_mul]
  change (∫ U, (x-P x : Lp ℝ 2 μ) U * (x-P x : Lp ℝ 2 μ) U ∂μ) ≤ _
  have it := (Lp.memLp (x-P x)).integrable_sq
  simp only [sq] at it
  apply integral_mono_ae it ((p4Q2PZ37BHD_int μ _ (w.continuous.pow 2)).const_mul _)
  filter_upwards [Lp.coeFn_sub x (P x),hx,qm.ae hx,rep x] with U s a b e
  let r := RatioX β D T U
  have hr : 0 < r := div_pos (Real.exp_pos _) (Real.exp_pos _)
  have hp : 0 < 1+r := by positivity
  change P x U = (x U + r*x (T U))/(1+r) at e
  change (x-P x : Lp ℝ 2 μ) U * (x-P x : Lp ℝ 2 μ) U ≤ 4*K^2*(w U)^2
  rw [s,Pi.sub_apply,e,a,b]
  have eq : u U - (u U+r*u (T U))/(1+r) = r/(1+r)*(u U-u (T U)) := by
    field_simp
    ring
  have lt : r/(1+r) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h := pow_le_pow_left₀ (abs_nonneg _) (bound U) 2
  rw [sq_abs,mul_pow,sq_abs] at h
  rw [eq,← sq,mul_pow]
  have le := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) lt 2) (sq_nonneg (u U-u (T U)))
  linarith only [le,h]

theorem p4Q2PZ37BJS_trial (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (good : ∀ z, GoodV (ZoneZ z) (JumpZ z A))
    (qm : ∀ z, Measure.QuasiMeasurePreserving (JumpZ z A) μ μ)
    (P : Site → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (rep : ∀ z x, ⇑(P z x) =ᵐ[μ] ProjE b (ZoneZ z) (JumpZ z A) (⇑x))
    (spatial : ∀ z (g : lpMeas ℝ ℝ m.val 2 μ), P z g.val = g.val)
    (γ : ℝ) (hg : 0 < γ) :
    ∃ (x : Lp ℝ 2 μ) (M : ℝ), condExpL2 ℝ ℝ m.property x = 0 ∧ x ≠ 0 ∧
      (∀ F : Finset Site, (∑ z ∈ F, ‖x-P z x‖^2) ≤ M) ∧ M < γ*‖x‖^2 := by
  obtain ⟨f,hf,hv⟩ := p4Q2PZ37BJR_probe
  let V := ∫ g, (f g)^2 ∂DH
  obtain ⟨N,ε,_,he,scale⟩ := p4Q2PZ37BJR_scale (γ/4) ((LoS b)^2*V) ‖f‖ (by positivity) (by positivity)
  let I := Finset.univ.image (InR N)
  let B := Finset.univ.image (OutR N)
  obtain ⟨w,one,hw,close⟩ := p4Q2PZ37BJR_window A ha act f I ε he
  let W := ∫ U, (w U)^2 ∂μ
  have hp : 0 < W := by
    have nn : ∀ᵐ U ∂μ, 0 ≤ (w U)^2 := Eventually.of_forall fun _ => sq_nonneg _
    refine lt_of_le_of_ne (integral_nonneg_of_ae nn) ?_
    intro e
    have a := (integral_eq_zero_iff_of_nonneg_ae nn (p4Q2PZ37BHD_int μ _ (w.continuous.pow 2))).mp e.symm
    have q := p4Q2PZ37BIJ_full b μ hi {U | (w U)^2 = 0}
      (isClosed_eq (w.continuous.pow 2) continuous_const) a 1
    change (w 1)^2 = 0 at q
    rw [one,one_pow] at q
    exact one_ne_zero q
  let u : Obs := SumR N w f
  letI : Fact (m.val ≤ (inferInstance : MeasurableSpace Cfg)) := ⟨m.property⟩
  let y := I2[μ] u
  let g := condExpL2 ℝ ℝ m.property y
  let x := y-g.val
  let M := (I.card:ℝ)*(4*ε^2*W)+(B.card:ℝ)*(4*‖f‖^2*W)
  have strict : M < γ*‖x‖^2 := by
    have v := p4Q2PZ37BJS_variance b μ hi m space w hw f hf N g
    change (LoS b)^2*((GridR N).card*(W*V)) ≤ ‖x‖^2 at v
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left v hg.le)
    have h := mul_lt_mul_of_pos_right scale hp
    change (I.card:ℝ)*(4*ε^2*W)+(B.card:ℝ)*(4*‖f‖^2*W) < _
    change ((I.card:ℝ)*ε^2+(B.card:ℝ)*‖f‖^2)*W < γ/4*((GridR N).card:ℝ)*((LoS b)^2*V)*W at h
    linarith only [h]
  refine ⟨x,M,?_,?_,?_,strict⟩
  · have e : condExpL2 ℝ ℝ m.property g.val = g :=
      Submodule.orthogonalProjection_mem_subspace_eq_self g
    change condExpL2 ℝ ℝ m.property (y-g.val) = 0
    rw [map_sub,e]
    exact sub_self g
  · intro e
    rw [e,norm_zero] at strict
    have nn : 0 ≤ M := by dsimp only [M]; positivity
    linarith
  intro F
  apply p4Q2PZ37BJR_sum F I B (4*ε^2*W) (4*‖f‖^2*W) (by positivity) (by positivity)
  intro z
  have q := p4Q2PZ37BJS_cost b μ (ZoneZ z) (JumpZ z A) (qm z) (P z) (rep z) w u
    (ite (z ∈ I) ε (ite (z ∈ B) ‖f‖ 0)) (p4Q2PZ37BJR_bound N ε w f hw A close z (good z))
  change ‖y-P z y‖^2 ≤ 4*(ite (z ∈ I) ε (ite (z ∈ B) ‖f‖ 0))^2 * W at q
  have e : x-P z x = y-P z y := by
    dsimp only [x]
    rw [map_sub,spatial]
    abel
  rw [e]
  split_ifs at q ⊢ <;> simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero] using q

theorem p4Q2PZ37BJS_actual (b : ℝ) (hb : |b| < 1/72) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ (m : Set.Iic (inferInstance : MeasurableSpace Cfg)) (A : Cfg → Cfg)
      (P : Site → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ),
      m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
      GoodV SixZ A ∧ (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ z x, ⇑(P z x) =ᵐ[μ] ProjE b (ZoneZ z) (JumpZ z A) (⇑x)) ∧
      (∀ z x, P z (P z x) = P z x) ∧ (∀ z x y, ⟪P z x,y⟫_ℝ = ⟪x,P z y⟫_ℝ) ∧
      (∀ y, (∀ z, P z y = y) ↔ (condExpL2 ℝ ℝ m.property y).val = y) ∧
      ∀ γ : ℝ, 0 < γ → ∃ (x : Lp ℝ 2 μ) (M : ℝ), condExpL2 ℝ ℝ m.property x = 0 ∧
        x ≠ 0 ∧ (∀ F : Finset Site, (∑ z ∈ F, ‖x-P z x‖^2) ≤ M) ∧ M < γ*‖x‖^2 := by
  obtain ⟨m,A,_,T₀,space,ha,act,_,inv₀,cover,_,_⟩ := p4Q2PZ37BJA_actual b hb μ hi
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
  obtain ⟨P,rep,idem,sym,fixed,_⟩ := p4Q2PZ37BIE_family b μ hi D T good inv
  have qm (i : ℕ) : Measure.QuasiMeasurePreserving (T i) μ μ := by
    refine ⟨(good i).1.measurable,?_⟩
    rw [p4Q2PZ37BHE_map b μ hi _ _ (good i) (inv i)]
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
      refine p4Q2PZ37BJA_kernel b hb μ hi A ha ia act x ?_ m space
      intro w
      obtain ⟨i,rfl⟩ := z.surjective w
      exact (fixed i x).mp (fx i)
  have spatial (i : ℕ) (g : lpMeas ℝ ℝ m.val 2 μ) : P i g.val = g.val :=
    (fixed i _).mpr (p4Q2PZ37BJA_hidden μ m space (T i) (qm i) (hid i) g)
  have cls := (p4Q2PZ37BIC_L2 μ m P spatial).mpr pk
  let Q := fun a : Site => P (z.symm a)
  have r (a : Site) (x : Lp ℝ 2 μ) :
      ⇑(Q a x) =ᵐ[μ] ProjE b (ZoneZ a) (JumpZ a A) (⇑x) := by
    obtain ⟨i,rfl⟩ := z.surjective a
    dsimp only [Q]
    rw [z.symm_apply_apply]
    exact rep i x
  refine ⟨m,A,Q,space,ha,act,r,fun a => idem (z.symm a),fun a => sym (z.symm a),?_,
    p4Q2PZ37BJS_trial b μ hi m space A ha act (z.surjective.forall.mpr good)
      (z.surjective.forall.mpr qm) Q r (fun a => spatial (z.symm a))⟩
  intro y
  rw [← cls y]
  constructor
  · intro hy i
    have e := hy (z i)
    dsimp only [Q] at e
    rw [z.symm_apply_apply] at e
    exact e
  exact fun hy a => hy (z.symm a)


theorem p4Q2PZ37BJS_six (h : Site → G) (U : Cfg) (i : Ix) :
    Six (Gauge h U) Fan Slot i = h (Un 0)*Six U Fan Slot i*(h 0)⁻¹ := by
  refine (p4Q2PZ37BHZ_six (Gauge h U) i).trans ?_
  rw [p4Q2PZ37BHZ_six U i]
  change InvT i.2 (Gauge h U (Arm (i,0))) * (Gauge h U (MidZ i))⁻¹ *
    (InvT i.2 (Gauge h U (Arm (i,2))))⁻¹ = h (Un 0) *
      (InvT i.2 (U (Arm (i,0))) * (U (MidZ i))⁻¹ * (InvT i.2 (U (Arm (i,2))))⁻¹) * (h 0)⁻¹
  rcases i with ⟨a,d⟩
  cases d <;> simp [integerHypercubicShift,add_comm (Un (Fin.succ a)) (Un 0),
    add_assoc] <;> group

theorem p4Q2PZ37BJS_commute (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (h : Site → G) (U : Cfg) : A (Gauge h U) = Gauge h (A U) := by
  let V := A (Gauge h U)
  let W := Gauge h (A U)
  have out (l : IE) (hl : l ∉ SixZ) : V l = W l := by
    change A (Gauge h U) l = h l.1*A U l*(h (Tip l))⁻¹
    rw [p4Q2PZ37BHE_out _ _ ha _ _ hl,p4Q2PZ37BHE_out _ _ ha _ _ hl]
  funext l
  by_cases m : l ∈ SixZ
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    have e : Six V Fan Slot i = Six W Fan Slot i := by
      refine (act (Gauge h U) i).trans ((p4Q2PZ37BJS_six h U (PermZ SwitchV i)).trans ?_)
      refine Eq.trans ?_ (p4Q2PZ37BJS_six h (A U) i).symm
      rw [act]
    have off : ∀ j : Ix, Arm (j,0) ∉ SixZ ∧ Arm (j,2) ∉ SixZ := by decide +kernel
    rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six] at e
    change InvT i.2 (V (Arm (i,0))) * (V (MidZ i))⁻¹ * (InvT i.2 (V (Arm (i,2))))⁻¹ =
      InvT i.2 (W (Arm (i,0))) * (W (MidZ i))⁻¹ * (InvT i.2 (W (Arm (i,2))))⁻¹ at e
    rw [out _ (off i).1,out _ (off i).2] at e
    exact inv_injective (mul_left_cancel (mul_right_cancel e))
  exact out l m

theorem p4Q2PZ37BJS_translate (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (z : Site) (h : Site → G) (U : Cfg) :
    JumpZ z A (Gauge h U) = Gauge h (JumpZ z A U) := by
  let k := fun x : Site => h (x+z)
  let V := fun l : IE => U (ShiftBiz z l)
  have e : (fun l => Gauge h U (ShiftBiz z l)) = Gauge k V := by
    funext l
    change h (l.1+z)*V l*(h (integerHypercubicShift (l.1+z) l.2))⁻¹ =
      h (l.1+z)*V l*(h (integerHypercubicShift l.1 l.2 + z))⁻¹
    rw [show integerHypercubicShift (l.1+z) l.2 = integerHypercubicShift l.1 l.2 + z by
      unfold integerHypercubicShift; abel]
  funext l
  change A (fun j => Gauge h U (ShiftBiz z j)) (l.1-z,l.2) =
    h l.1*A V (l.1-z,l.2)*(h (Tip l))⁻¹
  rw [e,p4Q2PZ37BJS_commute A ha act]
  change h (l.1-z+z)*A V (l.1-z,l.2)*(h (integerHypercubicShift (l.1-z) l.2 + z))⁻¹ = _
  rw [sub_add_cancel,show integerHypercubicShift (l.1-z) l.2 + z =
    integerHypercubicShift l.1 l.2 by unfold integerHypercubicShift; abel]

local notation "RoadS" => (fun (r p : Site) =>
  ∃ L : Cfg → G, Continuous L ∧
    Set.EqOn (fun z : Cfg × Cfg => L (Prod.fst z)) (fun z => L (Prod.snd z))
      (setOf (fun z : Cfg × Cfg => HideE (Prod.fst z) = HideE (Prod.snd z))) ∧
    (fun (h : Site → G) (U : Cfg) => L (Gauge h U)) =
      (fun h U => h r*L U*(h p)⁻¹))

theorem p4Q2PZ37BJS_road (r p : Site) (d : Fin 4) (hd : d ≠ 0)
    (a : RoadS r p) (n : ℕ) : RoadS r (p+n • Un d) := by
  induction n with
  | zero => simpa using a
  | succ n ih =>
    obtain ⟨L,c,ex,t⟩ := ih
    let q := p+n • Un d
    rw [succ_nsmul,← add_assoc]
    refine ⟨fun U => L U*U (q,d),c.mul (continuous_apply _),?_,?_⟩
    · rintro ⟨U,V⟩ e
      change HideE U = HideE V at e
      change L U*U (q,d) = L V*V (q,d)
      have b := congrFun e (q,d)
      change ite (d = 0) (1:G) (U (q,d)) = ite (d = 0) (1:G) (V (q,d)) at b
      rw [if_neg hd,if_neg hd] at b
      rw [show L U = L V from ex (show (U,V) ∈ {z : Cfg × Cfg | HideE z.1 = HideE z.2} from e),b]
    · funext h U
      change L (Gauge h U)*Gauge h U (q,d) = h r*(L U*U (q,d))*(h (q+Un d))⁻¹
      rw [show L (Gauge h U) = h r*L U*(h q)⁻¹ from congrFun (congrFun t h) U]
      change h r*L U*(h q)⁻¹*(h q*U (q,d)*(h (q+Un d))⁻¹) =
        h r*(L U*U (q,d))*(h (q+Un d))⁻¹
      group

local notation "BoxS" => (fun (N : ℕ) (t : ℕ) => Finset.image
  (fun a : Fin N × Fin N × Fin N =>
    VecR ((2*(Fin.val (Prod.fst a))+t:ℕ):ℤ)
      ((2*(Fin.val (Prod.fst (Prod.snd a)))+t:ℕ):ℤ)
      ((2*(Fin.val (Prod.snd (Prod.snd a)))+t:ℕ):ℤ)) Finset.univ)

theorem p4Q2PZ37BJS_paths (N t : ℕ) (p : Site) (hp : p ∈ BoxS N t) (r : Site) :
    RoadS r (p+r) := by
  obtain ⟨⟨i,j,k⟩,_,rfl⟩ := Finset.mem_image.mp hp
  have base : RoadS r r := by
    refine ⟨fun _ => 1,continuous_const,by intro z hz; rfl,?_⟩
    funext h U
    simp
  have eq (x y z : ℕ) : VecR x y z + r = r+x • Un 1+y • Un 2+z • Un 3 := by
    funext d
    fin_cases d <;> simp [integerHypercubicUnit] <;> ring
  change RoadS r (VecR ((2*i.val+t:ℕ):ℤ) ((2*j.val+t:ℕ):ℤ) ((2*k.val+t:ℕ):ℤ)+r)
  rw [eq]
  exact p4Q2PZ37BJS_road _ _ 3 (by decide) (p4Q2PZ37BJS_road _ _ 2 (by decide)
    (p4Q2PZ37BJS_road _ _ 1 (by decide) base _) _) _

theorem p4Q2PZ37BJS_boxes (N : ℕ) (φ : G → ℝ) (conj : ∀ h x : G, φ (h*x*h⁻¹) = φ x) :
    ∃ L R : Site → Cfg → G,
      (∀ p ∈ BoxS N 0 ∪ BoxS N 1, Continuous (L p) ∧ Continuous (R p) ∧
        (∀ U V : Cfg, HideE U = HideE V → L p U = L p V ∧ R p U = R p V)) ∧
      ∀ (h : Site → G) (U : Cfg),
        (∑ p ∈ BoxS N 0, ∑ q ∈ BoxS N 1, φ ((L p (Gauge h U)*Gauge h U (p,0)*(R p (Gauge h U))⁻¹)*
          (L q (Gauge h U)*Gauge h U (q,0)*(R q (Gauge h U))⁻¹)⁻¹)) =
        ∑ p ∈ BoxS N 0, ∑ q ∈ BoxS N 1, φ ((L p U*U (p,0)*(R p U)⁻¹)*
          (L q U*U (q,0)*(R q U)⁻¹)⁻¹) := by
  let S := BoxS N 0 ∪ BoxS N 1
  have get (p : Site) (r : Site) : ∃ L : Cfg → G, Continuous L ∧
      (∀ U V : Cfg, HideE U = HideE V → L U = L V) ∧
      (p ∈ S → ∀ h U, L (Gauge h U) = h r*L U*(h (p+r))⁻¹) := by
    by_cases hp : p ∈ S
    · have a : RoadS r (p+r) := by
        rcases Finset.mem_union.mp hp with e|e
        · exact p4Q2PZ37BJS_paths N 0 p e r
        · exact p4Q2PZ37BJS_paths N 1 p e r
      obtain ⟨L,c,u,v⟩ := a
      refine ⟨L,c,?_,fun _ h U => congrFun (congrFun v h) U⟩
      intro U V e
      exact u (show (U,V) ∈ {z : Cfg × Cfg | HideE z.1 = HideE z.2} from e)
    exact ⟨fun _ => 1,continuous_const,fun _ _ _ => rfl,fun e => (hp e).elim⟩
  choose T c ex tr using get
  let L := fun p => T p 0
  let R := fun p => T p (Un 0)
  refine ⟨L,R,fun p _ => ⟨c _ _,c _ _,fun U V e => ⟨ex _ _ U V e,ex _ _ U V e⟩⟩,?_⟩
  intro h U
  have move (p : Site) (hp : p ∈ S) :
      L p (Gauge h U)*Gauge h U (p,0)*(R p (Gauge h U))⁻¹ =
        h 0*(L p U*U (p,0)*(R p U)⁻¹)*(h (Un 0))⁻¹ := by
    dsimp only [L,R]
    rw [tr p 0 hp,tr p (Un 0) hp,add_zero]
    change _ * (h p*U (p,0)*(h (p+Un 0))⁻¹) * _ = _
    group
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  rw [move p (Finset.mem_union_left _ hp),move q (Finset.mem_union_right _ hq)]
  exact p4Q2PZ37BJR_gauge φ conj _ _ _ _


theorem p4Q2PZ37BJS_recovery {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Site → H →ₗ[ℝ] H) (S : Finset Site) (v : Site → H)
    (kill : ∀ i ∈ S, P i (v i) = 0)
    (fix : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → P i (v j) = v j)
    (sym : ∀ i x y, ⟪P i x,y⟫_ℝ = ⟪x,P i y⟫_ℝ) :
    (∑ i ∈ S, ‖(∑ j ∈ S, v j)-P i (∑ j ∈ S, v j)‖^2) = ‖∑ j ∈ S, v j‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_sum,← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i hi,kill i hi,
    sub_zero,← real_inner_self_eq_norm_sq,inner_sum,Finset.sum_eq_single_of_mem i hi]
  · intro j hj ne
    have h := sym i (v i) (v j)
    rw [kill i hi,fix i hi j hj ne,inner_zero_left] at h
    exact h.symm
  · intro j hj ne
    rw [fix i hi j hj ne,sub_self]

theorem p4Q2PZ37BJS_budget (b : ℝ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (f : Cfg → ℝ) (U : Cfg) (S : Finset ℕ) :
    (∑ i ∈ S, |ProjE b (D i) (T i) f U-ProjE 0 (D i) (T i) f U|) ≤
    |b| * ∑ i ∈ S, 48*(D i).card * |f (T i U)-f U| := by
  refine (p4Q2PZ37BJR_beta b D T f U S).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  obtain ⟨a,c⟩ := p4Q2PZ37BJS_range (D i) (T i U)
  obtain ⟨d,e⟩ := p4Q2PZ37BJS_range (D i) U
  exact abs_le.mpr ⟨by linarith,by linarith⟩

local notation "LoopS" => (fun (p : IP) (U : Cfg) => chi (IH U p))
local notation "EdgesS" => (fun (p : IP) => Finset.image (IR p) Finset.univ)
local notation "CovS" => (fun (μ : ProbabilityMeasure Cfg) (p q : IP) =>
  (∫ U, LoopS q U * LoopS p U ∂(μ : Measure Cfg)) -
    (∫ U, LoopS q U ∂(μ : Measure Cfg))*(∫ U, LoopS p U ∂(μ : Measure Cfg)))
local notation "FarS" => (fun (p : IP) (n : ℕ) =>
  (((fun i : Fin 4 => Prod.fst p i + ite (i = 1) ((n:ℤ)+2) 0),Prod.snd p) : IP))
local notation "FluxS" => (fun (b : ℝ) (D : Finset IE) (U V : Cfg) =>
  IW b D U * (1-2/(1+IW b D V/IW b D U)))
local notation "CoeffS" => (fun (b : ℝ) (D : Finset IE) (U : Cfg) (p : IP) (k : ℕ) =>
  LoopS p U * (2/3:ℝ)^k / (2*IW b D U))

theorem p4Q2PZ37BJS_coeff (b : ℝ) (D : Finset IE) (U V : Cfg) (p : IP) (k : ℕ) :
    |CoeffS b D U p k * FluxS b D U V| ≤ (2/3:ℝ)^k := by
  have x : 0 < IW b D U := Real.exp_pos _
  have y : 0 < IW b D V := Real.exp_pos _
  have h : |1-2/(1+IW b D V/IW b D U)| ≤ 1 := by
    have e : 0 ≤ IW b D V/IW b D U := by positivity
    have f : 0 < 1+IW b D V/IW b D U := by positivity
    have g : 2/(1+IW b D V/IW b D U) ≤ 2 := (div_le_iff₀ f).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith,sub_le_self _ (by positivity)⟩
  rw [abs_mul,abs_div,abs_of_pos (by positivity : 0 < 2*IW b D U),abs_mul,abs_mul,
    abs_of_pos x,abs_of_pos (by positivity : 0 < (2/3:ℝ)^k)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h x.le) (by positivity)).trans ?_
  field_simp
  linarith only [p4Q2PZ37AWJ_char_abs (IH U p)]

theorem p4Q2PZ37BJS_loop (p : IP) : Local (EdgesS p) (LoopS p) := by
  intro U V e
  have h (j : Fin 4) : U (IR p j) = V (IR p j) := e _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp only [p4Q2PZ37AYE_holonomy,h]

theorem p4Q2PZ37BJS_mix (b : ℝ) (hb : |b| ≤ 1/6912) (μ : ProbabilityMeasure Cfg)
    (hd : p4Q2PZ37AYG_cylinderDLR b μ) (p : IP) (n : ℕ) :
    |CovS μ p (FarS p n)| ≤ 8*(1/16:ℝ)^n := by
  let q : IP := FarS p n
  have sep : ∀ e ∈ EdgesS p, ∀ f ∈ EdgesS q, ∃ i : Fin 4, (n:ℤ) < |f.1 i-e.1 i| := by
    intro e he f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    have a := (p4Q2PZ37AZG_boundary_coordinate p i 1).2
    have c := (p4Q2PZ37AZG_boundary_coordinate q j 1).1
    have t : q.1 1 = p.1 1+((n:ℤ)+2) := by simp [q]
    exact ⟨1,lt_of_lt_of_le (by omega) (le_abs_self _)⟩
  have nn := p4Q2PZ37AYV_rate_nonneg b
  have sm : RateJ b ≤ 1/16 := by
    unfold p4Q2PZ37AYV_rate
    linarith
  have ct (s : IP) : Continuous (LoopS s) :=
    p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont s)
  have cap : ((EdgesS p).card:ℝ) ≤ 4 := by
    exact_mod_cast (Finset.card_image_le.trans (show (Finset.univ : Finset (Fin 4)).card ≤ 4 by decide) :
      (EdgesS p).card ≤ 4)
  have le := p4Q2PZ37AZH_coordinate_covariance b μ hd _ _ n sep (by linarith) _ _ (ct p) (ct q)
    1 1 zero_le_one zero_le_one (fun _ => p4Q2PZ37AWJ_char_abs _)
    (fun _ => p4Q2PZ37AWJ_char_abs _) (p4Q2PZ37BJS_loop p) (p4Q2PZ37BJS_loop q)
  have less : 0 < 1-RateJ b := by linarith
  refine le.trans (mul_le_mul (by linarith) ?_ (div_nonneg (mul_nonneg (pow_nonneg nn _) nn) less.le) (by norm_num))
  rw [mul_div_assoc]
  exact (mul_le_of_le_one_right (pow_nonneg nn _) ((div_le_iff₀ (by linarith : 0 < 1-RateJ b)).mpr
    (by linarith))).trans (pow_le_pow_left₀ nn sm n)

theorem p4Q2PZ37BJS_uniform (b : ℝ) (hb : |b| ≤ 1/6912) (μ : ProbabilityMeasure Cfg)
    (hd : p4Q2PZ37AYG_cylinderDLR b μ) (a : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, ∀ k : ℕ, ∀ (D : (Fin k → Fin 6) → Finset IE) (U V : (Fin k → Fin 6) → Cfg)
      (p : (Fin k → Fin 6) → IP),
      |∑ i : Fin k → Fin 6, CoeffS b (D i) (U i) (p i) k * FluxS b (D i) (U i) (V i) *
        CovS μ (p i) (FarS (p i) (n+k))| ≤ 8*a := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/16:ℝ) < 1)
  refine ⟨n,?_⟩
  intro k D U V p
  calc
    _ ≤ ∑ _i : Fin k → Fin 6, (2/3:ℝ)^k * (8*(1/16:ℝ)^(n+k)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (p4Q2PZ37BJS_coeff b _ _ _ _ k) (p4Q2PZ37BJS_mix b hb μ hd _ _)
        (abs_nonneg _) (by positivity)
    _ = 8*(1/16:ℝ)^n*(1/4:ℝ)^k := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
        Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,pow_add]
      rw [show (1/4:ℝ) = 6*(2/3)*(1/16) by norm_num,mul_pow,mul_pow]
      ring
    _ ≤ 8*a := (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (n := k))).trans
        (mul_le_mul_of_nonneg_left hn.le (by norm_num))

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_weights
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_separate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_orth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_off
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_diag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_actual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_translate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_road
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_paths
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_boxes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_recovery
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_loop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJS_uniform
