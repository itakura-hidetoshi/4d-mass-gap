import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralQuaternionHaarVolumeWilsonRateMixingV5_PZ37BGZ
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
local instance bhaProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHA_one : chi (1 : G) = 1 := by
  rw [(p4Q2PZ37BCO_character 1 1).1]
  change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
  norm_num

theorem p4Q2PZ37BHA_norm (x : G) (a b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2 = a^2 + b^2 + 2*a*b*chi x ∧
      ∃ u : G, (a : ℂ) • (1 : Mat) + (b : ℂ) • (x : Mat) = (r : ℂ) • (u : Mat) := by
  let X : Mat := x
  let Y : Mat := ((x⁻¹ : G) : Mat)
  have det : X.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp x.property).2
  have hi : X * Y = 1 := congrArg (fun t : G => (t : Mat)) (mul_inv_cancel x)
  have poly : X * X + 1 = X.trace • X := by
    rw [Matrix.det_fin_two] at det
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination -det
  have h : X + Y = X.trace • (1 : Mat) := by
    have e := congrArg (fun t : Mat => t * Y) poly
    simpa only [add_mul,mul_assoc,hi,mul_one,one_mul,smul_mul_assoc] using e
  let D : Mat := (a : ℂ) • (1 : Mat) + (b : ℂ) • X
  let r := Real.sqrt (a^2 + b^2 + 2*a*b*chi x)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = a^2 + b^2 + 2*a*b*chi x := by
    apply Real.sq_sqrt
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (p4Q2PZ37AWJ_char_abs x) 2
    rw [sq_abs,one_pow] at hsq
    nlinarith only [sq_nonneg (a + b*chi x),mul_le_mul_of_nonneg_left hsq (sq_nonneg b)]
  have tr : X.trace = 2 * (chi x : ℂ) := (p4Q2PZ37BDJ_char 0).2.2.2.2.1 x
  have cr : (r : ℂ)^2 = (a : ℂ)^2 + (b : ℂ)^2 + (a : ℂ)*(b : ℂ)*X.trace := by
    rw [tr,← Complex.ofReal_pow,hr2]
    push_cast
    ring
  have hd : D.det = (r : ℂ)^2 := by
    rw [cr]
    unfold D
    rw [Matrix.det_fin_two] at det ⊢
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    simp [Matrix.trace,Fin.sum_univ_two]
    linear_combination (b : ℂ)^2 * det
  have hu : star D * D = (r : ℂ)^2 • (1 : Mat) := by
    have hy : star X = Y := rfl
    have hix : Y * X = 1 := congrArg (fun t : G => (t : Mat)) (inv_mul_cancel x)
    have sr (z : ℝ) : star (z : ℂ) = (z : ℂ) := Complex.conj_ofReal _
    unfold D
    rw [star_add,star_smul,star_smul,sr,sr,star_one,hy,add_mul,smul_mul_assoc,one_mul,
      smul_mul_assoc,mul_add,mul_smul_comm,mul_one,mul_smul_comm,hix,cr,add_smul,
      mul_smul ((a : ℂ)*(b : ℂ)) X.trace,← h]
    module
  refine ⟨r,hr,hr2,?_⟩
  change ∃ u : G, D = (r : ℂ) • (u : Mat)
  by_cases he : r = 0
  · have ez : star D * D = 0 := by simpa [he] using hu
    have dz : D = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (show Matrix.trace (star D * D) = 0 by rw [ez,Matrix.trace_zero])
    exact ⟨1,by rw [dz,he,Complex.ofReal_zero,zero_smul]⟩
  have nz : (r : ℂ) ≠ 0 := by exact_mod_cast he
  let U : Mat := (r : ℂ)⁻¹ • D
  have mem : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    constructor
    · apply Matrix.mem_unitaryGroup_iff'.mpr
      unfold U
      have sr : star ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by rw [← Complex.ofReal_inv,Complex.star_def,Complex.conj_ofReal]
      rw [star_smul,sr,smul_mul_assoc,mul_smul_comm,hu]
      simp only [smul_smul]
      rw [show (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * (r : ℂ)^2) = 1 by field_simp,one_smul]
    · unfold U
      rw [Matrix.det_smul,Fintype.card_fin,hd,← mul_pow,inv_mul_cancel₀ nz,one_pow]
  refine ⟨⟨U,mem⟩,?_⟩
  change D = (r : ℂ) • ((r : ℂ)⁻¹ • D)
  rw [smul_smul,mul_inv_cancel₀ nz,one_smul]

theorem p4Q2PZ37BHA_blend (g h : G) (a b : ℝ) :
    ∃ (r : ℝ) (u : G), 0 ≤ r ∧ r^2 = a^2 + b^2 + 2*a*b*chi (g⁻¹*h) ∧
      ∀ y : G, a*chi (y*g) + b*chi (y*h) = r*chi (y*u) := by
  obtain ⟨r,hr,hr2,k,hk⟩ := p4Q2PZ37BHA_norm (g⁻¹*h) a b
  refine ⟨r,g*k,hr,hr2,fun y => ?_⟩
  have eq := congrArg (fun t : Mat => Matrix.trace (((y*g : G) : Mat)*t)) hk
  simp only [mul_add,mul_smul_comm,mul_one,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul] at eq
  change (a : ℂ)*Matrix.trace ((y*g : G) : Mat) + (b : ℂ)*Matrix.trace ((y*g*(g⁻¹*h) : G) : Mat) =
    (r : ℂ) * Matrix.trace ((y*g*k : G) : Mat) at eq
  rw [show y*g*(g⁻¹*h) = y*h by group,mul_assoc y g k] at eq
  simp_rw [(p4Q2PZ37BDJ_char 0).2.2.2.2.1] at eq
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
  linear_combination (norm := ring) eq / 2

theorem p4Q2PZ37BHA_fold (v : Ix → G) (s : Finset Ix) :
    ∃ (r : ℝ) (u : G), 0 ≤ r ∧ ∀ y : G, (∑ i ∈ s, chi (y*v i)) = r*chi (y*u) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,1,le_rfl,fun y => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,g,_,e⟩ := ih
    obtain ⟨r,u,hr,_,h⟩ := p4Q2PZ37BHA_blend (v i) g 1 a
    refine ⟨r,u,hr,fun y => ?_⟩
    rw [Finset.sum_insert hi,e,← h,one_mul]

theorem p4Q2PZ37BHA_axis (v : Ix → G) :
    ∃ u : G, ∀ y : G, Pot v y = RadA v * chi (y*u) := by
  obtain ⟨r,u,hr,h⟩ := p4Q2PZ37BHA_fold v Finset.univ
  have eq : (∑ i : Ix, ∑ j : Ix, chi ((v i)⁻¹*v j)) = r^2 := by
    have e (i : Ix) : (∑ j : Ix, chi ((v i)⁻¹*v j)) = r*chi (u⁻¹*v i) := by
      rw [h,← p4Q2PZ37BGH_inv ((v i)⁻¹*u),mul_inv_rev,inv_inv]
    simp_rw [e]
    rw [← Finset.mul_sum,h,inv_mul_cancel,p4Q2PZ37BHA_one,mul_one,sq]
  refine ⟨u,fun y => ?_⟩
  change (∑ i : Ix, chi (y*v i)) = Real.sqrt (∑ i : Ix, ∑ j : Ix, chi ((v i)⁻¹*v j))*chi (y*u)
  rw [eq,Real.sqrt_sq hr,h]

theorem p4Q2PZ37BHA_min (v : Ix → G) :
    ∃ x : G, GapY v x = MinA v ∧ ∀ y : G, MinA v ≤ GapY v y := by
  obtain ⟨u,h⟩ := p4Q2PZ37BHA_axis v
  refine ⟨u⁻¹,?_,fun y => ?_⟩
  · change 6 - Pot v u⁻¹ = _
    rw [h,inv_mul_cancel,p4Q2PZ37BHA_one,mul_one]
  change _ ≤ 6 - Pot v y
  rw [h]
  exact sub_le_sub_left ((mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs (y*u))) (Real.sqrt_nonneg _)).trans_eq (mul_one _)) _

theorem p4Q2PZ37BHA_defect (v : Ix → G) :
    (∑ i : Ix, AnchorZ v i) = MinA v * (6 + RadA v) := by
  obtain ⟨u,h⟩ := p4Q2PZ37BHA_axis v
  change ∀ y : G, (∑ j : Ix, chi (y*v j)) = RadA v * chi (y*u) at h
  have e (i : Ix) : (∑ j : Ix, chi ((v i)⁻¹*v j)) = RadA v * chi (u⁻¹*v i) := by
    rw [h,← p4Q2PZ37BGH_inv ((v i)⁻¹*u),mul_inv_rev,inv_inv]
  have z (i : Ix) : AnchorZ v i = 6 - RadA v * chi (u⁻¹*v i) := by
    change (∑ l : Ix, (1 - chi ((v i)⁻¹*v l))) = _
    rw [Finset.sum_sub_distrib,e,show (∑ _i : Ix, (1 : ℝ)) = 6 by norm_num [Fintype.card_prod]]
  simp_rw [z]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,h,inv_mul_cancel,p4Q2PZ37BHA_one,
    show (∑ _i : Ix, (6 : ℝ)) = 36 by norm_num [Fintype.card_prod]]
  ring

theorem p4Q2PZ37BHA_frame (y : G) :
    1 - chi y ^ 2 = ∑ k : Fin 3, chi (y * Quat k.succ)^2 := by
  have h := p4Q2PZ37BGZ_orbit y y
  have q : Quat 0 = 1 := by
    apply Subtype.ext
    rw [p4Q2PZ35B_quaternionFamily_coe]
    change p4Q2PZ35A_pauliQ0 = (1 : Mat)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p4Q2PZ35A_pauliQ0]
  have cyc (a b : G) : chi (a*b) = chi (b*a) := by
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (b*a) a).2
  change (∑ k : Fin 4, chi (Quat k*y) * chi (Quat k*y)) = chi (y⁻¹*y) at h
  rw [Fin.sum_univ_succ,inv_mul_cancel,p4Q2PZ37BHA_one,q,one_mul] at h
  rw [sub_eq_iff_eq_add]
  simp_rw [sq,cyc y]
  exact h.symm.trans (add_comm _ _)

theorem p4Q2PZ37BHA_zero (k : Fin 3) : chi (Quat k.succ) = 0 := by
  have h := p4Q2PZ37BHA_frame 1
  simp only [p4Q2PZ37BHA_one,one_pow,sub_self,one_mul] at h
  have z := Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin 3 => chi (Quat j.succ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  nlinarith only [h,z]

theorem p4Q2PZ37BHA_shift (t a s : ℝ) (ht : 0 ≤ t) (hs : a^2+s^2 = t^2)
    (q : G) (hq : chi q = 0) :
    (∫ y : G, Real.exp (a*chi y + s*chi (y*q)) ∂DH) = ∫ y : G, WA t y ∂DH := by
  obtain ⟨r,u,hr,h,e⟩ := p4Q2PZ37BHA_blend 1 q a s
  rw [inv_one,one_mul,hq,mul_zero,add_zero,hs] at h
  have er : r = t := by nlinarith only [h,hr,ht]
  simp only [mul_one,er] at e
  simp_rw [e]
  have mp : MeasurePreserving (fun y => y*u) DH DH := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 u
  have hc : Continuous (WA t) := (continuous_const.mul p4Q2PZ37AWJ_char_cont).rexp
  have z := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable hc.stronglyMeasurable
  rw [mp.map_eq] at z
  exact z.symm

theorem p4Q2PZ37BHA_exp (z : ℝ) :
    z^2 ≤ 4*(Real.exp z + Real.exp (-z)) := by
  have aux (x : ℝ) (hx : 0 ≤ x) : x^2 ≤ 4*Real.exp x := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ x/2)
      (show x/2 ≤ Real.exp (x/2) by linarith only [Real.add_one_le_exp (x/2)]) 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at h
    linarith only [h]
  rcases le_total 0 z with h|h
  · linarith only [aux z h,Real.exp_pos (-z)]
  · linarith only [aux (-z) (neg_nonneg.mpr h),Real.exp_pos z]

theorem p4Q2PZ37BHA_transverse (t : ℝ) (ht : 1 ≤ t) (k : Fin 3) :
    (∫ y : G, t * chi (y * Quat k.succ)^2 * WA t y ∂DH) ≤
      8 * Real.exp 1 * (∫ y : G, WA t y ∂DH) := by
  let q := Quat k.succ
  let a := Real.sqrt (t^2-t)
  let s := Real.sqrt t
  have tp : 0 ≤ t := by linarith
  have ha : a^2 = t^2-t := Real.sq_sqrt (by nlinarith)
  have hs : s^2 = t := Real.sq_sqrt tp
  have ap : 0 ≤ a := Real.sqrt_nonneg _
  have low : t-1 ≤ a := by nlinarith only [ha,ap,ht]
  have high : a ≤ t := by nlinarith only [ha,ap,tp]
  let f := fun (r : ℝ) (y : G) => Real.exp (a*chi y + r*chi (y*q))
  have c := p4Q2PZ37AWJ_char_cont
  have cq : Continuous (fun y : G => chi (y*q)) := c.comp (continuous_id.mul continuous_const)
  have int (r : ℝ) : Integrable (f r) DH := by
    have cf : Continuous (f r) := ((continuous_const.mul c).add (continuous_const.mul cq)).rexp
    exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cw : Continuous (WA t) := (continuous_const.mul c).rexp
  have cg : Continuous (fun y : G => t * chi (y*q)^2 * WA t y) :=
    (continuous_const.mul (cq.pow 2)).mul cw
  have bound : (∫ y : G, t * chi (y*q)^2 * WA t y ∂DH) ≤
      ∫ y : G, (4*Real.exp 1) * (f s y + f (-s) y) ∂DH := by
    refine integral_mono (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((int s).add (int (-s))).const_mul _) (fun y => ?_)
    have e := p4Q2PZ37BHA_exp (s*chi (y*q))
    rw [mul_pow,hs] at e
    have w : WA t y ≤ Real.exp 1 * Real.exp (a*chi y) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [low,mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs y)) (sub_nonneg.mpr high)]
    refine (mul_le_mul e w (Real.exp_pos _).le (by positivity)).trans_eq ?_
    unfold f
    rw [Real.exp_add,Real.exp_add,neg_mul]
    ring
  rw [integral_const_mul,integral_add (int s) (int (-s))] at bound
  have eq (r : ℝ) (hr : r^2 = t) : (∫ y, f r y ∂DH) = ∫ y, WA t y ∂DH :=
    p4Q2PZ37BHA_shift t a r tp (by linarith only [ha,hr]) q (p4Q2PZ37BHA_zero k)
  rw [eq s hs,eq (-s) (by rw [neg_sq,hs])] at bound
  exact bound.trans_eq (by ring)

theorem p4Q2PZ37BHA_flip (t : ℝ) :
    (∫ y : G, WA (-t) y ∂DH) = ∫ y : G, WA t y ∂DH := by
  obtain ⟨r,u,hr,h,e⟩ := p4Q2PZ37BHA_blend 1 1 (-1) 0
  norm_num at h
  have er : r = 1 := h.resolve_right (by linarith only [hr])
  simp only [mul_one,zero_mul,add_zero,er,one_mul,neg_one_mul] at e
  have mp : MeasurePreserving (fun y => y*u) DH DH := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 u
  have hc : Continuous (WA t) := (continuous_const.mul p4Q2PZ37AWJ_char_cont).rexp
  have z := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable hc.stronglyMeasurable
  rw [mp.map_eq] at z
  rw [z]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  change Real.exp (-t*chi y) = Real.exp (t*chi (y*u))
  rw [← e,neg_mul,mul_neg]

theorem p4Q2PZ37BHA_sphere (t : ℝ) (ht : 0 ≤ t) :
    (∫ y : G, t*(1-chi y)*WA t y ∂DH) ≤ CA * ∫ y : G, WA t y ∂DH := by
  have c := p4Q2PZ37AWJ_char_cont
  have cw (r : ℝ) : Continuous (WA r) := (continuous_const.mul c).rexp
  have iw (r : ℝ) := (cw r).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have cg : Continuous (fun y : G => t*(1-chi y)*WA t y) :=
    (continuous_const.mul (continuous_const.sub c)).mul (cw t)
  have ig := cg.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  rcases le_total t 1 with h|h
  · rw [← integral_const_mul]
    refine integral_mono ig ((iw t).const_mul _) (fun y => ?_)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have z := mul_le_mul_of_nonneg_left (abs_le.mp (p4Q2PZ37AWJ_char_abs y)).1 ht
    linarith only [z,h,Real.exp_pos 1]
  let f := fun (k : Fin 3) (y : G) => t * chi (y*Quat k.succ)^2 * WA t y
  have it (k : Fin 3) : Integrable (f k) DH := by
    have cq : Continuous (fun y : G => chi (y*Quat k.succ)) := c.comp (continuous_id.mul continuous_const)
    have cf : Continuous (f k) := (continuous_const.mul (cq.pow 2)).mul (cw t)
    exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have z : (∫ y : G, t*(1-chi y)*WA t y ∂DH) ≤
      ∫ y : G, (∑ k : Fin 3, f k y) + WA (-t) y + WA t y ∂DH := by
    refine integral_mono ig (((integrable_finset_sum _ (fun k _ => it k)).add (iw (-t))).add (iw t))
      (fun y => ?_)
    have eq : (∑ k : Fin 3, f k y) = t*(1-chi y^2)*WA t y := by
      rw [p4Q2PZ37BHA_frame,Finset.mul_sum,Finset.sum_mul]
    rw [eq]
    have le : t*(1-chi y) ≤ t*(1-chi y^2) + Real.exp (-2*t*chi y) + 1 := by
      obtain ⟨l,u⟩ := abs_le.mp (p4Q2PZ37AWJ_char_abs y)
      rcases le_total 0 (chi y) with hy|hy
      · nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u hy) ht,
          Real.exp_pos (-2*t*chi y)]
      · nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right l hy) ht,
          Real.add_one_le_exp (-2*t*chi y)]
    have e : Real.exp (-2*t*chi y) * WA t y = WA (-t) y := by
      rw [← Real.exp_add]
      congr 1
      ring
    have v := mul_le_mul_of_nonneg_right le (show 0 ≤ WA t y from (Real.exp_pos _).le)
    rwa [add_mul,add_mul,e,one_mul] at v
  have isum : Integrable (fun y => ∑ k : Fin 3, f k y) DH := integrable_finset_sum _ (fun k _ => it k)
  have ip : Integrable (fun y => (∑ k : Fin 3, f k y) + WA (-t) y) DH := isum.add (iw (-t))
  rw [integral_add ip (iw t),integral_add isum (iw (-t)),
    integral_finset_sum _ (fun k _ => it k),p4Q2PZ37BHA_flip] at z
  have bd := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => p4Q2PZ37BHA_transverse t h k)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at bd
  push_cast at bd
  unfold f at z
  linarith only [z,bd]

theorem p4Q2PZ37BHA_rate (b : ℝ) (hb : 0 < b) (v : Ix → G) :
    MinA v ≤ AvgY v b ∧ AvgY v b ≤ MinA v + CA/b := by
  obtain ⟨x,_,low⟩ := p4Q2PZ37BGY_min v
  refine ⟨((p4Q2PZ37BHA_min v).choose_spec.2 x).trans (low b),?_⟩
  obtain ⟨u,h⟩ := p4Q2PZ37BHA_axis v
  let t := b*RadA v
  have ht : 0 ≤ t := mul_nonneg hb.le (Real.sqrt_nonneg _)
  have mp : MeasurePreserving (fun y => y*u) DH DH := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 u
  have trans (f : G → ℝ) (cf : Continuous f) :
      (∫ y, f (y*u) ∂DH) = ∫ y, f y ∂DH := by
    have z := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable cf.stronglyMeasurable
    rw [mp.map_eq] at z
    exact z.symm
  have c := p4Q2PZ37AWJ_char_cont
  have cw : Continuous (WA t) := (continuous_const.mul c).rexp
  have cg : Continuous (fun y : G => t*(1-chi y)*WA t y) :=
    (continuous_const.mul (continuous_const.sub c)).mul cw
  have hw (y : G) : Wt v b y = WA t (y*u) := by
    change Real.exp (b*Pot v y) = Real.exp (b*RadA v * chi (y*u))
    rw [h,mul_assoc]
  have z := p4Q2PZ37BHA_sphere t ht
  rw [← trans _ cg,← trans _ cw] at z
  have eq (y : G) : t*(1-chi (y*u))*WA t (y*u) =
      b*(GapY v y * Wt v b y) - (b*MinA v)*Wt v b y := by
    change _ = b*((6-Pot v y)*Wt v b y) - (b*MinA v)*Wt v b y
    rw [hw,h]
    unfold t
    ring
  simp_rw [eq,← hw] at z
  obtain ⟨cp,hd,hz⟩ := p4Q2PZ37BGI_six v
  have pos : 0 < Part v b := zero_lt_one.trans_le (p4Q2PZ37BGI_normalizer _ 6 b cp hd hz).2.2
  have co : Continuous (Wt v b) := (continuous_const.mul cp).rexp
  have iw := co.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have ig : Integrable (fun y => GapY v y * Wt v b y) DH := ((continuous_const.sub cp : Continuous (GapY v)).mul co).integrable_of_hasCompactSupport
    (μ := DH) (HasCompactSupport.of_compactSpace _)
  change (∫ y, b*(GapY v y * Wt v b y) - (b*MinA v)*Wt v b y ∂DH) ≤ CA * (∫ y, Wt v b y ∂DH) at z
  rw [integral_sub (ig.const_mul b) (iw.const_mul (b*MinA v)),integral_const_mul,integral_const_mul] at z
  apply (div_le_iff₀ pos).mpr
  apply le_of_mul_le_mul_left _ hb
  rw [← mul_assoc b, mul_add b, mul_div_cancel₀ _ hb.ne']
  linarith only [z]

theorem p4Q2PZ37BHA_wilson (b : ℝ) (hb : 0 < b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j) :
    let M := ∫ U, MinA (Six U p j) ∂μ
    let W := ∫ U, ∑ i : Ix, WE (p i) U ∂μ
    M ≤ W ∧ W ≤ M + CA/b := by
  intro M W
  let f := fun U => ∑ i : Ix, WE (p i) U
  let g := fun U => MinA (Six U p j)
  have cs (l : Ix) : Continuous (fun U => Six U p j l) := p4Q2PZ37BGM_cont (p l) (j l)
  have cg : Continuous g := continuous_const.sub (Continuous.sqrt
    (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ =>
      p4Q2PZ37AWJ_char_cont.comp ((cs i).inv.mul (cs k))))
  have cf : Continuous f := continuous_finset_sum _ fun i _ => continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (p i)))
  have ig := cg.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have h := p4Q2PZ37BBZ_integrate b {e} μ f
    (by rw [hi {e}]; exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hi {e}] at h
  have bounds (U : Cfg) : g U ≤ (∫ V, f V ∂(SK b {e} U)) ∧
      (∫ V, f V ∂(SK b {e} U)) ≤ g U + CA/b := by
    rw [p4Q2PZ37BGL_kernel e p j chart U b f cf]
    have eq (y : G) : f (Put U e y) = GapY (Six U p j) y :=
      (p4Q2PZ37BGY_align e p j chart U y).symm
    simp_rw [eq]
    exact p4Q2PZ37BHA_rate b hb _
  change (∫ U, g U ∂μ) ≤ (∫ U, f U ∂μ) ∧ (∫ U, f U ∂μ) ≤ (∫ U, g U ∂μ) + CA/b
  rw [h.2]
  refine ⟨integral_mono ig h.1 (fun U => (bounds U).1),?_⟩
  have z := integral_mono h.1 (ig.add (integrable_const (CA/b))) (fun U => (bounds U).2)
  change _ ≤ ∫ U, g U + CA/b ∂μ at z
  rw [integral_add ig (integrable_const _),integral_const,probReal_univ,one_smul] at z
  exact z

theorem p4Q2PZ37BHA_split (μ : Measure Cfg) (x y : Cfg → ℝ)
    (cx : Continuous x) (cy : Continuous y) [IsProbabilityMeasure μ] :
    Mom μ (fun U => x U + y U) ≤ 2 * Mom μ x + 2 * Mom μ y := by
  have ix := (cx.pow 2).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have iy := (cy.pow 2).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have z := ((cx.add cy).pow 2).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (ix.const_mul _) (iy.const_mul _)]
  refine integral_mono z ((ix.const_mul _).add (iy.const_mul _)) (fun U => ?_)
  change (x U+y U)^2 ≤ 2*(x U)^2 + 2*(y U)^2
  nlinarith only [sq_nonneg (x U - y U)]

theorem p4Q2PZ37BHA_heat (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (f : Obs)
    (loc : Local FullT f) :
    ∃ (F : Cfg → Cfg) (P Q : IdxU → Fin 3 → Cfg → Cfg),
      GoodV (DomV i k) F ∧
      (∀ U, DeltaE (Six (F U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k) ∧
      (∀ a ∈ PairsU i k, ∀ t, GoodV (DomV i k) (P a t) ∧ GoodV (DomV i k) (Q a t) ∧
        ∀ U, ∃ y, Q a t U = Put (P a t U) (LinkU i k (a,t)) y) ∧
      Mom μ (fun U => f U - f (F U) * RatioX b (DomV i k) F U) ≤
        2 * (((StepsU i k).card : ℝ) * ∑ z ∈ StepsU i k,
          BillX b μ (DomV i k) (P z.1 z.2) (Q z.1 z.2) f (LinkU i k z)) +
        2 * Mom μ (fun U => f (F U) * (1 - RatioX b (DomV i k) F U)) := by
  obtain ⟨P,Q,edges,_,cost⟩ := p4Q2PZ37BGX_path b μ hi i k ne f loc
  obtain ⟨F,_,_,hf,ev,_⟩ := p4Q2PZ37BGV_chain i k ne (PairsU i k) (Finset.Subset.refl _)
  have eq (f : Obs) (loc : Local FullT f) (U : Cfg) : f (F U) = f (SwapV i k U) := by
    apply loc
    intro l hl
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
    rw [ev]
    have cov := (p4Q2PZ37BGU_pairs i k ne).2.2.2.2.1 a
    by_cases h : MateU i k a = a
    · rw [if_neg (fun z => (Finset.mem_filter.mp (cov.mpr z)).2 h)]
      exact ((p4Q2PZ37BGU_signed i k ne a U).2 h).symm
    rw [if_pos (cov.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
  refine ⟨F,P,Q,hf,?_,edges,?_⟩
  · intro U
    have side (l : Ix) : SideE Fan Slot i k l (F U) = SideE Fan Slot i k l (SwapV i k U) :=
      eq ⟨SideE Fan Slot i k l,p4Q2PZ37BGN_side Fan Slot i k l⟩
        (p4Q2PZ37BGP_local (Equiv.refl IE) i k l).2.2 U
    rw [← p4Q2PZ37BGW_anti i k U,p4Q2PZ37BGN_split Fan Slot i k (F U),
      p4Q2PZ37BGN_split Fan Slot i k (SwapV i k U),side,side]
  let R := RatioX b (DomV i k) F
  let x := fun U => f U - f (SwapV i k U)
  let y := fun U => f (F U) * (1 - R U)
  have cx : Continuous x := f.continuous.sub (f.continuous.comp (p4Q2PZ37BGW_cont i k).1)
  have cy : Continuous y := (f.continuous.comp hf.1).mul
    (continuous_const.sub (p4Q2PZ37BGX_ratio b _ F hf.1).1)
  have e : (fun U => f U - f (F U) * R U) = (fun U => x U + y U) := by
    funext U
    unfold x y
    rw [eq f loc]
    ring
  rw [e]
  exact (p4Q2PZ37BHA_split μ x y cx cy).trans
    (add_le_add (mul_le_mul_of_nonneg_left cost (by norm_num)) le_rfl)

theorem p4Q2PZ37BHA_Q (b : ℝ) (hb : 0 < b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) :
    Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤
      128*((∫ U, MinA (Six U Fan Slot) ∂μ) + CA/b) := by
  have z := (p4Q2PZ37BHA_wilson b hb μ hi RootE Fan Slot p4Q2PZ37BGO_chart).2
  have int (l : Ix) : Integrable (WE (Fan l)) μ := by
    have hc : Continuous (WE (Fan l)) := continuous_const.sub
      (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (Fan l)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bd (l : Ix) := le_trans (integral_mono (int l)
    (integrable_finset_sum _ (fun r _ => int r))
    (show WE (Fan l) ≤ fun U => ∑ r : Ix, WE (Fan r) U from fun U =>
      Finset.single_le_sum (f := fun r => WE (Fan r) U)
        (fun r _ => sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _)))
        (Finset.mem_univ l))) z
  by_cases ne : i = k
  · subst k
    have h := (integral_nonneg (μ := μ) (f := WE (Fan i)) (fun _ =>
      sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _)))).trans (bd i)
    simp only [sub_self,Finset.sum_const_zero,zero_pow (by decide : 2 ≠ 0),integral_zero]
    exact mul_nonneg (by norm_num) h
  exact (p4Q2PZ37BGT_cov μ RootE Fan Slot p4Q2PZ37BGO_chart i k ne 0 _ (bd i) (bd k)).1

theorem p4Q2PZ37BHA_near (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (hb : 0 < β)
    (s : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (L : KeysX → ℝ) (hl : ∀ q, 0 ≤ L q)
    (control : ∀ q : KeysX, ∃ T : Cfg → Cfg, GoodV (DomV q.1 q.2) T ∧
      (∀ U, DeltaE (Six (T U) Fan Slot) q.1 q.2 = -DeltaE (Six U Fan Slot) q.1 q.2) ∧
      Mom μ (fun U => GroupX s p w q U - GroupX s p w q (T U) * RatioX β (DomV q.1 q.2) T U) *
        (128*((∫ U, MinA (Six U Fan Slot) ∂μ) + CA/β)) ≤ 4*a^2*(L q*u)^2) :
    |∑ n ∈ s, TermX μ (p n).1 (p n).2 (w n)| ≤ a*(∑ q, L q)*u := by
  rw [p4Q2PZ37BGX_pairs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show a*(∑ q, L q)*u = ∑ q, a*(L q)*u by
    rw [Finset.mul_sum,Finset.sum_mul]]
  refine Finset.sum_le_sum fun q _ => ?_
  obtain ⟨T,ht,anti,v⟩ := control q
  have z := (p4Q2PZ37BGY_tilt β μ hi q.1 q.2 T ht anti (GroupX s p w q)).2
  have h := z.trans ((mul_le_mul_of_nonneg_left (p4Q2PZ37BHA_Q β hb μ hi q.1 q.2)
    (integral_nonneg (fun _ => sq_nonneg _))).trans v)
  have hp := hl q
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [h]

theorem p4Q2PZ37BHA_row (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (hb : 0 < β)
    (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX)
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, DecayX l i m a ≤ a → |F l| ≤ C * Real.exp (-((2*m)*a)*DistX l i))
    (near : ∀ l ∈ s, a < DecayX l i m a →
      ∃ (t : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (L : KeysX → ℝ) (R H : ℝ),
        (∑ k ∈ s, if b k = l then F k else 0) = (∑ n ∈ t, TermX μ (p n).1 (p n).2 (w n)) + R ∧
        (∀ q, 0 ≤ L q) ∧
        (∀ q : KeysX, ∃ T : Cfg → Cfg, GoodV (DomV q.1 q.2) T ∧
          (∀ U, DeltaE (Six (T U) Fan Slot) q.1 q.2 = -DeltaE (Six U Fan Slot) q.1 q.2) ∧
          Mom μ (fun U => GroupX t p w q U - GroupX t p w q (T U) * RatioX β (DomV q.1 q.2) T U) *
            (128*((∫ U, MinA (Six U Fan Slot) ∂μ) + CA/β)) ≤ 4*a^2*(L q*DecayX l i m a)^2) ∧
        |R| ≤ a*H*DecayX l i m a ∧ (∑ q, L q) + H ≤ C)
    (far : ∀ l ∈ s, DecayX l i m a ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    RowX s i F b a m ≤ a*C*(A+2/(m/2))^3 := by
  refine p4Q2PZ37BGC_row s a A (m/2) ha haA (by positivity) i _ (a*C) (mul_nonneg ha.le hC) ?_
  intro l hl
  have h : |∑ k ∈ s, if b k = l then F k else 0| ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) := by
    rcases le_or_gt (Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) a with h | h
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((far l hl h l hl).2 rfl)]
        exact p4Q2PZ37BGF_tail _ C m a _ hC (mix l hl h) h
      · intro k hk ne
        exact if_neg (fun e => ne ((far l hl h k hk).1 e))
    · obtain ⟨t,p,w,L,R,H,eq,hl',control,rem,cap⟩ := near l hl h
      have z := p4Q2PZ37BHA_near β μ hi hb t p w a (DecayX l i m a) ha.le (Real.exp_pos _).le L hl' control
      rw [eq]
      refine (abs_add_le _ _).trans ((add_le_add z rem).trans ?_)
      rw [← add_mul,← mul_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap ha.le) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^3 * Real.exp ((m/2*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))).trans_eq ?_
  let d := (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)
  have eq : Real.exp ((m/2*a)*d) * Real.exp (-(m*a)*d) = Real.exp (-(m/2*a)*d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← eq]
  ring


theorem p4Q2PZ37BHA_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (hb : ∀ n, 0 < β n) (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A : ℝ) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (mix : ∀ n, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ γ z r c : ℝ, 0 ≤ c ∧ DistX l (i n) ≤ 3*z ∧ 0 ≤ z ∧ 6*m*a n ≤ γ ∧
        c*Real.exp (γ*r) ≤ C ∧ |F n l| ≤ c*Real.exp (-γ*(z-r)))
    (near : ∀ n, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (t : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (L : KeysX → ℝ) (R H : ℝ),
        (∑ k ∈ s n, if b n k = l then F n k else 0) =
          (∑ j ∈ t, TermX (μ n) (p j).1 (p j).2 (w j)) + R ∧
        (∀ q, 0 ≤ L q) ∧
        (∀ q : KeysX, ∃ T : Cfg → Cfg, GoodV (DomV q.1 q.2) T ∧
          (∀ U, DeltaE (Six (T U) Fan Slot) q.1 q.2 = -DeltaE (Six U Fan Slot) q.1 q.2) ∧
          Mom (μ n) (fun U => GroupX t p w q U -
            GroupX t p w q (T U) * RatioX (β n) (DomV q.1 q.2) T U) *
            (128*((∫ U, MinA (Six U Fan Slot) ∂(μ n)) + CA/(β n))) ≤ 4*(a n)^2*(L q*DecayX l (i n) m (a n))^2) ∧
        |R| ≤ a n*H*DecayX l (i n) m (a n) ∧ (∑ q, L q) + H ≤ C)
    (far : ∀ n, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n → ∀ k ∈ s n, b n k = l ↔ k = l) :
    (∀ n, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
    Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have bd (n : ℕ) := p4Q2PZ37BHA_row (β n) (μ n) (hi n) (hb n) (s n) (i n) (F n) (b n) (a n) m C
    (scale n).1 hC (fun l hl h => by
      obtain ⟨γ,z,r,c,hc,sep,hz,rate,pref,dec⟩ := mix n l hl h
      exact p4Q2PZ37BGY_far _ _ _ _ _ γ z r c hm.le (scale n).1.le hc sep hz rate pref dec)
    (near n) (far n) A (scale n).2 hm
  have pos (n : ℕ) : 0 ≤ RowX (s n) (i n) (F n) (b n) (a n) m := by
    have h := (scale n).1
    apply Finset.sum_nonneg
    intro l _
    positivity
  have lim : Tendsto (fun n => a n*C*(A+2/(m/2))^3) atTop (𝓝 0) := by
    simpa using (ha.mul_const C).mul_const ((A+2/(m/2))^3)
  exact ⟨bd,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim pos bd⟩



end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_one
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_blend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_fold
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_axis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_min
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_defect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_transverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_sphere
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_heat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_Q
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHA_uniform
