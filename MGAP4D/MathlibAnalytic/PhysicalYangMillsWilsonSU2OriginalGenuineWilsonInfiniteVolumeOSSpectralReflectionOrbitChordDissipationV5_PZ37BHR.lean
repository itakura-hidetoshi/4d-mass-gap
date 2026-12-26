import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonPressureReflectionDualMixingV5_PZ37BHQ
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
local instance bhrProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHR_haar {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (b : ι → Bool) :
    MeasurePreserving (fun (x : κ → G) j => InvT (b j) (x (e j))) (HPi κ) (HPi ι) := by
  let a : ι → G → G := fun j => InvT (b j)
  have ha (j : ι) : MeasurePreserving (a j) DH DH := by
    by_cases h : b j = true
    · simpa [a,h] using normalizedCompactHaar_measurePreserving_inv G
    · simpa [a,h,id] using MeasurePreserving.id DH
  have hp : MeasurePreserving (fun (x : ι → G) j => a j (x j)) (HPi ι) (HPi ι) := by
    have hi : iIndepFun (fun e : ι => fun x : ι → G => a e (x e)) (Measure.pi fun _ : ι => DH) := by
      exact iIndepFun_pi (μ := fun _ : ι => DH)
        (X := a) (fun e => (ha e).measurable.aemeasurable)
    have hm (e : ι) : Measurable (fun x : ι → G => a e (x e)) :=
      (ha e).measurable.comp (measurable_pi_apply e)
    refine ⟨measurable_pi_lambda _ hm,?_⟩
    change (Measure.pi fun _ : ι => DH).map (fun x e => a e (x e)) = Measure.pi fun _ : ι => DH
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e : ι => (hm e).aemeasurable)).mp hi]
    congr 1
    funext e
    change (Measure.pi (fun _ : ι => DH)).map (a e ∘ Function.eval e) = _
    rw [← Measure.map_map (ha e).measurable (measurable_pi_apply e), Measure.pi_map_eval]
    simpa using (ha e).map_eq
  let E := MeasurableEquiv.piCongrLeft (fun _ : κ => G) e
  have he := measurePreserving_piCongrLeft (fun _ : κ => DH) e
  have eq : (fun (x : κ → G) j => x (e j)) = E.symm := by
    funext x j
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => G) e (E.symm x) j
    change E (E.symm x) (e j) = E.symm x j at h
    rwa [E.apply_symm_apply] at h
  change MeasurePreserving ((fun (x : ι → G) j => a j (x j)) ∘ (fun (x : κ → G) j => x (e j))) _ _
  rw [eq]
  exact hp.comp (MeasurePreserving.symm E he)

local notation "EdgeR" => (fun (L : ℕ) (k : Fin 4) (e : EO L) =>
  ((ite (Prod.snd e = k) (BaseO L k 0 (Prod.fst e)) (MirO L k 0 (Prod.fst e)),Prod.snd e) : EO L))

theorem p4Q2PZ37BHR_mirror (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n) (k : Fin 4) :
    Function.Involutive (EdgeR L k) ∧
    (∀ e, ClosedQ L n k true (EdgeR L k e) ↔ ClosedQ L n k false e) ∧
    (∀ e, ClosedQ L n k true e ∧ ClosedQ L n k false e → EdgeR L k e = e) := by
  have reflval (x : ZMod L) (a : ℕ) (ha : a < L) (he : (a : ZMod L) = -x) :
      (-x).val = a := by
    rw [← he,ZMod.val_natCast_of_lt ha]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,i⟩
    obtain ⟨h,g,_⟩ := p4Q2PZ37BHO_mirror L k 0 x
    by_cases u : i = k
    · simp only [if_pos u,g]
    · simp only [if_neg u,h]
  · rintro ⟨x,i⟩
    have hx := (x k).val_lt
    by_cases u : i = k
    · have v : (-(x k+1)).val = L-((x k).val+1) := by
        refine reflval (x k+1) (L-((x k).val+1)) (by omega) ?_
        rw [Nat.cast_sub (show (x k).val+1 ≤ L by omega),ZMod.natCast_self,
          Nat.cast_succ,ZMod.natCast_zmod_val,zero_sub]
      simp only [if_pos u,if_true,Bool.false_eq_true,if_false,zero_add,zero_sub]
      rw [v]
      change L-((x k).val+1) < n ↔ n ≤ (x k).val ∨ (i ≠ k ∧ (x k).val = 0)
      constructor
      · intro h
        exact Or.inl (by omega)
      · rintro (h|h)
        · omega
        · exact (h.1 u).elim
    · simp only [if_neg u,if_true,Bool.false_eq_true,if_false,zero_add,zero_sub]
      change (-(x k)).val ≤ n ↔ n ≤ (x k).val ∨ (i ≠ k ∧ (x k).val = 0)
      by_cases z : (x k).val = 0
      · have t : x k = 0 := by rw [← ZMod.natCast_zmod_val (x k),z,Nat.cast_zero]
        rw [t,neg_zero,ZMod.val_zero]
        exact iff_of_true (Nat.zero_le _) (Or.inr ⟨u,rfl⟩)
      · have v : (-(x k)).val = L-(x k).val := by
          refine reflval (x k) (L-(x k).val) (by omega) ?_
          rw [Nat.cast_sub hx.le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
        rw [v]
        constructor
        · intro h
          exact Or.inl (by omega)
        · rintro (h|h)
          · omega
          · exact (z h.2).elim
  · rintro ⟨x,i⟩ h
    obtain ⟨u,t⟩ := (p4Q2PZ37BHQ_seam L n k (x,i)).mp h
    change i ≠ k at u
    change (x k).val = 0 ∨ (x k).val = n at t
    have a : x k + x k = 0 := by
      rw [← ZMod.natCast_zmod_val (x k),← Nat.cast_add]
      rcases t with t|t
      · simp [t]
      · rw [t,show n+n = L by omega,ZMod.natCast_self]
    have m : MirO L k 0 x = x := by
      funext d
      by_cases v : d = k
      · subst d
        simp [show -(x k) = x k from neg_eq_of_add_eq_zero_left a]
      · simp [v]
    simp only [if_neg u,m]

theorem p4Q2PZ37BHR_sides (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n) (k : Fin 4) :
    let p := fun e => ClosedQ L n k true e ∧ ClosedQ L n k false e
    let q := fun e : {i // ¬p i} => ClosedQ L n k true e.val
    ∃ E : Subtype q ≃ {i // ¬q i}, (∀ i, (E i).val.val = EdgeR L k i.val.val) ∧
      MeasurePreserving (fun (x : {i // ¬q i} → G) j =>
        InvT (decide (j.val.val.2 = k)) (x (E j))) (HPi {i // ¬q i}) (HPi (Subtype q)) := by
  intro p q
  obtain ⟨inv,h,_⟩ := p4Q2PZ37BHR_mirror L n hl k
  have back (e : EO L) : ClosedQ L n k false (EdgeR L k e) ↔ ClosedQ L n k true e := by
    rw [← h,inv e]
  let r : {i // ¬p i} → {i // ¬p i} := fun i =>
    ⟨EdgeR L k i.val,fun t => i.property ⟨(back _).mp t.2,(h _).mp t.1⟩⟩
  have rr (i) : r (r i) = i := Subtype.ext (inv _)
  have flip (i) : q (r i) ↔ ¬q i := by
    change ClosedQ L n k true (EdgeR L k i.val) ↔ ¬ClosedQ L n k true i.val
    rw [h]
    constructor
    · exact fun a b => i.property ⟨b,a⟩
    · simp only [Bool.false_eq_true,if_false,if_true]
      split_ifs <;> omega
  let E : Subtype q ≃ {i // ¬q i} :=
    ⟨fun i => ⟨r i.val,fun a => (flip _).mp a i.property⟩,
     fun i => ⟨r i.val,(flip _).mpr i.property⟩,
     fun i => Subtype.ext (rr _),fun i => Subtype.ext (rr _)⟩
  exact ⟨E,fun _ => rfl,p4Q2PZ37BHR_haar E _⟩

theorem p4Q2PZ37BHR_arms (i k : Ix) (ne : i ≠ k) :
    ∃ F : Cfg → Cfg, GoodV (DomV i k) F ∧
      ∀ (U : Cfg) (a : IdxU), F U (Arm a) =
        InvT (MarkU i k (Arm a).2) (U (Arm (MateU i k a))) := by
  obtain ⟨F,_,_,hf,ev,_⟩ := p4Q2PZ37BGV_chain i k ne (PairsU i k) (Finset.Subset.refl _)
  refine ⟨F,hf,?_⟩
  intro U a
  have w := congrArg Prod.fst (p4Q2PZ37BGU_signed i k ne a U).1
  refine Eq.trans ?_ w
  rw [ev]
  have cov := (p4Q2PZ37BGU_pairs i k ne).2.2.2.2.1 a
  by_cases h : MateU i k a = a
  · rw [if_neg (fun z => (Finset.mem_filter.mp (cov.mpr z)).2 h)]
    exact ((p4Q2PZ37BGU_signed i k ne a U).2 h).symm
  rw [if_pos (cov.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]

theorem p4Q2PZ37BHR_counts :
    let pairs := Finset.univ.filter (fun p : Ix × Ix => p.1 ≠ p.2)
    pairs.card = 30 ∧
    (pairs.filter (fun p => p.1.1 = p.2.1 ∧ OppU p.1 p.2 = true)).card = 6 ∧
    ∀ a b : Fin 3, a < b → ∀ c : Bool,
      (pairs.filter (fun p => ((p.1.1 = a ∧ p.2.1 = b) ∨ (p.1.1 = b ∧ p.2.1 = a)) ∧
        OppU p.1 p.2 = c)).card = 4 := by
  exact Classical.choice (show Nonempty _ from ⟨by decide +kernel⟩)

theorem p4Q2PZ37BHR_cross (x y : Ix → ℝ) :
    (∑ i, ∑ j, (x i-y j)^2) =
      6*((∑ i, (x i)^2)+(∑ i, (y i)^2))-2*(∑ i, x i)*(∑ i, y i) := by
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    ← Finset.mul_sum,← Finset.sum_mul]
  push_cast
  ring

local notation "LossR" => (fun (x y : Ix → ℝ) =>
  (8*(∑ i, ∑ j, (x i-y j)^2) +
   12*(∑ a : Fin 3, ((x (a,true)-x (a,false))^2+(y (a,true)-y (a,false))^2)))/120)
local notation "NormR" => (fun (x y : Ix → ℝ) => (∑ i, (x i)^2)+(∑ i, (y i)^2))

theorem p4Q2PZ37BHR_gap (x y : Ix → ℝ) (h : (∑ i, x i)+(∑ i, y i) = 0) :
    LossR x y - 2/5 * NormR x y =
      2/15*(∑ i, x i)^2 +
        (∑ a : Fin 3, ((x (a,true)-x (a,false))^2+(y (a,true)-y (a,false))^2))/10 ∧
    2/5 * NormR x y ≤ LossR x y := by
  have e : (∑ i, y i) = -(∑ i, x i) := by linarith
  have z : LossR x y - 2/5 * NormR x y =
      2/15*(∑ i, x i)^2 +
        (∑ a : Fin 3, ((x (a,true)-x (a,false))^2+(y (a,true)-y (a,false))^2))/10 := by
    simp only [p4Q2PZ37BHR_cross,e]
    ring
  refine ⟨z,sub_nonneg.mp ?_⟩
  rw [z]
  positivity

theorem p4Q2PZ37BHR_sharp :
    ∃ x y : Ix → ℝ, (∑ i, x i)+(∑ i, y i) = 0 ∧ 0 < NormR x y ∧
      LossR x y = 2/5 * NormR x y := by
  let x : Ix → ℝ := fun i => ![1,-1,0] i.1
  let y : Ix → ℝ := fun _ => 0
  have h : (∑ i, x i) = 0 := by
    norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,x]
  have e : (∑ i, x i)+(∑ i, y i) = 0 := by simp [h,y]
  refine ⟨x,y,e,?_,?_⟩
  · norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,x,y]
  · apply sub_eq_zero.mp
    rw [(p4Q2PZ37BHR_gap x y e).1,h]
    simp [x,y]

theorem p4Q2PZ37BHR_compare (x y : Ix → ℝ) (h : (∑ i, x i)+(∑ i, y i) = 0)
    (b D m M loss dist : ℝ) (hm : 0 ≤ m)
    (ratio : Real.exp (-(D*|b|))*M ≤ m)
    (lower : m * LossR x y ≤ loss) (upper : dist ≤ M * NormR x y) :
    2/5 * Real.exp (-(D*|b|)) * dist ≤ loss := by
  have hn : 0 ≤ NormR x y := by positivity
  calc
    _ ≤ 2/5 * Real.exp (-(D*|b|)) * (M * NormR x y) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = (Real.exp (-(D*|b|))*M) * (2/5 * NormR x y) := by ring
    _ ≤ m * (2/5 * NormR x y) := mul_le_mul_of_nonneg_right ratio (by positivity)
    _ ≤ m * LossR x y := mul_le_mul_of_nonneg_left (p4Q2PZ37BHR_gap x y h).2 hm
    _ ≤ loss := lower

theorem p4Q2PZ37BHR_tuned (b D m a : ℝ) (hm : 0 < m) (ha : 0 < a) :
    12*m*a ≤ 2/5 * Real.exp (-(D*|b|)) ↔ D*|b| ≤ -Real.log (30*m*a) := by
  have h := Real.log_le_iff_le_exp (show 0 < 30*m*a by positivity) (y := -(D*|b|))
  constructor
  · intro u
    have v := h.mpr (by linarith)
    linarith
  · intro u
    have v := h.mp (by linarith)
    linarith

theorem p4Q2PZ37BHR_cut {A : Type} [MeasurableSpace A] (ν : Measure A)
    (f g : A → ℝ) (Z x y z : ℝ) (hz : 0 < Z)
    (ff : Integrable (fun u => f u*f u) ν) (gg : Integrable (fun u => g u*g u) ν)
    (fg : Integrable (fun u => f u*g u) ν)
    (hy : (∫ u, f u*f u ∂ν) = Z*Real.exp y)
    (hw : (∫ u, g u*g u ∂ν) = Z*Real.exp z)
    (hx : (∫ u, f u*g u ∂ν) = Z*Real.exp x) :
    ∃ F G' : A → ℝ, Integrable (fun u => F u*F u) ν ∧ Integrable (fun u => G' u*G' u) ν ∧
      Integrable (fun u => F u*G' u) ν ∧
      (∫ u, F u*F u ∂ν) = Real.exp y ∧ (∫ u, G' u*G' u ∂ν) = Real.exp z ∧
      (∫ u, F u*G' u ∂ν) = Real.exp x := by
  have sc (a b : A → ℝ) :
      (fun u => a u / Real.sqrt Z * (b u / Real.sqrt Z)) = (fun u => (a u*b u)/Z) := by
    funext u
    rw [div_mul_div_comm,Real.mul_self_sqrt hz.le]
  refine ⟨fun u => f u / Real.sqrt Z,fun u => g u / Real.sqrt Z,?_⟩
  simp only [sc,integral_div,hy,hw,hx,mul_div_cancel_left₀ _ hz.ne']
  exact ⟨ff.div_const _,gg.div_const _,fg.div_const _,trivial,trivial,trivial⟩

theorem p4Q2PZ37BHR_rank {κ : Type} [DecidableEq κ] (L : ℕ) [NeZero L]
    (a : ZMod L) (n : ℕ) (hn : 0 < n) (hl : 2*n ≤ L) (B : Finset κ) (hb : B.Nonempty)
    (occupied next : ZMod L → κ → Prop)
    (full : ∀ x ∈ ArcP L a n, ∀ y ∈ B, occupied x y)
    (keep : ∀ x ∈ ArcP L a n, ∀ y ∈ B, occupied x y →
      next x y ∧ next (a+(n:ZMod L)+(a+n)-1-x) y)
    (r s : ℕ) (best : r = ((ArcP L a n) ×ˢ B).card)
    (bound : (∀ x ∈ ArcP L a (2*n), ∀ y ∈ B, next x y) →
      ((ArcP L a (2*n)) ×ˢ B).card ≤ s) : r < s := by
  let occ := fun x y => x ∈ ArcP L a n ∧ occupied x y
  obtain ⟨cov,lt⟩ := p4Q2PZ37BHQ_rank L a n hn hl B hb occ
    (fun x hx y hy => ⟨hx,full x hx y hy⟩)
  rw [best]
  apply lt_of_lt_of_le lt
  apply bound
  intro x hx y hy
  rcases cov x hx y hy with h|h
  · exact (keep _ h.1 _ hy h.2).1
  · have t := (keep _ h.1 _ hy h.2).2
    rw [show a+(n:ZMod L)+(a+n)-1-(a+n+(a+n)-1-x) = x by ring] at t
    exact t

theorem p4Q2PZ37BHR_boundary (L : ℕ) [NeZero L] (D : Finset IE)
    (A : Cfg) (x : ↥D → G) (Z : ℝ) (s t : Finset IP)
    (ds : Disjoint s t) (inc : Inc D = s ∪ t)
    (E : (((PlaneP × Fin L × Fin L) × (Fin L ⊕ Fin (L-1))) ⊕
      (Fin 12 × Fin L × Fin L × Fin L)) ≃ ↥t)
    (g : (PlaneP × Fin L × Fin L) × (Fin L ⊕ Fin (L-1)) → ℝ)
    (eq : Z = SumY s (Patch D A x) + ∑ i, g i)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 2)
    (hw : ∀ i ∈ t, 0 ≤ WE i (Patch D A x) ∧ WE i (Patch D A x) ≤ 2) :
    |SumY (Inc D) (Patch D A x) - Z| ≤ 48*(L:ℝ)^3-12*(L:ℝ)^2 := by
  let U := Patch D A x
  refine (p4Q2PZ37BHP_surface L).2 (fun i => WE (E i).val U) g _ _ (SumY s U) ?_ eq
    (fun i => hw _ (E i).property) hg
  rw [inc]
  change (∑ p ∈ s ∪ t, WE p U) = (∑ p ∈ s, WE p U) + _
  rw [Finset.sum_union ds]
  apply congrArg ((∑ p ∈ s, WE p U) + ·)
  exact (Finset.sum_attach t (fun i => WE i U)).symm.trans
    (Equiv.sum_comp E (fun i => WE i.val U)).symm

theorem p4Q2PZ37BHR_cloud (q : Fin 7 → G) :
    (∑ p : Fin 7 × Fin 7, Chord (q p.1) (q p.2)^2) ≤ 98 := by
  have h : (∑ i, ∑ j, chi ((q i)⁻¹*q j)) =
      ∑ k : Fin 4, (∑ i, CoordZ (q i) k)^2 := by
    simp_rw [← p4Q2PZ37BGZ_orbit]
    calc
      _ = ∑ i, ∑ k : Fin 4, ∑ j, CoordZ (q i) k * CoordZ (q j) k :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum,← Finset.sum_mul,sq]
  rw [Fintype.sum_prod_type]
  have e (x y : G) : Chord x y ^ 2 = 2 - 2*chi (x⁻¹*y) := by
    rw [p4Q2PZ37BGM_square]
    ring
  simp only [e,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [h]
  have a : 0 ≤ ∑ k : Fin 4, (∑ i, CoordZ (q i) k)^2 := by positivity
  norm_num
  linarith

theorem p4Q2PZ37BHR_layer (q : Fin 7 → G) (s : Finset (Fin 7 × Fin 7)) (hs : s.card = 36) :
    (∑ p ∈ s, Chord (q p.1) (q p.2)) ≤ 297/5 := by
  let d := fun p : Fin 7 × Fin 7 => Chord (q p.1) (q p.2)
  have h : (∑ p ∈ s, d p ^ 2) ≤ 98 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg (d i))).trans (p4Q2PZ37BHR_cloud q)
  have u : (∑ p ∈ s, 30*d p) ≤ ∑ p ∈ s, (9*d p^2+25) :=
    Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (3*d p-5)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,hs] at u
  norm_num at u
  change (∑ p ∈ s, d p) ≤ _
  linarith

theorem p4Q2PZ37BHR_amplitude (q r : Fin 7 → G) (s : Finset (Fin 7 × Fin 7))
    (hs : s.card = 36) (A B : ℝ)
    (decomp : 2*|A-B| ≤ 120+(∑ p ∈ s, Chord (q p.1) (q p.2))+
      (∑ p ∈ s, Chord (r p.1) (r p.2))) :
    |A-B| ≤ 597/5 := by
  linarith [p4Q2PZ37BHR_layer q s hs,p4Q2PZ37BHR_layer r s hs]

theorem p4Q2PZ37BHR_inc (D : Finset IE) (box : Site → Prop)
    (mem : ∀ e : IE, e ∈ D ↔ box e.1) (p : IP) :
    p ∈ Inc D ↔ box p.1 ∨ box (p.1 + Un p.2.1.1) ∨ box (p.1 + Un p.2.1.2) := by
  rw [p4Q2PZ37AYE_incident_mem]
  constructor
  · rintro ⟨e,he,j,hj⟩
    subst e
    have a := (mem _).mp he
    fin_cases j
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr a)
    · exact Or.inl a
  · rintro (h|h|h)
    · exact ⟨IR p 0,(mem _).mpr h,0,rfl⟩
    · exact ⟨IR p 1,(mem _).mpr h,1,rfl⟩
    · exact ⟨IR p 2,(mem _).mpr h,2,rfl⟩

theorem p4Q2PZ37BHR_patch (D : Finset IE) (x : ↥D → G) (A B : Cfg) (p : IP)
    (h : ∀ j, IR p j ∈ D) :
    ∀ j, Patch D A x (IR p j) = Patch D B x (IR p j) := by
  intro j
  simp [p4Q2PZ37AYF_patch,h j]


end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_mirror
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_sides
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_arms
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_counts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_sharp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_tuned
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_cloud
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_amplitude
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_inc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHR_patch
