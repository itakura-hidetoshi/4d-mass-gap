import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCompensatedHaarPressureWilsonSuppressionV5_PZ37BHDP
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
local instance bheProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHE_out (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T)
    (U : Cfg) (e : IE) (he : e ∉ D) : T U e = U e := by
  obtain ⟨S,_,h⟩ := ht.2 U
  let x := fun a : ↥D => U a.val
  have eq : Patch D U x = U := by
    funext d
    by_cases a : d ∈ D <;> simp [p4Q2PZ37AYF_patch,a,x]
  have t := congrFun (h x) e
  rw [eq] at t
  exact t.trans (by simp [p4Q2PZ37AYF_patch,he])

theorem p4Q2PZ37BHE_exchange (i k : Ix) :
    ∃ T : Cfg → Cfg, GoodV (DomV i k) T ∧ Function.Involutive T ∧
      ∀ U, DD i k (T U) = -DD i k U := by
  by_cases ne : i = k
  · subst k
    refine ⟨id,⟨continuous_id,fun _ => ⟨id,MeasurePreserving.id _,fun _ => rfl⟩⟩,(fun _ => rfl),?_⟩
    intro U
    simp
  obtain ⟨F,_,_,hf,ev,_⟩ := p4Q2PZ37BGV_chain i k ne (PairsU i k) (Finset.Subset.refl _)
  have arm (U : Cfg) (a : IdxU) : F U (Arm a) = SwapV i k U (Arm a) := by
    rw [ev]
    have cov := (p4Q2PZ37BGU_pairs i k ne).2.2.2.2.1 a
    by_cases h : MateU i k a = a
    · rw [if_neg (fun z => (Finset.mem_filter.mp (cov.mpr z)).2 h)]
      exact ((p4Q2PZ37BGU_signed i k ne a U).2 h).symm
    rw [if_pos (cov.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
  refine ⟨F,hf,?_,?_⟩
  · intro U
    funext e
    by_cases h : e ∈ DomV i k
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      have h1 := congrArg Prod.fst (p4Q2PZ37BGU_signed i k ne a (F U)).1
      have h2 := congrArg Prod.snd (p4Q2PZ37BGU_signed i k ne a U).1
      let c := MarkU i k (Arm a).2
      change SwapV i k (F U) (Arm a) = InvT c (F U (Arm (MateU i k a))) at h1
      change SwapV i k U (Arm (MateU i k a)) = InvT c (U (Arm a)) at h2
      rw [arm,h1,arm,h2]
      by_cases z : c = true <;> simp [z]
    rw [p4Q2PZ37BHE_out _ F hf (F U) e h,p4Q2PZ37BHE_out _ F hf U e h]
  have eq (f : Obs) (loc : Local FullT f) (U : Cfg) : f (F U) = f (SwapV i k U) := by
    apply loc
    intro l hl
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
    exact arm U a
  intro U
  have side (l : Ix) : SideE Fan Slot i k l (F U) = SideE Fan Slot i k l (SwapV i k U) :=
    eq ⟨SideE Fan Slot i k l,p4Q2PZ37BGN_side Fan Slot i k l⟩
      (p4Q2PZ37BGP_local (Equiv.refl IE) i k l).2.2 U
  change DeltaE (Six (F U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k
  rw [← p4Q2PZ37BGW_anti i k U,p4Q2PZ37BGN_split Fan Slot i k (F U),
    p4Q2PZ37BGN_split Fan Slot i k (SwapV i k U),side,side]


theorem p4Q2PZ37BHE_ratio (β : ℝ) (D : Finset IE) (T : Cfg → Cfg)
    (inv : Function.Involutive T) (U : Cfg) :
    RatioX β D T (T U) = (RatioX β D T U)⁻¹ := by
  change IW β D (T (T U))/IW β D (T U) = (IW β D (T U)/IW β D U)⁻¹
  rw [inv U,inv_div]

theorem p4Q2PZ37BHE_map (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) :
    μ.map T = μ.withDensity (fun U => ENNReal.ofReal (RatioX β D T U)) := by
  let r := RatioX β D T
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  let d := fun U => ENNReal.ofReal (r U)
  have md : Measurable d := cr.measurable.ennreal_ofReal
  have lt : ∀ᵐ U ∂μ, d U < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq (U : Cfg) : (d U).toReal = r U := ENNReal.toReal_ofReal (pr U).le
  have m : μ.withDensity d Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ U, ENNReal.ofReal (r U) ∂μ) = 1
    have one : (∫ U, r U ∂μ) = 1 := p4Q2PZ37BHD_first β μ hi D T ht
    rw [← ofReal_integral_eq_lintegral_ofReal (p4Q2PZ37BHD_int μ r cr)
      (Filter.Eventually.of_forall fun U => (pr U).le),one,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure (μ.withDensity d) := ⟨m⟩
  change μ.map T = μ.withDensity d
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have h := p4Q2PZ37BGX_change β μ hi D T ht.1 ht.2
    ⟨fun U => f (T U),f.continuous.comp ht.1⟩
  change (∫ U, f (T (T U))*r U ∂μ) = ∫ U, f (T U) ∂μ at h
  simp_rw [show ∀ x, T (T x) = x from inv] at h
  have mf : StronglyMeasurable (fun x => f x) := f.continuous.stronglyMeasurable
  rw [integral_map_of_stronglyMeasurable ht.1.measurable mf,
    integral_withDensity_eq_integral_toReal_smul md lt,← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    change f U * r U = (d U).toReal • f U
    rw [eq,smul_eq_mul,mul_comm])

theorem p4Q2PZ37BHE_change (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) (f : Cfg → ℝ) (mf : Measurable f) :
    (∫ U, f (T U) * RatioX β D T U ∂μ) = ∫ U, f U ∂μ := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  have md := cr.measurable.ennreal_ofReal
  have lt : ∀ᵐ U ∂μ, ENNReal.ofReal (RatioX β D T U) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have h := integral_map_of_stronglyMeasurable (μ := μ) ht.1.measurable
    (mf.comp ht.1.measurable).stronglyMeasurable
  rw [p4Q2PZ37BHE_map β μ hi D T ht inv,
    integral_withDensity_eq_integral_toReal_smul md lt] at h
  change (∫ U, (ENNReal.ofReal (RatioX β D T U)).toReal • f (T U) ∂μ) =
    ∫ U, f (T (T U)) ∂μ at h
  simp_rw [show ∀ x, T (T x) = x from inv] at h
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)) h
  rw [ENNReal.toReal_ofReal (pr U).le,smul_eq_mul,mul_comm]


theorem p4Q2PZ37BHE_L2 (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ) :
    MemLp (fun U => f (T U)) 2 μ := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  have md := cr.measurable.ennreal_ofReal
  have lt : ∀ᵐ U ∂μ, ENNReal.ofReal (RatioX β D T U) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have e : Integrable (fun U => f U ^ 2) (μ.map T) := by
    rw [p4Q2PZ37BHE_map β μ hi D T ht inv,
      integrable_withDensity_iff_integrable_smul' md lt]
    have h (U : Cfg) : (ENNReal.ofReal (RatioX β D T U)).toReal • (f U)^2 =
        RatioX β D T U * (f U)^2 := by rw [ENNReal.toReal_ofReal (pr U).le,smul_eq_mul]
    simp_rw [h]
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cr.continuousOn
    exact hf.integrable_sq.bdd_mul cr.aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => hC U (Set.mem_univ _))
  exact (memLp_two_iff_integrable_sq (mf.comp ht.1.measurable).aestronglyMeasurable).mpr
    ((integrable_map_measure (mf.pow_const 2).aestronglyMeasurable ht.1.measurable.aemeasurable).mp e)

theorem p4Q2PZ37BHE_bary (x y r : ℝ) (hr : 0 < r) :
    |(x+r*y)/(1+r)| ≤ |x|+|y| := by
  rw [abs_div,abs_of_pos (by positivity : 0 < 1+r),div_le_iff₀ (by positivity : 0 < 1+r)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hr]
  linarith [mul_nonneg hr.le (abs_nonneg x),abs_nonneg y]

theorem p4Q2PZ37BHE_pair (r : Cfg → ℝ) (T : Cfg → Cfg) (inv : Function.Involutive T)
    (pos : ∀ U, 0 < r U) (recip : ∀ U, r (T U) = (r U)⁻¹)
    (f : Cfg → ℝ) (U : Cfg) :
    PE r T f (T U) = PE r T f U ∧
    CE r T f (T U) * r U = CE r T f U ∧
    f U - CE r T f U = DE r T f U ∧
    DE r T f (T U) = -DE r T f U ∧
    (f (T U) - PE r T f (T U))*r U = -(f U - PE r T f U) := by
  have h := pos U
  dsimp only
  rw [inv U,recip U]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem p4Q2PZ37BHE_pyth (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T)
    (f p h : Cfg → ℝ) (mf : Measurable f) (mp : Measurable p) (mh : Measurable h)
    (hf : MemLp f 2 μ) (hp : MemLp p 2 μ) (hh : MemLp h 2 μ)
    (orth : ∀ᵐ U ∂μ, (f (T U)-p (T U))*(p (T U)-h (T U))*RatioX β D T U =
      -((f U-p U)*(p U-h U))) :
    Mom μ (fun U => f U-h U) = Mom μ (fun U => f U-p U) + Mom μ (fun U => p U-h U) ∧
    Mom μ (fun U => f U-p U) ≤ Mom μ (fun U => f U-h U) ∧
    (Mom μ (fun U => f U-h U) = Mom μ (fun U => f U-p U) ↔ p =ᵐ[μ] h) := by
  let g := fun U => (f U-h U)^2 - (f U-p U)^2 - (p U-h U)^2
  have mg : Measurable g := by
    unfold g
    fun_prop
  have z := p4Q2PZ37BHE_change β μ hi D T ht inv g mg
  have neg : (∫ U, g (T U)*RatioX β D T U ∂μ) = ∫ U, -g U ∂μ := by
    apply integral_congr_ae
    filter_upwards [orth] with U hu
    dsimp only [g]
    linear_combination 2*hu
  rw [neg,integral_neg] at z
  have zero : (∫ U, g U ∂μ) = 0 := by linarith only [z]
  have a : Integrable (fun U => (f U-h U)^2) μ := (hf.sub hh).integrable_sq
  have b : Integrable (fun U => (f U-p U)^2) μ := (hf.sub hp).integrable_sq
  have c : Integrable (fun U => (p U-h U)^2) μ := (hp.sub hh).integrable_sq
  have d : Integrable (fun U => (f U-h U)^2 - (f U-p U)^2) μ := a.sub b
  unfold g at zero
  rw [integral_sub d c,integral_sub a b] at zero
  have e : Mom μ (fun U => f U-h U) = Mom μ (fun U => f U-p U) + Mom μ (fun U => p U-h U) :=
    by linarith only [zero]
  refine ⟨e,?_,?_⟩
  · rw [e]
    exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
  · rw [e,add_eq_left]
    change (∫ U, (p U-h U)^2 ∂μ) = 0 ↔ _
    rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) c]
    constructor
    · intro he
      filter_upwards [he] with U hu
      change (p U - h U)^2 = 0 at hu
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hu)
    · intro he
      filter_upwards [he] with U hu
      change (p U - h U)^2 = 0
      rw [hu,sub_self]
      norm_num

theorem p4Q2PZ37BHE_invariant (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ) :
    let p := PE (RatioX β D T) T f
    Measurable p ∧ MemLp p 2 μ ∧ (∀ U, p (T U) = p U) ∧
    ∀ h : Cfg → ℝ, Measurable h → MemLp h 2 μ → (∀ᵐ U ∂μ, h (T U) = h U) →
      Mom μ (fun U => f U-h U) = Mom μ (fun U => f U-p U) + Mom μ (fun U => p U-h U) ∧
      Mom μ (fun U => f U-p U) ≤ Mom μ (fun U => f U-h U) ∧
      (Mom μ (fun U => f U-h U) = Mom μ (fun U => f U-p U) ↔ p =ᵐ[μ] h) := by
  intro p
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  have pair := p4Q2PZ37BHE_pair _ T inv pr (p4Q2PZ37BHE_ratio β D T inv) f
  have mt := ht.1.measurable
  have mr := cr.measurable
  have mp : Measurable p := by
    change Measurable (fun U => (f U + RatioX β D T U * f (T U))/(1+RatioX β D T U))
    fun_prop
  have tr := p4Q2PZ37BHE_L2 β μ hi D T ht inv f mf hf
  have hp : MemLp p 2 μ := by
    refine (hf.norm.add tr.norm).mono' mp.aestronglyMeasurable (Filter.Eventually.of_forall fun U => ?_)
    change ‖p U‖ ≤ ‖f U‖ + ‖f (T U)‖
    simp only [Real.norm_eq_abs]
    exact p4Q2PZ37BHE_bary _ _ _ (pr U)
  refine ⟨mp,hp,fun U => (pair U).1,?_⟩
  intro h mh hh fixh
  refine p4Q2PZ37BHE_pyth β μ hi D T ht inv f p h mf mp mh hf hp hh ?_
  filter_upwards [fixh] with U hu
  have u : p (T U) = p U := (pair U).1
  have v : (f (T U) - p (T U))*RatioX β D T U = -(f U-p U) := (pair U).2.2.2.2
  rw [mul_right_comm,v,u,hu,neg_mul]
theorem p4Q2PZ37BHE_compensated (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ) :
    let p := CE (RatioX β D T) T f
    Measurable p ∧ MemLp p 2 μ ∧ (∀ U, p (T U)*RatioX β D T U = p U) ∧
    ∀ h : Cfg → ℝ, Measurable h → MemLp h 2 μ → (∀ᵐ U ∂μ, h (T U)*RatioX β D T U = h U) →
      Mom μ (fun U => f U-h U) = Mom μ (fun U => f U-p U) + Mom μ (fun U => p U-h U) ∧
      Mom μ (fun U => f U-p U) ≤ Mom μ (fun U => f U-h U) ∧
      (Mom μ (fun U => f U-h U) = Mom μ (fun U => f U-p U) ↔ p =ᵐ[μ] h) := by
  intro p
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  have pair := p4Q2PZ37BHE_pair _ T inv pr (p4Q2PZ37BHE_ratio β D T inv) f
  have mt := ht.1.measurable
  have mr := cr.measurable
  have mp : Measurable p := by
    change Measurable (fun U => (RatioX β D T U * (f U + f (T U)))/(1+RatioX β D T U))
    fun_prop
  have tr := p4Q2PZ37BHE_L2 β μ hi D T ht inv f mf hf
  have hp : MemLp p 2 μ := by
    refine (hf.norm.add tr.norm).mono' mp.aestronglyMeasurable (Filter.Eventually.of_forall fun U => ?_)
    change ‖p U‖ ≤ ‖f U‖ + ‖f (T U)‖
    simp only [Real.norm_eq_abs]
    let r := RatioX β D T U
    have hr : 0 < r := pr U
    change |r*(f U+f (T U))/(1+r)| ≤ _
    rw [abs_div,abs_mul,abs_of_pos hr,abs_of_pos (by positivity : 0 < 1+r),
      div_le_iff₀ (by positivity : 0 < 1+r)]
    have q := mul_le_mul_of_nonneg_left (abs_add_le (f U) (f (T U))) hr.le
    linarith only [q,abs_nonneg (f U),abs_nonneg (f (T U))]
  refine ⟨mp,hp,fun U => (pair U).2.1,?_⟩
  intro h mh hh fixh
  refine p4Q2PZ37BHE_pyth β μ hi D T ht inv f p h mf mp mh hf hp hh ?_
  filter_upwards [fixh] with U hu
  have a : p (T U)*RatioX β D T U = p U := (pair U).2.1
  have v : f (T U) - p (T U) = -(f U - p U) :=
    (pair (T U)).2.2.1.trans ((pair U).2.2.2.1.trans (congrArg Neg.neg (pair U).2.2.1.symm))
  have diff : (p (T U)-h (T U))*RatioX β D T U = p U-h U := by
    rw [sub_mul,a,hu]
  rw [mul_assoc,diff,v,neg_mul]


theorem p4Q2PZ37BHE_factor (β : ℝ) (D : Finset IE) (T : Cfg → Cfg) (h : Cfg → ℝ)
    (U : Cfg) :
    h (T U) * RatioX β D T U = h U ↔
      h (T U) / ZD β D (T U) = h U / ZD β D U := by
  have p := (p4Q2PZ37BHD_Z β D).2.1
  rw [div_eq_div_iff (p (T U)).ne' (p U).ne',← (p4Q2PZ37BHD_Z β D).2.2 T U]
  rw [mul_left_comm (h (T U)),mul_comm (h U)]
  exact ⟨congrArg (fun x => ZD β D (T U)*x),fun e => mul_left_cancel₀ (p (T U)).ne' e⟩

theorem p4Q2PZ37BHE_split (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix)
    (T : Cfg → Cfg) (ht : GoodV (DomV i k) T) (inv : Function.Involutive T)
    (anti : ∀ U, DD i k (T U) = -DD i k U) (f : Cfg → ℝ) (cf : Continuous f) :
    let r := RatioX β (DomV i k) T
    PhiE μ i k f = PhiE μ i k (DE r T f) ∧
    2*Mom μ (DE r T f) = (∫ U, (f U-r U*f (T U))^2/(1+r U) ∂μ) ∧
    |PhiE μ i k f| ≤ LossE μ r T f i k := by
  intro r
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β (DomV i k) T ht.1
  have pos (U : Cfg) : 0 < 1+r U := add_pos zero_lt_one (pr U)
  let g := DE r T f
  let p := CE r T f
  have cg : Continuous g := (cf.sub (cr.mul (cf.comp ht.1))).div
    (continuous_const.add cr) (fun U => (pos U).ne')
  have cp : Continuous p := (cr.mul (cf.add (cf.comp ht.1))).div
    (continuous_const.add cr) (fun U => (pos U).ne')
  have pair := p4Q2PZ37BHE_pair r T inv pr (p4Q2PZ37BHE_ratio β _ T inv) f
  have cd : Continuous (DD i k) := (p4Q2PZ37BGW_cont i k).2
  have z := (p4Q2PZ37BGY_tilt β μ hi i k T ht anti ⟨p,cp⟩).1
  change 2 * PhiE μ i k p = ∫ U, (p U-p (T U)*r U)*DD i k U ∂μ at z
  have vanish (U : Cfg) : p U-p (T U)*r U = 0 := sub_eq_zero.mpr (pair U).2.1.symm
  simp_rw [vanish,zero_mul,integral_zero] at z
  have zero := (mul_eq_zero.mp z).resolve_left (by norm_num)
  have e : PhiE μ i k f = PhiE μ i k g := by
    have point (U : Cfg) : g U * DD i k U = f U * DD i k U - p U * DD i k U := by
      rw [← sub_mul,show f U-p U = g U from (pair U).2.2.1]
    change _ = ∫ U, g U * DD i k U ∂μ
    simp_rw [point]
    rw [integral_sub (p4Q2PZ37BHD_int μ (fun U => f U * DD i k U) (cf.mul cd))
      (p4Q2PZ37BHD_int μ (fun U => p U * DD i k U) (cp.mul cd))]
    exact (sub_eq_self.mpr zero).symm
  refine ⟨e,?_,?_⟩
  · have m : (∫ U, g (T U)^2*r U ∂μ) = ∫ U, g U^2 ∂μ :=
      p4Q2PZ37BGX_change β μ hi _ T ht.1 ht.2 ⟨fun U => g U^2,cg.pow 2⟩
    have eq (U : Cfg) : (f U-r U*f (T U))^2/(1+r U) = g U^2 + g (T U)^2*r U := by
      rw [show g (T U) = -g U from (pair U).2.2.2.1]
      change _ = ((f U-r U*f (T U))/(1+r U))^2 + (-((f U-r U*f (T U))/(1+r U)))^2*r U
      have h := pos U
      field_simp
    simp_rw [eq]
    rw [integral_add (p4Q2PZ37BHD_int μ (fun U => g U^2) (cg.pow 2))
      (p4Q2PZ37BHD_int μ (fun U => g (T U)^2*r U) (((cg.comp ht.1).pow 2).mul cr)),m]
    exact two_mul _
  · rw [e]
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le
      (Real.sqrt_le_sqrt (p4Q2PZ37BGW_cs μ g (DD i k) cg cd))

theorem p4Q2PZ37BHE_transfer (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k)
    (T : Cfg → Cfg) (ht : GoodV (DomV i k) T) (inv : Function.Involutive T)
    (anti : ∀ U, DD i k (T U) = -DD i k U) (p : IP) :
    let D := DomV i k
    let r := RatioX β D T
    let v := fun U => WE p U * ZD β D U
    let g := BareE β D p
    PhiE μ i k (WE p) - PhiE μ i k v = PhiE μ i k (DE r T g) ∧
    |PhiE μ i k (WE p) - PhiE μ i k v| ≤ LossE μ r T g i k ∧
    |PhiE μ i k v| ≤ 12*Real.exp (-β*(if i.2 = k.2 then 56 else 72)) := by
  intro D r v g
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  have cz := (p4Q2PZ37BHD_Z β D).1
  have cv : Continuous v := cp.mul cz
  have cg : Continuous g := cp.mul (continuous_const.sub cz)
  have cd : Continuous (DD i k) := (p4Q2PZ37BGW_cont i k).2
  have sub : PhiE μ i k (WE p) - PhiE μ i k v = PhiE μ i k g := by
    change (∫ U, WE p U*DD i k U ∂μ) - (∫ U, v U*DD i k U ∂μ) = _
    rw [← integral_sub (p4Q2PZ37BHD_int μ (fun U => WE p U * DD i k U) (cp.mul cd))
      (p4Q2PZ37BHD_int μ (fun U => v U * DD i k U) (cv.mul cd))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
      change WE p U*DD i k U - WE p U*ZD β D U*DD i k U = WE p U*(1-ZD β D U)*DD i k U
      ring)
  obtain ⟨eq,_,bound⟩ := p4Q2PZ37BHE_split β μ hi i k T ht inv anti g cg
  refine ⟨sub.trans eq,(congrArg abs sub).trans_le bound,?_⟩
  let z := ZD β D
  let w : Obs := ⟨fun U => v U - z U,cv.sub cz⟩
  have zero : (∫ U, z U * DD i k U ∂μ) = 0 := by
    have h := p4Q2PZ37BHD_cancel β μ hi i k T ht anti (1 : Obs) (fun _ => rfl)
    simpa only [ContinuousMap.one_apply,one_mul] using h
  have e : PhiE μ i k w = PhiE μ i k v := by
    have point (U : Cfg) : w U * DD i k U = v U*DD i k U - z U*DD i k U := sub_mul _ _ _
    change (∫ U, w U * DD i k U ∂μ) = _
    simp_rw [point]
    rw [integral_sub (p4Q2PZ37BHD_int μ (fun U => v U*DD i k U) (cv.mul cd))
      (p4Q2PZ37BHD_int μ (fun U => z U*DD i k U) (cz.mul cd)),zero,sub_zero]
  have count : ((Inc D).card : ℝ) = if i.2 = k.2 then 56 else 72 := by
    have h : (Inc D).card = if i.2 = k.2 then 56 else 72 :=
      (p4Q2PZ37BGU_support i k ne (fun _ => 1) (fun _ => 1) β).2.2.1
    rw [h]
    split <;> norm_num
  have m := p4Q2PZ37BHDP_dlr β μ hi D
  rw [count] at m
  have iw := p4Q2PZ37BHD_int μ (fun U => w U * DD i k U) (w.continuous.mul cd)
  rw [← e]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ U, 12*z U ∂μ := by
      have iw' : Integrable (fun U => |w U * DD i k U|) μ := iw.abs
      refine integral_mono iw' ((p4Q2PZ37BHD_int μ z cz).const_mul _) fun U => ?_
      have h : |w U| ≤ z U := by
        have idw : w U = -chi (IH U p)*z U := by
          change (1-chi (IH U p))*z U-z U = _
          ring
        have hp : 0 < z U := Real.exp_pos _
        rw [idw,abs_mul,abs_neg,abs_of_pos hp]
        exact mul_le_of_le_one_left hp.le (p4Q2PZ37AWJ_char_abs _)
      rw [abs_mul,mul_comm]
      exact mul_le_mul (p4Q2PZ37BHDP_delta i k U) h (abs_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left m (by norm_num)


theorem p4Q2PZ37BHE_pressure (β a : ℝ) (ha : 0 < a) (i k : Ix) (ne : i ≠ k) :
    let n : ℝ := if i.2 = k.2 then 56 else 72
    let l : ℝ := if i.2 = k.2 then 18 else 27
    ((StepsU i k).card : ℝ)*Real.exp (-β*((Inc (DomV i k)).card : ℝ)) ≤ a ↔
      Real.log l - Real.log a ≤ β*n := by
  intro n l
  have size : ((StepsU i k).card : ℝ) = l := by
    rw [(p4Q2PZ37BGU_pairs i k ne).2.2.2.2.2.2.2]
    unfold l
    split <;> norm_num
  have count : ((Inc (DomV i k)).card : ℝ) = n := by
    have h : (Inc (DomV i k)).card = if i.2 = k.2 then 56 else 72 :=
      (p4Q2PZ37BGU_support i k ne (fun _ => 1) (fun _ => 1) β).2.2.1
    rw [h]
    unfold n
    split <;> norm_num
  have hl : 0 < l := by unfold l; split <;> norm_num
  rw [size,count,← Real.log_le_log_iff (by positivity) ha,Real.log_mul hl.ne'
    (Real.exp_pos _).ne',Real.log_exp]
  constructor <;> intro h <;> linarith

theorem p4Q2PZ37BHE_power (a β κ b N : ℝ) (ha : 0 < a)
    (tune : β = κ*(-Real.log a)+b) :
    Real.exp (-β*N) = Real.exp (-b*N)*a^(κ*N) := by
  rw [Real.rpow_def_of_pos ha,← Real.exp_add,tune]
  congr 1
  ring

theorem p4Q2PZ37BHE_exponent (a β : ℕ → ℝ) (L N κ γ : ℝ)
    (hl : 0 < L) (hn : 0 ≤ N) (ha : ∀ n, 0 < a n) (lim : Tendsto a atTop (𝓝 0))
    (slope : ∀ᶠ n in atTop, κ*(-Real.log (a n)) ≤ β n) (gap : γ < κ*N) :
    ∀ᶠ n in atTop, L*Real.exp (-(β n)*N) ≤ (a n)^γ := by
  have h : Tendsto (fun n => Real.log (a n)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨lim,Filter.Eventually.of_forall ha⟩)
  filter_upwards [slope,h.eventually (eventually_le_atBot (-Real.log L/(κ*N-γ)))] with n s t
  have u := (le_div_iff₀ (sub_pos.mpr gap)).mp t
  have v := mul_le_mul_of_nonneg_right s hn
  rw [Real.rpow_def_of_pos (ha n),← Real.exp_log hl,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [u,v])

theorem p4Q2PZ37BHE_steps (a β : ℕ → ℝ) (κ : ℝ)
    (ha : ∀ n, 0 < a n) (lim : Tendsto a atTop (𝓝 0))
    (slope : ∀ᶠ n in atTop, κ*(-Real.log (a n)) ≤ β n) (hk : 1/56 < κ) :
    ∀ᶠ n in atTop, (Real.log 18 - Real.log (a n) ≤ β n*56) ∧
      (Real.log 27 - Real.log (a n) ≤ β n*72) := by
  have f (L N : ℝ) (hl : 0 < L) (hn : 0 ≤ N) (gap : 1 < κ*N) :
      ∀ᶠ n in atTop, Real.log L - Real.log (a n) ≤ β n*N := by
    filter_upwards [p4Q2PZ37BHE_exponent a β L N κ 1 hl hn ha lim slope gap] with n h
    rw [Real.rpow_one,← Real.log_le_log_iff (by positivity) (ha n),Real.log_mul hl.ne'
      (Real.exp_pos _).ne',Real.log_exp] at h
    linarith only [h]
  exact (f 18 56 (by norm_num) (by norm_num) (by linarith)).and
    (f 27 72 (by norm_num) (by norm_num) (by linarith))

theorem p4Q2PZ37BHE_near (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k)
    (T : Cfg → Cfg) (ht : GoodV (DomV i k) T) (inv : Function.Involutive T)
    (anti : ∀ U, DD i k (T U) = -DD i k U)
    (p : IdxU × Fin 3 → IP) (v : IdxU × Fin 3 → ℝ) (M a u C L H : ℝ)
    (ha : 0 < a) (hu : 0 ≤ u) (hl : 0 ≤ L) (cap : 12*L+H ≤ C)
    (amp : ∀ x ∈ StepsU i k, |v x| ≤ L*u)
    (gap : Real.log (if i.2 = k.2 then 18 else 27) - Real.log a ≤ β*(if i.2 = k.2 then 56 else 72))
    (loss : |M - ∑ x ∈ StepsU i k, v x*PhiE μ i k (WE (p x))| +
      (∑ x ∈ StepsU i k, |v x| * LossE μ (RatioX β (DomV i k) T) T
        (BareE β (DomV i k) (p x)) i k) ≤ a*H*u) :
    |M| ≤ a*C*u := by
  let s := StepsU i k
  let W := fun x => v x * PhiE μ i k (WE (p x))
  let Y := fun x => v x * PhiE μ i k (fun U => WE (p x) U * ZD β (DomV i k) U)
  let N : ℝ := if i.2 = k.2 then 56 else 72
  let l : ℝ := if i.2 = k.2 then 18 else 27
  have lp : 0 < l := by unfold l; split <;> norm_num
  have count : (s.card : ℝ) ≤ Real.exp (Real.log l) := by
    rw [Real.exp_log lp]
    unfold s l
    rw [(p4Q2PZ37BGU_pairs i k ne).2.2.2.2.2.2.2]
    split <;> norm_num
  have z := p4Q2PZ37BHE_transfer β μ hi i k ne T ht inv anti
  have y : |∑ x ∈ s, Y x| ≤ a*(12*L)*u := by
    refine p4Q2PZ37BGF_entropy s Y a (β*N) (Real.log l) (12*L) u ha (by positivity)
      hu count gap ?_
    intro x hx
    unfold Y
    rw [abs_mul]
    refine (mul_le_mul (amp x hx) (z (p x)).2.2 (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [neg_mul]
    unfold N
    ring
  have d : |M - ∑ x ∈ s, W x| + |∑ x ∈ s, (W x - Y x)| ≤ a*H*u := by
    refine le_trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum ?_))) loss
    intro x _
    unfold W Y
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (z (p x)).2.1 (abs_nonneg _)
  have e : M = (M-∑ x ∈ s, W x) + (∑ x ∈ s, (W x-Y x)) + ∑ x ∈ s, Y x := by
    rw [Finset.sum_sub_distrib]
    ring
  calc
    |M| = |(M-∑ x ∈ s, W x) + (∑ x ∈ s, (W x-Y x)) + ∑ x ∈ s, Y x| := congrArg abs e
    _ ≤ a*H*u + a*(12*L)*u := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans d) y)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap ha.le) hu]


theorem p4Q2PZ37BHE_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A κ : ℝ) (hm : 0 < m) (hC : 0 ≤ C) (hk : 1/56 < κ)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (slope : ∀ᶠ n in atTop, κ*(-Real.log (a n)) ≤ β n)
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      |F n l| ≤ C * Real.exp (-((2*m)*a n)*DistX l (i n)))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (j k : Ix) (T : Cfg → Cfg) (p : IdxU × Fin 3 → IP) (v : IdxU × Fin 3 → ℝ) (L H : ℝ),
        j ≠ k ∧ GoodV (DomV j k) T ∧ Function.Involutive T ∧
        (∀ U, DD j k (T U) = -DD j k U) ∧ 0 ≤ L ∧ 12*L+H ≤ C ∧
        (∀ x ∈ StepsU j k, |v x| ≤ L*DecayX l (i n) m (a n)) ∧
        |(∑ t ∈ s n, if b n t = l then F n t else 0) -
          ∑ x ∈ StepsU j k, v x*PhiE (μ n) j k (WE (p x))| +
          (∑ x ∈ StepsU j k, |v x| * LossE (μ n) (RatioX (β n) (DomV j k) T) T
            (BareE (β n) (DomV j k) (p x)) j k) ≤ a n*H*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have gap := p4Q2PZ37BHE_steps a β κ (fun n => (scale n).1) ha slope hk
  have bd : ∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3 := by
    filter_upwards [gap,mix,far,near] with n hg hmix hfar hnear
    refine p4Q2PZ37BHD_row (β n) (μ n) (hi n) (s n) (i n) (F n) (b n)
      Encodable.encode Encodable.encode_injective (fun _ => default) (fun _ => 0)
      (a n) m C A (scale n).1 hC (scale n).2 hm ?_
    intro l hl
    right
    rcases le_or_gt (DecayX l (i n) m (a n)) (a n) with h|h
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((hfar l hl h l hl).2 rfl)]
        exact p4Q2PZ37BGF_tail _ C m (a n) _ hC (hmix l hl h) h
      · intro k hk' ne
        exact if_neg (fun e => ne ((hfar l hl h k hk').1 e))
    obtain ⟨j,k,T,p,v,L,H,ne,ht,inv,anti,hl',cap,amp,loss⟩ := hnear l hl h
    refine p4Q2PZ37BHE_near (β n) (μ n) (hi n) j k ne T ht inv anti p v _ (a n)
      _ C L H (scale n).1 (Real.exp_pos _).le hl' cap amp ?_ loss
    split
    · exact hg.1
    · exact hg.2
  have pos (n : ℕ) : 0 ≤ RowX (s n) (i n) (F n) (b n) (a n) m := by
    have h := (scale n).1
    apply Finset.sum_nonneg
    intro l _
    positivity
  have lim : Tendsto (fun n => a n*C*(A+2/(m/2))^3) atTop (𝓝 0) := by
    simpa using (ha.mul_const C).mul_const ((A+2/(m/2))^3)
  exact ⟨bd,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Filter.Eventually.of_forall pos) bd⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_out
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_change
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_L2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_bary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_pyth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_compensated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_pressure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_exponent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_steps
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHE_uniform
