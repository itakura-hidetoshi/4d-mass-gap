import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralExactStapleAxisHaarThermalRateV5_PZ37BHA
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
local instance bhbProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHB_face (U : Cfg) (p : IP) (t : ℝ) (ht : 0 ≤ t)
    (small : ∀ j : Fin 4, Chord 1 (U (IR p j)) ≤ t) :
    WE p U ≤ 8*t^2 := by
  have mul (x y : G) : Chord 1 (x*y) ≤ Chord 1 x + Chord 1 y := by
    have h := p4Q2PZ37BGT_triangle 1 (x*y) x
    have l := (p4Q2PZ37BGR_isometry 1 y x).1
    rw [mul_one] at l
    have r := (p4Q2PZ37BGR_isometry 1 x x⁻¹).1
    rw [mul_one,inv_mul_cancel] at r
    have a := (p4Q2PZ37BGR_isometry x 1 1).2.2
    rw [inv_one,r] at a
    rwa [← a,l] at h
  have inv (x : G) : Chord 1 x⁻¹ = Chord 1 x := by
    simpa only [inv_one] using (p4Q2PZ37BGR_isometry 1 x 1).2.2
  let v := fun j => U (IR p j)
  have h : Chord 1 (IH U p) ≤ 4*t := by
    change Chord 1 (v 0*v 1*(v 2)⁻¹*(v 3)⁻¹) ≤ _
    have a := mul (v 0*v 1*(v 2)⁻¹) (v 3)⁻¹
    have c := mul (v 0*v 1) (v 2)⁻¹
    rw [inv (v 3)] at a
    rw [inv (v 2)] at c
    linarith only [a,c,mul (v 0) (v 1),small 0,small 1,small 2,small 3]
  have e := p4Q2PZ37BGM_square 1 (IH U p)
  simp only [inv_one,one_mul] at e
  rw [← abs_of_nonneg ht] at h
  have z := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [mul_pow,sq_abs] at z
  simp only [inv_one,one_mul] at z
  linarith only [e,z]

theorem p4Q2PZ37BHB_box (D : Finset IE) (b : ℝ) (hb : 1 ≤ b) :
    Continuous (BoxB D b) ∧ (∀ x, 0 ≤ BoxB D b x) ∧ (∀ x, BoxB D b x ≤ 1) ∧
    Real.exp (-((D.card : ℝ)*KZ b)) ≤ ∫ x, BoxB D b x ∂HaarU D := by
  have ident : BoxB D b = (fun x : ↥D → G => ∏ i : ↥D, BumpY (1/b) (x i)) := rfl
  rw [ident]
  have bp : 0 < b := by linarith
  obtain ⟨hc,hn,hu,_⟩ := p4Q2PZ37BGY_bump (1/b) (by positivity)
  refine ⟨continuous_finset_prod _ (fun i _ => hc.comp (continuous_apply i)),
    fun x => Finset.prod_nonneg (fun _ _ => hn _),
    fun x => Finset.prod_le_one (fun _ _ => hn _) (fun _ _ => hu _),?_⟩
  change _ ≤ ∫ x : ↥D → G, ∏ i : ↥D, BumpY (1/b) (x i) ∂(Measure.pi (fun _ : ↥D => DH))
  have e := integral_fintype_prod_eq_pow (ι := ↥D) (μ := DH) (BumpY (1/b))
  rw [Fintype.card_coe] at e
  refine le_trans ?_ e.symm.le
  rw [← mul_neg,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 2*b*(9*b)^4),← one_div]
  exact p4Q2PZ37BGZ_volume b hb

theorem p4Q2PZ37BHB_trial (D : Finset IE) (b : ℝ) (hb : 1 ≤ b) (A : Cfg)
    (x : ↥D → G) (hx : 0 < BoxB D b x) :
    SumY (Inc D) (Patch D A x) ≤ BoundB D b := by
  have bp : 0 < b := by linarith
  have small (e : IE) (he : e ∈ D) : Chord 1 (Patch D A x e) ≤ 1/b := by
    let i : ↥D := ⟨e,he⟩
    have h : 0 < BumpY (1/b) (x i) := by
      have hn := (p4Q2PZ37BGY_bump (1/b) (by positivity)).2.1 (x i)
      exact hn.lt_of_ne (fun h => hx.ne (Finset.prod_eq_zero (Finset.mem_univ i) h.symm).symm)
    have z : 0 < max 0 (1/b - Real.sqrt (2-2*chi (x i))) := h.trans_le (min_le_right _ _)
    have a := sub_pos.mp ((lt_max_iff.mp z).resolve_left (lt_irrefl _))
    simpa only [inv_one,one_mul,p4Q2PZ37AYF_patch,dif_pos he,i] using a.le
  let outside := fun p : IP => ¬ Finset.image (IR p) Finset.univ ⊆ D
  calc
    _ ≤ ∑ p ∈ Inc D, (8*(1/b)^2 + if outside p then (2 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases h : outside p
      · rw [if_pos h]
        have z := (abs_le.mp (p4Q2PZ37AWJ_char_abs (IH (Patch D A x) p))).1
        linarith only [z,sq_nonneg (1/b)]
      rw [if_neg h,add_zero]
      have hs : Finset.image (IR p) Finset.univ ⊆ D := not_not.mp h
      exact p4Q2PZ37BHB_face _ p _ (by positivity) (fun j =>
        small _ (hs (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)))
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        nsmul_eq_mul,nsmul_eq_mul,mul_comm _ (2 : ℝ)]

theorem p4Q2PZ37BHB_partition (D : Finset IE) (b : ℝ) (hb : 1 ≤ b) (A : Cfg) :
    Real.exp (-(FreeB D b)) ≤ Av D (IW b D) A := by
  obtain ⟨hc,hn,hu,hm⟩ := p4Q2PZ37BHB_box D b hb
  have hp : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have cw := (p4Q2PZ37AYF_weight_cont b D).comp hp
  letI : IsProbabilityMeasure (HaarU D) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
    infer_instance
  have iu := hc.integrable_of_hasCompactSupport (μ := HaarU D) (HasCompactSupport.of_compactSpace _)
  change Real.exp (-(b*BoundB D b + (D.card : ℝ)*KZ b)) ≤ ∫ x, IW b D (Patch D A x) ∂HaarU D
  rw [neg_add,Real.exp_add]
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (iu.const_mul _) (cw.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (fun x => ?_)
  change Real.exp (-(b*BoundB D b))*BoxB D b x ≤ Real.exp (-b*Act (Inc D) (Patch D A x))
  rcases (hn x).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact (Real.exp_pos _).le
  rw [p4Q2PZ37BGY_action,neg_mul]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (hu x)).trans
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BHB_trial D b hb A x h) (by linarith))))

theorem p4Q2PZ37BHB_pressure (D : Finset IE) (b : ℝ) (hb : 1 ≤ b) (A : Cfg) :
    (∫ V, SumY (Inc D) V ∂Single b D A) ≤ FreeB D b / b := by
  letI : IsProbabilityMeasure (HaarU D) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
    infer_instance
  have hp : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have cs : Continuous (SumY (Inc D)) := continuous_finset_sum _ (fun p _ =>
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p)))
  let f := fun x => SumY (Inc D) (Patch D A x)
  let w := fun x => IW b D (Patch D A x)
  let K := FreeB D b
  have cw : Continuous w := (p4Q2PZ37AYF_weight_cont b D).comp hp
  have cf : Continuous f := cs.comp hp
  have iw := cw.integrable_of_hasCompactSupport (μ := HaarU D) (HasCompactSupport.of_compactSpace _)
  have ip : Integrable (fun x => f x*w x) (HaarU D) :=
    (cf.mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : Real.exp (-K) ≤ ∫ x, w x ∂HaarU D := p4Q2PZ37BHB_partition D b hb A
  have pos := (Real.exp_pos _).trans_le hz
  have z : (∫ x, b*(f x*w x) ∂HaarU D) ≤
      ∫ x, (K-1)*w x + Real.exp (-K) ∂HaarU D := by
    refine integral_mono (ip.const_mul _) ((iw.const_mul _).add (integrable_const _)) (fun x => ?_)
    have hw : w x = Real.exp (-b*f x) := by
      change Real.exp (-b*Act (Inc D) (Patch D A x)) = _
      rw [p4Q2PZ37BGY_action]
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-K+b*f x))
      (show 0 ≤ w x from (Real.exp_pos _).le)
    have eq : Real.exp (-K+b*f x)*w x = Real.exp (-K) := by
      rw [hw,← Real.exp_add]
      congr 1
      ring
    rw [eq] at e
    change b*(f x*w x) ≤ (K-1)*w x + Real.exp (-K)
    linarith only [e]
  rw [integral_add (iw.const_mul _) (integrable_const _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul] at z
  rw [p4Q2PZ37AYY_single_expectation b D A _ cs]
  change (∫ x, f x*w x ∂HaarU D) / (∫ x, w x ∂HaarU D) ≤ K / b
  rw [div_le_div_iff₀ pos (by linarith : 0 < b)]
  linarith only [z,hz]

theorem p4Q2PZ37BHB_dlr (D : Finset IE) (b : ℝ) (hb : 1 ≤ b)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    (∫ U, SumY (Inc D) U ∂μ) ≤ FreeB D b / b := by
  have cs : Continuous (SumY (Inc D)) := continuous_finset_sum _ (fun p _ =>
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p)))
  have h := p4Q2PZ37BBZ_integrate b D μ (SumY (Inc D))
    (by rw [hi D]; exact cs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hi D] at h
  rw [h.2]
  have z := integral_mono h.1 (integrable_const (FreeB D b / b))
    (fun U => p4Q2PZ37BHB_pressure D b hb U)
  rw [integral_const,probReal_univ,one_smul] at z
  exact z

theorem p4Q2PZ37BHB_count (D : Finset IE) (U : Cfg) :
    (∑ e ∈ D, SumY (Inc {e}) U) ≤ 4 * SumY (Inc D) U := by
  have eq (e : IE) (he : e ∈ D) : Inc {e} =
      (Inc D).filter (fun p => e ∈ Finset.image (IR p) Finset.univ) := by
    ext p
    rw [Finset.mem_filter,p4Q2PZ37AYE_incident_mem]
    constructor
    · rintro ⟨d,hd,j,hj⟩
      obtain rfl := Finset.mem_singleton.mp hd
      exact ⟨(p4Q2PZ37AYE_incident_mem _ _).mpr ⟨_,he,j,hj⟩,
        Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩⟩
    · rintro ⟨_,h⟩
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact ⟨e,Finset.mem_singleton_self _,j,hj⟩
  calc
    _ = ∑ e ∈ D, ∑ p ∈ Inc D, if e ∈ Finset.image (IR p) Finset.univ then WE p U else 0 := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [eq e he,← Finset.sum_filter]
    _ ≤ _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      let s := D.filter (fun e => e ∈ Finset.image (IR p) Finset.univ)
      have hc : s.card ≤ 4 := by
        refine (Finset.card_le_card (show s ⊆ Finset.image (IR p) Finset.univ from
          fun _ he => (Finset.mem_filter.mp he).2)).trans (Finset.card_image_le.trans ?_)
        simp
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (show (s.card : ℝ) ≤ 4 by exact_mod_cast hc)
        (sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _)))

theorem p4Q2PZ37BHB_multi (D : Finset IE) (b : ℝ) (hb : 1 ≤ b)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (p : IE → Ix → IP) (j : IE → Ix → Fin 4) (chart : ∀ e ∈ D, Chart e (p e) (j e)) :
    (∑ e ∈ D, ∫ U, MinA (Six U (p e) (j e)) ∂μ) ≤ 4*(FreeB D b / b) := by
  have int (S : Finset IP) : Integrable (SumY S) μ := by
    have cs : Continuous (SumY S) := continuous_finset_sum _ (fun q _ =>
      continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont q)))
    exact cs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∑ e ∈ D, ∫ U, SumY (Inc {e}) U ∂μ := by
      refine Finset.sum_le_sum fun e he => ?_
      have c := chart e he
      have eq (U : Cfg) : SumY (Inc {e}) U = ∑ i : Ix, WE (p e i) U := by
        rw [← c.2.1]
        exact Finset.sum_image (fun _ _ _ _ h => c.1 h)
      simp_rw [eq]
      exact (p4Q2PZ37BHA_wilson b (by linarith) μ hi e (p e) (j e) c).1
    _ ≤ _ := by
      rw [← integral_finset_sum _ (fun e _ => int (Inc {e}))]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (p4Q2PZ37BHB_dlr D b hb μ hi) (by norm_num : (0:ℝ) ≤ 4))
      rw [← integral_const_mul]
      exact integral_mono (integrable_finset_sum _ (fun e _ => int (Inc {e})))
        ((int (Inc D)).const_mul _) (p4Q2PZ37BHB_count D)

theorem p4Q2PZ37BHB_average (D : Finset IE) (b : ℝ) (hb : 1 ≤ b)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (p : IE → Ix → IP) (j : IE → Ix → Fin 4) (chart : ∀ e ∈ D, Chart e (p e) (j e))
    (m : ℝ) (flat : ∀ e ∈ D, m ≤ ∫ U, MinA (Six U (p e) (j e)) ∂μ) :
    (D.card : ℝ)*m ≤ 4*(FreeB D b / b) := by
  have z := Finset.sum_le_sum flat
  rw [Finset.sum_const,nsmul_eq_mul] at z
  exact z.trans (p4Q2PZ37BHB_multi D b hb μ hi p j chart)

theorem p4Q2PZ37BHB_jump (d B : ℝ) (hp : 0 ≤ B) (hd : -d ≤ B) :
    |1 - Real.exp (-d)| ≤ Real.exp B * |d| := by
  have h := Real.add_one_le_exp (-d)
  have v := mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (Real.exp_pos (-d)).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at v
  have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd) (abs_nonneg d)
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs d) (Real.exp_pos (-d)).le
  have h3 := mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hp) (abs_nonneg d)
  exact abs_le.mpr ⟨by linarith only [v,h1,h2],by linarith only [h,h3,le_abs_self d]⟩

theorem p4Q2PZ37BHB_endpoint (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (T : Cfg → Cfg) (ht : Continuous T) (f : Obs)
    (a L E B : ℝ) (ha : 0 < a) (hl : 0 ≤ L) (hp : 0 ≤ B) (gap : B - Real.log a ≤ E)
    (drop : ∀ U, f (T U) ≠ 0 → -(b*JumpB D T U) ≤ B)
    (amp : ∀ U, |f (T U)| * |b*JumpB D T U| ≤ Real.exp (-E)*L) :
    Mom μ (fun U => f (T U) * (1 - RatioX b D T U)) ≤ (a*L)^2 := by
  have cr := (p4Q2PZ37BGX_ratio b D T ht).1
  have cg : Continuous (fun U => f (T U) * (1 - RatioX b D T U)) :=
    (f.continuous.comp ht).mul (continuous_const.sub cr)
  refine p4Q2PZ37BGX_moment μ _ cg _ (fun U => ?_)
  by_cases h : f (T U) = 0
  · rw [h,zero_mul,abs_zero]
    exact mul_nonneg ha.le hl
  rw [abs_mul,p4Q2PZ37BGY_ratio]
  refine (mul_le_mul_of_nonneg_left (p4Q2PZ37BHB_jump _ B hp (drop U h)) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (amp U) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (p4Q2PZ37BGF_cost a E B ha gap) hl

theorem p4Q2PZ37BHB_entropy {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (a L E S : ℝ) (ha : 0 < a) (hl : 0 ≤ L)
    (count : (s.card : ℝ) ≤ Real.exp S) (gap : S - Real.log a ≤ E)
    (step : ∀ z ∈ s, w z ≤ (Real.exp (-E)*L)^2) :
    (s.card : ℝ) * ∑ z ∈ s, w z ≤ (a*L)^2 := by
  have h := Finset.sum_le_sum step
  rw [Finset.sum_const,nsmul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,← sq,← mul_pow,← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right count (Real.exp_pos _).le).trans
      (p4Q2PZ37BGF_cost a E S ha gap)) hl) 2

theorem p4Q2PZ37BHB_bill (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (P Q : Cfg → Cfg) (hp : Continuous P) (hq : Continuous Q)
    (f : Obs) (e : IE) (r : ℝ) (bd : ∀ U, |Residual b f e U| ≤ r) :
    BillX b μ D P Q f e ≤ 4*CostQ b μ f e + 4*r^2 := by
  have h := (p4Q2PZ37BGX_cap b μ D P hp f e r (fun U => bd (P U))).2
  have k := (p4Q2PZ37BGX_cap b μ D Q hq f e r (fun U => bd (Q U))).2
  change 4*CostQ b μ f e + 2*(LossX b μ D P f e + LossX b μ D Q f e) ≤ _
  linarith only [h,k]

theorem p4Q2PZ37BHB_scale (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (f : Obs)
    (loc : Local FullT f) (a L E S B : ℝ) (ha : 0 < a) (hl : 0 ≤ L) (hp : 0 ≤ B)
    (count : ((StepsU i k).card : ℝ) ≤ Real.exp S)
    (gap : max S B - Real.log a ≤ E)
    (step : ∀ z ∈ StepsU i k, ∃ r : ℝ, (∀ U, |Residual b f (LinkU i k z) U| ≤ r) ∧
      4*CostQ b μ f (LinkU i k z) + 4*r^2 ≤ (Real.exp (-E)*L)^2)
    (tail : ∀ T : Cfg → Cfg, GoodV (DomV i k) T →
      (∀ U, DeltaE (Six (T U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k) →
      ∀ U, (f (T U) ≠ 0 → -(b*JumpB (DomV i k) T U) ≤ B) ∧
        |f (T U)| * |b*JumpB (DomV i k) T U| ≤ Real.exp (-E)*L) :
    ∃ T : Cfg → Cfg, GoodV (DomV i k) T ∧
      (∀ U, DeltaE (Six (T U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k) ∧
      Mom μ (fun U => f U - f (T U) * RatioX b (DomV i k) T U) ≤ 4*a^2*L^2 := by
  obtain ⟨F,P,Q,hf,anti,edges,cost⟩ := p4Q2PZ37BHA_heat b μ hi i k ne f loc
  refine ⟨F,hf,anti,cost.trans ?_⟩
  have last := p4Q2PZ37BHB_endpoint b μ _ F hf.1 f a L E B ha hl hp
    (by linarith only [gap,le_max_right S B])
    (fun U => (tail F hf anti U).1) (fun U => (tail F hf anti U).2)
  have path := p4Q2PZ37BHB_entropy (StepsU i k) (LoadB b μ i k P Q f) a L E S ha hl count
    (by linarith only [gap,le_max_left S B]) (by
      intro z hz
      obtain ⟨r,bd,cap⟩ := step z hz
      have ed := edges z.1 (Finset.mem_product.mp hz).1 z.2
      exact (p4Q2PZ37BHB_bill b μ _ _ _ ed.1.1 ed.2.1.1 f _ r bd).trans cap)
  change 2 * (((StepsU i k).card : ℝ) * ∑ z ∈ StepsU i k, LoadB b μ i k P Q f z) +
    2 * Mom μ (fun U => f (F U) * (1 - RatioX b (DomV i k) F U)) ≤ _
  linarith only [path,last]

theorem p4Q2PZ37BHB_tuned (b a : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ D : Finset IE, SK (b n) D ∘ₘ μ n = μ n)
    (i k : Ix) (ne : i ≠ k) (f : ℕ → Obs) (loc : ∀ n, Local FullT (f n))
    (L : ℝ) (hl : 0 ≤ L) (ha : ∀ n, 0 < a n) (lim : Tendsto a atTop (𝓝 0))
    (budget : ∀ n, ∃ E S B : ℝ, 0 ≤ B ∧ ((StepsU i k).card : ℝ) ≤ Real.exp S ∧
      max S B - Real.log (a n) ≤ E ∧
      (∀ z ∈ StepsU i k, ∃ r : ℝ, (∀ U, |Residual (b n) (f n) (LinkU i k z) U| ≤ r) ∧
        4*CostQ (b n) (μ n) (f n) (LinkU i k z) + 4*r^2 ≤ (Real.exp (-E)*L)^2) ∧
      ∀ T : Cfg → Cfg, GoodV (DomV i k) T →
        (∀ U, DeltaE (Six (T U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k) →
        ∀ U, (f n (T U) ≠ 0 → -(b n*JumpB (DomV i k) T U) ≤ B) ∧
          |f n (T U)| * |b n*JumpB (DomV i k) T U| ≤ Real.exp (-E)*L) :
    ∃ T : ℕ → Cfg → Cfg,
      (∀ n, GoodV (DomV i k) (T n) ∧
        (∀ U, DeltaE (Six (T n U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k) ∧
        Mom (μ n) (fun U => f n U - f n (T n U) * RatioX (b n) (DomV i k) (T n) U)
          ≤ 4*a n^2*L^2) ∧
      Tendsto (fun n => Mom (μ n) (fun U =>
        f n U - f n (T n U) * RatioX (b n) (DomV i k) (T n) U)) atTop (𝓝 0) := by
  have ex (n : ℕ) : ∃ T : Cfg → Cfg, GoodV (DomV i k) T ∧
      (∀ U, DeltaE (Six (T U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k) ∧
      Mom (μ n) (fun U => f n U - f n (T U) * RatioX (b n) (DomV i k) T U)
        ≤ 4*a n^2*L^2 := by
    obtain ⟨E,S,B,hp,hc,hg,hs,ht⟩ := budget n
    exact p4Q2PZ37BHB_scale _ _ (hi n) i k ne (f n) (loc n) _ _ E S B (ha n) hl hp hc hg hs ht
  choose T h using ex
  have z : Tendsto (fun n => 4*a n^2*L^2) atTop (𝓝 0) := by
    simpa using ((lim.pow 2).const_mul 4).mul_const (L^2)
  exact ⟨T,h,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z
    (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => (h n).2.2)⟩

theorem p4Q2PZ37BHB_block (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset GridX) (b : GridX → GridX) (l : GridX) (c : GridX → ℕ)
    (inj : Function.Injective c) (p : ℕ → KeysX) (w : ℕ → Obs) (F R : GridX → ℝ)
    (rep : ∀ k ∈ FiberB s b l, F k = TermB μ p w (c k) + R k) :
    (∑ k ∈ s, if b k = l then F k else 0) =
      (∑ n ∈ IndexB s b l c, TermX μ (p n).1 (p n).2 (w n)) + ∑ k ∈ FiberB s b l, R k := by
  have one (n : ℕ) : TermB μ p w n = TermX μ (p n).1 (p n).2 (w n) := by
    have z := p4Q2PZ37BGW_block {n} μ (p n).1 (p n).2 w
    simpa only [Finset.sum_singleton] using z.symm
  rw [← Finset.sum_filter]
  change (∑ k ∈ FiberB s b l, F k) =
    (∑ n ∈ (FiberB s b l).image c, TermX μ (p n).1 (p n).2 (w n)) + _
  rw [Finset.sum_image (fun _ _ _ _ h => inj h),← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k hk => by rw [rep k hk,one])

theorem p4Q2PZ37BHB_row (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (hb : 0 < β)
    (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX)
    (c : GridX → ℕ) (inj : Function.Injective c) (p : ℕ → KeysX) (w : ℕ → Obs)
    (R : GridX → ℝ) (a m C A : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (haA : a ≤ A) (hm : 0 < m)
    (mix : ∀ l ∈ s, DecayX l i m a ≤ a → |F l| ≤ C * Real.exp (-((2*m)*a)*DistX l i))
    (far : ∀ l ∈ s, DecayX l i m a ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (near : ∀ l ∈ s, a < DecayX l i m a →
      (∀ k ∈ FiberB s b l, F k = TermB μ p w (c k) + R k) ∧
      ∃ (L : KeysX → ℝ) (H E S : ℝ), 0 ≤ H ∧ (∀ q, 0 ≤ L q) ∧ (∑ q, L q) + H ≤ C ∧
        ((FiberB s b l).card : ℝ) ≤ Real.exp S ∧ S - Real.log a ≤ E ∧
        (∀ k ∈ FiberB s b l, |R k| ≤ Real.exp (-E)*(H*DecayX l i m a)) ∧
        ∀ q : KeysX, q.1 ≠ q.2 →
          let f := GroupX (IndexB s b l c) p w q
          Local FullT f ∧ ∃ J X Y B : ℝ, 0 ≤ J ∧ 0 ≤ B ∧
            J^2*VolB μ β ≤ (L q*DecayX l i m a)^2 ∧
            ((StepsU q.1 q.2).card : ℝ) ≤ Real.exp Y ∧ max Y B - Real.log a ≤ X ∧
            (∀ z ∈ StepsU q.1 q.2, ∃ r : ℝ, (∀ U, |Residual β f (LinkU q.1 q.2 z) U| ≤ r) ∧
              4*CostQ β μ f (LinkU q.1 q.2 z) + 4*r^2 ≤ (Real.exp (-X)*J)^2) ∧
            ∀ T : Cfg → Cfg, GoodV (DomV q.1 q.2) T →
              (∀ U, DeltaE (Six (T U) Fan Slot) q.1 q.2 = -DeltaE (Six U Fan Slot) q.1 q.2) →
              ∀ U, (f (T U) ≠ 0 → -(β*JumpB (DomV q.1 q.2) T U) ≤ B) ∧
                |f (T U)| * |β*JumpB (DomV q.1 q.2) T U| ≤ Real.exp (-X)*J) :
    RowX s i F b a m ≤ a*C*(A+2/(m/2))^3 := by
  refine p4Q2PZ37BHA_row β μ hi hb s i F b a m C ha hC mix ?_ far A haA hm
  intro l hl h
  obtain ⟨rep,L,H,E,S,hH,hL,cap,cnt,gap,small,ctl⟩ := near l hl h
  refine ⟨IndexB s b l c,p,w,L,∑ k ∈ FiberB s b l, R k,H,
    p4Q2PZ37BHB_block μ s b l c inj p w F R rep,hL,?_,
    p4Q2PZ37BGF_entropy _ R a E S H _ ha hH (Real.exp_pos _).le cnt gap small,cap⟩
  intro q
  by_cases ne : q.1 = q.2
  · refine ⟨id,⟨continuous_id,fun _ => ⟨id,MeasurePreserving.id _,fun _ => rfl⟩⟩,?_,?_⟩
    · intro U
      simp [ne]
    have eq (U : Cfg) : RatioX β (DomV q.1 q.2) id U = 1 :=
      div_self (show IW β (DomV q.1 q.2) U ≠ 0 from (Real.exp_pos _).ne')
    let f := GroupX (IndexB s b l c) p w q
    have zero (U : Cfg) : f U - f (id U) * RatioX β (DomV q.1 q.2) id U = 0 := by
      rw [eq,mul_one]
      exact sub_self _
    change (∫ U, (f U - f (id U) * RatioX β (DomV q.1 q.2) id U)^2 ∂μ) * _ ≤ _
    simp_rw [zero]
    rw [zero_pow (by decide : 2 ≠ 0),integral_zero,zero_mul]
    positivity
  obtain ⟨loc,J,X,Y,B,hj,hp,price,size,g,steps,last⟩ := ctl q ne
  obtain ⟨T,ht,anti,v⟩ := p4Q2PZ37BHB_scale β μ hi q.1 q.2 ne
    (GroupX (IndexB s b l c) p w q) loc a J X Y B ha hj hp size g steps last
  refine ⟨T,ht,anti,?_⟩
  have nn : 0 ≤ VolB μ β := (integral_nonneg (fun _ => sq_nonneg _)).trans
    (p4Q2PZ37BHA_Q β hb μ hi q.1 q.2)
  refine (mul_le_mul_of_nonneg_right v nn).trans ?_
  rw [mul_assoc (4*a^2)]
  exact mul_le_mul_of_nonneg_left price (by positivity)

theorem p4Q2PZ37BHB_six (D : Finset IE) : (Inc D).card ≤ D.card * 6 := by
  have eq : Inc D = D.biUnion (fun e => Inc {e}) := by
    ext p
    rw [Finset.mem_biUnion,p4Q2PZ37AYE_incident_mem]
    constructor
    · rintro ⟨e,he,j,hj⟩
      exact ⟨e,he,(p4Q2PZ37AYE_incident_mem _ _).mpr ⟨e,Finset.mem_singleton_self _,j,hj⟩⟩
    · rintro ⟨e,he,hp⟩
      obtain ⟨d,hd,j,hj⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
      have h := Finset.mem_singleton.mp hd
      exact ⟨e,he,j,hj.trans h⟩
  have six (e : IE) : (Inc {e}).card = 6 := by
    obtain ⟨p,j,hp,hj,_⟩ := p4Q2PZ37BGL_chart e
    rw [← hj,Finset.card_image_of_injective _ hp]
    norm_num [Fintype.card_prod]
  rw [eq]
  refine Finset.card_biUnion_le.trans ?_
  simp only [six,Finset.sum_const,smul_eq_mul,le_refl]

theorem p4Q2PZ37BHB_bulk (D : Finset IE) (b : ℝ) (hb : 1 ≤ b) (hn : D.Nonempty)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    (∫ U, SumY (Inc D) U ∂μ) / (D.card : ℝ) ≤
      48*(1/b)^2 + 2*((EdgeB D).card : ℝ)/D.card + KZ b/b := by
  have hp : 0 < (D.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have bp : 0 < b := by linarith
  have hc : ((Inc D).card : ℝ) ≤ (D.card : ℝ) * 6 := by exact_mod_cast p4Q2PZ37BHB_six D
  refine (div_le_div_of_nonneg_right (p4Q2PZ37BHB_dlr D b hb μ hi) hp.le).trans ?_
  change (b*(((Inc D).card : ℝ)*(8*(1/b)^2) + 2*((EdgeB D).card : ℝ)) +
    (D.card : ℝ)*KZ b)/b/D.card ≤ _
  apply (div_le_iff₀ hp).mpr
  apply (div_le_iff₀ bp).mpr
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ 8*(1/b)^2)) bp.le
  rw [add_mul,add_mul,add_mul,div_mul_cancel₀ _ hp.ne']
  have e : KZ b / b * (D.card : ℝ) * b = KZ b * D.card := by field_simp
  rw [e]
  linarith only [h]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_pressure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_dlr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_multi
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_jump
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_bill
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_tuned
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHB_bulk
