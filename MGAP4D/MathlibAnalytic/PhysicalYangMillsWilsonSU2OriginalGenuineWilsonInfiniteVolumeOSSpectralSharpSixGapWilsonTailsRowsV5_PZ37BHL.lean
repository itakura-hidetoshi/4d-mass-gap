import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSupportGapsProjectedWilsonBlocksV5_PZ37BHK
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
local instance bhlProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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


theorem p4Q2PZ37BHL_order (f : PotJ) :
    ∃ e : Fin 6 ≃ Ix, Monotone (fun i => f (e i)) := by
  let w := fun i : Fin 6 => (i.val : ℝ)
  let D := fun e : Fin 6 ≃ Ix => ∑ i : Fin 6, w i * f (e i)
  let e₀ : Fin 6 ≃ Ix := (Fintype.equivFinOfCardEq (show Fintype.card Ix = 6 by decide)).symm
  obtain ⟨e,_,best⟩ := Finset.exists_max_image Finset.univ D
    (show (Finset.univ : Finset (Fin 6 ≃ Ix)).Nonempty from ⟨e₀,Finset.mem_univ _⟩)
  refine ⟨e,?_⟩
  intro i j hij
  rcases hij.eq_or_lt with h|h
  · rw [h]
  have hw : w i < w j := Nat.cast_lt.mpr (show i.val < j.val from h)
  let t := (Equiv.swap i j).trans e
  have point (k : Fin 6) : w k * f (t k) = w k * f (e k) +
      (if k = i then w i*(f (e j)-f (e i)) else 0) +
      (if k = j then w j*(f (e i)-f (e j)) else 0) := by
    by_cases a : k = i
    · subst k
      simp [t,h.ne]
      ring
    by_cases b : k = j
    · subst k
      simp [t,h.ne.symm]
      ring
    simp [t,Equiv.swap_apply_of_ne_of_ne a b,a,b]
  have u := best t (Finset.mem_univ _)
  unfold D at u
  simp_rw [point] at u
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at u
  change f (e i) ≤ f (e j)
  by_contra! rev
  linarith only [u,mul_pos (sub_pos.mpr hw) (sub_pos.mpr rev)]

theorem p4Q2PZ37BHL_six (e : Fin 6 ≃ Ix) (f : PotJ) :
    (∑ u : Ix, f u) = f (e 0) + (f (e 1) + (f (e 2) + (f (e 3) + (f (e 4) + f (e 5))))) := by
  rw [← Equiv.sum_comp e f]
  simp [Fin.sum_univ_succ]

theorem p4Q2PZ37BHL_cut (A : EdgesJ) (f c : PotJ) (l r : ℝ) (h : l ≤ r)
    (splitC : ∀ u, (c u = 0 ∧ f u ≤ l) ∨ (c u = 1 ∧ r ≤ f u)) :
    let B := ∑ u : Ix, LapJ A f u * c u
    (r-l)*B ≤ B^2 := by
  intro B
  let X := fun u v => GradJ A f u v * (c u-c v)
  have dich (u v : Ix) : X u v = 0 ∨ r-l ≤ X u v := by
    change (if (u,v) ∈ A then f u-f v else 0)*(c u-c v) = 0 ∨
      r-l ≤ (if (u,v) ∈ A then f u-f v else 0)*(c u-c v)
    split
    · rcases splitC u with ⟨a,b⟩|⟨a,b⟩ <;> rcases splitC v with ⟨d,g⟩|⟨d,g⟩ <;>
        rw [a,d] <;> first | (left; ring1) | (right; linarith)
    · left
      rw [zero_mul]
  have pos (u v : Ix) : 0 ≤ X u v := (dich u v).elim (fun e => e.ge) (le_trans (sub_nonneg.mpr h))
  have eq : (∑ u : Ix, ∑ v : Ix, X u v) = B := p4Q2PZ37BHI_pairing (GradJ A f) c
  by_cases b : r-l ≤ B
  · rw [sq]
    exact mul_le_mul_of_nonneg_right b (le_trans (sub_nonneg.mpr h) b)
  have z : B = 0 := by
    rw [← eq]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    rcases dich u v with e|e
    · exact e
    exfalso
    apply b
    rw [← eq]
    exact e.trans ((Finset.single_le_sum (f := X u) (fun j _ => pos u j) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f := fun i => ∑ j : Ix, X i j)
        (fun i _ => Finset.sum_nonneg fun j _ => pos i j) (Finset.mem_univ u)))
  rw [z]
  norm_num

theorem p4Q2PZ37BHL_sos (a b c d e : ℝ) :
    (2-Real.sqrt 3)*(a^2+b^2+c^2+d^2+e^2) ≤
      a^2+(b-a)^2+(c-b)^2+(d-c)^2+(e-d)^2+e^2 := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < s := Real.sqrt_pos.2 (by norm_num)
  apply le_of_mul_le_mul_left _ hp
  change s*((2-s)*(a^2+b^2+c^2+d^2+e^2)) ≤ _
  linarith only [sq_nonneg (s*a-b),sq_nonneg (s*e-d),sq_nonneg (2*b-s*c),
    sq_nonneg (2*d-s*c),congrArg (fun x : ℝ => x*(b^2+d^2)) hs]


theorem p4Q2PZ37BHL_gap (A : EdgesJ) : GapJ A (2-Real.sqrt 3) := by
  intro f
  obtain ⟨e,he⟩ := p4Q2PZ37BHL_order f
  let b := LapJ A f
  have cut (i j : Fin 6) (h : i.val+1 = j.val) :
      let x := ∑ u : Ix, b u * (if i < e.symm u then (1:ℝ) else 0)
      (f (e j)-f (e i))*x ≤ x^2 := by
    have le : i ≤ j := by omega
    apply p4Q2PZ37BHL_cut A f (fun u => if i < e.symm u then 1 else 0) _ _ (he le)
    intro u
    by_cases d : i < e.symm u
    · right
      refine ⟨if_pos d,?_⟩
      have k : j ≤ e.symm u := by omega
      simpa using he k
    · left
      refine ⟨if_neg d,?_⟩
      simpa using he (le_of_not_gt d)
  have h0 : (f (e 1)-f (e 0))*(b (e 1)+(b (e 2)+(b (e 3)+(b (e 4)+b (e 5))))) ≤ (b (e 1)+(b (e 2)+(b (e 3)+(b (e 4)+b (e 5)))))^2 := by
    have t := cut 0 1 (by decide)
    dsimp only at t
    rw [p4Q2PZ37BHL_six e] at t
    simp +decide only [Equiv.symm_apply_apply, ite_true, ite_false, mul_one, mul_zero, zero_add] at t
    exact t
  have h1 : (f (e 2)-f (e 1))*(b (e 2)+(b (e 3)+(b (e 4)+b (e 5)))) ≤ (b (e 2)+(b (e 3)+(b (e 4)+b (e 5))))^2 := by
    have t := cut 1 2 (by decide)
    dsimp only at t
    rw [p4Q2PZ37BHL_six e] at t
    simp +decide only [Equiv.symm_apply_apply, ite_true, ite_false, mul_one, mul_zero, zero_add] at t
    exact t
  have h2 : (f (e 3)-f (e 2))*(b (e 3)+(b (e 4)+b (e 5))) ≤ (b (e 3)+(b (e 4)+b (e 5)))^2 := by
    have t := cut 2 3 (by decide)
    dsimp only at t
    rw [p4Q2PZ37BHL_six e] at t
    simp +decide only [Equiv.symm_apply_apply, ite_true, ite_false, mul_one, mul_zero, zero_add] at t
    exact t
  have h3 : (f (e 4)-f (e 3))*(b (e 4)+b (e 5)) ≤ (b (e 4)+b (e 5))^2 := by
    have t := cut 3 4 (by decide)
    dsimp only at t
    rw [p4Q2PZ37BHL_six e] at t
    simp +decide only [Equiv.symm_apply_apply, ite_true, ite_false, mul_one, mul_zero, zero_add] at t
    exact t
  have h4 : (f (e 5)-f (e 4))*b (e 5) ≤ b (e 5)^2 := by
    have t := cut 4 5 (by decide)
    dsimp only at t
    rw [p4Q2PZ37BHL_six e] at t
    simp +decide only [Equiv.symm_apply_apply, ite_true, ite_false, mul_one, mul_zero, zero_add] at t
    exact t
  have z : (∑ u : Ix, b u) = 0 := p4Q2PZ37BHI_total (GradJ A f)
  rw [p4Q2PZ37BHL_six e] at z
  have s := p4Q2PZ37BHL_sos ((b (e 1)+(b (e 2)+(b (e 3)+(b (e 4)+b (e 5)))))) ((b (e 2)+(b (e 3)+(b (e 4)+b (e 5))))) ((b (e 3)+(b (e 4)+b (e 5)))) ((b (e 4)+b (e 5))) (b (e 5))
  have c : 0 < 2-Real.sqrt 3 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have v : NormJ (GradJ A f) ≤ (b (e 1)+(b (e 2)+(b (e 3)+(b (e 4)+b (e 5)))))^2+(b (e 2)+(b (e 3)+(b (e 4)+b (e 5))))^2+(b (e 3)+(b (e 4)+b (e 5)))^2+(b (e 4)+b (e 5))^2+b (e 5)^2 := by
    rw [p4Q2PZ37BHJ_green]
    change (∑ u : Ix, b u * f u) ≤ _
    rw [p4Q2PZ37BHL_six e]
    linarith only [h0,h1,h2,h3,h4,congrArg (fun x : ℝ => x*f (e 0)) z]
  refine (mul_le_mul_of_nonneg_left v c.le).trans (s.trans ?_)
  change _ ≤ ∑ u : Ix, b u ^ 2
  rw [p4Q2PZ37BHL_six e]
  have t : b (e 0) = -(b (e 1)+(b (e 2)+(b (e 3)+(b (e 4)+b (e 5))))) := by linarith only [z]
  rw [t]
  exact le_of_eq (by ring)

theorem p4Q2PZ37BHL_path (e : Fin 6 ≃ Ix) :
    ∃ A : EdgesJ, ∃ f : PotJ, 0 < NormJ (GradJ A f) ∧
      SqJ (LapJ A f) = (2-Real.sqrt 3)*NormJ (GradJ A f) := by
  let A : EdgesJ := Finset.univ.filter fun z => (e.symm z.1).val + 1 = (e.symm z.2).val
  let s := Real.sqrt 3
  let g : Fin 6 → ℝ := ![1,s-1,2-s,s-2,1-s,-1]
  let f : PotJ := fun u => g (e.symm u)
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have g0 : g 0 = 1 := rfl
  have g1 : g 1 = s-1 := rfl
  have g2 : g 2 = 2-s := rfl
  have g3 : g 3 = s-2 := rfl
  have g4 : g 4 = 1-s := rfl
  have g5 : g 5 = -1 := rfl
  have edge (i j : Fin 6) : (e i,e j) ∈ A ↔ i.val+1 = j.val := by simp [A]
  have ev (u : Ix) : LapJ A f u = (2-s)*f u := by
    obtain ⟨i,rfl⟩ := e.surjective u
    change (∑ v : Ix, GradJ A f (e i) v) - (∑ v : Ix, GradJ A f v (e i)) = _
    rw [p4Q2PZ37BHL_six e,p4Q2PZ37BHL_six e]
    simp only [edge,f,Equiv.symm_apply_apply]
    fin_cases i <;> simp +decide [g0,g1,g2,g3,g4,g5] <;> linarith only [hs]
  refine ⟨A,f,?_,?_⟩
  · by_contra! h
    have z := p4Q2PZ37BHJ_zero _ (le_antisymm h
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) (e 0) (e 1)
    have mem : (e 0,e 1) ∈ A := (edge 0 1).mpr (by decide)
    rw [if_pos mem] at z
    simp only [f,Equiv.symm_apply_apply,g0,g1] at z
    nlinarith only [hs,z]
  · rw [p4Q2PZ37BHJ_green,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ev]
    change ((2-s)*f u)^2 = (2-s)*((2-s)*f u*f u)
    ring

theorem p4Q2PZ37BHL_best (c : ℝ) :
    (∀ A : EdgesJ, GapJ A c) ↔ c ≤ 2-Real.sqrt 3 := by
  constructor
  · intro h
    obtain ⟨A,f,hp,eq⟩ := p4Q2PZ37BHL_path
      (Fintype.equivFinOfCardEq (show Fintype.card Ix = 6 by decide)).symm
    exact le_of_mul_le_mul_right ((h A f).trans_eq eq) hp
  · intro h A f
    exact (mul_le_mul_of_nonneg_right h
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
        (p4Q2PZ37BHL_gap A f)


local notation "HeatL" => (fun (β : ℝ) (U : Cfg) =>
  Real.exp (3*β) * Part (Six U Fan Slot) (β/2) / Part (Six U Fan Slot) β)
local notation "SumL" => (fun U : Cfg => ∑ i : Ix, WE (Fan i) U)

theorem p4Q2PZ37BHL_action (U : Cfg) (y : G) :
    SumL (Put U RootE y) = 6-Pot (Six U Fan Slot) y := by
  have face (i : Ix) : WE (Fan i) (Put U RootE y) = 1-chi (y*Six U Fan Slot i) := by
    have h := p4Q2PZ37BGL_face U (Fan i) (Slot i) y
    rw [show IR (Fan i) (Slot i) = RootE from congrFun p4Q2PZ37BGO_chart.2.2 i] at h
    exact congrArg (fun r : ℝ => 1-r) h
  change (∑ i : Ix, WE (Fan i) (Put U RootE y)) = _
  simp_rw [face]
  rw [Finset.sum_sub_distrib,show (∑ _ : Ix, (1:ℝ)) = 6 by norm_num [Fintype.card_prod]]

theorem p4Q2PZ37BHL_haar (β : ℝ) (U : Cfg) :
    (∫ V, Real.exp (β/2*SumL V) ∂(SK β {RootE} U)) = HeatL β U := by
  have c : Continuous SumL := by
    let e := (Fintype.equivFinOfCardEq (show Fintype.card Ix = 6 by decide)).symm
    have eq : SumL = fun U => WE (Fan (e 0)) U + (WE (Fan (e 1)) U +
        (WE (Fan (e 2)) U + (WE (Fan (e 3)) U + (WE (Fan (e 4)) U + WE (Fan (e 5)) U)))) :=
      funext fun U => p4Q2PZ37BHL_six e (fun i => WE (Fan i) U)
    rw [eq]
    have w (i : Fin 6) := p4Q2PZ37BHI_cont (Fan (e i))
    exact (w 0).add ((w 1).add ((w 2).add ((w 3).add ((w 4).add (w 5)))))
  rw [p4Q2PZ37BGL_kernel RootE Fan Slot p4Q2PZ37BGO_chart U β
    (fun V => Real.exp (β/2*SumL V)) (continuous_const.mul c).rexp]
  have point (y : G) :
      Real.exp (β/2*SumL (Put U RootE y))*Wt (Six U Fan Slot) β y =
        Real.exp (3*β)*Wt (Six U Fan Slot) (β/2) y := by
    rw [p4Q2PZ37BHL_action]
    change Real.exp _ * Real.exp (β*Pot (Six U Fan Slot) y) =
      Real.exp _ * Real.exp (β/2*Pot (Six U Fan Slot) y)
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  simp_rw [point]
  rw [integral_const_mul]

theorem p4Q2PZ37BHL_dlr (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) :
    (∫ V, Real.exp (β/2*SumL V) ∂μ) = ∫ U, HeatL β U ∂μ := by
  have c : Continuous SumL := by
    let e := (Fintype.equivFinOfCardEq (show Fintype.card Ix = 6 by decide)).symm
    have eq : SumL = fun U => WE (Fan (e 0)) U + (WE (Fan (e 1)) U +
        (WE (Fan (e 2)) U + (WE (Fan (e 3)) U + (WE (Fan (e 4)) U + WE (Fan (e 5)) U)))) :=
      funext fun U => p4Q2PZ37BHL_six e (fun i => WE (Fan i) U)
    rw [eq]
    have w (i : Fin 6) := p4Q2PZ37BHI_cont (Fan (e i))
    exact (w 0).add ((w 1).add ((w 2).add ((w 3).add ((w 4).add (w 5)))))
  have h := p4Q2PZ37BBZ_integrate β {RootE} μ (fun V => Real.exp (β/2*SumL V))
    (by rw [hi]; exact p4Q2PZ37BHD_int μ _ (continuous_const.mul c).rexp)
  rw [hi] at h
  exact h.2.trans (integral_congr_ae (Filter.Eventually.of_forall (p4Q2PZ37BHL_haar β)))

theorem p4Q2PZ37BHL_tail (β t : ℝ) (hb : 0 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i : Ix) :
    μ.real {U | t ≤ WE (Fan i) U} ≤ Real.exp (-(β/2*t)) * ∫ U, HeatL β U ∂μ := by
  let D := {U : Cfg | t ≤ WE (Fan i) U}
  have hd : MeasurableSet D := isClosed_le continuous_const (p4Q2PZ37BHI_cont (Fan i)) |>.measurableSet
  have c : Continuous SumL := by
    let e := (Fintype.equivFinOfCardEq (show Fintype.card Ix = 6 by decide)).symm
    have eq : SumL = fun U => WE (Fan (e 0)) U + (WE (Fan (e 1)) U +
        (WE (Fan (e 2)) U + (WE (Fan (e 3)) U + (WE (Fan (e 4)) U + WE (Fan (e 5)) U)))) :=
      funext fun U => p4Q2PZ37BHL_six e (fun i => WE (Fan i) U)
    rw [eq]
    have w (i : Fin 6) := p4Q2PZ37BHI_cont (Fan (e i))
    exact (w 0).add ((w 1).add ((w 2).add ((w 3).add ((w 4).add (w 5)))))
  have comp : (∫ U, D.indicator (fun _ => (1:ℝ)) U ∂μ) ≤
      ∫ U, Real.exp (-(β/2*t))*Real.exp (β/2*SumL U) ∂μ := by
    refine integral_mono ((integrable_const (1:ℝ)).indicator hd)
      (p4Q2PZ37BHD_int μ (fun U => Real.exp (-(β/2*t))*Real.exp (β/2*SumL U))
        (continuous_const.mul (continuous_const.mul c).rexp)) ?_
    intro U
    change D.indicator (fun _ => (1:ℝ)) U ≤ Real.exp (-(β/2*t))*Real.exp (β/2*SumL U)
    by_cases e : U ∈ D
    · rw [Set.indicator_of_mem e,← Real.exp_add]
      apply Real.one_le_exp_iff.mpr
      have a : t ≤ SumL U := le_trans (show t ≤ WE (Fan i) U from e)
        (Finset.single_le_sum (f := fun j => WE (Fan j) U)
          (fun j _ => p4Q2PZ37BHK_nonneg _ _) (Finset.mem_univ i))
      linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ β/2 by positivity)]
    · rw [Set.indicator_of_notMem e]
      exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  rw [integral_indicator hd,setIntegral_const,smul_eq_mul,mul_one,integral_const_mul,
    p4Q2PZ37BHL_dlr β μ hi] at comp
  exact comp

theorem p4Q2PZ37BHL_second (β : ℝ) (hb : 0 < β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i j : Ix) :
    Mom μ (fun U => WE (Fan i) U - WE (Fan j) U) ≤
      (16/β^2)*(∫ U, HeatL β U ∂μ) := by
  rw [← p4Q2PZ37BHL_dlr β μ hi,← integral_const_mul]
  have c : Continuous SumL := by
    let e := (Fintype.equivFinOfCardEq (show Fintype.card Ix = 6 by decide)).symm
    have eq : SumL = fun U => WE (Fan (e 0)) U + (WE (Fan (e 1)) U +
        (WE (Fan (e 2)) U + (WE (Fan (e 3)) U + (WE (Fan (e 4)) U + WE (Fan (e 5)) U)))) :=
      funext fun U => p4Q2PZ37BHL_six e (fun i => WE (Fan i) U)
    rw [eq]
    have w (i : Fin 6) := p4Q2PZ37BHI_cont (Fan (e i))
    exact (w 0).add ((w 1).add ((w 2).add ((w 3).add ((w 4).add (w 5)))))
  have d := (p4Q2PZ37BHI_cont (Fan i)).sub (p4Q2PZ37BHI_cont (Fan j))
  refine integral_mono
    (p4Q2PZ37BHD_int μ (fun U => (WE (Fan i) U-WE (Fan j) U)^2) (d.pow 2))
    (p4Q2PZ37BHD_int μ (fun U => (16/β^2)*Real.exp (β/2*SumL U))
      (continuous_const.mul (continuous_const.mul c).rexp)) ?_
  intro U
  have h (k : Ix) : WE (Fan k) U ≤ SumL U :=
    Finset.single_le_sum (f := fun l => WE (Fan l) U)
      (fun l _ => p4Q2PZ37BHK_nonneg _ _) (Finset.mem_univ k)
  have e : |WE (Fan i) U-WE (Fan j) U| ≤ SumL U := by
    have a := p4Q2PZ37BHK_nonneg (Fan i) U
    have b := p4Q2PZ37BHK_nonneg (Fan j) U
    exact abs_le.mpr ⟨by linarith [h j],by linarith [h i]⟩
  let x := β/4*SumL U
  have pos : 0 ≤ x := mul_nonneg (by positivity) ((p4Q2PZ37BHK_nonneg _ _).trans (h i))
  have m := pow_le_pow_left₀ pos (show x ≤ Real.exp x by linarith [Real.add_one_le_exp x]) 2
  rw [sq (Real.exp x),← Real.exp_add,show x+x = β/2*SumL U by unfold x; ring] at m
  have a := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at a
  refine a.trans ?_
  change SumL U ^ 2 ≤ (16/β^2)*Real.exp (β/2*SumL U)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < β^2)]
  unfold x at m
  linarith only [m]


theorem p4Q2PZ37BHL_row (μ : Measure Cfg) (s : Finset GridX) (b : GridX → GridX)
    (l : GridX) (p : GridX → IP) (i j : GridX → Ix) (a d : GridX → ℝ) :
    let D := s.filter (fun k => b k = l)
    let h := Function.invFun (Encodable.encode : GridX → ℕ)
    (∑ k ∈ s, if b k = l then
      a k * WingK μ (p k) (i k) (j k) (j k) - d k * WingK μ (p k) (i k) (j k) (i k)
      else 0) = RawK μ (D.image Encodable.encode) (p ∘ h) (i ∘ h) (j ∘ h) (a ∘ h) (d ∘ h) := by
  intro D h
  have e (x : GridX) : h (Encodable.encode x) = x :=
    Function.leftInverse_invFun Encodable.encode_injective x
  rw [← Finset.sum_filter]
  change _ = ∑ z ∈ D.image Encodable.encode,
    (a (h z) * WingK μ (p (h z)) (i (h z)) (j (h z)) (j (h z)) -
      d (h z) * WingK μ (p (h z)) (i (h z)) (j (h z)) (i (h z)))
  rw [Finset.sum_image Encodable.encode_injective.injOn]
  simp only [e,D]

local notation "CostL" => (fun (β : ℝ) (μ : Measure Cfg) (S : Finset ℕ)
    (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ) (o : Ix) (T : Ix → Cfg → Cfg) =>
    ∑ z ∈ NodesI S p i j, |FluxH S p i j w z| *
      PriceK β μ (Prod.fst z) (Prod.snd z) o (T (Prod.snd z)))

theorem p4Q2PZ37BHL_opt (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (a d : ℕ → ℝ) :
    let w := fun e => (a e+d e)/2
    ∃ (T : Ix → Ix → Cfg → Cfg) (o : Ix),
      (∀ r u, GoodV (DomV u r) (T r u) ∧ Function.Involutive (T r u) ∧
        ∀ U, DD u r (T r u U) = -DD u r U) ∧
      (∀ r, CostL β μ S p i j w o (T o) ≤ CostL β μ S p i j w r (T r)) ∧
      |RawK μ S p i j a d| ≤ |ErrK μ S p i j a d| + CostL β μ S p i j w o (T o) := by
  intro w
  choose f T eq good bd using fun r => p4Q2PZ37BHK_boundary β hb μ hi symm S p i j a d r
  obtain ⟨o,_,best⟩ := Finset.exists_min_image Finset.univ
    (fun r => CostL β μ S p i j w r (T r)) Finset.univ_nonempty
  refine ⟨T,o,good,fun r => best r (Finset.mem_univ _),?_⟩
  have h := bd o
  simp_rw [eq o] at h
  exact h

theorem p4Q2PZ37BHL_contract (a m x y : ℝ)
    (diss : 12*m*a*x^2 ≤ x^2-y^2) :
    |y| ≤ (1-6*m*a)*|x| := by
  by_cases z : x = 0
  · rw [z] at diss ⊢
    have e : y = 0 := by nlinarith only [diss,sq_nonneg y]
    rw [e,abs_zero,mul_zero]
  have pos := sq_pos_of_ne_zero z
  have h : 12*m*a ≤ 1 := le_of_mul_le_mul_right (by linarith only [diss,sq_nonneg y]) pos
  have k : 0 ≤ (1-6*m*a)*|x| := mul_nonneg (by linarith only [h]) (abs_nonneg _)
  have le : |y|^2 ≤ ((1-6*m*a)*|x|)^2 := by
    rw [mul_pow,sq_abs,sq_abs]
    linarith only [diss,sq_nonneg (6*m*a*x)]
  nlinarith only [k,le,abs_nonneg y]


theorem p4Q2PZ37BHL_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (x : ℕ → ℝ), DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ 
        |F n l| ≤ L ∧ (r < t → t-r ≤ k ∧ x k = F n l ∧ |x 0| ≤ L ∧ ∀ d, 12*m*a n*(x d)^2 ≤ (x d)^2-(x (d+1))^2))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (g d : ℕ → ℝ),
        ∀ T : Ix → Ix → Cfg → Cfg,
          (∀ r j, GoodV (DomV j r) (T r j) ∧ Function.Involutive (T r j) ∧
            ∀ U, DD j r (T r j U) = -DD j r U) →
          ∃ r : Ix, |(∑ t ∈ s n, if b n t = l then F n t else 0) - RawK (μ n) S p u v g d| +
            (|ErrK (μ n) S p u v g d| + CostL (β n) (μ n) S p u v (fun e => (g e+d e)/2) r (T r))
              ≤ a n*C*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BHK_uniform β μ hi s i F b a m C A L B hL cap hm hC ha scale localData ?_ far ?_
  · have small : ∀ᶠ n in atTop, 6*m*a n < 1 :=
      (show Tendsto (fun n => 6*m*a n) atTop (𝓝 0) from by simpa using ha.const_mul (6*m)).eventually
        (gt_mem_nhds zero_lt_one)
    filter_upwards [mix,small] with n hn hs
    intro l hl h
    obtain ⟨t,r,k,x,sep,rad,raw,tail⟩ := hn l hl h
    refine ⟨t,r,1-6*m*a n,k,x,sep,rad,sub_pos.mpr hs,le_rfl,raw,fun e => ?_⟩
    obtain ⟨dist,eq,start,loss⟩ := tail e
    exact ⟨dist,eq,start,fun j => p4Q2PZ37BHL_contract _ _ _ _ (loss j)⟩
  · filter_upwards [near,localData] with n hn loc
    intro l hl h
    obtain ⟨S,p,u,v,g,d,loss⟩ := hn l hl h
    obtain ⟨T,o,good,best,bd⟩ := p4Q2PZ37BHL_opt (β n) loc.1 (μ n) (hi n) loc.2 S p u v g d
    obtain ⟨r,cap'⟩ := loss T good
    let X := ∑ t ∈ s n, if b n t = l then F n t else 0
    let Y := RawK (μ n) S p u v g d
    have hX : |X| ≤ a n*C*DecayX l (i n) m (a n) :=
      (congrArg abs (sub_add_cancel X Y).symm).trans_le ((abs_add_le _ _).trans
        ((add_le_add le_rfl (bd.trans (add_le_add le_rfl (best r)))).trans cap'))
    refine ⟨∅,p,u,v,g,?_⟩
    simpa [X] using hX

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_order
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_sos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_best
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_dlr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_opt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHL_uniform
