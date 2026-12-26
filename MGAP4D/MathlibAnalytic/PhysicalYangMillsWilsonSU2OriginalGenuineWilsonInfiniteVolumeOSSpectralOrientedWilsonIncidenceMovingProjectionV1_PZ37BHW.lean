import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralReplicatedCellsWilsonProductsV1_PZ37BHV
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
local instance bhwProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "ArmV" => (fun (a : Ix → G) (j : Fin 3) (p : Ix) => a (j-Prod.fst p,Prod.snd p)* (a p)⁻¹)
local notation "PairsV" => (fun (j : Fin 3) =>
  Finset.univ.filter (fun p : Fin 7 × Fin 7 =>
    ((Fin.val (Prod.fst p)) < 6 ∧ (Fin.val (Prod.snd p)) < 6 ∧ (Fin.val (Prod.fst p)) / 2 ≠ (Fin.val (Prod.snd p)) / 2) ∨
    ((Fin.val (Prod.fst p)) = 6 ∧ (Fin.val (Prod.snd p)) < 6 ∧ j - (Fin.ofNat 3 (Fin.val (Prod.snd p) / 2)) ≠ (Fin.ofNat 3 (Fin.val (Prod.snd p) / 2))) ∨
    ((Fin.val (Prod.snd p)) = 6 ∧ (Fin.val (Prod.fst p)) < 6 ∧ j - (Fin.ofNat 3 (Fin.val (Prod.fst p) / 2)) ≠ (Fin.ofNat 3 (Fin.val (Prod.fst p) / 2)))))

local notation "IWx" => (Fin 7 × Fin 7)
local notation "DirW" => (Fin 4 × Bool)
local notation "WordW" => (IP × Fin 4 × Bool)
local notation "AxesW" => (![Subtype.mk (0,1) (of_decide_eq_true rfl),
  Subtype.mk (0,2) (of_decide_eq_true rfl),
  Subtype.mk (0,3) (of_decide_eq_true rfl),
  Subtype.mk (1,2) (of_decide_eq_true rfl),
  Subtype.mk (1,3) (of_decide_eq_true rfl),
  Subtype.mk (2,3) (of_decide_eq_true rfl)] :
  Fin 6 → {z : Fin 4 × Fin 4 // Prod.fst z < Prod.snd z})
local notation "PlaneW" => (fun (i j : Fin 4) => AxesW
  (Fin.ofNat 6 (ite (min i j = 0) (Fin.val (max i j)-1)
    (ite (min i j = 1) (Fin.val (max i j)+1) 5))))
local notation "OffW" => (fun u : DirW => ite (Prod.snd u = true) (-Un (Prod.fst u)) (0 : Site))
local notation "CodeW" => (fun (x : Site) (u v : DirW) =>
  ((((x + OffW u + OffW v,PlaneW (Prod.fst u) (Prod.fst v)) : IP),
   (ite (Prod.fst u < Prod.fst v) (ite (Prod.snd v = true) 2 0)
     (ite (Prod.snd v = true) 1 3) : Fin 4),
   Bool.xor (decide (Prod.fst v < Prod.fst u)) (Bool.xor (Prod.snd u) (Prod.snd v))) : WordW))
local notation "DecW" => (fun i : Fin 7 => ((Fin.ofNat 3 (Fin.val i / 2),decide (Fin.val i % 2 = 1)) : Ix))
local notation "EncW" => (fun p : Ix =>
  Fin.ofNat 7 (2*Fin.val (Prod.fst p) + Bool.toNat (Prod.snd p)))
local notation "DxyW" => (fun (c : Bool) (i : Fin 7) =>
  ite (i = 6) ((0,Bool.not c) : DirW)
    ((Fin.succ (Prod.fst (DecW i)),Prod.snd (DecW i)) : DirW))
local notation "HorizW" => (fun (c : Bool) (p : IWx) =>
  CodeW (ite (c = true) (Un 0) (0 : Site)) (DxyW c (Prod.snd p)) (DxyW c (Prod.fst p)))
local notation "VertW" => (fun (p : Ix) (t : Fin 5) =>
  CodeW (ite (Prod.snd p = true) (-Un (Fin.succ (Prod.fst p))) (Un (Fin.succ (Prod.fst p))))
    (0,false) (DxyW true (Fin.ofNat 7 (Fin.val t +
      ite (Fin.val t < Fin.val (EncW (FlipS p))) 0 1))))
local notation "SlotW" => (fun (w : WordW) (t : Fin 4) =>
  ite (Prod.snd (Prod.snd w) = true) (Prod.fst (Prod.snd w)-t) (Prod.fst (Prod.snd w)+t))
local notation "NegW" => (fun (w : WordW) (t : Fin 4) =>
  Bool.xor (Prod.snd (Prod.snd w)) (decide (2 ≤ Fin.val (SlotW w t))))
local notation "EdgeW" => (fun (w : WordW) (t : Fin 4) => IR (Prod.fst w) (SlotW w t))
local notation "LW" => (fun (U : Cfg) (w : WordW) (t : Fin 4) => InvT (NegW w t) (U (EdgeW w t)))
local notation "VW" => (fun (U : Cfg) (p : Ix) => U (Arm (p,1)))
local notation "AW" => (fun (U : Cfg) (c : Bool) (p : Ix) =>
  InvT (Prod.snd p) (U (Arm (p,ite (c = true) 0 2))))
local notation "BW" => (fun (U : Cfg) (c : Bool) (i : Fin 7) =>
  ite (i = 6) (1 : G) (AW U c (DecW i)))
local notation "HW" => (fun (U : Cfg) (p : Ix) (t : Fin 5) =>
  LW U (VertW p t) 1 * LW U (VertW p t) 2 * LW U (VertW p t) 3)
local notation "KW" => (fun (U : Cfg) (c : Bool) (p : IWx) =>
  ite (Prod.snd p = 6) (LW U (HorizW c p) 0) (1 : G) *
  LW U (HorizW c p) 1 * LW U (HorizW c p) 2 *
  ite (Prod.fst p = 6) (LW U (HorizW c p) 3) (1 : G))
local notation "AllW" => (Finset.univ.filter (fun p : IWx =>
  Fin.val (Prod.fst p) / 2 ≠ Fin.val (Prod.snd p) / 2))
local notation "PVW" => (fun a : Ix × Fin 5 => Prod.fst (VertW (Prod.fst a) (Prod.snd a)))
local notation "PHW" => (fun a : Bool × IWx =>
  (decide (Prod.fst (Prod.snd a) < Prod.snd (Prod.snd a)),Prod.fst (HorizW (Prod.fst a) (Prod.snd a))))
local notation "OuterW" => (Inc FullT \ Inc {RootE})
local notation "RowW" => (Finset.product (Finset.univ : Finset Bool) AllW)
local notation "VS_W" => (Finset.univ.image PVW)
local notation "HS_W" => (OuterW \ VS_W)

theorem p4Q2PZ37BHW_incidence :
    VS_W ⊆ OuterW ∧ (VS_W).card = 30 ∧ (AllW).card = 36 ∧
    (RowW).image PHW = (Finset.univ : Finset Bool) ×ˢ HS_W := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem p4Q2PZ37BHW_sum (f : IP → ℝ) :
    2*(∑ p ∈ OuterW, f p) =
      2*(∑ i : Ix, ∑ t : Fin 5, f (VertW i t).1) +
      (∑ c : Bool, ∑ p ∈ AllW, f (HorizW c p).1) := by
  obtain ⟨sub,v,h,eq⟩ := p4Q2PZ37BHW_incidence
  have hi : Set.InjOn PVW ↑(Finset.univ : Finset (Ix × Fin 5)) := by
    apply Finset.card_image_iff.mp
    rw [v]
    norm_num [Fintype.card_prod]
  have R : RowW = (Finset.univ : Finset Bool) ×ˢ AllW := rfl
  have hj : Set.InjOn PHW ↑RowW := by
    apply Finset.card_image_iff.mp
    rw [eq,R,Finset.card_product,Finset.card_product,Finset.card_sdiff_of_subset sub,
      p4Q2PZ37BHS_incidence.2.2.2.2,v,h]
  have e := Finset.sum_image (f := fun a : Bool × IP => f a.2) hj
  rw [eq,R,Finset.sum_product,Finset.sum_product] at e
  have u := Finset.sum_sdiff sub (f := f)
  rw [Finset.sum_image hi,Fintype.sum_prod_type] at u
  have twice (z : ℝ) : (∑ _c : Bool, z) = 2*z := by
    rw [Fintype.sum_bool,two_mul]
  have ee : 2*(∑ p ∈ HS_W, f p) = ∑ c : Bool, ∑ p ∈ AllW, f (HorizW c p).1 :=
    (twice (∑ p ∈ HS_W, f p)).symm.trans e
  have alg (x y z t : ℝ) (a : x+y = z) (b : 2*x = t) : 2*z = 2*y+t := by linarith
  exact alg _ _ _ _ u ee

theorem p4Q2PZ37BHW_word (U : Cfg) (w : WordW) :
    chi (IH U w.1) = chi (LW U w 0 * LW U w 1 * LW U w 2 * LW U w 3) := by
  have cyc (a b : G) : chi (a*b) = chi (b*a) := by
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (b*a) a).2
  have shift (a b c d : G) : chi (a*b*c*d) = chi (b*c*d*a) := by
    simpa only [mul_assoc] using cyc a (b*c*d)
  rcases w with ⟨p,r,b⟩
  let a := U (IR p 0)
  let f := U (IR p 1)
  let g := (U (IR p 2))⁻¹
  let h := (U (IR p 3))⁻¹
  have e₁ := shift a f g h
  have e₂ := e₁.trans (shift f g h a)
  have e₃ := e₂.trans (shift g h a f)
  have rev (x y z t : G) : chi (x*y*z*t) = chi (t⁻¹*z⁻¹*y⁻¹*x⁻¹) := by
    rw [← p4Q2PZ37BGH_inv (x*y*z*t)]
    simp only [mul_inv_rev,mul_assoc]
  have v₀ := rev a f g h
  have v₁ := e₁.trans (rev f g h a)
  have v₂ := e₂.trans (rev g h a f)
  have v₃ := e₃.trans (rev h a f g)
  unfold g h at v₀ v₁ v₂ v₃
  simp only [inv_inv] at v₀ v₁ v₂ v₃
  cases b
  · fin_cases r
    · rfl
    · exact e₁
    · exact e₂
    · exact e₃
  · fin_cases r
    · exact v₁
    · exact v₂
    · exact v₃
    · exact v₀

theorem p4Q2PZ37BHW_vertical :
    ∀ (i : Ix) (t : Fin 5), EdgeW (VertW i t) 0 = Arm (i,1) ∧
      NegW (VertW i t) 0 = false ∧
      EdgeW (VertW i t) 1 ∉ FullT ∧ EdgeW (VertW i t) 2 ∉ FullT ∧ EdgeW (VertW i t) 3 ∉ FullT := by
  decide +kernel

theorem p4Q2PZ37BHW_horizontal :
    ∀ (c : Bool) (p : IWx), p ∈ AllW →
      EdgeW (HorizW c p) 1 ∉ FullT ∧ EdgeW (HorizW c p) 2 ∉ FullT ∧
      (if p.2 = 6 then EdgeW (HorizW c p) 0 ∉ FullT else
        EdgeW (HorizW c p) 0 = Arm (DecW p.2,if c then 0 else 2) ∧
        NegW (HorizW c p) 0 = (DecW p.2).2) ∧
      (if p.1 = 6 then EdgeW (HorizW c p) 3 ∉ FullT else
        EdgeW (HorizW c p) 3 = Arm (DecW p.1,if c then 0 else 2) ∧
        NegW (HorizW c p) 3 = Bool.not (DecW p.1).2) := by
  decide +kernel

theorem p4Q2PZ37BHW_V (U V : Cfg) (fix : ∀ l ∉ FullT, V l = U l)
    (p : Ix) (t : Fin 5) :
    chi (IH V (VertW p t).1) = chi (HW U p t * VW V p) := by
  obtain ⟨a,b,h₁,h₂,h₃⟩ := p4Q2PZ37BHW_vertical p t
  rw [p4Q2PZ37BHW_word V (VertW p t)]
  have e : LW V (VertW p t) 0 = VW V p := by
    exact (congrArg₂ (fun s l => InvT s (V l)) b a)
  have out (d : Fin 4) (hd : EdgeW (VertW p t) d ∉ FullT) :
      LW V (VertW p t) d = LW U (VertW p t) d :=
    congrArg (InvT _) (fix _ hd)
  rw [e,out 1 h₁,out 2 h₂,out 3 h₃]
  simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using
    (p4Q2PZ37BCO_character (HW U p t * VW V p) (VW V p)).2

theorem p4Q2PZ37BHW_H (U V : Cfg) (fix : ∀ l ∉ FullT, V l = U l)
    (c : Bool) (p : IWx) (hp : p ∈ AllW) :
    chi (IH V (HorizW c p).1) = chi (BW V c p.2 * KW U c p * (BW V c p.1)⁻¹) := by
  obtain ⟨h₁,h₂,left,right⟩ := p4Q2PZ37BHW_horizontal c p hp
  have out (d : Fin 4) (hd : EdgeW (HorizW c p) d ∉ FullT) :
      LW V (HorizW c p) d = LW U (HorizW c p) d :=
    congrArg (InvT _) (fix _ hd)
  have a : LW V (HorizW c p) 0 =
      BW V c p.2 * (if p.2 = 6 then LW U (HorizW c p) 0 else 1) := by
    by_cases e : p.2 = 6
    · rw [if_pos e] at left
      rw [out 0 left]
      simp only [if_pos e,one_mul]
    · rw [if_neg e] at left
      simpa only [if_neg e,mul_one] using congrArg₂ (fun s l => InvT s (V l)) left.2 left.1
  have b : LW V (HorizW c p) 3 =
      (if p.1 = 6 then LW U (HorizW c p) 3 else 1) * (BW V c p.1)⁻¹ := by
    by_cases e : p.1 = 6
    · rw [if_pos e] at right
      rw [out 3 right]
      simp only [if_pos e,inv_one,mul_one]
    · rw [if_neg e] at right
      have inv (s : Bool) (g : G) : InvT (!s) g = (InvT s g)⁻¹ := by
        cases s <;> simp
      simpa only [if_neg e,one_mul] using
        (congrArg₂ (fun s l => InvT s (V l)) right.2 right.1).trans (inv _ _)
  rw [p4Q2PZ37BHW_word V (HorizW c p),a,b,out 1 h₁,out 2 h₂]
  simp only [mul_assoc]

theorem p4Q2PZ37BHW_action :
    ∃ T : GRS → Cfg → Cfg, LawH T ∧
    (∀ g U a, T g U (Arm a) = InvT (BitH g a) (U (Arm (BackH g a)))) ∧ ∀ i k : Ix, i ≠ k →
      GoodV (DomV i k) (T (GenS i k)) ∧ Function.Involutive (T (GenS i k)) ∧
      (∀ U, DD i k (T (GenS i k) U) = -DD i k U) ∧
      ∀ U, Act (Inc {RootE}) (T (GenS i k) U) = Act (Inc {RootE}) U := by
  obtain ⟨T,law,row,arm⟩ := p4Q2PZ37BHT_action
  refine ⟨T,law,row,?_⟩
  intro i k ne
  obtain ⟨F,hf,inv,h,out,anti⟩ := p4Q2PZ37BHS_real i k ne
  have eq : T (GenS i k) = F := by
    funext U l
    by_cases m : l ∈ FullT
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp m
      exact (arm i k ne U a).trans (h U a).symm
    exact (p4Q2PZ37BHE_out _ _ (law.1 _) U l m).trans (out U l m).symm
  rw [eq]
  refine ⟨hf,inv,anti,?_⟩
  obtain ⟨ρ,hr,_,_,tr⟩ := p4Q2PZ37BGV_symmetry i k
  let e : Ix ≃ Ix := ⟨ρ,ρ,hr,hr⟩
  have no : RootE ∉ FullT := by
    intro h
    obtain ⟨⟨⟨d,b⟩,j⟩,_,z⟩ := Finset.mem_image.mp h
    have a := congrArg Prod.snd z
    have c := congrArg (fun l : IE => l.1 d.succ) z
    cases b <;> fin_cases j <;> first | exact (Fin.succ_ne_zero d a) | simp [integerHypercubicUnit] at c
  have same (U : Cfg) (l : Ix) : Six (F U) Fan Slot l = Six U Fan Slot (e l) := by
    change _ = Six U Fan Slot (ρ l)
    rw [← tr]
    rcases l with ⟨d,b⟩
    have a := h U ((d,b),0)
    have b' := h U ((d,b),1)
    have c := h U ((d,b),2)
    cases b
    · rw [(p4Q2PZ37BGO_words (F U) d).1,(p4Q2PZ37BGO_words (SwapV i k U) d).1]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) a (congrArg Inv.inv b')) (congrArg Inv.inv c)
    · rw [(p4Q2PZ37BGO_words (F U) d).2,(p4Q2PZ37BGO_words (SwapV i k U) d).2]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg Inv.inv a) (congrArg Inv.inv b')) c
  have form (U : Cfg) : Act (Inc {RootE}) U = 6 - ∑ l, chi (U RootE*Six U Fan Slot l) := by
    have t := p4Q2PZ37BGL_action RootE Fan Slot p4Q2PZ37BGO_chart U (U RootE)
    have u : Put U RootE (U RootE) = U := by
      funext j
      by_cases h : j = RootE <;> simp [h]
    rwa [u] at t
  intro U
  rw [form,form U,out U _ no]
  simp_rw [same]
  exact congrArg (fun x : ℝ => 6-x) (Equiv.sum_comp e (fun l => chi (U RootE*Six U Fan Slot l)))

theorem p4Q2PZ37BHW_rot (T : GRS → Cfg → Cfg)
    (row : ∀ g U a, T g U (Arm a) = InvT (BitH g a) (U (Arm (BackH g a))))
    (U : Cfg) (j : Fin 3) (p : Ix) (t : Fin 3) :
    T (OddU j) U (Arm (p,t)) = U (Arm ((j-p.1,p.2),t)) := by
  have d : ∀ (k : Fin 3) (i : Ix) (s : Fin 3),
      BackH (OddU k) (i,s) = ((k-i.1,i.2),s) ∧ BitH (OddU k) (i,s) = false :=
    by decide +kernel
  rw [row,(d j p t).1,(d j p t).2]
  rfl

theorem p4Q2PZ37BHW_omit (T : GRS → Cfg → Cfg)
    (row : ∀ g U a, T g U (Arm a) = InvT (BitH g a) (U (Arm (BackH g a))))
    (U : Cfg) (j : Fin 3) (c : Bool) (p : IWx) (h : p ∈ AllW) (out : p ∉ PairsV j) :
    BW (T (OddU j) U) c p.1 = BW U c p.1 ∧ BW (T (OddU j) U) c p.2 = BW U c p.2 := by
  have tab : ∀ (k : Fin 3) (a : IWx), a ∈ AllW → a ∉ PairsV k →
      (a.1 = 6 ∨ (k-(DecW a.1).1,(DecW a.1).2) = DecW a.1) ∧
      (a.2 = 6 ∨ (k-(DecW a.2).1,(DecW a.2).2) = DecW a.2) := by decide +kernel
  have aux (i : Fin 7) (hi : i = 6 ∨ (j-(DecW i).1,(DecW i).2) = DecW i) :
      BW (T (OddU j) U) c i = BW U c i := by
    by_cases e : i = 6
    · simp only [if_pos e]
    simp only [if_neg e]
    rw [p4Q2PZ37BHW_rot T row U j (DecW i),hi.resolve_left e]
  exact ⟨aux _ (tab j p h out).1,aux _ (tab j p h out).2⟩

theorem p4Q2PZ37BHW_full (U V : Cfg) (center : Act (Inc {RootE}) V = Act (Inc {RootE}) U) :
    Act (Inc FullT) U - Act (Inc FullT) V =
      ∑ p ∈ OuterW, (chi (IH V p) - chi (IH U p)) := by
  have he (x : G) : specialUnitaryWilsonPlaquetteEnergy 2 x = 1 - chi x := by
    rw [(p4Q2PZ37BCO_character x 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  have d (X : Cfg) : Act OuterW X + Act (Inc {RootE}) X = Act (Inc FullT) X := by
    unfold p4Q2PZ37AYE_action
    exact Finset.sum_sdiff p4Q2PZ37BHS_incidence.2.2.1
  rw [← d U,← d V,center,add_sub_add_right_eq_sub]
  unfold p4Q2PZ37AYE_action
  simp_rw [he]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

local notation "JumpW" => (fun (T : GRS → Cfg → Cfg) (U : Cfg) (j : Fin 3) (p : IP) =>
  chi (IH (T (OddU j) U) p) - chi (IH U p))
local notation "EW" => (fun i : Fin 6 => DecW (Fin.castSucc i))
local notation "QW" => (fun (U : Cfg) (c : Bool) (j : Fin 3) (i : Fin 7) =>
  Fin.lastCases (motive := fun _ => G) 1 (fun t => ArmV (AW U c) j (EW t)) i)

theorem p4Q2PZ37BHW_eqv : Function.Bijective EW := by
  have h : ∀ i k : Fin 6, EW i = EW k → i = k := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card EW).mpr ⟨fun i k => h i k,by decide⟩

theorem p4Q2PZ37BHW_disp (T : GRS → Cfg → Cfg)
    (row : ∀ g U a, T g U (Arm a) = InvT (BitH g a) (U (Arm (BackH g a))))
    (U : Cfg) (j : Fin 3) (c : Bool) (i : Fin 7) :
    BW (T (OddU j) U) c i = QW U c j i * BW U c i := by
  induction i using Fin.lastCases with
  | last =>
    have h : Fin.last 6 = (6 : Fin 7) := rfl
    change BW (T (OddU j) U) c (Fin.last 6) = Fin.lastCases (motive := fun _ => G) 1 (fun t => ArmV (AW U c) j (EW t)) (Fin.last 6) * BW U c (Fin.last 6)
    rw [Fin.lastCases_last,one_mul]
    simp only [h,if_true]
  | cast t =>
    have h : t.castSucc ≠ (6 : Fin 7) := Fin.castSucc_ne_last t
    change BW (T (OddU j) U) c t.castSucc = Fin.lastCases (motive := fun _ => G) 1 (fun a => ArmV (AW U c) j (EW a)) t.castSucc * BW U c t.castSucc
    rw [Fin.lastCases_castSucc]
    simp only [if_neg h]
    rw [p4Q2PZ37BHW_rot T row U j (DecW t.castSucc),mul_assoc,inv_mul_cancel,mul_one]

theorem p4Q2PZ37BHW_layer (T : GRS → Cfg → Cfg) (law : LawH T)
    (row : ∀ g U a, T g U (Arm a) = InvT (BitH g a) (U (Arm (BackH g a))))
    (U : Cfg) (j : Fin 3) (c : Bool) :
    (∑ p ∈ AllW, JumpW T U j (HorizW c p).1) =
      ∑ p ∈ PairsV j, (chi ((QW U c j p.2*BW U c p.2)*KW U c p*
        (QW U c j p.1*BW U c p.1)⁻¹) - chi (BW U c p.2*KW U c p*(BW U c p.1)⁻¹)) := by
  have sub : ∀ k : Fin 3, PairsV k ⊆ AllW := by decide +kernel
  have eq (p : IWx) (hp : p ∈ AllW) : JumpW T U j (HorizW c p).1 =
      chi (BW (T (OddU j) U) c p.2*KW U c p*(BW (T (OddU j) U) c p.1)⁻¹) -
      chi (BW U c p.2*KW U c p*(BW U c p.1)⁻¹) :=
    congrArg₂ (· - ·) (p4Q2PZ37BHW_H U _ (p4Q2PZ37BHE_out _ _ (law.1 _) U) c p hp)
      (p4Q2PZ37BHW_H U U (fun _ _ => rfl) c p hp)
  have red : (∑ p ∈ PairsV j, JumpW T U j (HorizW c p).1) =
      ∑ p ∈ AllW, JumpW T U j (HorizW c p).1 := by
    refine Finset.sum_subset (sub j) ?_
    intro p hp hn
    obtain ⟨a,b⟩ := p4Q2PZ37BHW_omit T row U j c p hp hn
    rw [eq p hp,a,b,sub_self]
  rw [← red]
  apply Finset.sum_congr rfl
  intro p hp
  rw [eq p (sub j hp),p4Q2PZ37BHW_disp T row U j c p.2,p4Q2PZ37BHW_disp T row U j c p.1]

theorem p4Q2PZ37BHW_amplitude :
    ∃ T : GRS → Cfg → Cfg, LawH T ∧
      (∀ i k : Ix, i ≠ k → Function.Involutive (T (GenS i k))) ∧
      (∀ g U a, T g U (Arm a) = InvT (BitH g a) (U (Arm (BackH g a)))) ∧
      ∀ U, (∑ j, |Act (Inc FullT) (T (OddU j) U) - Act (Inc FullT) U|) ≤
        3*(52*Real.sqrt 3) := by
  obtain ⟨T,law,row,gen⟩ := p4Q2PZ37BHW_action
  refine ⟨T,law,fun i k h => (gen i k h).2.1,row,?_⟩
  intro U
  let z := fun j : Fin 3 => Act (Inc FullT) U - Act (Inc FullT) (T (OddU j) U)
  have e : (∑ j, |Act (Inc FullT) (T (OddU j) U) - Act (Inc FullT) U|) =
      ∑ j, |z j| := Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
  rw [e]
  refine p4Q2PZ37BHV_products (VW U) (HW U) (AW U)
    (Equiv.ofBijective EW p4Q2PZ37BHW_eqv) (BW U) (KW U) z ?_
  intro j
  have tab : ∀ k : Fin 3, ∃ a b : Ix, a ≠ b ∧ OddU k = GenS a b := by decide +kernel
  obtain ⟨a,b,ne,h⟩ := tab j
  have center : Act (Inc {RootE}) (T (OddU j) U) = Act (Inc {RootE}) U := by
    rw [h]
    exact (gen a b ne).2.2.2 U
  have v (p : Ix) (t : Fin 5) : JumpW T U j (VertW p t).1 =
      chi (HW U p t * VW U (j-p.1,p.2)) - chi (HW U p t * VW U p) := by
    exact congrArg₂ (· - ·)
      ((p4Q2PZ37BHW_V U (T (OddU j) U) (p4Q2PZ37BHE_out _ _ (law.1 _) U) p t).trans
        (congrArg (fun g => chi (HW U p t*g)) (p4Q2PZ37BHW_rot T row U j p 1)))
      (p4Q2PZ37BHW_V U U (fun _ _ => rfl) p t)
  have eq := p4Q2PZ37BHW_sum (JumpW T U j)
  rw [Fintype.sum_bool,p4Q2PZ37BHW_layer T law row U j true,
    p4Q2PZ37BHW_layer T law row U j false] at eq
  have vv : (∑ p : Ix, ∑ t : Fin 5, JumpW T U j (VertW p t).1) =
      ∑ p : Ix, ∑ t : Fin 5,
        (chi (HW U p t * VW U (j-p.1,p.2)) - chi (HW U p t * VW U p)) :=
    Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => v p t
  rw [vv] at eq
  have zz : z j = ∑ p ∈ OuterW, JumpW T U j p := p4Q2PZ37BHW_full _ _ center
  rw [zz]
  apply eq_of_sub_eq_zero
  have alg (x y t u : ℝ) (hh : 2*x = 2*y+(t+u)) : x = y+u/2+t/2 := by linarith
  exact sub_eq_zero.mpr (alg _ _ _ _ eq)

theorem p4Q2PZ37BHW_rate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ T : GRS → Cfg → Cfg, LawH T ∧
      (∀ U, BalH (WH b T U) (Real.exp (52*Real.sqrt 3*|b|))) ∧
      ∀ f : Obs, ∃ p ∈ PairsS, Continuous (NextU b T (⇑f) p) ∧
        (2/15)/(1+Real.exp (52*Real.sqrt 3*|b|))*VarU b μ T (⇑f) ≤
          VarU b μ T (⇑f) - VarU b μ T (NextU b T (⇑f) p) := by
  obtain ⟨T,law,inv,_,bd⟩ := p4Q2PZ37BHW_amplitude
  refine ⟨T,law,p4Q2PZ37BHU_parity b T law bd,?_⟩
  intro f
  let E := Real.exp (52*Real.sqrt 3*|b|)
  have he : 0 < 1+E := by unfold E; positivity
  obtain ⟨p,hp,cont,h⟩ := p4Q2PZ37BHU_rate b μ hi T law inv bd
    (1/(90*(1+E))) 1 (by
      change 90*(1/(90*(1+E)))*1*(1+E) ≤ 1
      exact le_of_eq (by field_simp)) (⇑f) f.continuous
  refine ⟨p,hp,cont,?_⟩
  have eq : (2/15)/(1+E) = 12*(1/(90*(1+E)))*1 := by field_simp; ring
  rw [eq]
  exact h

local notation "TouchW" => (fun (L : ℕ) (x : VO L) (i j : Fin 4) (t : VO L) =>
  ((Set.univ : Set (Fin 4)) ⊆ (setOf fun d => x d = t d ∨ (d ≠ i ∧ d ≠ j ∧ x d = t d + 1))))
local notation "RefW" => (fun (L : ℕ) (k : Fin 4) (h : ZMod L) (x : VO L) (i j : Fin 4) =>
  ite (i = k ∨ j = k) (BaseO L k h x) (MirO L k h x))

theorem p4Q2PZ37BHW_reflect (L : ℕ) (k : Fin 4) (h : ZMod L)
    (x t : VO L) (i j : Fin 4) (hit : TouchW L x i j t) :
    TouchW L (RefW L k h x i j) i j (BaseO L k h t) := by
  intro d _
  by_cases dk : d = k
  · subst d
    rcases hit (Set.mem_univ k) with u|⟨a,b,u⟩
    · rcases Classical.em (i = k ∨ j = k) with p | p
      · left
        simp only [if_pos p,if_true,u]
      · right
        have a : k ≠ i := fun e => p (.inl e.symm)
        have b : k ≠ j := fun e => p (.inr e.symm)
        refine ⟨a,b,?_⟩
        simp only [if_neg p,if_true,u]
        ring
    · left
      have p : ¬(i = k ∨ j = k) := not_or.mpr ⟨Ne.symm a,Ne.symm b⟩
      simp only [if_neg p,if_true,u]
  · by_cases p : i = k ∨ j = k <;> simpa [Set.mem_setOf_eq,p,dk] using hit (Set.mem_univ d)

theorem p4Q2PZ37BHW_cells (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n)
    (k : Fin 4) (M : Finset (VO L × PlaneP)) (t : VO L) (ht : (t k).val < n)
    (occ : ∃ p ∈ M, TouchW L p.1 (AxisP p.2) (SideP p.2) t) :
    let P := M.filter (InQ L (ClosedQ L n k true))
    let Y := P ∪ P.image (fun p => (RefW L k 0 p.1 (AxisP p.2) (SideP p.2),p.2))
    (∃ p ∈ Y, TouchW L p.1 (AxisP p.2) (SideP p.2) t) ∧
      ∃ p ∈ Y, TouchW L p.1 (AxisP p.2) (SideP p.2) (BaseO L k 0 t) := by
  intro P Y
  obtain ⟨p,hp,hit⟩ := occ
  have ne : ∀ i : PlaneP, AxisP i ≠ SideP i := by decide +kernel
  have a : p ∈ P := Finset.mem_filter.mpr ⟨hp,
    (p4Q2PZ37BHU_cell L n hl k p.1 _ _ (ne p.2) (t k) ht (hit (Set.mem_univ k))).1⟩
  exact ⟨⟨p,Finset.mem_union_left _ a,hit⟩,
    ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ a),
      p4Q2PZ37BHW_reflect L k 0 _ _ _ _ hit⟩⟩

theorem p4Q2PZ37BHW_rank {κ : Type} [DecidableEq κ] (L : ℕ) [NeZero L]
    (n r : ℕ) (hl : L = 2*n) (hr : 0 < r) (small : r < L)
    (a : ZMod L) (B : Finset κ) (hb : B.Nonempty)
    (boxes : Finset (Finset (ZMod L × κ))) (S Y : Finset (ZMod L × κ))
    (maximal : ∀ C ∈ boxes, C ⊆ S → C.card ≤ ((ArcP L a r) ×ˢ B).card)
    (legal : (ArcP L a (2*min r n)) ×ˢ B ∈ boxes)
    (copy : ∀ x ∈ ArcP L a (min r n), ∀ y ∈ B,
      (x,y) ∈ Y ∧ (a+(min r n : ℕ)+(a+(min r n : ℕ))-1-x,y) ∈ Y) :
    (boxes.filter (fun b => b ⊆ S)).sup Finset.card <
      (boxes.filter (fun b => b ⊆ Y)).sup Finset.card := by
  have card (m : ℕ) (hm : m ≤ L) : (ArcP L a m).card = m := by
    refine (Finset.card_image_of_injOn ?_).trans (Finset.card_range m)
    intro i hi j hj e
    have b := congrArg ZMod.val (add_left_cancel e : (i : ZMod L) = j)
    rw [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hi).trans_le hm),
      ZMod.val_natCast_of_lt ((Finset.mem_range.mp hj).trans_le hm)] at b
    exact b
  have arc := (p4Q2PZ37BHP_arc L a (min r n) (by omega) (by omega)).2.2.1
  have sub : (ArcP L a (2*min r n)) ×ˢ B ⊆ Y := by
    rintro ⟨x,y⟩ h
    rw [← arc] at h
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
    rcases Finset.mem_union.mp hx with u|u
    · exact (copy x u y hy).1
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp u
    exact (copy z hz y hy).2
  refine lt_of_le_of_lt (Finset.sup_le (fun C h =>
    maximal C (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2)) ?_
  refine lt_of_lt_of_le ?_ (Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨legal,sub⟩))
  rw [Finset.card_product,Finset.card_product,card r small.le,card _ (by omega)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Finset.card_pos.mpr hb)

theorem p4Q2PZ37BHW_shared {α : Type} (R : α → α) (P N : α → Prop)
    [DecidablePred P] [DecidablePred N] (c : α → ℝ)
    (all : ∀ x, P x ∨ N x) (flip : ∀ x, P (R x) ↔ N x)
    (rev : Function.Involutive R) (fixed : ∀ x, P x → N x → R x = x) :
    let w := fun x => if P x then (if N x then c x/2 else c x) else 0
    ∀ x, w x + w (R x) = if P x then c x else c (R x) := by
  intro w x
  have f : N (R x) ↔ P x := by rw [← flip (R x),rev x]
  rcases all x with p|n
  · by_cases n : N x
    · rw [fixed x p n]
      simp only [w,if_pos p,if_pos n]
      ring
    · simp [w,p,n,flip]
  · by_cases p : P x
    · rw [fixed x p n]
      simp only [w,if_pos p,if_pos n]
      ring
    · simp [w,p,n,flip,f]

theorem p4Q2PZ37BHW_projection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y p : H) (ortho : inner ℝ p (x-p) = 0) (after : inner ℝ p (y-p) = 0)
    (ρ : ℝ) (step : ‖y-p‖^2 ≤ ρ*‖x-p‖^2) :
    ‖y‖^2 ≤ ρ*‖x‖^2+(1-ρ)*‖p‖^2 := by
  have h (z : H) (hz : inner ℝ p (z-p) = 0) : ‖z‖^2 = ‖p‖^2+‖z-p‖^2 := by
    have k := norm_add_sq_real p (z-p)
    rw [show p + (z-p) = z by abel,hz] at k
    linarith
  rw [h x ortho,h y after]
  linarith

theorem p4Q2PZ37BHW_moving {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : ℕ → H) (P : ℕ → H → H) (ρ θ : ℕ → ℝ)
    (ortho : ∀ d z, inner ℝ (P d z) (z-P d z) = 0)
    (keep : ∀ d, P d (x (d+1)) = P d (x d))
    (step : ∀ d, ‖x (d+1)-P d (x d)‖^2 ≤ ρ d*‖x d-P d (x d)‖^2)
    (bound : ∀ d, ‖P d (x d)‖^2 ≤ θ d*‖x d‖^2)
    (le : ∀ d, ρ d ≤ 1) (q : ℝ) (hq : 0 ≤ q)
    (scale : ∀ d, 1-(1-ρ d)*(1-θ d) ≤ q) (n : ℕ) :
    ‖x n‖^2 ≤ q^n*‖x 0‖^2 := by
  induction n with
  | zero => simp
  | succ d ih =>
    have h := ortho d (x (d+1))
    rw [keep d] at h
    have f := p4Q2PZ37BHW_projection _ _ _ (ortho d (x d)) h _ (step d)
    rw [pow_succ' q d,mul_assoc]
    refine f.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ih hq))
    linarith only [mul_le_mul_of_nonneg_left (bound d) (sub_nonneg.mpr (le d)),
      mul_le_mul_of_nonneg_right (scale d) (sq_nonneg ‖x d‖)]

theorem p4Q2PZ37BHW_mix (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (M : ℝ) (align : ∀ᶠ n in atTop, (∫ U, DM (β n) U ∂(μ n)) ≤ M)
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (x : ℕ → ℝ), DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ 
        |F n l| ≤ L ∧ (r < t → t-r ≤ k ∧ x k = F n l ∧ |x 0| ≤ L ∧ ∀ d,
          ∃ (u v w ρ θ : ℝ), 0 ≤ ρ ∧ ρ ≤ 1 ∧
            (x d)^2 = u+v ∧ (x (d+1))^2 = u+w ∧
            w ≤ ρ*v ∧ u ≤ θ*(x d)^2 ∧ 12*m*a n ≤ (1-ρ)*(1-θ)))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n → ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (g d : ℕ → ℝ),
        ∀ T : Ix → Ix → Cfg → Cfg, (∀ r j, GoodV (DomV j r) (T r j) ∧ Function.Involutive (T r j) ∧
            ∀ U, DD j r (T r j U) = -DD j r U) →
          ∃ r : Ix, |(∑ t ∈ s n, if b n t = l then F n t else 0) - RawK (μ n) S p u v g d| +
            (|ErrK (μ n) S p u v g d| + CostL (β n) (μ n) S p u v (fun e => (g e+d e)/2) r (T r)) ≤ a n*C*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, ∀ j k : Ix, Mom (μ n) (fun U => WE (Fan j) U-WE (Fan k) U) ≤ (16/(β n)^2)*(Real.exp CA*M)) ∧
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  constructor
  · filter_upwards [localData,align] with n hn h
    intro j k
    exact (p4Q2PZ37BHM_second (β n) (lt_of_lt_of_le zero_lt_one hn.1)
      (μ n) (hi n) j k).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) (by positivity))
  refine p4Q2PZ37BHL_uniform β μ hi s i F b a m C A L B hL cap hm hC ha scale localData ?_ far near
  filter_upwards [mix] with n hn
  intro l hl h
  obtain ⟨t,r,k,x,sep,rad,raw,tail⟩ := hn l hl h
  refine ⟨t,r,k,x,sep,rad,raw,fun e => ?_⟩
  obtain ⟨dist,eq,start,loss⟩ := tail e
  refine ⟨dist,eq,start,fun d => ?_⟩
  obtain ⟨u,v,w,ρ,θ,_,le,first,second,step,bd,scale'⟩ := loss d
  have a₁ := mul_le_mul_of_nonneg_left bd (sub_nonneg.mpr le)
  have a₂ := mul_le_mul_of_nonneg_right scale' (sq_nonneg (x d))
  have a₃ := congrArg (fun z => ρ*z) first
  linarith only [first,second,step,a₁,a₂,a₃]

theorem p4Q2PZ37BHW_common {X A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (μ : Measure B) (π : A → B) (hp : MeasurePreserving π ν μ)
    (w : X → ℝ) (rank : X → ℕ) (Z : X → ℝ) (D : ℝ) (hd : 0 < D)
    (x y z : X) (grow : rank x < rank y) (mass : 2*w x = w y+w z)
    (pos : ∀ t, 0 < Z t) (f g : B → ℝ)
    (xx : Z x = ∫ u, f u*g u ∂μ)
    (yy : Z y = ∫ u, f u*f u ∂μ)
    (zz : Z z = ∫ u, g u*g u ∂μ) :
    let F := fun t => Real.log (Z t) - Real.log D
    ∃ (y z : X) (f g : A → ℝ), rank x < rank y ∧ 2*w x = w y+w z ∧
      Integrable (fun u => f u*f u) ν ∧ Integrable (fun u => g u*g u) ν ∧
      Integrable (fun u => f u*g u) ν ∧
      (∫ u, f u*f u ∂ν) = Real.exp (F y) ∧ (∫ u, g u*g u ∂ν) = Real.exp (F z) ∧
      (∫ u, f u*g u ∂ν) = Real.exp (F x) := by
  intro F
  have aux (t : X) (a : B → ℝ) (eq : Z t = ∫ u, a u ∂μ) :
      (∫ u, a (π u) ∂ν) = D * Real.exp (F t) := by
    have ha : Integrable a μ := by
      by_contra bad
      rw [integral_undef bad] at eq
      exact (pos t).ne' eq
    have hm : AEStronglyMeasurable a (Measure.map π ν) := by
      rw [hp.map_eq]
      exact ha.aestronglyMeasurable
    rw [← integral_map hp.measurable.aemeasurable hm,hp.map_eq,← eq]
    unfold F
    rw [Real.exp_sub,Real.exp_log (pos t),Real.exp_log hd]
    field_simp
  exact p4Q2PZ37BHV_cut ν F w rank x y z grow mass D hd (f ∘ π) (g ∘ π)
    (aux x (fun u => f u*g u) xx) (aux y (fun u => f u*f u) yy) (aux z (fun u => g u*g u) zz)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_incidence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_vertical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_horizontal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_V
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_H
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_rot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_omit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_full
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_eqv
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_disp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_amplitude
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_cells
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_shared
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_moving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHW_common
