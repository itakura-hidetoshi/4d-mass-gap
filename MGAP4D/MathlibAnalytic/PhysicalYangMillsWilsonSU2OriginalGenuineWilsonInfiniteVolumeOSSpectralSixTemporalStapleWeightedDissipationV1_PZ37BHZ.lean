import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralPeriodicRimOddProjectionSpatialBudgetV1_PZ37BHY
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
local instance bhzProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHZ_rim (L : ℕ) [NeZero L] (σ : Fin 4 ≃ Fin 4) :
    let inside := fun x : ℤ => 0 ≤ x ∧ x < L
    let bulk := fun z : ℤ × ℤ => 0 ≤ z.1 ∧ z.1 < (L:ℤ)-1 ∧ 0 ≤ z.2 ∧ z.2 < (L:ℤ)-1
    let per := fun z : ℤ × ℤ => inside z.1 ∧ inside z.2
    let inc := fun z : ℤ × ℤ => per z ∨ per (z.1+1,z.2) ∨ per (z.1,z.2+1)
    let lift := fun P : ℤ × ℤ → Prop =>
      {x : Site // P (x (σ 0),x (σ 1)) ∧ inside (x (σ 2)) ∧ inside (x (σ 3))}
    Nonempty (((Fin L ⊕ Fin (L-1)) × Fin L × Fin L) ≃ lift (fun z => per z ∧ ¬bulk z)) ∧
      Nonempty ((((Fin L ⊕ Fin (L-1)) ⊕ (Fin L ⊕ Fin L)) × Fin L × Fin L) ≃
        lift (fun z => inc z ∧ ¬bulk z)) := by
  intro inside bulk per inc lift
  obtain ⟨⟨e⟩,⟨f⟩⟩ := p4Q2PZ37BHS_rim L
  obtain ⟨a⟩ := p4Q2PZ37BHT_lift L σ (fun z => per z ∧ ¬bulk z)
  obtain ⟨b⟩ := p4Q2PZ37BHT_lift L σ (fun z => inc z ∧ ¬bulk z)
  exact ⟨⟨(Equiv.prodCongr e (Equiv.refl _)).trans a⟩,⟨(Equiv.prodCongr f (Equiv.refl _)).trans b⟩⟩

theorem p4Q2PZ37BHZ_star (n : ℕ) (z : StarZ n) (i : Ix) :
    (FaceZ n z i).1 0 = 2*(z.1.val : ℤ) ∧
    ∀ d : Fin 3, (FaceZ n z i).1 d.succ =
      2*((z.2 d).val : ℤ)+1 - (if i.2 = true ∧ d = i.1 then 1 else 0) := by
  rcases i with ⟨j,s⟩
  cases s <;> constructor
  · simp
  · intro d
    simp
  · simp [integerHypercubicUnit,(Fin.succ_ne_zero j).symm]
  · intro d
    by_cases h : d = j
    · subst d
      simp [integerHypercubicUnit,sub_eq_add_neg]
    · simp [integerHypercubicUnit,h]

theorem p4Q2PZ37BHZ_stars (n : ℕ) (hn : 2 ≤ n) :
    (2*n)^4 ≤ 256*Fintype.card (StarZ n) ∧
    Function.Injective (fun w : StarZ n × Ix => FaceZ n w.1 w.2) ∧
    ∀ (z : StarZ n) (i : Ix) (d : Fin 4),
      0 ≤ (FaceZ n z i).1 d ∧ (FaceZ n z i).1 d < (2:ℤ)*n-1 := by
  refine ⟨?_,?_,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    have h := Nat.pow_le_pow_left (show n ≤ 2*(n-1) by omega) 3
    calc
      (2*n)^4 = 16*(n*n^3) := by ring
      _ ≤ 16*(n*(2*(n-1))^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
      _ = 128*(n*(n-1)^3) := by ring
      _ ≤ 256*(n*(n-1)^3) := Nat.mul_le_mul_right _ (by decide)
  · rintro ⟨z,⟨i,s⟩⟩ ⟨w,⟨j,t⟩⟩ e
    have eq : i.succ = j.succ := congrArg (fun p : IP => p.2.val.2) e
    have ij := Fin.succ_injective _ eq
    subst j
    have h := congrArg Prod.fst e
    have a := (p4Q2PZ37BHZ_star n z (i,s)).1
    have b := (p4Q2PZ37BHZ_star n w (i,t)).1
    have st (d : Fin 3) := ((p4Q2PZ37BHZ_star n z (i,s)).2 d).symm.trans
      ((congrFun h d.succ).trans ((p4Q2PZ37BHZ_star n w (i,t)).2 d))
    have u : s = t := by
      have v := st i
      cases s <;> cases t <;> simp at v ⊢ <;> omega
    subst t
    have zw : z = w := by
      apply Prod.ext
      · apply Fin.ext
        have k := a.symm.trans ((congrFun h 0).trans b)
        omega
      · funext d
        apply Fin.ext
        have k := st d
        omega
    subst w
    rfl
  · intro z i d
    obtain ⟨a,b⟩ := p4Q2PZ37BHZ_star n z i
    cases d using Fin.cases with
    | zero => rw [a]; omega
    | succ j => rw [b j]; split <;> omega

theorem p4Q2PZ37BHZ_haar (a b : Ix → G) :
    MeasurePreserving (ChartZ a b) (HPi Ix) (HPi Ix) := by
  let f : Ix → G → G := fun j x => PhiZ (a j) (b j) x
  have ha (j : Ix) : MeasurePreserving (f j) DH DH := by
    have m : MeasurePreserving (fun y : G => a j * y * (b j)⁻¹) DH DH :=
      normalizedCompactHaar_measurePreserving_mul_left_right G _ _
    exact m.comp (normalizedCompactHaar_measurePreserving_inv G)
  have hi : iIndepFun (fun e : Ix => fun x : Ix → G => f e (x e)) (Measure.pi fun _ : Ix => DH) := by
    exact iIndepFun_pi (μ := fun _ : Ix => DH)
      (X := f) (fun e => (ha e).measurable.aemeasurable)
  have hm (e : Ix) : Measurable (fun x : Ix → G => f e (x e)) :=
    (ha e).measurable.comp (measurable_pi_apply e)
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  change (Measure.pi fun _ : Ix => DH).map (fun x e => f e (x e)) = Measure.pi fun _ : Ix => DH
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e : Ix => (hm e).aemeasurable)).mp hi]
  congr 1
  funext e
  change (Measure.pi (fun _ : Ix => DH)).map (f e ∘ Function.eval e) = _
  rw [← Measure.map_map (ha e).measurable (measurable_pi_apply e), Measure.pi_map_eval]
  simpa using (ha e).map_eq



theorem p4Q2PZ37BHZ_chart (a b : Ix → G) (g : GRS) :
    MeasurePreserving (DoZ a b g) (HPi Ix) (HPi Ix) ∧
    ∀ y i, ChartZ a b (DoZ a b g y) i = ChartZ a b y (PermZ g i) := by
  obtain ⟨_,mate,_⟩ := p4Q2PZ37BHT_table
  let e : Ix ≃ Ix := ⟨PermZ g,RotS g,fun i => (mate g i).1, fun i => (mate g i).2⟩
  have hp : MeasurePreserving (fun (y : Ix → G) i => y (PermZ g i)) (HPi Ix) (HPi Ix) :=
    p4Q2PZ37BHR_haar e (fun _ => false)
  refine ⟨(p4Q2PZ37BHZ_haar (fun i => (b i)⁻¹) (fun i => (a i)⁻¹)).comp (hp.comp (p4Q2PZ37BHZ_haar a b)),?_⟩
  intro y i
  let v := ChartZ a b y (PermZ g i)
  change a i * ((b i)⁻¹ * v⁻¹ * ((a i)⁻¹)⁻¹)⁻¹ * (b i)⁻¹ = v
  group

theorem p4Q2PZ37BHZ_six (U : Cfg) (i : Ix) :
    Six U Fan Slot i = ChartZ (LabZ U) (BaseZ U) (fun j => U (MidZ j)) i := by
  rcases i with ⟨j,s⟩
  cases s
  · exact (p4Q2PZ37BGO_words U j).1
  · simpa using (p4Q2PZ37BGO_words U j).2

theorem p4Q2PZ37BHZ_transport (D : Finset IE) (j : Ix ≃ ↥D) (L R : Cfg → Ix → G)
      (lab : ∀ U V : Cfg, (∀ l, l ∉ D → V l = U l) → L V = L U ∧ R V = R U)
      (cont : ∀ i, Continuous (fun U => L U i) ∧ Continuous (fun U => R U i)) :
      ∃ T : GRS → Cfg → Cfg, (∀ g, GoodV D (T g)) ∧
        ∀ g U i, ChartZ (L (T g U)) (R (T g U)) (fun a => T g U (j a).val) i =
          ChartZ (L U) (R U) (fun a => U (j a).val) (PermZ g i) := by
    let Y := fun (U : Cfg) a => U (j a).val
    let W := fun g (U : Cfg) => DoZ (L U) (R U) g (Y U)
    let T := fun g (U : Cfg) (l : IE) => if h : l ∈ D then W g U (j.symm ⟨l,h⟩) else U l
    have off (g U l) (h : l ∉ D) : T g U l = U l := dif_neg h
    have mid (g U) : Y (T g U) = W g U := by
      funext i
      change T g U (j i).val = W g U i
      unfold T
      rw [dif_pos (j i).property]
      exact congrArg (W g U) (j.symm_apply_apply i)
    refine ⟨T,fun g => ⟨?_,?_⟩,?_⟩
    · apply continuous_pi
      intro l
      by_cases h : l ∈ D
      · let i := j.symm ⟨l,h⟩
        have t : Continuous (fun U : Cfg => Y U (PermZ g i)) := continuous_apply _
        have c : Continuous (fun U => W g U i) :=
          ((cont i).2.inv.mul ((((cont (PermZ g i)).1.mul t.inv).mul
            (cont (PermZ g i)).2.inv).inv)).mul (cont i).1.inv.inv
        exact c.congr (fun U => (show T g U l = W g U i from dif_pos h).symm)
      · exact (continuous_apply l : Continuous (fun U : Cfg => U l)).congr
          (fun U => (off g U l h).symm)
    · intro A
      have a : MeasurePreserving (fun (x : ↥D → G) i => x (j i)) (HaarU D) (HPi Ix) :=
        p4Q2PZ37BHR_haar j (fun _ => false)
      have b : MeasurePreserving (fun (x : Ix → G) i => x (j.symm i)) (HPi Ix) (HaarU D) :=
        p4Q2PZ37BHR_haar j.symm (fun _ => false)
      refine ⟨_,b.comp ((p4Q2PZ37BHZ_chart (L A) (R A) g).1.comp a),?_⟩
      intro x
      let X := DoZ (L A) (R A) g (fun m => x (j m))
      obtain ⟨l₁,l₂⟩ := lab A (Patch D A x) (fun _ h => dif_neg h)
      have v : Y (Patch D A x) = fun m => x (j m) := funext fun m => dif_pos (j m).property
      have eq : W g (Patch D A x) = X := by
        unfold W
        rw [l₁,l₂,v]
      funext l
      change T g (Patch D A x) l = Patch D A (fun m => X (j.symm m)) l
      unfold T
      rw [eq]
      by_cases h : l ∈ D
      · rw [dif_pos h]
        exact (show Patch D A (fun m => X (j.symm m)) l = X (j.symm ⟨l,h⟩) from dif_pos h).symm
      · rw [dif_neg h]
        simp only [p4Q2PZ37AYF_patch,dif_neg h]
    · intro g U i
      obtain ⟨a,b⟩ := lab U (T g U) (off g U)
      change ChartZ (L (T g U)) (R (T g U)) (Y (T g U)) i = ChartZ (L U) (R U) (Y U) _
      rw [a,b,mid]
      exact (p4Q2PZ37BHZ_chart (L U) (R U) g).2 (Y U) i

theorem p4Q2PZ37BHZ_action :
    ∃ T : GRS → Cfg → Cfg, (∀ g, GoodV SixZ (T g)) ∧
      (∀ g U i, Six (T g U) Fan Slot i = Six U Fan Slot (PermZ g i)) ∧
      (∀ U, T (false,0,false) U = U) ∧
      (∀ g h U, T g (T h U) = T (CompS g h) U) ∧
      ∀ i k : Ix, Function.Involutive (T (GenS i k)) := by
  have inj := (p4Q2PZ37BGU_pairs (0,false) (0,true) (by decide)).2.1
  let e : Ix ≃ ↥(SixZ) := Equiv.ofBijective (fun i =>
    (⟨MidZ i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : ↥(SixZ))) (by
      constructor
      · intro i j h
        have a : Arm (i,1) = Arm (j,1) := congrArg Subtype.val h
        exact congrArg Prod.fst (inj a)
      · rintro ⟨l,hl⟩
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
        exact ⟨i,rfl⟩)
  have out (i : Ix) (j : Fin 3) (h : j ≠ 1) : Arm (i,j) ∉ SixZ := by
    intro a
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp a
    exact h (congrArg Prod.snd (inj (show Arm (k,1) = Arm (i,j) from eq))).symm
  have labels (U V : Cfg) (o : ∀ l, l ∉ SixZ → V l = U l) :
      LabZ V = LabZ U ∧ BaseZ V = BaseZ U := by
    constructor
    · funext i
      exact congrArg (InvT i.2) (o _ (out i 0 (by decide)))
    · funext i
      exact congrArg (InvT i.2) (o _ (out i 2 (by decide)))
  have c (i : Ix) (j : Fin 3) : Continuous (fun U => EndZ U i j) := by
    by_cases h : i.2 = true
    · simp only [if_pos h]
      exact (continuous_apply _).inv
    · simp only [if_neg h]
      exact continuous_apply _
  obtain ⟨T,good,hs⟩ := p4Q2PZ37BHZ_transport SixZ e LabZ BaseZ labels (fun i => ⟨c i 0,c i 2⟩)
  have off (g U l) (h : l ∉ SixZ) : T g U l = U l := p4Q2PZ37BHE_out _ _ (good g) U l h
  have act (g U i) : Six (T g U) Fan Slot i = Six U Fan Slot (PermZ g i) :=
    (p4Q2PZ37BHZ_six (T g U) i).trans ((hs g U i).trans (p4Q2PZ37BHZ_six U (PermZ g i)).symm)
  have ext (U V : Cfg) (o : ∀ l, l ∉ SixZ → V l = U l)
      (h : ∀ i, Six V Fan Slot i = Six U Fan Slot i) : V = U := by
    obtain ⟨a,b⟩ := labels U V o
    funext l
    by_cases m : l ∈ SixZ
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      have cancel (a b c d x y : G) (u : a = c) (v : b = d)
          (eq : a * x⁻¹ * b⁻¹ = c * y⁻¹ * d⁻¹) : x = y := by
        subst c
        subst d
        exact inv_injective (mul_left_cancel (mul_right_cancel eq))
      exact cancel (LabZ V i) (BaseZ V i) (LabZ U i) (BaseZ U i) (V (MidZ i)) (U (MidZ i))
        (congrFun a i) (congrFun b i) (((p4Q2PZ37BHZ_six V i).symm.trans (h i)).trans
          (p4Q2PZ37BHZ_six U i))
    exact o l m
  refine ⟨T,good,act,?_,?_,?_⟩
  · intro U
    refine ext U (T (false,0,false) U) (off (false,0,false) U) ?_
    intro i
    have idn : ∀ j : Ix, PermZ (false,0,false) j = j := by decide +kernel
    exact (act _ U i).trans (congrArg (Six U Fan Slot) (idn i))
  · intro g h U
    refine ext (T (CompS g h) U) (T g (T h U)) ?_ ?_
    · intro l m
      exact ((off g (T h U) l m).trans (off h U l m)).trans (off (CompS g h) U l m).symm
    · intro i
      exact ((act g (T h U) i).trans (act h U (PermZ g i))).trans
        ((congrArg (Six U Fan Slot) ((p4Q2PZ37BHT_table).1 g h i)).trans (act (CompS g h) U i).symm)
  · intro i k U
    let g := GenS i k
    refine ext U (T g (T g U)) ?_ ?_
    · intro l m
      exact (off g (T g U) l m).trans (off g U l m)
    · intro j
      have inv : ∀ a b j : Ix, PermZ (GenS a b) (PermZ (GenS a b) j) = j := by decide +kernel
      exact ((act g (T g U) j).trans (act g U (PermZ g j))).trans
        (congrArg (Six U Fan Slot) (inv i k j))

theorem p4Q2PZ37BHZ_odd (i k : Ix) (T : Cfg → Cfg)
    (ht : ∀ U l, Six (T U) Fan Slot l = Six U Fan Slot (PermZ (GenS i k) l)) (U : Cfg) :
    DD i k (T U) = -DD i k U := by
  let ρ := PermZ (GenS i k)
  have tab : ∀ a b : Ix, (∀ j, PermZ (GenS a b) (PermZ (GenS a b) j) = j) ∧
      PermZ (GenS a b) a = b ∧ PermZ (GenS a b) b = a := by decide +kernel
  have inv : Function.Involutive ρ := (tab i k).1
  obtain ⟨h1,h2⟩ := (tab i k).2
  have r := p4Q2PZ37BGO_reindex k i _ ρ inv h2 h1 ht U
  change (∑ l ∈ (Finset.univ.erase k).erase i, En (Six (T U) Fan Slot i)
    (Six (T U) Fan Slot l)) = ∑ l ∈ (Finset.univ.erase k).erase i,
      En (Six U Fan Slot k) (Six U Fan Slot l) at r
  have he : (Finset.univ.erase k).erase i = (Finset.univ.erase i).erase k := by
    ext l
    simp only [Finset.mem_erase,and_left_comm]
  rw [he] at r
  rw [p4Q2PZ37BGN_split Fan Slot i k (T U),p4Q2PZ37BGN_split Fan Slot i k U,
    p4Q2PZ37BGO_reindex i k _ ρ inv h1 h2 ht U]
  exact (congrArg (fun z => SideE Fan Slot i k i U - z) r).trans (neg_sub _ _).symm

theorem p4Q2PZ37BHZ_three (x y z d c : ℝ) (hc : |c| ≤ 1)
    (recurrence : x-2*c*y+z = 2*(1-c)*d) :
    (1-c)^2*d^2 ≤ 3*(x^2+y^2+z^2) := by
  have h : (c*y)^2 ≤ y^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (show c^2 ≤ 1 by nlinarith [(abs_le.mp hc).1,(abs_le.mp hc).2])
  have a : (x-2*c*y+z)^2 ≤ 3*(x^2+4*(c*y)^2+z^2) := by
    nlinarith only [sq_nonneg (x+2*c*y),sq_nonneg (z+2*c*y),sq_nonneg (x-z)]
  rw [recurrence] at a
  nlinarith only [a,h,sq_nonneg x,sq_nonneg z]

theorem p4Q2PZ37BHZ_variance (f w : G → ℝ) (A B : Bool → G → G)
    (ha : ∀ s, MeasurePreserving (A s) DH DH) (hb : ∀ s, MeasurePreserving (B s) DH DH)
    (cf : Continuous f) (cw : Continuous w) (pw : ∀ x, 0 ≤ w x)
    (b c d K : ℝ) (hc : |c| ≤ 1) (scale : b*(1-c) = 1)
    (hk : 1 ≤ K) (shift : ∀ x, ∃ s, f x-2*c*f (A s x)+f (B s x) = 2*(1-c)*d ∧
      w x ≤ K*w (A s x) ∧ w x ≤ K*w (B s x)) :
    d^2 * (∫ x, w x ∂DH) ≤ 15*K*b^2 * ∫ x, (f x)^2*w x ∂DH := by
  let F := fun x => (f x)^2*w x
  have cp : Continuous F := (cf.pow 2).mul cw
  have it := cp.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have iw := cw.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have aux (T : G → G) (h : MeasurePreserving T DH DH) :
      Integrable (fun x => F (T x)) DH ∧ (∫ x, F (T x) ∂DH) = ∫ x, F x ∂DH := by
    have e := integral_map_of_stronglyMeasurable (μ := DH) h.measurable cp.stronglyMeasurable
    rw [h.map_eq] at e
    have i : Integrable F (Measure.map T DH) := by rw [h.map_eq]; exact it
    exact ⟨(integrable_map_measure cp.aestronglyMeasurable h.measurable.aemeasurable).mp i,e.symm⟩
  obtain ⟨ia,ea⟩ := aux _ (ha true)
  obtain ⟨ib,eb⟩ := aux _ (hb true)
  obtain ⟨ic,ec⟩ := aux _ (ha false)
  obtain ⟨id',ed⟩ := aux _ (hb false)
  have nn (x) : 0 ≤ F x := mul_nonneg (sq_nonneg _) (pw x)
  have u : (∫ x, (1-c)^2*d^2*w x ∂DH) ≤
      ∫ x, 3*K*(F x+F (A true x)+F (B true x)+F (A false x)+F (B false x)) ∂DH := by
    refine integral_mono (iw.const_mul _) ((((it.add ia).add ib).add ic).add id' |>.const_mul _) ?_
    intro x
    obtain ⟨s,e,l,r⟩ := shift x
    have a := mul_le_mul_of_nonneg_right (p4Q2PZ37BHZ_three _ _ _ _ _ hc e) (pw x)
    have t : (1-c)^2*d^2*w x ≤ 3*K*(F x+F (A s x)+F (B s x)) := by
      have z := mul_le_mul_of_nonneg_right hk (nn x)
      unfold F at z ⊢
      linarith only [a,z,mul_le_mul_of_nonneg_left l (sq_nonneg (f (A s x))),
        mul_le_mul_of_nonneg_left r (sq_nonneg (f (B s x)))]
    apply t.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 3*K)
    cases s <;> linarith [nn (A true x),nn (A false x),nn (B true x),nn (B false x)]
  have i₁ : Integrable (fun x => F x + F (A true x)) DH := it.add ia
  have i₂ : Integrable (fun x => F x + F (A true x) + F (B true x)) DH := i₁.add ib
  have i₃ : Integrable (fun x => F x + F (A true x) + F (B true x) + F (A false x)) DH := i₂.add ic
  rw [integral_const_mul,integral_const_mul,integral_add i₃ id',integral_add i₂ ic,
    integral_add i₁ ib,integral_add it ia,ea,eb,ec,ed] at u
  have a := mul_le_mul_of_nonneg_left u (sq_nonneg b)
  have e : b^2*(1-c)^2 = 1 := by rw [← mul_pow,scale,one_pow]
  change d^2 * (∫ x, w x ∂DH) ≤ 15*K*b^2 * ∫ x, F x ∂DH
  linarith only [a,congrArg (fun z => z*d^2*(∫ x, w x ∂DH)) e]

theorem p4Q2PZ37BHZ_tail (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f X : Cfg → ℝ) (cf : Continuous f) (cx : Continuous X)
    (b M u : ℝ) (h : ∀ U, b^2*(f U)^2 ≤ M*Real.exp (X U/4)) :
    b^2*Real.exp (u/4)*(∫ U, if u < X U then (f U)^2 else 0 ∂μ) ≤
      M*(∫ U, Real.exp (X U/2) ∂μ) := by
  have s : MeasurableSet {U | u < X U} := measurableSet_lt measurable_const cx.measurable
  have it : Integrable (fun U => if u < X U then (f U)^2 else 0) μ :=
    (p4Q2PZ37BHD_int μ _ (cf.pow 2)).indicator s
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono (it.const_mul _) ((p4Q2PZ37BHD_int μ _ (cx.div_const 2).rexp).const_mul M) ?_
  intro U
  have t := mul_le_mul_of_nonneg_right (h U) (Real.exp_pos (X U/4)).le
  rw [mul_assoc M,← Real.exp_add,show X U/4+X U/4 = X U/2 by ring] at t
  apply le_trans _ t
  change b^2*Real.exp (u/4)*(if u < X U then (f U)^2 else 0) ≤ _
  split_ifs with e
  · rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  · rw [mul_zero]
    positivity

theorem p4Q2PZ37BHZ_local (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f r : Cfg → ℝ) (cf : Continuous f) (cr : Continuous r) (pr : ∀ U, 0 < r U)
    (C : ℝ) (hc : 1 ≤ C) (η : ℝ)
    (tail : (∫ U, TailY f r (Real.log C) U ∂μ) ≤ (1-η)*Mom μ f) :
    Mom μ (fun U => FracY (r U)*f U) ≤
      (1-(1-((C-1)/(1+C))^2)*η)*Mom μ f := by
  let q := ((C-1)/(1+C))^2
  have cp : 0 < C := by linarith
  have c : Continuous (fun U => FracY (r U)*f U) :=
    ((continuous_const.sub cr).div (continuous_const.add cr)
      (fun U => (add_pos zero_lt_one (pr U)).ne')).mul cf
  have it := (p4Q2PZ37BHY_tail μ f r cf cr pr (Real.log C)).1
  have iff' := p4Q2PZ37BHD_int μ _ (cf.pow 2)
  have le : q ≤ 1 := pow_le_one₀ (div_nonneg (by linarith) (by positivity))
    ((div_le_iff₀ (by positivity)).mpr (by linarith))
  have a : Mom μ (fun U => FracY (r U)*f U) ≤
      ∫ U, q*(f U)^2+(1-q)*TailY f r (Real.log C) U ∂μ := by
    refine integral_mono (p4Q2PZ37BHD_int μ _ (c.pow 2))
      ((iff'.const_mul q).add (it.const_mul (1-q))) ?_
    intro U
    change (FracY (r U)*f U)^2 ≤ q*(f U)^2+(1-q)*(if Real.log C < |Real.log (r U)| then (f U)^2 else 0)
    rw [mul_pow]
    split_ifs with h
    · have l : |FracY (r U)| ≤ 1 := by
        rw [abs_div,abs_of_pos (show 0 < 1+r U by have := pr U; linarith)]
        exact (div_le_iff₀ (by have := pr U; linarith)).mpr
          (abs_le.mpr (by constructor <;> linarith [pr U]))
      have v := mul_le_of_le_one_left (sq_nonneg (f U)) (show (FracY (r U))^2 ≤ 1 by nlinarith [(abs_le.mp l).1,(abs_le.mp l).2])
      linarith
    · obtain ⟨l,u⟩ := abs_le.mp (le_of_not_gt h)
      have up := (Real.log_le_log_iff (pr U) cp).mp u
      have lo : 1/r U ≤ C := by
        rw [one_div,← Real.log_le_log_iff (inv_pos.mpr (pr U)) cp,Real.log_inv]
        linarith
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr ((p4Q2PZ37BHY_ratio _ _ (pr U) up lo).trans (le_abs_self _))) (sq_nonneg _)
  rw [integral_add (iff'.const_mul q) (it.const_mul (1-q)),integral_const_mul,integral_const_mul] at a
  exact a.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left tail (sub_nonneg.mpr le))).trans_eq
    (by unfold q; ring))

theorem p4Q2PZ37BHZ_step (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (f : Cfg → ℝ) (cf : Continuous f) (anti : ∀ U, f (T U) = -f U)
    (C η : ℝ) (hc : 1 ≤ C)
    (tail : (∫ U, TailY f (RatioX b D T) (Real.log C) U ∂μ) ≤ (1-η)*Mom μ f) :
    Mom μ (PE (RatioX b D T) T f) ≤ (1-(1-((C-1)/(1+C))^2)*η)*Mom μ f := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq cf.measurable.aestronglyMeasurable).mpr
    (p4Q2PZ37BHD_int μ _ (cf.pow 2))
  obtain ⟨mp,hp,fixp,best⟩ := p4Q2PZ37BHE_invariant b μ hi D T ht inv f cf.measurable hf
  have split := (best (fun _ => 0) measurable_const (memLp_const 0)
    (Filter.Eventually.of_forall fun _ => rfl)).1
  simp only [sub_zero] at split
  exact (p4Q2PZ37BHY_odd b μ hi D T ht inv f cf anti _ mp hp
    (Filter.Eventually.of_forall fixp) split).trans (p4Q2PZ37BHZ_local μ f _ cf cr pr C hc η tail)

theorem p4Q2PZ37BHZ_DD (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ T : GRS → Cfg → Cfg, (∀ g, GoodV SixZ (T g)) ∧
      (∀ g h U, T g (T h U) = T (CompS g h) U) ∧
      ∀ i j : Ix, let V := T (GenS i j)
      Function.Involutive V ∧ (∀ U, DD i j (V U) = -DD i j U) ∧
      ∀ C η : ℝ, 1 ≤ C →
        (∫ U, TailY (DD i j) (RatioX b SixZ V) (Real.log C) U ∂μ) ≤ (1-η)*Mom μ (DD i j) →
        Mom μ (PE (RatioX b SixZ V) V (DD i j)) ≤
          (1-(1-((C-1)/(1+C))^2)*η)*Mom μ (DD i j) := by
  obtain ⟨T,good,act,_,comp,inv⟩ := p4Q2PZ37BHZ_action
  refine ⟨T,good,comp,?_⟩
  intro i j V
  have anti := p4Q2PZ37BHZ_odd i j V (act _)
  exact ⟨inv i j,anti,p4Q2PZ37BHZ_step b μ hi _ V (good _) (inv i j) _ (p4Q2PZ37BGW_cont i j).2 anti⟩

theorem p4Q2PZ37BHZ_poly (b c K η V B : ℝ) (m : ℕ)
    (hb : 0 < b) (hK : 0 ≤ K) (hv : 0 ≤ V)
    (mass : c ≤ b^(3*m)*η)
    (loss : B ≤ (1-K*η)*V) :
    (K*c/b^(3*m))*V ≤ V-B := by
  have a : K*c/b^(3*m) ≤ K*η := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_assoc,mul_comm η]
    exact mul_le_mul_of_nonneg_left mass hK
  linarith [mul_le_mul_of_nonneg_right a hv]

theorem p4Q2PZ37BHZ_mix (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (M : ℝ) (align : ∀ᶠ n in atTop, (∫ U, DM (β n) U ∂(μ n)) ≤ M)
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (x : ℕ → ℝ), DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ 
        |F n l| ≤ L ∧ (r < t → t-r ≤ k ∧ x k = F n l ∧ |x 0| ≤ L ∧ ∀ d,
          ∃ (D : Finset IE) (T : Cfg → Cfg) (f : Cfg → ℝ) (R η : ℝ),
            GoodV D T ∧ Function.Involutive T ∧ Continuous f ∧ (∀ U, f (T U) = -f U) ∧
            (x d)^2 = Mom (μ n) f ∧ (x (d+1))^2 = Mom (μ n) (PE (RatioX (β n) D T) T f) ∧
            1 ≤ R ∧ (∫ U, TailY f (RatioX (β n) D T) (Real.log R) U ∂(μ n)) ≤ (1-η)*Mom (μ n) f ∧
            12*m*a n ≤ (1-((R-1)/(1+R))^2)*η))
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
  refine p4Q2PZ37BHW_mix β μ hi s i F b a m C A L B hL cap hm hC ha scale localData M align ?_ far near
  filter_upwards [mix] with n hn
  intro l hl h
  obtain ⟨t,r,k,x,sep,rad,raw,tail⟩ := hn l hl h
  refine ⟨t,r,k,x,sep,rad,raw,fun e => ?_⟩
  obtain ⟨dist,eq,start,loss⟩ := tail e
  refine ⟨dist,eq,start,fun d => ?_⟩
  obtain ⟨D,T,f,R,η,good,inv,cf,odd,hx,hy,hr,ht,rate⟩ := loss d
  have budget := p4Q2PZ37BHZ_step (β n) (μ n) (hi n) D T good inv f cf odd R η hr ht
  refine ⟨(x (d+1))^2,(x d)^2-(x (d+1))^2,0,0,1-(1-((R-1)/(1+R))^2)*η,
    le_rfl,zero_le_one,by ring,by ring,by simp,?_,by linarith⟩
  rw [hx,hy]
  exact budget

theorem p4Q2PZ37BHZ_pairing (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) (f p g : Cfg → ℝ)
    (cf : Continuous f) (cp : Continuous p) (cg : Continuous g)
    (fix : ∀ U, g (T U) = g U) (eq : p = PE (RatioX b D T) T f) :
    (∫ U, f U*g U ∂μ) = (∫ U, p U*g U ∂μ) ∧
    Mom μ f = Mom μ (fun U => f U-p U) + Mom μ p := by
  let H := fun U => f U*g U-p U*g U
  have ch : Continuous H := (cf.mul cg).sub (cp.mul cg)
  have z := p4Q2PZ37BHE_change b μ hi D T ht inv H ch.measurable
  have a : (fun U => H (T U)*RatioX b D T U) = fun U => -H U := by
    funext U
    have u : (f (T U)-p (T U))*RatioX b D T U = -(f U-p U) := by
      rw [eq]
      exact (p4Q2PZ37BHE_pair _ T inv (p4Q2PZ37BGX_ratio b D T ht.1).2
        (p4Q2PZ37BHE_ratio b D T inv) f U).2.2.2.2
    unfold H
    rw [fix,← sub_mul,← sub_mul,mul_right_comm,u,neg_mul]
  rw [a,integral_neg] at z
  have zero : (∫ U, H U ∂μ) = 0 := by linarith
  unfold H at zero
  have i₁ : Integrable (fun U => f U*g U) μ := p4Q2PZ37BHD_int μ _ (cf.mul cg)
  have i₂ : Integrable (fun U => p U*g U) μ := p4Q2PZ37BHD_int μ _ (cp.mul cg)
  rw [integral_sub i₁ i₂] at zero
  refine ⟨sub_eq_zero.mp zero,?_⟩
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq cf.measurable.aestronglyMeasurable).mpr
    (p4Q2PZ37BHD_int μ _ (cf.pow 2))
  have s := ((p4Q2PZ37BHE_invariant b μ hi D T ht inv f cf.measurable hf).2.2.2
    (fun _ => 0) measurable_const (memLp_const 0) (Filter.Eventually.of_forall fun _ => rfl)).1
  rw [eq]
  simpa only [sub_zero] using s

theorem p4Q2PZ37BHZ_move (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (f : ℕ → Cfg → ℝ) (g : Cfg → ℝ)
    (cf : ∀ j, Continuous (f j)) (cg : Continuous g) (k : ℕ) («λ₀» : ℝ)
    (step : ∀ j < k, ∃ (D : Finset IE) (T : Cfg → Cfg),
      GoodV D T ∧ Function.Involutive T ∧ (∀ U, g (T U) = g U) ∧
      f (j+1) = PE (RatioX b D T) T (f j) ∧
      «λ₀»*Mom μ (f j) ≤ Mom μ (fun U => f j U-f (j+1) U)) :
    (∫ U, f 0 U*g U ∂μ) = (∫ U, f k U*g U ∂μ) ∧
    Mom μ (f k) ≤ Real.exp (-«λ₀»*k)*Mom μ (f 0) := by
  induction k with
  | zero => simp
  | succ j ih =>
    obtain ⟨a,h⟩ := ih (fun i u => step i (Nat.lt_succ_of_lt u))
    obtain ⟨D,T,ht,inv,fix,eq,loss⟩ := step j (Nat.lt_succ_self _)
    obtain ⟨e,v⟩ := p4Q2PZ37BHZ_pairing b μ hi D T ht inv _ _ g (cf j) (cf (j+1)) cg fix eq
    refine ⟨a.trans e,?_⟩
    have nn : 0 ≤ Mom μ (f j) := integral_nonneg fun _ => sq_nonneg _
    have one : Mom μ (f (j+1)) ≤ Real.exp (-«λ₀»)*Mom μ (f j) := by
      linarith only [loss,v,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-«λ₀»)) nn]
    rw [Nat.cast_succ,mul_add,mul_one,add_comm (-«λ₀» * (j:ℝ)),Real.exp_add,mul_assoc]
    exact one.trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)

theorem p4Q2PZ37BHZ_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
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
        ∀ j < k, ∃ (D : Finset IE) (T : Cfg → Cfg),
          GoodV D T ∧ Function.Involutive T ∧ (∀ U, g (T U) = g U) ∧
          f (j+1) = PE (RatioX (β n) D T) T (f j) ∧
          (12*m*a n)*Mom (μ n) (f j) ≤ Mom (μ n) (fun U => f j U-f (j+1) U))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        |(∑ t ∈ s n, if b n t = l then F n t else 0) - BlockI (μ n) S p u v w| +
          (∑ z ∈ NodesI S p u v, |FluxH S p u v w z|)*CI (β n) ≤ a n*C*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BHI_uniform β μ hi s i F b a m C A L B hL cap hm hC ha scale localData ?_ far near
  filter_upwards [mix] with n hn
  intro l hl h
  obtain ⟨t,r,k,f,g,sep,rad,dist,cf,cg,eq,start,step⟩ := hn l hl h
  obtain ⟨stay,dec⟩ := p4Q2PZ37BHZ_move (β n) (μ n) (hi n) f g cf cg k (12*m*a n) step
  refine ⟨t,r,6*m*a n,sep,rad,le_rfl,?_,fun _ => ?_⟩
  · rw [eq]
    exact (sq_le_sq.mp ((p4Q2PZ37BGW_cs (μ n) _ _ (cf 0) cg).trans start)).trans_eq (abs_of_nonneg hL)
  have nn : 0 ≤ Mom (μ n) g := integral_nonneg fun _ => sq_nonneg _
  have ha' := (scale n).1
  have ed : -(12*m*a n)*(k : ℝ) ≤ -(6*m*a n)*(t-r) + -(6*m*a n)*(t-r) := by
    linarith only [mul_le_mul_of_nonneg_left dist (by positivity : 0 ≤ 12*m*a n)]
  have bound : (F n l)^2 ≤ (L*Real.exp (-(6*m*a n)*(t-r)))^2 := by
    rw [eq,stay]
    refine (p4Q2PZ37BGW_cs (μ n) _ _ (cf k) cg).trans ((mul_le_mul_of_nonneg_right dec nn).trans ?_)
    rw [mul_assoc,mul_pow,pow_two (Real.exp _),← Real.exp_add,mul_comm (L^2)]
    exact mul_le_mul (Real.exp_le_exp.mpr ed) start
      (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) nn) (Real.exp_pos _).le
  exact (sq_le_sq.mp bound).trans_eq (abs_of_nonneg (mul_nonneg hL (Real.exp_pos _).le))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_rim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_star
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_stars
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_chart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_odd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_three
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_DD
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_poly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_pairing
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_move
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHZ_spatial
