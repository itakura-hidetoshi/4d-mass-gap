import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTemporalIncidenceWeightedContrastV1_PZ37BIA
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
local instance bibProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BIB_incidence :
    ∀ p ∈ Inc SixZ, ∃ i : Ix, ∃ j : Fin 4, IR p j = MidZ i ∧
      ∀ k : Fin 4, k ≠ j → IR p k ∉ SixZ := by
  decide +kernel

theorem p4Q2PZ37BIB_chord (x y : G) :
    Chord x y ^ 2 = 2*(1-chi (x⁻¹*y)) := by
  have h := (abs_le.mp (p4Q2PZ37AWJ_char_abs (x⁻¹*y))).2
  rw [Real.sq_sqrt (by linarith : 0 ≤ 2-2*chi (x⁻¹*y))]
  ring

theorem p4Q2PZ37BIB_face (U : Cfg) (p : IP) (j : Fin 4) :
    WE p U = 1-chi (U (IR p j)*Stap U p j) := by
  have e : Put U (IR p j) (U (IR p j)) = U := by
    funext l
    by_cases h : l = IR p j
    · subst l
      simp
    · simp [h]
  have t := p4Q2PZ37BGL_face U p j (U (IR p j))
  rw [e] at t
  exact congrArg (fun a : ℝ => 1-a) t

theorem p4Q2PZ37BIB_pair (U : Cfg) (i k : Ix) (b u : ℝ) (hb : 0 < b)
    (small : ∀ p ∈ Inc SixZ, b*WE p U ≤ u) :
    b*Chord (Six U Fan Slot i) (Six U Fan Slot k)^2 ≤ 8*u := by
  let z := (U RootE)⁻¹
  have one (l : Ix) : b*Chord z (Six U Fan Slot l)^2 ≤ 2*u := by
    have h := small (Fan l) (p4Q2PZ37BIA_faces.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
    rw [p4Q2PZ37BIB_face U _ (Slot l),congrFun p4Q2PZ37BGO_chart.2.2 l] at h
    unfold z
    rw [p4Q2PZ37BIB_chord,inv_inv]
    change b*(2*(1-chi (U RootE*Stap U (Fan l) (Slot l)))) ≤ 2*u
    linarith only [h]
  have t := pow_le_pow_left₀ (Real.sqrt_nonneg _) (p4Q2PZ37BGT_triangle
    (Six U Fan Slot i) (Six U Fan Slot k) z) 2
  linarith only [one i,one k,mul_le_mul_of_nonneg_left t hb.le,
    mul_nonneg hb.le (sq_nonneg (Chord z (Six U Fan Slot i)-Chord z (Six U Fan Slot k)))]

theorem p4Q2PZ37BIB_mid (U V : Cfg) (off : ∀ l, l ∉ SixZ → V l = U l) (i : Ix) :
    Chord (U (MidZ i)) (V (MidZ i)) = Chord (Six U Fan Slot i) (Six V Fan Slot i) := by
  have inj := (p4Q2PZ37BGU_pairs (0,false) (0,true) (by decide)).2.1
  have out (j : Fin 3) (h : j ≠ 1) : V (Arm (i,j)) = U (Arm (i,j)) := by
    apply off
    intro a
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp a
    exact h (congrArg Prod.snd (inj (show Arm (k,1) = Arm (i,j) from eq))).symm
  have l : LabZ V i = LabZ U i := congrArg (InvT i.2) (out 0 (by decide))
  have r : BaseZ V i = BaseZ U i := congrArg (InvT i.2) (out 2 (by decide))
  rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six]
  change _ = Chord (LabZ U i*(U (MidZ i))⁻¹*(BaseZ U i)⁻¹)
    (LabZ V i*(V (MidZ i))⁻¹*(BaseZ V i)⁻¹)
  rw [l,r,(p4Q2PZ37BGR_isometry _ _ (BaseZ U i)⁻¹).2.1,
    (p4Q2PZ37BGR_isometry _ _ (LabZ U i)).1,(p4Q2PZ37BGR_isometry _ _ 1).2.2]

theorem p4Q2PZ37BIB_single (U V : Cfg) (p : IP) (j : Fin 4)
    (same : ∀ k : Fin 4, k ≠ j → V (IR p k) = U (IR p k))
    (b u : ℝ) (hb : 0 < b) (small : b*WE p U ≤ u)
    (move : b*Chord (U (IR p j)) (V (IR p j))^2 ≤ 8*u) :
    b*WE p V ≤ 9*u := by
  have e : Stap V p j = Stap U p j := by
    fin_cases j
    · simp [same 1 (by decide),same 2 (by decide),same 3 (by decide)]
    · simp [same 0 (by decide),same 2 (by decide),same 3 (by decide)]
    · simp [same 0 (by decide),same 1 (by decide),same 3 (by decide)]
    · simp [same 0 (by decide),same 1 (by decide),same 2 (by decide)]
  let a := U (IR p j)
  let c := V (IR p j)
  let z := Stap U p j
  have h : b*Chord a⁻¹ z ^ 2 ≤ 2*u := by
    rw [p4Q2PZ37BIB_chord,inv_inv]
    rw [p4Q2PZ37BIB_face U p j] at small
    unfold a z
    linarith only [small]
  have t := p4Q2PZ37BGT_triangle c⁻¹ z a⁻¹
  rw [(p4Q2PZ37BGR_isometry a c 1).2.2] at t
  have sq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) t 2) hb.le
  have bd : b*Chord c⁻¹ z ^ 2 ≤ 18*u := by
    change b*Chord a c ^ 2 ≤ 8*u at move
    linarith only [sq,h,move,mul_nonneg hb.le (sq_nonneg (Chord a c-2*Chord a⁻¹ z))]
  rw [p4Q2PZ37BIB_chord,inv_inv] at bd
  rw [p4Q2PZ37BIB_face V p j,e]
  unfold c z at bd
  linarith only [bd]

theorem p4Q2PZ37BIB_external (U V : Cfg) (off : ∀ l, l ∉ SixZ → V l = U l)
    (π : Ix → Ix) (act : ∀ i, Six V Fan Slot i = Six U Fan Slot (π i))
    (b u : ℝ) (hb : 0 < b) (small : ∀ p ∈ Inc SixZ, b*WE p U ≤ u) :
    ∀ p ∈ Inc SixZ, b*WE p V ≤ 9*u := by
  intro p hp
  obtain ⟨i,j,eq,one⟩ := p4Q2PZ37BIB_incidence p hp
  refine p4Q2PZ37BIB_single U V p j (fun k hk => off _ (one k hk)) b u hb (small p hp) ?_
  rw [eq,p4Q2PZ37BIB_mid U V off,act]
  exact p4Q2PZ37BIB_pair U i (π i) b u hb small

theorem p4Q2PZ37BIB_root (U V : Cfg) (off : ∀ l, l ∉ SixZ → V l = U l)
    (π : Ix → Ix) (inv : Function.Involutive π)
    (act : ∀ i, Six V Fan Slot i = Six U Fan Slot (π i)) :
    SumY (Finset.univ.image Fan) U = SumY (Finset.univ.image Fan) V := by
  have h : V RootE = U RootE := off _ (by decide +kernel)
  have one (W : Cfg) (i : Ix) : WE (Fan i) W = 1-chi (W RootE*Six W Fan Slot i) := by
    rw [p4Q2PZ37BIB_face W _ (Slot i),congrFun p4Q2PZ37BGO_chart.2.2 i]
  let e : Ix ≃ Ix := ⟨π,π,inv,inv⟩
  have he (i : Ix) : WE (Fan i) V = WE (Fan (e i)) U := by
    rw [one,one,h,act]
    rfl
  have inj : Set.InjOn Fan (↑(Finset.univ : Finset Ix) : Set Ix) :=
    p4Q2PZ37BGO_chart.1.injOn
  change (∑ p ∈ Finset.univ.image Fan, WE p U) = ∑ p ∈ Finset.univ.image Fan, WE p V
  rw [Finset.sum_image inj,Finset.sum_image inj]
  simp_rw [he]
  exact (Equiv.sum_comp e (fun i => WE (Fan i) U)).symm

theorem p4Q2PZ37BIB_ratio (T : Cfg → Cfg) (ht : GoodV SixZ T)
    (i j : Ix) (act : ∀ U k, Six (T U) Fan Slot k = Six U Fan Slot (PermZ (GenS i j) k))
    (b u : ℝ) (hb : 0 < b) (hu : 0 ≤ u) (U : Cfg)
    (small : ∀ p ∈ Inc SixZ, b*WE p U ≤ u) :
    |Real.log (RatioX b SixZ T U)| ≤ 270*u := by
  have off := p4Q2PZ37BHE_out _ _ ht U
  have tab : ∀ a d : Ix, ∀ k, PermZ (GenS a d) (PermZ (GenS a d) k) = k := by decide +kernel
  have root := p4Q2PZ37BIB_root U (T U) off _ (tab i j) (act U)
  have extb := p4Q2PZ37BIB_external U (T U) off _ (act U) b u hb small
  have nn (W : Cfg) (p : IP) : 0 ≤ b*WE p W :=
    mul_nonneg hb.le (sub_nonneg.mpr (abs_le.mp (p4Q2PZ37AWJ_char_abs _)).2)
  have bd := p4Q2PZ37BIA_budget b u U (T U) (congrArg (fun z => b*z) root) (by
    intro p hp
    have hm := (Finset.mem_sdiff.mp hp).1
    exact abs_le.mpr ⟨by linarith only [small p hm,nn (T U) p,hu],
      by linarith only [extb p hm,nn U p]⟩)
  have he (x : G) : specialUnitaryWilsonPlaquetteEnergy 2 x = 1 - chi x := by
    rw [(p4Q2PZ37BCO_character x 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  have eq (W : Cfg) : Act (Inc SixZ) W = SumY (Inc SixZ) W := by
    unfold p4Q2PZ37AYE_action
    simp only [he]
  change |Real.log (IW b SixZ (T U)/IW b SixZ U)| ≤ _
  unfold p4Q2PZ37AYF_weight
  rw [← Real.exp_sub,Real.log_exp,← mul_sub,eq,eq,neg_mul,abs_neg]
  exact bd

theorem p4Q2PZ37BIB_amplitude (U : Cfg) (i j : Ix) (ne : i ≠ j)
    (b u : ℝ) (hb : 0 < b) (small : ∀ p ∈ Inc SixZ, b*WE p U ≤ u) :
    |b*DD i j U| ≤ 16*u := by
  let v := Six U Fan Slot
  have h (k l : Ix) : 0 ≤ b*En (v k) (v l) ∧ b*En (v k) (v l) ≤ 4*u := by
    have p := p4Q2PZ37BIB_pair U k l b u hb small
    rw [p4Q2PZ37BIB_chord] at p
    refine ⟨mul_nonneg hb.le (sub_nonneg.mpr (abs_le.mp (p4Q2PZ37AWJ_char_abs _)).2),?_⟩
    change b*(1-chi ((Six U Fan Slot k)⁻¹*Six U Fan Slot l)) ≤ 4*u
    linarith only [p]
  let S := (Finset.univ.erase i).erase j
  have card : S.card = 4 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  change |b*(∑ l ∈ S, (En (v j) (v l)-En (v i) (v l)))| ≤ _
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _l ∈ S, 4*u) ?_ ?_)
  · refine Finset.sum_le_sum fun l _ => ?_
    rw [mul_sub]
    exact abs_le.mpr ⟨by linarith only [h j l,h i l],by linarith only [h j l,h i l]⟩
  · rw [Finset.sum_const,card,nsmul_eq_mul]
    norm_num
    linarith

theorem p4Q2PZ37BIB_turn (k : Fin 3) (c t : ℝ) (unit : c^2+t^2 = 1) :
    ∃ A : G → G, MeasurePreserving A DH DH ∧
      ∀ y g : G, chi (A y*g) = c*chi (y*g)+t*chi (y*g*Quat k.succ) := by
  obtain ⟨r,q,hr,h,e⟩ := p4Q2PZ37BHA_blend 1 (Quat k.succ) c t
  rw [inv_one,one_mul,p4Q2PZ37BHA_zero,mul_zero,add_zero,unit] at h
  have er : r = 1 := by nlinarith only [hr,h]
  simp only [mul_one,er,one_mul] at e
  refine ⟨fun y => q*y,?_,?_⟩
  · simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G q 1
  · intro y g
    have cyc (a b : G) : chi (a*b) = chi (b*a) := by
      simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (b*a) a).2
    rw [mul_assoc,cyc q,← e]

theorem p4Q2PZ37BIB_shifts (k : Fin 3) (v : Ix → G) (a d b c s : ℝ)
    (g : G) (hb : 1 ≤ b) (sc : b*(1-c) = 1) (unit : c^2+s^2 = 1) :
    let f := fun y : G => a*chi (y*g)+d
    let z := fun y : G => a*chi (y*g*Quat k.succ)
    ∃ A B : Bool → G → G, (∀ i, MeasurePreserving (A i) DH DH) ∧
      (∀ i, MeasurePreserving (B i) DH DH) ∧ ∀ y, ∃ i,
      f y-2*c*f (A i y)+f (B i y) = 2*(1-c)*d ∧
      Wt v b y ≤ Real.exp 24*Wt v b (A i y) ∧ Wt v b y ≤ Real.exp 24*Wt v b (B i y) ∧
      s^2*(z y)^2 = (f (A i y)-c*f y-(1-c)*d)^2 := by
  intro f z
  let t : Bool → ℝ := fun i => if i then s else -s
  have ts (i) : t i ^ 2 = s^2 := by cases i <;> simp [t]
  choose A ha ea using fun i => p4Q2PZ37BIB_turn k c (t i) (by rw [ts,unit])
  choose B hb' eb using fun i => p4Q2PZ37BIB_turn k (2*c^2-1) (2*c*t i)
    (by rw [mul_pow,ts,show s^2 = 1-c^2 by linarith only [unit]]; ring)
  obtain ⟨r,u,_,pot⟩ := p4Q2PZ37BHA_fold v Finset.univ
  refine ⟨A,B,ha,hb',?_⟩
  intro y
  have bound : Pot v y ≤ 6 := by
    calc
      _ ≤ ∑ _i : Ix, (1:ℝ) := Finset.sum_le_sum fun i _ =>
        (abs_le.mp (p4Q2PZ37AWJ_char_abs (y*v i))).2
      _ = 6 := by norm_num [Fintype.card_prod]
  have pos : ∃ i, 0 ≤ r*t i*chi (y*u*Quat k.succ) := by
    rcases le_total 0 (r*s*chi (y*u*Quat k.succ)) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,by simp only [t,Bool.false_eq_true,if_false,mul_neg,neg_mul,neg_nonneg]; exact h⟩
  obtain ⟨i,hi⟩ := pos
  have ax (x) : Pot v x = r*chi (x*u) := pot x
  have pa : Pot v (A i y) = c*Pot v y+r*t i*chi (y*u*Quat k.succ) := by
    rw [ax,ax,ea]
    ring
  have pb : Pot v (B i y) = (2*c^2-1)*Pot v y+2*c*(r*t i*chi (y*u*Quat k.succ)) := by
    rw [ax,ax,eb]
    ring
  obtain ⟨l,h⟩ := p4Q2PZ37BIA_rotation b c _ _ hb sc hi bound
  rw [← pa] at l
  rw [← pb] at h
  refine ⟨i,?_,l,h,?_⟩
  · unfold f
    rw [ea,eb]
    ring
  · unfold f z
    rw [ea,← ts i]
    ring

theorem p4Q2PZ37BIB_transverse (f z w : G → ℝ) (cf : Continuous f) (cz : Continuous z)
    (cw : Continuous w) (pw : ∀ x, 0 ≤ w x) (A : Bool → G → G)
    (ha : ∀ i, MeasurePreserving (A i) DH DH) (b c s d K : ℝ)
    (hb : 1 ≤ b) (hc : |c| ≤ 1) (sc : b*(1-c) = 1) (hs : 1 ≤ b*s^2) (hk : 1 ≤ K)
    (offset : d^2*(∫ x, w x ∂DH) ≤ 15*K*b^2*(∫ x, (f x)^2*w x ∂DH))
    (shift : ∀ x, ∃ i, w x ≤ K*w (A i x) ∧
      s^2*(z x)^2 = (f (A i x)-c*f x-(1-c)*d)^2) :
    let M := ∫ x, (f x)^2*w x ∂DH
    (∫ x, (z x)^2*w x ∂DH) ≤ 3*b*(2*K*M+M+15*K*M) := by
  intro M
  let F := fun y => (f y)^2*w y
  have cp : Continuous F := (cf.pow 2).mul cw
  have it := cp.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have iw := cw.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have iz := ((cz.pow 2).mul cw).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have aux (i : Bool) :
      Integrable (fun x => F (A i x)) DH ∧ (∫ x, F (A i x) ∂DH) = ∫ x, F x ∂DH := by
    have e := integral_map_of_stronglyMeasurable (μ := DH) (ha i).measurable cp.stronglyMeasurable
    rw [(ha i).map_eq] at e
    have h : Integrable F (Measure.map (A i) DH) := by rw [(ha i).map_eq]; exact it
    exact ⟨(integrable_map_measure cp.aestronglyMeasurable (ha i).measurable.aemeasurable).mp h,e.symm⟩
  obtain ⟨ia,ea⟩ := aux true
  obtain ⟨ib,eb⟩ := aux false
  have sumInt : Integrable (fun x => F (A true x)+F (A false x)) DH := ia.add ib
  have ip : Integrable (fun x => K*(F (A true x)+F (A false x))+F x) DH := (sumInt.const_mul K).add it
  have bd : (∫ x, s^2*((z x)^2*w x) ∂DH) ≤
      ∫ x, 3*(K*(F (A true x)+F (A false x))+F x+((1-c)^2*d^2)*w x) ∂DH := by
    refine integral_mono (iz.const_mul _) ((ip.add (iw.const_mul _)).const_mul _) ?_
    intro x
    obtain ⟨i,h,e⟩ := shift x
    have nn (y) : 0 ≤ F y := mul_nonneg (sq_nonneg _) (pw y)
    have dom : (f (A i x))^2*w x ≤ K*(F (A true x)+F (A false x)) := by
      calc
        _ ≤ K*F (A i x) := by
          unfold F
          rw [mul_left_comm K]
          exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          cases i
          · exact le_add_of_nonneg_left (nn _)
          · exact le_add_of_nonneg_right (nn _)) (by linarith only [hk])
    have sos (u v t : ℝ) : (u-v-t)^2 ≤ 3*(u^2+v^2+t^2) := by
      linarith only [sq_nonneg (u+v),sq_nonneg (u+t),sq_nonneg (v-t)]
    have c2 : c^2 ≤ 1 := by nlinarith only [(abs_le.mp hc).1,(abs_le.mp hc).2]
    have h1 := mul_le_mul_of_nonneg_right (sos (f (A i x)) (c*f x) ((1-c)*d)) (pw x)
    have h2 := mul_le_mul_of_nonneg_right c2 (nn x)
    change s^2*((z x)^2*w x) ≤ _
    rw [← mul_assoc,e]
    unfold F at h2 dom ⊢
    linarith only [h1,h2,dom]
  rw [integral_const_mul,integral_const_mul,integral_add ip (iw.const_mul _),
    integral_add (sumInt.const_mul K) it,integral_const_mul,integral_add ia ib,ea,eb,integral_const_mul] at bd
  have d1 := mul_le_mul_of_nonneg_left offset (sq_nonneg (1-c))
  rw [← mul_assoc ((1-c : ℝ)^2) (15*K*b^2),show (1-c)^2*(15*K*b^2) = 15*K by
    rw [show (1-c)^2*(15*K*b^2) = 15*K*(b*(1-c))^2 by ring,sc]; ring] at d1
  have nz : 0 ≤ ∫ x, (z x)^2*w x ∂DH := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (pw x)
  change s^2*(∫ x, (z x)^2*w x ∂DH) ≤ 3*(K*(M+M)+M+(1-c)^2*d^2*(∫ x, w x ∂DH)) at bd
  change (1-c)^2*(d^2*(∫ x, w x ∂DH)) ≤ 15*K*M at d1
  linarith only [mul_le_mul_of_nonneg_left bd (show 0 ≤ b by linarith),
    mul_le_mul_of_nonneg_left d1 (show 0 ≤ b by linarith),mul_le_mul_of_nonneg_right hs nz]

theorem p4Q2PZ37BIB_variance (v : Ix → G) (a d b : ℝ) (g : G) (hb : 1 ≤ b) :
    let f := fun y : G => a*chi (y*g)+d
    let M := ∫ y, (f y)^2*Wt v b y ∂DH
    d^2*Part v b ≤ 15*Real.exp 24*b^2*M ∧
      a^2*Part v b ≤ 194*Real.exp 24*b^2*M := by
  intro f M
  let c := 1-1/b
  let s := Real.sqrt (1-c^2)
  let K := Real.exp 24
  let w := Wt v b
  let x := fun y : G => a*chi (y*g)
  let z := fun (k : Fin 3) (y : G) => a*chi (y*g*Quat k.succ)
  have bp : 0 < b := by linarith
  have sc : b*(1-c) = 1 := by unfold c; field_simp; ring
  have cp : 0 ≤ c := by unfold c; exact sub_nonneg.mpr ((div_le_iff₀ bp).mpr (by linarith))
  have cu : c ≤ 1 := by unfold c; exact sub_le_self _ (by positivity)
  have hc : |c| ≤ 1 := by rwa [abs_of_nonneg cp]
  have unit : c^2+s^2 = 1 := by
    unfold s
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-c^2)]
    ring
  have hs : 1 ≤ b*s^2 := by
    rw [show s^2 = (1-c)*(1+c) by linarith only [unit],← mul_assoc,sc]
    linarith
  have hk : 1 ≤ K := Real.one_le_exp_iff.mpr (by norm_num)
  have cx : Continuous x := continuous_const.mul (p4Q2PZ37AWJ_char_cont.comp
    (continuous_id.mul continuous_const))
  have cf : Continuous f := cx.add continuous_const
  have cz (k) : Continuous (z k) := continuous_const.mul (p4Q2PZ37AWJ_char_cont.comp
    ((continuous_id.mul continuous_const).mul continuous_const))
  have cw : Continuous w := by
    have h : Continuous (Pot v) := continuous_finset_sum _ fun i _ =>
      p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
    exact (continuous_const.mul h).rexp
  have pw (y) : 0 ≤ w y := (Real.exp_pos _).le
  have off : d^2*Part v b ≤ 15*K*b^2*M := by
    obtain ⟨A,B,ha,hb',shift⟩ := p4Q2PZ37BIB_shifts 0 v a d b c s g hb sc unit
    refine p4Q2PZ37BHZ_variance f w A B ha hb' cf cw pw b c d K hc sc hk ?_
    intro y
    obtain ⟨i,r,l,h,_⟩ := shift y
    exact ⟨i,r,l,h⟩
  let Y := fun k => ∫ y, (z k y)^2*w y ∂DH
  have tr (k) : Y k ≤ 3*b*(2*K*M+M+15*K*M) := by
    obtain ⟨A,B,ha,_,shift⟩ := p4Q2PZ37BIB_shifts k v a d b c s g hb sc unit
    refine p4Q2PZ37BIB_transverse f (z k) w cf (cz k) cw pw A ha b c s d K hb hc sc hs hk off ?_
    intro y
    obtain ⟨i,_,l,_,h⟩ := shift y
    exact ⟨i,l,h⟩
  let X := ∫ y, (x y)^2*w y ∂DH
  have iw := cw.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have ix : Integrable (fun y => (x y)^2*w y) DH := ((cx.pow 2).mul cw).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have iz (k) : Integrable (fun y => (z k y)^2*w y) DH :=
    (((cz k).pow 2).mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iff' : Integrable (fun y => (f y)^2*w y) DH := ((cf.pow 2).mul cw).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have axis : X ≤ 2*M+2*(d^2*Part v b) := by
    change X ≤ 2*(∫ y, (f y)^2*w y ∂DH)+2*(d^2*(∫ y, w y ∂DH))
    rw [← mul_assoc 2,← integral_const_mul,← integral_const_mul,
      ← integral_add (iff'.const_mul _) (iw.const_mul _)]
    refine integral_mono ix ((iff'.const_mul _).add (iw.const_mul _)) ?_
    intro y
    change (x y)^2*w y ≤ 2*((x y+d)^2*w y)+2*d^2*w y
    linarith only [mul_nonneg (sq_nonneg (x y+2*d)) (pw y)]
  have basis : a^2*Part v b = X+Y 0+Y 1+Y 2 := by
    have t : Integrable (fun y => (x y)^2*w y+(z 0 y)^2*w y) DH := ix.add (iz 0)
    have t' : Integrable (fun y => (x y)^2*w y+(z 0 y)^2*w y+(z 1 y)^2*w y) DH := t.add (iz 1)
    change a^2*(∫ y, w y ∂DH) = _
    unfold X Y
    rw [← integral_const_mul,← integral_add ix (iz 0),← integral_add t (iz 1),← integral_add t' (iz 2)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    have h := p4Q2PZ37BHA_frame (y*g)
    rw [Fin.sum_univ_three] at h
    unfold x z
    linear_combination (a^2*w y)*h
  have hm : 0 ≤ M := integral_nonneg fun y => mul_nonneg (sq_nonneg _) (pw y)
  refine ⟨off,p4Q2PZ37BIA_frame b K M (Part v b) d X (Y 0) (Y 1) (Y 2) (a^2)
    hb hk hm off axis ?_ basis⟩
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl
  · exact tr 0
  · exact tr 1
  · exact tr 2

theorem p4Q2PZ37BIB_box (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n)
    (b : ℝ) (hb : 0 < b) (large : 4*|LN (32*b)| ≤ L)
    (surface : 36864*b ≤ L*Real.exp (-(6*b)))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (dlr : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (I : Finset ℕ) (many : (L:ℝ)^4 ≤ 256*(I.card : ℝ))
    (τ : ℕ → Cfg → Cfg) (ct : ∀ i, Continuous (τ i))
    (stat : ∀ i ∈ I, MeasurePreserving (τ i) μ μ)
    (D : Finset IE) (E : EO L ≃ ↥D) (hb1 : 1 ≤ b)
    (s t : Finset IP) (ds : Disjoint s t) (inc : Inc D = s ∪ t)
    (F : RimY L ≃ ↥t) (H : (↥s ⊕ StripY L) ≃ FX L)
    (inside : ∀ p ∈ s, ∀ j, IR p j ∈ D)
    (A : Cfg) (d : ℕ → Finset IP) (sep : Set.PairwiseDisjoint (↑I : Set ℕ) d)
    (six : ∀ j ∈ I, (d j).card = 6) (sub : ∀ j ∈ I, d j ⊆ s)
    (ev : ∀ j ∈ I, ∀ U, SumL (τ j U) = SumY (d j) U)
    (matchFace : ∀ x (p : ↥s), WE p.val (Patch D A x) = WQ L (FieldY L D E x) (H (.inl p)))
    (cz : Continuous (fun x => ActX L ∅ (FieldY L D E x)))
    (pos : 0 < ∫ x, Real.exp (-b*ActX L ∅ (FieldY L D E x)) ∂HaarU D) :
    (∫ U, Real.exp (b/2*SumL U) ∂μ) ≤ 4*CN := by
  rw [p4Q2PZ37BHL_dlr b μ dlr]
  refine (p4Q2PZ37BHX_second L n hl b hb large surface μ dlr I many τ ct stat D _
    cz hb1 pos ?_ ?_).1
  · intro B x
    exact p4Q2PZ37BHY_edge L D E s t ds inc F H inside A x (matchFace x) B
  intro J hJ
  have incl : J.biUnion d ⊆ s := by
    intro p hp
    obtain ⟨j,hj,hp'⟩ := Finset.mem_biUnion.mp hp
    exact sub j (hJ hj) hp'
  let h := fun p : IP => if hp : p ∈ s then H (.inl ⟨p,hp⟩) else ((fun _ => 0),0)
  have inj : Set.InjOn h (↑(J.biUnion d) : Set IP) := by
    intro p hp q hq eq
    have e : H (.inl ⟨p,incl hp⟩) = H (.inl ⟨q,incl hq⟩) := by
      simpa only [h,dif_pos (incl hp),dif_pos (incl hq)] using eq
    exact congrArg Subtype.val (Sum.inl.inj (H.injective e))
  refine p4Q2PZ37BHY_localZ L D E b J τ d (fun _ ha _ hb' ne =>
    sep (hJ ha) (hJ hb') ne) (fun j hj => six j (hJ hj)) (fun j hj => ev j (hJ hj))
    (fun p hp => inside p (incl hp)) A h inj ?_
  intro x p hp
  unfold h
  rw [dif_pos (incl hp)]
  exact matchFace x ⟨p,incl hp⟩

theorem p4Q2PZ37BIB_local (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (i j : Ix) (ne : i ≠ j) (X : Cfg → ℝ) (cx : Continuous X)
    (upper : ∀ U p, p ∈ Inc SixZ → b*WE p U ≤ X U)
    (attain : ∀ U, ∃ p ∈ Inc SixZ, b*WE p U = X U)
    (u M : ℝ) (hu : 0 ≤ u) (hb : 0 < b)
    (moment : ∀ p ∈ Inc SixZ, (∫ U, Real.exp (b*WE p U/2) ∂μ) ≤ M)
    (mass : 2/(15*Real.exp 24) ≤ b^2*Mom μ (DD i j))
    (cut : 16384*(36*M) ≤ Real.exp (u/4)*(1/(15*Real.exp 24))) :
    let C := Real.exp (270*u)
    ∃ T : Cfg → Cfg, GoodV SixZ T ∧ Function.Involutive T ∧
      Mom μ (PE (RatioX b SixZ T) T (DD i j)) ≤
        (1-(1-((C-1)/(1+C))^2)*(1/2))*Mom μ (DD i j) := by
  intro C
  obtain ⟨T,good,act,_,_,inv⟩ := p4Q2PZ37BHZ_action
  let V := T (GenS i j)
  refine ⟨V,good _,inv i j,p4Q2PZ37BIA_local b μ hi V (good _) (inv i j) i j (act _)
    X cx u M hu hb (fun U => p4Q2PZ37BIB_amplitude U i j ne b _ hb (upper U)) ?_ mass cut
    (fun U h => p4Q2PZ37BIB_ratio V (good _) i j (act _) b u hb hu U
      (fun p hp => (upper U p hp).trans h))⟩
  let Y := fun p U => Real.exp (b*WE p U/2)
  have it (p) : Integrable (Y p) μ :=
    p4Q2PZ37BHD_int μ _ ((continuous_const.mul (p4Q2PZ37BHI_cont p)).div_const 2).rexp
  calc
    _ ≤ ∫ U, ∑ p ∈ Inc SixZ, Y p U ∂μ := by
      refine integral_mono (p4Q2PZ37BHD_int μ _ (cx.div_const 2).rexp)
        (integrable_finset_sum _ fun p _ => it p) ?_
      intro U
      obtain ⟨p,hp,e⟩ := attain U
      change Real.exp (X U/2) ≤ ∑ q ∈ Inc SixZ, Y q U
      rw [← e]
      exact Finset.single_le_sum (f := fun q => Y q U) (fun _ _ => (Real.exp_pos _).le) hp
    _ ≤ ∑ _p ∈ Inc SixZ, M := by
      rw [integral_finset_sum _ fun p _ => it p]
      exact Finset.sum_le_sum moment
    _ = _ := by rw [Finset.sum_const,p4Q2PZ37BIA_faces.1,nsmul_eq_mul]; norm_num

theorem p4Q2PZ37BIB_floor (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (f : ℕ → Cfg → ℝ) (g : Cfg → ℝ)
    (cf : ∀ j, Continuous (f j)) (cg : Continuous g)
    (spatial : ∀ U V : Cfg, (∀ l : IE, l.2 ≠ 0 → V l = U l) → g V = g U)
    (k : ℕ) (step : ∀ j < k, ∃ (D : Finset IE) (T : Cfg → Cfg),
      GoodV D T ∧ Function.Involutive T ∧ (∀ l ∈ D, l.2 = 0) ∧
      f (j+1) = PE (RatioX b D T) T (f j)) :
    (∫ U, f 0 U*g U ∂μ) = (∫ U, f k U*g U ∂μ) ∧
    (∫ U, f 0 U*g U ∂μ)^2 ≤ Mom μ (f k)*Mom μ g := by
  have h := p4Q2PZ37BHZ_move b μ hi f g cf cg k 0 (by
    intro j hj
    obtain ⟨D,T,ht,inv,time,eq⟩ := step j hj
    refine ⟨D,T,ht,inv,fun U => spatial U (T U) (fun l hl =>
      p4Q2PZ37BHE_out _ _ ht U l (fun h => hl (time l h))),eq,?_⟩
    rw [zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _)
  exact ⟨h.1,by rw [h.1]; exact p4Q2PZ37BGW_cs μ _ _ (cf k) cg⟩

theorem p4Q2PZ37BIB_select (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (f g : Cfg → ℝ)
    (cf : Continuous f) (cg : Continuous g) (A : Finset ℕ) (ne : A.Nonempty)
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (valid : ∀ i ∈ A, GoodV (D i) (T i) ∧ Function.Involutive (T i) ∧ ∀ U, g (T i U) = g U)
    (r : ℝ) :
    let score := fun i => Mom μ (fun U => min 1 (RatioX b (D i) (T i) U)*(f U-f (T i U)))
    (A.card : ℝ)*(4*r*Mom μ f) ≤ ∑ i ∈ A, score i →
    ∃ i ∈ A, (∀ j ∈ A, score j ≤ score i) ∧
      let p := PE (RatioX b (D i) (T i)) (T i) f
      (∫ U, f U*g U ∂μ) = (∫ U, p U*g U ∂μ) ∧ Mom μ p ≤ (1-r)*Mom μ f := by
  intro score avg
  obtain ⟨i,hi',best⟩ := A.exists_max_image score ne
  have h : 4*r*Mom μ f ≤ score i := by
    apply le_of_mul_le_mul_left _ (show 0 < (A.card:ℝ) by exact_mod_cast Finset.card_pos.mpr ne)
    refine avg.trans ((Finset.sum_le_sum best).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
  refine ⟨i,hi',best,?_⟩
  intro p
  obtain ⟨ht,inv,fix⟩ := valid i hi'
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b (D i) (T i) ht.1
  have cp : Continuous p := (cf.add (cr.mul (cf.comp ht.1))).div (continuous_const.add cr)
    (fun U => (add_pos zero_lt_one (pr U)).ne')
  obtain ⟨eq,e⟩ := p4Q2PZ37BHZ_pairing b μ hi _ _ ht inv f p g cf cp cg fix rfl
  have d := h.trans (p4Q2PZ37BIA_contrast μ _ f p _ cr pr ht.1 cf cp rfl)
  exact ⟨eq,by linarith only [e,d]⟩

theorem p4Q2PZ37BIB_kernel (e : IE) (U : Cfg) (b a d : ℝ) (g : G) (hb : 1 ≤ b) :
    a^2 ≤ 194*Real.exp 24*b^2*(∫ V, (a*chi (V e*g)+d)^2 ∂(SK b {e} U)) := by
  obtain ⟨p,j,h⟩ := p4Q2PZ37BGL_chart e
  let v := Six U p j
  have pos : 0 < Part v b := by
    obtain ⟨cp,hd,hz⟩ := p4Q2PZ37BGI_six v
    exact zero_lt_one.trans_le (p4Q2PZ37BGI_normalizer _ 6 b cp hd hz).2.2
  have cf : Continuous (fun V : Cfg => (a*chi (V e*g)+d)^2) :=
    ((continuous_const.mul (p4Q2PZ37AWJ_char_cont.comp
      ((continuous_apply e).mul continuous_const))).add continuous_const).pow 2
  rw [p4Q2PZ37BGL_kernel e p j h U b _ cf,← mul_div_assoc]
  apply (le_div_iff₀ pos).mpr
  simpa only [if_pos rfl] using (p4Q2PZ37BIB_variance v a d b g hb).2

theorem p4Q2PZ37BIB_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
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
          (P.card : ℝ)*((48*m*a n)*Mom (μ n) (f j)) ≤ ∑ h ∈ P, score h)
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        (∑ t ∈ s n, if b n t = l then F n t else 0) = BlockI (μ n) S p u v w ∧
        ∀ z ∈ NodesI S p u v, FluxH S p u v w z = 0) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BIA_spatial β μ hi s i F b a m C A L B hL cap hm hC ha scale localData ?_ far ?_
  · filter_upwards [mix] with n hn
    intro l hl h
    obtain ⟨t,r,k,f,g,sep,rad,dist,cf,cg,eq,start,step⟩ := hn l hl h
    refine ⟨t,r,k,f,g,sep,rad,dist,cf,cg,eq,start,?_⟩
    intro j hj
    obtain ⟨P,D,T,q,hq,best,ht,inv,fix,e,avg⟩ := step j hj
    refine ⟨D q,T q,ht,inv,fix,e,?_⟩
    have hp : 0 < (P.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (show P.Nonempty from ⟨q,hq⟩)
    apply le_of_mul_le_mul_left _ hp
    refine avg.trans ((Finset.sum_le_sum best).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
  · filter_upwards [near] with n hn
    intro l hl h
    obtain ⟨S,p,u,v,w,eq,bal⟩ := hn l hl h
    refine ⟨S,p,u,v,w,?_⟩
    have z : (∑ x ∈ NodesI S p u v, |FluxH S p u v w x|) = 0 :=
      Finset.sum_eq_zero fun x hx => (congrArg abs (bal x hx)).trans abs_zero
    rw [eq,sub_self,abs_zero,z,zero_mul,zero_add]
    exact mul_nonneg (mul_nonneg (scale n).1.le hC) ((scale n).1.trans h).le

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_incidence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_chord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_mid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_single
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_external
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_amplitude
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_turn
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_shifts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_transverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_select
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIB_spatial
