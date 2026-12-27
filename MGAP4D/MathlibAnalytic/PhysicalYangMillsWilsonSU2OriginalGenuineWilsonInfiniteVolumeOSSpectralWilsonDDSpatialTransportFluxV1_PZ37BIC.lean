import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTemporalExternalQuaternionVarianceV1_PZ37BIB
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
local instance bicProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BIC_root (U : Cfg) (k l : Ix) :
    0 ≤ En (Six U Fan Slot k) (Six U Fan Slot l) ∧
    En (Six U Fan Slot k) (Six U Fan Slot l) ≤ 4*SumL U := by
  let z := (U RootE)⁻¹
  have one (i : Ix) : Chord z (Six U Fan Slot i)^2 ≤ 2*SumL U := by
    have h : WE (Fan i) U ≤ SumL U := Finset.single_le_sum (f := fun j => WE (Fan j) U)
      (fun j _ => p4Q2PZ37BHK_nonneg _ _) (Finset.mem_univ i)
    rw [p4Q2PZ37BIB_face U _ (Slot i),congrFun p4Q2PZ37BGO_chart.2.2 i] at h
    unfold z
    rw [p4Q2PZ37BIB_chord,inv_inv]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have t := pow_le_pow_left₀ (Real.sqrt_nonneg _) (p4Q2PZ37BGT_triangle
    (Six U Fan Slot k) (Six U Fan Slot l) z) 2
  rw [p4Q2PZ37BIB_chord] at t
  refine ⟨sub_nonneg.mpr (abs_le.mp (p4Q2PZ37AWJ_char_abs _)).2,?_⟩
  change 1-chi ((Six U Fan Slot k)⁻¹*Six U Fan Slot l) ≤ _
  linarith only [one k,one l,t,sq_nonneg (Chord z (Six U Fan Slot k)-Chord z (Six U Fan Slot l))]

theorem p4Q2PZ37BIC_labels (U V : Cfg) (off : ∀ l, l ∉ SixZ → V l = U l) :
    LabZ V = LabZ U ∧ BaseZ V = BaseZ U := by
  have inj := (p4Q2PZ37BGU_pairs (0,false) (0,true) (by decide)).2.1
  have out (i : Ix) (j : Fin 3) (h : j ≠ 1) : V (Arm (i,j)) = U (Arm (i,j)) := by
    apply off
    intro a
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp a
    exact h (congrArg Prod.snd (inj (show Arm (k,1) = Arm (i,j) from eq))).symm
  exact ⟨funext fun i => congrArg (InvT i.2) (out i 0 (by decide)),
    funext fun i => congrArg (InvT i.2) (out i 2 (by decide))⟩

theorem p4Q2PZ37BIC_affine (U : Cfg) (i j : Ix) (ne : i ≠ j) :
    ∃ (a d : ℝ) (g : G), 16-128*SumL U ≤ d^2 ∧
      ∀ y : G, DD i j (Put U (MidZ i) y) = a*chi (y*g)+d := by
  let S := (Finset.univ.erase i).erase j
  have card : S.card = 4 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  let v := Six U Fan Slot
  let A := LabZ U i
  let B := BaseZ U i
  let t := fun l => A⁻¹*v l*B
  let d := ∑ l ∈ S, (En (v j) (v l)-1)
  obtain ⟨a,g,_,eq⟩ := p4Q2PZ37BHA_fold t S
  refine ⟨a,d,g,?_,?_⟩
  · have h : d ≤ ∑ _l ∈ S, (4*SumL U-1) :=
      Finset.sum_le_sum fun l _ => sub_le_sub (p4Q2PZ37BIC_root U j l).2 le_rfl
    rw [Finset.sum_const,card,nsmul_eq_mul] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,sq_nonneg (d+4)]
  intro y
  let V := Put U (MidZ i) y
  have out (e) (he : e ∉ SixZ) : V e = U e := by
    have h : e ≠ MidZ i := fun eq' => he (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq'.symm⟩)
    exact if_neg h
  obtain ⟨lab,base⟩ := p4Q2PZ37BIC_labels U V out
  have same (l : Ix) (h : l ≠ i) : Six V Fan Slot l = v l := by
    have m : MidZ l ≠ MidZ i := fun e => h (congrArg Prod.fst
      ((p4Q2PZ37BGU_pairs (0,false) (0,true) (by decide)).2.1 e))
    have e : V (MidZ l) = U (MidZ l) := if_neg m
    unfold v
    rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,lab,base]
    exact congrArg (PhiZ (LabZ U l) (BaseZ U l)) e
  have vi : Six V Fan Slot i = A*y⁻¹*B⁻¹ := by
    rw [p4Q2PZ37BHZ_six,lab,base]
    exact congrArg (PhiZ A B) (show V (MidZ i) = y from if_pos rfl)
  have cyc (x z : G) : chi (x*z) = chi (z*x) := by
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (z*x) x).2
  change (∑ l ∈ S, (En (Six V Fan Slot j) (Six V Fan Slot l) -
    En (Six V Fan Slot i) (Six V Fan Slot l))) = _
  rw [← eq y]
  unfold d
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [same j ne.symm,same l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1,vi]
  have ee : chi ((A*y⁻¹*B⁻¹)⁻¹*v l) = chi (y*t l) := by
    rw [show (A*y⁻¹*B⁻¹)⁻¹*v l = B*(y*(A⁻¹*v l)) by group,cyc B]
    unfold t
    simp only [mul_assoc]
  change En (v j) (v l) - (1-chi ((A*y⁻¹*B⁻¹)⁻¹*v l)) = _
  rw [ee]
  ring

theorem p4Q2PZ37BIC_kernel (U : Cfg) (i j : Ix) (ne : i ≠ j) (b : ℝ) (hb : 1 ≤ b) :
    16-128*SumL U ≤ 15*Real.exp 24*b^2*(∫ V, (DD i j V)^2 ∂(SK b {MidZ i} U)) := by
  obtain ⟨a,d,g,bound,eq⟩ := p4Q2PZ37BIC_affine U i j ne
  obtain ⟨p,m,h⟩ := p4Q2PZ37BGL_chart (MidZ i)
  let v := Six U p m
  obtain ⟨cp,hd,hz⟩ := p4Q2PZ37BGI_six v
  have pos : 0 < Part v b := zero_lt_one.trans_le (p4Q2PZ37BGI_normalizer _ 6 b cp hd hz).2.2
  rw [p4Q2PZ37BGL_kernel _ _ _ h U b _ ((p4Q2PZ37BGW_cont i j).2.pow 2),← mul_div_assoc]
  refine bound.trans ((le_div_iff₀ pos).mpr ?_)
  have ce : (fun y : G => (DD i j (Put U (MidZ i) y))^2) =
      (fun y => (a*chi (y*g)+d)^2) := funext fun y => congrArg (fun z : ℝ => z^2) (eq y)
  change d^2 * Part v b ≤ 15*Real.exp 24*b^2*
    (∫ y : G, (fun z : G => (DD i j (Put U (MidZ i) z))^2) y * Wt v b y ∂DH)
  rw [ce]
  exact (p4Q2PZ37BIB_variance v a d b g hb).1

theorem p4Q2PZ37BIC_mass (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ D : Finset IE, SK b D ∘ₘ μ = μ) (i j : Ix) (ne : i ≠ j)
    (M : ℝ) (moment : (∫ U, Real.exp (b*SumL U/2) ∂μ) ≤ M) (large : 32*M ≤ b) :
    2/(15*Real.exp 24) ≤ b^2*Mom μ (DD i j) := by
  have bp : 0 < b := by linarith
  have c : Continuous SumL := continuous_finset_sum _ fun k _ => p4Q2PZ37BHI_cont (Fan k)
  have it : Integrable SumL μ := p4Q2PZ37BHD_int μ _ c
  have av : (∫ U, b*SumL U/2 ∂μ) ≤ M := by
    refine le_trans (integral_mono ((it.const_mul b).div_const 2)
      (p4Q2PZ37BHD_int μ _ ((continuous_const.mul c).div_const 2).rexp) ?_) moment
    intro U
    change b*SumL U/2 ≤ Real.exp (b*SumL U/2)
    linarith only [Real.add_one_le_exp (b*SumL U/2)]
  rw [integral_div,integral_const_mul] at av
  have small : (∫ U, SumL U ∂μ) ≤ 1/16 := by
    apply le_of_mul_le_mul_left _ bp
    linarith only [av,large]
  have h := p4Q2PZ37BBZ_integrate b {MidZ i} μ (fun V => (DD i j V)^2)
    (by rw [hi]; exact p4Q2PZ37BHD_int μ _ ((p4Q2PZ37BGW_cont i j).2.pow 2))
  rw [hi] at h
  let q := fun U => ∫ V, (DD i j V)^2 ∂(SK b {MidZ i} U)
  have iq : Integrable q μ := h.1
  have m : Mom μ (DD i j) = ∫ U, q U ∂μ := h.2
  have z : (∫ U, 16-128*SumL U ∂μ) ≤ ∫ U, 15*Real.exp 24*b^2*q U ∂μ :=
    integral_mono ((integrable_const _).sub (it.const_mul _)) (iq.const_mul _)
      (fun U => p4Q2PZ37BIC_kernel U i j ne b hb)
  rw [integral_sub (integrable_const _) (it.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_const_mul,← m] at z
  apply (div_le_iff₀ (by positivity : 0 < 15*Real.exp 24)).mpr
  linarith only [small,z]

theorem p4Q2PZ37BIC_max (b : ℝ) (S : Finset IP) (ne : S.Nonempty) :
    ∃ X : Cfg → ℝ, Continuous X ∧ (∀ U p, p ∈ S → b*WE p U ≤ X U) ∧
      ∀ U, ∃ p ∈ S, b*WE p U = X U := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty ne)
  | @insert p S _ ih =>
    have cp : Continuous (fun U => b*WE p U) := continuous_const.mul (p4Q2PZ37BHI_cont p)
    by_cases h : S.Nonempty
    · obtain ⟨Y,cy,up,att⟩ := ih h
      refine ⟨fun U => max (b*WE p U) (Y U),cp.max cy,?_,?_⟩
      · intro U q hq
        rcases Finset.mem_insert.mp hq with rfl|hq
        · exact le_max_left _ _
        · exact (up U q hq).trans (le_max_right _ _)
      intro U
      rcases le_total (b*WE p U) (Y U) with e|e
      · obtain ⟨q,hq,eq⟩ := att U
        exact ⟨q,Finset.mem_insert_of_mem hq,eq.trans (max_eq_right e).symm⟩
      exact ⟨p,Finset.mem_insert_self _ _,(max_eq_left e).symm⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨_,cp,by simp,fun U => ⟨p,by simp,rfl⟩⟩

theorem p4Q2PZ37BIC_uniform (M : ℝ) (hm : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : ℝ), 1 ≤ b →
      ∀ (μ : Measure Cfg) [IsProbabilityMeasure μ],
      (∀ D : Finset IE, SK b D ∘ₘ μ = μ) →
      (∫ U, Real.exp (b*SumL U/2) ∂μ) ≤ M →
      (∀ p ∈ Inc SixZ, (∫ U, Real.exp (b*WE p U/2) ∂μ) ≤ M) →
      ∀ i j : Ix, i ≠ j → ∃ T : Cfg → Cfg, GoodV SixZ T ∧ Function.Involutive T ∧
        Mom μ (PE (RatioX b SixZ T) T (DD i j)) ≤ (1-δ)*Mom μ (DD i j) := by
  let u := 64*M+4*(16384*(36*M)*(15*Real.exp 24))
  have hu : 0 ≤ u := by unfold u; positivity
  let C := Real.exp (270*u)
  have hc : 1 ≤ C := Real.one_le_exp_iff.mpr (by positivity)
  have pos : 0 < 1-((C-1)/(1+C))^2 := by
    have a : 0 ≤ (C-1)/(1+C) := div_nonneg (by linarith) (by linarith)
    have d : (C-1)/(1+C) < 1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    nlinarith only [a,d]
  refine ⟨(1-((C-1)/(1+C))^2)*(1/2),by positivity,?_⟩
  intro b hb μ _ hi root moment i j ne
  have bp : 0 < b := by linarith
  by_cases big : 32*M ≤ b
  · have hn : (Inc SixZ).Nonempty := Finset.card_pos.mp (by rw [p4Q2PZ37BIA_faces.1]; decide)
    obtain ⟨X,cx,up,att⟩ := p4Q2PZ37BIC_max b _ hn
    refine p4Q2PZ37BIB_local b μ hi i j ne X cx up att u M hu bp moment
      (p4Q2PZ37BIC_mass b hb μ hi i j ne M root big) ?_
    rw [← mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    have e := Real.add_one_le_exp (u/4)
    unfold u at e
    linarith only [e,hm]
  obtain ⟨T,good,act,_,_,inv⟩ := p4Q2PZ37BHZ_action
  let V := T (GenS i j)
  refine ⟨V,good _,inv i j,p4Q2PZ37BHZ_step b μ hi _ V (good _) (inv i j) _
    (p4Q2PZ37BGW_cont i j).2 (p4Q2PZ37BHZ_odd i j V (act _)) C (1/2) hc ?_⟩
  have bd (U : Cfg) : |Real.log (RatioX b SixZ V U)| ≤ 270*u := by
    refine p4Q2PZ37BIB_ratio V (good _) i j (act _) b u bp hu U ?_
    intro p _
    have e : WE p U ≤ 2 := by
      change 1-chi (IH U p) ≤ 2
      linarith only [(abs_le.mp (p4Q2PZ37AWJ_char_abs (IH U p))).1]
    refine (mul_le_mul_of_nonneg_left e bp.le).trans ?_
    unfold u
    linarith only [not_le.mp big,show 0 ≤ 16384*(36*M)*(15*Real.exp 24) by positivity]
  have zero : TailY (DD i j) (RatioX b SixZ V) (Real.log C) = fun _ => 0 := by
    funext U
    have eq : Real.log C = 270*u := Real.log_exp _
    exact if_neg (not_lt_of_ge ((bd U).trans_eq eq.symm))
  rw [zero,integral_zero]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

theorem p4Q2PZ37BIC_edges (L : ℕ) [NeZero L] :
    ∃ (D : Finset IE) (E : EO L ≃ ↥D),
      (∀ x i, (E (x,i)).val = ((fun d => ((x d).val : ℤ)),i)) ∧
      ∀ l : IE, l ∈ D ↔ ∀ d, 0 ≤ l.1 d ∧ l.1 d < (L : ℤ) := by
  let f := fun e : EO L => (((fun d => ((e.1 d).val : ℤ)) : Site),e.2)
  have inj : Function.Injective f := by
    intro x y h
    have hs := congrArg Prod.snd h
    refine Prod.ext (funext fun d => ?_) hs
    have hd : ((x.1 d).val : ℤ) = ((y.1 d).val : ℤ) := congrFun (congrArg Prod.fst h) d
    have he : (x.1 d).val = (y.1 d).val := by omega
    rw [← ZMod.natCast_zmod_val (x.1 d),he,ZMod.natCast_zmod_val]
  let D := Finset.univ.image f
  let E : EO L ≃ ↥D := Equiv.ofBijective (fun e =>
    (⟨f e,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : ↥D)) (by
      constructor
      · exact fun _ _ h => inj (congrArg Subtype.val h)
      · rintro ⟨l,hl⟩
        obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hl
        exact ⟨e,rfl⟩)
  refine ⟨D,E,fun _ _ => rfl,?_⟩
  intro l
  constructor
  · intro hl
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hl
    intro d
    change 0 ≤ ((e.1 d).val : ℤ) ∧ ((e.1 d).val : ℤ) < L
    exact ⟨by omega,by exact_mod_cast (e.1 d).val_lt⟩
  intro h
  refine Finset.mem_image.mpr ⟨((fun d => ((l.1 d).toNat : ZMod L)),l.2),Finset.mem_univ _,?_⟩
  refine Prod.ext (funext fun d => ?_) rfl
  change ((((l.1 d).toNat : ZMod L).val) : ℤ) = l.1 d
  have hd := h d
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

theorem p4Q2PZ37BIC_interior (L : ℕ) [NeZero L] (D : Finset IE) (E : EO L ≃ ↥D)
    (edge : ∀ x i, (E (x,i)).val = ((fun d => ((x d).val : ℤ)),i))
    (p : IP) (k : PlaneP) (plane : p.2.val = (AxisP k,SideP k))
    (inside : ∀ d, 0 ≤ p.1 d ∧ p.1 d < (L : ℤ))
    (a : p.1 (AxisP k)+1 < (L : ℤ)) (b : p.1 (SideP k)+1 < (L : ℤ)) :
    let q : VO L := fun d => ((p.1 d).toNat : ZMod L)
    (∀ j, IR p j ∈ D) ∧ ∀ A x, WE p (Patch D A x) = WQ L (FieldY L D E x) (q,k) := by
  intro q
  have val (d) : ((q d).val : ℤ) = p.1 d := by
    have h := inside d
    unfold q
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  have base (i) : (E (q,i)).val = (p.1,i) := (edge q i).trans (Prod.ext (funext val) rfl)
  have up (i j : Fin 4) (h : p.1 i+1 < (L : ℤ)) :
      (E (UpO L q i,j)).val = (p.1+Un i,j) := by
    rw [edge]
    refine Prod.ext (funext fun d => ?_) rfl
    change (((q d + if d = i then 1 else 0).val) : ℤ) = p.1 d + Un i d
    by_cases e : d = i
    · subst d
      have t := val i
      have lt : (q i).val+1 < L := by omega
      rw [if_pos rfl,← ZMod.natCast_zmod_val (q i),← Nat.cast_succ,ZMod.val_natCast_of_lt lt]
      simp [integerHypercubicUnit,t]
    · simp [e,integerHypercubicUnit,val]
  have i : p.2.val.1 = AxisP k := congrArg Prod.fst plane
  have j : p.2.val.2 = SideP k := congrArg Prod.snd plane
  have e0 : (E (q,AxisP k)).val = IR p 0 := by
    change _ = (p.1,p.2.val.1)
    rw [i,base]
  have e1 : (E (UpO L q (AxisP k),SideP k)).val = IR p 1 := by
    change _ = (p.1+Un p.2.val.1,p.2.val.2)
    rw [i,j,up _ _ a]
  have e2 : (E (UpO L q (SideP k),AxisP k)).val = IR p 2 := by
    change _ = (p.1+Un p.2.val.2,p.2.val.1)
    rw [i,j,up _ _ b]
  have e3 : (E (q,SideP k)).val = IR p 3 := by
    change _ = (p.1,p.2.val.2)
    rw [j,base]
  constructor
  · intro l
    fin_cases l
    · change IR p 0 ∈ D
      rw [← e0]
      exact (E _).property
    · change IR p 1 ∈ D
      rw [← e1]
      exact (E _).property
    · change IR p 2 ∈ D
      rw [← e2]
      exact (E _).property
    · change IR p 3 ∈ D
      rw [← e3]
      exact (E _).property
  intro A x
  have read (e : EO L) : Patch D A x (E e).val = x (E e) := by
    simp [p4Q2PZ37AYF_patch]
  change 1-chi (Patch D A x (IR p 0)*Patch D A x (IR p 1)*
    (Patch D A x (IR p 2))⁻¹*(Patch D A x (IR p 3))⁻¹) = _
  rw [← e0,← e1,← e2,← e3,read,read,read,read]


theorem p4Q2PZ37BIC_stars (n : ℕ) (hn : 2 ≤ n) [NeZero (2*n)]
    (D : Finset IE) (E : EO (2*n) ≃ ↥D)
    (edge : ∀ x i, (E (x,i)).val = ((fun d => ((x d).val : ℤ)),i))
    (z : StarZ n) (i : Ix) :
    let p := FaceZ n z i
    let q : VO (2*n) := fun d => ((p.1 d).toNat : ZMod (2*n))
    (∀ j, IR p j ∈ D) ∧ ∀ A x, WE p (Patch D A x) =
      WQ (2*n) (FieldY (2*n) D E x) (q,Fin.castLE (by decide : 3 ≤ 6) i.1) := by
  intro p q
  have h (d) : 0 ≤ p.1 d ∧ p.1 d < (2:ℤ)*n-1 := (p4Q2PZ37BHZ_stars n hn).2.2 z i d
  refine p4Q2PZ37BIC_interior (2*n) D E edge p (Fin.castLE (by decide : 3 ≤ 6) i.1) ?_ ?_ ?_ ?_
  · have tab : ∀ l : Ix, (Fan l).2.val =
        (AxisP (Fin.castLE (by decide : 3 ≤ 6) l.1),SideP (Fin.castLE (by decide : 3 ≤ 6) l.1)) :=
      by decide +kernel
    exact tab i
  · intro d
    specialize h d
    omega
  · have e := h (AxisP (Fin.castLE (by decide : 3 ≤ 6) i.1))
    omega
  · have e := h (SideP (Fin.castLE (by decide : 3 ≤ 6) i.1))
    omega

theorem p4Q2PZ37BIC_translate (n : ℕ) (z : StarZ n) (U : Cfg) :
    let V := fun l : IE => U (CenterZ n z+l.1,l.2)
    ∀ i : Ix, WE (Fan i) V = WE (FaceZ n z i) U := by
  intro V i
  have e (j : Fin 4) : V (IR (Fan i) j) = U (IR (FaceZ n z i) j) := by
    fin_cases j
    · rfl
    · change U (CenterZ n z+((Fan i).1+Un 0),i.1.succ) =
        U ((CenterZ n z+(Fan i).1)+Un 0,i.1.succ)
      rw [add_assoc]
    · change U (CenterZ n z+((Fan i).1+Un i.1.succ),0) =
        U ((CenterZ n z+(Fan i).1)+Un i.1.succ,0)
      rw [add_assoc]
    · rfl
  change 1-chi (V (IR (Fan i) 0)*V (IR (Fan i) 1)*(V (IR (Fan i) 2))⁻¹*(V (IR (Fan i) 3))⁻¹) = _
  rw [e,e,e,e]
  rfl

theorem p4Q2PZ37BIC_flip (T : Cfg → Cfg) (ht : GoodV SixZ T)
    (act : ∀ U i, Six (T U) Fan Slot i =
      Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (U V : Cfg) (dif : ∀ l, l ≠ MidZ (0,true) → V l = U l) :
    ∀ l, l ≠ MidZ (0,false) → T V l = T U l := by
  let ρ := PermZ (GenS (0,false) (0,true))
  have off (l) (hl : l ∉ SixZ) : V l = U l :=
    dif l (fun h => hl (Finset.mem_image.mpr ⟨(0,true),Finset.mem_univ _,h.symm⟩))
  have out (l) (hl : l ∉ SixZ) : T V l = T U l :=
    ((p4Q2PZ37BHE_out _ _ ht V l hl).trans (off l hl)).trans
      (p4Q2PZ37BHE_out _ _ ht U l hl).symm
  obtain ⟨a,b⟩ := p4Q2PZ37BIC_labels U V off
  obtain ⟨c,d⟩ := p4Q2PZ37BIC_labels (T U) (T V) out
  intro l hl
  by_cases m : l ∈ SixZ
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    have h : MidZ (ρ i) ≠ MidZ (0,true) := by
      have tab : ∀ j : Ix, MidZ j ≠ MidZ (0,false) → MidZ (ρ j) ≠ MidZ (0,true) :=
        by decide +kernel
      exact tab i hl
    have same : Six V Fan Slot (ρ i) = Six U Fan Slot (ρ i) := by
      rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,a,b]
      exact congrArg (PhiZ (LabZ U (ρ i)) (BaseZ U (ρ i))) (dif _ h)
    have e := (act V i).trans (same.trans (act U i).symm)
    rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,c,d] at e
    change LabZ (T U) i*(T V (MidZ i))⁻¹*(BaseZ (T U) i)⁻¹ =
      LabZ (T U) i*(T U (MidZ i))⁻¹*(BaseZ (T U) i)⁻¹ at e
    exact inv_injective (mul_left_cancel (mul_right_cancel e))
  exact out l m

theorem p4Q2PZ37BIC_escape (T : Cfg → Cfg) (ht : GoodV SixZ T)
    (act : ∀ U i, Six (T U) Fan Slot i =
      Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (f : Cfg → ℝ)
    (inv : ∀ (z : Site) (U : Cfg), f (fun l => T U (l.1-z,l.2)) = f (fun l => U (l.1-z,l.2)))
    (x : Site) (U V : Cfg) (dif : ∀ l, l ≠ (x,0) → V l = U l) :
    ∀ n : ℕ, ∃ (y : Site) (A B : Cfg), x 1 + (n : ℤ) ≤ y 1 ∧
      f A = f U ∧ f B = f V ∧ ∀ l, l ≠ (y,0) → B l = A l := by
  intro n
  induction n with
  | zero => exact ⟨x,U,V,by simp,rfl,rfl,dif⟩
  | succ n ih =>
    obtain ⟨y,A,B,hy,ha,hb,h⟩ := ih
    let z := y+Un 1
    let read := fun (W : Cfg) (l : IE) => W (l.1+z,l.2)
    let step := fun (W : Cfg) (l : IE) => T (read W) (l.1-z,l.2)
    have e (W) : f (step W) = f W := by
      refine (inv z (read W)).trans (congrArg f ?_)
      funext l
      change W (l.1-z+z,l.2) = W l
      rw [sub_add_cancel]
    have back : ∀ l, l ≠ MidZ (0,true) → read B l = read A l := by
      rintro ⟨w,i⟩ hn
      apply h
      intro eq
      have q : w+z = y := congrArg Prod.fst eq
      have r : i = 0 := congrArg Prod.snd eq
      apply hn
      change (w,i) = (-Un 1,0)
      refine Prod.ext ?_ r
      change w = -Un 1
      unfold z at q
      exact (eq_sub_of_add_eq q).trans (by abel)
    refine ⟨z+Un 1,step A,step B,?_,(e A).trans ha,(e B).trans hb,?_⟩
    · change x 1 + ((n+1 : ℕ) : ℤ) ≤ (y+Un 1+Un 1) 1
      have u : Un 1 1 = 1 := by simp [integerHypercubicUnit]
      simp only [Pi.add_apply,u,Nat.cast_succ]
      omega
    intro l hn
    refine p4Q2PZ37BIC_flip T ht act (read A) (read B) back (l.1-z,l.2) ?_
    intro eq
    have q : l.1-z = Un 1 := congrArg Prod.fst eq
    have r : l.2 = 0 := congrArg Prod.snd eq
    exact hn (Prod.ext ((sub_eq_iff_eq_add.mp q).trans (add_comm _ _)) r)

theorem p4Q2PZ37BIC_classify (T : Cfg → Cfg) (ht : GoodV SixZ T)
    (act : ∀ U i, Six (T U) Fan Slot i =
      Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (f : Cfg → ℝ) (cf : Continuous f) :
    (∀ (z : Site) (U : Cfg), f (fun l => T U (l.1-z,l.2)) = f (fun l => U (l.1-z,l.2))) ↔
      ∀ U V : Cfg, (∀ l : IE, l.2 ≠ 0 → V l = U l) → f V = f U := by
  constructor
  · intro inv
    have one (x : Site) (U V : Cfg) (h : ∀ l, l ≠ (x,0) → V l = U l) : f V = f U := by
      choose y A B hy ha hb hd using p4Q2PZ37BIC_escape T ht act f inv x U V h
      obtain ⟨W,φ,mono,lim⟩ := CompactSpace.tendsto_subseq A
      have lim' : Tendsto (B ∘ φ) atTop (𝓝 W) := by
        apply tendsto_pi_nhds.mpr
        intro l
        refine (tendsto_pi_nhds.mp lim l).congr' ?_
        filter_upwards [eventually_ge_atTop ((l.1 1-x 1).toNat+1)] with n hn
        have ne : l ≠ (y (φ n),0) := by
          intro eq
          have a : l.1 1 = y (φ n) 1 := congrFun (congrArg Prod.fst eq) 1
          have b := hy (φ n)
          have c := mono.id_le n
          have hlt : (l.1 1 - x 1).toNat < n := hn
          have hlt' : (l.1 1 - x 1).toNat < φ n := lt_of_lt_of_le hlt c
          have hh : ((l.1 1 - x 1).toNat : ℤ) < (φ n : ℤ) := by exact_mod_cast hlt'
          have hne := lt_of_le_of_lt (Int.self_le_toNat (l.1 1 - x 1)) hh
          rw [a] at hne
          exact (not_lt_of_ge (le_sub_iff_add_le.mpr (by rw [add_comm]; exact b))) hne
        exact (hd (φ n) l ne).symm
      have a : Tendsto (fun _ : ℕ => f U) atTop (𝓝 (f W)) := by
        exact (cf.continuousAt.tendsto.comp lim).congr (fun n => ha (φ n))
      have b : Tendsto (fun _ : ℕ => f V) atTop (𝓝 (f W)) := by
        exact (cf.continuousAt.tendsto.comp lim').congr (fun n => hb (φ n))
      exact (tendsto_nhds_unique tendsto_const_nhds b).trans
        (tendsto_nhds_unique tendsto_const_nhds a).symm
    intro U V spatial
    let W := fun (D : Finset IE) (l : IE) => if l ∈ D then V l else U l
    have eq (D : Finset IE) : f (W D) = f U := by
      induction D using Finset.induction_on with
      | empty => simp [W]
      | @insert l D _ ih =>
        have h (e : IE) (ne : e ≠ l) : W (insert l D) e = W D e := by simp [W,ne]
        by_cases time : l.2 = 0
        · exact (one l.1 (W D) (W (insert l D)) (fun e he =>
            h e (fun v => he (v.trans (Prod.ext rfl time))))).trans ih
        · have w : W (insert l D) = W D := by
            funext e
            by_cases v : e = l
            · subst e
              simp [W,spatial l time]
            exact h e v
          rw [w,ih]
    have lim : Tendsto W atTop (𝓝 V) := by
      apply tendsto_pi_nhds.mpr
      intro l
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({l} : Finset IE)] with D hD
      exact (if_pos (show l ∈ D from hD (Finset.mem_singleton_self _))).symm
    exact tendsto_nhds_unique (cf.continuousAt.tendsto.comp lim)
      (tendsto_const_nhds.congr (fun D => (eq D).symm))
  intro spatial z U
  apply spatial
  intro l hl
  apply p4Q2PZ37BHE_out _ _ ht U
  intro mem
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp mem
  have t : ∀ j : Ix, (MidZ j).2 = 0 := by decide +kernel
  exact hl ((congrArg Prod.snd e).symm.trans (t i))

theorem p4Q2PZ37BIC_L2 (μ : Measure Cfg)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (fix : ∀ i (g : lpMeas ℝ ℝ m.val 2 μ), P i g.val = g.val) :
    (∀ f : Lp ℝ 2 μ, (∀ i, P i f = f) ↔ (condExpL2 ℝ ℝ m.property f).val = f) ↔
      ∀ f : Lp ℝ 2 μ, (∀ i, P i f = f) → condExpL2 ℝ ℝ m.property f = 0 → f = 0 := by
  letI : Fact (m.val ≤ (inferInstance : MeasurableSpace Cfg)) := ⟨m.property⟩
  constructor
  · intro h f a b
    have e := (h f).mp a
    rw [b] at e
    exact e.symm
  intro h f
  constructor
  · intro a
    let g := condExpL2 ℝ ℝ m.property f
    have e : condExpL2 ℝ ℝ m.property g.val = g :=
      Submodule.orthogonalProjection_mem_subspace_eq_self g
    have z := h (f-g.val) (fun i => by rw [map_sub,a i,fix i g]) (by
      rw [map_sub,e]
      exact sub_self g)
    exact (sub_eq_zero.mp z).symm
  intro eq i
  exact (congrArg (P i) eq.symm).trans ((fix i (condExpL2 ℝ ℝ m.property f)).trans eq)

theorem p4Q2PZ37BIC_regenerate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (f g : Cfg → ℝ) (cg : Continuous g)
    (r : ℝ) (k : ℕ) (W : ℕ → (Cfg → ℝ) → Prop) (start : W 0 f)
    (cont : ∀ j h, W j h → Continuous h)
    (gen : ∀ j < k, ∀ h, W j h →
      ∃ (A : Finset ℕ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
        let score := fun i => Mom μ (fun U => min 1 (RatioX b (D i) (T i) U)*(h U-h (T i U)))
        A.Nonempty ∧ (∀ i ∈ A, GoodV (D i) (T i) ∧ Function.Involutive (T i) ∧
          ∀ U, g (T i U) = g U) ∧
        (A.card : ℝ)*(4*r*Mom μ h) ≤ ∑ i ∈ A, score i ∧
        ∀ i ∈ A, (∀ l ∈ A, score l ≤ score i) →
          W (j+1) (PE (RatioX b (D i) (T i)) (T i) h)) :
    ∃ h, W k h ∧ (∫ U, f U*g U ∂μ) = (∫ U, h U*g U ∂μ) ∧
      Mom μ h ≤ Real.exp (-r*k)*Mom μ f := by
  induction k with
  | zero => exact ⟨f,start,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨h,wh,eq,bd⟩ := ih (fun l hl => gen l (Nat.lt_succ_of_lt hl))
    obtain ⟨A,D,T,ne,valid,avg,next⟩ := gen j (Nat.lt_succ_self _) h wh
    obtain ⟨i,hmem,best,stay,loss⟩ := p4Q2PZ37BIB_select b μ hi h g (cont j h wh) cg
      A ne D T valid r avg
    refine ⟨_,next i hmem best,eq.trans stay,loss.trans ?_⟩
    have nn : 0 ≤ Mom μ h := integral_nonneg fun _ => sq_nonneg _
    rw [Nat.cast_succ,mul_add,mul_one,add_comm (-r * (j:ℝ)),Real.exp_add,mul_assoc]
    exact mul_le_mul (by linarith only [Real.add_one_le_exp (-r)]) bd nn (Real.exp_pos _).le

theorem p4Q2PZ37BIC_DD (U : Cfg) (i j : Ix) : |DD i j U| ≤ 16*SumL U := by
  by_cases ne : i = j
  · subst j
    have h : 0 ≤ SumL U := Finset.sum_nonneg fun _ _ => p4Q2PZ37BHK_nonneg _ _
    change |∑ l ∈ (Finset.univ.erase i).erase i, (En (Six U Fan Slot i) (Six U Fan Slot l) -
      En (Six U Fan Slot i) (Six U Fan Slot l))| ≤ _
    simp only [sub_self,Finset.sum_const_zero,abs_zero]
    exact mul_nonneg (by norm_num) h
  let S := (Finset.univ.erase i).erase j
  have card : S.card = 4 := by
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm ne,Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  change |∑ l ∈ S, (En (Six U Fan Slot j) (Six U Fan Slot l) -
    En (Six U Fan Slot i) (Six U Fan Slot l))| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _l ∈ S, 4*SumL U) ?_ ?_)
  · refine Finset.sum_le_sum fun l _ => ?_
    have a := p4Q2PZ37BIC_root U j l
    have b := p4Q2PZ37BIC_root U i l
    exact abs_le.mpr ⟨by linarith only [a,b],by linarith only [a,b]⟩
  · rw [Finset.sum_const,card,nsmul_eq_mul]
    norm_num only [Nat.cast_ofNat]
    linarith only

theorem p4Q2PZ37BIC_cost (b : ℝ) (hb : 0 < b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (p : IP) (i j : Ix) (M : ℝ)
    (root : (∫ U, Real.exp (b*SumL U/2) ∂μ) ≤ M)
    (face : (∫ U, Real.exp (b*WE p U/2) ∂μ) ≤ M) :
    |PhiE μ i j (WE p)| ≤ 256*M/b^2 := by
  have c : Continuous SumL := continuous_finset_sum _ fun k _ => p4Q2PZ37BHI_cont (Fan k)
  have cp := p4Q2PZ37BHI_cont p
  have cw := cp.mul (p4Q2PZ37BGW_cont i j).2
  let A := fun U => Real.exp (b*SumL U/2)
  let B := fun U => Real.exp (b*WE p U/2)
  have ia : Integrable A μ := p4Q2PZ37BHD_int μ _ ((continuous_const.mul c).div_const 2).rexp
  have ib : Integrable B μ := p4Q2PZ37BHD_int μ _ ((continuous_const.mul cp).div_const 2).rexp
  have it : Integrable (fun U => |WE p U*DD i j U|) μ := p4Q2PZ37BHD_int μ _ cw.abs
  have z (x : ℝ) (hx : 0 ≤ x) : (b*x)^2 ≤ 16*Real.exp (b*x/2) := by
    have t := pow_le_pow_left₀ (by positivity : 0 ≤ b*x/4)
      (show b*x/4 ≤ Real.exp (b*x/4) by linarith only [Real.add_one_le_exp (b*x/4)]) 2
    rw [sq (Real.exp _),← Real.exp_add,show b*x/4+b*x/4=b*x/2 by ring] at t
    linarith only [t]
  have bd : (∫ U, |WE p U*DD i j U| * b^2 ∂μ) ≤ ∫ U, 128*(A U+B U) ∂μ := by
    refine integral_mono (it.mul_const _) ((ia.add ib).const_mul _) ?_
    intro U
    change |WE p U*DD i j U| * b^2 ≤ 128*(A U+B U)
    have n := p4Q2PZ37BHK_nonneg p U
    have s : 0 ≤ SumL U := Finset.sum_nonneg fun _ _ => p4Q2PZ37BHK_nonneg _ _
    rw [abs_mul,abs_of_nonneg n]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BIC_DD U i j) n) (sq_nonneg b)).trans ?_
    unfold A B
    linarith only [z _ n,z _ s,sq_nonneg (b*WE p U-b*SumL U)]
  rw [integral_mul_const,integral_const_mul,integral_add ia ib] at bd
  apply (le_div_iff₀ (by positivity)).mpr
  change |∫ U, WE p U*DD i j U ∂μ| * b^2 ≤ _
  refine (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (sq_nonneg b)).trans ?_
  change (∫ U, A U ∂μ) ≤ M at root
  change (∫ U, B U ∂μ) ≤ M at face
  linarith only [root,face,bd]

theorem p4Q2PZ37BIC_flux (b : ℝ) (hb : 0 < b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ) (M : ℝ)
    (root : (∫ U, Real.exp (b*SumL U/2) ∂μ) ≤ M)
    (face : ∀ z ∈ NodesI S p i j, (∫ U, Real.exp (b*WE z.1 U/2) ∂μ) ≤ M) :
    |BlockI μ S p i j w| ≤ (∑ z ∈ NodesI S p i j, |FluxH S p i j w z|)*(256*M/b^2) := by
  rw [(p4Q2PZ37BHI_block μ S p i j w (0,false)).2,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (p4Q2PZ37BIC_cost b hb μ z.1 z.2 (0,false) M root
    (face z hz)) (abs_nonneg _)

theorem p4Q2PZ37BIC_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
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
    (M : ℝ)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        (∫ U, Real.exp (β n*SumL U/2) ∂(μ n)) ≤ M ∧
        (∀ z ∈ NodesI S p u v, (∫ U, Real.exp (β n*WE z.1 U/2) ∂(μ n)) ≤ M) ∧
        |(∑ t ∈ s n, if b n t = l then F n t else 0) - BlockI (μ n) S p u v w| +
          (∑ z ∈ NodesI S p u v, |FluxH S p u v w z|)*(256*M/(β n)^2) ≤
            a n*C*DecayX l (i n) m (a n)) :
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
  · filter_upwards [near,localData] with n hn hd
    intro l hl h
    obtain ⟨S,p,u,v,w,root,face,loss⟩ := hn l hl h
    let Y := ∑ t ∈ s n, if b n t = l then F n t else 0
    let X := BlockI (μ n) S p u v w
    have hx := p4Q2PZ37BIC_flux (β n) (by linarith only [hd.1]) (μ n) S p u v w M root face
    have bound : |Y| ≤ a n*C*DecayX l (i n) m (a n) :=
      (congrArg abs (sub_add_cancel Y X).symm).trans_le
        ((abs_add_le _ _).trans ((add_le_add le_rfl hx).trans loss))
    refine ⟨∅,p,u,v,w,?_⟩
    have zero : BlockI (μ n) ∅ p u v w = 0 := Finset.sum_empty
    have nodes : NodesI ∅ p u v = ∅ := by simp
    change |Y-BlockI (μ n) ∅ p u v w| + (∑ z ∈ NodesI ∅ p u v, |FluxH ∅ p u v w z|)*CI (β n) ≤ _
    simp only [zero,nodes,Finset.sum_empty,zero_mul,add_zero,sub_zero]
    exact bound

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_labels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_affine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_max
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_edges
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_interior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_stars
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_translate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_escape
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_classify
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_L2
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_regenerate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_DD
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIC_spatial
