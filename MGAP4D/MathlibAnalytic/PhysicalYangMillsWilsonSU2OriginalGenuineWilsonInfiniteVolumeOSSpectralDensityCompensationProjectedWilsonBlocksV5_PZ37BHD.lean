import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralBoxIncidenceLocalWilsonExchangeV5_PZ37BHC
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
local instance bhdProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHD_int (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f : Cfg → ℝ) (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem p4Q2PZ37BHD_first (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) :
    (∫ U, RatioX β D T U ∂μ) = 1 := by
  have h := p4Q2PZ37BGX_change β μ hi D T ht.1 ht.2 (1 : Obs)
  change (∫ U, (1 : ℝ) * RatioX β D T U ∂μ) = ∫ _U : Cfg, (1 : ℝ) ∂μ at h
  simpa only [one_mul,integral_const,probReal_univ,one_smul] using h

theorem p4Q2PZ37BHD_second (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (B : ℝ) (drop : ∀ U, -(β*JumpB D T U) ≤ B) :
    Mom μ (fun U => 1 - RatioX β D T U) = Mom μ (RatioX β D T) - 1 ∧
    1 ≤ Mom μ (RatioX β D T) ∧ Mom μ (RatioX β D T) ≤ Real.exp B := by
  let r := RatioX β D T
  obtain ⟨hr,hp⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  have ir := p4Q2PZ37BHD_int μ r hr
  have iq := p4Q2PZ37BHD_int μ (fun U => r U ^ 2) (hr.pow 2)
  have one : (∫ U, r U ∂μ) = 1 := p4Q2PZ37BHD_first β μ hi D T ht
  have eq : Mom μ (fun U => 1-r U) = Mom μ r - 1 := by
    calc
      _ = ∫ U, ((r U)^2 - 2*r U) + 1 ∂μ := integral_congr_ae
        (Filter.Eventually.of_forall fun U => by ring)
      _ = _ := by
        have ix : Integrable (fun U => (r U)^2 - 2*r U) μ := iq.sub (ir.const_mul 2)
        rw [integral_add ix (integrable_const (1 : ℝ)),
          integral_sub iq (ir.const_mul 2),integral_const_mul,one,integral_const,
          probReal_univ,one_smul]
        ring
  refine ⟨eq,sub_nonneg.mp (eq ▸ (show 0 ≤ Mom μ (fun U => 1-r U) from
    integral_nonneg fun _ => sq_nonneg _)),?_⟩
  calc
    _ ≤ ∫ U, Real.exp B * r U ∂μ := by
      refine integral_mono iq (ir.const_mul _) fun U => ?_
      have h : r U ≤ Real.exp B := by
        unfold r
        rw [p4Q2PZ37BGY_ratio]
        exact Real.exp_le_exp.mpr (drop U)
      rw [sq]
      exact mul_le_mul_of_nonneg_right h (hp U).le
    _ = _ := by rw [integral_const_mul,one,mul_one]

theorem p4Q2PZ37BHD_endpoint (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (B : ℝ) (drop : ∀ U, -(β*JumpB D T U) ≤ B)
    (f : Obs) (L : ℝ) (bd : ∀ U, |f U| ≤ L) :
    Mom μ (fun U => f (T U) * (1 - RatioX β D T U)) ≤ L^2*(Real.exp B-1) := by
  let g := fun U => 1 - RatioX β D T U
  have cg : Continuous g := continuous_const.sub (p4Q2PZ37BGX_ratio β D T ht.1).1
  obtain ⟨eq,_,up⟩ := p4Q2PZ37BHD_second β μ hi D T ht B drop
  calc
    _ ≤ ∫ U, L^2 * (g U)^2 ∂μ := by
      refine integral_mono (p4Q2PZ37BHD_int μ _ (((f.continuous.comp ht.1).mul cg).pow 2))
        ((p4Q2PZ37BHD_int μ _ (cg.pow 2)).const_mul _) fun U => ?_
      change (f (T U) * g U)^2 ≤ _
      rw [mul_pow]
      have h := pow_le_pow_left₀ (abs_nonneg _) (bd (T U)) 2
      rw [sq_abs] at h
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul]
      have h : Mom μ (fun U => 1 - RatioX β D T U) ≤ Real.exp B - 1 := by
        rw [eq]
        linarith only [up]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem p4Q2PZ37BHD_Z (β : ℝ) (D : Finset IE) :
    Continuous (ZD β D) ∧ (∀ U, 0 < ZD β D U) ∧
    ∀ (T : Cfg → Cfg) U, ZD β D (T U) * RatioX β D T U = ZD β D U := by
  have cs : Continuous (SumY (Inc D)) := continuous_finset_sum _ (fun p _ =>
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p)))
  refine ⟨(continuous_const.mul (cs.sub continuous_const)).rexp,fun _ => Real.exp_pos _,?_⟩
  intro T U
  change Real.exp (β*(SumY (Inc D) (T U) - 2*((Inc D).card : ℝ))) * RatioX β D T U =
    Real.exp (β*(SumY (Inc D) U - 2*((Inc D).card : ℝ)))
  rw [p4Q2PZ37BGY_ratio,← Real.exp_add]
  congr 1
  ring

theorem p4Q2PZ37BHD_mass (β : ℝ) (hb : 0 ≤ β) (D : Finset IE)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] :
    0 < Mom μ (ZD β D) ∧ ∀ U, ZD β D U ≤ 1 := by
  let K := 2*((Inc D).card : ℝ)
  have bd (U : Cfg) : 0 ≤ SumY (Inc D) U ∧ SumY (Inc D) U ≤ K := by
    refine ⟨Finset.sum_nonneg fun p _ =>
      sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _)),?_⟩
    calc
      _ ≤ ∑ _p ∈ Inc D, (2 : ℝ) := Finset.sum_le_sum fun p _ => by
        linarith [(abs_le.mp (p4Q2PZ37AWJ_char_abs (IH U p))).1]
      _ = K := by rw [Finset.sum_const,nsmul_eq_mul]; exact mul_comm _ _
  constructor
  · have h := integral_mono (μ := μ) (integrable_const (Real.exp (β*(-K)) ^ 2))
      (p4Q2PZ37BHD_int μ _ ((p4Q2PZ37BHD_Z β D).1.pow 2))
      (fun U => pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [(bd U).1] : -K ≤ SumY (Inc D) U - K) hb)) 2)
    rw [integral_const,probReal_univ,one_smul] at h
    exact lt_of_lt_of_le (by positivity) h
  · intro U
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb (sub_nonpos.mpr (bd U).2))

theorem p4Q2PZ37BHD_cancel (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix)
    (T : Cfg → Cfg) (ht : GoodV (DomV i k) T) (anti : ∀ U, DD i k (T U) = -DD i k U)
    (h : Obs) (inv : ∀ U, h (T U) = h U) :
    (∫ U, (h U * ZD β (DomV i k) U) * DD i k U ∂μ) = 0 := by
  let D := DomV i k
  let w : Obs := ⟨fun U => h U * ZD β D U,h.continuous.mul (p4Q2PZ37BHD_Z β D).1⟩
  have e := (p4Q2PZ37BGY_tilt β μ hi i k T ht anti w).1
  have f (U : Cfg) : w U - w (T U) * RatioX β D T U = 0 := by
    change h U * ZD β D U - (h (T U) * ZD β D (T U)) * RatioX β D T U = 0
    rw [inv,mul_assoc,(p4Q2PZ37BHD_Z β D).2.2,sub_self]
  change 2 * (∫ U, w U * DD i k U ∂μ) =
    ∫ U, (w U - w (T U)*RatioX β D T U) * DD i k U ∂μ at e
  simp_rw [f,zero_mul,integral_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

theorem p4Q2PZ37BHD_quad (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f z : Cfg → ℝ) (hf : Continuous f) (hz : Continuous z) (c : ℝ) :
    Mom μ (fun U => f U - c*z U) =
      Mom μ f - 2*c*(∫ U, f U * z U ∂μ) + c^2*Mom μ z := by
  have a := p4Q2PZ37BHD_int μ (fun U => f U ^ 2) (hf.pow 2)
  have b := (p4Q2PZ37BHD_int μ (fun U => f U*z U) (hf.mul hz)).const_mul (2*c)
  have d := (p4Q2PZ37BHD_int μ (fun U => z U ^ 2) (hz.pow 2)).const_mul (c^2)
  calc
    _ = ∫ U, (f U^2 - 2*c*(f U*z U)) + c^2*z U^2 ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
    _ = _ := by
      have ix : Integrable (fun U => f U^2 - 2*c*(f U*z U)) μ := a.sub b
      rw [integral_add ix d,integral_sub a b,integral_const_mul,integral_const_mul]

theorem p4Q2PZ37BHD_projection (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f z : Cfg → ℝ) (hf : Continuous f) (hz : Continuous z) (hp : 0 < Mom μ z) (c : ℝ) :
    Mom μ (fun U => f U - c*z U) =
      Mom μ (ErrD μ f z) + (c-FitD μ f z)^2 * Mom μ z := by
  change Mom μ (fun U => f U - c*z U) =
    Mom μ (fun U => f U - FitD μ f z * z U) + (c-FitD μ f z)^2 * Mom μ z
  rw [p4Q2PZ37BHD_quad μ f z hf hz c,p4Q2PZ37BHD_quad μ f z hf hz (FitD μ f z)]
  have e : FitD μ f z * Mom μ z = ∫ U, f U*z U ∂μ := div_mul_cancel₀ _ hp.ne'
  linear_combination (2*c-2*FitD μ f z)*e

theorem p4Q2PZ37BHD_best (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f z : Cfg → ℝ) (hf : Continuous f) (hz : Continuous z) (hp : 0 < Mom μ z) (c : ℝ) :
    Mom μ (ErrD μ f z) ≤ Mom μ (fun U => f U - c*z U) ∧
    (Mom μ (fun U => f U - c*z U) = Mom μ (ErrD μ f z) ↔ c = FitD μ f z) := by
  rw [p4Q2PZ37BHD_projection μ f z hf hz hp c]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hp.le),?_⟩
  rw [add_eq_left,mul_eq_zero]
  simp [hp.ne',sub_eq_zero]

theorem p4Q2PZ37BHD_residual (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix) (w : Obs) :
    (∫ U, w U * DD i k U ∂μ) =
      (∫ U, ErrD μ w (ZD β (DomV i k)) U * DD i k U ∂μ) ∧
    |∫ U, w U * DD i k U ∂μ| ≤ PriceD β μ i k w := by
  let z := ZD β (DomV i k)
  let c := FitD μ w z
  have cz := (p4Q2PZ37BHD_Z β (DomV i k)).1
  have cd : Continuous (DD i k) := (p4Q2PZ37BGW_cont i k).2
  obtain ⟨T,ht,anti⟩ := p4Q2PZ37BGY_exchange i k
  have zero : (∫ U, (c*z U)*DD i k U ∂μ) = 0 :=
    p4Q2PZ37BHD_cancel β μ hi i k T ht anti ⟨fun _ => c,continuous_const⟩ (fun _ => rfl)
  have e : (∫ U, w U * DD i k U ∂μ) = ∫ U, ErrD μ w z U * DD i k U ∂μ := by
    have a := p4Q2PZ37BHD_int μ (fun U => w U*DD i k U) (w.continuous.mul cd)
    have b := p4Q2PZ37BHD_int μ (fun U => (c*z U)*DD i k U)
      ((continuous_const.mul cz).mul cd)
    change _ = ∫ U, (w U - c*z U)*DD i k U ∂μ
    simp_rw [show ∀ U, (w U - c*z U)*DD i k U = w U*DD i k U - (c*z U)*DD i k U from fun _ => sub_mul _ _ _]
    rw [integral_sub a b,zero,sub_zero]
  refine ⟨e,?_⟩
  rw [e]
  have h := p4Q2PZ37BGW_cs μ (ErrD μ w z) (DD i k)
    (w.continuous.sub (continuous_const.mul cz)) cd
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt h)

theorem p4Q2PZ37BHD_compare (β : ℝ) (hb : 0 ≤ β) (μ : Measure Cfg)
    [IsProbabilityMeasure μ] (i k : Ix) (w : Obs) (c L : ℝ) (hl : 0 ≤ L)
    (small : ∀ U, |w U - c*ZD β (DomV i k) U| ≤ L) :
    PriceD β μ i k w ≤ 12*L := by
  let z := ZD β (DomV i k)
  have cz := (p4Q2PZ37BHD_Z β (DomV i k)).1
  have hp := (p4Q2PZ37BHD_mass β hb (DomV i k) μ).1
  have v := (p4Q2PZ37BHD_best μ w z w.continuous cz hp c).1.trans
    (p4Q2PZ37BGX_moment μ _ (w.continuous.sub (continuous_const.mul cz)) L small)
  have h := mul_le_mul v (p4Q2PZ37BGX_Q μ i k)
    (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  exact (Real.sqrt_le_sqrt h).trans_eq (by
    rw [show L^2 * (12 : ℝ)^2 = (12*L)^2 by ring,Real.sqrt_sq (by positivity)])

theorem p4Q2PZ37BHD_block (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (s : Finset GridX) (F : GridX → ℝ) (b : GridX → GridX) (l : GridX)
    (c : GridX → ℕ) (inj : Function.Injective c) (p : ℕ → KeysX) (w : ℕ → Obs) :
    |∑ k ∈ s, if b k = l then F k else 0| ≤ BillD β μ s F b l c p w := by
  have rep (k : GridX) (_hk : k ∈ FiberB s b l) :
      F k = TermB μ p w (c k) + RestD μ F c p w k := by ring
  rw [p4Q2PZ37BHB_block μ s b l c inj p w F _ rep,p4Q2PZ37BGX_pairs]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  exact (p4Q2PZ37BHD_residual β μ hi q.1 q.2 (GroupX (IndexB s b l c) p w q)).2

theorem p4Q2PZ37BHD_budget (β : ℝ) (hb : 0 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset GridX) (F : GridX → ℝ) (b : GridX → GridX) (l : GridX)
    (c : GridX → ℕ) (p : ℕ → KeysX) (w : ℕ → Obs)
    (a C u : ℝ) (ha : 0 < a) (hu : 0 ≤ u)
    (L : KeysX → ℝ) (H E S : ℝ) (hH : 0 ≤ H) (hL : ∀ q, 0 ≤ L q)
    (cap : 12*(∑ q, L q) + H ≤ C)
    (cnt : ((FiberB s b l).card : ℝ) ≤ Real.exp S) (gap : S - Real.log a ≤ E)
    (small : ∀ k ∈ FiberB s b l, |RestD μ F c p w k| ≤ Real.exp (-E)*(H*u))
    (fit : ∀ q : KeysX, ∃ d : ℝ, ∀ U,
      |(GroupX (IndexB s b l c) p w q) U - d*ZD β (DomV q.1 q.2) U| ≤ a*L q*u) :
    BillD β μ s F b l c p w ≤ a*C*u := by
  have rem := p4Q2PZ37BGF_entropy (FiberB s b l) (RestD μ F c p w) a E S H u ha hH hu cnt gap small
  have price (q : KeysX) : PriceD β μ q.1 q.2 (GroupX (IndexB s b l c) p w q) ≤
      12*(a*L q*u) := by
    obtain ⟨d,hd⟩ := fit q
    have hq := hL q
    exact p4Q2PZ37BHD_compare β hb μ q.1 q.2 _ d _ (by positivity) hd
  refine (add_le_add (Finset.sum_le_sum (fun q _ => price q)) rem).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum]
  exact le_trans (le_of_eq (by ring : 12*(a*(∑ q, L q)*u)+a*H*u =
    a*(12*(∑ q, L q)+H)*u)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cap ha.le) hu)

theorem p4Q2PZ37BHD_row (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX)
    (c : GridX → ℕ) (inj : Function.Injective c) (p : ℕ → KeysX) (w : ℕ → Obs)
    (a m C A : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (haA : a ≤ A) (hm : 0 < m)
    (budget : ∀ l ∈ s, BillD β μ s F b l c p w ≤ a*C*DecayX l i m a ∨
      |∑ k ∈ s, if b k = l then F k else 0| ≤ a*C*DecayX l i m a) :
    RowX s i F b a m ≤ a*C*(A+2/(m/2))^3 := by
  refine p4Q2PZ37BGC_row s a A (m/2) ha haA (by positivity) i _ (a*C) (mul_nonneg ha.le hC) ?_
  intro l hl
  have h : |∑ k ∈ s, if b k = l then F k else 0| ≤ a*C*DecayX l i m a :=
    (budget l hl).elim (fun q => (p4Q2PZ37BHD_block β μ hi s F b l c inj p w).trans q) id
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^3 * Real.exp ((m/2*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))).trans_eq ?_
  let d := (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)
  have eq : Real.exp ((m/2*a)*d) * Real.exp (-(m*a)*d) = Real.exp (-(m/2*a)*d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← eq]
  ring



theorem p4Q2PZ37BHD_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n) (hb : ∀ n, 0 ≤ β n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (c : GridX → ℕ) (inj : Function.Injective c) (p : ℕ → ℕ → KeysX) (w : ℕ → ℕ → Obs)
    (a : ℕ → ℝ) (m C A : ℝ) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (mix : ∀ n, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      |F n l| ≤ C * Real.exp (-((2*m)*a n)*DistX l (i n)))
    (far : ∀ n, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ n, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (L : KeysX → ℝ) (H E S : ℝ), 0 ≤ H ∧ (∀ q, 0 ≤ L q) ∧
        12*(∑ q, L q) + H ≤ C ∧ ((FiberB (s n) (b n) l).card : ℝ) ≤ Real.exp S ∧
        S - Real.log (a n) ≤ E ∧
        (∀ k ∈ FiberB (s n) (b n) l, |RestD (μ n) (F n) c (p n) (w n) k| ≤
          Real.exp (-E)*(H*DecayX l (i n) m (a n))) ∧
        ∀ q : KeysX, ∃ d : ℝ, ∀ U,
          |(GroupX (IndexB (s n) (b n) l c) (p n) (w n) q) U -
            d*ZD (β n) (DomV q.1 q.2) U| ≤ a n*L q*DecayX l (i n) m (a n)) :
    (∀ n, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
    Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have bd (n : ℕ) : RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3 := by
    refine p4Q2PZ37BHD_row (β n) (μ n) (hi n) (s n) (i n) (F n) (b n) c inj (p n) (w n)
      (a n) m C A (scale n).1 hC (scale n).2 hm ?_
    intro l hl
    rcases le_or_gt (DecayX l (i n) m (a n)) (a n) with h|h
    · right
      rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((far n l hl h l hl).2 rfl)]
        exact p4Q2PZ37BGF_tail _ C m (a n) _ hC (mix n l hl h) h
      · intro k hk ne
        exact if_neg (fun e => ne ((far n l hl h k hk).1 e))
    · left
      obtain ⟨L,H,E,S,hH,hL,cap,cnt,gap,small,fit⟩ := near n l hl h
      exact p4Q2PZ37BHD_budget (β n) (hb n) (μ n) (s n) (F n) (b n) l c (p n) (w n)
        (a n) C _ (scale n).1 (Real.exp_pos _).le L H E S hH hL cap cnt gap small fit
  have pos (n : ℕ) : 0 ≤ RowX (s n) (i n) (F n) (b n) (a n) m := by
    have h := (scale n).1
    apply Finset.sum_nonneg
    intro l _
    positivity
  have lim : Tendsto (fun n => a n*C*(A+2/(m/2))^3) atTop (𝓝 0) := by
    simpa using (ha.mul_const C).mul_const ((A+2/(m/2))^3)
  exact ⟨bd,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim pos bd⟩

theorem p4Q2PZ37BHD_obstruction (s : Finset GridX) (i : GridX) (a m K : ℝ)
    (ha : 0 < a) (hm : 0 ≤ m) (size : 1 ≤ (s.card : ℝ)*a^3) (small : K*a < 1) :
    K*a < RowX s i (fun _ => 1) id a m := by
  refine small.trans_le (size.trans ?_)
  rw [show (s.card : ℝ)*a^3 = ∑ _l ∈ s, a^3 by rw [Finset.sum_const,nsmul_eq_mul]]
  refine Finset.sum_le_sum fun l hl => ?_
  rw [Finset.sum_eq_single_of_mem l hl]
  · rw [if_pos (show id l = l from rfl),abs_one,mul_one]
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by positivity))
  · intro k _ ne
    exact if_neg ne

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_int
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_first
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_Z
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_quad
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_best
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHD_obstruction
