import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTranslatedHaarDescentWilsonCodingV1_PZ37BIY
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
set_option maxHeartbeats 12000000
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
local instance bizProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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


local notation "PlanesD" => PeriodicHypercubicAxisPair
local notation "InD" => (fun (L : ℕ) (x : Site) => Set.range x ⊆ Set.Ico (0 : ℤ) (L : ℤ))
local notation "CoreD" => (fun (L : ℕ) (p : IP) =>
  InD L (Prod.fst p) ∧ Prod.fst p (Prod.fst (Subtype.val (Prod.snd p)))+1 < (L : ℤ) ∧
  Prod.fst p (Prod.snd (Subtype.val (Prod.snd p)))+1 < (L : ℤ))
local notation "MoveD" => (fun (z : Site) (U : Cfg) (l : IE) => U (z+Prod.fst l,Prod.snd l))


local notation "HideE" => (fun (U : Cfg) (l : IE) => ite (Prod.snd l = 0) (1 : G) (U l))
local notation "ProjE" => (fun (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) => PE (RatioX b D T) T)


local notation "OuterV" => (((-Un 1 - Un 1 : Site), (0 : Fin 4)) : IE)
local notation "MarkedV" => (fun (c : Bool) (l : IE) => l = OuterV ∨ l = MidZ (0,c))
local notation "TestV" => (fun (c : Bool) (g : G) (l : IE) => ite (MarkedV c l) g (1 : G))
local notation "ChangeV" => (fun (c : Bool) (p : IP) =>
  decide (MarkedV c (IR p 0)) ≠ decide (MarkedV c (IR p 2)))
local notation "SwitchV" => (GenS (0,false) (0,true))

local notation "Zv" => (fun g : G => Subtype.val g 0 0)
local notation "Wv" => (fun g : G => Subtype.val g 0 1)
local notation "Lv" => (fun (x y : ℂ) (t : ℝ) => x*(Real.cos t : ℂ)+y*(Real.sin t : ℂ))
local notation "Mv" => (fun (i j : ℕ) (g : G) =>
  (Zv g * star (Zv g))^i * (Wv g * star (Wv g))^j)
local notation "RateBIV" => (fun (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) (V : Cfg) =>
  RatioX b D T V/(1+RatioX b D T V))

local notation "LeftY" => (fun (e : IE) (g : G) (U : Cfg) (l : IE) =>
  ite (l = e) (g * U l) (U l))

local notation "ShiftBiz" => (fun (a : Site) (e : IE) => ((Prod.fst e + a, Prod.snd e) : IE))
local notation "ZoneZ" => (fun a : Site => Finset.image (ShiftBiz a) SixZ)
local notation "JumpZ" => (fun (z : Site) (A : Cfg → Cfg) (U : Cfg) (l : IE) =>
  A (fun e : IE => U (ShiftBiz z e)) (Prod.fst l-z,Prod.snd l))
local notation "NextBiz" => (fun p : Site => p+Un 1+Un 1)

local notation "WordBiz" => (fun (b : ℝ) (μ : Measure Cfg) (x : Cfg → ℝ) (R : Cfg → Cfg) =>
  Continuous R ∧ Measure.QuasiMeasurePreserving R μ μ ∧ (∀ᵐ U ∂μ, x (R U) = x U) ∧
  ∃ D : Finset IE, (Set.univ : Set (Finset IE)) ⊆ setOf (fun H => D ⊆ H →
    (Set.univ : Set (Cfg → ℝ)) ⊆ setOf (fun f => Measurable f →
    (∫ U, f (R U) * RatioX b H R U ∂μ) = ∫ U, f U ∂μ)))

theorem p4Q2PZ37BIZ_comp (b : ℝ) (μ : Measure Cfg) (x : Cfg → ℝ)
    (R S : Cfg → Cfg) (r : WordBiz b μ x R) (s : WordBiz b μ x S) :
    WordBiz b μ x (R ∘ S) := by
  obtain ⟨cr,mr,fr,D,dr⟩ := r
  obtain ⟨cs,ms,fs,E,ds⟩ := s
  refine ⟨cr.comp cs,mr.comp ms,?_,D ∪ E,?_⟩
  · filter_upwards [ms.ae fr,fs] with U a h
    exact a.trans h
  intro H _ sub f _ mf
  have u := @dr H (Set.mem_univ H) (Finset.subset_union_left.trans sub) f (Set.mem_univ f) mf
  have v := @ds H (Set.mem_univ H) (Finset.subset_union_right.trans sub)
    (fun U => f (R U)*RatioX b H R U)
    (Set.mem_univ _) ((mf.comp cr.measurable).mul (p4Q2PZ37BGX_ratio b H R cr).1.measurable)
  refine Eq.trans (integral_congr_ae ?_) (v.trans u)
  refine Eventually.of_forall fun U => ?_
  have nz : IW b H (S U) ≠ 0 := (Real.exp_pos _).ne'
  change f (R (S U)) * (IW b H (R (S U))/IW b H U) =
    f (R (S U)) * (IW b H (R (S U))/IW b H (S U)) * (IW b H (S U)/IW b H U)
  have nz' : IW b H U ≠ 0 := (Real.exp_pos _).ne'
  field_simp

theorem p4Q2PZ37BIZ_step (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (A : Cfg → Cfg) (ha : GoodV SixZ A) (ia : Function.Involutive A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (x : Lp ℝ 2 μ) (fix : ∀ z : Site, ∀ᵐ U ∂μ, x (JumpZ z A U) = x U) (z : Site) :
    WordBiz b μ (⇑x) (JumpZ z A) ∧ Function.Involutive (JumpZ z A) ∧
      GoodV (ZoneZ z) (JumpZ z A) := by
  have chart : GoodV SixZ A ∧ (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) :=
    ⟨ha,act⟩
  have h := p4Q2PZ37BIJ_translate SixZ z A chart.1 ia
  simp only [neg_neg,← sub_eq_add_neg] at h
  have ht : GoodV (ZoneZ z) (JumpZ z A) := h.1
  have it : Function.Involutive (JumpZ z A) := h.2.1
  refine ⟨⟨ht.1,⟨ht.1.measurable,?_⟩,fix z,ZoneZ z,?_⟩,it,ht⟩
  · rw [p4Q2PZ37BHE_map b μ hi _ _ ht it]
    exact withDensity_absolutelyContinuous _ _
  intro H _ sub f _ mf
  refine Eq.trans (integral_congr_ae ?_) (p4Q2PZ37BHE_change b μ hi _ _ ht it f mf)
  exact Eventually.of_forall fun U => congrArg (fun t => f (JumpZ z A U)*t)
    (p4Q2PZ37BHT_ratio b _ H sub _ ht U)

theorem p4Q2PZ37BIZ_box (p : Site) (l : IE) (hl : l ∈ ZoneZ (p+Un 1)) :
    l.2 = 0 ∧ l.1 1 ≤ NextBiz p 1 ∧ (l ≠ (p,0) → p 1 < l.1 1) := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  have tab : ∀ j : Ix, (MidZ j).2 = 0 ∧ (MidZ j).1 1 ≤ 1 ∧
      (MidZ j = (-Un 1,0) ∨ 0 ≤ (MidZ j).1 1) := by decide +kernel
  obtain ⟨a,h,t⟩ := tab i
  have u : Un 1 1 = 1 := by simp [integerHypercubicUnit]
  refine ⟨a,?_,?_⟩
  · change ((MidZ i).1+(p+Un 1)) 1 ≤ (p+Un 1+Un 1) 1
    simp only [Pi.add_apply,u] at h ⊢
    omega
  intro ne
  rcases t with eq|pos
  · exfalso
    apply ne
    change ((MidZ i).1+(p+Un 1),(MidZ i).2) = _
    rw [eq]
    exact Prod.ext (by change -Un 1+(p+Un 1) = p; abel) rfl
  change p 1 < ((MidZ i).1+(p+Un 1)) 1
  simp only [Pi.add_apply,u] at pos ⊢
  omega

theorem p4Q2PZ37BIZ_forward (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (p : Site) (U V : Cfg) (dif : ∀ l, l ≠ (p,0) → V l = U l) :
    ∀ l, l ≠ (NextBiz p,0) → JumpZ (p+Un 1) A V l = JumpZ (p+Un 1) A U l := by
  let z := p+Un 1
  let read := fun (W : Cfg) (l : IE) => W (l.1+z,l.2)
  have back : ∀ l, l ≠ MidZ (0,true) → read V l = read U l := by
    rintro ⟨w,j⟩ hn
    apply dif
    intro ee
    have q : w+z = p := congrArg Prod.fst ee
    have r : j = 0 := congrArg Prod.snd ee
    apply hn
    change (w,j) = (-Un 1,0)
    exact Prod.ext (by change w = -Un 1; unfold z at q; exact (eq_sub_of_add_eq q).trans (by abel)) r
  intro l hn
  refine p4Q2PZ37BIC_flip A ha act (read U) (read V) back (l.1-z,l.2) ?_
  intro ee
  have q : l.1-z = Un 1 := congrArg Prod.fst ee
  have r : l.2 = 0 := congrArg Prod.snd ee
  exact hn (Prod.ext ((sub_eq_iff_eq_add.mp q).trans (add_comm _ _)) r)

theorem p4Q2PZ37BIZ_back (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (p : Site) (U V : Cfg) (same : ∀ l : IE, l.2 ≠ 0 → V l = U l)
    (front : ∀ l : IE, l.1 1 ≤ NextBiz p 1 → l ≠ (NextBiz p,0) → V l = U l) :
    ∀ l ∈ ZoneZ (p+Un 1), l ≠ (p,0) → JumpZ (p+Un 1) A V l = JumpZ (p+Un 1) A U l := by
  let z := p+Un 1
  let read := fun (W : Cfg) (l : IE) => W (l.1+z,l.2)
  have aux (l : IE) (hl : l.2 ≠ 0) : read V l = read U l := same _ hl
  have t : ∀ j : Ix, (MidZ j).2 = 0 ∧ (Arm (j,0)).2 ≠ 0 ∧ (Arm (j,2)).2 ≠ 0 :=
    by decide +kernel
  have aux' (l : IE) (hl : l.2 ≠ 0) : A (read V) l = A (read U) l := by
    have o : l ∉ SixZ := by
      intro mem
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
      exact hl ((congrArg Prod.snd eq).symm.trans (t i).1)
    rw [p4Q2PZ37BHE_out _ _ ha _ _ o,p4Q2PZ37BHE_out _ _ ha _ _ o,aux l hl]
  have lab (C D : Cfg) (h : ∀ l : IE, l.2 ≠ 0 → D l = C l) :
      LabZ D = LabZ C ∧ BaseZ D = BaseZ C :=
    ⟨funext fun i => congrArg (InvT i.2) (h _ (t i).2.1),
      funext fun i => congrArg (InvT i.2) (h _ (t i).2.2)⟩
  obtain ⟨a,b⟩ := lab _ _ aux
  obtain ⟨c,d⟩ := lab _ _ aux'
  intro l hl hn
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  let j := PermZ SwitchV i
  have h : MidZ j ≠ (Un 1,0) := by
    have tab : ∀ k : Ix, MidZ (PermZ SwitchV k) = (Un 1,0) → MidZ k = (-Un 1,0) :=
      by decide +kernel
    intro eq
    apply hn
    change ((MidZ i).1+z,(MidZ i).2) = _
    rw [tab i eq]
    exact Prod.ext (by change -Un 1+(p+Un 1) = p; abel) rfl
  have mem : ShiftBiz z (MidZ j) ∈ ZoneZ z :=
    Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
  have val : read V (MidZ j) = read U (MidZ j) := by
    refine front _ (p4Q2PZ37BIZ_box p _ mem).2.1 ?_
    intro eq
    have e : (MidZ j).1+z = z+Un 1 := congrArg Prod.fst eq
    exact h (Prod.ext (add_right_cancel (e.trans (add_comm _ _))) (t j).1)
  have s : Six (read V) Fan Slot j = Six (read U) Fan Slot j := by
    rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,a,b]
    exact congrArg (PhiZ (LabZ (read U) j) (BaseZ (read U) j)) val
  have eq := (act (read V) i).trans (s.trans (act (read U) i).symm)
  rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,c,d] at eq
  change LabZ (A (read U)) i*(A (read V) (MidZ i))⁻¹*(BaseZ (A (read U)) i)⁻¹ =
    LabZ (A (read U)) i*(A (read U) (MidZ i))⁻¹*(BaseZ (A (read U)) i)⁻¹ at eq
  change A (read V) ((MidZ i).1+z-z,(MidZ i).2) = A (read U) ((MidZ i).1+z-z,(MidZ i).2)
  rw [add_sub_cancel_right]
  exact inv_injective (mul_left_cancel (mul_right_cancel eq))

theorem p4Q2PZ37BIZ_all (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (p : Site) (U V : Cfg) (same : ∀ l : IE, l.2 ≠ 0 → V l = U l)
    (front : ∀ l : IE, l.1 1 ≤ NextBiz p 1 → V l = U l) :
    ∀ l ∈ ZoneZ (p+Un 1), JumpZ (p+Un 1) A V l = JumpZ (p+Un 1) A U l := by
  let z := p+Un 1
  let read := fun (W : Cfg) (l : IE) => W (l.1+z,l.2)
  have aux (l : IE) (hl : l.2 ≠ 0) : read V l = read U l := same _ hl
  have t : ∀ j : Ix, (MidZ j).2 = 0 ∧ (Arm (j,0)).2 ≠ 0 ∧ (Arm (j,2)).2 ≠ 0 :=
    by decide +kernel
  have aux' (l : IE) (hl : l.2 ≠ 0) : A (read V) l = A (read U) l := by
    have o : l ∉ SixZ := by
      intro mem
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
      exact hl ((congrArg Prod.snd eq).symm.trans (t i).1)
    rw [p4Q2PZ37BHE_out _ _ ha _ _ o,p4Q2PZ37BHE_out _ _ ha _ _ o,aux l hl]
  have lab (C D : Cfg) (h : ∀ l : IE, l.2 ≠ 0 → D l = C l) :
      LabZ D = LabZ C ∧ BaseZ D = BaseZ C :=
    ⟨funext fun i => congrArg (InvT i.2) (h _ (t i).2.1),
      funext fun i => congrArg (InvT i.2) (h _ (t i).2.2)⟩
  obtain ⟨a,b⟩ := lab _ _ aux
  obtain ⟨c,d⟩ := lab _ _ aux'
  intro l hl
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  let j := PermZ SwitchV i
  have mem : ShiftBiz z (MidZ j) ∈ ZoneZ z :=
    Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
  have val : read V (MidZ j) = read U (MidZ j) :=
    front _ (p4Q2PZ37BIZ_box p _ mem).2.1
  have s : Six (read V) Fan Slot j = Six (read U) Fan Slot j := by
    rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,a,b]
    exact congrArg (PhiZ (LabZ (read U) j) (BaseZ (read U) j)) val
  have eq := (act (read V) i).trans (s.trans (act (read U) i).symm)
  rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,c,d] at eq
  change LabZ (A (read U)) i*(A (read V) (MidZ i))⁻¹*(BaseZ (A (read U)) i)⁻¹ =
    LabZ (A (read U)) i*(A (read U) (MidZ i))⁻¹*(BaseZ (A (read U)) i)⁻¹ at eq
  change A (read V) ((MidZ i).1+z-z,(MidZ i).2) = A (read U) ((MidZ i).1+z-z,(MidZ i).2)
  rw [add_sub_cancel_right]
  exact inv_injective (mul_left_cancel (mul_right_cancel eq))

theorem p4Q2PZ37BIZ_route (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (A : Cfg → Cfg) (ha : GoodV SixZ A) (ia : Function.Involutive A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (x : Lp ℝ 2 μ) (fix : ∀ z : Site, ∀ᵐ U ∂μ, x (JumpZ z A U) = x U) (n : ℕ) (p : Site) :
    ∃ (y : Site) (R : Cfg → Cfg) (B : Finset IE), p 1+(n:ℤ) < y 1 ∧
      WordBiz b μ (⇑x) R ∧ Function.Involutive R ∧ B.card ≤ 6 ∧
      (∀ l ∈ B, l.2 = 0 ∧ p 1 < l.1 1) ∧
      (∀ U l, l ≠ (p,0) → l ∉ B → R U l = U l) ∧
      ∀ U V : Cfg, (∀ l, l ≠ (p,0) → V l = U l) → ∀ l, l ≠ (y,0) → R V l = R U l := by
  induction n generalizing p with
  | zero =>
    let E := JumpZ (p+Un 1) A
    obtain ⟨h,i,g⟩ := p4Q2PZ37BIZ_step b μ hi A ha ia act x fix (p+Un 1)
    refine ⟨NextBiz p,E,(ZoneZ (p+Un 1)).erase (p,0),?_,h,i,?_,?_,?_,
      p4Q2PZ37BIZ_forward A ha act p⟩
    · have u : Un 1 1 = 1 := by simp [integerHypercubicUnit]
      simp only [Pi.add_apply,u,Nat.cast_zero]
      omega
    · exact (Finset.card_le_card (Finset.erase_subset _ _)).trans
        (Finset.card_image_le.trans (show (SixZ).card ≤ 6 by decide +kernel))
    · intro l hl
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hl
      have u := p4Q2PZ37BIZ_box p l mem
      exact ⟨u.1,u.2.2 ne⟩
    intro U l ne out
    exact p4Q2PZ37BHE_out _ _ g U l (fun h => out (Finset.mem_erase.mpr ⟨ne,h⟩))
  | succ n ih =>
    let q := NextBiz p
    let E := JumpZ (p+Un 1) A
    obtain ⟨y,R,B,hy,r,i,c,t,off,mv⟩ := ih q
    obtain ⟨h,j,g⟩ := p4Q2PZ37BIZ_step b μ hi A ha ia act x fix (p+Un 1)
    have u : Un 1 1 = 1 := by simp [integerHypercubicUnit]
    have qp : q 1 = p 1+2 := by simp only [q,Pi.add_apply,u]; omega
    have far : (y,0) ∉ ZoneZ (p+Un 1) := by
      intro m
      have e : y 1 ≤ q 1 := (p4Q2PZ37BIZ_box p _ m).2.1
      omega
    refine ⟨y,E ∘ R ∘ E,B,?_,p4Q2PZ37BIZ_comp b μ _ E _ h
      (p4Q2PZ37BIZ_comp b μ _ R E r h),?_,c,?_,?_,?_⟩
    · omega
    · intro U
      change E (R (E (E (R (E U))))) = U
      have je : ∀ V, E (E V) = V := j
      rw [je,i _,je]
    · intro l hl
      obtain ⟨time,lt⟩ := t l hl
      exact ⟨time,by omega⟩
    · intro U l ne out
      change E (R (E U)) l = U l
      by_cases mem : l ∈ ZoneZ (p+Un 1)
      · refine Eq.trans (p4Q2PZ37BIZ_back A ha act p (E U) (R (E U)) ?_ ?_ l mem ne)
          (congrFun (j U) l)
        · intro k hk
          exact off _ _ (fun e => hk (congrArg Prod.snd e)) (fun a => hk (t k a).1)
        intro k le nk
        exact off _ _ nk (fun a => (not_lt.mpr le) (t k a).2)
      have nq : l ≠ (q,0) := by
        intro e
        apply mem
        rw [e]
        refine Finset.mem_image.mpr ⟨MidZ (0,false),Finset.mem_image.mpr
          ⟨(0,false),Finset.mem_univ _,rfl⟩,?_⟩
        exact Prod.ext (add_comm (Un 1) (p+Un 1)) rfl
      exact (p4Q2PZ37BHE_out _ _ g _ _ mem).trans
        ((off _ _ nq out).trans (p4Q2PZ37BHE_out _ _ g _ _ mem))
    intro U V dif l hl
    have eq := mv (E U) (E V) (p4Q2PZ37BIZ_forward A ha act p U V dif)
    by_cases mem : l ∈ ZoneZ (p+Un 1)
    · have same : ∀ k : IE, k.2 ≠ 0 → R (E V) k = R (E U) k :=
        fun k hk => eq k (fun e => hk (congrArg Prod.snd e))
      have full : ∀ k : IE, k.1 1 ≤ q 1 → R (E V) k = R (E U) k := by
        intro k le
        apply eq
        intro e
        rw [e] at le
        change y 1 ≤ q 1 at le
        omega
      exact p4Q2PZ37BIZ_all A ha act p _ _ same full l mem
    exact (p4Q2PZ37BHE_out _ _ g _ _ mem).trans ((eq l hl).trans
      (p4Q2PZ37BHE_out _ _ g _ _ mem).symm)

theorem p4Q2PZ37BIZ_cost (b : ℝ) (D H : Finset IE) (sub : D ⊆ H)
    (T : Cfg → Cfg) (off : ∀ U l, l ∉ D → T U l = U l) (U : Cfg) :
    RatioX b H T U ≤ Real.exp (48*D.card*|b|) := by
  have inc : Inc D ⊆ Inc H := by
    intro p hp
    obtain ⟨l,hl,j,e⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
    exact (p4Q2PZ37AYE_incident_mem _ _).mpr ⟨l,sub hl,j,e⟩
  have bulk : Act (Inc H \ Inc D) (T U) = Act (Inc H \ Inc D) U := by
    unfold p4Q2PZ37AYE_action
    apply Finset.sum_congr rfl
    intro p hp
    have h (j) : T U (IR p j) = U (IR p j) := by
      apply off
      intro he
      exact (Finset.mem_sdiff.mp hp).2 ((p4Q2PZ37AYE_incident_mem _ _).mpr ⟨_,he,j,rfl⟩)
    simp only [p4Q2PZ37AYE_holonomy,h]
  have split (V : Cfg) : Act (Inc H) V = Act (Inc H \ Inc D) V + Act (Inc D) V := by
    unfold p4Q2PZ37AYE_action
    exact (Finset.sum_sdiff inc).symm
  have cnt : (Inc D).card ≤ D.card * 24 := by
    unfold p4Q2PZ37AYE_incident
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _e ∈ D, 24 := by
        apply Finset.sum_le_sum
        intro e _
        exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          (show (Finset.univ : Finset (PlanesD × Fin 4)).card ≤ 24 by decide +kernel))
      _ = _ := by simp
  have he (x : G) : specialUnitaryWilsonPlaquetteEnergy 2 x = 1 - chi x := by
    rw [(p4Q2PZ37BCO_character x 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  have bd (V : Cfg) : 0 ≤ Act (Inc D) V ∧ Act (Inc D) V ≤ 48*D.card := by
    unfold p4Q2PZ37AYE_action
    simp only [he]
    constructor
    · exact Finset.sum_nonneg fun p _ => sub_nonneg.mpr (abs_le.mp (p4Q2PZ37AWJ_char_abs _)).2
    calc
      _ ≤ ∑ _p ∈ Inc D, (2:ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        linarith only [(abs_le.mp (p4Q2PZ37AWJ_char_abs (IH V p))).1]
      _ ≤ _ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        have h : ((Inc D).card : ℝ) ≤ D.card * (24:ℝ) := by exact_mod_cast cnt
        linarith
  change IW b H (T U)/IW b H U ≤ _
  unfold p4Q2PZ37AYF_weight
  rw [← Real.exp_sub,Real.exp_le_exp,← mul_sub,split,split U,bulk,add_sub_add_left_eq_sub]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_neg,mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [bd U,bd (T U)],
    by linarith [bd U,bd (T U)]⟩) (abs_nonneg _)

theorem p4Q2PZ37BIZ_error (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (x : Lp ℝ 2 μ) (R : Cfg → Cfg) (w : WordBiz b μ (⇑x) R)
    (inv : Function.Involutive R) (S : Finset IE) (small : S.card ≤ 7)
    (off : ∀ U l, l ∉ S → R U l = U l) (f g : Obs) (eq : ∀ U, g U = f (R U)) :
    dist x (I2[μ] g)^2 ≤ Real.exp (336*|b|)*dist x (I2[μ] f)^2 := by
  obtain ⟨c,_,fix,D,h⟩ := w
  let H := S ∪ D
  have iden (u : Obs) : dist x (I2[μ] u)^2 = ∫ U, (x U-u U)^2 ∂μ := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub x (I2[μ] u),
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) u] with U a d
    change (x-I2[μ] u) U = x U - (I2[μ] u) U at a
    change (x-I2[μ] u) U * (x-I2[μ] u) U = _
    rw [a,d,sq]
  let F := fun U => (x U-f U)^2
  have mf : Measurable F := ((Lp.stronglyMeasurable x).measurable.sub f.continuous.measurable).pow_const _
  have fi : Integrable F μ := by
    refine (Lp.memLp (x-I2[μ] f)).integrable_sq.congr ?_
    filter_upwards [Lp.coeFn_sub x (I2[μ] f),
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) f] with U a d
    change (x-I2[μ] f) U = x U - (I2[μ] f) U at a
    change ((x-I2[μ] f) U)^2 = (x U-f U)^2
    rw [a,d]
  rw [iden,iden]
  calc
    _ = ∫ U, F (R U) ∂μ := by
      apply integral_congr_ae
      filter_upwards [fix] with U e
      dsimp only [F]
      rw [eq,e]
    _ = ∫ U, F U * RatioX b H R U ∂μ := by
      refine (@h H (Set.mem_univ H) Finset.subset_union_right (F ∘ R) (Set.mem_univ _) (mf.comp c.measurable)).symm.trans ?_
      exact integral_congr_ae (Eventually.of_forall fun U => by simp only [Function.comp_apply,inv U])
    _ ≤ ∫ U, Real.exp (336*|b|) * F U ∂μ := by
      refine integral_mono_of_nonneg ?_ (fi.const_mul _) ?_
      · exact Eventually.of_forall fun U => mul_nonneg (sq_nonneg _)
          (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      refine Eventually.of_forall fun U => ?_
      change F U * RatioX b H R U ≤ Real.exp (336*|b|)*F U
      rw [mul_comm (F U)]
      refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ F U from sq_nonneg _)
      apply (p4Q2PZ37BIZ_cost b S H Finset.subset_union_left R off U).trans
      apply Real.exp_le_exp.mpr
      have n : (S.card : ℝ) ≤ 7 := by exact_mod_cast small
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

theorem p4Q2PZ37BIZ_rotate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (A : Cfg → Cfg) (ha : GoodV SixZ A) (ia : Function.Involutive A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (x : Lp ℝ 2 μ) (fix : ∀ z : Site, ∀ᵐ U ∂μ, x (JumpZ z A U) = x U) (p : Site) (g : G) :
    ∀ᵐ U ∂μ, x (LeftY (p,0) g U) = x U := by
  let L := LeftY (p,0) g
  have qm : Measure.QuasiMeasurePreserving L μ μ := by
    simpa only [Finset.mem_singleton] using p4Q2PZ37BIJ_quasi b μ hi {(p,0)} (fun _ => g)
  let K := {v : Lp ℝ 2 μ | ∀ᵐ U ∂μ, v (L U) = v U}
  have cl : IsClosed K := by
    apply IsSeqClosed.isClosed
    intro f y hf lim
    obtain ⟨ns,_,t⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
    have a : ∀ᵐ U ∂μ, ∀ n, f n (L U) = f n U := ae_all_iff.mpr hf
    change ∀ᵐ U ∂μ, y (L U) = y U
    filter_upwards [a,t,qm.ae t] with U u v w
    exact tendsto_nhds_unique (w.congr (fun i => u (ns i))) v
  change x ∈ K
  rw [← cl.closure_eq,Metric.mem_closure_iff]
  intro ε he
  let C := Real.exp (336*|b|)
  have cont : ContinuousAt (fun t : ℝ => C*t^2) 0 := by fun_prop
  obtain ⟨δ,hd,d⟩ := Metric.continuousAt_iff.mp cont (ε^2) (by positivity)
  obtain ⟨F,f,loc,near⟩ := p4Q2PZ37BIG_local μ x δ hd
  let n := F.sup (fun e => (e.1 1-p 1).toNat) + 1
  obtain ⟨y,R,B,hy,r,i,c,_,off,mv⟩ := p4Q2PZ37BIZ_route b μ hi A ha ia act x fix n p
  have out : (y,(0 : Fin 4)) ∉ F := by
    intro mem
    have e : (y 1-p 1).toNat ≤ F.sup (fun l => (l.1 1-p 1).toNat) :=
      Finset.le_sup (f := fun l : IE => (l.1 1-p 1).toNat) mem
    unfold n at hy
    omega
  let h : Obs := ⟨f ∘ R,f.continuous.comp r.1⟩
  refine ⟨I2[μ] h,?_,?_⟩
  · have eq := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) h
    change ∀ᵐ U ∂μ, (I2[μ] h) (L U) = (I2[μ] h) U
    filter_upwards [qm.ae eq,eq] with U a e
    refine a.trans (Eq.trans ?_ e.symm)
    apply loc (R (L U)) (R U)
    exact fun l hl => mv U (L U) (fun j hj => if_neg hj) l (fun a => out (a ▸ hl))
  have small : (insert (p,0) B).card ≤ 7 := (Finset.card_insert_le _ _).trans (by omega)
  have err := p4Q2PZ37BIZ_error b μ x R r i _ small
    (fun U l hl => off U l (fun a => hl (Finset.mem_insert.mpr (.inl a)))
      (fun a => hl (Finset.mem_insert.mpr (.inr a)))) f h (fun _ => rfl)
  have close := d (show dist (dist x (I2[μ] f)) 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_eq_norm]
    exact near)
  rw [Real.dist_eq,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at close
  have lt := err.trans_lt ((le_abs_self _).trans_lt close)
  nlinarith

theorem p4Q2PZ37BIZ_resample (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f : Cfg → ℝ) (mf : Measurable f) (e : IE)
    (rot : ∀ g : G, ∀ᵐ U ∂μ, f (LeftY e g U) = f U) :
    ∀ᵐ U ∂μ, ∀ᵐ g ∂DH, f (Put U e g) = f U := by
  have c : Continuous (fun p : G × Cfg => LeftY e p.1 p.2) := by
    apply continuous_pi
    intro l
    by_cases h : l = e
    · simp only [if_pos h]
      exact continuous_fst.mul ((continuous_apply l).comp continuous_snd)
    simp only [if_neg h]
    exact (continuous_apply l).comp continuous_snd
  have a : ∀ᵐ U ∂μ, ∀ᵐ g ∂DH, f (LeftY e g U) = f U :=
    (Measure.ae_ae_comm (p := fun g U => f (LeftY e g U) = f U)
      (measurableSet_eq_fun (mf.comp c.measurable) (mf.comp measurable_snd))).mp
      (Eventually.of_forall rot)
  filter_upwards [a] with U h
  have mp : MeasurePreserving (fun g => g*U e) DH DH := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 (U e)
  rw [← mp.map_eq]
  refine (ae_map_iff mp.measurable.aemeasurable ?_).mpr ?_
  · have cp : Continuous (fun g : G => Put U e g) := by
      apply continuous_pi
      intro l
      by_cases t : l = e <;> simp only [t,if_true,if_false] <;> fun_prop
    exact measurableSet_eq_fun (mf.comp cp.measurable) measurable_const
  filter_upwards [h] with g hg
  have a' : Put U e (g*U e) = LeftY e g U := by
    funext l
    by_cases t : l = e <;> simp [t]
  exact (congrArg f a').trans hg

theorem p4Q2PZ37BIZ_weighted (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (A : Cfg → Cfg) (ha : GoodV SixZ A) (ia : Function.Involutive A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (x : Lp ℝ 2 μ) (fix : ∀ z : Site, ∀ᵐ U ∂μ, x (JumpZ z A U) = x U) (p : Site)
    (v : Cfg → G → ℝ) (norm : ∀ᵐ U ∂μ, (∫ g, v U g ∂DH) = 1) :
    ∀ᵐ U ∂μ, (∫ g, x (Put U (p,0) g) * v U g ∂DH) = x U := by
  have a := p4Q2PZ37BIZ_resample μ x (Lp.stronglyMeasurable x).measurable (p,0)
    (p4Q2PZ37BIZ_rotate b μ hi A ha ia act x fix p)
  filter_upwards [a,norm] with U h e
  calc
    _ = ∫ g, x U * v U g ∂DH :=
      integral_congr_ae (h.mono fun g hg => congrArg (fun z => z * v U g) hg)
    _ = _ := by rw [integral_const_mul,e,mul_one]

theorem p4Q2PZ37BIZ_descend (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (A : Cfg → Cfg) (ha : GoodV SixZ A) (ia : Function.Involutive A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (x : Lp ℝ 2 μ) (fix : ∀ z : Site, ∀ᵐ U ∂μ, x (JumpZ z A U) = x U)
    (F : Finset IE) (f : Cfg → ℝ) (mf : Measurable f) (rep : ⇑x =ᵐ[μ] f) :
    ∃ h : Cfg → ℝ, Measurable h ∧ ⇑x =ᵐ[μ] h ∧
      (∀ U V : Cfg, (∀ l, l ∉ F ∨ l.2 ≠ 0 → U l = V l) → h U = h V) ∧
      ∃ k : Cfg → Cfg, h = f ∘ k ∧ ∀ U V l, U l = V l → k U l = k V l := by
  induction F using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨f,mf,rep,(fun U V eq => congrArg f (funext fun l => eq l (.inl (by simp)))),id,rfl,fun _ _ _ h => h⟩
  | @insert e F _ ih =>
    obtain ⟨h,mh,r,loc,k₀,ek,hk⟩ := ih f mf rep
    by_cases t : e.2 = 0
    · obtain ⟨p,j⟩ := e
      change j = 0 at t
      subst j
      have rot (g : G) : ∀ᵐ U ∂μ, h (LeftY (p,0) g U) = h U := by
        have qm : Measure.QuasiMeasurePreserving (LeftY (p,0) g) μ μ := by
          simpa only [Finset.mem_singleton] using p4Q2PZ37BIJ_quasi b μ hi {(p,0)} (fun _ => g)
        filter_upwards [qm.ae r,p4Q2PZ37BIZ_rotate b μ hi A ha ia act x fix p g,r] with U s j d
        exact s.symm.trans (j.trans d)
      have c : Continuous (fun z : Cfg × G => Put z.1 (p,0) z.2) := by
        apply continuous_pi
        intro l
        by_cases a : l = (p,0) <;> simp [a] <;> fun_prop
      have a : ∀ᵐ g ∂DH, ∀ᵐ U ∂μ, h (Put U (p,0) g) = h U :=
        (Measure.ae_ae_comm (p := fun U g => h (Put U (p,0) g) = h U)
          (measurableSet_eq_fun (mh.comp c.measurable) (mh.comp measurable_fst))).mp
          (p4Q2PZ37BIZ_resample μ h mh _ rot)
      obtain ⟨g,hg⟩ := a.exists
      refine ⟨fun U => h (Put U (p,0) g),mh.comp
        (c.comp (continuous_id.prodMk continuous_const)).measurable,r.trans (hg.mono fun _ e => e.symm),?_,fun U => k₀ (Put U (p,0) g),?_,?_⟩
      rotate_left
      · rw [ek]; rfl
      · intro U V l el
        apply hk
        by_cases t : l = (p,0) <;> simp [t,el]
      intro U V eq
      apply loc
      intro l hl
      by_cases k : l = (p,0)
      · simp [k]
      simp only [if_neg k]
      exact eq l (hl.imp (fun n m => n ((Finset.mem_insert.mp m).resolve_left k)) id)
    refine ⟨h,mh,r,?_,k₀,ek,hk⟩
    intro U V eq
    apply loc
    intro l hl
    by_cases k : l = e
    · subst l
      exact eq e (.inr t)
    exact eq l (hl.imp (fun n m => n ((Finset.mem_insert.mp m).resolve_left k)) id)

theorem p4Q2PZ37BIZ_kernel (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (A : Cfg → Cfg) (ha : GoodV SixZ A) (ia : Function.Involutive A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (x : Lp ℝ 2 μ) (fix : ∀ z : Site, ∀ᵐ U ∂μ, x (JumpZ z A U) = x U)
    (F : Finset IE) (f : Cfg → ℝ) (mf : Measurable f) (rep : ⇑x =ᵐ[μ] f)
    (loc : ∀ U V : Cfg, (∀ l, l.2 ≠ 0 ∨ l ∈ F → U l = V l) → f U = f V)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (q : condExpL2 ℝ ℝ m.property x = 0) : x = 0 := by
  obtain ⟨h,mh,r,ind,k,ek,hk⟩ := p4Q2PZ37BIZ_descend b μ hi A ha ia act x fix F f mf rep
  have hid (U : Cfg) : h (HideE U) = h U := by
    let V : Cfg := fun l => if l ∈ F then U l else HideE U l
    refine (ind _ V ?_).trans ?_
    · intro l hl
      by_cases a : l ∈ F
      · simp only [V,if_pos a,if_neg (hl.resolve_left (not_not.mpr a))]
      exact (if_neg a).symm
    rw [ek]
    apply loc (k V) (k U)
    intro l hl
    apply hk
    by_cases a : l ∈ F
    · exact if_pos a
    simp only [V,if_neg a,if_neg (hl.resolve_right a)]
  have mg : Measurable[m.val] h := by
    have e : h = h ∘ HideE := funext fun U => (hid U).symm
    rw [space,e]
    exact mh.comp (show Measurable[MeasurableSpace.comap HideE
      (inferInstance : MeasurableSpace Cfg)] HideE from measurable_iff_comap_le.mpr le_rfl)
  have ah : AEStronglyMeasurable[m.val] (⇑x) μ := ⟨h,mg.stronglyMeasurable,r⟩
  have z := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property x x ah
  rw [q] at z
  change ⟪(0 : Lp ℝ 2 μ),x⟫_ℝ = ⟪x,x⟫_ℝ at z
  rw [inner_zero_left] at z
  exact inner_self_eq_zero.mp z.symm

theorem p4Q2PZ37BIZ_ladder (i j : ℕ) :
    (↑(i+j+2 : ℕ) : ℂ) * (∫ g, Mv (i+1) j g ∂DH) =
      (↑(i+1 : ℕ) : ℂ) * (∫ g, Mv i j g ∂DH) ∧
    (↑(i+j+2 : ℕ) : ℂ) * (∫ g, Mv i (j+1) g ∂DH) =
      (↑(j+1 : ℕ) : ℂ) * (∫ g, Mv i j g ∂DH) := by
  have a := p4Q2PZ37BIV_norm (i+1) j
  have c := p4Q2PZ37BIV_norm i (j+1)
  rw [show i+1+j = i+j+1 by omega,Nat.factorial_succ (i+j+1),Nat.factorial_succ i,
    Nat.cast_mul,Nat.cast_mul] at a
  rw [show i+(j+1) = i+j+1 by omega,Nat.factorial_succ (i+j+1),Nat.factorial_succ j,
    Nat.cast_mul,Nat.cast_mul] at c
  have h := p4Q2PZ37BIV_norm i j
  constructor
  · apply mul_left_cancel₀ (show ((i+j+1).factorial : ℂ) ≠ 0 by positivity)
    rw [← mul_assoc,mul_comm _ (↑(i+j+2 : ℕ) : ℂ),a,mul_left_comm _ _ (∫ g, Mv i j g ∂DH),h]
    ring
  apply mul_left_cancel₀ (show ((i+j+1).factorial : ℂ) ≠ 0 by positivity)
  rw [← mul_assoc,mul_comm _ (↑(i+j+2 : ℕ) : ℂ),c,mul_left_comm _ _ (∫ g, Mv i j g ∂DH),h]
  ring

theorem p4Q2PZ37BIZ_length {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    (S : Finset ℕ) (N : ℕ) (x : H) (i : ℕ)
    (best : ∀ j ∈ S, ‖x-P j x‖^2 ≤ ‖x-P i x‖^2)
    (half : ∃ l : List ℕ, l.length ≤ N ∧ (∀ j ∈ l, j ∈ S) ∧
      ‖l.foldr (fun j z => P j z) x‖ ≤ ‖x‖/2) (d : ℝ) (hd : 0 ≤ d)
    (nz : x ≠ 0) (thin : d*‖x-P i x‖^2 ≤ ‖x‖^2) : d ≤ 4*(N:ℝ) := by
  have a := p4Q2PZ37BIX_best P sym idem S N x i best half
  apply le_of_mul_le_mul_right _ (show 0 < ‖x‖^2 from sq_pos_of_pos (norm_pos_iff.mpr nz))
  calc
    _ ≤ d*(4*(N:ℝ)*‖x-P i x‖^2) := mul_le_mul_of_nonneg_left a hd
    _ = 4*(N:ℝ)*(d*‖x-P i x‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left thin (by positivity)

theorem p4Q2PZ37BIZ_four (b : ℝ) (J : Finset ℕ) (t : ℕ → ℝ) (σ : ℕ → ℕ)
    (k : ℕ) (code : ↥J → Fin k → Fin 6)
    (state : ↥J → ℕ → ℕ) (step : ℕ → ℕ → Fin 6 → ℕ)
    (start : ∀ i j, state i 0 = state j 0)
    (advance : ∀ i (a : Fin k), state i (a.val+1) = step a.val (state i a.val) (code i a))
    (last : ∀ i, state i k = i.val)
    (loop : ∀ i : ↥J, (∃ a, 4 ≤ (code i a).val) →
      ∃ (D : Finset IE) (m : ℕ) (U : ℕ → Cfg) (P : Cfg → ℝ), U m = U 0 ∧
        t i.val = (P (U 1)-P (U (m-1))) * ∏ j ∈ Finset.range m, IW b D (U (j+1))/IW b D (U j) ∧
        t (σ i.val) = (P (U (m-1))-P (U 1)) * ∏ j ∈ Finset.range m, IW b D (U (m-(j+1)))/IW b D (U (m-j))) :
    ((J.filter (fun o => 0 < t o+t (σ o))).card : ℝ) ≤ Real.exp (k*Real.log 4) := by
  let S := J.filter (fun o => 0 < t o+t (σ o))
  let lift : ↥S → ↥J := fun i => ⟨i.val,(Finset.mem_filter.mp i.property).1⟩
  have small (i : ↥S) (a : Fin k) : (code (lift i) a).val < 4 := by
    have h : ¬ 4 ≤ (code (lift i) a).val := by
      intro e
      obtain ⟨D,m,U,c,back,p,q⟩ := loop (lift i) ⟨a,e⟩
      have zero := (p4Q2PZ37BIR_reverse b D m U back (c (U 1)-c (U (m-1)))).2.2
      have pos : 0 < t (lift i).val+t (σ (lift i).val) := (Finset.mem_filter.mp i.property).2
      rw [p,q,← neg_sub (c (U 1)) (c (U (m-1)))] at pos
      exact (ne_of_gt pos) zero
    omega
  let enc : ↥S → Fin k → Fin 4 := fun i a => ⟨_,small i a⟩
  have inj : Function.Injective enc := by
    intro i j h
    have e : lift i = lift j := by
      apply p4Q2PZ37BIN_decode J k code state step start advance last
      funext a
      have v := congrArg (fun u : Fin 4 => u.val) (congrFun h a)
      exact Fin.ext v
    have v := congrArg (fun u : ↥J => u.val) e
    exact Subtype.ext v
  have bound : S.card ≤ 4^k := by simpa using Fintype.card_le_of_injective enc inj
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4)]
  change (S.card : ℝ) ≤ _
  exact_mod_cast bound

theorem p4Q2PZ37BIZ_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (large : ∀ᶠ n in atTop, 1 ≤ β n)
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (f g : Cfg → ℝ) (W : ℕ → (Cfg → ℝ) → Prop),
        DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ t-r ≤ ((2*k : ℕ) : ℝ) ∧
        Continuous f ∧ Continuous g ∧ F n l = (∫ U, f U*g U ∂(μ n)) ∧
        Mom (μ n) f*Mom (μ n) g ≤ L^2 ∧ W 0 f ∧
        (∀ j < k, (fun (b : ℝ) (μ : Measure Cfg) (g : Cfg → ℝ) (r : ℝ) (W : ℕ → (Cfg → ℝ) → Prop) (j : ℕ) => ∀ h, W j h → Continuous h → ∃ (s : Finset ℕ) (w v : ℕ → ℝ), s.Nonempty ∧ (∀ i ∈ s, 0 ≤ w i) ∧ (∑ i ∈ s, w i) = 1 ∧ r*Mom μ h ≤ ∑ i ∈ s, w i*v i ∧ ∀ i ∈ s, ∃ (D E : Finset IE) (T R : Cfg → Cfg), GoodV D T ∧ Function.Involutive T ∧ (∀ U, g (T U) = g U) ∧ GoodV E R ∧ Function.Involutive R ∧ (∀ U, g (R U) = g U) ∧ (let p := ProjE b D T h; let q := ProjE b E R p; (let ρ := RatioX b D T; 4*v i ≤ ∫ U, min 1 (ρ U)*(h U-h (T U))^2 ∂μ) ∧ W (j+1) q)) (β n) (μ n) g (24*m*a n) W j))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n → ∀ k ∈ s n, b n k = l ↔ k = l)
    (stat : ∀ᶠ n in atTop, ∀ z : Site, MeasurePreserving (MoveD z) (μ n) (μ n))
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        (∀ o ∈ NodesI S p u v, o.1.2.val.1 = 0) ∧
        |(∑ t ∈ s n, if b n t = l then F n t else 0)-BlockI (μ n) S p u v w| ≤ a n*C*DecayX l (i n) m (a n)/2 ∧
        ∃ (k : NodeH → ℕ) (δ : ℝ), (∀ z ∈ NodesI S p u v, ∃ (J : Finset ℕ) (t : ℕ → ℝ),
          DivI (CutI (MatrixI S p u v w z.1)) z.2 ≤ ∑ j ∈ J, t j ∧ ∃ σ : ℕ → ℕ, (∀ i ∈ J, σ i ∈ J) ∧ Function.Involutive σ ∧
          ∃ (code : ↥J → Fin (k z) → Fin 6) (state : ↥J → ℕ → ℕ)
          (step : ℕ → ℕ → Fin 6 → ℕ),
          (∀ i j, state i 0 = state j 0) ∧
          (∀ i (a : Fin (k z)), state i (a.val+1) = step a.val (state i a.val) (code i a)) ∧
          (∀ i, state i (k z) = i.val) ∧
          (∀ i : ↥J, (∃ a, 4 ≤ (code i a).val) →
            ∃ (D : Finset IE) (m : ℕ) (U : ℕ → Cfg) (P : Cfg → ℝ), U m = U 0 ∧
              t i.val = (P (U 1)-P (U (m-1))) * ∏ j ∈ Finset.range m, IW (β n) D (U (j+1))/IW (β n) D (U j) ∧
              t (σ i.val) = (P (U (m-1))-P (U 1)) * ∏ j ∈ Finset.range m, IW (β n) D (U (m-(j+1)))/IW (β n) D (U (m-j))) ∧
          ∀ o ∈ J, 0 < t o+t (σ o) → ∃ (L : ℕ → Finset IE) (T : ℕ → Cfg → Cfg) (x : ℕ → Lp ℝ 2 (μ n)) (w : ℕ → ℕ) (N : ℕ),
        (∀ i, GoodV (L i) (T i)) ∧ (∀ i, Function.Involutive (T i)) ∧
        ‖x 0‖^2 ≤ 1 ∧ (∀ j ≤ N, ⇑(x (j+1)) =ᵐ[(μ n)] ProjE (β n) (L (w j)) (T (w j)) (⇑(x j))) ∧
        ∃ r c : ℝ, (k z)*Real.log 4+δ ≤ N*r ∧
        (∀ j < N, r*‖x j‖^2 ≤ ‖x j-x (j+1)‖^2) ∧
        (∀ j < N, x j = 0 → x N = 0) ∧
        t o ≤ (∫ V, RateBIV (β n) (L (w N)) (T (w N)) V * (x N V)^2 ∂(μ n)) + c ∧
        t (σ o) ≤ -(∫ V, RateBIV (β n) (L (w N)) (T (w N)) V * (x N V*x N (T (w N) V)) ∂(μ n)) - c) ∧
          ((NodesI S p u v).card : ℝ)*Real.exp (-δ)*(1024*(4*CN)) ≤ (β n)^2*(a n*C*DecayX l (i n) m (a n))) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  refine p4Q2PZ37BIX_spatial β μ hi s i F b a m C A L B hL cap hm hC ha scale large mix far stat ?_
  filter_upwards [near] with n h
  intro l hl dec
  obtain ⟨S,p,u,v,w,time,err,k,δ,bd,cap'⟩ := h l hl dec
  refine ⟨S,p,u,v,w,time,err,fun z => (k z)*Real.log 4,δ,?_,cap'⟩
  intro z hz
  obtain ⟨J,t,flow,σ,stable,rev,code,state,step,start,advance,last,loop,each⟩ := bd z hz
  exact ⟨J,t,flow,σ,stable,rev,
    p4Q2PZ37BIZ_four (β n) J t σ (k z) code state step start advance last loop,each⟩


end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_comp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_forward
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_back
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_all
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_route
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_rotate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_resample
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_ladder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_length
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIZ_spatial
