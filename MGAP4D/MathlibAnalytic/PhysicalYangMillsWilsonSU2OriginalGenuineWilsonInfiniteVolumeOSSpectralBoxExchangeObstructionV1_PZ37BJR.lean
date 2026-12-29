import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCesaroLineCoercivityV1_PZ37BJQ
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
local instance bjrProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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
local notation "NbrJ" => p4Q2PZ37AZC_neighbors
local notation "RateJ" => p4Q2PZ37AYV_rate
local notation "ReachJ" => p4Q2PZ37AYV_reach
local notation "BdryJ" => p4Q2PZ37AZD_boundary
local notation "RefJ" => p4Q2PZ37AZF_refresh
local notation "HaloJ" => (fun e : IE => NbrJ e ∪
  (Finset.biUnion (Inc (Singleton.singleton e : Finset IE)) p4Q2PZ37AXY_boundary))

local notation "ColorE" => (fun z : Site => fun d : Fin 3 =>
  Fin.ofNat 4 (Int.toNat (z (Fin.succ d) % 4)))
local notation "FarE" => (fun (z w : Site) => ∃ d : Fin 4, z d+3 < w d ∨ w d+3 < z d)

local notation "CF" => (Fin 3 → Fin 4)


open scoped Classical

local notation "TaxiI" => (fun z w : Site =>
  Int.natAbs (z 1-w 1) + Int.natAbs (z 2-w 2) + Int.natAbs (z 3-w 3))
local notation "AdjI" => (fun z w : Site => z 0 = w 0 ∧ z ≠ w ∧ TaxiI z w ≤ 3)

local notation "VecJJ" => (fun (z w : Site) (d : Fin 3) => z (Fin.succ d) - w (Fin.succ d))
local notation "KeyJJ" => (fun a b c : ℕ => 10*(a+b+c) + max a (max b c))
local notation "KindJJ" => (fun z w : Site => KeyJJ (Int.natAbs (z 1-w 1))
  (Int.natAbs (z 2-w 2)) (Int.natAbs (z 3-w 3)))
local notation "KindsJJ" => ({11,21,22,31,32,33} : Finset ℕ)
local notation "CostJJ" => (fun a : ℕ => a-3+(3-a))
local notation "BoxJJ" => (fun key : ℕ => Finset.filter (fun n : ℕ =>
  n ≠ 171 ∧ CostJJ (n/49) + CostJJ (n/7%7) + CostJJ (n%7) ≤ 3 ∧
  KeyJJ (CostJJ (n/49)) (CostJJ (n/7%7)) (CostJJ (n%7)) = key) (Finset.range 343))

local notation "BudgetJJ" => (fun a : ℕ → ℝ =>
  6*a 11 + 12*a 21 + 6*a 22 + 8*a 31 + 24*a 32 + 6*a 33)

local notation "CentreL" => (fun i : Ix => -(Prod.fst (MidZ i)))

local notation "PointM" => (fun (z : Site) (i : Ix) => z + CentreL i)
local notation "FlipM" => (fun i : Ix => PermZ SwitchV i)
local notation "FixM" => (fun (A : Set Site) (g : Equiv.Perm Site) => Set.EqOn g id (Aᶜ))
local notation "StarM" => (fun z : Site => Set.range (PointM z))

local notation "PartM" => (fun (F : Finset ℕ) (b : ℕ → ℕ) (k : ℕ) =>
  Finset.filter (fun i => b i = k) F)
local notation "SumM" => (fun {H : Type} [AddCommMonoid H] (F : Finset ℕ) (b : ℕ → ℕ)
    (r : ℕ → H) (k : ℕ) => ∑ i ∈ PartM F b k, r i)
local notation "FluxM" => (fun (w : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (i j : ℕ) =>
  A i j*w i - A j i*w j)

local notation "EvenN" => (fun (n : ℕ) (d : Fin 4) => ite (d = 1) ((2:ℤ)*n) 0)
local notation "OddN" => (fun (n : ℕ) (d : Fin 4) => ite (d = 1) ((2:ℤ)*n+1) 0)
local notation "EdgeN" => (fun n : ℕ => ((EvenN n,0) : IE))
local notation "ReflN" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : H →ₗ[ℝ] H) (x : H) => (2:ℝ) • P x - x)

local notation "RampN" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (n : ℕ) => ∑ i ∈ Finset.range (n+1), (2*(i:ℝ)) • X i)

local notation "SideO" => (fun n : ℕ => PointM (EvenN n) (1,true))
local notation "StarO" => (fun (z : ℕ ≃ Site) (n : ℕ) (j : Ix) => Equiv.symm z (PointM (EvenN n) j))

local notation "LinO" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (F : Finset ℕ) (c : ℕ → ℝ) => ∑ i ∈ F, c i • X i)

local notation "DirP" => (fun a : Fin 4 => ((ite (Fin.val a < 2) 1 2, decide (Fin.val a % 2 = 0)) : Ix))
local notation "RayP" => (fun (z : ℕ ≃ Site) (a : Fin 4) (n : ℕ) => StarO z n (DirP a))

local notation "AvgQ" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (n : ℕ) => (1 / ((n:ℝ)+1)) • ∑ j ∈ Finset.range (n+1), X j)

local notation "VecR" => (fun (x y z : ℤ) (d : Fin 4) =>
  ite (d = 0) (0:ℤ) (ite (d = 1) x (ite (d = 2) y z)))
local notation "PutR" => (fun (a : Fin 3) (x u v : ℤ) =>
  ite (a = 0) (VecR x (2*u) (2*v)) (ite (a = 1) (VecR (2*u) x (2*v)) (VecR (2*u) (2*v) x)))
local notation "CtrR" => (fun (a : Fin 3) (t u v : ℤ) => PutR a (2*t-1) u v)
local notation "TileR" => (fun (N : ℕ) (p : Site) =>
  ∃ i j k : Fin N, p = VecR (2*(i:ℤ)) (2*(j:ℤ)) (2*(k:ℤ)))
local notation "HitR" => (fun (N : ℕ) (z p : Site) => TileR N p ∧ (p,(0:Fin 4)) ∈ ZoneZ z)
local notation "InR" => (fun (N : ℕ) (x : Fin 3 × Fin (N-1) × Fin N × Fin N) =>
  CtrR (Prod.fst x) ((Fin.val (Prod.fst (Prod.snd x)) : ℤ)+1)
    (Fin.val (Prod.fst (Prod.snd (Prod.snd x)))) (Fin.val (Prod.snd (Prod.snd (Prod.snd x)))))
local notation "OutR" => (fun (N : ℕ) (x : Fin 3 × Bool × Fin N × Fin N) =>
  CtrR (Prod.fst x) (ite (Prod.fst (Prod.snd x) = true) (N:ℤ) 0)
    (Fin.val (Prod.fst (Prod.snd (Prod.snd x)))) (Fin.val (Prod.snd (Prod.snd (Prod.snd x)))))

theorem p4Q2PZ37BJR_code (a b : Fin 3) (t u v s w r : ℤ)
    (h : CtrR a t u v = CtrR b s w r) : a = b ∧ t = s ∧ u = w ∧ v = r := by
  have e := congrFun h 1
  have f := congrFun h 2
  have g := congrFun h 3
  fin_cases a <;> fin_cases b <;> norm_num at e f g ⊢ <;> omega

theorem p4Q2PZ37BJR_tile (N : ℕ) (p : Site) (a : Fin 3) :
    TileR N p ↔ ∃ i j k : Fin N, p = PutR a (2*(i:ℤ)) j k := by
  fin_cases a
  · rfl
  · constructor <;> rintro ⟨i,j,k,rfl⟩ <;> exact ⟨j,i,k,rfl⟩
  · constructor
    · rintro ⟨i,j,k,rfl⟩
      exact ⟨k,i,j,rfl⟩
    · rintro ⟨i,j,k,rfl⟩
      exact ⟨j,k,i,rfl⟩

theorem p4Q2PZ37BJR_arm (a : Fin 3) (i j k : ℤ) (b : Bool) :
    PointM (PutR a (2*i) j k) (a,b) = CtrR a (i+ite (b = true) 1 0) j k := by
  have e : ∀ c : Fin 3, ∀ q : Bool, ∀ d : Fin 4,
      CentreL (c,q) d = ite (d = Fin.succ c) (ite (q = true) (1:ℤ) (-1)) 0 := by decide +kernel
  funext d
  change PutR a (2*i) j k d + CentreL (a,b) d = _
  rw [e]
  have index : ∀ x : Fin 3, Fin.succ x = ite (x = 0) (1:Fin 4) (ite (x = 1) 2 3) := by decide +kernel
  rw [index]
  fin_cases a <;> cases b <;> fin_cases d <;> simp +decide <;> ring

theorem p4Q2PZ37BJR_hit (N : ℕ) (a : Fin 3) (t : ℤ) (u v : Fin N) (p : Site) :
    HitR N (CtrR a t u v) p ↔
      ∃ i : Fin N, ((i:ℤ) = t ∨ (i:ℤ)+1 = t) ∧ p = PutR a (2*(i:ℤ)) u v := by
  constructor
  · rintro ⟨hp,hz⟩
    obtain ⟨⟨b,c⟩,h⟩ := (p4Q2PZ37BJM_incidence _ _).mp hz
    obtain ⟨i,j,k,rfl⟩ := (p4Q2PZ37BJR_tile N p b).mp hp
    rw [p4Q2PZ37BJR_arm] at h
    obtain ⟨rfl,ht,hu,hv⟩ := p4Q2PZ37BJR_code _ _ _ _ _ _ _ _ h
    have ej : j = u := by omega
    have ek : k = v := by omega
    subst j k
    refine ⟨i,?_,rfl⟩
    cases c <;> simp at ht <;> omega
  · rintro ⟨i,h,rfl⟩
    refine ⟨(p4Q2PZ37BJR_tile N _ a).mpr ⟨i,u,v,rfl⟩,(p4Q2PZ37BJM_incidence _ _).mpr ?_⟩
    rcases h with h|h
    · refine ⟨(a,false),?_⟩
      rw [p4Q2PZ37BJR_arm,← h]
      simp
    · refine ⟨(a,true),?_⟩
      rw [p4Q2PZ37BJR_arm,← h]
      rfl

theorem p4Q2PZ37BJR_cover (N : ℕ) (z p : Site) (h : HitR N z p) :
    z ∈ Finset.univ.image (InR N) ∨ z ∈ Finset.univ.image (OutR N) := by
  obtain ⟨⟨a,b⟩,e⟩ := (p4Q2PZ37BJM_incidence p z).mp h.2
  obtain ⟨i,j,k,eq⟩ := (p4Q2PZ37BJR_tile N p a).mp h.1
  rw [eq,p4Q2PZ37BJR_arm] at e
  let t : ℤ := (i:ℤ)+ite (b = true) 1 0
  have ht : 0 ≤ t ∧ t ≤ (N:ℤ) := by dsimp only [t]; split <;> omega
  rw [← e]
  change CtrR a t j k ∈ _ ∨ CtrR a t j k ∈ _
  by_cases lo : t = 0
  · right
    exact Finset.mem_image.mpr ⟨(a,false,j,k),Finset.mem_univ _,by rw [lo]; rfl⟩
  by_cases up : t = N
  · right
    exact Finset.mem_image.mpr ⟨(a,true,j,k),Finset.mem_univ _,by rw [up]; rfl⟩
  left
  let m : Fin (N-1) := ⟨(t-1).toNat,by omega⟩
  have em : (m.val:ℤ)+1 = t := by dsimp only [m]; omega
  refine Finset.mem_image.mpr ⟨(a,m,j,k),Finset.mem_univ _,?_⟩
  change CtrR a ((m.val:ℤ)+1) j k = _
  rw [em]

theorem p4Q2PZ37BJR_count (N : ℕ) :
    (Finset.univ.image (InR N)).card = 3*(N-1)*N^2 ∧
    (Finset.univ.image (OutR N)).card = 6*N^2 ∧
    Disjoint (Finset.univ.image (InR N)) (Finset.univ.image (OutR N)) := by
  have fi : Function.Injective (InR N) := by
    rintro ⟨a,i,j,k⟩ ⟨b,l,m,n⟩ h
    obtain ⟨rfl,e,f,g⟩ := p4Q2PZ37BJR_code _ _ _ _ _ _ _ _ h
    change (i.val:ℤ)+1 = (l.val:ℤ)+1 at e
    change (j.val:ℤ) = (m.val:ℤ) at f
    change (k.val:ℤ) = (n.val:ℤ) at g
    have h1 : i = l := by omega
    have h2 : j = m := by omega
    have h3 : k = n := by omega
    rw [h1,h2,h3]
  have fo : Function.Injective (OutR N) := by
    rintro ⟨a,i,j,k⟩ ⟨b,l,m,n⟩ h
    obtain ⟨rfl,e,f,g⟩ := p4Q2PZ37BJR_code _ _ _ _ _ _ _ _ h
    change (j.val:ℤ) = (m.val:ℤ) at f
    change (k.val:ℤ) = (n.val:ℤ) at g
    have h1 : i = l := by cases i <;> cases l <;> simp at e ⊢ <;> omega
    have h2 : j = m := by omega
    have h3 : k = n := by omega
    rw [h1,h2,h3]
  refine ⟨?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ fi,Finset.card_univ]
    simp only [Fintype.card_prod,Fintype.card_fin]
    ring
  · rw [Finset.card_image_of_injective _ fo,Finset.card_univ]
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  · apply Finset.disjoint_left.mpr
    intro z x y
    obtain ⟨⟨a,i,j,k⟩,_,rfl⟩ := Finset.mem_image.mp x
    obtain ⟨⟨b,l,m,n⟩,_,h⟩ := Finset.mem_image.mp y
    have e := (p4Q2PZ37BJR_code _ _ _ _ _ _ _ _ h).2.1
    cases l <;> simp at e <;> omega

local notation "GridR" => (fun N : ℕ => Finset.image
  (fun x : Fin N × Fin N × Fin N => VecR (2*(Fin.val (Prod.fst x):ℤ))
    (2*(Fin.val (Prod.fst (Prod.snd x)):ℤ)) (2*(Fin.val (Prod.snd (Prod.snd x)):ℤ))) Finset.univ)
local notation "AtR" => (fun (z : Site) (i : Ix) => ShiftBiz z (MidZ i))
local notation "CutR" => (fun (N : ℕ) (z : Site) =>
  Finset.filter (fun p : Site => (p,(0:Fin 4)) ∈ ZoneZ z) (GridR N))

theorem p4Q2PZ37BJR_grid (N : ℕ) :
    (GridR N).card = N^3 ∧ ∀ p : Site, p ∈ GridR N ↔ TileR N p := by
  constructor
  · rw [Finset.card_image_of_injective,Finset.card_univ]
    · simp only [Fintype.card_prod,Fintype.card_fin]
      ring
    rintro ⟨a,b,c⟩ ⟨i,j,k⟩ e
    have x : 2*(a:ℤ) = 2*(i:ℤ) := congrFun e 1
    have y : 2*(b:ℤ) = 2*(j:ℤ) := congrFun e 2
    have z : 2*(c:ℤ) = 2*(k:ℤ) := congrFun e 3
    rw [show a = i by omega,show b = j by omega,show c = k by omega]
  intro p
  constructor
  · intro h
    obtain ⟨⟨i,j,k⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨i,j,k,rfl⟩
  · rintro ⟨i,j,k,rfl⟩
    exact Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_univ _,rfl⟩

theorem p4Q2PZ37BJR_end (a : Fin 3) (t u v : ℤ) (b : Bool) :
    AtR (CtrR a t u v) (a,b) =
      (PutR a (2*(t-ite (b = true) 1 0)) u v,(0:Fin 4)) := by
  refine Prod.ext ?_ ((show ∀ i : Ix, (MidZ i).2 = 0 by decide +kernel) (a,b))
  have h := p4Q2PZ37BJR_arm a (t-ite (b = true) 1 0) u v b
  rw [sub_add_cancel] at h
  change PutR a (2*(t-ite (b = true) 1 0)) u v + -(MidZ (a,b)).1 = _ at h
  change (MidZ (a,b)).1 + CtrR a t u v = _
  rw [← h]
  abel

theorem p4Q2PZ37BJR_inside (N : ℕ) (z : Site) (hz : z ∈ Finset.univ.image (InR N)) :
    ∃ i : Ix, (AtR z i).1 ≠ (AtR z (FlipM i)).1 ∧
      CutR N z = {(AtR z i).1,(AtR z (FlipM i)).1} := by
  obtain ⟨⟨a,t,u,v⟩,_,rfl⟩ := Finset.mem_image.mp hz
  refine ⟨(a,true),?_⟩
  have flip : FlipM (a,true) = (a,false) := (p4Q2PZ37BJK_switch _).1
  let x : ℤ := (t.val:ℤ)+1
  change (AtR (CtrR a x u v) (a,true)).1 ≠ (AtR (CtrR a x u v) (FlipM (a,true))).1 ∧
    CutR N (CtrR a x u v) = {(AtR (CtrR a x u v) (a,true)).1,(AtR (CtrR a x u v) (FlipM (a,true))).1}
  rw [flip,p4Q2PZ37BJR_end,p4Q2PZ37BJR_end]
  change PutR a (2*(x-1)) u v ≠ PutR a (2*(x-0)) u v ∧
    CutR N (CtrR a x u v) = {PutR a (2*(x-1)) u v,PutR a (2*(x-0)) u v}
  constructor
  · intro eq
    have h := congrFun eq (ite (a = 0) (1:Fin 4) (ite (a = 1) 2 3))
    fin_cases a <;> norm_num at h <;> omega
  ext p
  rw [Finset.mem_filter,(p4Q2PZ37BJR_grid N).2,Finset.mem_insert,Finset.mem_singleton]
  refine (p4Q2PZ37BJR_hit N a x u v p).trans ?_
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases hi with hi|hi
    · right
      rw [sub_zero,hi]
    · left
      rw [show x-1 = (i:ℤ) by omega]
  · rintro (rfl|rfl)
    · let j : Fin N := ⟨t.val,by omega⟩
      have e : x-1 = (j:ℤ) := by dsimp only [x,j]; omega
      exact ⟨j,Or.inr (by omega),by rw [e]⟩
    · let j : Fin N := ⟨t.val+1,by omega⟩
      have e : x-0 = (j:ℤ) := by dsimp only [x,j]; omega
      exact ⟨j,Or.inl (by omega),by rw [e]⟩

theorem p4Q2PZ37BJR_rim (N : ℕ) (z : Site) (hz : z ∈ Finset.univ.image (OutR N)) :
    ∃ p : Site, CutR N z = {p} := by
  obtain ⟨⟨a,b,u,v⟩,_,rfl⟩ := Finset.mem_image.mp hz
  let t : ℤ := ite (b = true) (N:ℤ) 0
  have positive : 0 < N := Nat.zero_lt_of_lt u.isLt
  let j : Fin N := ⟨ite (b = true) (N-1) 0,by split <;> omega⟩
  have only (i : Fin N) : ((i:ℤ) = t ∨ (i:ℤ)+1 = t) ↔ i = j := by
    rw [Fin.ext_iff]
    change ((i.val:ℤ) = t ∨ (i.val:ℤ)+1 = t) ↔ i.val = ite (b = true) (N-1) 0
    dsimp only [t]
    split <;> omega
  refine ⟨PutR a (2*(j:ℤ)) u v,?_⟩
  change CutR N (CtrR a t u v) = _
  ext p
  rw [Finset.mem_filter,(p4Q2PZ37BJR_grid N).2,Finset.mem_singleton]
  refine (p4Q2PZ37BJR_hit N a t u v p).trans ?_
  constructor
  · rintro ⟨i,h,rfl⟩
    rw [(only i).mp h]
  · intro h
    exact ⟨j,(only j).mpr rfl,h⟩

theorem p4Q2PZ37BJR_flat (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (z : Site) (U : Cfg) (h : HideE U = 1) (i : Ix) :
    JumpZ z A U (AtR z i) = U (AtR z (FlipM i)) := by
  let V : Cfg := fun l => U (ShiftBiz z l)
  have hd (l : IE) (hl : l.2 ≠ 0) : V l = 1 := by
    have e := congrFun h (ShiftBiz z l)
    change (ite (l.2 = 0) (1:G) (V l)) = 1 at e
    rwa [if_neg hl] at e
  have hh (l : IE) (hl : l.2 ≠ 0) : A V l = 1 := by
    rw [p4Q2PZ37BHE_out _ _ ha V l,hd l hl]
    intro he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    exact hl ((show ∀ j : Ix, (MidZ j).2 = 0 by decide +kernel) j)
  have tr (W : Cfg) (hw : ∀ l : IE, l.2 ≠ 0 → W l = 1) (j : Ix) :
      Six W Fan Slot j = (W (MidZ j))⁻¹ := by
    have t : ∀ k : Ix, (Arm (k,0)).2 ≠ 0 ∧ (Arm (k,2)).2 ≠ 0 := by decide +kernel
    rw [p4Q2PZ37BHZ_six]
    change InvT j.2 (W (Arm (j,0))) * (W (MidZ j))⁻¹ * (InvT j.2 (W (Arm (j,2))))⁻¹ = _
    rw [hw _ (t j).1,hw _ (t j).2]
    simp
  have e := act V i
  rw [tr _ hh,tr _ hd] at e
  change A V ((MidZ i).1+z-z,(MidZ i).2) = V (MidZ (FlipM i))
  rw [add_sub_cancel_right]
  exact inv_injective e

theorem p4Q2PZ37BJR_open (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (O : Set Cfg) (op : IsOpen O)
    (non : O.Nonempty) : 0 < μ O := by
  by_contra! e
  have h : ∀ᵐ U ∂μ, U ∈ Oᶜ := by
    rw [ae_iff]
    simpa using (nonpos_iff_eq_zero.mp e)
  obtain ⟨x,hx⟩ := non
  exact (p4Q2PZ37BIJ_full b μ hi Oᶜ op.isClosed_compl h x) hx

theorem p4Q2PZ37BJR_window (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (f : C(G,ℝ)) (F : Finset Site) (ε : ℝ) (he : 0 < ε) :
    ∃ w : Obs, w 1 = 1 ∧ (∀ U V : Cfg, HideE U = HideE V → w U = w V) ∧
      ∀ U, w U ≠ 0 → ∀ z ∈ F, ∀ i : Ix,
        |f (JumpZ z A U (AtR z i))-f (U (AtR z (FlipM i)))| < ε := by
  have c : Continuous HideE := by
    apply continuous_pi
    intro l
    by_cases h : l.2 = 0
    · simp only [h,ite_true]
      exact continuous_const
    simp only [h,ite_false]
    exact continuous_apply _
  let B := fun (z : Site) (i : Ix) => {U : Cfg |
    ε ≤ |f (JumpZ z A U (AtR z i))-f (U (AtR z (FlipM i)))|}
  have closed (z : Site) (i : Ix) : IsClosed (B z i) := by
    have read : Continuous (fun U : Cfg => fun e : IE => U (ShiftBiz z e)) :=
      continuous_pi fun _ => continuous_apply _
    have q : Continuous (fun U : Cfg => JumpZ z A U (AtR z i)) :=
      (continuous_apply _).comp (ha.1.comp read)
    exact isClosed_le continuous_const ((f.continuous.comp q).sub
      (f.continuous.comp (continuous_apply _))).abs
  let bad := ⋃ z ∈ F, ⋃ i : Ix, B z i
  have cb : IsClosed bad := isClosed_biUnion_finset fun z _ => isClosed_iUnion_of_finite (closed z)
  have img : IsClosed (HideE '' bad) := (cb.isCompact.image c).isClosed
  have no : (1:Cfg) ∉ HideE '' bad := by
    rintro ⟨U,hu,h⟩
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hu
    obtain ⟨_,hz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    change ε ≤ |f (JumpZ z A U (AtR z i))-f (U (AtR z (FlipM i)))| at hi
    rw [p4Q2PZ37BJR_flat A ha act z U h i,sub_self,abs_zero] at hi
    exact he.not_ge hi
  obtain ⟨g,hg,one,_⟩ := exists_continuous_zero_one_of_isClosed img
    (isClosed_singleton (x := (1:Cfg))) (Set.disjoint_singleton_right.mpr no)
  refine ⟨⟨fun U => g (HideE U),g.continuous.comp c⟩,?_,fun U V h => congrArg g h,?_⟩
  · have h : HideE (1:Cfg) = 1 := by funext e; simp
    change g (HideE (1:Cfg)) = 1
    rw [h]
    exact one (Set.mem_singleton _)
  intro U hu z hz i
  by_contra! h
  apply hu
  exact hg (show HideE U ∈ HideE '' bad from ⟨U,
    Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,Set.mem_iUnion.mpr ⟨i,h⟩⟩⟩,rfl⟩)

theorem p4Q2PZ37BJR_refresh (e : IE) (f : C(G,ℝ)) (U : Cfg) :
    RefJ 0 {e} (fun V => f (V e)) U = ∫ g, f g ∂DH := by
  let D : Finset IE := {e}
  let i : ↥D := ⟨e,Finset.mem_singleton_self e⟩
  letI : IsProbabilityMeasure (HaarU D) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
    infer_instance
  have eq : ∀ x : ↥D → G, Patch D U x e = x i := by
    intro x
    rw [p4Q2PZ37AYF_patch,dif_pos i.property]
  have cs : Continuous (fun V : Cfg => f (V e)) := f.continuous.comp (continuous_apply _)
  change (∫ V, f (V e) ∂Single 0 D U) = _
  rw [p4Q2PZ37AYY_single_expectation 0 D U _ cs]
  unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYF_average
  simp only [p4Q2PZ37AYF_weight,neg_zero,zero_mul,Real.exp_zero,mul_one,eq]
  have p : (HaarU D).map (Function.eval i) = DH := by
    change (Measure.pi (fun _ : ↥D => DH)).map (Function.eval i) = DH
    rw [Measure.pi_map_eval]
    simp
  have t := integral_map_of_stronglyMeasurable (μ := HaarU D) (measurable_pi_apply i)
    f.continuous.stronglyMeasurable
  change (∫ g, f g ∂(HaarU D).map (Function.eval i)) = ∫ x, f (x i) ∂HaarU D at t
  rw [p] at t
  simpa using t.symm

theorem p4Q2PZ37BJR_moment (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ)
    (p : Site) (h : Cfg → ℝ) (mh : Measurable h) (ih : Integrable h μ)
    (ex : ∀ U V : Cfg, (∀ l : IE, l ≠ (p,0) → U l = V l) → h U = h V)
    (f : C(G,ℝ)) :
    (∫ U, h U * f (U (p,0)) ∂μ) = (∫ U, h U ∂μ) * (∫ g, f g ∂DH) := by
  have a := p4Q2PZ37BJA_refresh 0 μ {(p,0)} (hi _) h mh ih
    (fun U V e => ex U V fun l hl => e l (by simpa using hl))
    (⟨fun U => f (U (p,0)),f.continuous.comp (continuous_apply _)⟩ : Obs)
  refine a.trans ?_
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun U => congrArg (fun y => h U*y) (p4Q2PZ37BJR_refresh (p,0) f U)

theorem p4Q2PZ37BJR_probe :
    ∃ f : C(G,ℝ), (∫ g, f g ∂DH) = 0 ∧ 0 < ∫ g, (f g)^2 ∂DH := by
  obtain ⟨u,h⟩ := p4Q2PZ37BJC_probe
  let c := ∫ g, u g ∂DH
  let f : C(G,ℝ) := ⟨fun g => u g-c,u.continuous.sub continuous_const⟩
  have iu := u.continuous.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  refine ⟨f,?_,?_⟩
  · change (∫ g, u g-c ∂DH) = 0
    rw [integral_sub iu (integrable_const c)]
    simp [c]
  · have it := (f.continuous.pow 2).integrable_of_hasCompactSupport (μ := DH)
      (HasCompactSupport.of_compactSpace _)
    have hn : ∀ᵐ g ∂DH, 0 ≤ (f g)^2 := Eventually.of_forall fun _ => sq_nonneg _
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro e
    have eq := (integral_eq_zero_iff_of_nonneg_ae hn it).mp e.symm
    apply h c
    filter_upwards [eq] with g hg
    change (u g-c)^2 = 0 at hg
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hg)

local notation "SingleR" => (fun (w : Obs) (f : C(G,ℝ)) (p : Site) =>
  (ContinuousMap.mk (fun U => w U * f (U (p,0))) (Continuous.mul (ContinuousMap.continuous w)
    (Continuous.comp (ContinuousMap.continuous f) (continuous_apply (p,(0:Fin 4))))) : Obs))

theorem p4Q2PZ37BJR_orth (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (w : Obs) (hw : ∀ U V : Cfg, HideE U = HideE V → w U = w V)
    (f : C(G,ℝ)) (hf : (∫ g, f g ∂DH) = 0) (p : Site) :
    condExpL2 ℝ ℝ m.property (I2[μ] (SingleR w f p)) = 0 := by
  let x := I2[μ] (SingleR w f p)
  let g := condExpL2 ℝ ℝ m.property x
  have sm : AEStronglyMeasurable[m.val] (⇑g.val) μ := g.property
  obtain ⟨h,mh,eh⟩ := sm
  have k : Measurable[m.val] h := mh.measurable
  have meas : Measurable h := k.mono m.property le_rfl
  rw [space] at k
  have ih : Integrable h μ := ((Lp.memLp g.val).integrable (by norm_num)).congr eh
  have int : Integrable (fun U => w U*h U) μ :=
    ih.bdd_mul w.continuous.aestronglyMeasurable
      (show ∀ᵐ U ∂μ, ‖w U‖ ≤ ‖w‖ from Eventually.of_forall fun U => w.norm_coe_le_norm U)
  have ext (U V : Cfg) (e : ∀ l : IE, l ≠ (p,0) → U l = V l) :
      w U*h U = w V*h V := by
    have a : HideE U = HideE V := by
      funext l
      by_cases hl : l.2 = 0
      · simp [hl]
      simp only [if_neg hl,e l (fun t => hl (congrArg Prod.snd t))]
    obtain ⟨s,_,hs⟩ := k (measurableSet_singleton (h U))
    have q : U ∈ HideE ⁻¹' s := by rw [hs]; exact rfl
    have r : V ∈ HideE ⁻¹' s := by change HideE V ∈ s; rw [← a]; exact q
    rw [hs] at r
    change h V = h U at r
    rw [r,hw U V a]
  have z := p4Q2PZ37BJR_moment μ hi p _ (w.continuous.measurable.mul meas) int ext f
  rw [hf,mul_zero] at z
  have e := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property x g.val g.property
  change ⟪g.val,g.val⟫_ℝ = ⟪x,g.val⟫_ℝ at e
  have aux : ⟪x,g.val⟫_ℝ = 0 := by
    rw [MeasureTheory.L2.inner_def,← z]
    apply integral_congr_ae
    filter_upwards [eh,ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ)
      (SingleR w f p)] with U a b
    change g.val U * x U = w U*h U*f (U (p,0))
    change x U = w U*f (U (p,0)) at b
    rw [a,b]
    ring
  exact Subtype.ext (show g.val = 0 from inner_self_eq_zero.mp (e.trans aux))

theorem p4Q2PZ37BJR_inner (μ : Measure Cfg) [IsProbabilityMeasure μ] (x y : Obs) :
    ⟪I2[μ] x,I2[μ] y⟫_ℝ = ∫ U, x U*y U ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) x,
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) y] with U a b
  change (I2[μ] y) U * (I2[μ] x) U = x U * y U
  rw [a,b,mul_comm]

theorem p4Q2PZ37BJR_variance (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ)
    (w : Obs) (hw : ∀ U V : Cfg, HideE U = HideE V → w U = w V)
    (f : C(G,ℝ)) (hf : (∫ g, f g ∂DH) = 0) (S : Finset Site) :
    ‖I2[μ] (∑ p ∈ S, SingleR w f p)‖^2 =
      (S.card:ℝ) * ((∫ U, (w U)^2 ∂μ) * (∫ g, (f g)^2 ∂DH)) := by
  have inv (p : Site) (U V : Cfg) (e : ∀ l : IE, l ≠ (p,0) → U l = V l) : w U = w V := by
    apply hw
    funext l
    by_cases hl : l.2 = 0
    · simp [hl]
    simp only [if_neg hl,e l (fun t => hl (congrArg Prod.snd t))]
  rw [map_sum,← real_inner_self_eq_norm_sq,sum_inner]
  have row (p : Site) (hp : p ∈ S) :
      ⟪I2[μ] (SingleR w f p),∑ q ∈ S, I2[μ] (SingleR w f q)⟫_ℝ =
        (∫ U, (w U)^2 ∂μ) * (∫ g, (f g)^2 ∂DH) := by
    rw [inner_sum,Finset.sum_eq_single_of_mem p hp]
    · rw [p4Q2PZ37BJR_inner]
      have h := p4Q2PZ37BJR_moment μ hi p _ (w.continuous.pow 2).measurable
        (p4Q2PZ37BHD_int μ _ (w.continuous.pow 2))
        (fun U V e => congrArg (fun x : ℝ => x^2) (inv p U V e))
        (⟨fun g => (f g)^2,f.continuous.pow 2⟩ : C(G,ℝ))
      refine Eq.trans ?_ h
      apply integral_congr_ae
      filter_upwards with U
      change w U * f (U (p,0)) * (w U * f (U (p,0))) = (w U)^2*(f (U (p,0)))^2
      ring
    · intro q _ ne
      rw [p4Q2PZ37BJR_inner]
      let h := fun U : Cfg => (w U)^2*f (U (q,0))
      have ch : Continuous h := (w.continuous.pow 2).mul (f.continuous.comp (continuous_apply _))
      have a := p4Q2PZ37BJR_moment μ hi p h ch.measurable (p4Q2PZ37BHD_int μ h ch)
        (fun U V e => by
          dsimp only [h]
          rw [inv p U V e,e (q,0) (fun t => ne (congrArg Prod.fst t))]) f
      rw [hf,mul_zero] at a
      refine Eq.trans ?_ a
      apply integral_congr_ae
      filter_upwards with U
      change w U * f (U (p,0)) * (w U * f (U (q,0))) = (w U)^2*f (U (q,0))*f (U (p,0))
      ring
  rw [Finset.sum_congr rfl row,Finset.sum_const,nsmul_eq_mul]

local notation "SumR" => (fun (N : ℕ) (w : Obs) (f : C(G,ℝ)) =>
  ∑ p ∈ GridR N, SingleR w f p)

theorem p4Q2PZ37BJR_delta (N : ℕ) (w : Obs) (f : C(G,ℝ)) (z : Site)
    (T : Cfg → Cfg) (good : GoodV (ZoneZ z) T)
    (U : Cfg) (fix : w (T U) = w U) :
    SumR N w f U-SumR N w f (T U) =
      w U * ∑ p ∈ CutR N z, (f (U (p,0))-f (T U (p,0))) := by
  simp only [ContinuousMap.sum_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  symm
  have sub : CutR N z ⊆ GridR N :=
    Finset.filter_subset (fun p : Site => (p,(0:Fin 4)) ∈ ZoneZ z) (GridR N)
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · apply Finset.sum_congr rfl
    intro p _
    change w U*(f (U (p,0))-f (T U (p,0))) = w U*f (U (p,0))-w (T U)*f (T U (p,0))
    rw [fix,mul_sub]
  · intro p hp h
    have no : (p,(0:Fin 4)) ∉ ZoneZ z := fun a => h (Finset.mem_filter.mpr ⟨hp,a⟩)
    change w U*f (U (p,0))-w (T U)*f (T U (p,0)) = 0
    rw [fix,p4Q2PZ37BHE_out _ _ good U _ no,sub_self]

theorem p4Q2PZ37BJR_cancel (N : ℕ) (f : C(G,ℝ)) (z : Site)
    (hz : z ∈ Finset.univ.image (InR N)) (U V : Cfg) (ε : ℝ)
    (close : ∀ i : Ix, |f (V (AtR z i))-f (U (AtR z (FlipM i)))| < ε) :
    |∑ p ∈ CutR N z, (f (U (p,0))-f (V (p,0)))| ≤ 2*ε := by
  obtain ⟨i,ne,e⟩ := p4Q2PZ37BJR_inside N z hz
  have a := close i
  have b := close (FlipM i)
  have flip : ∀ j : Ix, FlipM (FlipM j) = j := by decide +kernel
  rw [flip] at b
  have h (j : Ix) : ((AtR z j).1,(0:Fin 4)) = AtR z j :=
    Prod.ext rfl ((show ∀ l : Ix, (MidZ l).2 = 0 by decide +kernel) j).symm
  rw [e,Finset.sum_pair ne,h,h]
  obtain ⟨a₁,a₂⟩ := abs_lt.mp a
  obtain ⟨b₁,b₂⟩ := abs_lt.mp b
  exact abs_le.mpr ⟨by linarith only [a₂,b₂],by linarith only [a₁,b₁]⟩

theorem p4Q2PZ37BJR_cost (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (T : Cfg → Cfg) (qm : Measure.QuasiMeasurePreserving T μ μ)
    (P : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (rep : ∀ x, ⇑(P x) =ᵐ[μ] ProjE 0 D T (⇑x))
    (w u : Obs) (K : ℝ) (bound : ∀ U, |u U-u (T U)| ≤ |w U| * (2*K)) :
    ‖I2[μ] u-P (I2[μ] u)‖^2 ≤ K^2 * ∫ U, (w U)^2 ∂μ := by
  let x := I2[μ] u
  have hx : ⇑x =ᵐ[μ] ⇑u := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) u
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,← integral_const_mul]
  change (∫ U, (x-P x : Lp ℝ 2 μ) U * (x-P x : Lp ℝ 2 μ) U ∂μ) ≤ _
  have it := (Lp.memLp (x-P x)).integrable_sq
  simp only [sq] at it
  apply integral_mono_ae it ((p4Q2PZ37BHD_int μ _ (w.continuous.pow 2)).const_mul _)
  filter_upwards [Lp.coeFn_sub x (P x),hx,qm.ae hx,rep x] with U s a b e
  have one : RatioX 0 D T U = 1 := by
    change IW 0 D (T U)/IW 0 D U = 1
    simp [p4Q2PZ37AYF_weight]
  change P x U = (x U + RatioX 0 D T U*x (T U))/(1+RatioX 0 D T U) at e
  change (x-P x : Lp ℝ 2 μ) U * (x-P x : Lp ℝ 2 μ) U ≤ K^2*(w U)^2
  rw [s,Pi.sub_apply,e,one,a,b]
  have h := pow_le_pow_left₀ (abs_nonneg _) (bound U) 2
  rw [sq_abs,mul_pow,sq_abs] at h
  linarith only [h]

theorem p4Q2PZ37BJR_bound (N : ℕ) (ε : ℝ) (w : Obs) (f : C(G,ℝ))
    (hw : ∀ U V : Cfg, HideE U = HideE V → w U = w V)
    (A : Cfg → Cfg)
    (close : ∀ U, w U ≠ 0 → ∀ z ∈ Finset.univ.image (InR N), ∀ i : Ix,
        |f (JumpZ z A U (AtR z i))-f (U (AtR z (FlipM i)))| < ε)
    (z : Site) (good : GoodV (ZoneZ z) (JumpZ z A)) (U : Cfg) :
    |SumR N w f U-SumR N w f (JumpZ z A U)| ≤ |w U| *
      (2*(ite (z ∈ Finset.univ.image (InR N)) ε (ite (z ∈ Finset.univ.image (OutR N)) ‖f‖ 0))) := by
  let T := JumpZ z A
  have h : w (T U) = w U := by
    apply hw
    funext l
    by_cases hl : l.2 = 0
    · simp [hl]
    simp only [if_neg hl]
    exact p4Q2PZ37BHE_out _ _ good U l (fun t => hl (p4Q2PZ37BJD_zone _ _ t).1)
  rw [p4Q2PZ37BJR_delta N w f z T good U h,abs_mul]
  by_cases zero : w U = 0
  · rw [zero,abs_zero,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split
  next hz => exact p4Q2PZ37BJR_cancel N f z hz U _ ε (close U zero z hz)
  next hn =>
    split
    next ho =>
      obtain ⟨p,e⟩ := p4Q2PZ37BJR_rim N z ho
      rw [e,Finset.sum_singleton,two_mul]
      exact (abs_sub _ _).trans (add_le_add (by simpa using f.norm_coe_le_norm (U (p,0)))
        (by simpa using f.norm_coe_le_norm (T U (p,0))))
    next ho =>
      have e : CutR N z = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨a,b⟩ := Finset.mem_filter.mp hp
        exact ho ((p4Q2PZ37BJR_cover N z p ⟨((p4Q2PZ37BJR_grid N).2 p).mp a,b⟩).resolve_left hn)
      rw [e,Finset.sum_empty,abs_zero,mul_zero]

theorem p4Q2PZ37BJR_sum (F I B : Finset Site) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (g : Site → ℝ)
    (bound : ∀ z, g z ≤ ite (z ∈ I) a (ite (z ∈ B) b 0)) :
    (∑ z ∈ F, g z) ≤ (I.card:ℝ)*a+(B.card:ℝ)*b := by
  have aux (S : Finset Site) (c : ℝ) (hc : 0 ≤ c) :
      (∑ z ∈ F, ite (z ∈ S) c 0) ≤ (S.card:ℝ)*c := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hc
    exact_mod_cast Finset.card_le_card (show F.filter (fun z => z ∈ S) ⊆ S from
      fun z h => (Finset.mem_filter.mp h).2)
  apply le_trans _ (add_le_add (aux I a ha) (aux B b hb))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  apply (bound z).trans
  split_ifs <;> linarith

theorem p4Q2PZ37BJR_scale (γ V K : ℝ) (hg : 0 < γ) (hv : 0 < V) :
    ∃ (N : ℕ) (ε : ℝ), 0 < N ∧ 0 < ε ∧
      ((Finset.univ.image (InR N)).card:ℝ)*ε^2+
      ((Finset.univ.image (OutR N)).card:ℝ)*K^2 < γ*((GridR N).card:ℝ)*V := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((3+6*K^2)/(γ*V))
  have p : 0 < (N:ℝ) := lt_trans (by positivity) hN
  have n : 0 < N := by exact_mod_cast p
  refine ⟨N,1/(N:ℝ),n,by positivity,?_⟩
  rw [(p4Q2PZ37BJR_count N).1,(p4Q2PZ37BJR_count N).2.1,(p4Q2PZ37BJR_grid N).1]
  push_cast
  have d : ((N-1:ℕ):ℝ) ≤ (N:ℝ)^2 := by
    have l : ((N-1:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.sub_le N 1
    have u : (1:ℝ) ≤ N := by exact_mod_cast n
    nlinarith
  have e := mul_lt_mul_of_pos_right ((div_lt_iff₀ (mul_pos hg hv)).mp hN) (sq_pos_of_pos p)
  have a : 3*((N-1:ℕ):ℝ)*(N:ℝ)^2*(1/(N:ℝ))^2 = 3*((N-1:ℕ):ℝ) := by
    field_simp
  linarith only [a,e,d]

theorem p4Q2PZ37BJR_trial (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (good : ∀ z, GoodV (ZoneZ z) (JumpZ z A))
    (qm : ∀ z, Measure.QuasiMeasurePreserving (JumpZ z A) μ μ)
    (P : Site → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (rep : ∀ z x, ⇑(P z x) =ᵐ[μ] ProjE 0 (ZoneZ z) (JumpZ z A) (⇑x))
    (γ : ℝ) (hg : 0 < γ) :
    ∃ (x : Lp ℝ 2 μ) (M : ℝ), condExpL2 ℝ ℝ m.property x = 0 ∧ x ≠ 0 ∧
      (∀ F : Finset Site, (∑ z ∈ F, ‖x-P z x‖^2) ≤ M) ∧ M < γ*‖x‖^2 := by
  obtain ⟨f,hf,hv⟩ := p4Q2PZ37BJR_probe
  let V := ∫ g, (f g)^2 ∂DH
  obtain ⟨N,ε,_,he,scale⟩ := p4Q2PZ37BJR_scale γ V ‖f‖ hg hv
  let I := Finset.univ.image (InR N)
  let B := Finset.univ.image (OutR N)
  obtain ⟨w,one,hw,close⟩ := p4Q2PZ37BJR_window A ha act f I ε he
  let W := ∫ U, (w U)^2 ∂μ
  have hp : 0 < W := by
    have nn : ∀ᵐ U ∂μ, 0 ≤ (w U)^2 := Eventually.of_forall fun _ => sq_nonneg _
    refine lt_of_le_of_ne (integral_nonneg_of_ae nn) ?_
    intro e
    have a := (integral_eq_zero_iff_of_nonneg_ae nn (p4Q2PZ37BHD_int μ _ (w.continuous.pow 2))).mp e.symm
    have q := p4Q2PZ37BIJ_full 0 μ hi {U | (w U)^2 = 0}
      (isClosed_eq (w.continuous.pow 2) continuous_const) a 1
    change (w 1)^2 = 0 at q
    rw [one,one_pow] at q
    exact one_ne_zero q
  let u : Obs := SumR N w f
  let x := I2[μ] u
  let M := (I.card:ℝ)*(ε^2*W)+(B.card:ℝ)*(‖f‖^2*W)
  have strict : M < γ*‖x‖^2 := by
    change M < γ*‖I2[μ] (SumR N w f)‖^2
    rw [p4Q2PZ37BJR_variance μ hi w hw f hf]
    have h := mul_lt_mul_of_pos_right scale hp
    change (I.card:ℝ)*(ε^2*W)+(B.card:ℝ)*(‖f‖^2*W) < γ*((GridR N).card*(W*V))
    change ((I.card:ℝ)*ε^2+(B.card:ℝ)*‖f‖^2)*W < γ*((GridR N).card:ℝ)*V*W at h
    linarith only [h]
  refine ⟨x,M,?_,?_,?_,strict⟩
  · change condExpL2 ℝ ℝ m.property (I2[μ] (∑ p ∈ GridR N, SingleR w f p)) = 0
    rw [map_sum,map_sum]
    exact Finset.sum_eq_zero fun p _ => p4Q2PZ37BJR_orth μ hi m space w hw f hf p
  · intro e
    rw [e,norm_zero] at strict
    have nn : 0 ≤ M := by dsimp only [M]; positivity
    linarith
  intro F
  apply p4Q2PZ37BJR_sum F I B (ε^2*W) (‖f‖^2*W) (by positivity) (by positivity)
  intro z
  have q := p4Q2PZ37BJR_cost μ (ZoneZ z) (JumpZ z A) (qm z) (P z) (rep z) w u
    (ite (z ∈ I) ε (ite (z ∈ B) ‖f‖ 0)) (p4Q2PZ37BJR_bound N ε w f hw A close z (good z))
  change ‖x-P z x‖^2 ≤ (ite (z ∈ I) ε (ite (z ∈ B) ‖f‖ 0))^2 * W at q
  split_ifs at q ⊢ <;> simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using q

theorem p4Q2PZ37BJR_actual (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ) :
    ∃ (m : Set.Iic (inferInstance : MeasurableSpace Cfg)) (A : Cfg → Cfg)
      (P : Site → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ),
      m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
      GoodV SixZ A ∧ (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ z x, ⇑(P z x) =ᵐ[μ] ProjE 0 (ZoneZ z) (JumpZ z A) (⇑x)) ∧
      (∀ z x, P z (P z x) = P z x) ∧ (∀ z x y, ⟪P z x,y⟫_ℝ = ⟪x,P z y⟫_ℝ) ∧
      (∀ y, (∀ z, P z y = y) ↔ (condExpL2 ℝ ℝ m.property y).val = y) ∧
      ∀ γ : ℝ, 0 < γ → ∃ (x : Lp ℝ 2 μ) (M : ℝ), condExpL2 ℝ ℝ m.property x = 0 ∧
        x ≠ 0 ∧ (∀ F : Finset Site, (∑ z ∈ F, ‖x-P z x‖^2) ≤ M) ∧ M < γ*‖x‖^2 := by
  obtain ⟨m,A,_,T₀,space,ha,act,_,inv₀,cover,_,_⟩ := p4Q2PZ37BJA_actual 0 (by norm_num) μ hi
  have ia : Function.Involutive A := by
    obtain ⟨i,e⟩ := cover 0
    have u : T₀ i = A := by funext U; simpa only [sub_zero] using e U
    rw [← u]
    exact inv₀ i
  let z : ℕ ≃ Site := Classical.choice (inferInstance : Nonempty (ℕ ≃ Site))
  let D := fun i => ZoneZ (z i)
  let T := fun i => JumpZ (z i) A
  have good (i : ℕ) : GoodV (D i) (T i) := by
    have h := p4Q2PZ37BIJ_translate SixZ (z i) A ha ia
    simp only [neg_neg,← sub_eq_add_neg] at h
    exact h.1
  have inv (i : ℕ) : Function.Involutive (T i) := by
    obtain ⟨j,e⟩ := cover (z i)
    have eq : T i = T₀ j := by
      funext U
      have h := e (fun l => U (l.1+z i,l.2))
      simp only [sub_add_cancel] at h
      exact h.symm
    rw [eq]
    exact inv₀ j
  obtain ⟨P,rep,idem,sym,fixed,_⟩ := p4Q2PZ37BIE_family 0 μ hi D T good inv
  have qm (i : ℕ) : Measure.QuasiMeasurePreserving (T i) μ μ := by
    refine ⟨(good i).1.measurable,?_⟩
    rw [p4Q2PZ37BHE_map 0 μ hi _ _ (good i) (inv i)]
    exact withDensity_absolutelyContinuous _ _
  have hid (i : ℕ) (U : Cfg) : HideE (T i U) = HideE U := by
    funext l
    by_cases h : l.2 = 0
    · simp [h]
    simp only [if_neg h]
    exact p4Q2PZ37BHE_out _ _ (good i) U l (fun t => h (p4Q2PZ37BJD_zone _ _ t).1)
  have pk : ∀ x, (∀ i, P i x = x) → condExpL2 ℝ ℝ m.property x = 0 → x = 0 :=
    by
      intro x fx
      refine p4Q2PZ37BJA_kernel 0 (by norm_num) μ hi A ha ia act x ?_ m space
      intro w
      obtain ⟨i,rfl⟩ := z.surjective w
      exact (fixed i x).mp (fx i)
  have spatial (i : ℕ) (g : lpMeas ℝ ℝ m.val 2 μ) : P i g.val = g.val :=
    (fixed i _).mpr (p4Q2PZ37BJA_hidden μ m space (T i) (qm i) (hid i) g)
  have cls := (p4Q2PZ37BIC_L2 μ m P spatial).mpr pk
  let Q := fun a : Site => P (z.symm a)
  have r (a : Site) (x : Lp ℝ 2 μ) :
      ⇑(Q a x) =ᵐ[μ] ProjE 0 (ZoneZ a) (JumpZ a A) (⇑x) := by
    obtain ⟨i,rfl⟩ := z.surjective a
    dsimp only [Q]
    rw [z.symm_apply_apply]
    exact rep i x
  refine ⟨m,A,Q,space,ha,act,r,fun a => idem (z.symm a),fun a => sym (z.symm a),?_,
    p4Q2PZ37BJR_trial μ hi m space A ha act (z.surjective.forall.mpr good)
      (z.surjective.forall.mpr qm) Q r⟩
  intro y
  rw [← cls y]
  constructor
  · intro hy i
    have e := hy (z i)
    dsimp only [Q] at e
    rw [z.symm_apply_apply] at e
    exact e
  exact fun hy a => hy (z.symm a)

theorem p4Q2PZ37BJR_gauge (φ : G → ℝ) (conj : ∀ h x : G, φ (h*x*h⁻¹) = φ x)
    (h k x y : G) : φ ((h*x*k⁻¹)*(h*y*k⁻¹)⁻¹) = φ (x*y⁻¹) := by
  rw [show (h*x*k⁻¹)*(h*y*k⁻¹)⁻¹ = h*(x*y⁻¹)*h⁻¹ by group,conj]

theorem p4Q2PZ37BJR_restrict {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Site → H →ₗ[ℝ] H) (L : H →ₗ[ℝ] H)
    (comm : ∀ z v, L (P z v) = P z (L v)) (small : ∀ v, ‖L v‖ ≤ ‖v‖)
    (x : H) (F : Finset Site) (γ : ℝ) (gap : γ*‖L x‖^2 ≤ ∑ z ∈ F, ‖L x-P z (L x)‖^2) :
    γ*‖L x‖^2 ≤ ∑ z ∈ F, ‖x-P z x‖^2 := by
  refine gap.trans (Finset.sum_le_sum fun z _ => ?_)
  rw [← comm,← map_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (small _) 2

theorem p4Q2PZ37BJR_beta (b : ℝ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (f : Cfg → ℝ) (U : Cfg) (S : Finset ℕ) :
    (∑ i ∈ S, |ProjE b (D i) (T i) f U-ProjE 0 (D i) (T i) f U|) ≤
    |b| * ∑ i ∈ S, |Act (Inc (D i)) (T i U)-Act (Inc (D i)) U| * |f (T i U)-f U| := by
  refine (p4Q2PZ37BJQ_total b D T f U S).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [p4Q2PZ37AYF_weight,p4Q2PZ37AYF_weight,Real.log_exp,Real.log_exp,← mul_sub,abs_mul,abs_neg,mul_assoc]

theorem p4Q2PZ37BJR_coeff (b : ℝ) (D : Finset IE) (U : ℕ → Cfg)
    (t : ℕ → ℝ) (mono : ∀ i, t (i+1) ≤ t i) (a : ℕ → ℕ → ℝ)
    (ha : ∀ i j, |a i j| ≤ 1) (i j : ℕ) :
    2*(|a i j*(t i-t (i+1))*(t j-t (j+1))/(2*IW b D (U i))| * IW b D (U i)) ≤
      (t i-t (i+1))*(t j-t (j+1)) := by
  have p : 0 < IW b D (U i) := Real.exp_pos _
  have x := sub_nonneg.mpr (mono i)
  have y := sub_nonneg.mpr (mono j)
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*IW b D (U i)),abs_mul,abs_mul,
    abs_of_nonneg x,abs_of_nonneg y]
  have h := mul_le_mul_of_nonneg_right (ha i j) (mul_nonneg x y)
  field_simp
  linarith only [h]

theorem p4Q2PZ37BJR_tuned (a F : ℕ → ℝ) (b : ℕ → ℝ) (C E : ℝ)
    (ha : ∀ n, 0 < a n) (hc : 0 ≤ C) (hb : ∀ n, |b n| ≤ 1/6912)
    (data : ∀ᶠ n in atTop, ∃ (u : ℕ → ℝ) (v : ℕ → Fin 6 → ℝ) (d L k N : ℕ) (r : ℝ)
        (D : Finset IE) (U : ℕ → Cfg) (A : ℕ → ℕ → ℝ) (t : ℕ → ℝ) (W : ℝ),
      u 0 ≤ E ∧ 0 ≤ E ∧ (∀ m, u (m+1) ≤ ∑ j, v m j) ∧
      (∀ m, 0 ≤ u m) ∧ (∀ m j, v m j ≤ 72*|b n| * u m) ∧
      (1/16:ℝ)^d ≤ a n*(15/16) ∧
      (k:ℝ)*Real.log 4 + Real.log (1/a n) ≤ N*r ∧
      (∀ i, 0 ≤ t i) ∧ (∀ i, t (i+1) ≤ t i) ∧
      (∀ i j, |A i j| ≤ 1) ∧
      (t 0)^2 ≤ W*6^k ∧
      W ≤ 2*C*(2/3:ℝ)^k * Real.exp (-(N*r)) ∧
      (∀ᶠ l in atTop, |F n - ( ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, (A i j*(t i-t (i+1))*(t j-t (j+1))/(2*IW (b n) D (U i))) * (IW (b n) D (U i)*
        (1-2/(1+IW (b n) D (U j)/IW (b n) D (U i)))))| ≤ ∑ j ∈ Finset.range L, u (d+j))) :
    ∀ᶠ n in atTop, |F n| ≤ a n*(C+E) := by
  apply p4Q2PZ37BJQ_tuned a F b C E ha hc hb
  filter_upwards [data] with n hn
  obtain ⟨u,v,d,L,k,N,r,D,U,A,t,W,init,en,step,pos,branch,depth,energy,
    ht,mono,dom,cap,bd,tail⟩ := hn
  exact ⟨u,v,d,L,k,N,r,D,U,
    fun i j => A i j*(t i-t (i+1))*(t j-t (j+1))/(2*IW (b n) D (U i)),t,W,
    init,en,step,pos,branch,depth,energy,ht,mono,
    p4Q2PZ37BJR_coeff (b n) D U t mono A dom,cap,bd,tail⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_code
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_tile
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_arm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_hit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_grid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_end
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_inside
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_rim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_flat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_open
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_refresh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_probe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_orth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_inner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_delta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_actual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_beta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_coeff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJR_tuned
