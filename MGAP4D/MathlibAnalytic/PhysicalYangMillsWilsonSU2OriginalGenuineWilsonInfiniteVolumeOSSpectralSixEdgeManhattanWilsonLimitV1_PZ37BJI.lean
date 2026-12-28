import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralResidualDensityDualTransferV1_PZ37BJH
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
local instance bjiProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BJI_triangle (z w u : Site) :
    TaxiI z u ≤ TaxiI z w + TaxiI w u := by
  have t (d : Fin 4) : (z d-u d).natAbs ≤ (z d-w d).natAbs + (w d-u d).natAbs := by
    have cast (a b : ℤ) : ((a-b).natAbs : ℝ) = dist (a : ℝ) (b : ℝ) := by
      rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Real.dist_eq]
    have h := dist_triangle (z d : ℝ) (w d : ℝ) (u d : ℝ)
    rw [← cast,← cast,← cast] at h
    exact_mod_cast h
  exact le_trans (add_le_add (add_le_add (t 1) (t 2)) (t 3)) (le_of_eq (by change _ = ((z 1-w 1).natAbs + (z 2-w 2).natAbs + (z 3-w 3).natAbs) + ((w 1-u 1).natAbs + (w 2-u 2).natAbs + (w 3-u 3).natAbs); ac_rfl))

theorem p4Q2PZ37BJI_sym (z w : Site) : TaxiI z w = TaxiI w z := by
  have a (i : Fin 4) : (z i-w i).natAbs = (w i-z i).natAbs := by
    have cast (a b : ℤ) : ((a-b).natAbs : ℝ) = dist (a : ℝ) (b : ℝ) := by
      rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Real.dist_eq]
    have h := dist_comm (z i : ℝ) (w i : ℝ)
    rw [← cast,← cast] at h
    exact_mod_cast h
  simp only [a 1,a 2,a 3]

theorem p4Q2PZ37BJI_zone (z : Site) (l : IE) (h : l ∈ ZoneZ z) :
    TaxiI l.1 z = 1 := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  have tab : ∀ i : Ix, ((MidZ i).1 1).natAbs + ((MidZ i).1 2).natAbs +
      ((MidZ i).1 3).natAbs = 1 := by decide +kernel
  change TaxiI ((MidZ j).1+z) z = 1
  simp only [Pi.add_apply,add_sub_cancel_right]
  exact tab j

theorem p4Q2PZ37BJI_face (p : IP) (j k : Fin 4) (a : (IR p j).2 = 0)
    (b : (IR p k).2 = 0) : TaxiI (IR p j).1 (IR p k).1 ≤ 1 := by
  have tab : ∀ q : PlanesD, q.val.2 ≠ 0 := by decide +kernel
  have d := tab p.2
  have ends (i : Fin 4) (h : (IR p i).2 = 0) :
      (IR p i).1 = p.1 ∨ (IR p i).1 = p.1 + Un p.2.val.2 := by
    fin_cases i <;> simp [integerHypercubicPlaquetteBoundaryEdge,
      integerHypercubicPlaquetteFirstAxis,integerHypercubicPlaquetteSecondAxis,
      integerHypercubicShift,d] at h ⊢
  have unit (i : Fin 4) : TaxiI (p.1 + Un i) p.1 ≤ 1 := by
    have cancel (x y : ℤ) : x+y-x = y := by omega
    simp only [Pi.add_apply,cancel]
    revert i
    decide +kernel
  rcases ends j a with u|u <;> rcases ends k b with v|v <;> rw [u,v]
  · simp
  · rw [p4Q2PZ37BJI_sym]; exact unit _
  · exact unit _
  · simp

theorem p4Q2PZ37BJI_weight (b : ℝ) (z w : Site) (ne : 3 < TaxiI z w)
    (T : Cfg → Cfg) (ht : GoodV (ZoneZ w) T) (U : Cfg) :
    IW b (ZoneZ z) (T U) = IW b (ZoneZ z) U := by
  have e : Act (Inc (ZoneZ z)) (T U) = Act (Inc (ZoneZ z)) U := by
    unfold p4Q2PZ37AYE_action
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨l,hl,j,hj⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
    subst l
    have h (k : Fin 4) : T U (IR p k) = U (IR p k) := by
      apply p4Q2PZ37BHE_out _ _ ht
      intro mem
      have a := p4Q2PZ37BJI_zone z _ hl
      have c := p4Q2PZ37BJI_zone w _ mem
      have f := p4Q2PZ37BJI_face p j k (p4Q2PZ37BJD_zone z _ hl).1
        (p4Q2PZ37BJD_zone w _ mem).1
      rw [p4Q2PZ37BJI_sym] at a
      exact (not_le.mpr ne) ((p4Q2PZ37BJI_triangle z (IR p j).1 w).trans
        ((add_le_add le_rfl (p4Q2PZ37BJI_triangle (IR p j).1 (IR p k).1 w)).trans
          (by rw [a,c]; omega)))
    simp only [p4Q2PZ37AYE_holonomy,h]
  unfold p4Q2PZ37AYF_weight
  rw [e]

theorem p4Q2PZ37BJI_commute (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (z w : Site) (ne : 3 < TaxiI z w)
    (hz : GoodV (ZoneZ z) (JumpZ z A)) (hw : GoodV (ZoneZ w) (JumpZ w A)) (U : Cfg) :
    JumpZ z A (JumpZ w A U) = JumpZ w A (JumpZ z A U) := by
  have sep (l : IE) (a : l ∈ ZoneZ z) (c : l ∈ ZoneZ w) : False :=
    by
      have u := p4Q2PZ37BJI_zone z l a
      have v := p4Q2PZ37BJI_zone w l c
      rw [p4Q2PZ37BJI_sym] at u
      exact (not_le.mpr ne) ((p4Q2PZ37BJI_triangle z l.1 w).trans (by rw [u,v]; decide))
  have off (p : Site) (h : GoodV (ZoneZ p) (JumpZ p A)) (l : IE) (e : l.2 ≠ 0) :
      JumpZ p A U l = U l :=
    p4Q2PZ37BHE_out _ _ h U l (fun a => e (p4Q2PZ37BJD_zone _ _ a).1)
  funext l
  by_cases a : l ∈ ZoneZ z
  · refine Eq.trans ?_ (p4Q2PZ37BHE_out _ _ hw (JumpZ z A U) l (sep l a)).symm
    exact p4Q2PZ37BJD_local A ha act z U (JumpZ w A U) (off w hw)
      (fun e m => p4Q2PZ37BHE_out _ _ hw U e (sep e m)) l a
  refine Eq.trans (p4Q2PZ37BHE_out _ _ hz (JumpZ w A U) l a) ?_
  by_cases c : l ∈ ZoneZ w
  · exact (p4Q2PZ37BJD_local A ha act w U (JumpZ z A U) (off z hz)
      (fun e m => p4Q2PZ37BHE_out _ _ hz U e (fun k => sep e k m)) l c).symm
  exact (p4Q2PZ37BHE_out _ _ hw U l c).trans
    ((p4Q2PZ37BHE_out _ _ hw (JumpZ z A U) l c).trans (p4Q2PZ37BHE_out _ _ hz U l a)).symm

theorem p4Q2PZ37BJI_preserve (b : ℝ) (μ : Measure Cfg)
    (z w : Site) (ne : 3 < TaxiI z w) (T S : Cfg → Cfg)
    (hs : GoodV (ZoneZ w) S) (comm : ∀ U, T (S U) = S (T U))
    (qt : Measure.QuasiMeasurePreserving T μ μ) (qs : Measure.QuasiMeasurePreserving S μ μ)
    (x y : Lp ℝ 2 μ) (f : ∀ᵐ U ∂μ, x (S U) = x U)
    (rep : ⇑y =ᵐ[μ] ProjE b (ZoneZ z) T (⇑x)) : ∀ᵐ U ∂μ, y (S U) = y U := by
  filter_upwards [rep,qs.ae rep,f,qt.ae f] with U a c d t
  have e : RatioX b (ZoneZ z) T (S U) = RatioX b (ZoneZ z) T U := by
    change IW b (ZoneZ z) (T (S U))/IW b (ZoneZ z) (S U) = _
    rw [comm,p4Q2PZ37BJI_weight b z w ne S hs,p4Q2PZ37BJI_weight b z w ne S hs]
  refine c.trans (Eq.trans ?_ a.symm)
  change (x (S U)+RatioX b (ZoneZ z) T (S U)*x (T (S U)))/(1+RatioX b (ZoneZ z) T (S U)) = _
  rw [e,comm,t,d]

theorem p4Q2PZ37BJI_count (z : ℕ ≃ Site) (F : Finset ℕ) (i : ℕ) :
    (F.filter (fun j => AdjI (z i) (z j))).card ≤ 62 := by
  let N := F.filter (fun j => AdjI (z i) (z j))
  let offset := fun (j : ℕ) (d : Fin 4) => (z i d-z j d+3).toNat
  let code := fun j => 49*offset j 1 + 7*offset j 2 + offset j 3
  let cost := fun a : ℕ => a-3+(3-a)
  let B := (Finset.range 343).filter fun n =>
    n ≠ 171 ∧ cost (n/49) + cost (n/7%7) + cost (n%7) ≤ 3
  have card : B.card = 62 := by unfold B cost; decide +kernel
  have digit (a : ℤ) (h : a.natAbs ≤ 3) :
      (a+3).toNat < 7 ∧ cost ((a+3).toNat) = a.natAbs ∧
      (((a+3).toNat : ℤ) = a+3) := by unfold cost; omega
  have spec (j : ℕ) (hj : j ∈ N) :
      code j ∈ B ∧ z i 0 = z j 0 ∧
      ((code j/49 : ℕ) : ℤ) = z i 1-z j 1+3 ∧
      ((code j/7%7 : ℕ) : ℤ) = z i 2-z j 2+3 ∧
      ((code j%7 : ℕ) : ℤ) = z i 3-z j 3+3 := by
    obtain ⟨t,ne,h⟩ := (Finset.mem_filter.mp hj).2
    change (z i 1-z j 1).natAbs + (z i 2-z j 2).natAbs + (z i 3-z j 3).natAbs ≤ 3 at h
    obtain ⟨a,b,c⟩ := digit (z i 1-z j 1) (by omega)
    obtain ⟨e,f,g⟩ := digit (z i 2-z j 2) (by omega)
    obtain ⟨u,v,w⟩ := digit (z i 3-z j 3) (by omega)
    have num : code j < 343 ∧ code j/49 = offset j 1 ∧ code j/7%7 = offset j 2 ∧
        code j%7 = offset j 3 := by
      unfold code offset
      omega
    obtain ⟨lt,r,s,k⟩ := num
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,?_,?_⟩,t,?_,?_,?_⟩
    · intro eq
      rw [eq] at r s k
      norm_num at r s k
      unfold offset at r s k
      apply ne
      funext d
      fin_cases d
      · exact t
      · change z i 1 = z j 1; omega
      · change z i 2 = z j 2; omega
      · change z i 3 = z j 3; omega
    · rw [r,s,k]; unfold offset; rw [b,f,v]; exact h
    · rw [r]; exact c
    · rw [s]; exact g
    · rw [k]; exact w
  have inj : Set.InjOn code (↑N : Set ℕ) := by
    intro j hj k hk eq
    obtain ⟨_,a,b,c,d⟩ := spec j hj
    obtain ⟨_,e,f,g,h⟩ := spec k hk
    rw [eq] at b c d
    apply z.injective
    funext l
    fin_cases l
    · exact a.symm.trans e
    · change z j 1 = z k 1; omega
    · change z j 2 = z k 2; omega
    · change z j 3 = z k 3; omega
  change N.card ≤ 62
  rw [← Finset.card_image_of_injOn inj,← card]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
  exact (spec j hj).1

theorem p4Q2PZ37BJI_angle {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z) (i j : ℕ) (v : H) :
    ⟪v-P i v,v-P j v⟫_ℝ = ‖(v-P i v)-P j (v-P i v)‖^2 +
      ⟪v-P i v,P i (P j v)-P j (P i v)⟫_ℝ := by
  let r := v-P i v
  have kill : P i r = 0 := by unfold r; rw [map_sub,idem,sub_self]
  have off (u : H) : ⟪r,P i u⟫_ℝ = 0 := by rw [← sym,kill,inner_zero_left]
  have e : ‖r-P j r‖^2 = ⟪r,r-P j r⟫_ℝ := by
    have h : ⟪P j r,r-P j r⟫_ℝ = 0 := by
      rw [sym,map_sub,idem,sub_self,inner_zero_right]
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,h,sub_zero]
  change ⟪r,v-P j v⟫_ℝ = ‖r-P j r‖^2 + ⟪r,P i (P j v)-P j (P i v)⟫_ℝ
  have t : r-P j r = (v-P j v)-(P i v-P j (P i v)) := by unfold r; rw [map_sub]; abel
  rw [e,t,inner_sub_right r (P i (P j v)),off,inner_sub_right r (v-P j v),
    inner_sub_right r (P i v),off]
  ring

theorem p4Q2PZ37BJI_transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    [CompleteSpace H] (z : ℕ ≃ Site)
    (comm : ∀ i j, ¬ AdjI (z i) (z j) → ∀ y, P i (P j y) = P j (P i y))
    (x : H) (orth : ∀ y, (∀ i, P i y = y) → ⟪y,x⟫_ℝ = 0)
    (δ : ℝ) (pos : 0 < δ)
    (data : ∀ (n : ℕ) (v : H), ∃ w : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ w i j) ∧
      (∀ i ∈ Finset.range n, (∑ j ∈ Finset.range n with AdjI (z i) (z j), w i j) ≤ 1-δ) ∧
      ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, AdjI (z i) (z j) →
        -(w i j * ‖v-P i v‖^2 + w j i * ‖v-P j v‖^2) ≤
          2*⟪v-P i v,P i (P j v)-P j (P i v)⟫_ℝ)
    (M : ℝ) (cap : ∀ F : Finset ℕ, (∑ i ∈ F, ‖x-P i x‖^2) ≤ M) : δ*‖x‖^2 ≤ M := by
  refine p4Q2PZ37BJH_gap P sym idem x orth δ pos ?_ M cap
  intro n v
  obtain ⟨w,nn,rows,loss⟩ := data n v
  let a := fun i j => if AdjI (z i) (z j) then w i j else 0
  have non (i j : ℕ) : 0 ≤ a i j := by
    unfold a
    split_ifs
    · exact nn i j
    · exact le_rfl
  refine p4Q2PZ37BJH_budget _ (fun i => v-P i v) δ a ?_ (fun i _ => non i i) ?_
  · intro i hi
    simpa only [Finset.sum_filter,a] using rows i hi
  intro i hi j hj _
  by_cases e : AdjI (z i) (z j)
  · have f : AdjI (z j) (z i) := by
      refine ⟨e.1.symm,Ne.symm e.2.1,?_⟩
      rw [p4Q2PZ37BJI_sym]
      exact e.2.2
    rw [p4Q2PZ37BJI_angle P sym idem i j v]
    simp only [a,if_pos e,if_pos f]
    exact (loss i hi j hj e).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg _)) (by norm_num))
  rw [p4Q2PZ37BJG_positive P sym idem i j (comm i j e) v]
  exact le_trans (neg_nonpos.mpr (add_nonneg (mul_nonneg (non i j) (sq_nonneg _))
    (mul_nonneg (non j i) (sq_nonneg _)))) (by positivity)

theorem p4Q2PZ37BJI_actual (b : ℝ) (hb : |b| < 1/72) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ (m : Set.Iic (inferInstance : MeasurableSpace Cfg)) (A : Cfg → Cfg)
      (z : ℕ ≃ Site) (P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ),
      m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
      GoodV SixZ A ∧ (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ i f, ⇑(P i f) =ᵐ[μ] ProjE b (ZoneZ (z i)) (JumpZ (z i) A) (⇑f)) ∧
      (∀ i f, P i (P i f) = P i f) ∧ (∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ) ∧
      (∀ i j, ¬ AdjI (z i) (z j) → ∀ y, P i (P j y) = P j (P i y)) ∧
      (∀ F i, (Finset.filter (fun j => AdjI (z i) (z j)) F).card ≤ 62) ∧
      ∀ x : Lp ℝ 2 μ, condExpL2 ℝ ℝ m.property x = 0 →
        ∀ y, (∀ i, P i y = y) → ⟪y,x⟫_ℝ = 0 := by
  obtain ⟨m,A,_,T₀,space,ha,act,_,inv₀,cover,_,_⟩ := p4Q2PZ37BJA_actual b hb μ hi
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
  obtain ⟨P,rep,idem,sym,fixed,_⟩ := p4Q2PZ37BIE_family b μ hi D T good inv
  have qm (i : ℕ) : Measure.QuasiMeasurePreserving (T i) μ μ := by
    refine ⟨(good i).1.measurable,?_⟩
    rw [p4Q2PZ37BHE_map b μ hi _ _ (good i) (inv i)]
    exact withDensity_absolutelyContinuous _ _
  have hid (i : ℕ) (U : Cfg) : HideE (T i U) = HideE U := by
    funext l
    by_cases h : l.2 = 0
    · simp [h]
    simp only [if_neg h]
    exact p4Q2PZ37BHE_out _ _ (good i) U l (fun t => h (p4Q2PZ37BJD_zone _ _ t).1)
  have time (i j : ℕ) (neq : z i 0 ≠ z j 0) (x : Lp ℝ 2 μ) : P i (P j x) = P j (P i x) := by
    have c (U : Cfg) : T i (T j U) = T j (T i U) := by
      have gi := good i
      have gj := good j
      exact p4Q2PZ37BJD_commute A ha act _ _ neq gi gj U
    refine p4Q2PZ37BJD_parallel P sym idem i j ?_ x
    intro y hy
    apply (fixed j _).mpr
    exact p4Q2PZ37BJD_preserve b μ _ _ neq _ _ (good j) c (qm i) (qm j) y _
      ((fixed j y).mp hy) (rep i y)
  have far (i j : ℕ) (neq : 3 < TaxiI (z i) (z j)) (x : Lp ℝ 2 μ) : P i (P j x) = P j (P i x) := by
    have c (U : Cfg) : T i (T j U) = T j (T i U) := by
      have gi := good i
      have gj := good j
      exact p4Q2PZ37BJI_commute A ha act _ _ neq gi gj U
    refine p4Q2PZ37BJD_parallel P sym idem i j ?_ x
    intro y hy
    apply (fixed j _).mpr
    exact p4Q2PZ37BJI_preserve b μ _ _ neq _ _ (good j) c (qm i) (qm j) y _
      ((fixed j y).mp hy) (rep i y)
  have spatial (i : ℕ) (g : lpMeas ℝ ℝ m.val 2 μ) : P i g.val = g.val :=
    (fixed i _).mpr (p4Q2PZ37BJA_hidden μ m space _ (qm i) (hid i) g)
  have pk : ∀ x, (∀ i, P i x = x) → condExpL2 ℝ ℝ m.property x = 0 → x = 0 :=
    by
      intro x fx
      refine p4Q2PZ37BJA_kernel b hb μ hi A ha ia act x ?_ m space
      intro w
      obtain ⟨i,rfl⟩ := z.surjective w
      exact (fixed i x).mp (fx i)
  have cls := (p4Q2PZ37BIC_L2 μ m P spatial).mpr pk
  have orth (x : Lp ℝ 2 μ) (q : condExpL2 ℝ ℝ m.property x = 0)
      (y : Lp ℝ 2 μ) (fy : ∀ i, P i y = y) : ⟪y,x⟫_ℝ = 0 := by
    have mem : y ∈ lpMeas ℝ ℝ m.val 2 μ := by
      rw [← (cls y).mp fy]
      exact (condExpL2 ℝ ℝ m.property y).property
    have h := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property x y mem
    rw [q] at h
    change ⟪(0 : Lp ℝ 2 μ),y⟫_ℝ = ⟪x,y⟫_ℝ at h
    rw [inner_zero_left] at h
    rw [real_inner_comm,← h]
  refine ⟨m,A,z,P,space,ha,act,rep,idem,sym,?_,p4Q2PZ37BJI_count z,orth⟩
  intro i j h
  by_cases e : z i 0 = z j 0
  · by_cases f : z i = z j
    · have eq := z.injective f
      subst j
      exact fun _ => rfl
    exact far i j (lt_of_not_ge (fun r => h ⟨e,f,r⟩))
  exact time i j e

theorem p4Q2PZ37BJI_cross (b : ℝ) (μ : Measure Cfg) (D E : Finset IE)
    (T S : Cfg → Cfg) (x y z : Lp ℝ 2 μ)
    (hy : ⇑y =ᵐ[μ] ProjE b D T (⇑x)) (hz : ⇑z =ᵐ[μ] ProjE b E S (⇑x)) :
    ⟪x-y,x-z⟫_ℝ = ∫ U, (RatioX b D T U/(1+RatioX b D T U)*(x U-x (T U))) *
      (RatioX b E S U/(1+RatioX b E S U)*(x U-x (S U))) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub x y,Lp.coeFn_sub x z,hy,hz] with U a c d e
  have h (r u v : ℝ) (p : 0 < r) : u-(u+r*v)/(1+r) = r/(1+r)*(u-v) := by
    have t : 1+r ≠ 0 := by positivity
    field_simp
    ring
  have p : 0 < RatioX b D T U := div_pos (Real.exp_pos _) (Real.exp_pos _)
  have q : 0 < RatioX b E S U := div_pos (Real.exp_pos _) (Real.exp_pos _)
  change (x-z) U * (x-y) U = _
  rw [a,c,Pi.sub_apply,Pi.sub_apply,d,e]
  change (x U-(x U+RatioX b E S U*x (S U))/(1+RatioX b E S U)) *
    (x U-(x U+RatioX b D T U*x (T U))/(1+RatioX b D T U)) = _
  rw [h _ _ _ p,h _ _ _ q,mul_comm]

theorem p4Q2PZ37BJI_degree (i j : ℕ) :
    (((i+j+1 : ℕ) : ℂ) * ((i+j).choose j : ℂ)) * (∫ g, Mv i j g ∂DH) = 1 := by
  have e := p4Q2PZ37BIV_norm i j
  have c : ((i+j).choose j : ℂ) * i.factorial * j.factorial = ((i+j).factorial : ℂ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have n : (i.factorial : ℂ)*j.factorial ≠ 0 := by positivity
  apply mul_right_cancel₀ n
  rw [Nat.factorial_succ (i+j),Nat.cast_mul,← c] at e
  rw [one_mul]
  conv_rhs => rw [← e]
  ring

theorem p4Q2PZ37BJI_square (f g : ℕ → ℕ → ℝ) (W : ℝ)
    (dom : ∀ i j, |f i j| ≤ g i j)
    (cap : ∀ n : ℕ, (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, g i j) ≤ W) :
    ∃ S : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j)
      atTop (𝓝 S) ∧ |S| ≤ W := by
  let Q := fun (u : ℕ → ℕ → ℝ) (n : ℕ) => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, u i j
  have mono (u : ℕ → ℕ → ℝ) (nn : ∀ i j, 0 ≤ u i j) : Monotone (Q u) := by
    intro m n h
    have sub := Finset.range_mono h
    exact le_trans (Finset.sum_le_sum (s := Finset.range m) (fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nn i j)))
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
        Finset.sum_nonneg fun j _ => nn i j))
  have bound (n : ℕ) : |Q f n| ≤ Q g n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => dom i j)
  let u := fun i j => f i j + g i j
  have eq (n : ℕ) : Q u n = Q f n + Q g n := by simp only [Q,u,Finset.sum_add_distrib]
  have mg := mono g (fun i j => (abs_nonneg _).trans (dom i j))
  have mu := mono u (fun i j => by
    unfold u
    linarith only [(abs_le.mp (dom i j)).1])
  have bg : BddAbove (Set.range (Q g)) := by
    refine ⟨W,?_⟩
    rintro _ ⟨n,rfl⟩
    exact cap n
  have bu : BddAbove (Set.range (Q u)) := by
    refine ⟨W+W,?_⟩
    rintro _ ⟨n,rfl⟩
    rw [eq]
    exact add_le_add ((le_abs_self _).trans ((bound n).trans (cap n))) (cap n)
  have t := (tendsto_atTop_ciSup mu bu).sub (tendsto_atTop_ciSup mg bg)
  have a : (fun n => Q u n-Q g n) = Q f := by funext n; rw [eq,add_sub_cancel_right]
  rw [a] at t
  exact ⟨_,t,le_of_tendsto t.abs (Eventually.of_forall fun n => (bound n).trans (cap n))⟩

theorem p4Q2PZ37BJI_wilson (b : ℝ) (D : Finset IE) (U : ℕ → Cfg) (c : ℕ → ℕ → ℝ)
    (W : ℝ)
    (cap : ∀ n : ℕ, (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (|c i j| * ((IW b D (U j)-IW b D (U i))^2/(IW b D (U j)+IW b D (U i))) +
       |c j i-c i j| * |IW b D (U j)*(1-2/(1+IW b D (U i)/IW b D (U j)))|)) ≤ W) :
    ∃ S : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i j *
      (IW b D (U i)*(1-2/(1+IW b D (U j)/IW b D (U i))))) atTop (𝓝 S) ∧ 2*|S| ≤ W := by
  let f := fun i j => IW b D (U i)*(1-2/(1+IW b D (U j)/IW b D (U i)))
  let q := fun i j => (IW b D (U j)-IW b D (U i))^2/(IW b D (U j)+IW b D (U i))
  let r := fun i j => c i j * (-q i j) + (c j i-c i j)*f j i
  let g := fun i j => |c i j| * q i j + |c j i-c i j| * |f j i|
  have h (i j : ℕ) : |r i j| ≤ g i j := by
    have p : 0 < IW b D (U j)+IW b D (U i) := add_pos (Real.exp_pos _) (Real.exp_pos _)
    have nn : 0 ≤ q i j := div_nonneg (sq_nonneg _) p.le
    unfold r g
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_neg,abs_of_nonneg nn,abs_mul]
  obtain ⟨R,t,_⟩ := p4Q2PZ37BJI_square r g W h cap
  let A := fun n => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i j * f i j
  have a : Tendsto A atTop (𝓝 (R/2)) := by
    apply (t.div_const 2).congr
    intro n
    have e : 2*A n = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, r i j :=
      p4Q2PZ37BJG_split b (Finset.range n) D U c
    change (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, r i j)/2 = A n
    rw [← e]
    ring
  exact ⟨_,a,p4Q2PZ37BJH_series b D U c _ W a cap⟩

theorem p4Q2PZ37BJI_tuned (a F : ℕ → ℝ) (b : ℕ → ℝ) (C E q : ℝ)
    (ha : ∀ n, 0 < a n) (hc : 0 ≤ C) (hq : 0 ≤ q) (small : 6*q < 1)
    (data : ∀ᶠ n in atTop, ∃ (u : ℕ → ℝ) (v : ℕ → Fin 6 → ℝ) (d L k N : ℕ) (r : ℝ)
        (D : Finset IE) (U : ℕ → Cfg) (c : ℕ → ℕ → ℝ) (W : ℝ),
      u 0 ≤ E ∧ 0 ≤ E ∧ (∀ m, u (m+1) ≤ ∑ j, v m j) ∧
      (∀ m j, v m j ≤ q*u m) ∧ (6*q)^d ≤ a n*(1-6*q) ∧
      (k:ℝ)*Real.log 4 + Real.log (1/a n) ≤ N*r ∧
      (∀ l : ℕ, (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, (|c i j| * ((IW (b n) D (U j)-IW (b n) D (U i))^2/
        (IW (b n) D (U j)+IW (b n) D (U i))) + |c j i-c i j| *
        |IW (b n) D (U j)*(1-2/(1+IW (b n) D (U i)/IW (b n) D (U j)))|)) ≤ W*6^k) ∧
      W ≤ 2*C*(2/3:ℝ)^k * Real.exp (-(N*r)) ∧
      (∀ᶠ l in atTop, |F n - ( ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, c i j * (IW (b n) D (U i)*
        (1-2/(1+IW (b n) D (U j)/IW (b n) D (U i)))))| ≤ ∑ j ∈ Finset.range L, u (d+j))) :
    ∀ᶠ n in atTop, |F n| ≤ a n*(C+E) := by
  apply p4Q2PZ37BJH_tuned a F b C E q ha hc hq small
  filter_upwards [data] with n h
  obtain ⟨u,v,d,L,k,N,r,D,U,c,W,h0,he,st,bd,far,cost,cap,rate,rem⟩ := h
  obtain ⟨S,lim,_⟩ := p4Q2PZ37BJI_wilson (b n) D U c _ cap
  exact ⟨u,v,d,L,k,N,r,S,D,U,c,W,h0,he,st,bd,far,cost,cap,rate,lim,
    le_of_tendsto ((tendsto_const_nhds (x := F n)).sub lim).abs rem⟩


end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_triangle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_sym
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_zone
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_preserve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_angle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_actual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJI_tuned
