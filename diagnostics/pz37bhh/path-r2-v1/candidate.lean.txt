import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGainTriangleCancellationV5_PZ37BHG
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
local instance bhhProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHH_partition (D : Finset IE) (b : ℝ) (hb : 1 ≤ b) (s : ℝ) (hs : 1 ≤ s) (A : Cfg) :
    Real.exp (-(FreeH D b s)) ≤ Av D (IW b D) A := by
  obtain ⟨hc,hn,hu,hm⟩ := p4Q2PZ37BHB_box D s hs
  have hp : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have cw := (p4Q2PZ37AYF_weight_cont b D).comp hp
  letI : IsProbabilityMeasure (HaarU D) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
    infer_instance
  have iu := hc.integrable_of_hasCompactSupport (μ := HaarU D) (HasCompactSupport.of_compactSpace _)
  change Real.exp (-(b*BoundB D s + (D.card : ℝ)*KZ s)) ≤ ∫ x, IW b D (Patch D A x) ∂HaarU D
  rw [neg_add,Real.exp_add]
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (iu.const_mul _) (cw.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (fun x => ?_)
  change Real.exp (-(b*BoundB D s))*BoxB D s x ≤ Real.exp (-b*Act (Inc D) (Patch D A x))
  rcases (hn x).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact (Real.exp_pos _).le
  rw [p4Q2PZ37BGY_action,neg_mul]
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (hu x)).trans
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BHB_trial D s hs A x h) (by linarith))))

theorem p4Q2PZ37BHH_pressure (D : Finset IE) (b : ℝ) (hb : 1 ≤ b) (s : ℝ) (hs : 1 ≤ s) (A : Cfg) :
    (∫ V, SumY (Inc D) V ∂Single b D A) ≤ FreeH D b s / b := by
  letI : IsProbabilityMeasure (HaarU D) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
    infer_instance
  have hp : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have cs : Continuous (SumY (Inc D)) := continuous_finset_sum _ (fun p _ =>
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p)))
  let f := fun x => SumY (Inc D) (Patch D A x)
  let w := fun x => IW b D (Patch D A x)
  let K := FreeH D b s
  have cw : Continuous w := (p4Q2PZ37AYF_weight_cont b D).comp hp
  have cf : Continuous f := cs.comp hp
  have iw := cw.integrable_of_hasCompactSupport (μ := HaarU D) (HasCompactSupport.of_compactSpace _)
  have ip : Integrable (fun x => f x*w x) (HaarU D) :=
    (cf.mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : Real.exp (-K) ≤ ∫ x, w x ∂HaarU D := p4Q2PZ37BHH_partition D b hb s hs A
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

theorem p4Q2PZ37BHH_dlr (D : Finset IE) (b : ℝ) (hb : 1 ≤ b) (s : ℝ) (hs : 1 ≤ s)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    (∫ U, SumY (Inc D) U ∂μ) ≤ FreeH D b s / b := by
  have cs : Continuous (SumY (Inc D)) := continuous_finset_sum _ (fun p _ =>
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p)))
  have h := p4Q2PZ37BBZ_integrate b D μ (SumY (Inc D))
    (by rw [hi D]; exact cs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hi D] at h
  rw [h.2]
  have z := integral_mono h.1 (integrable_const (FreeH D b s / b))
    (fun U => p4Q2PZ37BHH_pressure D b hb s hs U)
  rw [integral_const,probReal_univ,one_smul] at z
  exact z

theorem p4Q2PZ37BHH_local (b : ℝ) (hb : 1 ≤ b) (s : ℝ) (hs : 1 ≤ s)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (p : IP) (symm : ∀ q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ) :
    (∫ U, WE p U ∂μ) ≤ RateH b s := by
  let w := ∫ U, WE p U ∂μ
  have bp : 0 < b := by linarith
  have kn : 0 ≤ KZ s := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (by linarith) (one_le_pow₀ (by linarith)))
  by_contra! bad
  have pos : 0 < w - RateH b s := sub_pos.mpr bad
  obtain ⟨n,hn⟩ := exists_nat_gt (8/(w-RateH b s))
  have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
  obtain ⟨d,h,e⟩ := p4Q2PZ37BHC_box n (by exact_mod_cast np)
  have t : ((EdgeB (LinksC n)).card : ℝ) + 6*n^2 = 24*(n : ℝ)^3 := by exact_mod_cast e
  have z := p4Q2PZ37BHH_dlr (LinksC n) b hb s hs μ hi
  rw [integral_finset_sum _ (fun q _ => p4Q2PZ37BHC_mean μ q),
      Finset.sum_congr rfl (fun q _ => (symm q).symm),Finset.sum_const,nsmul_eq_mul] at z
  change ((Inc (LinksC n)).card : ℝ) * (∫ U, WE p U ∂μ) ≤
    (b*(((Inc (LinksC n)).card : ℝ)*(8*(1/s)^2) + 2*((EdgeB (LinksC n)).card : ℝ)) +
    ((LinksC n).card : ℝ)*KZ s)/b at z
  rw [d,h] at z
  push_cast at z
  have a := (div_lt_iff₀ pos).mp hn
  have c := mul_lt_mul_of_pos_right a (show 0 < 6*(n : ℝ)^3*b by positivity)
  have l := (le_div_iff₀ bp).mp z
  dsimp only [w] at c
  have u := mul_nonneg (show 0 ≤ 12*(n : ℝ)^3 by positivity)
    (sub_nonneg.mpr (show 8*(1/s)^2 ≤ (∫ U, WE p U ∂μ) by
      have r : 0 ≤ (2/3)*KZ s/b := by positivity
      exact le_trans (le_add_of_nonneg_right r) bad.le))
  have v : 2/3*KZ s/b*b = 2/3*KZ s := div_mul_cancel₀ _ bp.ne'
  linarith only [l,c,congrArg (fun x : ℝ => x*b) t,mul_nonneg u bp.le,
    congrArg (fun x : ℝ => 6*(n : ℝ)^4*x) v, show 0 ≤ (n : ℝ)^2*b by positivity]


theorem p4Q2PZ37BHH_log (s : ℝ) (hs : 0 < s) :
    KZ s = Real.log 2 + 4*Real.log 9 + 5*Real.log s := by
  change Real.log (2*s*(9*s)^4) = _
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hs.ne',
    Real.log_mul (by norm_num : (9:ℝ) ≠ 0) hs.ne']
  push_cast
  ring

theorem p4Q2PZ37BHH_optimal (b : ℝ) (hb : 1 ≤ b) :
    let t := Real.sqrt (24*b/5)
    1 ≤ t ∧ ∀ s : ℝ, 1 ≤ s → RateH b t ≤ RateH b s := by
  intro t
  have bp : 0 < b := by linarith
  have ht : 1 ≤ t := by
    have a := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 24*b/5 by linarith)
    rw [Real.sqrt_one] at a
    exact a
  have tp : 0 < t := zero_lt_one.trans_le ht
  have sqt : t^2 = 24*b/5 := Real.sq_sqrt (by positivity)
  refine ⟨ht,?_⟩
  intro s hs
  have sp : 0 < s := zero_lt_one.trans_le hs
  have lg := Real.log_le_sub_one_of_pos (show 0 < (t/s)^2 by positivity)
  rw [Real.log_pow,Real.log_div tp.ne' sp.ne'] at lg
  push_cast at lg
  have e (x : ℝ) (hx : 0 < x) :
      b*RateH b x = (5/3)*(t/x)^2 + (2/3)*KZ x := by
    change b*(8*(1/x)^2+(2/3)*KZ x/b) = _
    rw [div_pow t x,sqt]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ bp
  rw [e t tp,e s sp,div_self tp.ne',p4Q2PZ37BHH_log t tp,p4Q2PZ37BHH_log s sp]
  linarith only [lg]

theorem p4Q2PZ37BHH_obstacle (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg)
    [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (p : IP) (symm : ∀ q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T) :
    let J := Mom μ (CE (RatioX b D T) T (BareE b D p))
    (10/3)*Real.log b - 16 + 16/b ≤ b*(2*RateC b-J) := by
  intro J
  have bp : 0 < b := by linarith
  have hs : 1 ≤ Real.sqrt b := by simpa using Real.sqrt_le_sqrt hb
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  have cg : Continuous (BareE b D p) := cp.mul (continuous_const.sub (p4Q2PZ37BHD_Z b D).1)
  have gain := (p4Q2PZ37BHF_gain b μ hi D T ht inv (BareE b D p) cg).1
  have j : J ≤ Mom μ (BareE b D p) := by
    rw [gain]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  obtain ⟨a,c⟩ := p4Q2PZ37BHF_energy b bp.le μ D p
  have u := j.trans (a.trans (c.trans (mul_le_mul_of_nonneg_left
    (p4Q2PZ37BHH_local b hb (Real.sqrt b) hs μ hi p symm) (by norm_num))))
  have eq : b*(2*RateC b-2*RateH b (Real.sqrt b)) = (10/3)*Real.log b - 16 + 16/b := by
    change b*(2*(8*(1/b)^2+(2/3)*KZ b/b)-2*(8*(1/Real.sqrt b)^2+(2/3)*KZ (Real.sqrt b)/b)) = _
    rw [p4Q2PZ37BHH_log b bp,p4Q2PZ37BHH_log (Real.sqrt b) (Real.sqrt_pos.mpr bp),
      Real.log_sqrt bp.le,div_pow (1:ℝ) (Real.sqrt b),Real.sq_sqrt bp.le]
    field_simp
    ring
  exact eq.symm.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left u _) bp.le)

theorem p4Q2PZ37BHH_noBudget (a b J : ℕ → ℝ) (C : ℝ)
    (hb : Tendsto b atTop atTop) (small : Tendsto (fun n => b n*a n) atTop (𝓝 0))
    (gap : ∀ᶠ n in atTop, (10/3)*Real.log (b n) - 16 + 16/(b n) ≤
      b n*(2*RateC (b n)-J n)) :
    ∀ᶠ n in atTop, C*(a n)^2 < (2*RateC (b n)-J n)*(6*RateC (b n)+CA/(b n)) := by
  have lim : Tendsto (fun n => C*(b n*a n)^2) atTop (𝓝 0) := by
    simpa using (small.pow 2).const_mul C
  filter_upwards [hb.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hb).eventually (eventually_ge_atTop 6),
    lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),gap] with n hn hl h g
  let x := b n
  have xp : 0 < x := zero_lt_one.trans_le hn
  have lx : 6 ≤ Real.log x := hl
  have u : 1 ≤ x*(2*RateC x-J n) := by
    change (10/3)*Real.log x - 16 + 16/x ≤ x*(2*RateC x-J n) at g
    linarith only [lx,g,show 0 ≤ 16/x by positivity]
  have kn : 0 ≤ KZ x := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (by change 1 ≤ 2*b n; linarith) (one_le_pow₀ (by change 1 ≤ 9*b n; linarith)))
  have rn : 0 ≤ RateC x := by
    change 0 ≤ 8*(1/x)^2+(2/3)*KZ x/x
    positivity
  have ca : 1 ≤ CA := by
    change 1 ≤ 2 + 24 * Real.exp 1
    linarith only [Real.exp_pos 1]
  have v : 1 ≤ x*(6*RateC x+CA/x) := by
    rw [mul_add,mul_div_cancel₀ _ xp.ne']
    exact ca.trans (le_add_of_nonneg_left (by positivity))
  apply lt_of_mul_lt_mul_left _ (sq_nonneg x)
  change C*(x*a n)^2 < 1 at h
  calc
    _ = C*(x*a n)^2 := by unfold x; ring
    _ < 1 := h
    _ ≤ _ := (one_le_mul_of_one_le_of_one_le u v).trans_eq (by unfold x; ring)


theorem p4Q2PZ37BHH_network {α V : Type} [DecidableEq V] (S : Finset α) (A : Finset V)
    (i j : α → V) (w : α → ℝ) (cover : ∀ e ∈ S, i e ∈ A ∧ j e ∈ A) (f : V → ℝ) :
    (∑ e ∈ S, w e*(f (i e)-f (j e))) =
      ∑ z ∈ A, (∑ e ∈ S, ((if i e = z then w e else 0) -
        (if j e = z then w e else 0)))*f z := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro e he
  obtain ⟨a,b⟩ := cover e he
  simp only [sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul]
  simp [a,b,mul_sub]

theorem p4Q2PZ37BHH_balance {α V : Type} [DecidableEq V] (S : Finset α) (A : Finset V)
    (i j : α → V) (w : α → ℝ) (cover : ∀ e ∈ S, i e ∈ A ∧ j e ∈ A) :
    (∀ z ∈ A, (∑ e ∈ S, if i e = z then w e else 0) =
      ∑ e ∈ S, if j e = z then w e else 0) ↔
    (∀ f : V → ℝ, (∑ e ∈ S, w e*(f (i e)-f (j e))) = 0) := by
  constructor
  · intro h f
    rw [p4Q2PZ37BHH_network S A i j w cover f]
    apply Finset.sum_eq_zero
    intro z hz
    rw [Finset.sum_sub_distrib,h z hz,sub_self,zero_mul]
  · intro h z _
    have e := h (fun u => if u = z then 1 else 0)
    simp only [mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib] at e
    exact sub_eq_zero.mp e

theorem p4Q2PZ37BHH_wilson (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (A : Finset NodeH) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ)
    (cover : ∀ e ∈ S, (p e,i e) ∈ A ∧ (p e,j e) ∈ A) (o : Ix) :
    NetH μ S p i j w =
      ∑ z ∈ A, FluxH S p i j w z * PhiE μ z.2 o (WE z.1) := by
  let f := fun z : NodeH => PhiE μ z.2 o (WE z.1)
  refine Eq.trans ?_ (p4Q2PZ37BHH_network S A (fun e => (p e,i e)) (fun e => (p e,j e)) w cover f)
  apply Finset.sum_congr rfl
  intro e _
  have cp : Continuous (WE (p e)) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (p e)))
  exact congrArg (fun x : ℝ => w e*x)
    (eq_sub_of_add_eq (p4Q2PZ37BHG_triangle μ (i e) (j e) o _ cp))

theorem p4Q2PZ37BHH_cancel (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (A : Finset NodeH) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ)
    (cover : ∀ e ∈ S, (p e,i e) ∈ A ∧ (p e,j e) ∈ A)
    (balance : ∀ z ∈ A, FluxH S p i j w z = 0) :
    NetH μ S p i j w = 0 := by
  rw [p4Q2PZ37BHH_wilson μ S A p i j w cover (0,false)]
  exact Finset.sum_eq_zero fun z hz => by rw [balance z hz,zero_mul]

theorem p4Q2PZ37BHH_near (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (S : Finset ℕ) (A : Finset NodeH) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ)
    (cover : ∀ e ∈ S, (p e,i e) ∈ A ∧ (p e,j e) ∈ A) (M : ℝ) :
    |M| ≤ |M-NetH μ S p i j w| + (∑ z ∈ A, |FluxH S p i j w z|)*CostH β := by
  let o : Ix := (0,false)
  let X := NetH μ S p i j w
  have bound (z : NodeH) : |PhiE μ z.2 o (WE z.1)| ≤ CostH β := by
    by_cases h : z.2 = o
    · rw [h]
      have d := (p4Q2PZ37BHG_block μ o o o z.1 1 1 1).2
      have zero : PhiE μ o o (WE z.1) = 0 := by linarith only [d]
      rw [zero,abs_zero]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    exact (p4Q2PZ37BHF_local β hb μ hi symm z.2 o h z.1).1
  have h : |X| ≤ (∑ z ∈ A, |FluxH S p i j w z|)*CostH β := by
    unfold X
    rw [p4Q2PZ37BHH_wilson μ S A p i j w cover o,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro z _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (bound z) (abs_nonneg _)
  exact (congrArg abs (sub_add_cancel M X).symm).trans_le
    ((abs_add_le _ _).trans (add_le_add le_rfl h))

theorem p4Q2PZ37BHH_faces (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (i j : Ix) (p q : IP) :
    |PhiE μ i j (WE p) - PhiE μ i j (WE q)| ≤
      Real.sqrt (Mom μ (fun U => WE p U-WE q U) * Mom μ (DD i j)) := by
  have cp (a : IP) : Continuous (WE a) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont a))
  have cd := (p4Q2PZ37BGW_cont i j).2
  have e : PhiE μ i j (WE p) - PhiE μ i j (WE q) = PhiE μ i j (fun U => WE p U-WE q U) := by
    change (∫ U, WE p U*DD i j U ∂μ) - (∫ U, WE q U*DD i j U ∂μ) = _
    rw [← integral_sub (p4Q2PZ37BHD_int μ (fun U => WE p U*DD i j U) ((cp p).mul cd))
      (p4Q2PZ37BHD_int μ (fun U => WE q U*DD i j U) ((cp q).mul cd))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => (sub_mul _ _ _).symm)
  rw [e]
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (p4Q2PZ37BGW_cs μ (fun U => WE p U-WE q U) (DD i j)
      ((cp p).sub (cp q)) cd))

theorem p4Q2PZ37BHH_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A : ℝ) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ c t r rate0 : ℝ, 0 ≤ c ∧ 0 ≤ t ∧ DistX l (i n) ≤ 3*t ∧ 6*m*a n ≤ rate0 ∧
        |F n l| ≤ c*Real.exp (-(rate0*t-r)) ∧ c*Real.exp r ≤ C)
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (V : Finset NodeH) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        (∀ e ∈ S, (p e,u e) ∈ V ∧ (p e,v e) ∈ V) ∧
        |(∑ t ∈ s n, if b n t = l then F n t else 0) - NetH (μ n) S p u v w| +
          (∑ z ∈ V, |FluxH S p u v w z|)*CostH (β n) ≤ a n*C*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have bd : ∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3 := by
    filter_upwards [localData,mix,far,near] with n hg hmix hfar hnear
    refine p4Q2PZ37BHD_row (β n) (μ n) (hi n) (s n) (i n) (F n) (b n)
      Encodable.encode Encodable.encode_injective (fun _ => default) (fun _ => 0)
      (a n) m C A (scale n).1 hC (scale n).2 hm ?_
    intro l hl
    right
    rcases le_or_gt (DecayX l (i n) m (a n)) (a n) with h|h
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((hfar l hl h l hl).2 rfl)]
        obtain ⟨c,t,r,d,hc,ht,sep,rate,hx,cap⟩ := hmix l hl h
        have env := p4Q2PZ37BHG_far (F n l) c m (a n) (DistX l (i n)) t r d
          hc hm.le (scale n).1.le ht sep rate hx
        exact p4Q2PZ37BGF_tail _ C m (a n) _ hC
          (env.trans (mul_le_mul_of_nonneg_right cap (Real.exp_pos _).le)) h
      · intro k hk' ne
        exact if_neg (fun e => ne ((hfar l hl h k hk').1 e))
    obtain ⟨S,V,p,u,v,w,cover,loss⟩ := hnear l hl h
    exact (p4Q2PZ37BHH_near (β n) hg.1 (μ n) (hi n) hg.2 S V p u v w cover _).trans loss
  have pos (n : ℕ) : 0 ≤ RowX (s n) (i n) (F n) (b n) (a n) m := by
    have h := (scale n).1
    apply Finset.sum_nonneg
    intro l _
    positivity
  have lim : Tendsto (fun n => a n*C*(A+2/(m/2))^3) atTop (𝓝 0) := by
    simpa using (ha.mul_const C).mul_const ((A+2/(m/2))^3)
  exact ⟨bd,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Filter.Eventually.of_forall pos) bd⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_pressure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_dlr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_log
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_optimal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_obstacle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_noBudget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_network
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_faces
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHH_uniform
