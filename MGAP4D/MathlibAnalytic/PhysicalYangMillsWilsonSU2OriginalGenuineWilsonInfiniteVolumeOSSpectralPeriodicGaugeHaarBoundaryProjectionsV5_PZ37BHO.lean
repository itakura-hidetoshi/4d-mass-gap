import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralReflectionAxialStarMomentTransferV5_PZ37BHN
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
local instance bhoProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHO_mirror (L : ℕ) (k : Fin 4) (h : ZMod L) (x : VO L) :
    MirO L k h (MirO L k h x) = x ∧ BaseO L k h (BaseO L k h x) = x ∧
    UpO L (BaseO L k h x) k = MirO L k h x ∧
    ∀ i : Fin 4, i ≠ k →
      MirO L k h (UpO L x i) = UpO L (MirO L k h x) i ∧
      BaseO L k h (UpO L x i) = UpO L (BaseO L k h x) i := by
  refine ⟨?_,?_,?_,fun i hi => ⟨?_,?_⟩⟩
  all_goals
    funext d
    rcases Classical.em (d = k) with e | e
    · subst d
      first | (have u := Ne.symm hi; simp [u]) | (simp <;> ring)
    · simp [e]

theorem p4Q2PZ37BHO_involution (L : ℕ) (k : Fin 4) (h : ZMod L) :
    Function.Involutive (TurnO L k h) := by
  intro U
  funext e
  obtain ⟨x,i⟩ := e
  obtain ⟨a,b,_⟩ := p4Q2PZ37BHO_mirror L k h x
  by_cases z : i = k
  · subst i
    simp [b]
  · simp only [if_neg z,a]

theorem p4Q2PZ37BHO_word (a b c d : G) :
    chi (a⁻¹*d*c*b⁻¹) = chi (a*b*c⁻¹*d⁻¹) ∧
    chi (c*b⁻¹*a⁻¹*d) = chi (a*b*c⁻¹*d⁻¹) := by
  let z := a*b*c⁻¹*d⁻¹
  have e (x : G) : chi (x⁻¹*z⁻¹*x) = chi z := by
    simpa only [inv_inv,p4Q2PZ37BGH_inv] using (p4Q2PZ37BCO_character z⁻¹ x⁻¹).2
  constructor
  · rw [show a⁻¹*d*c*b⁻¹ = a⁻¹*z⁻¹*a by unfold z; group]
    exact e a
  · rw [show c*b⁻¹*a⁻¹*d = d⁻¹*z⁻¹*d by unfold z; group]
    exact e d

theorem p4Q2PZ37BHO_face (L : ℕ) (k : Fin 4) (h : ZMod L) (U : EO L → G)
    (x : VO L) (i j : Fin 4) (ij : i ≠ j) :
    let y := if i = k ∨ j = k then BaseO L k h x else MirO L k h x
    1-chi (FaceO L (TurnO L k h U) x i j) = 1-chi (FaceO L U y i j) := by
  intro y
  obtain ⟨_,_,a,r⟩ := p4Q2PZ37BHO_mirror L k h x
  have w := p4Q2PZ37BHO_word (U (y,i)) (U (UpO L y i,j)) (U (UpO L y j,i)) (U (y,j))
  apply congrArg (fun v : ℝ => 1-v)
  by_cases z : i = k
  · subst i
    have e : j ≠ k := Ne.symm ij
    simpa [y,e,a,(r j e).2] using w.1
  by_cases u : j = k
  · subst j
    simpa [y,z,a,(r i z).2] using w.2
  · simp only [y,if_neg z,if_neg u,if_neg (not_or.mpr ⟨z,u⟩),(r i z).1,(r j u).1]

theorem p4Q2PZ37BHO_gauge (L : ℕ) (g : VO L → G) (U : EO L → G)
    (x : VO L) (i j : Fin 4) :
    FaceO L (GaugeO L g U) x i j = g x * FaceO L U x i j * (g x)⁻¹ ∧
    chi (FaceO L (GaugeO L g U) x i j) = chi (FaceO L U x i j) := by
  have comm : UpO L (UpO L x i) j = UpO L (UpO L x j) i := by
    funext d
    exact add_right_comm (x d) (if d=i then 1 else 0) (if d=j then 1 else 0)
  suffices e : FaceO L (GaugeO L g U) x i j = g x * FaceO L U x i j * (g x)⁻¹ from
    ⟨e,by rw [e,(p4Q2PZ37BCO_character _ _).2]⟩
  change (g x * U (x,i) * (g (UpO L x i))⁻¹) *
    (g (UpO L x i) * U (UpO L x i,j) * (g (UpO L (UpO L x i) j))⁻¹) *
    (g (UpO L x j) * U (UpO L x j,i) * (g (UpO L (UpO L x j) i))⁻¹)⁻¹ *
    (g x * U (x,j) * (g (UpO L x j))⁻¹)⁻¹ =
    g x * (U (x,i) * U (UpO L x i,j) * (U (UpO L x j,i))⁻¹ * (U (x,j))⁻¹) * (g x)⁻¹
  rw [comm]
  group

local notation "LineO" => (fun (L : ℕ) (x : VO L) (n : ℕ) (i : Fin 4) =>
  ite (i = 0) (n : ZMod L) (x i))
local notation "PathO" => (fun (L : ℕ) (U : EO L → G) (x : VO L) (n : ℕ) =>
  List.prod (List.map (fun m => U (LineO L x m,0)) (List.range n)))

theorem p4Q2PZ37BHO_axis (L : ℕ) [NeZero L] (U : EO L → G) :
    let g := fun x : VO L => PathO L U x (x 0).val
    ∀ x : VO L, (x 0).val + 1 < L → GaugeO L g U (x,0) = 1 := by
  intro g x hx
  let n := (x 0).val
  have h : (UpO L x 0 0).val = n+1 := by
    change (x 0 + (if (0 : Fin 4) = 0 then 1 else 0)).val = n+1
    rw [if_pos rfl,← ZMod.natCast_zmod_val (x 0)]
    change ((n : ZMod L)+1).val = _
    rw [← Nat.cast_succ,ZMod.val_natCast_of_lt hx]
  have line (m : ℕ) : LineO L (UpO L x 0) m = LineO L x m := by
    funext i
    by_cases e : i = 0
    · subst i
      simp
    · simp [e]
  have last : LineO L x n = x := by
    funext i
    by_cases e : i = 0
    · subst i
      exact (ZMod.natCast_zmod_val (x 0))
    · simp [e]
  have e : g (UpO L x 0) = g x * U (x,0) := by
    change ((List.range (UpO L x 0 0).val).map
      (fun m => U (LineO L (UpO L x 0) m,0))).prod =
      ((List.range n).map (fun m => U (LineO L x m,0))).prod * U (x,0)
    have pathEq : (fun m => U (LineO L (UpO L x 0) m,0)) =
        (fun m => U (LineO L x m,0)) := by
      funext m
      exact congrArg (fun z => U (z,0)) (line m)
    rw [h,pathEq,List.range_succ,List.map_append,List.prod_append]
    change ((List.range n).map (fun m => U (LineO L x m,0))).prod * (U (LineO L x n,0)*1) = _
    rw [last,mul_one]
  change g x * U (x,0) * (g (UpO L x 0))⁻¹ = 1
  rw [e,mul_inv_cancel]

theorem p4Q2PZ37BHO_residual {ι : Type} [Fintype ι] (L : ℕ) (g : VO L → G)
    (e : ι → EO L) :
    MeasurePreserving (fun (x : ι → G) j =>
      g (e j).1 * x j * (g (UpO L (e j).1 (e j).2))⁻¹)
      (Measure.pi fun _ : ι => DH) (Measure.pi fun _ : ι => DH) := by
  let a : ι → G → G := fun j y => g (e j).1 * y * (g (UpO L (e j).1 (e j).2))⁻¹
  have ha (j : ι) : MeasurePreserving (a j) DH DH :=
    normalizedCompactHaar_measurePreserving_mul_left_right G _ _
  have hi : iIndepFun (fun e : ι => fun x : ι → G => a e (x e)) (Measure.pi fun _ : ι => DH) := by
    exact iIndepFun_pi (μ := fun _ : ι => DH)
      (X := a) (fun e => (ha e).measurable.aemeasurable)
  have hm (e : ι) : Measurable (fun x : ι → G => a e (x e)) :=
    (ha e).measurable.comp (measurable_pi_apply e)
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  change (Measure.pi fun _ : ι => DH).map (fun x e => a e (x e)) = Measure.pi fun _ : ι => DH
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e : ι => (hm e).aemeasurable)).mp hi]
  congr 1
  funext e
  change (Measure.pi (fun _ : ι => DH)).map (a e ∘ Function.eval e) = _
  rw [← Measure.map_map (ha e).measurable (measurable_pi_apply e), Measure.pi_map_eval]
  simpa using (ha e).map_eq


theorem p4Q2PZ37BHO_split {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (q : {i // ¬p i} → Prop) [DecidablePred q] :
    let R := {i // ¬p i}
    let P := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G) p
    let Q := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : R => G) q
    MeasurePreserving (fun x => ((P x).1,Q (P x).2))
      (Measure.pi fun _ : ι => DH)
      ((Measure.pi fun _ : Subtype p => DH).prod
        ((Measure.pi fun _ : Subtype q => DH).prod (Measure.pi fun _ : {i // ¬q i} => DH))) := by
  intro R P Q
  exact ((MeasurePreserving.id (Measure.pi fun _ : Subtype p => DH)).prod
    (measurePreserving_piEquivPiSubtypeProd (fun _ : R => DH) q)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => DH) p)

theorem p4Q2PZ37BHO_rank {X ι : Type} [Fintype X] [DecidableEq ι]
    (tiles : X → Finset (Finset ι)) (ne : ∀ x, (tiles x).Nonempty)
    (F w : X → ℝ) (P V : ℝ) (hv : 0 < V) (hp : 0 ≤ P)
    (top : ∀ x, F x ≤ P) (hn : ∀ x, 0 ≤ w x)
    (copy : ∀ x, 0 < F x → 4*w x < V → ∀ s ∈ tiles x,
      ∃ (y z : X) (t : Finset ι), t.Nonempty ∧ Disjoint s t ∧ s ∪ t ∈ tiles y ∧
        2*F x ≤ F y+F z ∧ 2*w x = w y+w z) :
    ∃ R : X → Finset ι, (∀ x, R x ∈ tiles x ∧ ∀ s ∈ tiles x, s.card ≤ (R x).card) ∧
      (∀ x, 0 < F x → 4*w x < V → ∃ y z, (R x).card < (R y).card ∧
        2*F x ≤ F y+F z ∧ 2*w x = w y+w z) ∧
      ∀ d, F d ≤ 4*P/V*w d := by
  classical
  let R := fun x => (Finset.exists_max_image (tiles x) Finset.card (ne x)).choose
  have hR (x : X) : R x ∈ tiles x ∧ ∀ s ∈ tiles x, s.card ≤ (R x).card :=
    (Finset.exists_max_image (tiles x) Finset.card (ne x)).choose_spec
  have step (x : X) (a : 0 < F x) (b : 4*w x < V) :
      ∃ y z, (R x).card < (R y).card ∧ 2*F x ≤ F y+F z ∧ 2*w x = w y+w z := by
    obtain ⟨y,z,t,ht,dis,m,h,k⟩ := copy x a b (R x) (hR x).1
    have v := (hR y).2 _ m
    rw [Finset.card_union_of_disjoint dis] at v
    exact ⟨y,z,lt_of_lt_of_le (Nat.lt_add_of_pos_right (Finset.card_pos.mpr ht)) v,h,k⟩
  exact ⟨R,hR,step,p4Q2PZ37BHN_chess F w (fun x => (R x).card) P V hv hp top step hn⟩

local notation "StepO" => (fun (t : ℝ) (f : G → ℝ) (x : G) =>
  ∫ y, Real.exp (-(t*(1-chi (x⁻¹*y)))) * f y ∂DH)

theorem p4Q2PZ37BHO_chain (t : ℝ) (n : ℕ) (x : G) :
    (StepO t)^[n] (fun _ => 1) x = QM t ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (∫ y, Real.exp (-(t*(1-chi (x⁻¹*y)))) *
      ((StepO t)^[n] (fun _ => 1) y) ∂DH) = _
    simp_rw [ih]
    have h := p4Q2PZ37BHN_axial t x⁻¹ 1
    simp only [mul_one] at h
    rw [integral_mul_const,h,pow_succ,mul_comm]

theorem p4Q2PZ37BHO_four (a b c d : G) :
    1-chi (a*b*c⁻¹*d⁻¹) ≤ 4*((1-chi a)+(1-chi b)+(1-chi c)+(1-chi d)) := by
  have mul (x y : G) : Chord 1 (x*y) ≤ Chord 1 x + Chord 1 y := by
    have h := p4Q2PZ37BGT_triangle 1 (x*y) x
    have l := (p4Q2PZ37BGR_isometry 1 y x).1
    rw [mul_one] at l
    have r := (p4Q2PZ37BGR_isometry 1 x x⁻¹).1
    rw [mul_one,inv_mul_cancel] at r
    have a := (p4Q2PZ37BGR_isometry x 1 1).2.2
    rw [inv_one,r] at a
    rwa [← a,l] at h
  have inv (x : G) : Chord 1 x⁻¹ = Chord 1 x := by
    simpa only [inv_one] using (p4Q2PZ37BGR_isometry 1 x 1).2.2
  have bound : Chord 1 (a*b*c⁻¹*d⁻¹) ≤ Chord 1 a + Chord 1 b + Chord 1 c + Chord 1 d := by
    have u := mul (a*b*c⁻¹) d⁻¹
    have v := mul (a*b) c⁻¹
    rw [inv d] at u
    rw [inv c] at v
    linarith only [u,v,mul a b]
  have e (x : G) : Chord 1 x ^ 2 = 2*(1-chi x) := by
    simpa only [inv_one,one_mul] using p4Q2PZ37BGM_square 1 x
  have cs (p q r s : ℝ) : (p+q+r+s)^2 ≤ 4*(p^2+q^2+r^2+s^2) := by
    linarith only [sq_nonneg (p-q),sq_nonneg (p-r),sq_nonneg (p-s),sq_nonneg (q-r),
      sq_nonneg (q-s),sq_nonneg (r-s)]
  have z := (pow_le_pow_left₀ (Real.sqrt_nonneg _) bound 2).trans (cs _ _ _ _)
  linarith only [z,e a,e b,e c,e d,e (a*b*c⁻¹*d⁻¹)]

theorem p4Q2PZ37BHO_lower {ι P : Type} [Fintype ι] [Fintype P]
    (b : ℝ) (hb : 0 < b) (v : (ι → G) → P → Fin 4 → G)
    (S : (ι → G) → ℝ) (cs : Continuous S)
    (faces : ∀ x, S x = ∑ p : P, (1-chi (v x p 0*v x p 1*(v x p 2)⁻¹*(v x p 3)⁻¹)))
    (count : ∀ x, (∑ p : P, ((1-chi (v x p 0))+(1-chi (v x p 1))+
      (1-chi (v x p 2))+(1-chi (v x p 3)))) ≤ 6*∑ i : ι, (1-chi (x i))) :
    Fintype.card ι * LN (32*b) ≤
      Real.log (∫ x, Real.exp (-(b*S x)) ∂(Measure.pi fun _ : ι => DH)) := by
  let ν := Measure.pi fun _ : ι => DH
  let f := fun y : G => Real.exp (-(32*b*(1-chi y)))
  have cf : Continuous f := (continuous_const.mul
    (continuous_const.sub p4Q2PZ37AWJ_char_cont)).neg.rexp
  have cp : Continuous (fun x : ι → G => ∏ i, f (x i)) :=
    continuous_finset_prod _ fun i _ => cf.comp (continuous_apply i)
  have cw : Continuous (fun x => Real.exp (-(b*S x))) := (continuous_const.mul cs).neg.rexp
  have mono : (∫ x, ∏ i : ι, f (x i) ∂ν) ≤ ∫ x, Real.exp (-(b*S x)) ∂ν := by
    refine integral_mono (cp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
    intro x
    have a := Finset.sum_le_sum (s := Finset.univ) (fun (p : P) _ =>
      p4Q2PZ37BHO_four (v x p 0) (v x p 1) (v x p 2) (v x p 3))
    rw [← Finset.mul_sum] at a
    have n : 0 ≤ ∑ i : ι, (1-chi (x i)) := Finset.sum_nonneg fun i _ =>
      sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _))
    have z : S x ≤ 32*∑ i : ι, (1-chi (x i)) := by
      rw [faces]
      linarith only [a,count x,n]
    change (∏ i : ι, Real.exp (-(32*b*(1-chi (x i))))) ≤ Real.exp (-(b*S x))
    rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.mul_sum,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left z hb.le]
  have id := integral_fintype_prod_eq_pow (ι := ι) (μ := DH) f
  have pos : 0 < QM (32*b) := (p4Q2PZ37BHN_double _ (by positivity : 0 < 32*b)).1
  have le := id.symm.le.trans mono
  have logle := Real.log_le_log (pow_pos pos (Fintype.card ι)) le
  rwa [Real.log_pow] at logle

theorem p4Q2PZ37BHO_boundary {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (f : ι → ℝ) (g : κ → ℝ) (a c u B : ℝ)
    (left : a = u + ∑ i ∈ s, f i) (right : c = u + ∑ i ∈ t, g i)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 2) (hg : ∀ i ∈ t, 0 ≤ g i ∧ g i ≤ 2)
    (size : (s.card : ℝ) ≤ B ∧ (t.card : ℝ) ≤ B) :
    |a-c| ≤ 2*B := by
  have m := Finset.sum_le_sum (s := s) (fun i hi => (hf i hi).2)
  have n := Finset.sum_le_sum (s := t) (fun i hi => (hg i hi).2)
  rw [Finset.sum_const,nsmul_eq_mul] at m n
  have v := Finset.sum_nonneg (s := s) (fun i hi => (hf i hi).1)
  have w := Finset.sum_nonneg (s := t) (fun i hi => (hg i hi).1)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem p4Q2PZ37BHO_dlr (D : Finset IE) (b B : ℝ) (hb : 1 ≤ b)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (Y : Cfg → ℝ) (cy : Continuous Y) (ny : ∀ U, 0 ≤ Y U)
    (Z R : (↥D → G) → ℝ) (cz : Continuous Z) (cr : Continuous R)
    (locality : ∀ A x, Y (Patch D A x) = R x)
    (bound : ∀ A x, |SumY (Inc D) (Patch D A x) - Z x| ≤ B)
    (pos : 0 < ∫ x, Real.exp (-b*Z x) ∂HaarU D) :
    (∫ U, Y U ∂μ) ≤ Real.exp (2*(b*B))*
      ((∫ x, R x*Real.exp (-b*Z x) ∂HaarU D)/(∫ x, Real.exp (-b*Z x) ∂HaarU D)) := by
  have h := p4Q2PZ37BBZ_integrate b D μ Y (by rw [hi D]; exact p4Q2PZ37BHD_int μ Y cy)
  rw [hi D] at h
  rw [h.2]
  let g := fun x => Real.exp (-b*Z x)
  let C := Real.exp (2*(b*B))*((∫ x, R x*g x ∂HaarU D)/(∫ x, g x ∂HaarU D))
  suffices e : ∀ A, (∫ U, Y U ∂Single b D A) ≤ C by
    have z := integral_mono h.1 (integrable_const C) e
    rw [integral_const,probReal_univ,one_smul] at z
    exact z
  intro A
  let f := fun x => IW b D (Patch D A x)
  have hp : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have cf : Continuous f := (p4Q2PZ37AYF_weight_cont b D).comp hp
  have cg : Continuous g := (continuous_const.mul cz).rexp
  letI : IsProbabilityMeasure (HaarU D) := p4Q2PZ37AYF_haar_probability D
  have it (v : (↥D → G) → ℝ) (cv : Continuous v) : Integrable v (HaarU D) :=
    cv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have pf : 0 < ∫ x, f x ∂HaarU D := (Real.exp_pos _).trans_le
    (p4Q2PZ37BHH_partition D b hb 1 le_rfl A)
  rw [p4Q2PZ37AYY_single_expectation b D A _ cy]
  change (∫ x, Y (Patch D A x)*f x ∂HaarU D)/(∫ x, f x ∂HaarU D) ≤ C
  simp_rw [locality]
  refine p4Q2PZ37BHN_patch (HaarU D) f g R (b*B) (it f cf) (it g cg)
    (it _ (cr.mul cf)) (it _ (cr.mul cg)) pf pos (fun x => (locality A x) ▸ ny (Patch D A x))
    (fun _ => (Real.exp_pos _).le) ?_
  intro x
  have l := abs_le.mp (bound A x)
  have bn : 0 ≤ b := by linarith
  change Real.exp (-b*Act (Inc D) (Patch D A x)) ≤ Real.exp _ * Real.exp (-b*Z x) ∧
    Real.exp (-b*Z x) ≤ Real.exp _ * Real.exp (-b*Act (Inc D) (Patch D A x))
  rw [p4Q2PZ37BGY_action,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,Real.exp_le_exp]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l.1 bn]
  · linarith only [mul_le_mul_of_nonneg_left l.2 bn]

theorem p4Q2PZ37BHO_upper {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : ℝ) (hb : 0 < b) (S : (ι → G) → ℝ) (cs : Continuous S)
    (u : (ι → G) → κ → G)
    (hu : MeasurePreserving u (Measure.pi fun _ : ι => DH) (Measure.pi fun _ : κ => DH))
    (drop : ∀ x, (∑ i : κ, (1-chi (u x i))) ≤ S x)
    (pos : 0 < ∫ x, Real.exp (-(b*S x)) ∂(Measure.pi fun _ : ι => DH)) :
    Real.log (∫ x, Real.exp (-(b*S x)) ∂(Measure.pi fun _ : ι => DH)) ≤
      Fintype.card κ * LN b := by
  let ν := Measure.pi fun _ : ι => DH
  let f := fun y : G => Real.exp (-(b*(1-chi y)))
  let g := fun y : κ → G => ∏ i, f (y i)
  have cf : Continuous f := (continuous_const.mul
    (continuous_const.sub p4Q2PZ37AWJ_char_cont)).neg.rexp
  have cg : Continuous g := continuous_finset_prod _ fun i _ => cf.comp (continuous_apply i)
  have ig := cg.integrable_of_hasCompactSupport (μ := Measure.pi fun _ : κ => DH)
    (HasCompactSupport.of_compactSpace _)
  have cw : Continuous (fun x => Real.exp (-(b*S x))) := (continuous_const.mul cs).neg.rexp
  have le : (∫ x, Real.exp (-(b*S x)) ∂ν) ≤ ∫ x, g (u x) ∂ν := by
    apply integral_mono (cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((integrable_map_measure cg.aestronglyMeasurable hu.measurable.aemeasurable).mp
        (by rw [hu.map_eq]; exact ig))
    intro x
    change Real.exp (-(b*S x)) ≤ ∏ i : κ, Real.exp (-(b*(1-chi (u x i))))
    rw [← Real.exp_sum,Finset.sum_neg_distrib,← Finset.mul_sum,Real.exp_le_exp]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (drop x) hb.le)
  have eq := integral_map_of_stronglyMeasurable (μ := ν) hu.measurable cg.stronglyMeasurable
  rw [hu.map_eq] at eq
  have e := integral_fintype_prod_eq_pow (ι := κ) (μ := DH) f
  have z := Real.log_le_log pos (le.trans_eq (eq.symm.trans e))
  rwa [Real.log_pow] at z

theorem p4Q2PZ37BHO_common (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (I : Finset ℕ)
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (ht : ∀ i ∈ I, GoodV (D i) (T i) ∧ Function.Involutive (T i))
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ)
    (w : ℕ → ℝ) (hw : ∀ i ∈ I, 0 < w i) :
    let P := fun i => PE (RatioX β (D i) (T i)) (T i) f
    (∑ i ∈ I, w i*(Mom μ f-Mom μ (P i))) = 0 ↔
      ∀ i ∈ I, f =ᵐ[μ] P i := by
  intro P
  have e (i : ℕ) (h : i ∈ I) :
      Mom μ f-Mom μ (P i) = Mom μ (fun U => f U-P i U) :=
    (p4Q2PZ37BHN_loss β μ hi (D i) (T i) (ht i h).1 (ht i h).2 f mf hf).1
  have n (i : ℕ) (h : i ∈ I) : 0 ≤ w i*(Mom μ f-Mom μ (P i)) := by
    rw [e i h]
    exact mul_nonneg (hw i h).le (integral_nonneg fun _ => sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg n]
  constructor
  · intro h i m
    have z := (mul_eq_zero.mp (h i m)).resolve_left (hw i m).ne'
    rw [e i m] at z
    have hp : MemLp (P i) 2 μ :=
      (p4Q2PZ37BHE_invariant β μ hi (D i) (T i) (ht i m).1 (ht i m).2 f mf hf).2.1
    have g : Integrable (fun U => (f U-P i U)^2) μ := (hf.sub hp).integrable_sq
    have a := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) g).mp z
    filter_upwards [a] with U u
    change (f U-P i U)^2 = 0 at u
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp u)
  · intro h i m
    have v : Mom μ f = Mom μ (P i) := by
      apply integral_congr_ae
      filter_upwards [h i m] with U u
      exact congrArg (fun x : ℝ => x^2) u
    rw [v,sub_self,mul_zero]

theorem p4Q2PZ37BHO_diss (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (I : Finset ℕ)
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (ht : ∀ i ∈ I, GoodV (D i) (T i) ∧ Function.Involutive (T i))
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ)
    (w : ℕ → ℝ) (hw : (∑ i ∈ I, w i) = 1)
    (m a x y : ℝ) (hx : x^2 = Mom μ f) :
    let P := fun i => PE (RatioX β (D i) (T i)) (T i) f
    y^2 ≤ (∑ i ∈ I, w i*Mom μ (P i)) →
    12*m*a*Mom μ f ≤ (∑ i ∈ I, w i*Mom μ (fun U => f U-P i U)) →
    |y| ≤ (1-6*m*a)*|x| := by
  intro P hy hz
  have e : (∑ i ∈ I, w i*Mom μ (fun U => f U-P i U)) =
      Mom μ f - ∑ i ∈ I, w i*Mom μ (P i) := by
    calc
      _ = ∑ i ∈ I, w i*(Mom μ f-Mom μ (P i)) := by
        refine Finset.sum_congr rfl (fun i h => congrArg (fun u => w i*u) ?_)
        exact (p4Q2PZ37BHN_loss β μ hi (D i) (T i) (ht i h).1 (ht i h).2 f mf hf).1.symm
      _ = _ := by simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw,one_mul]
  apply p4Q2PZ37BHL_contract
  rw [hx]
  exact (hz.trans_eq e).trans (sub_le_sub_left hy _)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_mirror
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_involution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_axis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_dlr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_common
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHO_diss
