import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralDensityCompensationProjectedWilsonBlocksV5_PZ37BHD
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
local instance bhdpProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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


theorem p4Q2PZ37BHDP_face (D : Finset IE) (A : Cfg) (p : IP) (hp : p ∈ Inc D) :
    (∫ V, WE p V ∂Single 0 D A) = 1 := by
  obtain ⟨e,he,t,h⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
  subst e
  obtain ⟨q,j,ch⟩ := p4Q2PZ37BGL_chart (IR p t)
  have cf : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  have value (U : Cfg) : (∫ V, WE p V ∂(SK 0 {IR p t} U)) = 1 := by
    rw [p4Q2PZ37BGL_kernel _ q j ch U 0 _ cf]
    have h0 (y : G) : Wt (Six U q j) 0 y = 1 := by
      change Real.exp (0 * Pot (Six U q j) y) = 1
      simp
    have f (y : G) : WE p (Put U (IR p t) y) = 1 - chi (y * Stap U p t) := by
      change 1 - chi (IH (Put U (IR p t) y) p) = _
      rw [p4Q2PZ37BGL_face]
    have cs : Continuous (fun y : G => chi (y * Stap U p t)) :=
      p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
    have z : (∫ y : G, chi (y * Stap U p t) ∂DH) = 0 := by
      simpa only [mul_one] using p4Q2PZ37BGG_haar (Stap U p t) 1
    change (∫ y : G, WE p (Put U (IR p t) y) * Wt (Six U q j) 0 y ∂DH) /
      (∫ y : G, Wt (Six U q j) 0 y ∂DH) = 1
    simp_rw [h0,mul_one,f]
    rw [integral_sub (integrable_const _) (cs.integrable_of_hasCompactSupport
      (μ := DH) (HasCompactSupport.of_compactSpace _)),z,integral_const,probReal_univ,one_smul]
    norm_num
  have inv := p4Q2PZ37AZF_refresh_invariance 0 {IR p t} D
    (Finset.singleton_subset_iff.mpr he) A (WE p) cf
  rw [← inv]
  change (∫ U, (∫ V, WE p V ∂(SK 0 {IR p t} U)) ∂Single 0 D A) = 1
  simp_rw [value]
  rw [integral_const,probReal_univ,one_smul]

theorem p4Q2PZ37BHDP_haar (D : Finset IE) (A : Cfg) :
    (∫ x, SumY (Inc D) (Patch D A x) ∂HaarU D) = ((Inc D).card : ℝ) := by
  letI : IsProbabilityMeasure (HaarU D) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
    infer_instance
  have cs : Continuous (SumY (Inc D)) := continuous_finset_sum _ (fun p _ =>
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p)))
  have z : (∫ V, SumY (Inc D) V ∂Single 0 D A) = ((Inc D).card : ℝ) := by
    rw [integral_finset_sum _ (fun p _ => p4Q2PZ37BHC_mean _ p),
      Finset.sum_congr rfl (fun p hp => p4Q2PZ37BHDP_face D A p hp),
      Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [p4Q2PZ37AYY_single_expectation 0 D A _ cs] at z
  change (∫ x, SumY (Inc D) (Patch D A x) * IW 0 D (Patch D A x) ∂HaarU D) /
    (∫ x, IW 0 D (Patch D A x) ∂HaarU D) = _ at z
  have h (V : Cfg) : IW 0 D V = 1 := by
    change Real.exp (-(0 : ℝ)*Act (Inc D) V) = 1
    simp
  simpa only [h,mul_one,integral_const,probReal_univ,one_smul,div_one] using z

theorem p4Q2PZ37BHDP_partition (β : ℝ) (D : Finset IE) (A : Cfg) :
    Real.exp (-β*((Inc D).card : ℝ)) ≤ ∫ x, IW β D (Patch D A x) ∂HaarU D := by
  letI : IsProbabilityMeasure (HaarU D) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
    infer_instance
  let N := ((Inc D).card : ℝ)
  let f := fun x => SumY (Inc D) (Patch D A x)
  let w := fun x => IW β D (Patch D A x)
  let r := Real.exp (-β*N)
  have hp : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have cs : Continuous (SumY (Inc D)) := continuous_finset_sum _ (fun p _ =>
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p)))
  have iw : Integrable w (HaarU D) := ((p4Q2PZ37AYF_weight_cont β D).comp hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have int : Integrable f (HaarU D) := (cs.comp hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have av : (∫ x, f x ∂HaarU D) = N := p4Q2PZ37BHDP_haar D A
  have lt : (∫ x, (r*β*N+r) - (r*β)*f x ∂HaarU D) ≤ ∫ x, w x ∂HaarU D := by
    have ix : Integrable (fun x => (r*β*N+r) - (r*β)*f x) (HaarU D) :=
      (integrable_const _).sub (int.const_mul _)
    refine integral_mono ix iw ?_
    intro x
    change r*β*N+r - (r*β)*f x ≤ w x
    have k := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (β*N-β*f x))
      (show 0 ≤ r from (Real.exp_pos _).le)
    have e : r*Real.exp (β*N-β*f x) = w x := by
      change Real.exp (-β*N)*Real.exp (β*N-β*f x) = Real.exp (-β*Act (Inc D) (Patch D A x))
      rw [← Real.exp_add,p4Q2PZ37BGY_action]
      congr 1
      dsimp only [f]
      ring
    rw [e] at k
    linarith only [k]
  rw [integral_sub (integrable_const _) (int.const_mul _),integral_const_mul,av,
    integral_const,probReal_univ,one_smul] at lt
  change r ≤ ∫ x, w x ∂HaarU D
  linarith only [lt]

theorem p4Q2PZ37BHDP_cond (β : ℝ) (D : Finset IE) (A : Cfg) :
    (∫ U, ZD β D U ∂Single β D A) ≤ Real.exp (-β*((Inc D).card : ℝ)) := by
  letI : IsProbabilityMeasure (HaarU D) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
    infer_instance
  let N := ((Inc D).card : ℝ)
  let r := Real.exp (-β*N)
  have h (U : Cfg) : ZD β D U * IW β D U = r*r := by
    change Real.exp (β*(SumY (Inc D) U - 2*N)) * Real.exp (-β*Act (Inc D) U) =
      Real.exp (-β*N)*Real.exp (-β*N)
    rw [← Real.exp_add,← Real.exp_add,p4Q2PZ37BGY_action]
    congr 1
    ring
  rw [p4Q2PZ37AYY_single_expectation β D A _ (p4Q2PZ37BHD_Z β D).1]
  change (∫ x, ZD β D (Patch D A x)*IW β D (Patch D A x) ∂HaarU D) /
    (∫ x, IW β D (Patch D A x) ∂HaarU D) ≤ r
  simp_rw [h]
  have z := p4Q2PZ37BHDP_partition β D A
  have hr : 0 < r := Real.exp_pos _
  rw [integral_const,probReal_univ,one_smul,div_le_iff₀ (hr.trans_le z)]
  exact mul_le_mul_of_nonneg_left z hr.le

theorem p4Q2PZ37BHDP_dlr (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) :
    (∫ U, ZD β D U ∂μ) ≤ Real.exp (-β*((Inc D).card : ℝ)) := by
  have h := p4Q2PZ37BBZ_integrate β D μ (ZD β D)
    (by rw [hi D]; exact p4Q2PZ37BHD_int μ _ (p4Q2PZ37BHD_Z β D).1)
  rw [hi D] at h
  rw [h.2]
  have z := integral_mono h.1 (integrable_const (Real.exp (-β*((Inc D).card : ℝ))))
    (fun U => p4Q2PZ37BHDP_cond β D U)
  rw [integral_const,probReal_univ,one_smul] at z
  exact z

theorem p4Q2PZ37BHDP_delta (i k : Ix) (U : Cfg) : |DD i k U| ≤ 12 := by
  let v := Six U Fan Slot
  let s := (Finset.univ.erase i).erase k
  have h : s.card ≤ 6 := by
    exact (Finset.card_le_univ s).trans (by norm_num [Fintype.card_prod])
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have z : (∑ _l ∈ s, (2:ℝ)) ≤ 12 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    have q : (s.card : ℝ) ≤ 6 := by exact_mod_cast h
    linarith only [q]
  refine le_trans (Finset.sum_le_sum ?_) z
  intro l _
  change |(1 - chi ((v k)⁻¹*v l)) - (1 - chi ((v i)⁻¹*v l))| ≤ 2
  obtain ⟨a,b⟩ := abs_le.mp (p4Q2PZ37AWJ_char_abs ((v k)⁻¹*v l))
  obtain ⟨c,d⟩ := abs_le.mp (p4Q2PZ37AWJ_char_abs ((v i)⁻¹*v l))
  exact abs_le.mpr ⟨by linarith only [b,c],by linarith only [a,d]⟩


theorem p4Q2PZ37BHDP_bound (β : ℝ) (hb : 0 ≤ β)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (i k : Ix) (w : Obs) (L : ℝ) (hl : 0 ≤ L)
    (bd : ∀ U, |w U| ≤ L*ZD β (DomV i k) U) :
    |∫ U, w U*DD i k U ∂μ| ≤ 12*L*Real.exp (-56*β) := by
  by_cases ne : i = k
  · have z (U : Cfg) : w U*DD i k U = 0 := by simp [ne]
    simp_rw [z,integral_zero,abs_zero]
    positivity
  let D := DomV i k
  have cnt : 56 ≤ ((Inc D).card : ℝ) := by
    have h : 56 ≤ (Inc D).card := by
      have count : (Inc D).card = (if i.2 = k.2 then 56 else 72) :=
        (p4Q2PZ37BGU_support i k ne (fun _ => 1) (fun _ => 1) β).2.2.1
      rw [count]
      split <;> decide
    exact_mod_cast h
  have z := (p4Q2PZ37BHDP_dlr β μ hi D).trans (Real.exp_le_exp.mpr
    (show -β*((Inc D).card : ℝ) ≤ -56*β by linarith [mul_le_mul_of_nonneg_left cnt hb]))
  have iw := p4Q2PZ37BHD_int μ (fun U => w U * DD i k U)
    (w.continuous.mul (p4Q2PZ37BGW_cont i k).2)
  have iz := p4Q2PZ37BHD_int μ (ZD β D) (p4Q2PZ37BHD_Z β D).1
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ U, (12*L)*ZD β D U ∂μ := by
      have iw' : Integrable (fun U => |w U * DD i k U|) μ := iw.abs
      refine integral_mono iw' (iz.const_mul _) fun U => ?_
      rw [abs_mul]
      exact (mul_le_mul (bd U) (p4Q2PZ37BHDP_delta i k U) (abs_nonneg _)
        ((abs_nonneg _).trans (bd U))).trans_eq (by dsimp only [D]; ring)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left z (by positivity)

theorem p4Q2PZ37BHDP_fit (β : ℝ) (hb : 0 ≤ β)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (i k : Ix) (w : Obs) (L d : ℝ) (hl : 0 ≤ L)
    (bd : ∀ U, |w U - d*ZD β (DomV i k) U| ≤ L*ZD β (DomV i k) U) :
    Mom μ (ErrD μ w (ZD β (DomV i k))) ≤ L^2*Real.exp (-β*((Inc (DomV i k)).card : ℝ)) ∧
    |∫ U, w U*DD i k U ∂μ| ≤ 12*L*Real.exp (-56*β) := by
  let D := DomV i k
  let z := ZD β D
  have cz := (p4Q2PZ37BHD_Z β D).1
  let r : Obs := ⟨fun U => w U - d*z U,w.continuous.sub (continuous_const.mul cz)⟩
  obtain ⟨pos,cap⟩ := p4Q2PZ37BHD_mass β hb D μ
  constructor
  · refine (p4Q2PZ37BHD_best μ w z w.continuous cz pos d).1.trans ?_
    calc
      _ ≤ ∫ U, L^2*z U ∂μ := by
        refine integral_mono (p4Q2PZ37BHD_int μ (fun U => (r U)^2) (r.continuous.pow 2))
          ((p4Q2PZ37BHD_int μ z cz).const_mul _) fun U => ?_
        have h := pow_le_pow_left₀ (abs_nonneg _) (bd U) 2
        rw [sq_abs,mul_pow] at h
        have t : (z U)^2 ≤ z U := by
          have p : 0 < z U := (p4Q2PZ37BHD_Z β D).2.1 U
          have q : z U ≤ 1 := cap U
          nlinarith
        exact h.trans (mul_le_mul_of_nonneg_left t (sq_nonneg _))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (p4Q2PZ37BHDP_dlr β μ hi D) (sq_nonneg _)
  · obtain ⟨T,ht,anti⟩ := p4Q2PZ37BGY_exchange i k
    have zero : (∫ U, (d*z U)*DD i k U ∂μ) = 0 :=
      p4Q2PZ37BHD_cancel β μ hi i k T ht anti ⟨fun _ => d,continuous_const⟩ (fun _ => rfl)
    have cd : Continuous (DD i k) := (p4Q2PZ37BGW_cont i k).2
    have a := p4Q2PZ37BHD_int μ (fun U => w U*DD i k U) (w.continuous.mul cd)
    have b := p4Q2PZ37BHD_int μ (fun U => (d*z U)*DD i k U) ((continuous_const.mul cz).mul cd)
    have e : (∫ U, r U * DD i k U ∂μ) = ∫ U, w U * DD i k U ∂μ := by
      have eq (U : Cfg) : r U * DD i k U = w U * DD i k U - (d*z U)*DD i k U :=
        sub_mul _ _ _
      simp_rw [eq]
      rw [integral_sub a b,zero,sub_zero]
    rw [← e]
    exact p4Q2PZ37BHDP_bound β hb μ hi i k r L hl bd

theorem p4Q2PZ37BHDP_wilson (β : ℝ) (hb : 0 ≤ β)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (i k : Ix) (p : IP) :
    |∫ U, (WE p U * ZD β (DomV i k) U) * DD i k U ∂μ| ≤ 12*Real.exp (-56*β) := by
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  let z := ZD β (DomV i k)
  let w : Obs := ⟨fun U => WE p U*z U,cp.mul (p4Q2PZ37BHD_Z β _).1⟩
  have h (U : Cfg) : |w U - 1*z U| ≤ 1*z U := by
    change |(1 - chi (IH U p))*z U - 1*z U| ≤ 1*z U
    rw [← sub_mul,abs_mul,abs_of_pos (show 0 < z U from Real.exp_pos _)]
    have q : |1-chi (IH U p)-1| ≤ 1 := by
      rw [show 1-chi (IH U p)-1 = -chi (IH U p) by ring,abs_neg]
      exact p4Q2PZ37AWJ_char_abs _
    exact mul_le_mul_of_nonneg_right q (Real.exp_pos _).le
  have t := (p4Q2PZ37BHDP_fit β hb μ hi i k w 1 1 (by norm_num) h).2
  rw [mul_one] at t
  exact t

theorem p4Q2PZ37BHDP_blocks (s : Finset GridX) (i : GridX)
    (F : GridX → ℝ) (b : GridX → GridX) (stay : ∀ k ∈ s, b k ∈ s)
    (a m R L : ℝ) (ha : 0 < a) (radius : ∀ l ∈ s, (m/2*a)*DistX l i ≤ R)
    (amp : ∀ k ∈ s, |F k| ≤ L) :
    RowX s i F b a m ≤ a^3*(s.card : ℝ)*Real.exp R*L := by
  let g := fun k => |F k|
  have point (l : GridX) (hl : l ∈ s) :
      a^3 * Real.exp ((m/2*a)*DistX l i) * |∑ k ∈ s, if b k = l then F k else 0| ≤
        (a^3*Real.exp R) * (∑ k ∈ s, if b k = l then g k else 0) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (radius l hl))
      (by positivity)) ?_ (abs_nonneg _) (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases eq : b k = l
    · rw [if_pos eq,if_pos eq]
    · rw [if_neg eq,if_neg eq,abs_zero]
  refine (Finset.sum_le_sum point).trans ?_
  rw [← Finset.mul_sum,← p4Q2PZ37BGS_flow s g b stay]
  have h : (∑ k ∈ s, g k) ≤ ∑ _k ∈ s, L := Finset.sum_le_sum (fun k hk => amp k hk)
  rw [Finset.sum_const,nsmul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^3*Real.exp R)).trans_eq (by ring)

theorem p4Q2PZ37BHDP_near (β : ℝ) (hb : 0 ≤ β)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (s : Finset GridX) (i : GridX) (b : GridX → GridX) (stay : ∀ k ∈ s, b k ∈ s)
    (p : GridX → IP) (j k : GridX → Ix) (a m R : ℝ)
    (ha : 0 < a) (radius : ∀ l ∈ s, (m/2*a)*DistX l i ≤ R) :
    let F := fun l => ∫ U, (WE (p l) U * ZD β (DomV (j l) (k l)) U) * DD (j l) (k l) U ∂μ
    RowX s i F b a m ≤ a^3*(s.card : ℝ)*Real.exp R*(12*Real.exp (-56*β)) := by
  intro F
  exact p4Q2PZ37BHDP_blocks s i F b stay a m R _ ha radius
    (fun l _ => p4Q2PZ37BHDP_wilson β hb μ hi (j l) (k l) (p l))

theorem p4Q2PZ37BHDP_tuned (β a : ℕ → ℝ)
    (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n) (hb : ∀ n, 0 ≤ β n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (b : ℕ → GridX → GridX)
    (stay : ∀ n, ∀ k ∈ s n, b n k ∈ s n)
    (p : ℕ → GridX → IP) (j k : ℕ → GridX → Ix) (m R V : ℝ)
    (ha : ∀ n, 0 < a n) (lim : Tendsto a atTop (𝓝 0))
    (radius : ∀ n, ∀ l ∈ s n, (m/2*a n)*DistX l (i n) ≤ R)
    (vol : ∀ n, a n^3*((s n).card : ℝ) ≤ V)
    (gap : ∀ n, -Real.log (a n) ≤ 56*β n) :
    let F := fun n l => ∫ U, (WE (p n l) U * ZD (β n) (DomV (j n l) (k n l)) U) *
      DD (j n l) (k n l) U ∂μ n
    (∀ n, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*(12*V*Real.exp R)) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  intro F
  have bd (n : ℕ) : RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*(12*V*Real.exp R) := by
    have t := p4Q2PZ37BHDP_near (β n) (hb n) (μ n) (hi n) (s n) (i n) (b n) (stay n)
      (p n) (j n) (k n) (a n) m R (ha n) (radius n)
    have ep : Real.exp (-56*β n) ≤ a n :=
      (Real.exp_le_exp.mpr (show -56*β n ≤ Real.log (a n) by linarith [gap n])).trans_eq
        (Real.exp_log (ha n))
    have ap := ha n
    have vp : 0 ≤ V := le_trans (by positivity) (vol n)
    refine t.trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (vol n) (Real.exp_pos R).le)
      (mul_le_mul_of_nonneg_left ep (by norm_num : (0 : ℝ) ≤ 12)) (by positivity)
      (by positivity)).trans_eq (by ring)
  have pos (n : ℕ) : 0 ≤ RowX (s n) (i n) (F n) (b n) (a n) m := by
    have h := ha n
    apply Finset.sum_nonneg
    intro l _
    positivity
  have z : Tendsto (fun n => a n*(12*V*Real.exp R)) atTop (𝓝 0) := by
    simpa using lim.mul_const (12*V*Real.exp R)
  exact ⟨bd,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds z pos bd⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_cond
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_dlr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_delta
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_fit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_blocks
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHDP_tuned
