import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralPairBlocksLocalDensityWilsonPressureV5_PZ37BGX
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
local instance bgyProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BGY_action (S : Finset IP) (U : Cfg) :
    Act S U = SumY S U := by
  have he (x : G) : specialUnitaryWilsonPlaquetteEnergy 2 x = 1 - chi x := by
    rw [(p4Q2PZ37BCO_character x 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  unfold p4Q2PZ37AYE_action
  simp_rw [he]

theorem p4Q2PZ37BGY_local (D : Finset IE) (e : IE) (U : Cfg) (y : G) :
    Act (Inc D) (Put U e y) - Act (Inc D) U =
      SumY (TouchY D e) (Put U e y) - SumY (TouchY D e) U := by
  rw [p4Q2PZ37BGY_action,p4Q2PZ37BGY_action,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : e ∈ Finset.image (IR p) Finset.univ
  · rw [if_pos h]
  have avoid (j : Fin 4) : IR p j ≠ e :=
    fun z => h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,z⟩)
  rw [if_neg h]
  simp [p4Q2PZ37AYE_holonomy,avoid]

theorem p4Q2PZ37BGY_ratio (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) (U : Cfg) :
    RatioX b D T U = Real.exp (-(b*(SumY (Inc D) (T U) - SumY (Inc D) U))) := by
  change Real.exp (-b * Act (Inc D) (T U)) / Real.exp (-b * Act (Inc D) U) = _
  rw [← Real.exp_sub,p4Q2PZ37BGY_action,p4Q2PZ37BGY_action]
  apply congrArg Real.exp
  ring

theorem p4Q2PZ37BGY_drop (b : ℝ) (hb : 0 ≤ b) (D : Finset IE) (T : Cfg → Cfg) (U : Cfg) :
    max (1 - RatioX b D T U) 0 ≤
      b * max (SumY (Inc D) (T U) - SumY (Inc D) U) 0 := by
  rw [p4Q2PZ37BGY_ratio]
  let d := SumY (Inc D) (T U) - SumY (Inc D) U
  refine max_le ?_ (mul_nonneg hb (le_max_right _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left d 0) hb)
  change 1 - Real.exp (-(b*d)) ≤ b*d
  linarith only [Real.add_one_le_exp (-(b*d))]

theorem p4Q2PZ37BGY_step (b : ℝ) (D : Finset IE) (e : IE)
    (P Q : Cfg → Cfg) (step : ∀ U, ∃ y, Q U = Put (P U) e y) (U : Cfg) :
    RatioX b D Q U = RatioX b D P U *
      Real.exp (-(b*(SumY (TouchY D e) (Q U) - SumY (TouchY D e) (P U)))) := by
  obtain ⟨y,h⟩ := step U
  have z := p4Q2PZ37BGY_local D e (P U) y
  rw [p4Q2PZ37BGY_action,p4Q2PZ37BGY_action,← h] at z
  rw [p4Q2PZ37BGY_ratio,p4Q2PZ37BGY_ratio,← Real.exp_add,← z]
  congr 1
  ring

theorem p4Q2PZ37BGY_loss (b : ℝ) (hb : 0 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (T : Cfg → Cfg) (ht : Continuous T) (f : Obs) (e : IE)
    (r : ℝ) (bd : ∀ U, |Residual b f e (T U)| ≤ r) :
    LossX b μ D T f e ≤ min (r^2) (b*r^2 *
      (∫ U, max (SumY (Inc D) (T U) - SumY (Inc D) U) 0 ∂μ)) := by
  refine le_min (p4Q2PZ37BGX_cap b μ D T ht f e r bd).2 ?_
  have cr := (p4Q2PZ37BGX_ratio b D T ht).1
  have cs : Continuous (fun U => (Residual b f e (T U))^2) :=
    ((Residual b f e).continuous.comp ht).pow 2
  have ci : Continuous (fun U => max (1 - RatioX b D T U) 0 * (Residual b f e (T U))^2) :=
    ((continuous_const.sub cr).max continuous_const).mul cs
  have cw : Continuous (SumY (Inc D)) := continuous_finset_sum _ (fun p _ =>
    continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p)))
  have cd : Continuous (fun U => max (SumY (Inc D) (T U) - SumY (Inc D) U) 0) :=
    ((cw.comp ht).sub cw).max continuous_const
  rw [← integral_const_mul]
  refine integral_mono (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
    (fun U => ?_)
  have h : (Residual b f e (T U))^2 ≤ r^2 :=
    (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (bd U) 2)
  exact (mul_le_mul (p4Q2PZ37BGY_drop b hb D T U) h (sq_nonneg _)
    (mul_nonneg hb (le_max_right _ _))).trans_eq (by ring)

theorem p4Q2PZ37BGY_path (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (f : Obs)
    (loc : Local FullT f) :
    ∃ P Q : IdxU → Fin 3 → Cfg → Cfg,
      (∀ a ∈ PairsU i k, ∀ t, GoodV (DomV i k) (P a t) ∧ GoodV (DomV i k) (Q a t) ∧
        ∀ U, ∃ y, Q a t U = Put (P a t U) (LinkU i k (a,t)) y) ∧
      (∀ a ∈ PairsU i k, ∀ t U,
        RatioX b (DomV i k) (Q a t) U = RatioX b (DomV i k) (P a t) U *
          Real.exp (-(b*(SumY (TouchY (DomV i k) (LinkU i k (a,t))) (Q a t U) -
            SumY (TouchY (DomV i k) (LinkU i k (a,t))) (P a t U))))) ∧
      (∀ U, f U - f (SwapV i k U) = ∑ a ∈ PairsU i k, ∑ t, (f (P a t U) - f (Q a t U))) ∧
      Mom μ (fun U => f U - f (SwapV i k U)) ≤
        ((StepsU i k).card : ℝ) * ∑ z ∈ StepsU i k,
          BillX b μ (DomV i k) (P z.1 z.2) (Q z.1 z.2) f (LinkU i k z) := by
  obtain ⟨P,Q,edges,tel,cost⟩ := p4Q2PZ37BGX_path b μ hi i k ne f loc
  exact ⟨P,Q,edges,fun a ha t => p4Q2PZ37BGY_step b _ _ _ _ (edges a ha t).2.2,tel,cost⟩

theorem p4Q2PZ37BGY_bump (t : ℝ) (ht : 0 < t) :
    Continuous (BumpY t) ∧ (∀ y, 0 ≤ BumpY t y) ∧ (∀ y, BumpY t y ≤ 1) ∧
      0 < ∫ y, BumpY t y ∂DH := by
  letI : Measure.IsHaarMeasure DH := by
    dsimp [normalizedCompactHaar]
    infer_instance
  have hc : Continuous (BumpY t) := continuous_const.min
    (continuous_const.max (continuous_const.sub
      (continuous_const.sub (continuous_const.mul p4Q2PZ37AWJ_char_cont)).sqrt))
  have hn (y : G) : 0 ≤ BumpY t y := le_min zero_le_one (le_max_left _ _)
  have h : chi (1 : G) = 1 := by
    rw [(p4Q2PZ37BCO_character 1 1).1]
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    norm_num
  have h1 : 0 < BumpY t 1 := by
    simp only [h,mul_one,sub_self,Real.sqrt_zero,sub_zero]
    exact lt_min zero_lt_one (lt_of_lt_of_le ht (le_max_right _ _))
  exact ⟨hc,hn,fun _ => min_le_left _ _,
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hn h1.ne'⟩

theorem p4Q2PZ37BGY_lip (v : Ix → G) (x y : G) :
    Pot v x - Pot v y ≤ 6 * Chord x y := by
  have cyc (a b : G) : chi (a*b) = chi (b*a) := by
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (b*a) a).2
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Ix, Chord x y := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [cyc x (v i),cyc y (v i)]
      exact (le_abs_self _).trans (p4Q2PZ37BGL_chord x y (v i))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; norm_num [Fintype.card_prod]

theorem p4Q2PZ37BGY_cap (t : ℝ) (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Ix → G) (x : G),
      ∃ u : G → ℝ, Continuous u ∧ (∀ y, 0 ≤ u y) ∧ (∀ y, u y ≤ 1) ∧
        (∀ y, 0 < u y → 6 - (GapY v x + 6*t) ≤ Pot v y) ∧
        Real.exp (-K) ≤ ∫ y, u y ∂DH := by
  obtain ⟨hc,hn,hb,hp⟩ := p4Q2PZ37BGY_bump t ht
  let m := ∫ y, BumpY t y ∂DH
  refine ⟨max 0 (-Real.log m),le_max_left _ _,?_⟩
  intro v x
  let T := fun y : G => x⁻¹*y
  have mp : MeasurePreserving T DH DH := by
    simpa only [T,mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G x⁻¹ 1
  refine ⟨fun y => BumpY t (T y),hc.comp (continuous_const.mul continuous_id),
    fun y => hn (T y),fun y => hb (T y),?_,?_⟩
  · intro y hy
    have h : Chord x y < t := by
      have z : 0 < max 0 (t - Chord x y) := hy.trans_le (min_le_right _ _)
      exact sub_pos.mp ((lt_max_iff.mp z).resolve_left (lt_irrefl _))
    change 6 - (6 - Pot v x + 6*t) ≤ Pot v y
    linarith only [p4Q2PZ37BGY_lip v x y,h]
  · have eq := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable hc.stronglyMeasurable
    rw [mp.map_eq] at eq
    rw [← eq]
    have z : -max 0 (-Real.log m) ≤ Real.log m := by
      linarith only [le_max_right (0 : ℝ) (-Real.log m)]
    exact (Real.exp_le_exp.mpr z).trans_eq (Real.exp_log hp)

theorem p4Q2PZ37BGY_compare (t : ℝ) (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (v : Ix → G) (x : G) (b : ℝ), 0 < b →
      AvgY v b ≤ GapY v x + 6*t + K/b := by
  obtain ⟨K,hk,cap⟩ := p4Q2PZ37BGY_cap t ht
  refine ⟨K,hk,?_⟩
  intro v x b hb
  obtain ⟨u,hu,hn,ht',near,mass⟩ := cap v x
  have p := p4Q2PZ37BGX_mass v b _ K hb.le u hu hn ht' near mass
  have h := p4Q2PZ37BGX_pressure v b _ p
  have eq (y : G) : b * (6 - Pot v y) * Wt v b y = b * (GapY v y * Wt v b y) :=
    mul_assoc _ _ _
  simp_rw [eq] at h
  rw [integral_const_mul,mul_div_assoc] at h
  apply le_of_mul_le_mul_left _ hb
  rw [mul_add,mul_div_cancel₀ _ hb.ne']
  exact h.trans_eq (by ring)

theorem p4Q2PZ37BGY_min (v : Ix → G) :
    ∃ x : G, (∀ y, GapY v x ≤ GapY v y) ∧ ∀ b : ℝ, GapY v x ≤ AvgY v b := by
  obtain ⟨hc,hd,hz⟩ := p4Q2PZ37BGI_six v
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  have mn (y : G) : GapY v x ≤ GapY v y := sub_le_sub_left (hx (Set.mem_univ y)) _
  refine ⟨x,mn,?_⟩
  intro b
  have pos : 0 < Part v b := zero_lt_one.trans_le (p4Q2PZ37BGI_normalizer _ 6 b hc hd hz).2.2
  have hw : Continuous (Wt v b) := (continuous_const.mul hc).rexp
  have cg : Continuous (GapY v) := continuous_const.sub hc
  have iw := hw.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  apply (le_div_iff₀ pos).mpr
  rw [← integral_const_mul]
  refine integral_mono (iw.const_mul _)
    ((cg.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => ?_)
  exact mul_le_mul_of_nonneg_right (mn y) (Real.exp_pos _).le

theorem p4Q2PZ37BGY_concentrate (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : Ix → G, ∃ x : G,
      (∀ y, GapY v x ≤ GapY v y) ∧
      ∀ b : ℝ, B ≤ b → 0 ≤ AvgY v b - GapY v x ∧ AvgY v b - GapY v x ≤ ε := by
  obtain ⟨K,hk,cmp⟩ := p4Q2PZ37BGY_compare (ε/12) (by positivity)
  refine ⟨2*K/ε + 1,by positivity,?_⟩
  intro v
  obtain ⟨x,mn,lo⟩ := p4Q2PZ37BGY_min v
  refine ⟨x,mn,?_⟩
  intro b hb
  have h : 0 < b := lt_of_lt_of_le (by positivity) hb
  have z : 2*K ≤ b*ε := (div_le_iff₀ he).mp (by linarith only [hb])
  have div : K/b ≤ ε/2 := (div_le_iff₀ h).mpr (by linarith only [z])
  exact ⟨sub_nonneg.mpr (lo b),by linarith only [cmp v x b h,div]⟩

theorem p4Q2PZ37BGY_wilson (t : ℝ) (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : ℝ) (_hb : 0 < b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (_hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (_chart : Chart e p j)
    (x : Cfg → G), Continuous (fun U => GapY (Six U p j) (x U)) →
    (∫ U, ∑ i : Ix, WE (p i) U ∂μ) ≤
      (∫ U, GapY (Six U p j) (x U) ∂μ) + 6*t + K/b := by
  obtain ⟨K,hk,cap⟩ := p4Q2PZ37BGY_cap t ht
  refine ⟨K,hk,?_⟩
  intro b hb μ hp hi e p j chart x cx
  have z := p4Q2PZ37BGX_weak b hb μ hi e p j chart
    (fun U => GapY (Six U p j) (x U) + 6*t) (cx.add continuous_const) K
    (fun U => cap _ _)
  have ix := cx.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [integral_add ix (integrable_const _),integral_const,probReal_univ,one_smul] at z
  exact z

theorem p4Q2PZ37BGY_align (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (U : Cfg) (x : G) :
    GapY (Six U p j) x = ∑ i : Ix, WE (p i) (Put U e x) := by
  have hit (i : Ix) : chi (IH (Put U e x) (p i)) = chi (x * Six U p j i) := by
    have ht := p4Q2PZ37BGL_face U (p i) (j i) x
    rwa [congrFun chart.2.2 i] at ht
  simp_rw [hit]
  rw [Finset.sum_sub_distrib,show (∑ _i : Ix, (1 : ℝ)) = 6 by norm_num [Fintype.card_prod]]

theorem p4Q2PZ37BGY_anchor (t : ℝ) (ht : 0 < t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : ℝ), 0 < b → ∀ (μ : Measure Cfg) [IsProbabilityMeasure μ],
      (∀ S : Finset IE, SK b S ∘ₘ μ = μ) → ∀ (e : IE) (p : Ix → IP) (j : Ix → Fin 4),
      Chart e p j → ∀ i : Ix,
      (∫ U, ∑ l : Ix, WE (p l) U ∂μ) ≤
        (∫ U, ∑ l : Ix, En (Six U p j i) (Six U p j l) ∂μ) + 6*t + K/b := by
  obtain ⟨K,hk,h⟩ := p4Q2PZ37BGY_wilson t ht
  refine ⟨K,hk,?_⟩
  intro b hb μ hp hi e p j chart i
  let x := fun U => (Six U p j i)⁻¹
  have cs (l : Ix) : Continuous (fun U => Six U p j l) := p4Q2PZ37BGM_cont (p l) (j l)
  have eq (U : Cfg) : GapY (Six U p j) (x U) = ∑ l : Ix, En (Six U p j i) (Six U p j l) := by
    rw [Finset.sum_sub_distrib,show (∑ _i : Ix, (1 : ℝ)) = 6 by norm_num [Fintype.card_prod]]
  have cx : Continuous (fun U => GapY (Six U p j) (x U)) := by
    simp_rw [eq]
    exact continuous_finset_sum _ fun l _ => continuous_const.sub
      (p4Q2PZ37AWJ_char_cont.comp ((cs i).inv.mul (cs l)))
  have z := h b hb μ hi e p j chart x cx
  simp_rw [eq] at z
  exact z

theorem p4Q2PZ37BGY_exchange (i k : Ix) :
    ∃ F : Cfg → Cfg, GoodV (DomV i k) F ∧
      ∀ U, DeltaE (Six (F U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k := by
  by_cases ne : i = k
  · subst k
    refine ⟨id,⟨continuous_id,fun _ => ⟨id,MeasurePreserving.id _,fun _ => rfl⟩⟩,?_⟩
    intro U
    simp
  obtain ⟨F,_,_,hf,ev,_⟩ := p4Q2PZ37BGV_chain i k ne (PairsU i k) (Finset.Subset.refl _)
  have eq (f : Obs) (loc : Local FullT f) (U : Cfg) : f (F U) = f (SwapV i k U) := by
    apply loc
    intro l hl
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
    rw [ev]
    have cov := (p4Q2PZ37BGU_pairs i k ne).2.2.2.2.1 a
    by_cases h : MateU i k a = a
    · rw [if_neg (fun z => (Finset.mem_filter.mp (cov.mpr z)).2 h)]
      exact ((p4Q2PZ37BGU_signed i k ne a U).2 h).symm
    rw [if_pos (cov.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
  refine ⟨F,hf,?_⟩
  intro U
  have side (l : Ix) : SideE Fan Slot i k l (F U) = SideE Fan Slot i k l (SwapV i k U) :=
    eq ⟨SideE Fan Slot i k l,p4Q2PZ37BGN_side Fan Slot i k l⟩
      (p4Q2PZ37BGP_local (Equiv.refl IE) i k l).2.2 U
  rw [← p4Q2PZ37BGW_anti i k U,p4Q2PZ37BGN_split Fan Slot i k (F U),
    p4Q2PZ37BGN_split Fan Slot i k (SwapV i k U),side,side]

theorem p4Q2PZ37BGY_tilt (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix)
    (F : Cfg → Cfg) (hf : GoodV (DomV i k) F)
    (anti : ∀ U, DeltaE (Six (F U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k)
    (w : Obs) :
    let d := fun U => DeltaE (Six U Fan Slot) i k
    let g := fun U => w U - w (F U) * RatioX b (DomV i k) F U
    2 * (∫ U, w U * d U ∂μ) = (∫ U, g U * d U ∂μ) ∧
      4*(∫ U, w U * d U ∂μ)^2 ≤ Mom μ g * Mom μ d := by
  intro d g
  let R := RatioX b (DomV i k) F
  have cd : Continuous d := (p4Q2PZ37BGW_cont i k).2
  have cr : Continuous R := (p4Q2PZ37BGX_ratio b _ F hf.1).1
  have cw : Continuous (fun U => w U * d U) := w.continuous.mul cd
  have cp : Continuous (fun U => w (F U) * R U) := (w.continuous.comp hf.1).mul cr
  have cg : Continuous g := w.continuous.sub cp
  have z : (∫ U, w (F U) * d (F U) * R U ∂μ) = (∫ U, w U * d U ∂μ) :=
    p4Q2PZ37BGX_change b μ hi _ F hf.1 hf.2 ⟨_,cw⟩
  have eq (U : Cfg) : w (F U) * d (F U) * R U = -(w (F U) * R U * d U) := by
    rw [show d (F U) = -d U from anti U]
    ring
  simp_rw [eq] at z
  rw [integral_neg] at z
  have split : 2 * (∫ U, w U * d U ∂μ) = ∫ U, g U * d U ∂μ := by
    have iw := cw.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    have ip : Integrable (fun U => w (F U) * R U * d U) μ :=
      (cp.mul cd).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change _ = ∫ U, (w U - w (F U) * R U) * d U ∂μ
    simp_rw [sub_mul]
    rw [integral_sub iw ip]
    linarith only [z]
  have h := p4Q2PZ37BGW_cs μ g d cg cd
  rw [← split,mul_pow,show (2 : ℝ)^2 = 4 by norm_num] at h
  exact ⟨split,h⟩

theorem p4Q2PZ37BGY_far (m a C x d γ n r c : ℝ)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (sep : d ≤ 3*n) (hn : 0 ≤ n) (rate : 6*m*a ≤ γ)
    (pref : c*Real.exp (γ*r) ≤ C) (mix : |x| ≤ c*Real.exp (-γ*(n-r))) :
    |x| ≤ C*Real.exp (-((2*m)*a)*d) := by
  refine mix.trans (le_trans ?_ (mul_le_mul_of_nonneg_right pref (Real.exp_pos _).le))
  rw [mul_assoc c,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left sep (show 0 ≤ 2*m*a by positivity),
    mul_le_mul_of_nonneg_right rate hn]

theorem p4Q2PZ37BGY_near (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (s : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (L : KeysX → ℝ) (hl : ∀ q, 0 ≤ L q)
    (control : ∀ q : KeysX, ∃ T : Cfg → Cfg, GoodV (DomV q.1 q.2) T ∧
      (∀ U, DeltaE (Six (T U) Fan Slot) q.1 q.2 = -DeltaE (Six U Fan Slot) q.1 q.2) ∧
      Mom μ (fun U => GroupX s p w q U - GroupX s p w q (T U) * RatioX β (DomV q.1 q.2) T U)
        ≤ 4*a^2*(L q*u)^2) :
    |∑ n ∈ s, TermX μ (p n).1 (p n).2 (w n)| ≤ a*(12*∑ q, L q)*u := by
  rw [p4Q2PZ37BGX_pairs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show a*(12*∑ q, L q)*u = ∑ q, a*(12*L q)*u by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]]
  refine Finset.sum_le_sum fun q _ => ?_
  obtain ⟨T,ht,anti,v⟩ := control q
  have z := (p4Q2PZ37BGY_tilt β μ hi q.1 q.2 T ht anti (GroupX s p w q)).2
  have h := z.trans (mul_le_mul v (p4Q2PZ37BGX_Q μ q.1 q.2)
    (integral_nonneg (fun _ => sq_nonneg _)) (by positivity))
  have hp := hl q
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [h]

theorem p4Q2PZ37BGY_row (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX)
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, DecayX l i m a ≤ a → |F l| ≤ C * Real.exp (-((2*m)*a)*DistX l i))
    (near : ∀ l ∈ s, a < DecayX l i m a →
      ∃ (t : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (L : KeysX → ℝ) (R H : ℝ),
        (∑ k ∈ s, if b k = l then F k else 0) = (∑ n ∈ t, TermX μ (p n).1 (p n).2 (w n)) + R ∧
        (∀ q, 0 ≤ L q) ∧
        (∀ q : KeysX, ∃ T : Cfg → Cfg, GoodV (DomV q.1 q.2) T ∧
          (∀ U, DeltaE (Six (T U) Fan Slot) q.1 q.2 = -DeltaE (Six U Fan Slot) q.1 q.2) ∧
          Mom μ (fun U => GroupX t p w q U - GroupX t p w q (T U) * RatioX β (DomV q.1 q.2) T U)
            ≤ 4*a^2*(L q*DecayX l i m a)^2) ∧
        |R| ≤ a*H*DecayX l i m a ∧ 12*(∑ q, L q) + H ≤ C)
    (far : ∀ l ∈ s, DecayX l i m a ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    RowX s i F b a m ≤ a*C*(A+2/(m/2))^3 := by
  refine p4Q2PZ37BGC_row s a A (m/2) ha haA (by positivity) i _ (a*C) (mul_nonneg ha.le hC) ?_
  intro l hl
  have h : |∑ k ∈ s, if b k = l then F k else 0| ≤ a*C * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) := by
    rcases le_or_gt (Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) a with h | h
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((far l hl h l hl).2 rfl)]
        exact p4Q2PZ37BGF_tail _ C m a _ hC (mix l hl h) h
      · intro k hk ne
        exact if_neg (fun e => ne ((far l hl h k hk).1 e))
    · obtain ⟨t,p,w,L,R,H,eq,hl',control,rem,cap⟩ := near l hl h
      have z := p4Q2PZ37BGY_near β μ hi t p w a (DecayX l i m a) ha.le (Real.exp_pos _).le L hl' control
      rw [eq]
      refine (abs_add_le _ _).trans ((add_le_add z rem).trans ?_)
      rw [← add_mul,← mul_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap ha.le) (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a^3 * Real.exp ((m/2*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))).trans_eq ?_
  let d := (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)
  have eq : Real.exp ((m/2*a)*d) * Real.exp (-(m*a)*d) = Real.exp (-(m/2*a)*d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← eq]
  ring


theorem p4Q2PZ37BGY_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A : ℝ) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (mix : ∀ n, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ γ z r c : ℝ, 0 ≤ c ∧ DistX l (i n) ≤ 3*z ∧ 0 ≤ z ∧ 6*m*a n ≤ γ ∧
        c*Real.exp (γ*r) ≤ C ∧ |F n l| ≤ c*Real.exp (-γ*(z-r)))
    (near : ∀ n, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (t : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (L : KeysX → ℝ) (R H : ℝ),
        (∑ k ∈ s n, if b n k = l then F n k else 0) =
          (∑ j ∈ t, TermX (μ n) (p j).1 (p j).2 (w j)) + R ∧
        (∀ q, 0 ≤ L q) ∧
        (∀ q : KeysX, ∃ T : Cfg → Cfg, GoodV (DomV q.1 q.2) T ∧
          (∀ U, DeltaE (Six (T U) Fan Slot) q.1 q.2 = -DeltaE (Six U Fan Slot) q.1 q.2) ∧
          Mom (μ n) (fun U => GroupX t p w q U -
            GroupX t p w q (T U) * RatioX (β n) (DomV q.1 q.2) T U)
            ≤ 4*(a n)^2*(L q*DecayX l (i n) m (a n))^2) ∧
        |R| ≤ a n*H*DecayX l (i n) m (a n) ∧ 12*(∑ q, L q) + H ≤ C)
    (far : ∀ n, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n → ∀ k ∈ s n, b n k = l ↔ k = l) :
    (∀ n, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
    Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have bd (n : ℕ) := p4Q2PZ37BGY_row (β n) (μ n) (hi n) (s n) (i n) (F n) (b n) (a n) m C
    (scale n).1 hC (fun l hl h => by
      obtain ⟨γ,z,r,c,hc,sep,hz,rate,pref,dec⟩ := mix n l hl h
      exact p4Q2PZ37BGY_far _ _ _ _ _ γ z r c hm.le (scale n).1.le hc sep hz rate pref dec)
    (near n) (far n) A (scale n).2 hm
  have pos (n : ℕ) : 0 ≤ RowX (s n) (i n) (F n) (b n) (a n) m := by
    have h := (scale n).1
    apply Finset.sum_nonneg
    intro l _
    positivity
  have lim : Tendsto (fun n => a n*C*(A+2/(m/2))^3) atTop (𝓝 0) := by
    simpa using (ha.mul_const C).mul_const ((A+2/(m/2))^3)
  exact ⟨bd,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim pos bd⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_bump
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_lip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_cap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_min
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_concentrate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_align
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_anchor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_tilt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_far
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGY_uniform
