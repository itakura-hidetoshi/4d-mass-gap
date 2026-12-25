import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralInvolutiveProjectionWilsonTransferV5_PZ37BHE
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
local instance bhfProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHF_gain (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) (f : Cfg → ℝ) (cf : Continuous f) :
    let r := RatioX β D T
    Mom μ f = Mom μ (DE r T f) + Mom μ (CE r T f) ∧
    (Mom μ f = Mom μ (DE r T f) ↔ CE r T f =ᵐ[μ] (fun _ => 0)) := by
  intro r
  have hf : MemLp f 2 μ := (memLp_two_iff_integrable_sq cf.measurable.aestronglyMeasurable).mpr
    (p4Q2PZ37BHD_int μ (fun U => f U^2) (cf.pow 2))
  have h := (p4Q2PZ37BHE_compensated β μ hi D T ht inv f cf.measurable hf).2.2.2
    (fun _ => 0) measurable_const (memLp_const (0 : ℝ)) (Filter.Eventually.of_forall fun _ => zero_mul _)
  have pair := p4Q2PZ37BHE_pair r T inv (p4Q2PZ37BGX_ratio β D T ht.1).2
    (p4Q2PZ37BHE_ratio β D T inv) f
  have eq : (fun U => f U - CE r T f U) = DE r T f := funext fun U => (pair U).2.2.1
  have e := And.intro h.1 h.2.2
  simp only [sub_zero] at e
  rw [← eq]
  exact e

theorem p4Q2PZ37BHF_energy (β : ℝ) (hb : 0 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (p : IP) :
    Mom μ (BareE β D p) ≤ Mom μ (WE p) ∧ Mom μ (WE p) ≤ 2 * ∫ U, WE p U ∂μ := by
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  have cg : Continuous (BareE β D p) := cp.mul (continuous_const.sub (p4Q2PZ37BHD_Z β D).1)
  have iw := p4Q2PZ37BHD_int μ (fun U => WE p U^2) (cp.pow 2)
  constructor
  · refine integral_mono (p4Q2PZ37BHD_int μ (fun U => BareE β D p U^2) (cg.pow 2)) iw ?_
    intro U
    change (WE p U * (1-ZD β D U))^2 ≤ WE p U^2
    rw [mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    have h := (p4Q2PZ37BHD_mass β hb D μ).2 U
    have z := (p4Q2PZ37BHD_Z β D).2.1 U
    nlinarith [mul_nonneg z.le (sub_nonneg.mpr h)]
  · rw [← integral_const_mul]
    refine integral_mono iw ((p4Q2PZ37BHD_int μ (WE p) cp).const_mul 2) ?_
    intro U
    change (1-chi (IH U p))^2 ≤ 2*(1-chi (IH U p))
    obtain ⟨a,b⟩ := abs_le.mp (p4Q2PZ37AWJ_char_abs (IH U p))
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr a)]

theorem p4Q2PZ37BHF_residual (β : ℝ) (hb : 0 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) (p : IP) :
    let r := RatioX β D T
    let g := BareE β D p
    Mom μ (DE r T g) ≤ Mom μ g ∧
    Mom μ (DE r T g) ≤ 2 * (∫ U, WE p U ∂μ) - Mom μ (CE r T g) := by
  intro r g
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  have cg : Continuous g := cp.mul (continuous_const.sub (p4Q2PZ37BHD_Z β D).1)
  have eq : Mom μ g = Mom μ (DE r T g) + Mom μ (CE r T g) :=
    (p4Q2PZ37BHF_gain β μ hi D T ht inv g cg).1
  obtain ⟨a,b⟩ := p4Q2PZ37BHF_energy β hb μ D p
  have pos : 0 ≤ Mom μ (CE r T g) := integral_nonneg fun _ => sq_nonneg _
  exact ⟨by rw [eq]; exact le_add_of_nonneg_right pos, le_sub_iff_add_le.mpr (eq.symm.trans_le (a.trans b))⟩

theorem p4Q2PZ37BHF_sqrt (x y R B : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : x ≤ 2*R) (b : y ≤ 128*B) :
    Real.sqrt (x*y) ≤ 16*Real.sqrt (R*B) := by
  have h := mul_le_mul a b hy (hx.trans a)
  calc
    _ ≤ Real.sqrt (16^2*(R*B)) := Real.sqrt_le_sqrt (h.trans_eq (by ring))
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16^2),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 16)]

theorem p4Q2PZ37BHF_local (β : ℝ) (hb : 1 ≤ β) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (symm : ∀ p q : IP, (∫ U, WE p U ∂μ) = ∫ U, WE q U ∂μ)
    (i k : Ix) (ne : i ≠ k) (p : IP) :
    let B := 6*RateC β + CA/β
    |PhiE μ i k (WE p)| ≤ 16*Real.sqrt (RateC β * B) ∧
    ∃ T : Cfg → Cfg, GoodV (DomV i k) T ∧ Function.Involutive T ∧
      (∀ U, DD i k (T U) = -DD i k U) ∧
      |PhiE μ i k (WE p)| ≤ 12*Real.exp (-β*(if i.2 = k.2 then 56 else 72)) +
        16*Real.sqrt ((RateC β - Mom μ (CE (RatioX β (DomV i k) T) T (BareE β (DomV i k) p))/2) * B) := by
  intro B
  obtain ⟨T,ht,inv,anti⟩ := p4Q2PZ37BHE_exchange i k
  have bp : 0 ≤ β := zero_le_one.trans hb
  have loc := p4Q2PZ37BHC_local β hb μ hi p (symm p)
  have q : Mom μ (DD i k) ≤ 128*B := (p4Q2PZ37BHC_Q β hb μ hi symm i k).2
  have pos (f : Cfg → ℝ) : 0 ≤ Mom μ f := integral_nonneg fun _ => sq_nonneg _
  have cp : Continuous (WE p) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))
  constructor
  · have e := (p4Q2PZ37BHF_energy β bp μ (DomV i k) p).2
    have h := p4Q2PZ37BGW_cs μ (WE p) (DD i k) cp (p4Q2PZ37BGW_cont i k).2
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt h).trans
      (p4Q2PZ37BHF_sqrt _ _ _ _ (pos _) (pos _) (e.trans (mul_le_mul_of_nonneg_left loc (by norm_num))) q))
  · refine ⟨T,ht,inv,anti,?_⟩
    let D := DomV i k
    let r := RatioX β D T
    let g := BareE β D p
    let v := fun U => WE p U * ZD β D U
    have e : Mom μ (DE r T g) ≤ 2 * (∫ U, WE p U ∂μ) - Mom μ (CE r T g) :=
      (p4Q2PZ37BHF_residual β bp μ hi D T ht inv p).2
    obtain ⟨_,loss,small⟩ := p4Q2PZ37BHE_transfer β μ hi i k ne T ht inv anti p
    have l : LossE μ r T g i k ≤ 16*Real.sqrt ((RateC β - Mom μ (CE r T g)/2)*B) :=
      p4Q2PZ37BHF_sqrt _ _ _ _ (pos _) (pos _) (by linarith only [loc,e]) q
    have z := (abs_add_le (PhiE μ i k v) (PhiE μ i k (WE p) - PhiE μ i k v)).trans
      (add_le_add small (loss.trans l))
    rw [show PhiE μ i k v + (PhiE μ i k (WE p) - PhiE μ i k v) = PhiE μ i k (WE p) by ring] at z
    exact z

theorem p4Q2PZ37BHF_signed (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k)
    (T : Cfg → Cfg) (ht : GoodV (DomV i k) T) (inv : Function.Involutive T)
    (anti : ∀ U, DD i k (T U) = -DD i k U)
    (s : Finset (IdxU × Fin 3)) (w : IdxU × Fin 3 → ℝ) (face : IdxU × Fin 3 → IP) (M : ℝ) :
    let D := DomV i k
    let X := fun n => w n * PhiE μ i k (WE (face n))
    let Y := fun n => w n * PhiE μ i k (fun U => WE (face n) U * ZD β D U)
    M - (∑ n ∈ s, Y n) = (M - ∑ n ∈ s, X n) +
      ∑ n ∈ s, w n * PhiE μ i k (DE (RatioX β D T) T (BareE β D (face n))) := by
  intro D X Y
  have e (n : IdxU × Fin 3) : w n * PhiE μ i k (DE (RatioX β D T) T (BareE β D (face n))) = X n - Y n := by
    unfold X Y
    rw [← (p4Q2PZ37BHE_transfer β μ hi i k ne T ht inv anti (face n)).1, mul_sub]
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  ring

theorem p4Q2PZ37BHF_near (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k)
    (T : Cfg → Cfg) (ht : GoodV (DomV i k) T) (inv : Function.Involutive T)
    (anti : ∀ U, DD i k (T U) = -DD i k U)
    (p : IdxU × Fin 3 → IP) (v : IdxU × Fin 3 → ℝ) (M a u C L H : ℝ)
    (ha : 0 < a) (hu : 0 ≤ u) (hl : 0 ≤ L) (cap : 12*L+H ≤ C)
    (amp : ∀ x ∈ StepsU i k, |v x| ≤ L*u)
    (gap : Real.log (if i.2 = k.2 then 18 else 27) - Real.log a ≤ β*(if i.2 = k.2 then 56 else 72))
    (loss : |M - ∑ x ∈ StepsU i k, v x*PhiE μ i k (fun U => WE (p x) U * ZD β (DomV i k) U)| ≤ a*H*u) :
    |M| ≤ a*C*u := by
  let s := StepsU i k
  let Y := fun x => v x * PhiE μ i k (fun U => WE (p x) U * ZD β (DomV i k) U)
  let N : ℝ := if i.2 = k.2 then 56 else 72
  let l : ℝ := if i.2 = k.2 then 18 else 27
  have lp : 0 < l := by unfold l; split <;> norm_num
  have count : (s.card : ℝ) ≤ Real.exp (Real.log l) := by
    rw [Real.exp_log lp]
    unfold s l
    rw [(p4Q2PZ37BGU_pairs i k ne).2.2.2.2.2.2.2]
    split <;> norm_num
  have z := p4Q2PZ37BHE_transfer β μ hi i k ne T ht inv anti
  have y : |∑ x ∈ s, Y x| ≤ a*(12*L)*u := by
    refine p4Q2PZ37BGF_entropy s Y a (β*N) (Real.log l) (12*L) u ha (by positivity)
      hu count gap ?_
    intro x hx
    unfold Y
    rw [abs_mul]
    refine (mul_le_mul (amp x hx) (z (p x)).2.2 (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [neg_mul]
    unfold N
    ring
  have d : |M - ∑ x ∈ s, Y x| ≤ a*H*u := loss
  calc
    |M| = |(M - ∑ x ∈ s, Y x) + ∑ x ∈ s, Y x| := by rw [sub_add_cancel]
    _ ≤ a*H*u + a*(12*L)*u := (abs_add_le _ _).trans (add_le_add d y)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap ha.le) hu]

theorem p4Q2PZ37BHF_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A κ : ℝ) (hm : 0 < m) (hC : 0 ≤ C) (hk : 1/56 < κ)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (slope : ∀ᶠ n in atTop, κ*(-Real.log (a n)) ≤ β n)
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      |F n l| ≤ C * Real.exp (-((2*m)*a n)*DistX l (i n)))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (j k : Ix) (T : Cfg → Cfg) (p : IdxU × Fin 3 → IP) (v : IdxU × Fin 3 → ℝ) (L H : ℝ),
        j ≠ k ∧ GoodV (DomV j k) T ∧ Function.Involutive T ∧
        (∀ U, DD j k (T U) = -DD j k U) ∧ 0 ≤ L ∧ 12*L+H ≤ C ∧
        (∀ x ∈ StepsU j k, |v x| ≤ L*DecayX l (i n) m (a n)) ∧
        |(∑ t ∈ s n, if b n t = l then F n t else 0) -
          ∑ x ∈ StepsU j k, v x*PhiE (μ n) j k (fun U => WE (p x) U * ZD (β n) (DomV j k) U)| ≤ a n*H*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have gap := p4Q2PZ37BHE_steps a β κ (fun n => (scale n).1) ha slope hk
  have bd : ∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3 := by
    filter_upwards [gap,mix,far,near] with n hg hmix hfar hnear
    refine p4Q2PZ37BHD_row (β n) (μ n) (hi n) (s n) (i n) (F n) (b n)
      Encodable.encode Encodable.encode_injective (fun _ => default) (fun _ => 0)
      (a n) m C A (scale n).1 hC (scale n).2 hm ?_
    intro l hl
    right
    rcases le_or_gt (DecayX l (i n) m (a n)) (a n) with h|h
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((hfar l hl h l hl).2 rfl)]
        exact p4Q2PZ37BGF_tail _ C m (a n) _ hC (hmix l hl h) h
      · intro k hk' ne
        exact if_neg (fun e => ne ((hfar l hl h k hk').1 e))
    obtain ⟨j,k,T,p,v,L,H,ne,ht,inv,anti,hl',cap,amp,loss⟩ := hnear l hl h
    refine p4Q2PZ37BHF_near (β n) (μ n) (hi n) j k ne T ht inv anti p v _ (a n)
      _ C L H (scale n).1 (Real.exp_pos _).le hl' cap amp ?_ loss
    split
    · exact hg.1
    · exact hg.2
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

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHF_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHF_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHF_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHF_sqrt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHF_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHF_signed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHF_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHF_uniform
