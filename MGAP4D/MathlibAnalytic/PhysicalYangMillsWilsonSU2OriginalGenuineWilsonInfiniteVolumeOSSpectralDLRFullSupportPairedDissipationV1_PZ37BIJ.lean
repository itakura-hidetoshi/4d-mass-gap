import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralCompactDetectionNetFluxV1_PZ37BII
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
local instance bijProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BIJ_map (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (S : Cfg → Cfg) (cs : Continuous S)
    (back : ∀ x, S (T x) = x) :
    μ.map S = μ.withDensity (fun U => ENNReal.ofReal (RatioX β D T U)) := by
  let r := RatioX β D T
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  let d := fun U => ENNReal.ofReal (r U)
  have md : Measurable d := cr.measurable.ennreal_ofReal
  have lt : ∀ᵐ U ∂μ, d U < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have eq (U : Cfg) : (d U).toReal = r U := ENNReal.toReal_ofReal (pr U).le
  have m : μ.withDensity d Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ U, ENNReal.ofReal (r U) ∂μ) = 1
    have one : (∫ U, r U ∂μ) = 1 := p4Q2PZ37BHD_first β μ hi D T ht
    rw [← ofReal_integral_eq_lintegral_ofReal (p4Q2PZ37BHD_int μ r cr)
      (Filter.Eventually.of_forall fun U => (pr U).le),one,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure (μ.withDensity d) := ⟨m⟩
  change μ.map S = μ.withDensity d
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have h := p4Q2PZ37BGX_change β μ hi D T ht.1 ht.2
    ⟨fun U => f (S U),f.continuous.comp cs⟩
  change (∫ U, f (S (T U))*r U ∂μ) = ∫ U, f (S U) ∂μ at h
  simp_rw [back] at h
  have mf : StronglyMeasurable (fun x => f x) := f.continuous.stronglyMeasurable
  rw [integral_map_of_stronglyMeasurable cs.measurable mf,
    integral_withDensity_eq_integral_toReal_smul md lt,← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    change f U * r U = (d U).toReal • f U
    rw [eq,smul_eq_mul,mul_comm])

local notation "LeftJ" => (fun (D : Finset IE) (g U : Cfg) (e : IE) =>
  ite (e ∈ D) (g e * U e) (U e))

theorem p4Q2PZ37BIJ_left (D : Finset IE) (g : Cfg) :
    GoodV D (LeftJ D g) := by
  refine ⟨continuous_pi fun e => ?_,?_⟩
  · by_cases h : e ∈ D
    · simp only [if_pos h]
      exact continuous_const.mul (continuous_apply e)
    · simp only [if_neg h]
      exact continuous_apply e
  intro A
  let f : ↥D → G → G := fun j x => g j.val * x
  have ha (j : ↥D) : MeasurePreserving (f j) DH DH := by
    simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G (g j.val) 1
  have hi : iIndepFun (fun e : ↥D => fun x : ↥D → G => f e (x e)) (Measure.pi fun _ : ↥D => DH) := by
    exact iIndepFun_pi (μ := fun _ : ↥D => DH)
      (X := f) (fun e => (ha e).measurable.aemeasurable)
  have hm (e : ↥D) : Measurable (fun x : ↥D → G => f e (x e)) :=
    (ha e).measurable.comp (measurable_pi_apply e)
  refine ⟨fun x e => f e (x e),⟨measurable_pi_lambda _ hm,?_⟩,?_⟩
  · change (Measure.pi fun _ : ↥D => DH).map (fun x e => f e (x e)) = Measure.pi fun _ : ↥D => DH
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e : ↥D => (hm e).aemeasurable)).mp hi]
    congr 1
    funext e
    change (Measure.pi (fun _ : ↥D => DH)).map (f e ∘ Function.eval e) = _
    rw [← Measure.map_map (ha e).measurable (measurable_pi_apply e),Measure.pi_map_eval]
    simpa using (ha e).map_eq
  · intro x
    funext e
    by_cases h : e ∈ D <;> simp [p4Q2PZ37AYF_patch,h,f]

theorem p4Q2PZ37BIJ_quasi (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (g : Cfg) :
    Measure.QuasiMeasurePreserving (LeftJ D g) μ μ := by
  have c := (p4Q2PZ37BIJ_left D g).1
  have back (x : Cfg) : LeftJ D g (LeftJ D (fun l => (g l)⁻¹) x) = x := by
    funext e
    by_cases h : e ∈ D <;> simp [h]
  refine ⟨c.measurable,?_⟩
  rw [p4Q2PZ37BIJ_map b μ hi D _ (p4Q2PZ37BIJ_left D (fun l => (g l)⁻¹)) _ c back]
  exact withDensity_absolutelyContinuous _ _

theorem p4Q2PZ37BIJ_full (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (A : Set Cfg) (closed : IsClosed A) (mass : ∀ᵐ U ∂μ, U ∈ A) :
    ∀ V, V ∈ A := by
  let g : ℕ → Cfg := TopologicalSpace.denseSeq Cfg
  have dg : DenseRange g := TopologicalSpace.denseRange_denseSeq Cfg
  have a : ∀ᵐ U ∂μ, ∀ (D : Finset IE) (n : ℕ), LeftJ D (g n) U ∈ A :=
    ae_all_iff.mpr fun D => ae_all_iff.mpr fun n => (p4Q2PZ37BIJ_quasi b μ hi D (g n)).ae mass
  obtain ⟨U,hU⟩ := a.exists
  have allg (D : Finset IE) (v : Cfg) : LeftJ D v U ∈ A := by
    have c : Continuous (fun w : Cfg => LeftJ D w U) := by
      apply continuous_pi
      intro e
      by_cases h : e ∈ D
      · simp only [if_pos h]
        exact (continuous_apply e).mul continuous_const
      · simp only [if_neg h]
        exact continuous_const
    exact closure_minimal (show Set.range g ⊆ (fun w => LeftJ D w U) ⁻¹' A by
      rintro _ ⟨n,rfl⟩
      exact hU D n) (closed.preimage c) (dg v)
  intro V
  let v : Cfg := fun e => V e * (U e)⁻¹
  have lim : Tendsto (fun D : Finset IE => LeftJ D v U) atTop (𝓝 V) := by
    apply tendsto_pi_nhds.mpr
    intro l
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({l} : Finset IE)] with D hD
    have h : l ∈ D := hD (Finset.mem_singleton_self _)
    simp [h,v]
  exact closed.mem_of_tendsto lim (Eventually.of_forall fun D => allg D v)

local notation "ShiftE" => (fun (a : Site) (e : IE) => ((Prod.fst e + a, Prod.snd e) : IE))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
local notation "Region" => (fun (a : Site) (D : Finset IE) => Finset.image (ShiftE a) D)
local notation "Idx" => (fun (a : Site) (D : Finset IE) (e : D) =>
  (Subtype.mk (ShiftE a (Subtype.val e)) (Finset.mem_image_of_mem (ShiftE a) (Subtype.property e)) : Subtype (fun u : IE => u ∈ Region a D)))

local notation "ConjJ" => (fun (z : Site) (A : Cfg → Cfg) (U : Cfg) =>
  Tr z (A (Tr (-z) U)))

theorem p4Q2PZ37BIJ_translate (D : Finset IE) (a : Site) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) :
    GoodV (Region a D) (ConjJ a T) ∧ Function.Involutive (ConjJ a T) ∧
      ∀ U : Cfg, ConjJ a T (fun l => U (l.1-a,l.2)) = fun l => T U (l.1-a,l.2) := by
  have cancel (z : Site) (U : Cfg) : Tr z (Tr (-z) U) = U := by
    rw [(p4Q2PZ37BCX_shift z).2.2.2.2.2,add_neg_cancel]
    exact (p4Q2PZ37BCX_shift 0).2.2.2.2.1 U
  have back (U : Cfg) : Tr (-a) (Tr a U) = U := by
    simpa only [neg_neg] using cancel (-a) U
  refine ⟨⟨(p4Q2PZ37BCX_shift a).1.comp (ht.1.comp (p4Q2PZ37BCX_shift (-a)).1),?_⟩,?_,?_⟩
  · intro B
    let A := Tr (-a) B
    obtain ⟨S,hS,eS⟩ := ht.2 A
    let act := fun y : ↥(Region a D) → G => fun e : D => y (Idx a D e)
    have hp (y : ↥(Region a D) → G) :
        Tr a (Patch D A (act y)) = Patch (Region a D) (Tr a A) y := by
      funext e
      by_cases he : ShiftE (-a) e ∈ D
      · have hm : e ∈ Region a D := Finset.mem_image.mpr
          ⟨_,he,(p4Q2PZ37BCX_shift a).2.2.1 e⟩
        simp only [p4Q2PZ37AYF_patch,dif_pos he,dif_pos hm,act]
        apply congrArg y
        exact Subtype.ext ((p4Q2PZ37BCX_shift a).2.2.1 e)
      · have hm : e ∉ Region a D := by
          intro h
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
          exact he (by rw [(p4Q2PZ37BCX_shift a).2.2.2.1]; exact hu)
        simp only [p4Q2PZ37AYF_patch,dif_neg he,dif_neg hm]
    let un := fun x : ↥D → G => fun e : ↥(Region a D) => x
      ⟨ShiftE (-a) e.val,by
        obtain ⟨j,hj,h⟩ := Finset.mem_image.mp e.property
        rw [← h,(p4Q2PZ37BCX_shift a).2.2.2.1]
        exact hj⟩
    have left (y : ↥(Region a D) → G) : un (act y) = y := by
      funext e
      apply congrArg y
      exact Subtype.ext ((p4Q2PZ37BCX_shift a).2.2.1 e.val)
    have right (x : ↥D → G) : act (un x) = x := by
      funext e
      apply congrArg x
      exact Subtype.ext ((p4Q2PZ37BCX_shift a).2.2.2.1 e.val)
    have ma : MeasurePreserving act (HaarU (Region a D)) (HaarU D) := p4Q2PZ37BCX_haar D a
    have mu : MeasurePreserving un (HaarU D) (HaarU (Region a D)) := by
      have h : Measurable un := measurable_pi_lambda _ (fun e => measurable_pi_apply _)
      refine ⟨h,?_⟩
      rw [← ma.map_eq,Measure.map_map h ma.measurable,show un ∘ act = id from funext left,Measure.map_id]
    have patch (y : ↥(Region a D) → G) : Tr a (Patch D A (act y)) = Patch (Region a D) B y := by
      rw [hp,show Tr a A = B from cancel a B]
    refine ⟨un ∘ S ∘ act,mu.comp (hS.comp ma),?_⟩
    intro y
    change Tr a (T (Tr (-a) (Patch (Region a D) B y))) =
      Patch (Region a D) B (un (S (act y)))
    rw [← patch y,back,eS,← patch (un (S (act y))),right]
  · intro U
    change Tr a (T (Tr (-a) (Tr a (T (Tr (-a) U))))) = U
    rw [back,inv (Tr (-a) U),cancel]
  · intro U
    simp only [sub_eq_add_neg]
    change Tr a (T (Tr (-a) (Tr a U))) = Tr a (T U)
    rw [back]

theorem p4Q2PZ37BIJ_family :
    ∃ (A : Cfg → Cfg) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
      GoodV SixZ A ∧
      (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i)) ∧
      (∀ i, GoodV (D i) (T i)) ∧ (∀ i, Function.Involutive (T i)) ∧
      (∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2)) ∧
      (∀ i, ∃ z : Site, T i = ConjJ z A) := by
  obtain ⟨B,good,act,_,_,inv⟩ := p4Q2PZ37BHZ_action
  let g := GenS (0,false) (0,true)
  let z := Function.invFun (Encodable.encode : Site → ℕ)
  have h (n : ℕ) := p4Q2PZ37BIJ_translate SixZ (z n) (B g) (good g) (inv _ _)
  refine ⟨B g,fun n => Region (z n) SixZ,fun n => ConjJ (z n) (B g),
    good g,act g,fun n => (h n).1,fun n => (h n).2.1,?_,fun n => ⟨z n,rfl⟩⟩
  intro a
  refine ⟨Encodable.encode a,?_⟩
  have ez : z (Encodable.encode a) = a := Function.leftInverse_invFun Encodable.encode_injective a
  change ∀ U : Cfg, ConjJ (z (Encodable.encode a)) (B g) (fun l => U (l.1-a,l.2)) =
    fun l => B g U (l.1-a,l.2)
  rw [ez]
  exact (p4Q2PZ37BIJ_translate SixZ a (B g) (good g) (inv _ _)).2.2

theorem p4Q2PZ37BIJ_step (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (good : GoodV D T) (inv : Function.Involutive T)
    (P : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ) (rep : ∀ f, ⇑(P f) =ᵐ[μ] ProjE b D T (⇑f))
    (f g : Obs) (eq : ∀ U, g U = ProjE b D T f U) :
    P (I2[μ] f) = I2[μ] g := by
  have qm : Measure.QuasiMeasurePreserving T μ μ := by
    refine ⟨good.1.measurable,?_⟩
    rw [p4Q2PZ37BHE_map b μ hi D T good inv]
    exact withDensity_absolutelyContinuous _ _
  have ef := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) f
  have eg := ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) g
  apply Lp.ext
  refine (rep _).trans (EventuallyEq.trans ?_ eg.symm)
  filter_upwards [ef,qm.ae ef] with U a c
  change ((I2[μ] f) U + RatioX b D T U * (I2[μ] f) (T U))/(1+RatioX b D T U) = g U
  rw [a,c,eq U]

theorem p4Q2PZ37BIJ_kernel (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ (m : Set.Iic (inferInstance : MeasurableSpace Cfg)) (A : Cfg → Cfg)
      (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
      m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
      GoodV SixZ A ∧
      (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i)) ∧
      (∀ i, GoodV (D i) (T i)) ∧ (∀ i, Function.Involutive (T i)) ∧
      (∀ z : Site, ∃ i, T i = ConjJ z A) ∧ (∀ i, ∃ z : Site, T i = ConjJ z A) ∧
      ((∀ (F : Finset IE) (f : Obs), Local F f → ∃ K : Set Obs, IsCompact K ∧ f ∈ K ∧
        ∀ g ∈ K, ∀ i, ∃ h ∈ K, ∀ U, h U = ProjE b (D i) (T i) g U) →
        ∀ x : Lp ℝ 2 μ, (∀ i, ∀ᵐ U ∂μ, x (T i U) = x U) →
          condExpL2 ℝ ℝ m.property x = 0 → x = 0) := by
  obtain ⟨m,space⟩ := p4Q2PZ37BIE_spacetime
  obtain ⟨A,D,T,ha,act,good,inv,cover,ran⟩ := p4Q2PZ37BIJ_family
  have onto (z : Site) : ∃ i, T i = ConjJ z A := by
    obtain ⟨i,h⟩ := cover z
    refine ⟨i,?_⟩
    funext U
    have a := h (Tr (-z) U)
    simp only [sub_eq_add_neg] at a
    have e : Tr z (Tr (-z) U) = U := by
      rw [(p4Q2PZ37BCX_shift z).2.2.2.2.2,add_neg_cancel]
      exact (p4Q2PZ37BCX_shift 0).2.2.2.2.1 U
    change T i (Tr z (Tr (-z) U)) = Tr z (A (Tr (-z) U)) at a
    rw [e] at a
    exact a
  refine ⟨m,A,D,T,space,ha,act,good,inv,onto,ran,?_⟩
  intro compact
  refine p4Q2PZ37BII_kernel b μ hi (p4Q2PZ37BIJ_full b μ hi) m space D T good inv A ha act cover ?_
  intro P rep F f loc
  obtain ⟨K,ck,hf,stable⟩ := compact F f loc
  refine ⟨(I2[μ]) '' K,ck.image (I2[μ]).continuous,?_,?_⟩
  · intro L
    induction L with
    | nil => exact ⟨f,hf,rfl⟩
    | cons i L ih =>
      obtain ⟨g,hg,e⟩ := ih
      obtain ⟨h,hh,eh⟩ := stable g hg i
      refine ⟨h,hh,?_⟩
      rw [List.foldr_cons,← e]
      exact (p4Q2PZ37BIJ_step b μ hi _ _ (good i) (inv i) _ (rep i) g h eh).symm
  · rintro _ ⟨g,_,rfl⟩ _
    exact ⟨g,g.continuous,ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) g⟩

theorem p4Q2PZ37BIJ_smooth (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (good : ∀ i, GoodV (D i) (T i)) (inv : ∀ i, Function.Involutive (T i))
    (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (cover : ∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2))
    (x : Lp ℝ 2 μ) (fix : ∀ i, ∀ᵐ U ∂μ, x (T i U) = x U)
    (q : condExpL2 ℝ ℝ m.property x = 0)
    (S : Lp ℝ 2 μ → Lp ℝ 2 μ)
    (pres : ∀ y : Lp ℝ 2 μ, (∀ i, ∀ᵐ U ∂μ, y (T i U) = y U) →
      ∀ i, ∀ᵐ U ∂μ, S y (T i U) = S y U)
    (reg : ∃ f : Cfg → ℝ, Continuous f ∧ ⇑(S x) =ᵐ[μ] f) :
    ‖x‖^2 + ‖S x‖^2 = ‖x-S x‖^2 := by
  obtain ⟨f,cf,ef⟩ := reg
  have a := p4Q2PZ37BII_space b μ hi (p4Q2PZ37BIJ_full b μ hi) m space D T good inv A ha act cover
    (S x) (pres x fix) f cf ef
  have z := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property x (S x) a
  rw [q] at z
  change ⟪(0 : Lp ℝ 2 μ),S x⟫_ℝ = ⟪x,S x⟫_ℝ at z
  rw [inner_zero_left] at z
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm x (S x),← z]
  ring

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem p4Q2PZ37BIJ_degree (e : ℕ → ℝ) (N : ℕ) (E M R : ℝ)
    (pos : ∀ l, 0 ≤ e l)
    (mass : ∀ S : Finset ℕ, (∑ l ∈ S, e l) ≤ E)
    (energy : ∀ S : Finset ℕ, (∑ l ∈ S, (l:ℝ)*(l+2)*e l) ≤ M)
    (tail : Tendsto (fun k : ℕ => ∑ l ∈ Finset.Ico N k, e l) atTop (𝓝 R)) :
    ((N:ℝ)+1)^2*R ≤ M+E := by
  apply le_of_tendsto (tail.const_mul (((N:ℝ)+1)^2))
  filter_upwards with k
  rw [Finset.mul_sum]
  refine le_trans ?_ (add_le_add (energy (Finset.Ico N k)) (mass (Finset.Ico N k)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have h : (N:ℝ) ≤ l := by exact_mod_cast (Finset.mem_Ico.mp hl).1
  have a : ((N:ℝ)+1)^2 ≤ ((l:ℝ)+1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact (mul_le_mul_of_nonneg_right a (pos l)).trans (by apply le_of_eq; ring)

theorem p4Q2PZ37BIJ_modes [CompleteSpace H] (x u : ℕ → H)
    (unit : ∀ n, ‖x n‖ = 1) (nz : ∀ n, 0 < ‖u n‖) (normed : ∀ n, x n = ‖u n‖⁻¹ • u n)
    (data : ∀ ε : ℝ, 0 < ε → ∃ (w : ℕ → H) (e : ℕ → ℕ → ℝ) (M : ℝ),
      (∀ n, ‖u n-w n‖ ≤ ε*‖u n‖) ∧ (∀ n l, 0 ≤ e n l) ∧
      (∀ n (S : Finset ℕ), (∑ l ∈ S, e n l) ≤ ‖u n‖^2) ∧
      (∀ n (S : Finset ℕ), (∑ l ∈ S, (l:ℝ)*(l+2)*e n l) ≤ M*‖u n‖^2) ∧
      ∀ N, ∃ V : Submodule ℝ H, FiniteDimensional ℝ V ∧ ∀ n, ∃ y : V,
        Tendsto (fun k : ℕ => ∑ l ∈ Finset.Ico N k, e n l) atTop (𝓝 (‖w n-y.val‖^2))) :
    IsCompact (closure (Set.range x)) := by
  apply p4Q2PZ37BII_modes x u unit nz normed
  intro ε he
  obtain ⟨w,e,M,win,pos,mass,en,tail⟩ := data ε he
  refine ⟨w,M+1,win,fun N => ?_⟩
  obtain ⟨V,fin,t⟩ := tail N
  refine ⟨V,fin,fun n => ?_⟩
  obtain ⟨y,hy⟩ := t n
  have b := p4Q2PZ37BIJ_degree (e n) N _ _ _ (pos n) (mass n) (en n) hy
  refine ⟨y,?_⟩
  have c : (N:ℝ)+1 ≤ ((N:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  rw [add_mul M 1,one_mul]
  exact (mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans b

theorem p4Q2PZ37BIJ_double (P Q R : H →ₗ[ℝ] H) (x : H)
    (sym : ∀ f g, ⟪P f,g⟫_ℝ = ⟪f,P g⟫_ℝ) (idem : ∀ z, P (P z) = P z)
    (sr : ∀ f g, ⟪R f,g⟫_ℝ = ⟪f,R g⟫_ℝ) (ir : ∀ z, R (R z) = R z)
    (absorb : ∀ z, Q (P z) = Q z) (c d : ℝ)
    (base : ‖Q x‖ ≤ c*‖x‖) (drift : ‖(R-Q) (P x)‖ ≤ d*‖x‖) (gap : c+d ≤ 1) :
    ‖R (P x)‖^2 ≤ (1-(1-c-d)^2/2)*‖x‖^2 := by
  have h := p4Q2PZ37BII_loss P Q R x absorb c d base drift gap
  have a := p4Q2PZ37BIF_loss (fun _ => P) (fun _ => sym) (fun _ => idem) x 0
  have b := p4Q2PZ37BIF_loss (fun _ => R) (fun _ => sr) (fun _ => ir) (P x) 0
  linarith only [a,b,h]

end

theorem p4Q2PZ37BIJ_move (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (g : Cfg → ℝ) (cg : Continuous g) (r : ℝ) (k : ℕ)
    (W : ℕ → (Cfg → ℝ) → Prop) (gen : ∀ j < k, (fun (b : ℝ) (μ : Measure Cfg) (g : Cfg → ℝ) (r : ℝ) (W : ℕ → (Cfg → ℝ) → Prop) (j : ℕ) => ∀ h, W j h → Continuous h → ∃ (D E : Finset IE) (T R : Cfg → Cfg), GoodV D T ∧ Function.Involutive T ∧ (∀ U, g (T U) = g U) ∧ GoodV E R ∧ Function.Involutive R ∧ (∀ U, g (R U) = g U) ∧ (let p := ProjE b D T h; let q := ProjE b E R p; r*Mom μ h ≤ Mom μ (fun U => h U-p U)+Mom μ (fun U => p U-q U) ∧ W (j+1) q)) b μ g r W j)
    (f : Cfg → ℝ) (cf : Continuous f) (start : W 0 f) :
    ∃ h, Continuous h ∧ W k h ∧ (∫ U, f U*g U ∂μ) = (∫ U, h U*g U ∂μ) ∧
      Mom μ h ≤ Real.exp (-r*k)*Mom μ f := by
  induction k with
  | zero => exact ⟨f,cf,start,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨h,ch,wh,stay,dec⟩ := ih (fun l hl => gen l (Nat.lt_succ_of_lt hl))
    obtain ⟨D,E,T,R,ht,it,ft,hr,ir,fr,a⟩ := gen j (Nat.lt_succ_self _) h wh ch
    let p := ProjE b D T h
    let q := ProjE b E R p
    have cp : Continuous p := p4Q2PZ37BIE_cont b _ _ ht h ch
    have cq : Continuous q := p4Q2PZ37BIE_cont b _ _ hr p cp
    obtain ⟨e,u⟩ := p4Q2PZ37BHZ_pairing b μ hi _ _ ht it h p g ch cp cg ft rfl
    obtain ⟨e',v⟩ := p4Q2PZ37BHZ_pairing b μ hi _ _ hr ir p q g cp cq cg fr rfl
    refine ⟨q,cq,a.2,(stay.trans e).trans e',?_⟩
    change Mom μ h = Mom μ (fun U => h U-p U) + Mom μ p at u
    change Mom μ p = Mom μ (fun U => p U-q U) + Mom μ q at v
    have loss : r*Mom μ h ≤ Mom μ (fun U => h U-p U)+Mom μ (fun U => p U-q U) := a.1
    have first : Mom μ q ≤ (1-r)*Mom μ h := by linarith only [u,v,loss]
    have nn : 0 ≤ Mom μ h := integral_nonneg fun _ => sq_nonneg _
    rw [Nat.cast_succ,mul_add,mul_one,add_comm,Real.exp_add,mul_assoc]
    exact first.trans (mul_le_mul (by linarith only [Real.add_one_le_exp (-r)]) dec nn
      (Real.exp_pos _).le)

theorem p4Q2PZ37BIJ_zero (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ) :
    (∑ z ∈ NodesI S p i j, FluxH S p i j w z) = 0 := by
  let N := NodesI S p i j
  let B := fun (x : NodeH) (a : ℝ) (z : NodeH) => if x = z then a else 0
  have single (x : NodeH) (hx : x ∈ N) (a : ℝ) : (∑ z ∈ N, B x a z) = a := by
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [B]
    intro z _ ne
    simp [B,Ne.symm ne]
  change (∑ z ∈ N, ∑ l ∈ S, (B (p l,i l) (w l) z-B (p l,j l) (w l) z)) = 0
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l hl => ?_
  have a : (p l,i l) ∈ N := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl)
  have b : (p l,j l) ∈ N := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl)
  rw [Finset.sum_sub_distrib,single _ a,single _ b,sub_self]

theorem p4Q2PZ37BIJ_out (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (w : ℕ → ℝ) :
    (∑ z ∈ NodesI S p i j, |FluxH S p i j w z|) =
      2 * ∑ z ∈ NodesI S p i j, max (FluxH S p i j w z) 0 := by
  have eq (x : ℝ) : |x| = 2*max x 0-x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,max_eq_left h]; ring
    · rw [abs_of_nonpos h,max_eq_right h]; ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,p4Q2PZ37BIJ_zero,sub_zero]

theorem p4Q2PZ37BIJ_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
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
        (∀ j < k, (fun (b : ℝ) (μ : Measure Cfg) (g : Cfg → ℝ) (r : ℝ) (W : ℕ → (Cfg → ℝ) → Prop) (j : ℕ) => ∀ h, W j h → Continuous h → ∃ (D E : Finset IE) (T R : Cfg → Cfg), GoodV D T ∧ Function.Involutive T ∧ (∀ U, g (T U) = g U) ∧ GoodV E R ∧ Function.Involutive R ∧ (∀ U, g (R U) = g U) ∧ (let p := ProjE b D T h; let q := ProjE b E R p; r*Mom μ h ≤ Mom μ (fun U => h U-p U)+Mom μ (fun U => p U-q U) ∧ W (j+1) q)) (β n) (μ n) g (24*m*a n) W j))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n → ∀ k ∈ s n, b n k = l ↔ k = l)
    (stat : ∀ᶠ n in atTop, ∀ z : Site, MeasurePreserving (MoveD z) (μ n) (μ n))
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w : ℕ → ℝ),
        (∀ o ∈ NodesI S p u v, o.1.2.val.1 = 0) ∧
        |(∑ t ∈ s n, if b n t = l then F n t else 0)-BlockI (μ n) S p u v w| ≤ a n*C*DecayX l (i n) m (a n)/2 ∧
        (∑ z ∈ NodesI S p u v, max (FluxH S p u v w z) 0) *
          (1024*(4*CN)) ≤ (β n)^2*(a n*C*DecayX l (i n) m (a n))) :
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have bd : ∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3 := by
    filter_upwards [large,stat,mix,far,near] with n hg hs hmix hfar hnear
    refine p4Q2PZ37BHD_row (β n) (μ n) (hi n) (s n) (i n) (F n) (b n)
      Encodable.encode Encodable.encode_injective (fun _ => default) (fun _ => 0)
      (a n) m C A (scale n).1 hC (scale n).2 hm ?_
    intro l hl
    right
    rcases le_or_gt (DecayX l (i n) m (a n)) (a n) with h|h
    · rw [Finset.sum_eq_single_of_mem l hl]
      · rw [if_pos ((hfar l hl h l hl).2 rfl)]
        obtain ⟨t,r,k,f,g,W,sep,radius,dist,cf,cg,eq,start,init,gen⟩ := hmix l hl h
        obtain ⟨y,cy,_,stay,dec⟩ := p4Q2PZ37BIJ_move (β n) (μ n) (hi n) g cg
          (24*m*a n) k W gen f cf init
        have dec' : Mom (μ n) y ≤ Real.exp (-(12*m*a n)*((2*k : ℕ) : ℝ))*Mom (μ n) f := by
          rw [Nat.cast_mul,Nat.cast_ofNat,show -(12*m*a n)*(2*(k:ℝ)) = -(24*m*a n)*k by ring]
          exact dec
        obtain ⟨raw,tail⟩ := p4Q2PZ37BIE_far (μ n) f y g cf cy cg t r m (a n) L (2*k) hm
          (scale n).1 hL dist start stay dec'
        rw [eq]
        have env := p4Q2PZ37BHI_far _ L m (a n) (DistX l (i n)) t r B (6*m*a n)
          hL hm.le (scale n).1.le sep radius le_rfl raw (fun _ => tail)
        exact p4Q2PZ37BGF_tail _ C m (a n) _ hC
          (env.trans (mul_le_mul_of_nonneg_right cap (Real.exp_pos _).le)) h
      · intro k hk' ne
        exact if_neg (fun e => ne ((hfar l hl h k hk').1 e))
    obtain ⟨S,p,u,v,w,time,err,cost⟩ := hnear l hl h
    refine p4Q2PZ37BII_near (β n) hg (μ n) (hi n) hs S p u v w time _ _ err ?_
    rw [← p4Q2PZ37BII_net S p u v w,p4Q2PZ37BIJ_out]
    linarith only [cost]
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

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_quasi
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_full
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_translate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_smooth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_degree
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_modes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_double
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_move
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_out
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIJ_spatial
