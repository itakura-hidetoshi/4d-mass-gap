import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralFourTransverseGramV1_PZ37BJP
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
local instance bjqProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BJQ_row {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (nx : ∀ n, ‖X n‖ = 1) (d : ℝ)
    (sep : ∀ i j, i < j → ‖X j-X i‖ = d)
    (i n : ℕ) (hi : i ≤ n) :
    2 * ⟪X i,AvgQ X n⟫_ℝ = 2-d^2 + (1/((n:ℝ)+1))*d^2 := by
  have h : (∑ j ∈ Finset.range (n+1), (2*⟪X i,X j⟫_ℝ - (2-d^2))) = d^2 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
    · rw [real_inner_self_eq_norm_sq,nx]
      ring
    · intro j _ ne
      have e : ‖X i-X j‖ = d := by
        rcases lt_or_gt_of_ne ne with t|t
        · exact sep j i t
        rw [norm_sub_rev,sep i j t]
      have a := norm_sub_sq_real (X i) (X j)
      rw [e,nx,nx] at a
      linarith
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  rw [real_inner_smul_right,inner_sum]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  linarith only [h]

theorem p4Q2PZ37BJQ_pair {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (nx : ∀ n, ‖X n‖ = 1) (d : ℝ)
    (sep : ∀ i j, i < j → ‖X j-X i‖ = d)
    (m n : ℕ) (hm : m ≤ n) :
    2 * ⟪AvgQ X m,AvgQ X n⟫_ℝ = 2-d^2 + (1/((n:ℝ)+1))*d^2 := by
  have h : (∑ i ∈ Finset.range (m+1), 2*⟪X i,AvgQ X n⟫_ℝ) =
      ∑ _i ∈ Finset.range (m+1), (2-d^2 + (1/((n:ℝ)+1))*d^2) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact p4Q2PZ37BJQ_row X nx d sep i n ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  rw [real_inner_smul_left,sum_inner,mul_left_comm, h,← mul_assoc,one_div,
    inv_mul_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0),one_mul]

theorem p4Q2PZ37BJQ_distance {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (nx : ∀ n, ‖X n‖ = 1) (d : ℝ)
    (sep : ∀ i j, i < j → ‖X j-X i‖ = d)
    (m n : ℕ) (hm : m ≤ n) :
    2 * ‖AvgQ X m-AvgQ X n‖^2 = (1/((m:ℝ)+1)-1/((n:ℝ)+1))*d^2 := by
  have a := p4Q2PZ37BJQ_pair X nx d sep m m le_rfl
  have b := p4Q2PZ37BJQ_pair X nx d sep n n le_rfl
  rw [real_inner_self_eq_norm_sq] at a b
  rw [norm_sub_sq_real]
  linarith only [a,b,p4Q2PZ37BJQ_pair X nx d sep m n hm]

theorem p4Q2PZ37BJQ_cauchy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (nx : ∀ n, ‖X n‖ = 1) (d : ℝ)
    (sep : ∀ i j, i < j → ‖X j-X i‖ = d) :
    CauchySeq (AvgQ X) := by
  have lim : Tendsto (fun n : ℕ => (1/((n:ℝ)+1))*d^2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (d^2)
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (show 0 < ε^2 by positivity)))
  have aux (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) : dist (AvgQ X i) (AvgQ X j) < ε := by
    rw [dist_eq_norm]
    have a : (1/((i:ℝ)+1))*d^2 < ε^2 := hN i hi
    have b : 0 ≤ (1/((j:ℝ)+1))*d^2 := by positivity
    nlinarith only [a,b,p4Q2PZ37BJQ_distance X nx d sep i j hij,he,
      norm_nonneg (AvgQ X i-AvgQ X j)]
  refine ⟨N,?_⟩
  intro i hi j hj
  rcases le_total i j with h|h
  · exact aux i j hi h
  rw [dist_comm]
  exact aux j i hj h

theorem p4Q2PZ37BJQ_fixed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (P : H →ₗ[ℝ] H) (sy : ∀ x y, ⟪P x,y⟫_ℝ = ⟪x,P y⟫_ℝ)
    (fix : ∀ᶠ n in atTop, P (X n) = X n)
    (Y : H) (lim : Tendsto (AvgQ X) atTop (𝓝 Y)) : P Y = Y := by
  let z := P Y-Y
  let f := fun i => ⟪P (X i)-X i,z⟫_ℝ
  obtain ⟨N,hN⟩ := eventually_atTop.1 fix
  have same (n : ℕ) (hn : N ≤ n) :
      (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range N, f i := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [Finset.sum_range_succ,ih,show f n = 0 by
        dsimp only [f]
        rw [hN n hn,sub_self,inner_zero_left],add_zero]
  have a : Tendsto (fun n => ⟪AvgQ X n,P z-z⟫_ℝ) atTop (𝓝 ⟪Y,P z-z⟫_ℝ) :=
    lim.inner tendsto_const_nhds
  have b : Tendsto (fun n => ⟪AvgQ X n,P z-z⟫_ℝ) atTop (𝓝 0) := by
    have q : Tendsto (fun n : ℕ => (1/((n:ℝ)+1))*(∑ i ∈ Finset.range N, f i)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (∑ i ∈ Finset.range N, f i)
    apply q.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [real_inner_smul_left,sum_inner,← same (n+1) (by omega)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [inner_sub_left,sy,← inner_sub_right]
  have e := tendsto_nhds_unique a b
  rw [inner_sub_right,← sy,← inner_sub_left] at e
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪z,z⟫_ℝ = 0 from e))

theorem p4Q2PZ37BJQ_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (X : ℕ → H) (nx : ∀ n, ‖X n‖ = 1) (d : ℝ)
    (sep : ∀ i j, i < j → ‖X j-X i‖ = d)
    (P : ℕ → H →ₗ[ℝ] H) (sy : ∀ i x y, ⟪P i x,y⟫_ℝ = ⟪x,P i y⟫_ℝ)
    (k : ℕ → ℕ) (step : ∀ n, ReflN (P (k n)) (X n) = X (n+1))
    (fix : ∀ i, ∀ᶠ n in atTop, P i (X n) = X n)
    (orth : ∀ y, (∀ i, P i y = y) → ⟪y,X 0⟫_ℝ = 0) :
    Tendsto (AvgQ X) atTop (𝓝 0) ∧ d^2 = 2 ∧
    ∀ y, (∀ i, P i y = y) → ∀ n, ⟪y,X n⟫_ℝ = 0 := by
  obtain ⟨Y,lim⟩ := cauchySeq_tendsto_of_complete (p4Q2PZ37BJQ_cauchy X nx d sep)
  have fy (i : ℕ) := p4Q2PZ37BJQ_fixed X (P i) (sy i) (fix i) Y lim
  have allx (y : H) (hy : ∀ i, P i y = y) (n : ℕ) : ⟪y,X n⟫_ℝ = 0 := by
    induction n with
    | zero => exact orth y hy
    | succ n ih =>
      rw [← step n,inner_sub_right,real_inner_smul_right,← sy,hy,ih,mul_zero,sub_zero]
  have z : Y = 0 := by
    have h : Tendsto (fun n => ⟪AvgQ X n,Y⟫_ℝ) atTop (𝓝 ⟪Y,Y⟫_ℝ) :=
      lim.inner tendsto_const_nhds
    have e : Tendsto (fun n => ⟪AvgQ X n,Y⟫_ℝ) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards with n
      rw [real_inner_comm,real_inner_smul_right,inner_sum]
      simp only [allx Y fy,Finset.sum_const_zero,mul_zero]
    exact inner_self_eq_zero.mp (tendsto_nhds_unique h e)
  subst Y
  refine ⟨lim,?_,allx⟩
  have a : Tendsto (fun n => 2 * ⟪X 0,AvgQ X n⟫_ℝ) atTop (𝓝 (2 * ⟪X 0,(0:H)⟫_ℝ)) :=
    (tendsto_const_nhds.inner lim).const_mul 2
  have b : Tendsto (fun n => 2 * ⟪X 0,AvgQ X n⟫_ℝ) atTop (𝓝 (2-d^2+0*d^2)) := by
    apply (tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (d^2))).congr'
    filter_upwards with n
    exact (p4Q2PZ37BJQ_row X nx d sep 0 n (Nat.zero_le n)).symm
  have e := tendsto_nhds_unique a b
  rw [inner_zero_right] at e
  linarith

theorem p4Q2PZ37BJQ_tail (z : Site) : ∀ᶠ n : ℕ in atTop, EdgeN n ∉ ZoneZ z := by
  filter_upwards [eventually_ge_atTop ((z 1).natAbs+2)] with n hn
  intro h
  obtain ⟨e,he,p⟩ := Finset.mem_image.mp h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  have t : ∀ k : Ix, -1 ≤ (MidZ k).1 1 ∧ (MidZ k).1 1 ≤ 1 := by decide +kernel
  have u : (MidZ i).1 + z = EvenN n := congrArg Prod.fst p
  have q : (MidZ i).1 1 + z 1 = 2*(n:ℤ) := congrFun u 1
  have aux (x : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) (eq : x+z 1 = 2*(n:ℤ)) : False := by omega
  exact aux _ (t i) q

theorem p4Q2PZ37BJQ_chain (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ) :
    ∃ (A : Cfg → Cfg) (z : ℕ ≃ Site) (P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ),
      GoodV SixZ A ∧ (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ i f, ⇑(P i f) =ᵐ[μ] ProjE 0 (ZoneZ (z i)) (JumpZ (z i) A) (⇑f)) ∧
      (∀ i y, P i (P i y) = P i y) ∧ (∀ i y v, ⟪P i y,v⟫_ℝ = ⟪y,P i v⟫_ℝ) ∧
      ∃ (k : ℕ → ℕ) (X : ℕ → Lp ℝ 2 μ), Function.Injective k ∧ (∀ j, z (k j) = OddN j) ∧
        (∀ n, ‖X n‖ = 1) ∧ X 0 ≠ X 1 ∧
        (∃ m : Set.Iic (inferInstance : MeasurableSpace Cfg),
          m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
          ∀ n, condExpL2 ℝ ℝ m.property (X n) = 0) ∧
        (∀ y, (∀ i, P i y = y) → ⟪y,X 0⟫_ℝ = 0) ∧
        (∀ n, ReflN (P (k n)) (X n) = X (n+1)) ∧
        (∀ n j, n ≠ j → n ≠ j+1 → P (k j) (X n) = X n) ∧
        (∀ n i, EdgeN n ∉ ZoneZ (z i) → P i (X n) = X n) ∧
        ∀ n a b, z a ≠ z b → EdgeN n ∈ ZoneZ (z a) → EdgeN n ∈ ZoneZ (z b) →
          P b (X n-P a (X n)) = (X n-P a (X n)) - (1/2:ℝ) • (X n-P b (X n)) := by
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
  obtain ⟨x,cx,nx,fx⟩ := p4Q2PZ37BJC_edge 0 μ hi m space 0
  let k := fun n => z.symm (OddN n)
  have ck (n : ℕ) : z (k n) = OddN n := z.apply_symm_apply _
  have inj : Function.Injective k := by
    intro i j e
    have q := (ck i).symm.trans ((congrArg z e).trans (ck j))
    have h : 2*(i:ℤ)+1 = 2*(j:ℤ)+1 := congrFun q 1
    omega
  let X : ℕ → Lp ℝ 2 μ := Nat.rec x (fun n v => ReflN (P (k n)) v)
  have step (n : ℕ) : ReflN (P (k n)) (X n) = X (n+1) := by rfl
  have val (n : ℕ) : ∀ᵐ U ∂μ, X (n+1) U = X n (T (k n) U) := by
    let a := k n
    let y := X n
    filter_upwards [Lp.coeFn_sub ((2:ℝ) • P a y) y,Lp.coeFn_smul (2:ℝ) (P a y),rep a y]
      with U e g r
    have one : RatioX 0 (D a) (T a) U = 1 := by
      change IW 0 (D a) (T a U)/IW 0 (D a) U = 1
      simp [p4Q2PZ37AYF_weight]
    change P a y U = (y U + RatioX 0 (D a) (T a) U * y (T a U))/(1+RatioX 0 (D a) (T a) U) at r
    rw [one] at r
    change ((2:ℝ) • P a y - y : Lp ℝ 2 μ) U = y (T a U)
    rw [e,Pi.sub_apply,g,Pi.smul_apply,smul_eq_mul,r]
    ring
  have loc (n : ℕ) : ∀ S : Cfg → Cfg, Measure.QuasiMeasurePreserving S μ μ →
      (∀ U, HideE (S U) = HideE U) → (∀ U, S U (EdgeN n) = U (EdgeN n)) →
        ∀ᵐ U ∂μ, X n (S U) = X n U := by
    induction n with
    | zero =>
      have e : EdgeN 0 = ((0 : Site), (0 : Fin 4)) := by
        refine Prod.ext ?_ rfl
        funext d
        change (if d = 1 then (2:ℤ)*↑(0:ℕ) else 0) = 0
        simp
      rw [e]
      exact fx
    | succ n ih =>
      intro S qs hs es
      let a := k n
      have point (U : Cfg) : T a (S U) (EdgeN n) = T a U (EdgeN n) := by
        have h := p4Q2PZ37BJN_geometry n
        change JumpZ (z (k n)) A (S U) (EdgeN n) = JumpZ (z (k n)) A U (EdgeN n)
        rw [ck,← h.1]
        refine p4Q2PZ37BJK_outer A ha act _ U (S U) ?_ _ ?_
        · intro l hl
          have e := congrFun (hs U) l
          simpa only [if_neg hl] using e
        · rw [h.2]
          exact es U
      have q := ih (fun U => T a (S (T a U))) ((qm a).comp (qs.comp (qm a)))
        (fun U => (hid a _).trans ((hs _).trans (hid a U)))
        (fun U => (point (T a U)).trans (congrFun (inv a U) _))
      filter_upwards [val n,qs.ae (val n),(qm a).ae q] with U e f g
      change X n (T a (S (T a (T a U)))) = X n (T a U) at g
      rw [inv a U] at g
      exact f.trans (g.trans e.symm)
  have safe (n i : ℕ) (h : EdgeN n ∉ D i) : P i (X n) = X n :=
    (fixed i _).mpr (loc n _ (qm i) (hid i) (fun U => p4Q2PZ37BHE_out _ _ (good i) U _ h))
  have spatial (i : ℕ) (g : lpMeas ℝ ℝ m.val 2 μ) : P i g.val = g.val :=
    (fixed i _).mpr (p4Q2PZ37BJA_hidden μ m space (T i) (qm i) (hid i) g)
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
  have ce (n : ℕ) : condExpL2 ℝ ℝ m.property (X n) = 0 := by
    let g := condExpL2 ℝ ℝ m.property (X n)
    have hy (i : ℕ) : P i g.val = g.val := spatial i g
    have h (j : ℕ) : ⟪g.val,X j⟫_ℝ = 0 := by
      induction j with
      | zero => exact orth x cx g.val hy
      | succ j ih =>
        rw [← step j,inner_sub_right,real_inner_smul_right,← sym,hy,ih,mul_zero,sub_zero]
    have e := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property (X n) g.val g.property
    change ⟪g.val,g.val⟫_ℝ = ⟪X n,g.val⟫_ℝ at e
    have r : g.val = 0 := inner_self_eq_zero.mp (e.trans ((real_inner_comm _ _).trans (h n)))
    exact Subtype.ext r
  refine ⟨A,z,P,ha,act,rep,idem,sym,k,X,inj,ck,?_,?_,⟨m,space,ce⟩,orth x cx,step,?_,safe,?_⟩
  · intro n
    induction n with
    | zero => exact nx
    | succ n ih =>
      rw [← step,p4Q2PZ37BJN_norm _ (sym _) (idem _),ih]
  · intro eq
    have fix : ∀ i, P i x = x := by
      intro i
      by_cases h : EdgeN 0 ∈ D i
      · by_cases e : z (k 0) = z i
        · rw [← z.injective e]
          have q := (step 0).trans eq.symm
          change (2:ℝ) • P (k 0) x-x = x at q
          calc
            _ = (1/2:ℝ) • (((2:ℝ) • P (k 0) x-x)+x) := by module
            _ = _ := by rw [q]; module
        have a := p4Q2PZ37BJN_geometry 0
        rw [ck] at e
        rw [← a.1] at h
        have o := p4Q2PZ37BJK_exclusive _ _ e _ h
        rw [a.2] at o
        have f := safe 1 i o
        rw [← eq] at f
        exact f
      exact safe 0 i h
    rw [pk x fix cx,norm_zero] at nx
    exact zero_ne_one nx
  · intro n j h e
    apply safe
    change EdgeN n ∉ ZoneZ (z (k j))
    rw [ck]
    exact p4Q2PZ37BJN_out n j h e

  · intro n
    let l := EdgeN n
    let y := X n
    have fy := loc n
    have cross (a b : ℕ) (ab : z a ≠ z b) (la : l ∈ D a) (lb : l ∈ D b) :
        P b (y-P a y) = (y-P a y) - (1/2:ℝ) • (y-P b y) := by
      have h : ∀ᵐ U ∂μ, y (T a (T b U)) = y (T a U) := by
        have r := fy (fun U => T a (T b (T a U))) ((qm a).comp ((qm b).comp (qm a)))
          (fun U => (hid a _).trans ((hid b _).trans (hid a U)))
          (fun U => (p4Q2PZ37BJK_absorb A ha act _ _ ab (good b) l la lb (T a U)).trans
            (congrFun (inv a U) l))
        filter_upwards [(qm a).ae r] with U e
        change y (T a (T b (T a (T a U)))) = y (T a U) at e
        rw [inv a U] at e
        exact e
      have val : ∀ᵐ U ∂μ, ((2:ℝ) • P a y - y : Lp ℝ 2 μ) U = y (T a U) := by
        filter_upwards [Lp.coeFn_sub ((2:ℝ) • P a y) y,Lp.coeFn_smul (2:ℝ) (P a y),rep a y]
          with U e g r
        have one : RatioX 0 (D a) (T a) U = 1 := by
          change IW 0 (D a) (T a U)/IW 0 (D a) U = 1
          simp [p4Q2PZ37AYF_weight]
        change P a y U = (y U + RatioX 0 (D a) (T a) U * y (T a U))/(1+RatioX 0 (D a) (T a) U) at r
        rw [one] at r
        rw [e,Pi.sub_apply,g,Pi.smul_apply,smul_eq_mul,r]
        ring
      have eq : P b ((2:ℝ) • P a y - y) = (2:ℝ) • P a y - y := by
        apply (fixed b _).mpr
        filter_upwards [val,(qm b).ae val,h] with U e f g
        exact f.trans (g.trans e.symm)
      rw [map_sub,map_smul] at eq
      rw [map_sub]
      calc
        _ = (1/2:ℝ) • P b y - (1/2:ℝ) • ((2:ℝ) • P b (P a y) - P b y) := by module
        _ = _ := by rw [eq]; module
    exact cross

theorem p4Q2PZ37BJQ_actual (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK 0 S ∘ₘ μ = μ) :
    ∃ (A : Cfg → Cfg) (z : ℕ ≃ Site) (P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ),
      GoodV SixZ A ∧ (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ i f, ⇑(P i f) =ᵐ[μ] ProjE 0 (ZoneZ (z i)) (JumpZ (z i) A) (⇑f)) ∧
      (∀ i y, P i (P i y) = P i y) ∧ (∀ i y v, ⟪P i y,v⟫_ℝ = ⟪y,P i v⟫_ℝ) ∧
      ∃ (k : ℕ → ℕ) (X : ℕ → Lp ℝ 2 μ), Function.Injective k ∧ (∀ j, z (k j) = OddN j) ∧
        (∀ n, ‖X n‖ = 1) ∧ X 0 ≠ X 1 ∧
        (∀ n, ∃ Y : Option Ix → Lp ℝ 2 μ, Y none = X n ∧ Function.Injective Y ∧
          ∀ i : Ix, ∀ j, ReflN (P (StarO z n i)) (Y j) = Y (Equiv.swap none (some i) j)) ∧
        (∀ i j, i < j → ‖X j-X i‖ = ‖X 1-X 0‖) ∧
        (∃ m : Set.Iic (inferInstance : MeasurableSpace Cfg),
          m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
          ∀ n, condExpL2 ℝ ℝ m.property (X n) = 0) ∧
        Tendsto (AvgQ X) atTop (𝓝 0) ∧ ‖X 1-X 0‖^2 = 2 ∧
        (∀ (F : Finset ℕ) (c : ℕ → ℝ), ‖LinO X F c‖^2 = ∑ i ∈ F, (c i)^2) ∧
        (∀ F c, (∑ i ∈ Finset.univ.biUnion (fun a : Fin 4 => Finset.image (RayP z a) F),
          ‖LinO X F c - P i (LinO X F c)‖^2) = 2 * ‖LinO X F c‖^2) ∧
          ∀ n, 0 < n →
            (∑ i ∈ (Finset.range n).image k, ‖RampN X n-P i (RampN X n)‖^2) =
              (n:ℝ)*‖X 1-X 0‖^2 ∧
            ‖∑ i ∈ (Finset.range n).image k, (RampN X n-P i (RampN X n))‖^2 = ‖X 1-X 0‖^2 := by
  obtain ⟨A,z,P,g,h,rep,idp,sy,k,X,inj,ck,nx,ne,ce,orth,step,fix,safe,cross⟩ :=
    p4Q2PZ37BJQ_chain μ hi
  have stars := p4Q2PZ37BJO_star P sy idp z k ck X ne step fix cross
  have sep := p4Q2PZ37BJN_distance (fun i => P (k i)) (fun i => sy (k i))
    (fun i => idp (k i)) X step fix
  have tail (i : ℕ) : ∀ᶠ n in atTop, P i (X n) = X n := by
    filter_upwards [p4Q2PZ37BJQ_tail (z i)] with n hn
    exact safe n i hn
  obtain ⟨lim,d2,_⟩ := p4Q2PZ37BJQ_zero X nx ‖X 1-X 0‖ sep P sy k step tail orth
  have norm (F : Finset ℕ) (c : ℕ → ℝ) : ‖LinO X F c‖^2 = ∑ i ∈ F, (c i)^2 := by
    have e := p4Q2PZ37BJP_gram X nx ‖X 1-X 0‖ sep F c
    rw [d2,sub_self,zero_mul,add_zero] at e
    exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) e
  refine ⟨A,z,P,g,h,rep,idp,sy,k,X,inj,ck,nx,ne,fun n => (stars n).2,sep,ce,lim,d2,norm,
    ?_,p4Q2PZ37BJN_ratio P sy idp k inj X step fix⟩
  intro F c
  rw [norm F c]
  apply p4Q2PZ37BJP_four z F
  intro a
  have cq (i : ℕ) : z (RayP z a i) = PointM (EvenN i) (DirP a) := z.apply_symm_apply _
  apply p4Q2PZ37BJO_energy P (RayP z a) (fun {i j} e => (p4Q2PZ37BJP_unique z a a i j e).1)
  · intro n
    rw [← d2]
    apply (stars n).1
    rw [cq]
    exact (p4Q2PZ37BJP_side a n n).2.mpr rfl
  · intro n j e
    apply safe
    rw [cq]
    exact fun h => e ((p4Q2PZ37BJP_side a n j).2.mp h)

theorem p4Q2PZ37BJQ_adjacent (n : ℕ) (g : Equiv.Perm Site) :
    StarM (EvenN n) ∩ StarM (EvenN (n+1)) = ({OddN n} : Set Site) ∧
    (FixM (StarM (EvenN n)) g ∧ FixM (StarM (EvenN (n+1))) g ↔ g = 1) := by
  have ne : EvenN n ≠ EvenN (n+1) := by
    intro e
    have q : 2*(n:ℤ) = 2*((n+1:ℕ):ℤ) := congrFun e 1
    omega
  have a : PointM (EvenN n) (0,true) = OddN n := by
    have e : (MidZ (0,true)).1 + OddN n = EvenN n :=
      congrArg Prod.fst (p4Q2PZ37BJN_geometry n).1
    change EvenN n + -(MidZ (0,true)).1 = OddN n
    rw [← e]
    abel
  have b : PointM (EvenN (n+1)) (FlipM (0,true)) = OddN n := by
    have e : (MidZ (FlipM (0,true))).1 + OddN n = EvenN (n+1) :=
      congrArg Prod.fst (p4Q2PZ37BJN_geometry n).2
    change EvenN (n+1) + -(MidZ (FlipM (0,true))).1 = OddN n
    rw [← e]
    abel
  have q := (p4Q2PZ37BJM_overlap _ _ ne _ _ (a.trans b.symm)).1
  have r := p4Q2PZ37BJM_subgroup _ _ ne _ _ (a.trans b.symm) g
  have t : FlipM (FlipM (0,true)) = (0,true) := by decide +kernel
  rw [t,a] at q r
  have eg : Equiv.swap (OddN n) (OddN n) = (1 : Equiv.Perm Site) := by
    change Equiv.swap (OddN n) (OddN n) = Equiv.refl Site
    simp
  rw [eg,or_self] at r
  exact ⟨by simpa using q,r⟩

theorem p4Q2PZ37BJQ_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : ℕ → Ix → H →ₗ[ℝ] H) (Y : ℕ → Option Ix → H)
    (act : ∀ n i j, ReflN (Q n i) (Y n j) = Y n (Equiv.swap none (some i) j))
    (inj : ∀ n, Function.Injective (Y n)) (w v : ℕ → List Ix) :
    (∀ n a, (w n).foldr (fun j y => ReflN (Q n j) y) (Y n a) =
      (v n).foldr (fun j y => ReflN (Q n j) y) (Y n a)) ↔
    ∀ n (a : Option Ix), (w n).foldr (fun j m => Equiv.swap none (some j) m) a =
      (v n).foldr (fun j m => Equiv.swap none (some j) m) a :=
  forall_congr' fun n => p4Q2PZ37BJP_faithful (Q n) (Y n) (act n) (inj n) (w n) (v n)

theorem p4Q2PZ37BJQ_collision {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (F : Finset ℕ) (X : ℕ → H) (c : ℕ → ℝ)
    (S : Finset ℕ) :
    (∑ i ∈ S, ‖LinO X F c-P i (LinO X F c)‖^2) =
      ∑ j ∈ F, ∑ k ∈ F, c j*c k * ∑ i ∈ S, ⟪X j-P i (X j),X k-P i (X k)⟫_ℝ := by
  have a (i : ℕ) : LinO X F c-P i (LinO X F c) = ∑ j ∈ F, c j • (X j-P i (X j)) := by
    rw [map_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_sub]
  simp only [a,← real_inner_self_eq_norm_sq,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]; ring

theorem p4Q2PZ37BJQ_recovery (F : Finset ℕ) (K : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (γ : ℝ) (sy : ∀ i j, K i j = K j i)
    (margin : ∀ i ∈ F, γ + (∑ j ∈ F.erase i, |K i j|) ≤ K i i) :
    γ * ∑ i ∈ F, (c i)^2 ≤ ∑ i ∈ F, ∑ j ∈ F, c i*c j*K i j := by
  let R := fun i j => c i*c j*K i j + ((c j)^2-(c i)^2)*|K i j|/2
  have row (i : ℕ) (hi : i ∈ F) : γ*(c i)^2 ≤ ∑ j ∈ F, R i j := by
    have b : (∑ j ∈ F.erase i, -(c i)^2 * |K i j|) ≤ ∑ j ∈ F.erase i, R i j := by
      apply Finset.sum_le_sum
      intro j _
      dsimp only [R]
      rcases le_total 0 (K i j) with h|h
      · rw [abs_of_nonneg h]
        nlinarith only [mul_nonneg (sq_nonneg (c i+c j)) h]
      · rw [abs_of_nonpos h]
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c i-c j)) h]
    rw [← Finset.mul_sum] at b
    rw [← Finset.add_sum_erase _ _ hi]
    have e : R i i = (c i)^2*K i i := by dsimp only [R]; ring
    rw [e]
    linarith only [b,mul_le_mul_of_nonneg_left (margin i hi) (sq_nonneg (c i))]
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum row).trans
  have bal : (∑ i ∈ F, ∑ j ∈ F, R i j) + (∑ i ∈ F, ∑ j ∈ F, R i j) =
      (∑ i ∈ F, ∑ j ∈ F, c i*c j*K i j) + (∑ i ∈ F, ∑ j ∈ F, c i*c j*K i j) := by
    conv => lhs; rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [R]
    rw [sy j i]
    ring
  linarith only [bal]

theorem p4Q2PZ37BJQ_form {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (x : H) (M γ : ℝ)
    (budget : ∀ S : Finset ℕ, (∑ i ∈ S, ‖x-P i x‖^2) ≤ M)
    (v : ℕ → H) (lim : Tendsto v atTop (𝓝 x))
    (S : ℕ → Finset ℕ) (e : ℕ → ℝ) (small : Tendsto e atTop (𝓝 0))
    (test : ∀ n, γ * ‖v n‖^2 ≤ ∑ i ∈ S n, ‖v n-P i (v n)‖^2)
    (err : ∀ n, (∑ i ∈ S n, ‖v n-P i (v n)‖^2) ≤ (∑ i ∈ S n, ‖x-P i x‖^2)+e n) :
    γ * ‖x‖^2 ≤ M := by
  have h : Tendsto (fun n => M+e n) atTop (𝓝 M) := by
    simpa only [add_zero] using small.const_add M
  exact le_of_tendsto_of_tendsto' ((lim.norm.pow 2).const_mul γ) h fun n =>
    (test n).trans ((err n).trans (by linarith only [budget (S n)]))

theorem p4Q2PZ37BJQ_point (b : ℝ) (D : Finset IE) (T : Cfg → Cfg)
    (f : Cfg → ℝ) (U : Cfg) :
    |ProjE b D T f U-ProjE 0 D T f U| ≤
      |Real.log (IW b D (T U))-Real.log (IW b D U)| * |f (T U)-f U| := by
  let r := RatioX b D T U
  have pos (V : Cfg) : 0 < IW b D V := Real.exp_pos _
  have pr : 0 < r := div_pos (pos _) (pos _)
  have one : RatioX 0 D T U = 1 := by
    change IW 0 D (T U)/IW 0 D U = 1
    simp [p4Q2PZ37AYF_weight]
  have q := p4Q2PZ37BJM_log 1 r one_pos pr
  rw [Real.log_one,sub_zero,show Real.log r = Real.log (IW b D (T U))-Real.log (IW b D U) from
    Real.log_div (pos _).ne' (pos _).ne'] at q
  have e : ProjE b D T f U-ProjE 0 D T f U =
      ((r-1)/((1+r)*(1+1)))*(f (T U)-f U) := by
    change (f U+r*f (T U))/(1+r)-(f U+RatioX 0 D T U*f (T U))/(1+RatioX 0 D T U) = _
    rw [one]
    have hr : 1+r ≠ 0 := by positivity
    field_simp
    ring
  rw [e,abs_mul]
  exact mul_le_mul_of_nonneg_right q (abs_nonneg _)

theorem p4Q2PZ37BJQ_total (b : ℝ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (f : Cfg → ℝ) (U : Cfg) (S : Finset ℕ) :
    (∑ i ∈ S, |ProjE b (D i) (T i) f U-ProjE 0 (D i) (T i) f U|) ≤
      ∑ i ∈ S, |Real.log (IW b (D i) (T i U))-Real.log (IW b (D i) U)| * |f (T i U)-f U| :=
  Finset.sum_le_sum fun i _ => p4Q2PZ37BJQ_point b (D i) (T i) f U

theorem p4Q2PZ37BJQ_telescope (t : ℕ → ℝ) (ht : ∀ i, 0 ≤ t i) (n : ℕ) :
    (∑ i ∈ Finset.range n, (t i-t (i+1))) ≤ t 0 := by
  have h : (∑ i ∈ Finset.range n, (t i-t (i+1))) = t 0-t n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  rw [h]
  exact sub_le_self _ (ht n)

theorem p4Q2PZ37BJQ_tuned (a F : ℕ → ℝ) (b : ℕ → ℝ) (C E : ℝ)
    (ha : ∀ n, 0 < a n) (hc : 0 ≤ C) (hb : ∀ n, |b n| ≤ 1/6912)
    (data : ∀ᶠ n in atTop, ∃ (u : ℕ → ℝ) (v : ℕ → Fin 6 → ℝ) (d L k N : ℕ) (r : ℝ)
        (D : Finset IE) (U : ℕ → Cfg) (A : ℕ → ℕ → ℝ) (t : ℕ → ℝ) (W : ℝ),
      u 0 ≤ E ∧ 0 ≤ E ∧ (∀ m, u (m+1) ≤ ∑ j, v m j) ∧
      (∀ m, 0 ≤ u m) ∧ (∀ m j, v m j ≤ 72*|b n| * u m) ∧
      (1/16:ℝ)^d ≤ a n*(15/16) ∧
      (k:ℝ)*Real.log 4 + Real.log (1/a n) ≤ N*r ∧
      (∀ i, 0 ≤ t i) ∧ (∀ i, t (i+1) ≤ t i) ∧
      (∀ i j, 2*(|A i j| * IW (b n) D (U i)) ≤ (t i-t (i+1))*(t j-t (j+1))) ∧
      (t 0)^2 ≤ W*6^k ∧
      W ≤ 2*C*(2/3:ℝ)^k * Real.exp (-(N*r)) ∧
      (∀ᶠ l in atTop, |F n - ( ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, A i j * (IW (b n) D (U i)*
        (1-2/(1+IW (b n) D (U j)/IW (b n) D (U i)))))| ≤ ∑ j ∈ Finset.range L, u (d+j))) :
    ∀ᶠ n in atTop, |F n| ≤ a n*(C+E) := by
  apply p4Q2PZ37BJP_tuned a F b C E ha hc hb
  filter_upwards [data] with n hn
  obtain ⟨u,v,d,L,k,N,r,D,U,A,t,W,init,en,step,pos,branch,depth,energy,
    ht,mono,dom,cap,bd,tail⟩ := hn
  exact ⟨u,v,d,L,k,N,r,D,U,A,fun i => t i-t (i+1),t 0,W,init,en,step,pos,branch,depth,energy,
    fun i => sub_nonneg.mpr (mono i),p4Q2PZ37BJQ_telescope t ht,dom,cap,bd,tail⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_distance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_cauchy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_actual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_adjacent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_collision
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_recovery
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_form
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_point
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_total
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_telescope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJQ_tuned
