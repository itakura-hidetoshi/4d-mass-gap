import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralPeriodicGaugeHaarBoundaryProjectionsV5_PZ37BHO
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
local instance bhpProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHP_planes :
    Function.Bijective (fun i : PlaneP =>
      (⟨(AxisP i, SideP i), by fin_cases i <;> decide⟩ :
        {z : Fin 4 × Fin 4 // z.1 < z.2})) := by
  let f := fun i : PlaneP => (⟨(AxisP i, SideP i), by fin_cases i <;> decide⟩ :
    {z : Fin 4 × Fin 4 // z.1 < z.2})
  apply (Fintype.bijective_iff_injective_and_card f).mpr
  constructor
  · intro i j h
    have e := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e (by decide)
  · decide

theorem p4Q2PZ37BHP_count (L : ℕ) [NeZero L] :
    Fintype.card (VO L) = L^4 ∧ Fintype.card (EO L) = 4*L^4 ∧
    Fintype.card (VO L × PlaneP) = 6*L^4 ∧
    Fintype.card ((VO L × Fin 3) ⊕ (Fin 3 → ZMod L)) = 3*L^4+L^3 ∧
    Fintype.card (Fin (L-1) × (Fin 3 → ZMod L) × Fin 3) = 3*(L^4-L^3) := by
  have a : L^4-L^3 = (L-1)*L^3 := by rw [Nat.sub_mul,one_mul]; ring
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_fun,Fintype.card_fin,ZMod.card,a]
  exact ⟨trivial,by ring,by ring,by ring,by ring⟩

theorem p4Q2PZ37BHP_shift (L : ℕ) [NeZero L] (i : Fin 4) (f : VO L → ℝ) :
    (∑ x : VO L, f (UpO L x i)) = ∑ x, f x := by
  let e : Equiv (VO L) (VO L) :=
    { toFun := fun x => UpO L x i
      invFun := fun x d => x d - if d = i then 1 else 0
      left_inv := fun x => funext fun _ => add_sub_cancel_right _ _
      right_inv := fun x => funext fun _ => sub_add_cancel _ _ }
  exact Equiv.sum_comp e f

theorem p4Q2PZ37BHP_incidence (L : ℕ) [NeZero L] (f : EO L → ℝ) :
    (∑ p : VO L × PlaneP,
      (f (p.1,AxisP p.2) + f (UpO L p.1 (AxisP p.2),SideP p.2) +
       f (UpO L p.1 (SideP p.2),AxisP p.2) + f (p.1,SideP p.2))) =
      6*∑ e : EO L, f e := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  have h (i j : Fin 4) : (∑ x : VO L, f (UpO L x i,j)) = ∑ x : VO L, f (x,j) :=
    p4Q2PZ37BHP_shift L i (fun x => f (x,j))
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,h,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,Matrix.cons_val_zero,Matrix.cons_val_succ]
  ring_nf
  rfl

theorem p4Q2PZ37BHP_arc (L : ℕ) [NeZero L] (a : ZMod L) (n : ℕ)
    (hn : 0 < n) (hl : 2*n ≤ L) :
    let s := ArcP L a n
    let t := s.image (fun x => a + (n : ZMod L) + (a + n) - 1 - x)
    t.Nonempty ∧ Disjoint s t ∧ s ∪ t = ArcP L a (2*n) ∧ (s ∪ t).card = 2*s.card := by
  intro s t
  have card (m : ℕ) (hm : m ≤ L) : (ArcP L a m).card = m := by
    refine (Finset.card_image_of_injOn ?_).trans (Finset.card_range m)
    intro i hi j hj e
    have b := congrArg ZMod.val (add_left_cancel e : (i : ZMod L) = j)
    rw [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hi).trans_le hm),
      ZMod.val_natCast_of_lt ((Finset.mem_range.mp hj).trans_le hm)] at b
    exact b
  have rev (i : ℕ) (hi : i < 2*n) :
      a+(n : ZMod L)+(a+n)-1-(a+i) = a+((2*n-1-i : ℕ) : ZMod L) := by
    rw [Nat.cast_sub (by omega : i ≤ 2*n-1),Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    ring
  have eq : s ∪ t = ArcP L a (2*n) := by
    ext x
    simp only [t,s,Finset.mem_union,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro (⟨i,hi,rfl⟩ | ⟨_,⟨i,hi,rfl⟩,rfl⟩)
      · exact ⟨i,by omega,rfl⟩
      · exact ⟨2*n-1-i,by omega,(rev i (by omega)).symm⟩
    · rintro ⟨i,hi,rfl⟩
      by_cases e : i < n
      · exact Or.inl ⟨i,e,rfl⟩
      · refine Or.inr ⟨_,⟨2*n-1-i,by omega,rfl⟩,?_⟩
        rw [rev _ (by omega),show 2*n-1-(2*n-1-i) = i by omega]
  have cs : s.card = n := card n (by omega)
  have cu : (s ∪ t).card = 2*n := by rw [eq]; exact card (2*n) hl
  have ct : t.card ≤ s.card := Finset.card_image_le
  have ci := Finset.card_union_add_card_inter s t
  refine ⟨Finset.card_pos.mp (by omega),?_,eq,by omega⟩
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))

theorem p4Q2PZ37BHP_rank {κ : Type} [DecidableEq κ] {X : Type}
    (L : ℕ) [NeZero L] (tiles : X → Finset (Finset (ZMod L × κ)))
    (x y : X) (a : ZMod L) (n : ℕ) (hn : 0 < n) (hl : 2*n ≤ L)
    (B : Finset κ) (hb : B.Nonempty)
    (maximal : ∀ s ∈ tiles x, s.card ≤ ((ArcP L a n) ×ˢ B).card)
    (copy : ((ArcP L a n ∪ (ArcP L a n).image
      (fun z => a + (n : ZMod L) + (a + n) - 1 - z)) ×ˢ B) ∈ tiles y) :
    ∃ R ∈ tiles y, (∀ t ∈ tiles y, t.card ≤ R.card) ∧
      ∀ s ∈ tiles x, s.card < R.card := by
  obtain ⟨R,hr,hm⟩ := Finset.exists_max_image (tiles y) Finset.card ⟨_,copy⟩
  obtain ⟨ht,hd,_,_⟩ := p4Q2PZ37BHP_arc L a n hn hl
  refine ⟨R,hr,hm,fun s hs => lt_of_le_of_lt (maximal s hs) (lt_of_lt_of_le ?_ (hm _ copy))⟩
  rw [Finset.card_product,Finset.card_product,Finset.card_union_of_disjoint hd]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right (Finset.card_pos.mpr ht))
    (Finset.card_pos.mpr hb)

theorem p4Q2PZ37BHP_fiber {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (q : {i // ¬p i} → Prop) [DecidablePred q]
    (b : ℝ) (S : (ι → G) → ℝ)
    (A : (Subtype p → G) → (Subtype q → G) → ℝ)
    (B : (Subtype p → G) → ({i // ¬q i} → G) → ℝ)
    (ca : Continuous (Function.uncurry A)) (cb : Continuous (Function.uncurry B))
    (split : ∀ x, S x = A (fun i => x i.val) (fun i => x i.val.val) +
      B (fun i => x i.val) (fun i => x i.val.val)) :
    (∫ x, Real.exp (-(b*S x)) ∂HPi ι) =
      ∫ u, (∫ v, Real.exp (-(b*A u v)) ∂HPi (Subtype q)) *
        (∫ w, Real.exp (-(b*B u w)) ∂HPi {i // ¬q i}) ∂HPi (Subtype p) := by
  let T := Subtype p → G
  let V := Subtype q → G
  let W := {i // ¬q i} → G
  let f := fun z : T × V × W => Real.exp (-(b*A z.1 z.2.1))*Real.exp (-(b*B z.1 z.2.2))
  have cf : Continuous f :=
    (continuous_const.mul (ca.comp (continuous_fst.prodMk continuous_snd.fst))).neg.rexp.mul
      (continuous_const.mul (cb.comp (continuous_fst.prodMk continuous_snd.snd))).neg.rexp
  have h := p4Q2PZ37BHO_split p q
  have e := integral_map_of_stronglyMeasurable (μ := HPi ι) h.measurable cf.stronglyMeasurable
  rw [h.map_eq,integral_prod _ (cf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))] at e
  refine Eq.trans ?_ (e.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    rw [split x,mul_add,neg_add,Real.exp_add]
    rfl
  · apply integral_congr_ae
    filter_upwards with u
    exact integral_prod_mul (fun v => Real.exp (-(b*A u v))) (fun w => Real.exp (-(b*B u w)))

theorem p4Q2PZ37BHP_gauge (L : ℕ) [NeZero L]
    (F : ({i : EO L // ¬TreeP L i} → G) → ℝ) (cf : Continuous F) :
    (∫ U : EO L → G, F (fun i => GaugeO L
      (fun x => PathO L U x (x 0).val) U i.val) ∂HPi (EO L)) =
      ∫ x, F x ∂HPi {i : EO L // ¬TreeP L i} := by
  let p := TreeP L
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : EO L => G) p
  let g := fun (t : Subtype p → G) (x : VO L) =>
    PathO L (E.symm (t,fun _ => 1)) x (x 0).val
  let f := fun z : (Subtype p → G) × ({i // ¬p i} → G) =>
    F (fun i => g z.1 i.val.1 * z.2 i * (g z.1 (UpO L i.val.1 i.val.2))⁻¹)
  have eg (U : EO L → G) (x : VO L) : g (E U).1 x = PathO L U x (x 0).val := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro m hm
    have h : p (LineO L x m,0) := by
      refine ⟨rfl,?_⟩
      have lt := List.mem_range.mp hm
      have hx := (x 0).val_lt
      change (if (0 : Fin 4) = 0 then (m : ZMod L) else x 0).val + 1 < L
      rw [if_pos rfl,ZMod.val_natCast_of_lt (by omega)]
      omega
    exact congrFun (congrArg Prod.fst (E.apply_symm_apply ((E U).1,fun _ => 1))) ⟨_,h⟩
  have cg (x : VO L) : Continuous (fun t => g t x) := by
    change Continuous (fun t : Subtype p → G => ((List.range (x 0).val).map
      (fun m => E.symm (t,fun _ => 1) (LineO L x m,0))).prod)
    generalize List.range (x 0).val = l
    induction l with
    | nil => exact continuous_const
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      apply Continuous.mul _ ih
      let e : EO L := (LineO L x i,0)
      by_cases he : p e
      · exact (continuous_apply (⟨e,he⟩ : Subtype p)).congr fun t =>
          (congrFun (congrArg Prod.fst (E.apply_symm_apply (t,fun _ => 1))) ⟨e,he⟩).symm
      · exact (continuous_const (y := (1:G))).congr fun t =>
          (congrFun (congrArg Prod.snd (E.apply_symm_apply (t,fun _ => 1))) ⟨e,he⟩).symm
  have c : Continuous f := cf.comp (continuous_pi fun i =>
    (((cg i.val.1).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)).mul
      ((cg (UpO L i.val.1 i.val.2)).comp continuous_fst).inv)
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : EO L => DH) p
  have a := integral_map_of_stronglyMeasurable (μ := HPi (EO L)) h.measurable c.stronglyMeasurable
  rw [h.map_eq,integral_prod _ (c.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))] at a
  refine Eq.trans ?_ (a.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards with U
    change _ = f (E U)
    dsimp only [f]
    simp only [eg]
    rfl
  · have k (t : Subtype p → G) :
        (∫ y, f (t,y) ∂HPi {i // ¬p i}) = ∫ y, F y ∂HPi {i // ¬p i} := by
      have m := p4Q2PZ37BHO_residual L (g t) (fun i : {i // ¬p i} => i.val)
      have z := integral_map_of_stronglyMeasurable (μ := HPi {i // ¬p i}) m.measurable cf.stronglyMeasurable
      rw [m.map_eq] at z
      exact z.symm
    simp only [k,integral_const,probReal_univ,one_smul]
    congr 2

theorem p4Q2PZ37BHP_forest {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (p : ι → ι) (d : ι → ℕ) (lt : ∀ i ∈ s, d (p i) < d i) :
    MeasurePreserving (fun (x : ι → G) i => if i ∈ s then (x (p i))⁻¹*x i else x i)
      (HPi ι) (HPi ι) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      simpa using (MeasurePreserving.id (HPi ι))
    obtain ⟨e,he,hm⟩ := Finset.exists_max_image s d h
    have ne (i : ι) (hi : i ∈ s) : p i ≠ e := by
      intro eq
      have a := lt i hi
      rw [eq] at a
      exact (hm i hi).not_gt a
    have m := ih (s.erase e) (Finset.erase_ssubset he)
      (fun i hi => lt i (Finset.mem_of_mem_erase hi))
    have a := p4Q2PZ37BGV_pi e (p e) (ne e he).symm _ p4Q2PZ37BGS_haar.2.2
    convert m.comp a using 1
    funext x i
    by_cases hi : i = e
    · subst i
      simp [he]
    by_cases b : i ∈ s
    · simp [hi,b,ne i b]
      split_ifs <;> grind
    · simp [hi,b]
      exact fun h => congrArg x h

theorem p4Q2PZ37BHP_increments {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (p : ι → ι) (d : ι → ℕ) (lt : ∀ i ∈ s, d (p i) < d i) :
    MeasurePreserving (fun (x : ι → G) (i : ↥s) => (x (p i.val))⁻¹*x i.val)
      (HPi ι) (HPi ↥s) := by
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => DH) (fun i => i ∈ s)
  have z := measurePreserving_fst.comp (h.comp (p4Q2PZ37BHP_forest s p d lt))
  convert z using 1
  · funext x i
    exact (if_pos i.property).symm
  · congr 1
    exact Subsingleton.elim _ _

theorem p4Q2PZ37BHP_upper {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (p : ι → ι) (d : ι → ℕ) (lt : ∀ i ∈ s, d (p i) < d i)
    (b : ℝ) (hb : 0 < b) (S : (ι → G) → ℝ) (cs : Continuous S)
    (drop : ∀ x, (∑ i : ↥s, (1-chi ((x (p i.val))⁻¹*x i.val))) ≤ S x)
    (pos : 0 < ∫ x, Real.exp (-(b*S x)) ∂HPi ι) :
    Real.log (∫ x, Real.exp (-(b*S x)) ∂HPi ι) ≤ s.card * LN b := by
  simpa only [Fintype.card_coe] using p4Q2PZ37BHO_upper b hb S cs _
    (p4Q2PZ37BHP_increments s p d lt) drop pos

theorem p4Q2PZ37BHP_lower (L : ℕ) [NeZero L] (b : ℝ) (hb : 0 < b) :
    let R := {i : EO L // ¬TreeP L i}
    let U := fun (x : R → G) (e : EO L) => if h : ¬TreeP L e then x ⟨e,h⟩ else 1
    let S := fun x => ∑ p : VO L × PlaneP, (1-chi (FaceO L (U x) p.1 (AxisP p.2) (SideP p.2)))
    Fintype.card R * LN (32*b) ≤ Real.log (∫ x, Real.exp (-(b*S x)) ∂HPi R) := by
  intro R U S
  let v := fun (x : R → G) (p : VO L × PlaneP) =>
    ![U x (p.1,AxisP p.2), U x (UpO L p.1 (AxisP p.2),SideP p.2),
      U x (UpO L p.1 (SideP p.2),AxisP p.2), U x (p.1,SideP p.2)]
  have c (e : EO L) : Continuous (fun x => U x e) := by
    by_cases h : ¬TreeP L e
    · simp only [U,dif_pos h]
      exact continuous_apply _
    · simp only [U,dif_neg h]
      exact continuous_const
  have cs : Continuous S := continuous_finset_sum _ fun _ _ => continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp ((((c _).mul (c _)).mul (c _).inv).mul (c _).inv))
  refine p4Q2PZ37BHO_lower b hb v S cs (fun _ => rfl) ?_
  intro x
  have z := p4Q2PZ37BHP_incidence L (fun e => 1-chi (U x e))
  have m : (∑ e : EO L, (1-chi (U x e))) = ∑ i : R, (1-chi (x i)) := by
    let p := fun e : EO L => ¬TreeP L e
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    have a (i : Subtype p) : U x i.val = x i := dif_pos i.property
    have k (i : {e // ¬p e}) : U x i.val = 1 := dif_neg i.property
    simp only [a,k]
    simp only [p4Q2PZ37BHA_one,sub_self,Finset.sum_const_zero,add_zero]
    congr 1
  rw [m] at z
  exact z.le

theorem p4Q2PZ37BHP_strips (L : ℕ) [NeZero L] :
    let A := PlaneP × Fin L × Fin L
    let Z := A × (Fin L ⊕ Fin (L-1))
    let W := Z ⊕ Z
    Fintype.card Z + 6*L^2 = 12*L^3 ∧ Fintype.card W + 12*L^2 = 24*L^3 := by
  intro A Z W
  have h : L-1+1 = L := Nat.sub_add_cancel (NeZero.pos L)
  simp only [W,Z,A,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  constructor
  · calc
      _ = 6*L^2*(L+(L-1+1)) := by ring
      _ = _ := by rw [h]; ring
  · calc
      _ = 12*L^2*(L+(L-1+1)) := by ring
      _ = _ := by rw [h]; ring

theorem p4Q2PZ37BHP_box {X A : Type} [Fintype X] [MeasurableSpace A]
    (ν : Measure A) (F w : X → ℝ) (rank : X → ℕ)
    (b L lo hi : ℝ) (hb : 0 < b) (hl : 1 ≤ L) (large : 4*|LN (32*b)| ≤ L)
    (surface : 36864*b ≤ L*Real.exp (-(6*b)))
    (lower : (3*L^4+L^3)*LN (32*b) ≤ lo)
    (upper : hi ≤ 3*(L^4-L^3)*LN (b/2)) (hp : lo ≤ hi)
    (top : ∀ x, F x ≤ hi-lo) (hn : ∀ x, 0 ≤ w x)
    (cut : ∀ x, 0 < F x → 4*w x < L^4 →
      ∃ (y z : X) (f g : A → ℝ), rank x < rank y ∧ 2*w x = w y+w z ∧
      Integrable (fun u => f u*f u) ν ∧ Integrable (fun u => g u*g u) ν ∧
      Integrable (fun u => f u*g u) ν ∧
      (∫ u, f u*f u ∂ν) = Real.exp (F y) ∧ (∫ u, g u*g u ∂ν) = Real.exp (F z) ∧
      (∫ u, f u*g u ∂ν) = Real.exp (F x))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (dlr : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (I : Finset ℕ) (many : L^4 ≤ 256*(I.card : ℝ))
    (τ : ℕ → Cfg → Cfg) (ct : ∀ i, Continuous (τ i))
    (stat : ∀ i ∈ I, MeasurePreserving (τ i) μ μ)
    (D : Finset IE) (Z : (↥D → G) → ℝ) (cz : Continuous Z) (hb1 : 1 ≤ b)
    (pos : 0 < ∫ x, Real.exp (-b*Z x) ∂HaarU D)
    (edge : ∀ A x, |SumY (Inc D) (Patch D A x)-Z x| ≤ 48*L^3-12*L^2)
    (localZ : ∀ J ⊆ I, ∃ d, w d ≤ 6*(J.card : ℝ) ∧
      ∃ R : (↥D → G) → ℝ, Continuous R ∧
        (∀ A x, (∏ j ∈ J, Real.exp (b/2*SumL (τ j (Patch D A x)))) = R x) ∧
        (∫ x, R x*Real.exp (-b*Z x) ∂HaarU D)/(∫ x, Real.exp (-b*Z x) ∂HaarU D) =
          Real.exp (F d)) :
    (∫ U, HeatL b U ∂μ) ≤ 4*CN ∧ (∫ U, DM b U ∂μ) ≤ 4*CN ∧
    ∀ i j : Ix, Mom μ (fun U => WE (Fan i) U - WE (Fan j) U) ≤ (16/b^2)*(4*CN) := by
  have c : Continuous SumL := by
    let e := (Fintype.equivFinOfCardEq (show Fintype.card Ix = 6 by decide)).symm
    have eq : SumL = fun U => WE (Fan (e 0)) U + (WE (Fan (e 1)) U +
        (WE (Fan (e 2)) U + (WE (Fan (e 3)) U + (WE (Fan (e 4)) U + WE (Fan (e 5)) U)))) :=
      funext fun U => p4Q2PZ37BHL_six e (fun i => WE (Fan i) U)
    rw [eq]
    have w (i : Fin 6) := p4Q2PZ37BHI_cont (Fan (e i))
    exact (w 0).add ((w 1).add ((w 2).add ((w 3).add ((w 4).add (w 5)))))
  refine p4Q2PZ37BHN_box ν F w rank b L lo hi hb hl large surface lower upper hp
    top hn cut μ dlr I many τ ct stat ?_
  intro J hJ
  obtain ⟨d,hd,R,cr,loc,eq⟩ := localZ J hJ
  refine ⟨d,hd,?_⟩
  let Y := fun U => ∏ j ∈ J, Real.exp (b/2*SumL (τ j U))
  have cy : Continuous Y := continuous_finset_prod _ fun j _ =>
    (continuous_const.mul (c.comp (ct j))).rexp
  have a := p4Q2PZ37BHO_dlr D b _ hb1 μ dlr Y cy
    (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) Z R cz cr loc edge pos
  rw [eq] at a
  refine a.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le)
  have hL : 0 < L := by linarith
  linarith only [show 0 ≤ b*L^3 by positivity,show 0 ≤ b*L^2 by positivity]

theorem p4Q2PZ37BHP_fixed (β : ℝ) (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T)
    (f : Cfg → ℝ) (h : ∀ U, f (T U) = f U) :
    PE (RatioX β D T) T f = f := by
  funext U
  have a := (p4Q2PZ37BGX_ratio β D T ht.1).2 U
  change (f U + RatioX β D T U*f (T U))/(1+RatioX β D T U) = f U
  rw [h,div_eq_iff (by linarith : 1+RatioX β D T U ≠ 0)]
  ring

theorem p4Q2PZ37BHP_compact {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (I : Finset ℕ)
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (ht : ∀ i ∈ I, GoodV (D i) (T i) ∧ Function.Involutive (T i))
    (f : X → Cfg → ℝ) (mf : ∀ z, Measurable (f z)) (hf : ∀ z, MemLp (f z) 2 μ)
    (w : ℕ → ℝ) (hw : ∀ i ∈ I, 0 < w i) (unit : ∀ z, Mom μ (f z) = 1) :
    let P := fun z i => PE (RatioX β (D i) (T i)) (T i) (f z)
    let E := fun z => ∑ i ∈ I, w i*Mom μ (fun U => f z U-P z i U)
    Continuous E → (∀ z, ¬∀ i ∈ I, f z =ᵐ[μ] P z i) →
      ∃ c : ℝ, 0 < c ∧ ∀ z, c*Mom μ (f z) ≤ E z := by
  intro P E ce free
  obtain ⟨z,_,hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ce.continuousOn
  have nz : E z ≠ 0 := by
    intro e
    apply free z
    apply (p4Q2PZ37BHO_common β μ hi I D T ht (f z) (mf z) (hf z) w hw).mp
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i h
    exact congrArg (fun a => w i*a) (p4Q2PZ37BHN_loss β μ hi (D i) (T i)
      (ht i h).1 (ht i h).2 (f z) (mf z) (hf z)).1
  have h : 0 ≤ E z := Finset.sum_nonneg fun i hi' =>
    mul_nonneg (hw i hi').le (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨E z,lt_of_le_of_ne h nz.symm,fun x => ?_⟩
  rw [unit,mul_one]
  exact hm (Set.mem_univ x)

theorem p4Q2PZ37BHP_surface (L : ℕ) [NeZero L] :
    let Z := (PlaneP × Fin L × Fin L) × (Fin L ⊕ Fin (L-1))
    let W := Z ⊕ (Fin 12 × Fin L × Fin L × Fin L)
    Fintype.card W + 6*L^2 = 24*L^3 ∧
    ∀ (f : W → ℝ) (g : Z → ℝ) (a c u : ℝ),
      a = u + ∑ i, f i → c = u + ∑ i, g i →
      (∀ i, 0 ≤ f i ∧ f i ≤ 2) → (∀ i, 0 ≤ g i ∧ g i ≤ 2) →
      |a-c| ≤ 48*(L:ℝ)^3-12*(L:ℝ)^2 := by
  intro Z W
  have h : Fintype.card Z + 6*L^2 = 12*L^3 := (p4Q2PZ37BHP_strips L).1
  have e : Fintype.card W = Fintype.card Z + 12*L^3 := by
    simp only [W,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  have m : Fintype.card W + 6*L^2 = 24*L^3 := by omega
  refine ⟨m,?_⟩
  intro f g a c u ha hc hf hg
  have w : (Fintype.card W : ℝ) + 6*(L:ℝ)^2 = 24*(L:ℝ)^3 := by exact_mod_cast m
  have j : (Fintype.card Z : ℝ) ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast (show Fintype.card Z ≤ Fintype.card W by omega)
  have b := p4Q2PZ37BHO_boundary Finset.univ Finset.univ f g a c u (Fintype.card W)
    ha hc (fun i _ => hf i) (fun i _ => hg i) (by simp only [Finset.card_univ]; exact ⟨le_rfl,j⟩)
  linarith only [b,w]

theorem p4Q2PZ37BHP_chains (L : ℕ) [NeZero L] :
    let R := {i : EO L // ¬TreeP L i}
    let s := Finset.univ.filter (fun i : R => i.val.2 ≠ 0 ∧ 0 < (i.val.1 0).val)
    ∃ p : R → R, (∀ i ∈ s, (p i).val =
      (LineO L i.val.1 ((i.val.1 0).val-1), i.val.2)) ∧
      MeasurePreserving (fun (x : R → G) (i : ↥s) => (x (p i.val))⁻¹*x i.val)
        (HPi R) (HPi ↥s) := by
  intro R s
  let p := fun i : R => if h : i.val.2 ≠ 0 then
    (⟨(LineO L i.val.1 ((i.val.1 0).val-1),i.val.2),fun m => h m.1⟩ : R) else i
  have he (i : R) (hi : i ∈ s) : (p i).val =
      (LineO L i.val.1 ((i.val.1 0).val-1), i.val.2) := by
    simp only [p,dif_pos (Finset.mem_filter.mp hi).2.1]
  refine ⟨p,he,p4Q2PZ37BHP_increments s p (fun i => (i.val.1 0).val) ?_⟩
  intro i hi
  have a := (Finset.mem_filter.mp hi).2.2
  have k := (i.val.1 0).val_lt
  change ((p i).val.1 0).val < (i.val.1 0).val
  rw [he i hi]
  change (if (0 : Fin 4) = 0 then (((i.val.1 0).val-1 : ℕ) : ZMod L)
    else i.val.1 0).val < (i.val.1 0).val
  rw [if_pos rfl,ZMod.val_natCast_of_lt (by omega)]
  omega

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_planes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_incidence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_arc
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_forest
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_increments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_strips
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_compact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_surface
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHP_chains
