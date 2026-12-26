import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralPeriodicIncidenceHaarIncrementsV5_PZ37BHP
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
local instance bhqProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHQ_residual (L : ℕ) [NeZero L] :
    Nonempty (((VO L × Fin 3) ⊕ ColQ L) ≃ RQ L) ∧
      Fintype.card (RQ L) = 3*L^4+L^3 := by
  let a := fun z : VO L × Fin 3 =>
    (⟨(z.1,z.2.succ),fun h => (Fin.succ_ne_zero z.2) h.1⟩ : RQ L)
  let b := fun z : ColQ L =>
    (⟨(Fin.cons ((L-1 : ℕ) : ZMod L) z,0),by
      intro h
      have hL := NeZero.pos L
      have e := h.2
      change (((L-1 : ℕ) : ZMod L)).val + 1 < L at e
      rw [ZMod.val_natCast_of_lt (by omega)] at e
      omega⟩ : RQ L)
  let f := Sum.elim a b
  have inj : Function.Injective f := by
    rintro (⟨x,i⟩|x) (⟨y,j⟩|y) e
    · have h : (x,i.succ) = (y,j.succ) := congrArg Subtype.val e
      obtain ⟨rfl,k⟩ := Prod.mk.inj h
      rw [Fin.succ_injective _ k]
    · exact (Fin.succ_ne_zero i (congrArg (fun u : RQ L => u.val.2) e)).elim
    · exact (Fin.succ_ne_zero j (congrArg (fun u : RQ L => u.val.2) e.symm)).elim
    · exact congrArg Sum.inr (funext fun i => congrArg (fun u : RQ L => u.val.1 i.succ) e)
  have sur : Function.Surjective f := by
    rintro ⟨⟨x,i⟩,hi⟩
    cases i using Fin.cases with
    | zero =>
      have h : ¬ (x 0).val+1 < L := fun k => hi ⟨rfl,k⟩
      have t := (x 0).val_lt
      refine ⟨Sum.inr (fun i => x i.succ),Subtype.ext ?_⟩
      change (Fin.cons ((L-1 : ℕ) : ZMod L) (fun i : Fin 3 => x i.succ), (0 : Fin 4)) = (x,0)
      refine Prod.ext ?_ rfl
      funext i
      cases i using Fin.cases with
      | zero =>
        change ((L-1 : ℕ) : ZMod L) = x 0
        rw [show L-1 = (x 0).val by omega,ZMod.natCast_zmod_val]
      | succ j => rfl
    | succ j => exact ⟨Sum.inl (x,j),rfl⟩
  let e := Equiv.ofBijective f ⟨inj,sur⟩
  exact ⟨⟨e⟩,(Fintype.card_congr e.symm).trans (p4Q2PZ37BHP_count L).2.2.2.1⟩

theorem p4Q2PZ37BHQ_rows (L : ℕ) [NeZero L] :
    Nonempty (RowQ L ≃ ↥(SQ L)) ∧ (SQ L).card = 3*(L^4-L^3) := by
  let v := fun z : RowQ L => (Fin.cons ((z.1.val+1 : ℕ) : ZMod L) z.2.1 : VO L)
  have hv (z : RowQ L) : (v z 0).val = z.1.val+1 := by
    have h := z.1.isLt
    exact ZMod.val_natCast_of_lt (by omega)
  let f := fun z : RowQ L =>
    (⟨⟨(v z,z.2.2.succ),fun h => Fin.succ_ne_zero _ h.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,Fin.succ_ne_zero z.2.2,
        show 0 < (v z 0).val by rw [hv]; omega⟩⟩ : ↥(SQ L))
  have inj : Function.Injective f := by
    intro x y e
    have h : (v x 0).val = (v y 0).val :=
      congrArg (fun i : ↥(SQ L) => (i.val.val.1 0).val) e
    rw [hv,hv] at h
    refine Prod.ext (Fin.ext (Nat.succ.inj h)) (Prod.ext ?_ ?_)
    · exact funext fun j => congrArg (fun i : ↥(SQ L) => i.val.val.1 j.succ) e
    · exact Fin.succ_injective _ (congrArg (fun i : ↥(SQ L) => i.val.val.2) e)
  have sur : Function.Surjective f := by
    rintro ⟨⟨⟨x,i⟩,hi⟩,hs⟩
    have h : i ≠ 0 ∧ 0 < (x 0).val := (Finset.mem_filter.mp hs).2
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h.1
    have hx := (x 0).val_lt
    let z : RowQ L := (⟨(x 0).val-1,by omega⟩,fun k => x k.succ,j)
    refine ⟨z,Subtype.ext (Subtype.ext ?_)⟩
    change (v z,j.succ) = (x,j.succ)
    refine Prod.ext ?_ rfl
    funext k
    cases k using Fin.cases with
    | zero =>
      change (((x 0).val-1+1 : ℕ) : ZMod L) = x 0
      rw [Nat.sub_add_cancel h.2,ZMod.natCast_zmod_val]
    | succ k => rfl
  let e := Equiv.ofBijective f ⟨inj,sur⟩
  exact ⟨⟨e⟩,(Fintype.card_coe _).symm.trans
    ((Fintype.card_congr e.symm).trans (p4Q2PZ37BHP_count L).2.2.2.2)⟩

theorem p4Q2PZ37BHQ_step (L : ℕ) [NeZero L] (i : ↥(SQ L)) :
    ∃ q : VO L × PlaneP, AxisP q.2 = 0 ∧ SideP q.2 = i.val.val.2 ∧
      q.1 = LineO L i.val.val.1 ((i.val.val.1 0).val-1) ∧
      UpO L q.1 0 = i.val.val.1 ∧ (q.1 0).val+1 < L := by
  let x := i.val.val.1
  let j := i.val.val.2
  have h : j ≠ 0 ∧ 0 < (x 0).val := (Finset.mem_filter.mp i.property).2
  have m : ∃ k : PlaneP, AxisP k = 0 ∧ SideP k = j := by
    have t : (0 : Fin 4) < j := Fin.pos_of_ne_zero h.1
    obtain ⟨k,hk⟩ := p4Q2PZ37BHP_planes.2 ⟨(0,j),t⟩
    exact ⟨k,Prod.mk.inj (congrArg Subtype.val hk)⟩
  obtain ⟨k,a,b⟩ := m
  have l := (x 0).val_lt
  refine ⟨(LineO L x ((x 0).val-1),k),a,b,rfl,?_,?_⟩
  · funext d
    by_cases hd : d = 0
    · subst d
      change (((x 0).val-1 : ℕ) : ZMod L) + (if (0 : Fin 4) = 0 then 1 else 0) = x 0
      rw [if_pos rfl,← Nat.cast_succ,show ((x 0).val-1).succ = (x 0).val by omega,ZMod.natCast_zmod_val]
    · simp [hd,x]
  · change (((x 0).val-1 : ℕ) : ZMod L).val+1 < L
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega

theorem p4Q2PZ37BHQ_drop (L : ℕ) [NeZero L] (p : RQ L → RQ L)
    (hp : ∀ i ∈ SQ L, (p i).val =
      (LineO L i.val.1 ((i.val.1 0).val-1),i.val.2)) (x : RQ L → G) :
    (∑ i : ↥(SQ L), (1-chi ((x (p i.val))⁻¹*x i.val))) ≤ AQ L (FillQ L x) := by
  choose f hf using p4Q2PZ37BHQ_step L
  have back (i : ↥(SQ L)) :
      (UpO L (f i).1 0,SideP (f i).2) = i.val.val :=
    Prod.ext (hf i).2.2.2.1 (hf i).2.1
  have inj : Function.Injective f := by
    intro i j e
    apply Subtype.ext
    apply Subtype.ext
    rw [← back i,← back j,e]
  let U := FillQ L x
  have free (i : RQ L) : U i.val = x i := dif_pos i.property
  have tree (y : VO L) (h : (y 0).val+1 < L) : U (y,0) = 1 :=
    dif_neg (not_not.mpr ⟨rfl,h⟩)
  have face (i : ↥(SQ L)) :
      1-chi ((x (p i.val))⁻¹*x i.val) = WQ L U (f i) := by
    obtain ⟨a,b,c,_,e⟩ := hf i
    have j : (0 : Fin 4) ≠ SideP (f i).2 := by
      rw [b]
      exact Ne.symm (Finset.mem_filter.mp i.property).2.1
    have t : (UpO L (f i).1 (SideP (f i).2) 0).val+1 < L := by
      change ((f i).1 0 + (if (0 : Fin 4) = SideP (f i).2 then 1 else 0)).val+1 < L
      rw [if_neg j,add_zero]
      exact e
    have m : ((f i).1,SideP (f i).2) = (p i.val).val := by
      rw [hp i.val i.property,c,b]
    change _ = 1-chi (U ((f i).1,AxisP (f i).2) *
      U (UpO L (f i).1 (AxisP (f i).2),SideP (f i).2) *
      (U (UpO L (f i).1 (SideP (f i).2),AxisP (f i).2))⁻¹ *
      (U ((f i).1,SideP (f i).2))⁻¹)
    rw [a,tree _ e,tree _ t,back i,m,free,free,inv_one,one_mul,mul_one]
    have z := (p4Q2PZ37BCO_character ((x (p i.val))⁻¹*x i.val) (x (p i.val))).2
    rw [← mul_assoc,mul_inv_cancel,one_mul] at z
    rw [z]
  calc
    _ = ∑ i : ↥(SQ L), WQ L U (f i) := Finset.sum_congr rfl fun i _ => face i
    _ = ∑ q ∈ Finset.univ.image f, WQ L U q := by
      rw [Finset.sum_image inj.injOn]
    _ ≤ ∑ q, WQ L U q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _))

theorem p4Q2PZ37BHQ_cont (L : ℕ) [NeZero L] :
    Continuous (fun x => AQ L (FillQ L x)) := by
  have c (e : EO L) : Continuous (fun x => FillQ L x e) := by
    by_cases h : ¬TreeP L e
    · simp only [dif_pos h]
      exact continuous_apply _
    · simp only [dif_neg h]
      exact continuous_const
  exact continuous_finset_sum _ fun _ _ => continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp ((((c _).mul (c _)).mul (c _).inv).mul (c _).inv))

theorem p4Q2PZ37BHQ_reduce (L : ℕ) [NeZero L] (t : ℝ) :
    ZQ L t = ∫ x, Real.exp (-(t*AQ L (FillQ L x))) ∂HPi (RQ L) := by
  let F := fun x => Real.exp (-(t*AQ L (FillQ L x)))
  have cf : Continuous F := (continuous_const.mul (p4Q2PZ37BHQ_cont L)).neg.rexp
  refine Eq.trans ?_ (p4Q2PZ37BHP_gauge L F cf)
  apply integral_congr_ae
  filter_upwards with U
  let g := fun x : VO L => PathO L U x (x 0).val
  have m : FillQ L (fun i => GaugeO L g U i.val) = GaugeO L g U := by
    funext e
    by_cases h : ¬TreeP L e
    · exact dif_pos h
    · refine Eq.trans (dif_neg h) ?_
      obtain ⟨x,i⟩ := e
      have a : i = 0 ∧ (x 0).val+1 < L := not_not.mp h
      rw [a.1]
      exact (p4Q2PZ37BHO_axis L U x a.2).symm
  change Real.exp (-(t*AQ L U)) = Real.exp (-(t*AQ L (FillQ L (fun i => GaugeO L g U i.val))))
  rw [m]
  have k : AQ L (GaugeO L g U) = AQ L U := by
    apply Finset.sum_congr rfl
    intro p _
    exact congrArg (fun y => 1-y) (p4Q2PZ37BHO_gauge L g U p.1 (AxisP p.2) (SideP p.2)).2
  rw [k]

theorem p4Q2PZ37BHQ_bounds (L : ℕ) [NeZero L] (t : ℝ) (ht : 0 < t) :
    (3*(L:ℝ)^4+(L:ℝ)^3)*LN (32*t) ≤ Real.log (ZQ L t) ∧
    Real.log (ZQ L t) ≤ 3*((L:ℝ)^4-(L:ℝ)^3)*LN t := by
  rw [p4Q2PZ37BHQ_reduce]
  have card : (Fintype.card (RQ L) : ℝ) = 3*(L:ℝ)^4+(L:ℝ)^3 := by
    exact_mod_cast (p4Q2PZ37BHQ_residual L).2
  constructor
  · rw [← card]
    exact p4Q2PZ37BHP_lower L t ht
  let S := fun x => AQ L (FillQ L x)
  have h : Continuous (fun x => Real.exp (-(t*S x))) :=
    (continuous_const.mul (p4Q2PZ37BHQ_cont L)).neg.rexp
  have pos : 0 < ∫ x, Real.exp (-(t*S x)) ∂HPi (RQ L) := by
    have a := h.integrable_of_hasCompactSupport (μ := HPi (RQ L))
      (HasCompactSupport.of_compactSpace _)
    apply lt_of_le_of_ne (integral_nonneg fun _ => (Real.exp_pos _).le)
    intro e
    have z := (integral_eq_zero_iff_of_nonneg (fun _ => (Real.exp_pos _).le) a).mp e.symm
    obtain ⟨x,hx⟩ := z.exists
    exact (Real.exp_pos _).ne' hx
  obtain ⟨p,hp,mp⟩ := p4Q2PZ37BHP_chains L
  have v := p4Q2PZ37BHO_upper t ht S (p4Q2PZ37BHQ_cont L) _
    mp (p4Q2PZ37BHQ_drop L p hp) pos
  have j : L^3 ≤ L^4 := Nat.pow_le_pow_right (NeZero.pos L) (by decide)
  rw [Fintype.card_coe,(p4Q2PZ37BHQ_rows L).2,Nat.cast_mul,Nat.cast_sub j] at v
  push_cast at v
  exact v

theorem p4Q2PZ37BHQ_pressure (L : ℕ) [NeZero L] (b : ℝ) (hb : 0 < b) :
    (Real.log (ZQ L (b/2))-Real.log (ZQ L b))/(L:ℝ)^4 ≤
      18*CA + 4*|LN (32*b)|/L := by
  exact p4Q2PZ37BHN_pressure b L _ _ hb (by exact_mod_cast (show 1 ≤ L from NeZero.pos L))
    (p4Q2PZ37BHQ_bounds L b hb).1 (p4Q2PZ37BHQ_bounds L _ (half_pos hb)).2

theorem p4Q2PZ37BHQ_side (L : ℕ) [NeZero L] (n : ℕ) (k : Fin 4)
    (x : VO L) (i j : Fin 4) (ne : i ≠ j) :
    AllQ L (ClosedQ L n k true) x i j ∨ AllQ L (ClosedQ L n k false) x i j := by
  have a : (x k+1).val = (x k).val+1 ∨ (x k+1).val = 0 := by
    have h := (x k).val_lt
    have e : x k + 1 = (((x k).val+1 : ℕ) : ZMod L) := by
      rw [Nat.cast_succ,ZMod.natCast_zmod_val]
    rw [e]
    by_cases b : (x k).val+1 < L
    · exact Or.inl (ZMod.val_natCast_of_lt b)
    · rw [show (x k).val+1 = L by omega,ZMod.natCast_self,ZMod.val_zero]
      exact Or.inr rfl
  by_cases u : i = k
  · subst i
    simp only [if_true, Bool.false_eq_true,if_false,ne,Ne.symm ne,add_zero]
    omega
  by_cases v : j = k
  · subst j
    simp only [if_true,Bool.false_eq_true,if_false,u,Ne.symm u,add_zero]
    omega
  simp [u,v,Ne.symm u,Ne.symm v]
  omega

theorem p4Q2PZ37BHQ_seam (L : ℕ) [NeZero L] (n : ℕ) (k : Fin 4) (e : EO L) :
    ClosedQ L n k true e ∧ ClosedQ L n k false e ↔
      e.2 ≠ k ∧ ((e.1 k).val = 0 ∨ (e.1 k).val = n) := by
  rcases Classical.em (e.2 = k) with h | h
  · simp [h]
  · simp only [h,if_true,Bool.false_eq_true,if_false]
    omega

theorem p4Q2PZ37BHQ_fiber (L : ℕ) [NeZero L] (n : ℕ) (k : Fin 4)
    (b : ℝ) (c : VO L × PlaneP → ℝ) :
    let p := fun e => ClosedQ L n k true e ∧ ClosedQ L n k false e
    let q := fun e : {i // ¬p i} => ClosedQ L n k true e.val
    let S := fun U => ∑ z, c z * WQ L U z
    ∃ (A : (Subtype p → G) → (Subtype q → G) → ℝ)
      (B : (Subtype p → G) → ({i // ¬q i} → G) → ℝ),
      Continuous (Function.uncurry A) ∧ Continuous (Function.uncurry B) ∧
      (∀ x, S x = A (fun i => x i.val) (fun i => x i.val.val) +
        B (fun i => x i.val) (fun i => x i.val.val)) ∧
      (∫ x, Real.exp (-(b*S x)) ∂HPi (EO L)) =
        ∫ u, (∫ v, Real.exp (-(b*A u v)) ∂HPi (Subtype q)) *
          (∫ w, Real.exp (-(b*B u w)) ∂HPi {i // ¬q i}) ∂HPi (Subtype p) := by
  intro p q S
  let P := ClosedQ L n k true
  let N := ClosedQ L n k false
  let a := fun (u : Subtype p → G) (v : Subtype q → G) (e : EO L) =>
    if h : p e then u ⟨e,h⟩ else if t : P e then v ⟨⟨e,h⟩,t⟩ else 1
  let d := fun (u : Subtype p → G) (v : {i // ¬q i} → G) (e : EO L) =>
    if h : p e then u ⟨e,h⟩ else if t : P e then 1 else v ⟨⟨e,h⟩,t⟩
  let w := fun z => if InQ L P z then (if InQ L N z then c z/2 else c z) else 0
  let A := fun u v => ∑ z, w z * WQ L (a u v) z
  let B := fun u v => ∑ z, (c z-w z) * WQ L (d u v) z
  have ca (e : EO L) : Continuous (fun z : (Subtype p → G) × (Subtype q → G) => a z.1 z.2 e) := by
    unfold a
    split_ifs <;> fun_prop
  have cd (e : EO L) : Continuous (fun z : (Subtype p → G) × ({i // ¬q i} → G) => d z.1 z.2 e) := by
    unfold d
    split_ifs <;> fun_prop
  have hA : Continuous (Function.uncurry A) := continuous_finset_sum _ fun _ _ =>
    continuous_const.mul (continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp
      ((((ca _).mul (ca _)).mul (ca _).inv).mul (ca _).inv)))
  have hB : Continuous (Function.uncurry B) := continuous_finset_sum _ fun _ _ =>
    continuous_const.mul (continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp
      ((((cd _).mul (cd _)).mul (cd _).inv).mul (cd _).inv)))
  have eq (x : EO L → G) : S x = A (fun i => x i.val) (fun i => x i.val.val) +
        B (fun i => x i.val) (fun i => x i.val.val) := by
    unfold S A B
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    have copy (U : EO L → G) (H : EO L → Prop) (h : InQ L H z)
        (e : ∀ i, H i → U i = x i) : WQ L U z = WQ L x z := by
      obtain ⟨h1,h2,h3,h4⟩ := h
      simp only [e _ h1,e _ h2,e _ h3,e _ h4]
    have l : InQ L P z → WQ L (a (fun i => x i.val) (fun i => x i.val.val)) z = WQ L x z := by
      intro h
      apply copy _ P h
      intro i hi
      by_cases r : p i <;> simp [a,r,hi]
    have r : InQ L N z → WQ L (d (fun i => x i.val) (fun i => x i.val.val)) z = WQ L x z := by
      intro h
      apply copy _ N h
      intro i hi
      by_cases r : p i
      · simp [d,r]
      · have no : ¬P i := fun y => r ⟨y,hi⟩
        simp [d,r,no]
    by_cases u : InQ L P z
    · rw [l u]
      by_cases v : InQ L N z
      · rw [r v]
        ring
      · simp [w,u,v]
    · have ne : AxisP z.2 ≠ SideP z.2 := by
        generalize z.2 = j
        fin_cases j <;> decide
      have v := (p4Q2PZ37BHQ_side L n k z.1 _ _ ne).resolve_left u
      rw [r v]
      simp [w,u]
  exact ⟨A,B,hA,hB,eq,p4Q2PZ37BHP_fiber p q b S A B hA hB eq⟩

theorem p4Q2PZ37BHQ_rim (L : ℕ) [NeZero L] :
    let top := fun z : ℤ × ℤ => (z.1 = (L:ℤ)-1 ∧ 0 ≤ z.2 ∧ z.2 < L) ∨
      (0 ≤ z.1 ∧ z.1 < (L:ℤ)-1 ∧ z.2 = (L:ℤ)-1)
    let low := fun z : ℤ × ℤ => (z.1 = -1 ∧ 0 ≤ z.2 ∧ z.2 < L) ∨
      (0 ≤ z.1 ∧ z.1 < L ∧ z.2 = -1)
    Nonempty ((Fin L ⊕ Fin (L-1)) ≃ Subtype top) ∧
      Nonempty (((Fin L ⊕ Fin (L-1)) ⊕ (Fin L ⊕ Fin L)) ≃ {z // top z ∨ low z}) := by
  intro top low
  have h := NeZero.pos L
  let a : Fin L ⊕ Fin (L-1) → ℤ × ℤ :=
    Sum.elim (fun i => ((L:ℤ)-1,i.val)) (fun i => (i.val,(L:ℤ)-1))
  let b : Fin L ⊕ Fin L → ℤ × ℤ :=
    Sum.elim (fun i => (-1,i.val)) (fun i => (i.val,-1))
  have ha (i) : top (a i) := by
    rcases i with i|i
    · exact Or.inl ⟨rfl,by simp [a],by simp [a]⟩
    · refine Or.inr ⟨?_,?_,rfl⟩
      · simp [a]
      · change (i.val : ℤ) < (L:ℤ)-1
        omega
  have hb (i) : low (b i) := by
    rcases i with i|i
    · exact Or.inl ⟨rfl,by simp [b],by simp [b]⟩
    · exact Or.inr ⟨by simp [b],by simp [b],rfl⟩
  have ia : Function.Injective a := by
    rintro (i|i) (j|j) e <;> simp [a] at e ⊢ <;> omega
  have ib : Function.Injective b := by
    rintro (i|i) (j|j) e <;> simp [b] at e ⊢ <;> omega
  have sa (z) (hz : top z) : ∃ i, a i = z := by
    rcases z with ⟨x,y⟩
    rcases hz with u | u
    · refine ⟨Sum.inl ⟨y.toNat,by omega⟩,?_⟩
      simp [a]; omega
    · refine ⟨Sum.inr ⟨x.toNat,by omega⟩,?_⟩
      simp [a]; omega
  have sb (z) (hz : low z) : ∃ i, b i = z := by
    rcases z with ⟨x,y⟩
    rcases hz with u | u
    · refine ⟨Sum.inl ⟨y.toNat,by omega⟩,?_⟩
      simp [b]; omega
    · refine ⟨Sum.inr ⟨x.toNat,by omega⟩,?_⟩
      simp [b]; omega
  have dis (i j) : a i ≠ b j := by
    intro e
    have x := ha i
    rw [e] at x
    have y := hb j
    unfold top at x
    unfold low at y
    omega
  let f := fun i => (⟨a i,ha i⟩ : Subtype top)
  let g := Sum.elim (fun i => (⟨a i,Or.inl (ha i)⟩ : {z // top z ∨ low z}))
    (fun j => ⟨b j,Or.inr (hb j)⟩)
  refine ⟨⟨Equiv.ofBijective f ⟨fun _ _ e => ia (congrArg Subtype.val e),?_⟩⟩,
    ⟨Equiv.ofBijective g ⟨?_,?_⟩⟩⟩
  · rintro ⟨z,u⟩
    obtain ⟨i,e⟩ := sa z u
    exact ⟨i,Subtype.ext e⟩
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (ia (congrArg Subtype.val e))
    · exact (dis i j (congrArg Subtype.val e)).elim
    · exact (dis j i (congrArg Subtype.val e.symm)).elim
    · exact congrArg Sum.inr (ib (congrArg Subtype.val e))
  · rintro ⟨z,u|u⟩
    · obtain ⟨i,e⟩ := sa z u
      exact ⟨Sum.inl i,Subtype.ext e⟩
    · obtain ⟨i,e⟩ := sb z u
      exact ⟨Sum.inr i,Subtype.ext e⟩

theorem p4Q2PZ37BHQ_rank {κ : Type} [DecidableEq κ] (L : ℕ) [NeZero L]
    (a : ZMod L) (n : ℕ) (hn : 0 < n) (hl : 2*n ≤ L) (B : Finset κ) (hb : B.Nonempty)
    (occupied : ZMod L → κ → Prop)
    (full : ∀ x ∈ ArcP L a n, ∀ y ∈ B, occupied x y) :
    let r := fun x => a+(n:ZMod L)+(a+n)-1-x
    let copy := fun x y => occupied x y ∨ occupied (r x) y
    (∀ x ∈ ArcP L a (2*n), ∀ y ∈ B, copy x y) ∧
      ((ArcP L a n) ×ˢ B).card < ((ArcP L a (2*n)) ×ˢ B).card := by
  intro r copy
  obtain ⟨ne,dis,e,_⟩ := p4Q2PZ37BHP_arc L a n hn hl
  rw [← e]
  constructor
  · intro x hx y hy
    rcases Finset.mem_union.mp hx with h | h
    · exact Or.inl (full x h y hy)
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      apply Or.inr
      change occupied (r (r z)) y
      rw [show r (r z) = z by unfold r; ring]
      exact full z hz y hy
  · rw [Finset.card_product,Finset.card_product,Finset.card_union_of_disjoint dis]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right (Finset.card_pos.mpr ne))
      (Finset.card_pos.mpr hb)

theorem p4Q2PZ37BHQ_box {X A : Type} [Fintype X] [MeasurableSpace A]
    (ν : Measure A) (F w : X → ℝ) (rank : X → ℕ)
    (L : ℕ) [NeZero L] (b : ℝ) (hb : 0 < b) (large : 4*|LN (32*b)| ≤ L)
    (surface : 36864*b ≤ L*Real.exp (-(6*b)))
    (hp : Real.log (ZQ L b) ≤ Real.log (ZQ L (b/2)))
    (top : ∀ x, F x ≤ Real.log (ZQ L (b/2))-Real.log (ZQ L b)) (hn : ∀ x, 0 ≤ w x)
    (cut : ∀ x, 0 < F x → 4*w x < (L:ℝ)^4 →
      ∃ (y z : X) (f g : A → ℝ), rank x < rank y ∧ 2*w x = w y+w z ∧
      Integrable (fun u => f u*f u) ν ∧ Integrable (fun u => g u*g u) ν ∧
      Integrable (fun u => f u*g u) ν ∧
      (∫ u, f u*f u ∂ν) = Real.exp (F y) ∧ (∫ u, g u*g u ∂ν) = Real.exp (F z) ∧
      (∫ u, f u*g u ∂ν) = Real.exp (F x))
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (dlr : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (I : Finset ℕ) (many : (L:ℝ)^4 ≤ 256*(I.card : ℝ))
    (τ : ℕ → Cfg → Cfg) (ct : ∀ i, Continuous (τ i))
    (stat : ∀ i ∈ I, MeasurePreserving (τ i) μ μ)
    (D : Finset IE) (Z : (↥D → G) → ℝ) (cz : Continuous Z) (hb1 : 1 ≤ b)
    (pos : 0 < ∫ x, Real.exp (-b*Z x) ∂HaarU D)
    (edge : ∀ A x,
      let V := (PlaneP × Fin L × Fin L) × (Fin L ⊕ Fin (L-1))
      let W := V ⊕ (Fin 12 × Fin L × Fin L × Fin L)
      ∃ (f : W → ℝ) (g : V → ℝ) (u : ℝ), SumY (Inc D) (Patch D A x) = u + ∑ i, f i ∧
        Z x = u + ∑ i, g i ∧ (∀ i, 0 ≤ f i ∧ f i ≤ 2) ∧ (∀ i, 0 ≤ g i ∧ g i ≤ 2))
    (localZ : ∀ J ⊆ I, ∃ d, w d ≤ 6*(J.card : ℝ) ∧
      ∃ R : (↥D → G) → ℝ, Continuous R ∧
        (∀ A x, (∏ j ∈ J, Real.exp (b/2*SumL (τ j (Patch D A x)))) = R x) ∧
        (∫ x, R x*Real.exp (-b*Z x) ∂HaarU D)/(∫ x, Real.exp (-b*Z x) ∂HaarU D) =
          Real.exp (F d)) :
    (∫ U, HeatL b U ∂μ) ≤ 4*CN ∧ (∫ U, DM b U ∂μ) ≤ 4*CN ∧
    ∀ i j : Ix, Mom μ (fun U => WE (Fan i) U - WE (Fan j) U) ≤ (16/b^2)*(4*CN) := by
  refine p4Q2PZ37BHP_box ν F w rank b L _ _ hb (by exact_mod_cast (show 1 ≤ L from NeZero.pos L))
    large surface (p4Q2PZ37BHQ_bounds L b hb).1 (p4Q2PZ37BHQ_bounds L _ (half_pos hb)).2
    hp top hn cut μ dlr I many τ ct stat D Z cz hb1 pos ?_ localZ
  intro A x
  obtain ⟨f,g,u,ha,hc,hf,hg⟩ := edge A x
  exact (p4Q2PZ37BHP_surface L).2 f g _ _ u ha hc hf hg

theorem p4Q2PZ37BHQ_dual (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T)
    (f g : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ)
    (mg : Measurable g) (hg : MemLp g 2 μ)
    (anti : ∀ U, g (T U)*RatioX β D T U = -g U) :
    let p := PE (RatioX β D T) T f
    (∫ U, 2*g U*f U ∂μ) ≤ Mom μ g + Mom μ (fun U => f U-p U) := by
  intro p
  obtain ⟨mp,hp,same,_⟩ := p4Q2PZ37BHE_invariant β μ hi D T ht inv f mf hf
  have z := p4Q2PZ37BHE_change β μ hi D T ht inv (fun U => 2*g U*p U)
    ((measurable_const.mul mg).mul mp)
  have e : (∫ U, 2*g (T U)*p (T U)*RatioX β D T U ∂μ) = ∫ U, -(2*g U*p U) ∂μ := by
    apply integral_congr_ae
    filter_upwards with U
    have a : p (T U) = p U := same U
    rw [a]
    linear_combination 2*p U * anti U
  rw [e,integral_neg] at z
  have zero : (∫ U, 2*g U*p U ∂μ) = 0 := by linarith only [z]
  have m : MemLp (fun U => 2*g U) 2 μ := hg.const_mul 2
  have a : Integrable (fun U => 2*g U*p U) μ := m.integrable_mul hp
  have b : Integrable (fun U => 2*g U*f U) μ := m.integrable_mul hf
  have c : Integrable (fun U => (f U-p U)^2) μ := (hf.sub hp).integrable_sq
  have j : Integrable (fun U => g U^2) μ := hg.integrable_sq
  have l := integral_mono b ((j.add c).add a) (fun U => by
    change 2*g U*f U ≤ (g U)^2+(f U-p U)^2+2*g U*p U
    nlinarith only [sq_nonneg (g U-(f U-p U))])
  change _ ≤ ∫ U, ((g U)^2+(f U-p U)^2)+2*g U*p U ∂μ at l
  have jc : Integrable (fun U => g U^2+(f U-p U)^2) μ := j.add c
  rw [integral_add jc a,integral_add j c,zero,add_zero] at l
  exact l

theorem p4Q2PZ37BHQ_diss (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (I : Finset ℕ)
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (ht : ∀ i ∈ I, GoodV (D i) (T i) ∧ Function.Involutive (T i))
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ)
    (w : ℕ → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (unit : ∑ i ∈ I, w i = 1)
    (g : ℕ → Cfg → ℝ) (c : ℝ)
    (data : ∀ i ∈ I, Measurable (g i) ∧ MemLp (g i) 2 μ ∧
      ∀ U, g i (T i U)*RatioX β (D i) (T i) U = -g i U)
    (rep : ∀ᵐ U ∂μ, ∑ i ∈ I, w i*g i U = c*f U)
    (cost : ∑ i ∈ I, w i*Mom μ (g i) ≤ c*Mom μ f) :
    c*Mom μ f ≤ Mom μ f - ∑ i ∈ I, w i*Mom μ (PE (RatioX β (D i) (T i)) (T i) f) := by
  let P := fun i => PE (RatioX β (D i) (T i)) (T i) f
  have k (i : ℕ) (h : i ∈ I) : w i*(∫ U, 2*g i U*f U ∂μ) ≤
      w i*Mom μ (g i) + (w i*Mom μ f - w i*Mom μ (P i)) := by
    rw [← mul_sub,← mul_add,(p4Q2PZ37BHN_loss β μ hi (D i) (T i)
      (ht i h).1 (ht i h).2 f mf hf).1]
    exact mul_le_mul_of_nonneg_left (p4Q2PZ37BHQ_dual β μ hi (D i) (T i)
      (ht i h).1 (ht i h).2 f (g i) mf hf (data i h).1 (data i h).2.1
      (data i h).2.2) (hw i h)
  have e : (∑ i ∈ I, w i*(∫ U, 2*g i U*f U ∂μ)) = 2*c*Mom μ f := by
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum]
    · apply integral_congr_ae
      filter_upwards [rep] with U h
      calc
        _ = (∑ i ∈ I, w i*g i U)*(2*f U) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [h]; ring
    · intro i h
      have m : MemLp (fun U => 2*g i U) 2 μ := (data i h).2.1.const_mul 2
      exact (m.integrable_mul hf).const_mul _
  have l := Finset.sum_le_sum k
  rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,unit,one_mul] at l
  change _ ≤ Mom μ f - ∑ i ∈ I, w i*Mom μ (P i)
  linarith only [cost,l]

theorem p4Q2PZ37BHQ_mix (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (localData : ∀ᶠ n in atTop, 1 ≤ β n ∧ ∀ p q : IP, (∫ U, WE p U ∂(μ n)) = ∫ U, WE q U ∂(μ n))
    (M : ℝ) (align : ∀ᶠ n in atTop, (∫ U, DM (β n) U ∂(μ n)) ≤ M)
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (x : ℕ → ℝ), DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ 
        |F n l| ≤ L ∧ (r < t → t-r ≤ k ∧ x k = F n l ∧ |x 0| ≤ L ∧ ∀ d,
          ∃ (I : Finset ℕ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
            (f : Cfg → ℝ) (w : ℕ → ℝ) (g : ℕ → Cfg → ℝ),
            (∀ j ∈ I, GoodV (D j) (T j) ∧ Function.Involutive (T j)) ∧
            Measurable f ∧ MemLp f 2 (μ n) ∧ (∀ j ∈ I, 0 ≤ w j) ∧ (∑ j ∈ I, w j) = 1 ∧
            (∀ j ∈ I, Measurable (g j) ∧ MemLp (g j) 2 (μ n) ∧
              ∀ U, g j (T j U)*RatioX (β n) (D j) (T j) U = -g j U) ∧
            (∀ᵐ U ∂(μ n), ∑ j ∈ I, w j*g j U = 12*m*a n*f U) ∧
            (∑ j ∈ I, w j*Mom (μ n) (g j)) ≤ 12*m*a n*Mom (μ n) f ∧
            (x d)^2 = Mom (μ n) f ∧
            (x (d+1))^2 ≤ ∑ j ∈ I, w j*Mom (μ n) (PE (RatioX (β n) (D j) (T j)) (T j) f)))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (g d : ℕ → ℝ),
        ∀ T : Ix → Ix → Cfg → Cfg,
          (∀ r j, GoodV (DomV j r) (T r j) ∧ Function.Involutive (T r j) ∧
            ∀ U, DD j r (T r j U) = -DD j r U) →
          ∃ r : Ix, |(∑ t ∈ s n, if b n t = l then F n t else 0) - RawK (μ n) S p u v g d| +
            (|ErrK (μ n) S p u v g d| + CostL (β n) (μ n) S p u v (fun e => (g e+d e)/2) r (T r))
              ≤ a n*C*DecayX l (i n) m (a n)) :
    (∀ᶠ n in atTop, ∀ j k : Ix, Mom (μ n) (fun U => WE (Fan j) U-WE (Fan k) U) ≤
      (16/(β n)^2)*(Real.exp CA*M)) ∧
    (∀ᶠ n in atTop, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
      Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  constructor
  · filter_upwards [localData,align] with n hn h
    intro j k
    exact (p4Q2PZ37BHM_second (β n) (lt_of_lt_of_le zero_lt_one hn.1)
      (μ n) (hi n) j k).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le) (by positivity))
  refine p4Q2PZ37BHL_uniform β μ hi s i F b a m C A L B hL cap hm hC ha scale localData ?_ far near
  filter_upwards [mix] with n hn
  intro l hl h
  obtain ⟨t,r,k,x,sep,rad,raw,tail⟩ := hn l hl h
  refine ⟨t,r,k,x,sep,rad,raw,fun e => ?_⟩
  obtain ⟨dist,eq,start,loss⟩ := tail e
  refine ⟨dist,eq,start,fun d => ?_⟩
  obtain ⟨I,D,T,f,w,g,ht,mf,hf,hw,unit,data,rep,cost,hx,hy⟩ := loss d
  rw [hx]
  exact (p4Q2PZ37BHQ_diss (β n) (μ n) (hi n) I D T ht f mf hf w hw unit
    g _ data rep cost).trans (sub_le_sub_left hy _)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_pressure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_side
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_seam
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_fiber
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_rim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_rank
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_diss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHQ_mix
