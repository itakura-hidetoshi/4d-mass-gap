import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralTemporalDilutionObstructionV1_PZ37BJC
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
local instance bjdProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BJD_slice (p : IP) (j : Fin 4) (e : (IR p j).2 = 0) :
    (IR p j).1 0 = p.1 0 := by
  have a : ∀ q : PlanesD, q.val.2 ≠ 0 := by decide +kernel
  have d := a p.2
  fin_cases j <;>
    simp [integerHypercubicPlaquetteBoundaryEdge,integerHypercubicPlaquetteFirstAxis,
      integerHypercubicPlaquetteSecondAxis,integerHypercubicShift,integerHypercubicUnit,
      d,Ne.symm d] at e ⊢

theorem p4Q2PZ37BJD_zone (z : Site) (l : IE) (h : l ∈ ZoneZ z) :
    l.2 = 0 ∧ l.1 0 = z 0 := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  have tab : ∀ k : Ix, (MidZ k).2 = 0 ∧ (MidZ k).1 0 = 0 := by decide +kernel
  refine ⟨(tab j).1,?_⟩
  change ((MidZ j).1+z) 0 = z 0
  rw [Pi.add_apply,(tab j).2,zero_add]

theorem p4Q2PZ37BJD_weight (b : ℝ) (z w : Site) (ne : z 0 ≠ w 0)
    (T : Cfg → Cfg) (ht : GoodV (ZoneZ w) T) (U : Cfg) :
    IW b (ZoneZ z) (T U) = IW b (ZoneZ z) U := by
  have e : Act (Inc (ZoneZ z)) (T U) = Act (Inc (ZoneZ z)) U := by
    unfold p4Q2PZ37AYE_action
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨l,hl,j,hj⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
    subst l
    obtain ⟨a,c⟩ := p4Q2PZ37BJD_zone z _ hl
    have h (k : Fin 4) : T U (IR p k) = U (IR p k) := by
      apply p4Q2PZ37BHE_out _ _ ht
      intro mem
      obtain ⟨d,t⟩ := p4Q2PZ37BJD_zone w _ mem
      exact ne (c.symm.trans ((p4Q2PZ37BJD_slice p j a).trans
        ((p4Q2PZ37BJD_slice p k d).symm.trans t)))
    simp only [p4Q2PZ37AYE_holonomy,h]
  unfold p4Q2PZ37AYF_weight
  rw [e]

theorem p4Q2PZ37BJD_local (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (z : Site) (U V : Cfg) (same : ∀ l : IE, l.2 ≠ 0 → V l = U l)
    (onZ : ∀ l ∈ ZoneZ z, V l = U l) :
    ∀ l ∈ ZoneZ z, JumpZ z A V l = JumpZ z A U l := by
  let read := fun (W : Cfg) (l : IE) => W (l.1+z,l.2)
  have aux (l : IE) (hl : l.2 ≠ 0) : read V l = read U l := same _ hl
  have t : ∀ j : Ix, (MidZ j).2 = 0 ∧ (Arm (j,0)).2 ≠ 0 ∧ (Arm (j,2)).2 ≠ 0 :=
    by decide +kernel
  have aux' (l : IE) (hl : l.2 ≠ 0) : A (read V) l = A (read U) l := by
    have o : l ∉ SixZ := by
      intro mem
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
      exact hl ((congrArg Prod.snd eq).symm.trans (t i).1)
    rw [p4Q2PZ37BHE_out _ _ ha _ _ o,p4Q2PZ37BHE_out _ _ ha _ _ o,aux l hl]
  have lab (C D : Cfg) (h : ∀ l : IE, l.2 ≠ 0 → D l = C l) :
      LabZ D = LabZ C ∧ BaseZ D = BaseZ C :=
    ⟨funext fun i => congrArg (InvT i.2) (h _ (t i).2.1),
      funext fun i => congrArg (InvT i.2) (h _ (t i).2.2)⟩
  obtain ⟨a,b⟩ := lab _ _ aux
  obtain ⟨c,d⟩ := lab _ _ aux'
  intro l hl
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  let j := PermZ SwitchV i
  have mem : ShiftBiz z (MidZ j) ∈ ZoneZ z :=
    Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩
  have val : read V (MidZ j) = read U (MidZ j) := onZ _ mem
  have s : Six (read V) Fan Slot j = Six (read U) Fan Slot j := by
    rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,a,b]
    exact congrArg (PhiZ (LabZ (read U) j) (BaseZ (read U) j)) val
  have eq := (act (read V) i).trans (s.trans (act (read U) i).symm)
  rw [p4Q2PZ37BHZ_six,p4Q2PZ37BHZ_six,c,d] at eq
  change LabZ (A (read U)) i*(A (read V) (MidZ i))⁻¹*(BaseZ (A (read U)) i)⁻¹ =
    LabZ (A (read U)) i*(A (read U) (MidZ i))⁻¹*(BaseZ (A (read U)) i)⁻¹ at eq
  change A (read V) ((MidZ i).1+z-z,(MidZ i).2) = A (read U) ((MidZ i).1+z-z,(MidZ i).2)
  rw [add_sub_cancel_right]
  exact inv_injective (mul_left_cancel (mul_right_cancel eq))

theorem p4Q2PZ37BJD_commute (A : Cfg → Cfg) (ha : GoodV SixZ A)
    (act : ∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i))
    (z w : Site) (ne : z 0 ≠ w 0)
    (hz : GoodV (ZoneZ z) (JumpZ z A)) (hw : GoodV (ZoneZ w) (JumpZ w A)) (U : Cfg) :
    JumpZ z A (JumpZ w A U) = JumpZ w A (JumpZ z A U) := by
  have sep (l : IE) (a : l ∈ ZoneZ z) (c : l ∈ ZoneZ w) : False :=
    ne ((p4Q2PZ37BJD_zone _ _ a).2.symm.trans (p4Q2PZ37BJD_zone _ _ c).2)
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

theorem p4Q2PZ37BJD_preserve (b : ℝ) (μ : Measure Cfg)
    (z w : Site) (ne : z 0 ≠ w 0) (T S : Cfg → Cfg)
    (hs : GoodV (ZoneZ w) S) (comm : ∀ U, T (S U) = S (T U))
    (qt : Measure.QuasiMeasurePreserving T μ μ) (qs : Measure.QuasiMeasurePreserving S μ μ)
    (x y : Lp ℝ 2 μ) (f : ∀ᵐ U ∂μ, x (S U) = x U)
    (rep : ⇑y =ᵐ[μ] ProjE b (ZoneZ z) T (⇑x)) : ∀ᵐ U ∂μ, y (S U) = y U := by
  filter_upwards [rep,qs.ae rep,f,qt.ae f] with U a c d t
  have e : RatioX b (ZoneZ z) T (S U) = RatioX b (ZoneZ z) T U := by
    change IW b (ZoneZ z) (T (S U))/IW b (ZoneZ z) (S U) = _
    rw [comm,p4Q2PZ37BJD_weight b z w ne S hs,p4Q2PZ37BJD_weight b z w ne S hs]
  refine c.trans (Eq.trans ?_ a.symm)
  change (x (S U)+RatioX b (ZoneZ z) T (S U)*x (T (S U)))/(1+RatioX b (ZoneZ z) T (S U)) = _
  rw [e,comm,t,d]

theorem p4Q2PZ37BJD_parallel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z) (i j : ℕ)
    (keep : ∀ x, P j x = x → P j (P i x) = P i x) (x : H) :
    P i (P j x) = P j (P i x) := by
  have e (y : H) : ⟪P i (P j x),y⟫_ℝ = ⟪P j (P i x),y⟫_ℝ := by
    calc
      _ = ⟪P i (P j x),P j y⟫_ℝ := by rw [← sym j,keep _ (idem j x)]
      _ = ⟪x,P i (P j y)⟫_ℝ := by rw [sym i,sym j,keep _ (idem j y)]
      _ = _ := by rw [sym j,sym i]
  apply sub_eq_zero.mp
  have t : ⟪P i (P j x) - P j (P i x),P i (P j x) - P j (P i x)⟫_ℝ = 0 := by
    rw [inner_sub_left,e,sub_self]
  exact inner_self_eq_zero.mp t

theorem p4Q2PZ37BJD_unit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (idem : ∀ i z, P i (P i z) = P i z)
    (K : Submodule ℝ H) (stable : ∀ i x, x ∈ K → P i x ∈ K)
    (ker : ∀ x ∈ K, (∀ i, P i x = x) → x = 0) (τ : ℕ → ℕ)
    (comm : ∀ i j, τ i ≠ τ j → ∀ x, P i (P j x) = P j (P i x))
    (n : ℕ) (x : H) (hx : x ∈ K) (nz : x ≠ 0) (safe : ∀ i, τ i ≠ n → P i x = x) :
    ∃ i, τ i = n ∧ ∃ y ∈ K, ‖y‖ = 1 ∧ P i y = 0 ∧ ∀ j, τ j ≠ n → P j y = y := by
  have h : ¬ ∀ i, P i x = x := fun t => nz (ker x hx t)
  obtain ⟨i,e⟩ := not_forall.mp h
  have a : τ i = n := by
    by_contra ne
    exact e (safe i ne)
  have b : x-P i x ≠ 0 := sub_ne_zero.mpr (Ne.symm e)
  refine ⟨i,a,‖x-P i x‖⁻¹ • (x-P i x),K.smul_mem _ (K.sub_mem hx (stable i x hx)),?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr b)]
  · rw [map_smul,map_sub,idem,sub_self,smul_zero]
  intro j t
  rw [map_smul,map_sub,comm j i (by rw [a]; exact t),safe j t]

theorem p4Q2PZ37BJD_recover {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z) (K : Submodule ℝ H) (τ : ℕ → ℕ)
    (unit : ∀ n, ∃ i, τ i = n ∧ ∃ y ∈ K, ‖y‖ = 1 ∧ P i y = 0 ∧ ∀ j, τ j ≠ n → P j y = y)
    (n : ℕ) :
    ∃ x ∈ K, ‖x‖^2 = (n:ℝ) ∧ (∀ j, ‖x-P j x‖^2 ≤ 1) ∧
      (∀ j, n ≤ τ j → P j x = x) ∧ ∃ S : Finset ℕ, S.card = n ∧
        (∀ j ∈ S, τ j < n) ∧ (∀ j ∈ S, ∀ k ∈ S, τ j = τ k → j = k) ∧
        (∑ j ∈ S, ‖x-P j x‖^2) = ‖x‖^2 ∧
        ∃ l : List ℕ, l.length = n ∧ (∀ j ∈ l, j ∈ S) ∧ l.foldr (fun i z => P i z) x = 0 := by
  induction n with
  | zero =>
    refine ⟨0,K.zero_mem,by simp,by simp,by simp,∅,rfl,by simp,by simp,by simp,[],rfl,by simp,rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,a,c,d,S,size,time,inj,total,l,len,mem,kill⟩ := ih
    obtain ⟨i,ti,y,hy,u,v,f⟩ := unit n
    have fresh : i ∉ S := fun h => (time i h).ne ti
    have fix := d i ti.ge
    have orth := sym i x y
    rw [fix,v,inner_zero_right] at orth
    have sq : ‖x+y‖^2 = (↑(n+1 : ℕ) : ℝ) := by
      rw [norm_add_sq_real,orth,a,u,Nat.cast_succ]
      ring
    have prior (j : ℕ) (t : τ j ≠ n) : x+y-P j (x+y) = x-P j x := by
      rw [map_add,f j t,add_sub_add_right_eq_sub]
    refine ⟨x+y,K.add_mem hx hy,sq,?_,?_,insert i S,by rw [Finset.card_insert_of_notMem fresh,size],
      ?_,?_,?_,l ++ [i],by simp [len],?_,?_⟩
    · intro j
      by_cases t : τ j = n
      · rw [map_add,d j t.ge,add_sub_add_left_eq_sub]
        have h := p4Q2PZ37BJB_loss P sym idem y j
        rw [u] at h
        nlinarith [sq_nonneg ‖P j y‖]
      rw [prior j t]
      exact c j
    · intro j h
      rw [map_add,d j (by omega),f j (by omega)]
    · intro j h
      rcases Finset.mem_insert.mp h with rfl|h
      · omega
      exact Nat.lt_succ_of_lt (time j h)
    · intro j hj k hk eq
      rcases Finset.mem_insert.mp hj with rfl|h <;> rcases Finset.mem_insert.mp hk with rfl|g
      · rfl
      · have := time k g
        omega
      · have := time j h
        omega
      exact inj j h k g eq
    · have e : (∑ j ∈ S, ‖x+y-P j (x+y)‖^2) = ‖x‖^2 := by
        refine Eq.trans (Finset.sum_congr rfl ?_) total
        intro j hj
        rw [prior j (time j hj).ne]
      rw [Finset.sum_insert fresh,e,map_add,fix,v,add_zero,add_sub_cancel_left,u,sq,a,Nat.cast_succ]
      ring
    · intro j hj
      rcases List.mem_append.mp hj with h|h
      · exact Finset.mem_insert_of_mem (mem j h)
      exact Finset.mem_insert.mpr (Or.inl (List.mem_singleton.mp h))
    rw [List.foldr_append,List.foldr_cons,List.foldr_nil,map_add,fix,v,add_zero]
    exact kill

theorem p4Q2PZ37BJD_actual (b : ℝ) (hb : |b| < 1/72) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) :
    ∃ (m : Set.Iic (inferInstance : MeasurableSpace Cfg)) (A : Cfg → Cfg)
      (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
      m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) ∧
      GoodV SixZ A ∧
      (∀ U i, Six (A U) Fan Slot i = Six U Fan Slot (PermZ SwitchV i)) ∧
      (∀ i, GoodV (D i) (T i)) ∧ (∀ i, Function.Involutive (T i)) ∧
      (∀ z : Site, ∃ i, ∀ U : Cfg, T i (fun l => U (l.1-z,l.2)) = fun l => A U (l.1-z,l.2)) ∧
      (∀ i, ∃ z : Site, T i = (fun U l => A (fun e => U (e.1+z,e.2)) (l.1-z,l.2))) ∧
      ∃ P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ,
        (∀ i f, ⇑(P i f) =ᵐ[μ] ProjE b (D i) (T i) (⇑f)) ∧
        (∀ x, condExpL2 ℝ ℝ m.property x = 0 → x ≠ 0 → ∃ i, 0 < ‖x-P i x‖^2) ∧
        ∃ τ : ℕ → ℕ, (∀ i j, τ i ≠ τ j → ∀ x, P i (P j x) = P j (P i x)) ∧
        ∀ n : ℕ,
    ∃ x : Lp ℝ 2 μ, condExpL2 ℝ ℝ m.property x = 0 ∧ ‖x‖^2 = (n:ℝ) ∧ (∀ j, ‖x-P j x‖^2 ≤ 1) ∧
      (∀ j, n ≤ τ j → P j x = x) ∧ ∃ S : Finset ℕ, S.card = n ∧
        (∀ j ∈ S, τ j < n) ∧ (∀ j ∈ S, ∀ k ∈ S, τ j = τ k → j = k) ∧
        (∑ j ∈ S, ‖x-P j x‖^2) = ‖x‖^2 ∧
        ∃ l : List ℕ, l.length = n ∧ (∀ j ∈ l, j ∈ S) ∧ l.foldr (fun i z => P i z) x = 0 := by
  obtain ⟨m,A,D₀,T,space,ha,act,_,inv,cover,only,ker⟩ := p4Q2PZ37BJA_actual b hb μ hi
  have ia : Function.Involutive A := by
    obtain ⟨i,e⟩ := cover 0
    have u : T i = A := by funext U; simpa only [sub_zero] using e U
    rw [← u]
    exact inv i
  choose z ez using only
  let D := fun i => ZoneZ (z i)
  have good (i : ℕ) : GoodV (D i) (T i) := by
    have h := p4Q2PZ37BIJ_translate SixZ (z i) A ha ia
    simp only [neg_neg,← sub_eq_add_neg] at h
    rw [ez i]
    exact h.1
  obtain ⟨P,rep,idem,sym,fixed,_⟩ := p4Q2PZ37BIE_family b μ hi D T good inv
  let τ := fun i => (z i 0).natAbs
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
  have comm (i j : ℕ) (ne : τ i ≠ τ j) (x : Lp ℝ 2 μ) : P i (P j x) = P j (P i x) := by
    have neq : z i 0 ≠ z j 0 := fun e => ne (congrArg Int.natAbs e)
    have c (U : Cfg) : T i (T j U) = T j (T i U) := by
      have gi := good i
      have gj := good j
      rw [ez i] at gi
      rw [ez j] at gj
      rw [ez i,ez j]
      exact p4Q2PZ37BJD_commute A ha act _ _ neq gi gj U
    refine p4Q2PZ37BJD_parallel P sym idem i j ?_ x
    intro y hy
    apply (fixed j _).mpr
    exact p4Q2PZ37BJD_preserve b μ _ _ neq _ _ (good j) c (qm i) (qm j) y _
      ((fixed j y).mp hy) (rep i y)
  refine ⟨m,A,D,T,space,ha,act,good,inv,cover,fun i => ⟨z i,ez i⟩,P,rep,?_,τ,comm,?_⟩
  · intro x hx ne
    by_contra! h
    apply ne
    refine ker x (fun i => (fixed i x).mp ?_) hx
    by_contra e
    exact (not_lt.mpr (h i)) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm e))))
  let K : Submodule ℝ (Lp ℝ 2 μ) := LinearMap.ker (condExpL2 ℝ ℝ (μ := μ) m.property).toLinearMap
  have spatial (i : ℕ) (g : lpMeas ℝ ℝ m.val 2 μ) : P i g.val = g.val :=
    (fixed i _).mpr (p4Q2PZ37BJA_hidden μ m space _ (qm i) (hid i) g)
  have st : ∀ i z, z ∈ K → P i z ∈ K := by
    intro i z hz
    let y := condExpL2 ℝ ℝ m.property (P i z)
    have a := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property (P i z) y.val y.property
    have c := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property z y.val y.property
    change condExpL2 ℝ ℝ m.property z = 0 at hz
    rw [hz] at c
    change ⟪(0 : Lp ℝ 2 μ),y.val⟫_ℝ = ⟪z,y.val⟫_ℝ at c
    rw [inner_zero_left] at c
    rw [sym,spatial,← c] at a
    exact Subtype.ext (inner_self_eq_zero.mp a)
  have pk (x : Lp ℝ 2 μ) (hx : x ∈ K) (h : ∀ i, P i x = x) : x = 0 :=
    ker x (fun i => (fixed i x).mp (h i)) hx
  intro n
  refine p4Q2PZ37BJD_recover P sym idem K τ ?_ n
  intro k
  let p : Site := fun _ => (k:ℤ)
  obtain ⟨y,cy,ny,fy⟩ := p4Q2PZ37BJC_edge b μ hi m space p
  refine p4Q2PZ37BJD_unit P idem K st pk τ comm k y cy (norm_ne_zero_iff.mp (by rw [ny]; norm_num)) ?_
  intro i hn
  apply (fixed i y).mpr
  refine fy (T i) (qm i) (hid i) ?_
  intro U
  apply p4Q2PZ37BHE_out _ _ (good i)
  intro mem
  have e : (k:ℤ) = z i 0 := (p4Q2PZ37BJD_zone _ _ mem).2
  apply hn
  unfold τ
  rw [← e,Int.natAbs_natCast]

theorem p4Q2PZ37BJD_block {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z) (x : H) (l : List ℕ)
    (nd : l.Nodup) (comm : ∀ i ∈ l, ∀ j ∈ l, ∀ y, P i (P j y) = P j (P i y)) :
    ‖x‖^2 - ‖l.foldr (fun i z => P i z) x‖^2 ≤ ∑ i ∈ l.toFinset, ‖x-P i x‖^2 := by
  induction l generalizing x with
  | nil => simp
  | cons i l ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have sub := ih (P i x) nodup (fun j a k b =>
      comm j (List.mem_cons_of_mem _ a) k (List.mem_cons_of_mem _ b))
    have shift (s : List ℕ) (h : ∀ j ∈ s, j ∈ l) :
        P i (s.foldr (fun k z => P k z) x) = s.foldr (fun k z => P k z) (P i x) := by
      induction s with
      | nil => rfl
      | cons j s it =>
        rw [List.foldr_cons,comm i (by simp) j (List.mem_cons_of_mem _ (h j (by simp))),
          it (fun k m => h k (List.mem_cons_of_mem _ m))]
        rfl
    rw [List.foldr_cons,shift l (fun _ a => a),List.toFinset_cons,
      Finset.sum_insert (by simpa using fresh : i ∉ l.toFinset)]
    have t : (∑ j ∈ l.toFinset, ‖P i x-P j (P i x)‖^2) ≤ ∑ j ∈ l.toFinset, ‖x-P j x‖^2 := by
      apply Finset.sum_le_sum
      intro j m
      rw [comm j (List.mem_cons_of_mem _ (List.mem_toFinset.mp m)) i (by simp),← map_sub]
      have a := p4Q2PZ37BJB_loss P sym idem (x-P j x) i
      linarith [sq_nonneg ‖x-P j x-P i (x-P j x)‖]
    linarith [p4Q2PZ37BJB_loss P sym idem x i]

theorem p4Q2PZ37BJD_gap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z) (K : Submodule ℝ H) (r : ℝ)
    (blocks : ∀ x ∈ K, ∃ l : List ℕ, l.Nodup ∧
      (∀ i ∈ l, ∀ j ∈ l, ∀ y, P i (P j y) = P j (P i y)) ∧
      ‖l.foldr (fun i z => P i z) x‖^2 ≤ (1-r)*‖x‖^2) :
    ∀ x ∈ K, ∃ S : Finset ℕ, ∀ F : Finset ℕ, S ⊆ F →
      r*‖x‖^2 ≤ ∑ i ∈ F, ‖x-P i x‖^2 := by
  intro x hx
  obtain ⟨l,nd,c,h⟩ := blocks x hx
  refine ⟨l.toFinset,?_⟩
  intro F sub
  have t := p4Q2PZ37BJD_block P sym idem x l nd c
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => sq_nonneg ‖x-P i x‖))
  linarith

theorem p4Q2PZ37BJD_haar (i j : ℕ) :
    (↑(i+j+2 : ℕ) : ℂ) * ((∫ g, Mv (i+1) j g ∂DH) - (∫ g, Mv i (j+1) g ∂DH)) =
      ((i:ℂ)-j)*(∫ g, Mv i j g ∂DH) := by
  obtain ⟨a,c⟩ := p4Q2PZ37BIZ_ladder i j
  rw [mul_sub,a,c]
  push_cast
  ring

theorem p4Q2PZ37BJD_shell (q C : ℝ) (hq : 0 ≤ q) (small : 6*q < 1)
    (u : ℕ → ℝ) (h : u 0 ≤ C)
    (v : ℕ → Fin 6 → ℝ) (step : ∀ n, u (n+1) ≤ ∑ j, v n j)
    (bound : ∀ n j, v n j ≤ q*u n) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∀ L : ℕ, (∑ k ∈ Finset.range L, u (n+d+k)) < ε := by
  intro ε he
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 6*q by positivity) small
  have t : Tendsto (fun d : ℕ => (6*q)^d*((6*q)^n*C)) atTop (𝓝 0) := by
    simpa using lim.mul_const ((6*q)^n*C)
  obtain ⟨d,hd⟩ := (t.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr small) he))).exists
  change (6*q)^d*((6*q)^n*C) < (1-6*q)*ε at hd
  refine ⟨d,?_⟩
  intro L
  have a := p4Q2PZ37BJC_mix q C hq small u h v step bound (n+d) L
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr small.le)
  by_cases hc : 0 ≤ C
  · rw [pow_add (6*q) n d] at a
    have z : 0 ≤ (6*q)^(n+d+L)*C := by positivity
    linarith only [a,z,hd]
  have b (m : ℕ) : u (m+1) ≤ 6*q*u m := by
    refine (step m).trans ((Finset.sum_le_sum (fun j _ => bound m j)).trans ?_)
    simp [mul_assoc]
  have y : (∑ k ∈ Finset.range L, u (n+d+k)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro k _
    exact (p4Q2PZ37BJB_paths q C hq u h b _).trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hc))
  exact mul_lt_mul_of_pos_left (y.trans_lt he) (sub_pos.mpr small)

theorem p4Q2PZ37BJD_current (b : ℝ) (D : Finset IE) (U V : Cfg) :
    IW b D U*(1-2/(1+IW b D V/IW b D U)) + IW b D V*(1-2/(1+IW b D U/IW b D V)) =
      -((IW b D V-IW b D U)^2/(IW b D V+IW b D U)) := by
  obtain ⟨h,e⟩ := p4Q2PZ37BJA_current b D U V
  rw [show 1-2/(1+IW b D U/IW b D V) = -(1-2/(1+IW b D V/IW b D U)) by linarith,e]
  ring

theorem p4Q2PZ37BJD_cancel (b : ℝ) (J : Finset ℕ) (D : ℕ → Finset IE)
    (U V : ℕ → Cfg) (c : ℕ → ℝ) (hc : ∀ j ∈ J, 0 ≤ c j) :
    (∑ j ∈ J, c j*(IW b (D j) (U j)*(1-2/(1+IW b (D j) (V j)/IW b (D j) (U j))) +
      IW b (D j) (V j)*(1-2/(1+IW b (D j) (U j)/IW b (D j) (V j))))) ≤ 0 := by
  apply Finset.sum_nonpos
  intro j hj
  rw [p4Q2PZ37BJD_current]
  exact mul_nonpos_of_nonneg_of_nonpos (hc j hj) (neg_nonpos.mpr
    (div_nonneg (sq_nonneg _) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)))

theorem p4Q2PZ37BJD_tuned (b : ℕ → ℝ) (a F : ℕ → ℝ) (C E : ℝ)
    (ha : ∀ n, 0 < a n) (hc : 0 ≤ C)
    (near : ∀ᶠ n in atTop, ∀ s : ℝ, s = 1 ∨ s = -1 →
      ∃ (J : Finset ℕ) (D : ℕ → Finset IE) (U V : ℕ → Cfg) (c : ℕ → ℝ) (k N : ℕ) (r : ℝ),
        (∀ j ∈ J, 0 ≤ c j) ∧ (k:ℝ)*Real.log 4+Real.log (1/a n) ≤ N*r ∧
        s*F n ≤ (∑ j ∈ J, c j*(IW (b n) (D j) (U j)*(1-2/(1+IW (b n) (D j) (V j)/IW (b n) (D j) (U j))) +
          IW (b n) (D j) (V j)*(1-2/(1+IW (b n) (D j) (U j)/IW (b n) (D j) (V j))))) +
          C*((4:ℝ)^k*Real.exp (-(N*r))) + a n*E) :
    ∀ᶠ n in atTop, |F n| ≤ a n*(C+E) := by
  filter_upwards [near] with n h
  have aux (s : ℝ) (hs : s = 1 ∨ s = -1) : s*F n ≤ a n*(C+E) := by
    obtain ⟨J,D,U,V,c,k,N,r,d,cost,e⟩ := h s hs
    linarith only [e,p4Q2PZ37BJD_cancel (b n) J D U V c d,
      p4Q2PZ37BJB_budget k N r (a n) C E (ha n) hc cost]
  exact abs_le.mpr ⟨by linarith [aux (-1) (Or.inr rfl)],by linarith [aux 1 (Or.inl rfl)]⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_slice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_zone
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_preserve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_parallel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_unit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_recover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_actual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_shell
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_current
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJD_tuned
