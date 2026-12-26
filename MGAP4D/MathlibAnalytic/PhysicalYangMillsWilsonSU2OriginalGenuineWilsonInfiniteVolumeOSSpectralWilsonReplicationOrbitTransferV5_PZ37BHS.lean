import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralReflectionOrbitChordDissipationV5_PZ37BHR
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
local instance bhsProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BHS_replicate (L : ℕ) [NeZero L] (n : ℕ) (hl : L = 2*n) (k : Fin 4)
    (b : ℝ) (c : VO L × PlaneP → ℝ) :
    let P := ClosedQ L n k true
    let N := ClosedQ L n k false
    let p := fun e => P e ∧ N e
    let w := fun z => if InQ L P z then (if InQ L N z then c z/2 else c z) else 0
    let S := fun U => ∑ z, c z * WQ L U z
    let H := fun U => ∑ z, w z * WQ L U z
    let K := fun U => S U - H U
    let T := TurnO L k 0
    let Z := fun f : (EO L → G) → ℝ => ∫ U, Real.exp (-(b*f U)) ∂HPi (EO L)
    ∃ F G' : (Subtype p → G) → ℝ,
      Z S = (∫ u, F u*G' u ∂HPi (Subtype p)) ∧
      Z (fun x => H x+H (T x)) = (∫ u, F u*F u ∂HPi (Subtype p)) ∧
      Z (fun x => K (T x)+K x) = ∫ u, G' u*G' u ∂HPi (Subtype p) := by
  intro P N p w S H K T Z
  let q := fun e : {i // ¬p i} => P e.val
  let a := fun (u : Subtype p → G) (v : Subtype q → G) (e : EO L) =>
    if h : p e then u ⟨e,h⟩ else if t : P e then v ⟨⟨e,h⟩,t⟩ else 1
  let d := fun (u : Subtype p → G) (v : {i // ¬q i} → G) (e : EO L) =>
    if h : p e then u ⟨e,h⟩ else if t : P e then 1 else v ⟨⟨e,h⟩,t⟩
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
  have left (x : EO L → G) : H x = A (fun i => x i.val) (fun i => x i.val.val) := by
    unfold H A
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
    by_cases u : InQ L P z
    · rw [l u]
    · simp [w,u]
  have right (x : EO L → G) : K x = B (fun i => x i.val) (fun i => x i.val.val) := by
    unfold K
    rw [eq x,left x,add_sub_cancel_left]
  obtain ⟨E,hE,mp⟩ := p4Q2PZ37BHR_sides L n hl k
  let R := fun (x : {i // ¬q i} → G) (j : Subtype q) =>
    InvT (decide (j.val.val.2 = k)) (x (E j))
  let D := fun (x : Subtype q → G) (j : {i // ¬q i}) =>
    InvT (decide (j.val.val.2 = k)) (x (E.symm j))
  have md : MeasurePreserving D (HPi (Subtype q)) (HPi {i // ¬q i}) :=
    p4Q2PZ37BHR_haar E.symm _
  have tr (x : EO L → G) (e : EO L) :
      T x e = InvT (decide (e.2 = k)) (x (EdgeR L k e)) := by
    by_cases h : e.2 = k <;> simp [T,h]
  have fix (x : EO L → G) : (fun i : Subtype p => T x i.val) = fun i => x i.val := by
    funext i
    rw [tr,(p4Q2PZ37BHR_mirror L n hl k).2.2 _ i.property]
    have u := ((p4Q2PZ37BHQ_seam L n k i.val).mp i.property).1
    simp [u]
  have ht (x : EO L → G) : (fun i : Subtype q => T x i.val.val) =
      R (fun i => x i.val.val) := by
    funext i
    unfold R
    rw [tr,← hE i]
  have kt (x : EO L → G) : (fun i : {i // ¬q i} => T x i.val.val) =
      D (fun i => x i.val.val) := by
    funext i
    have e := hE (E.symm i)
    rw [E.apply_symm_apply] at e
    have j := congrArg (EdgeR L k) e
    rw [(p4Q2PZ37BHR_mirror L n hl k).1 _] at j
    unfold D
    rw [tr,j]
  have pre {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
      (f : X → Y → ℝ) (g : W → Y) (hf : Continuous (Function.uncurry f)) (hg : Continuous g) :
      Continuous (Function.uncurry (fun u v => f u (g v))) := by
    exact hf.comp (show Continuous (fun z : X × W => (z.1,g z.2)) from
      continuous_fst.prodMk (hg.comp continuous_snd))
  have sectionC {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (f : X → Y → ℝ) (hf : Continuous (Function.uncurry f)) (u : X) :
      Continuous (f u) := by
    exact hf.comp (show Continuous (fun v : Y => (u,v)) from continuous_const.prodMk continuous_id)
  have finish (A : (Subtype p → G) → (Subtype q → G) → ℝ)
      (B : (Subtype p → G) → ({i // ¬q i} → G) → ℝ)
      (hA : Continuous (Function.uncurry A)) (hB : Continuous (Function.uncurry B))
      (eq : ∀ x, S x = A (fun i => x i.val) (fun i => x i.val.val) +
        B (fun i => x i.val) (fun i => x i.val.val))
      (left : ∀ x, H x = A (fun i => x i.val) (fun i => x i.val.val))
      (right : ∀ x, K x = B (fun i => x i.val) (fun i => x i.val.val)) :
    ∃ F G' : (Subtype p → G) → ℝ,
      Z S = (∫ u, F u*G' u ∂HPi (Subtype p)) ∧
      Z (fun x => H x+H (T x)) = (∫ u, F u*F u ∂HPi (Subtype p)) ∧
      Z (fun x => K (T x)+K x) = ∫ u, G' u*G' u ∂HPi (Subtype p) := by
    let F := fun u => ∫ v, Real.exp (-(b*A u v)) ∂HPi (Subtype q)
    let J := fun u => ∫ v, Real.exp (-(b*B u v)) ∂HPi {i // ¬q i}
    refine ⟨F,J,p4Q2PZ37BHP_fiber p q b S A B hA hB eq,?_,?_⟩
    · have cr : Continuous R := by
        apply continuous_pi
        intro i
        unfold R
        by_cases z : i.val.val.2 = k <;> simp [z] <;> fun_prop
      have hmR := pre A R hA cr
      refine (p4Q2PZ37BHP_fiber p q b (fun x => H x+H (T x)) A (fun u v => A u (R v)) hA
        hmR ?_).trans ?_
      · intro x
        exact congrArg₂ (fun a b : ℝ => a+b) (left x)
          ((left (T x)).trans (congrArg₂ A (fix x) (ht x)))
      · apply integral_congr_ae
        filter_upwards with u
        have ca' := sectionC A hA u
        have m : MeasurePreserving R (HPi {i // ¬q i}) (HPi (Subtype q)) := mp
        have cm : Continuous (fun v => Real.exp (-(b*A u v))) := (continuous_const.mul ca').neg.rexp
        have t := integral_map_of_stronglyMeasurable (μ := HPi {i // ¬q i}) m.measurable cm.stronglyMeasurable
        rw [m.map_eq] at t
        exact congrArg (fun y => F u*y) t.symm
    · have cd' : Continuous D := by
        apply continuous_pi
        intro i
        unfold D
        by_cases z : i.val.val.2 = k <;> simp [z] <;> fun_prop
      have hmD := pre B D hB cd'
      refine (p4Q2PZ37BHP_fiber p q b (fun x => K (T x)+K x) (fun u v => B u (D v)) B
        hmD hB ?_).trans ?_
      · intro x
        exact congrArg₂ (fun a b : ℝ => a+b)
          ((right (T x)).trans (congrArg₂ B (fix x) (kt x))) (right x)
      · apply integral_congr_ae
        filter_upwards with u
        have cb' := sectionC B hB u
        have cm : Continuous (fun v => Real.exp (-(b*B u v))) := (continuous_const.mul cb').neg.rexp
        have t := integral_map_of_stronglyMeasurable (μ := HPi (Subtype q)) md.measurable cm.stronglyMeasurable
        rw [md.map_eq] at t
        exact congrArg (fun y => y*J u) t.symm
  exact finish A B hA hB eq left right

theorem p4Q2PZ37BHS_max {α : Type} [Fintype α] [DecidableEq α]
    (boxes : Finset (Finset α)) (s : Finset α) (ne : s.Nonempty)
    (single : ∀ x, ({x} : Finset α) ∈ boxes) (small : s.card < Fintype.card α) :
    ∃ B ∈ boxes, B ⊆ s ∧ B.Nonempty ∧ B ≠ Finset.univ ∧
      (∀ C ∈ boxes, C ⊆ s → C.card ≤ B.card) ∧
      ∀ (t C : Finset α), C ∈ boxes → C ⊆ t → B.card < C.card →
        B.card < (boxes.filter (fun b => b ⊆ t)).sup Finset.card := by
  obtain ⟨x,hx⟩ := ne
  have hx' : ({x} : Finset α) ∈ boxes.filter (fun b => b ⊆ s) :=
    Finset.mem_filter.mpr ⟨single x,Finset.singleton_subset_iff.mpr hx⟩
  obtain ⟨B,hB,h⟩ := Finset.exists_max_image _ Finset.card ⟨_,hx'⟩
  obtain ⟨u,v⟩ := Finset.mem_filter.mp hB
  refine ⟨B,u,v,Finset.card_pos.mp ?_,?_,?_,?_⟩
  · simpa using h _ hx'
  · intro e
    have a := Finset.card_le_card v
    rw [e,Finset.card_univ] at a
    exact small.not_ge a
  · exact fun C a b => h C (Finset.mem_filter.mpr ⟨a,b⟩)
  · exact fun t C a b e => lt_of_lt_of_le e (Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨a,b⟩))

theorem p4Q2PZ37BHS_double (r : Fin 4 → ℕ) (m : ℕ) (h : ∀ i, r i ≤ m)
    (small : (∏ i, (2:ℕ)^r i) < (2^m)^4) :
    ∃ i, 2*2^r i ≤ 2^m := by
  have a : ∃ i, r i < m := by
    by_contra! e
    have z : r = fun _ => m := funext fun i => le_antisymm (h i) (e i)
    simp [z] at small
  obtain ⟨i,hi⟩ := a
  refine ⟨i,?_⟩
  rw [mul_comm,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) hi

theorem p4Q2PZ37BHS_rim (L : ℕ) [NeZero L] :
    let inside := fun x : ℤ => 0 ≤ x ∧ x < L
    let bulk := fun z : ℤ × ℤ => 0 ≤ z.1 ∧ z.1 < (L:ℤ)-1 ∧ 0 ≤ z.2 ∧ z.2 < (L:ℤ)-1
    let per := fun z : ℤ × ℤ => inside z.1 ∧ inside z.2
    let inc := fun z : ℤ × ℤ => per z ∨ per (z.1+1,z.2) ∨ per (z.1,z.2+1)
    Nonempty ((Fin L ⊕ Fin (L-1)) ≃ {z // per z ∧ ¬bulk z}) ∧
      Nonempty (((Fin L ⊕ Fin (L-1)) ⊕ (Fin L ⊕ Fin L)) ≃ {z // inc z ∧ ¬bulk z}) := by
  intro inside bulk per inc
  have h := NeZero.pos L
  obtain ⟨⟨a⟩,⟨b⟩⟩ := p4Q2PZ37BHQ_rim L
  refine ⟨⟨a.trans (Equiv.subtypeEquivRight ?_)⟩,⟨b.trans (Equiv.subtypeEquivRight ?_)⟩⟩
  · rintro ⟨i,j⟩
    simp only [per,inside,bulk]
    omega
  · rintro ⟨i,j⟩
    simp only [inc,per,inside,bulk]
    omega

theorem p4Q2PZ37BHS_interior (D : Finset IE) (x : ↥D → G) (A B : Cfg) (p : IP)
    (h : ∀ j, IR p j ∈ D) :
    WE p (Patch D A x) = WE p (Patch D B x) := by
  have e := p4Q2PZ37BHR_patch D x A B p h
  simp only [p4Q2PZ37AYE_holonomy,e]

theorem p4Q2PZ37BHS_stars (J : Finset ℕ) (τ : ℕ → Cfg → Cfg)
    (d : ℕ → Finset IP) (sep : Set.PairwiseDisjoint (↑J : Set ℕ) d)
    (six : ∀ j ∈ J, (d j).card = 6)
    (ev : ∀ j ∈ J, ∀ U, SumL (τ j U) = SumY (d j) U)
    (b : ℝ) (U : Cfg) :
    (J.biUnion d).card = 6*J.card ∧
    (∏ j ∈ J, Real.exp (b/2*SumL (τ j U))) = Real.exp (b/2*SumY (J.biUnion d) U) := by
  constructor
  · rw [Finset.card_biUnion sep,Finset.sum_congr rfl six,Finset.sum_const,smul_eq_mul,mul_comm]
  · change _ = Real.exp (b/2*(∑ p ∈ J.biUnion d, WE p U))
    rw [Finset.sum_biUnion sep,Finset.mul_sum,Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i hi
    rw [ev i hi]

theorem p4Q2PZ37BHS_local (D : Finset IE) (A : Cfg) (b : ℝ) (Z : (↥D → G) → ℝ)
    (s : Finset IP) (inside : ∀ p ∈ s, ∀ j, IR p j ∈ D)
    (pos : 0 < ∫ x, Real.exp (-b*Z x) ∂HaarU D)
    (pos' : 0 < ∫ x, Real.exp (-b*(Z x-SumY s (Patch D A x)/2)) ∂HaarU D) :
    let R := fun x => Real.exp (b/2*SumY s (Patch D A x))
    (∀ B x, Real.exp (b/2*SumY s (Patch D B x)) = R x) ∧
    (∫ x, R x*Real.exp (-b*Z x) ∂HaarU D)/(∫ x, Real.exp (-b*Z x) ∂HaarU D) =
      Real.exp (Real.log (∫ x, Real.exp (-b*(Z x-SumY s (Patch D A x)/2)) ∂HaarU D) -
        Real.log (∫ x, Real.exp (-b*Z x) ∂HaarU D)) := by
  intro R
  constructor
  · intro B x
    have e : SumY s (Patch D B x) = SumY s (Patch D A x) :=
      Finset.sum_congr rfl fun p hp => p4Q2PZ37BHS_interior D x B A p (inside p hp)
    rw [e]
  · rw [Real.exp_sub,Real.exp_log pos,Real.exp_log pos']
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    unfold R
    rw [← Real.exp_add]
    congr 1
    ring

theorem p4Q2PZ37BHS_real (i k : Ix) (ne : i ≠ k) :
    ∃ F : Cfg → Cfg, GoodV (DomV i k) F ∧ Function.Involutive F ∧
      (∀ U a, F U (Arm a) = SwapV i k U (Arm a)) ∧
      (∀ U e, e ∉ FullT → F U e = U e) ∧ ∀ U, DD i k (F U) = -DD i k U := by
  obtain ⟨F,_,_,hf,ev,_⟩ := p4Q2PZ37BGV_chain i k ne (PairsU i k) (Finset.Subset.refl _)
  have arm (U : Cfg) (a : IdxU) : F U (Arm a) = SwapV i k U (Arm a) := by
    rw [ev]
    have cov := (p4Q2PZ37BGU_pairs i k ne).2.2.2.2.1 a
    by_cases h : MateU i k a = a
    · rw [if_neg (fun z => (Finset.mem_filter.mp (cov.mpr z)).2 h)]
      exact ((p4Q2PZ37BGU_signed i k ne a U).2 h).symm
    rw [if_pos (cov.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
  refine ⟨F,hf,?_,arm,?_,?_⟩
  · intro U
    funext e
    by_cases h : e ∈ DomV i k
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      have h1 := congrArg Prod.fst (p4Q2PZ37BGU_signed i k ne a (F U)).1
      have h2 := congrArg Prod.snd (p4Q2PZ37BGU_signed i k ne a U).1
      let c := MarkU i k (Arm a).2
      change SwapV i k (F U) (Arm a) = InvT c (F U (Arm (MateU i k a))) at h1
      change SwapV i k U (Arm (MateU i k a)) = InvT c (U (Arm a)) at h2
      rw [arm,h1,arm,h2]
      by_cases z : c = true <;> simp [z]
    rw [p4Q2PZ37BHE_out _ F hf (F U) e h,p4Q2PZ37BHE_out _ F hf U e h]
  · intro U e he
    apply p4Q2PZ37BHE_out _ F hf U e
    intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact he (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have eq (f : Obs) (loc : Local FullT f) (U : Cfg) : f (F U) = f (SwapV i k U) := by
    apply loc
    intro l hl
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
    exact arm U a
  intro U
  have side (l : Ix) : SideE Fan Slot i k l (F U) = SideE Fan Slot i k l (SwapV i k U) :=
    eq ⟨SideE Fan Slot i k l,p4Q2PZ37BGN_side Fan Slot i k l⟩
      (p4Q2PZ37BGP_local (Equiv.refl IE) i k l).2.2 U
  change DeltaE (Six (F U) Fan Slot) i k = -DeltaE (Six U Fan Slot) i k
  rw [← p4Q2PZ37BGW_anti i k U,p4Q2PZ37BGN_split Fan Slot i k (F U),
    p4Q2PZ37BGN_split Fan Slot i k (SwapV i k U),side,side]


local notation "GRS" => (Bool × Ix)
local notation "RotS" => (fun (g : GRS) (i : Ix) =>
  ((Prod.fst (Prod.snd g) + ite (Prod.fst g = true) (-(Prod.fst i)) (Prod.fst i),
    Bool.xor (Prod.snd (Prod.snd g)) (Prod.snd i)) : Ix))
local notation "CompS" => (fun (g h : GRS) =>
  ((Bool.xor (Prod.fst g) (Prod.fst h),RotS g (Prod.snd h)) : GRS))
local notation "GenS" => (fun (i j : Ix) =>
  ((decide (Prod.fst i ≠ Prod.fst j),
    ite (Prod.fst i = Prod.fst j) (0 : Fin 3) (Prod.fst i + Prod.fst j),OppU i j) : GRS))

theorem p4Q2PZ37BHS_action :
    Fintype.card GRS = 12 ∧
    (∀ g h : GRS, ∀ i : Ix, RotS (CompS g h) i = RotS g (RotS h i)) ∧
    Function.Injective RotS ∧
    (∀ i j : Ix, ∀ a : IdxU, MateU i j a = (RotS (GenS i j) a.1,a.2)) := by
  have card : Fintype.card GRS = 12 := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  refine ⟨card,?_,?_,?_⟩
  · decide +kernel
  · intro g h e
    have sep : ∀ u v : GRS, RotS u (0,false) = RotS v (0,false) →
        RotS u (1,false) = RotS v (1,false) → u = v := by decide +kernel
    exact sep g h (congrFun e _) (congrFun e _)
  · have eq : ∀ i j l : Ix, FlipIx (Equiv.swap i.1 j.1) (OppU i j) l =
        RotS (GenS i j) l := by decide +kernel
    intro i j a
    exact Prod.ext (eq i j a.1) rfl

theorem p4Q2PZ37BHS_group :
    (∀ a b c : GRS, CompS (CompS a b) c = CompS a (CompS b c)) ∧
    (∀ a : GRS, CompS (false,0,false) a = a ∧ CompS a (false,0,false) = a) ∧
    (∀ a : GRS, ∃ b : GRS, CompS a b = (false,0,false) ∧ CompS b a = (false,0,false)) ∧
    (∀ a : GRS, ∃ t : Bool, ∃ i j : Ix, a = CompS (GenS (0,false) (if t then (1,false) else (0,false))) (GenS i j)) := by
  obtain ⟨_,act,inj,_⟩ := p4Q2PZ37BHS_action
  refine ⟨?_,by decide +kernel,by decide +kernel,?_⟩
  · intro a b c
    apply inj
    funext i
    rw [act,act,act,act]
  · decide +kernel

local notation "PairsS" => (Finset.filter (fun p : Ix × Ix => Prod.fst p ≠ Prod.snd p) Finset.univ)
local notation "StepS" => (fun (p : Ix × Ix) (g : GRS) => CompS (GenS (Prod.fst p) (Prod.snd p)) g)
local notation "FlipS" => (fun (i : Ix) => ((Prod.fst i,Bool.not (Prod.snd i)) : Ix))

theorem p4Q2PZ37BHS_row (g : GRS) (f : GRS → ℝ) :
    (∑ p ∈ PairsS, f (StepS p g)) =
      4*(∑ i : Ix, f (!g.1,i)) + 6*f (g.1,FlipS g.2) := by
  have count : ∀ a b : GRS, ((PairsS).filter (fun p => StepS p a = b)).card =
      (if b.1 = (!a.1) then 4 else 0) + (if b = (a.1,FlipS a.2) then 6 else 0) := by
    decide +kernel
  have each (b : GRS) :
      (∑ p ∈ PairsS, if StepS p g = b then f b else 0) =
      (if b.1 = (!g.1) then 4*f b else 0) + (if b = (g.1,FlipS g.2) then 6*f b else 0) := by
    rw [← Finset.sum_filter,Finset.sum_const,count,nsmul_eq_mul]
    split_ifs <;> norm_num
    ring
  calc
    _ = ∑ p ∈ PairsS, ∑ b : GRS, if StepS p g = b then f b else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [each]
      rw [Finset.sum_add_distrib]
      rw [show (∑ b : GRS, if b = (g.1,FlipS g.2) then 6*f b else 0) = 6*f (g.1,FlipS g.2) by simp]
      congr 1
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      cases g with
      | mk a i => cases a <;> simp [Finset.mul_sum]

theorem p4Q2PZ37BHS_form (f : GRS → ℝ) :
    (∑ g : GRS, ∑ p ∈ PairsS, (f g-f (StepS p g))^2)/120 =
      LossR (fun i => f (false,i)) (fun i => f (true,i)) := by
  have e (g : GRS) := p4Q2PZ37BHS_row g (fun h => (f g-f h)^2)
  have s (a : Bool) :
      (∑ i : Ix, (f (a,i)-f (a,FlipS i))^2) =
      2*∑ j : Fin 3, (f (a,j,true)-f (a,j,false))^2 := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_bool]
    simp only [Bool.not_true,Bool.not_false]
    ring
  have t : (∑ i : Ix, ∑ j : Ix, (f (true,i)-f (false,j))^2) =
      ∑ i : Ix, ∑ j : Ix, (f (false,i)-f (true,j))^2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [e,Bool.not_true,Bool.not_false,Finset.sum_add_distrib,← Finset.mul_sum,s,t]
  ring

theorem p4Q2PZ37BHS_gap (f : GRS → ℝ) (m : (∑ g, f g) = 0) :
    2/5 * (∑ g, f g ^ 2) ≤ (∑ g, ∑ p ∈ PairsS, (f g-f (StepS p g))^2)/120 := by
  rw [p4Q2PZ37BHS_form,Fintype.sum_prod_type,Fintype.sum_bool,add_comm (∑ i : Ix, f (true,i)^2)]
  rw [Fintype.sum_prod_type,Fintype.sum_bool,add_comm] at m
  exact (p4Q2PZ37BHR_gap (fun i => f (false,i)) (fun i => f (true,i)) m).2

theorem p4Q2PZ37BHS_corner (a b u v H : G) :
    |chi ((u*a)*H*(v*b)⁻¹)-chi (a*H*b⁻¹)| ≤ Chord v u := by
  let y := a*H*b⁻¹
  have e : chi ((u*a)*H*(v*b)⁻¹) = chi (y*(v⁻¹*u)) := by
    rw [show (u*a)*H*(v*b)⁻¹ = u*(y*v⁻¹) by unfold y; group]
    simpa only [mul_assoc,mul_inv_cancel,mul_one] using (p4Q2PZ37BCO_character (y*(v⁻¹*u)) u).2
  rw [e]
  have c := p4Q2PZ37BGL_chord (v⁻¹*u) 1 y
  have d := p4Q2PZ37BGL_shared (v⁻¹*u) 1 v 1
  have d' : Chord u v = Chord (v⁻¹*u) 1 := by
    simpa only [mul_one,mul_inv_cancel_left] using d
  have s : Chord u v = Chord v u := by
    change Real.sqrt (2 - 2*chi (u⁻¹*v)) = Real.sqrt (2 - 2*chi (v⁻¹*u))
    rw [← p4Q2PZ37BGH_inv (u⁻¹*v),mul_inv_rev,inv_inv]
  rw [mul_one] at c
  exact c.trans_eq (d'.symm.trans s)

theorem p4Q2PZ37BHS_improve (q : Fin 7 → G) (s : Finset (Fin 7 × Fin 7)) (hs : s.card = 36) :
    (∑ p ∈ s, Chord (q p.1) (q p.2)) ≤ 98005/1650 := by
  let d := fun p : Fin 7 × Fin 7 => Chord (q p.1) (q p.2)
  have h : (∑ p ∈ s, d p ^ 2) ≤ 98 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg (d i))).trans (p4Q2PZ37BHR_cloud q)
  have u : (∑ p ∈ s, 1320*d p) ≤ ∑ p ∈ s, (400*d p^2+1089) :=
    Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (20*d p-33)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,hs] at u
  norm_num at u
  change (∑ p ∈ s, d p) ≤ _
  linarith

theorem p4Q2PZ37BHS_external (s : Finset (Fin 7 × Fin 7)) (hs : s.card = 36)
    (q : Bool → Fin 7 → G) (f : Bool → Fin 7 × Fin 7 → ℝ)
    (h : ∀ i p, p ∈ s → |f i p| ≤ Chord (q i p.1) (q i p.2))
    (g : Fin 30 → ℝ) (hg : ∀ i, |g i| ≤ 2) :
    |(∑ i, g i) + (∑ i : Bool, ∑ p ∈ s, f i p)/2| ≤ 39401/330 := by
  have a : |∑ i, g i| ≤ 60 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hg i)).trans (by norm_num)
  have t (i : Bool) : |∑ p ∈ s, f i p| ≤ 98005/1650 :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (h i)).trans (p4Q2PZ37BHS_improve (q i) s hs))
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num),Fintype.sum_bool]
  linarith [abs_add_le (∑ p ∈ s, f true p) (∑ p ∈ s, f false p),t true,t false]

theorem p4Q2PZ37BHS_reweight (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T)
    (w : Cfg → ℝ) (mw : Measurable w) (rel : ∀ U, w (T U)*RatioX β D T U = w U)
    (f : Cfg → ℝ) (mf : Measurable f) :
    (∫ U, f (T U)*w U ∂μ) = ∫ U, f U*w U ∂μ := by
  refine Eq.trans ?_ (p4Q2PZ37BHE_change β μ hi D T ht inv (fun U => f U*w U) (mf.mul mw))
  apply integral_congr_ae
  filter_upwards with U
  rw [mul_assoc,rel]

theorem p4Q2PZ37BHS_dlr (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T)
    (f : Cfg → ℝ) (mf : Measurable f) (hf : MemLp f 2 μ)
    (c : ℝ) (hc : 0 ≤ c) (bound : ∀ U, c ≤ RatioX β D T U) :
    let p := PE (RatioX β D T) T f
    c * Mom μ (fun U => f U-f (T U)) ≤ (2*(1+c)) * Mom μ (fun U => f U-p U) := by
  intro p
  obtain ⟨mp,hp,same,_⟩ := p4Q2PZ37BHE_invariant β μ hi D T ht inv f mf hf
  let z := fun U => (f U-p U)^2
  have iz : Integrable z μ := (hf.sub hp).integrable_sq
  have a := p4Q2PZ37BHE_L2 β μ hi D T ht inv f mf hf
  have y : Integrable (fun U => z (T U)) μ :=
    (a.sub (p4Q2PZ37BHE_L2 β μ hi D T ht inv p mp hp)).integrable_sq
  have e := p4Q2PZ37BHE_change β μ hi D T ht inv z ((mf.sub mp).pow_const 2)
  obtain ⟨cr,_⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn cr.continuousOn
  have iz' : Integrable (fun U => z (T U)*RatioX β D T U) μ := by
    have flip (U : Cfg) : z (T U)*RatioX β D T U = RatioX β D T U*z (T U) := mul_comm _ _
    simp_rw [flip]
    exact y.bdd_mul cr.aestronglyMeasurable (Filter.Eventually.of_forall fun U => hC U (Set.mem_univ _))
  have t : (∫ U, c*(f U-f (T U))^2 ∂μ) ≤
      ∫ U, (1+c)*(z U+z (T U)*RatioX β D T U) ∂μ := by
    refine integral_mono ((hf.sub a).integrable_sq.const_mul _) ((iz.add iz').const_mul _) ?_
    intro U
    change c*(f U-f (T U))^2 ≤ (1+c)*(z U+z (T U)*RatioX β D T U)
    have cp : p (T U) = p U := same U
    have v := mul_le_mul_of_nonneg_left (bound U) (sq_nonneg (f (T U)-p U))
    unfold z
    rw [cp]
    nlinarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ 1+c by positivity),
      sq_nonneg ((f U-p U)+c*(f (T U)-p U))]
  rw [integral_const_mul,integral_const_mul,integral_add iz iz',e] at t
  change c*(∫ U, (f U-f (T U))^2 ∂μ) ≤ 2*(1+c)*(∫ U, z U ∂μ)
  linarith

theorem p4Q2PZ37BHS_swapBound (q : Fin 7 → G) (s : Finset (Fin 7 × Fin 7))
    (hs : s.card = 32) :
    (∑ p ∈ s, Chord (q p.1) (q p.2)) ≤ 56 := by
  let d := fun p : Fin 7 × Fin 7 => Chord (q p.1) (q p.2)
  have h : (∑ p ∈ s, d p ^ 2) ≤ 98 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun i _ _ => sq_nonneg (d i))).trans (p4Q2PZ37BHR_cloud q)
  have u : (∑ p ∈ s, 56*d p) ≤ ∑ p ∈ s, (16*d p^2+49) :=
    Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (4*d p-7)]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,hs] at u
  norm_num at u
  change (∑ p ∈ s, d p) ≤ _
  linarith

theorem p4Q2PZ37BHS_balance (u v : Ix → ℝ) (e : Ix ≃ Ix) (b : ℝ)
    (a : ∀ i, u i ≤ Real.exp (96*|b|)*v (e i))
    (d : ∀ i, v (e i) ≤ Real.exp (96*|b|)*u i) :
    (∑ i, u i) ≤ Real.exp (96*|b|)*(∑ i, v i) ∧
    (∑ i, v i) ≤ Real.exp (96*|b|)*(∑ i, u i) := by
  have z := Equiv.sum_comp e v
  constructor
  · rw [← z,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => a i
  · rw [← z,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => d i

theorem p4Q2PZ37BHS_bipartite (u v x y : Ix → ℝ) (E : ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (he : 0 ≤ E)
    (a : (∑ i, u i) ≤ E*(∑ i, v i)) (d : (∑ i, v i) ≤ E*(∑ i, u i))
    (center : (∑ i, u i*x i)+(∑ j, v j*y j) = 0) :
    (2/15)/(1+E)*((∑ i, u i*x i^2)+(∑ j, v j*y j^2)) ≤
      2/15*∑ i, ∑ j, u i*v j/(u i+v j)*(x i-y j)^2 := by
  let A := ∑ i, u i
  let B := ∑ j, v j
  let X := ∑ i, u i*x i
  let Y := ∑ j, v j*y j
  let P := ∑ i, u i*x i^2
  let Q := ∑ j, v j*y j^2
  let R := ∑ i, ∑ j, u i*v j/(u i+v j)*(x i-y j)^2
  have hp : 0 ≤ P := Finset.sum_nonneg fun i _ => mul_nonneg (hu i).le (sq_nonneg _)
  have hq : 0 ≤ Q := Finset.sum_nonneg fun i _ => mul_nonneg (hv i).le (sq_nonneg _)
  have ma (i) : u i ≤ A := Finset.single_le_sum (f := u) (fun j _ => (hu j).le) (Finset.mem_univ i)
  have mb (i) : v i ≤ B := Finset.single_le_sum (f := v) (fun j _ => (hv j).le) (Finset.mem_univ i)
  have hab : 0 < A+B := add_pos ((hu (0,true)).trans_le (ma _)) ((hv (0,true)).trans_le (mb _))
  have c : B*P+A*Q-2*X*Y ≤ (A+B)*R := by
    have iden (i j : Ix) :
        u i*x i^2*v j + u i*(v j*y j^2) - 2*(u i*x i)*(v j*y j) =
          u i*v j*(x i-y j)^2 := by ring
    calc
      _ = ∑ i, ∑ j, (u i*x i^2*v j + u i*(v j*y j^2) - 2*(u i*x i)*(v j*y j)) := by
        simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
        unfold A B P Q X Y
        ring
      _ ≤ _ := by
        unfold R
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        rw [iden,← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← mul_div_assoc]
        apply (le_div_iff₀ (add_pos (hu i) (hv j))).mpr
        rw [mul_comm (A+B)]
        exact mul_le_mul_of_nonneg_left (add_le_add (ma i) (mb j)) (mul_pos (hu i) (hv j)).le
  have hxy : X + Y = 0 := center
  have hc : B*P+A*Q ≤ (A+B)*R := by nlinarith only [c,sq_nonneg X,congrArg (fun z => X*z) hxy]
  have z : P+Q ≤ (1+E)*R := by
    apply le_of_mul_le_mul_left _ hab
    change A ≤ E*B at a
    change B ≤ E*A at d
    nlinarith only [mul_le_mul_of_nonneg_right a hp,mul_le_mul_of_nonneg_right d hq,
      mul_le_mul_of_nonneg_left hc (show 0 ≤ 1+E by positivity)]
  change (2/15)/(1+E)*(P+Q) ≤ 2/15*R
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 1+E)).mpr
  linarith

theorem p4Q2PZ37BHS_scale (m a b : ℝ) :
    12*m*a ≤ (2/15)/(1+Real.exp (96*|b|)) ↔
    90*m*a*(1+Real.exp (96*|b|)) ≤ 1 := by
  rw [le_div_iff₀ (by positivity : 0 < 1+Real.exp (96*|b|))]
  constructor <;> intro h <;> linarith

theorem p4Q2PZ37BHS_incidence :
    (FullT).card = 18 ∧ (Inc FullT).card = 72 ∧ Inc {RootE} ⊆ Inc FullT ∧
    (Inc {RootE}).card = 6 ∧ (Inc FullT \ Inc {RootE}).card = 66 := by
  obtain ⟨eq,h1,h2,_⟩ := p4Q2PZ37BGU_support (0,false) (0,true) (by decide)
    (fun _ => 1) (fun _ => 1) 0
  simp only [Bool.false_eq_true,if_false] at eq h1 h2
  rw [eq] at h1 h2
  have sub : Inc {RootE} ⊆ Inc FullT := by
    rw [← p4Q2PZ37BGO_chart.2.1]
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    refine (p4Q2PZ37AYE_incident_mem _ _).mpr
      ⟨Arm (i,2),Finset.mem_image_of_mem _ (Finset.mem_univ _),3,?_⟩
    rcases i with ⟨d,b⟩
    cases b <;> rfl
  have hc : (Inc {RootE}).card = 6 := by
    rw [← p4Q2PZ37BGO_chart.2.1,Finset.card_image_of_injective _ p4Q2PZ37BGO_chart.1]
    norm_num [Fintype.card_prod]
  exact ⟨h1,h2,sub,hc,by rw [Finset.card_sdiff_of_subset sub,h2,hc]⟩

theorem p4Q2PZ37BHS_center (i k : Ix) (ne : i ≠ k) :
    ∃ F : Cfg → Cfg, GoodV (DomV i k) F ∧ Function.Involutive F ∧
      (∀ U, DD i k (F U) = -DD i k U) ∧
      ∀ U, Act (Inc {RootE}) (F U) = Act (Inc {RootE}) U := by
  obtain ⟨F,hf,inv,arm,out,anti⟩ := p4Q2PZ37BHS_real i k ne
  obtain ⟨ρ,hr,_,_,tr⟩ := p4Q2PZ37BGV_symmetry i k
  let e : Ix ≃ Ix := ⟨ρ,ρ,hr,hr⟩
  have no : RootE ∉ FullT := by
    intro h
    obtain ⟨⟨⟨d,b⟩,j⟩,_,z⟩ := Finset.mem_image.mp h
    have a := congrArg Prod.snd z
    have c := congrArg (fun l : IE => l.1 d.succ) z
    cases b <;> fin_cases j <;> first | exact (Fin.succ_ne_zero d a) | simp [integerHypercubicUnit] at c
  have same (U : Cfg) (l : Ix) : Six (F U) Fan Slot l = Six U Fan Slot (e l) := by
    change _ = Six U Fan Slot (ρ l)
    rw [← tr]
    rcases l with ⟨d,b⟩
    have a := arm U ((d,b),0)
    have b' := arm U ((d,b),1)
    have c := arm U ((d,b),2)
    cases b
    · rw [(p4Q2PZ37BGO_words (F U) d).1,(p4Q2PZ37BGO_words (SwapV i k U) d).1]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) a (congrArg Inv.inv b')) (congrArg Inv.inv c)
    · rw [(p4Q2PZ37BGO_words (F U) d).2,(p4Q2PZ37BGO_words (SwapV i k U) d).2]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg Inv.inv a) (congrArg Inv.inv b')) c
  have form (U : Cfg) : Act (Inc {RootE}) U = 6 - ∑ l, chi (U RootE*Six U Fan Slot l) := by
    have t := p4Q2PZ37BGL_action RootE Fan Slot p4Q2PZ37BGO_chart U (U RootE)
    have u : Put U RootE (U RootE) = U := by
      funext j
      by_cases h : j = RootE <;> simp [h]
    rwa [u] at t
  refine ⟨F,hf,inv,anti,?_⟩
  intro U
  rw [form,form U,out U _ no]
  simp_rw [same]
  exact congrArg (fun x : ℝ => 6-x) (Equiv.sum_comp e (fun l => chi (U RootE*Six U Fan Slot l)))

theorem p4Q2PZ37BHS_orbit (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (D E : GRS → Finset IE) (T V : GRS → Cfg → Cfg)
    (ht : ∀ i, GoodV (D i) (T i) ∧ Function.Involutive (T i))
    (hv : ∀ i, GoodV (E i) (V i) ∧ Function.Involutive (V i))
    (f : Cfg → ℝ) (cf : Continuous f) :
    (∫ U, ∑ i, f (V i (T i U))*RatioX β (E i) (V i) (T i U)*RatioX β (D i) (T i) U ∂μ)
      = 12*(∫ U, f U ∂μ) := by
  let h := fun i U => f (V i U)*RatioX β (E i) (V i) U
  have ch (i) : Continuous (h i) := (cf.comp (hv i).1.1).mul
    (p4Q2PZ37BGX_ratio β (E i) (V i) (hv i).1.1).1
  rw [integral_finset_sum]
  · calc
      _ = ∑ _i : GRS, (∫ U, f U ∂μ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (p4Q2PZ37BHE_change β μ hi _ _ (ht i).1 (ht i).2 (h i) (ch i).measurable).trans
          (p4Q2PZ37BHE_change β μ hi _ _ (hv i).1 (hv i).2 f cf.measurable)
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,p4Q2PZ37BHS_action.1,nsmul_eq_mul]
        norm_num
  · intro i _
    exact p4Q2PZ37BHD_int μ _ (((ch i).comp (ht i).1.1).mul
      (p4Q2PZ37BGX_ratio β (D i) (T i) (ht i).1.1).1)

theorem p4Q2PZ37BHS_transfer (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (D E : GRS → Finset IE) (T V : GRS → Cfg → Cfg)
    (ht : ∀ i, GoodV (D i) (T i) ∧ Function.Involutive (T i))
    (hv : ∀ i, GoodV (E i) (V i) ∧ Function.Involutive (V i))
    (f loss : Cfg → ℝ) (cf : Continuous f) (cl : Continuous loss)
    (localBound : ∀ U, 0 ≤ ∑ i,
      (loss (V i (T i U)) - (2/15)/(1+Real.exp (96*|β|))*f (V i (T i U))^2) *
        RatioX β (E i) (V i) (T i U)*RatioX β (D i) (T i) U) :
    (2/15)/(1+Real.exp (96*|β|))*Mom μ f ≤ ∫ U, loss U ∂μ := by
  let c := (2/15)/(1+Real.exp (96*|β|))
  have e := p4Q2PZ37BHS_orbit β μ hi D E T V ht hv (fun U => loss U-c*f U^2)
    (cl.sub (continuous_const.mul (cf.pow 2)))
  have a : 0 ≤ 12*(∫ U, loss U-c*f U^2 ∂μ) := by
    rw [← e]
    exact integral_nonneg localBound
  rw [integral_sub (p4Q2PZ37BHD_int μ loss cl)
    ((p4Q2PZ37BHD_int μ _ (cf.pow 2)).const_mul c),integral_const_mul] at a
  change c*(∫ U, f U^2 ∂μ) ≤ _
  linarith


end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_replicate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_max
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_double
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_rim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_interior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_stars
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_real
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_group
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_form
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_corner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_improve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_external
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_reweight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_dlr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_swapBound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_bipartite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_incidence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BHS_transfer
