import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralPeriodicDLRUniformDissipationV1_PZ37BID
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
local instance bieProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BIE_real (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T) :
    ∃ P : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ,
      (∀ f, ⇑(P f) =ᵐ[μ] ProjE b D T (⇑f)) ∧ (∀ f, P (P f) = P f) ∧
      (∀ f g, ⟪P f,g⟫_ℝ = ⟪f,P g⟫_ℝ) ∧ (∀ f, P f = f ↔ ∀ᵐ U ∂μ, f (T U) = f U) := by
  have qm : Measure.QuasiMeasurePreserving T μ μ := by
    refine ⟨ht.1.measurable,?_⟩
    rw [p4Q2PZ37BHE_map b μ hi D T ht inv]
    exact withDensity_absolutelyContinuous _ _
  have m (f : Lp ℝ 2 μ) : Measurable (⇑f) := (Lp.stronglyMeasurable f).measurable
  have h (f : Lp ℝ 2 μ) := p4Q2PZ37BHE_invariant b μ hi D T ht inv (⇑f) (m f) (Lp.memLp f)
  let p := fun f : Lp ℝ 2 μ => ProjE b D T (⇑f)
  let A := fun f : Lp ℝ 2 μ => (h f).2.1.toLp (p f)
  have e (f : Lp ℝ 2 μ) : ⇑(A f) =ᵐ[μ] p f := (h f).2.1.coeFn_toLp
  have ix (f : Lp ℝ 2 μ) : ∀ᵐ U ∂μ, A f (T U) = A f U := by
    filter_upwards [qm.ae (e f),e f] with U a c
    exact a.trans (((h f).2.2.1 U).trans c.symm)
  obtain ⟨_,pos⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  have fixed (f : Lp ℝ 2 μ) : A f = f ↔ ∀ᵐ U ∂μ, f (T U) = f U := by
    constructor
    · intro a
      have g := ix f
      rw [a] at g
      exact g
    intro a
    apply Lp.ext
    refine (e f).trans ?_
    filter_upwards [a] with U u
    change (f U+RatioX b D T U*f (T U))/(1+RatioX b D T U) = f U
    rw [u]
    exact (div_eq_iff (add_pos zero_lt_one (pos U)).ne').mpr (by ring)
  have orth (f g : Lp ℝ 2 μ) : ⟪f-A f,A g⟫_ℝ = 0 := by
    let w := fun U => (f U-p f U)*p g U
    have mw : Measurable w := ((m f).sub (h f).1).mul (h g).1
    have eq := p4Q2PZ37BHE_change b μ hi D T ht inv w mw
    have flip (U) : w (T U)*RatioX b D T U = -w U := by
      have z := (p4Q2PZ37BHE_pair _ T inv pos (p4Q2PZ37BHE_ratio b D T inv) (⇑f) U).2.2.2.2
      have a : p g (T U) = p g U := (h g).2.2.1 U
      change (f (T U)-p f (T U))*RatioX b D T U = -(f U-p f U) at z
      unfold w
      rw [a,mul_right_comm,z,neg_mul]
    simp_rw [flip] at eq
    rw [integral_neg] at eq
    rw [MeasureTheory.L2.inner_def]
    refine Eq.trans (b := ∫ U, w U ∂μ) (integral_congr_ae ?_) (by linarith only [eq])
    filter_upwards [Lp.coeFn_sub f (A f),e f,e g] with U a c d
    change (f-A f) U = f U-A f U at a
    rw [a,c,d]
    change p g U * (f U-p f U) = (f U-p f U)*p g U
    exact mul_comm _ _
  have sym (f g : Lp ℝ 2 μ) : ⟪A f,g⟫_ℝ = ⟪f,A g⟫_ℝ := by
    have a := orth f g
    have c := orth g f
    rw [inner_sub_left] at a
    rw [inner_sub_left,real_inner_comm (A f) g,real_inner_comm (A f) (A g)] at c
    linarith only [a,c]
  let P : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := {
    toFun := A
    map_add' := by
      intro f g
      apply ext_inner_right ℝ
      intro k
      rw [sym,inner_add_left,inner_add_left,sym,sym]
    map_smul' := by
      intro c f
      change A (c • f) = c • A f
      apply ext_inner_right ℝ
      intro k
      rw [sym,inner_smul_left,inner_smul_left,sym] }
  exact ⟨P,e,fun f => (fixed _).mpr (ix f),sym,fixed⟩

theorem p4Q2PZ37BIE_approx {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (P : ℕ → H →ₗ[ℝ] H)
    (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (x : H) (hx : ∀ y, (∀ i, P i y = y) → ⟪y,x⟫_ℝ = 0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (S : Finset (ℕ × H)) (w : ℕ × H → ℝ),
      ‖x - ∑ j ∈ S, w j • (j.2-P j.1 j.2)‖ < ε := by
  let R := fun v : ℕ × H => v.2-P v.1 v.2
  let K := Submodule.span ℝ (Set.range R)
  have h : x ∈ K.orthogonal.orthogonal := by
    intro y hy
    apply hx y
    intro i
    have t (g : H) : ⟪g-P i g,y⟫_ℝ = 0 :=
      hy _ (Submodule.subset_span (show R (i,g) ∈ Set.range R from ⟨(i,g),rfl⟩))
    apply ext_inner_left ℝ
    intro g
    have a := t g
    rw [inner_sub_left,sym] at a
    exact (sub_eq_zero.mp a).symm
  rw [Submodule.orthogonal_orthogonal_eq_closure] at h
  obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp (show x ∈ closure (K : Set H) from h) ε he
  obtain ⟨a,eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show y ∈ Submodule.span ℝ (Set.range R) from hy)
  rw [dist_eq_norm,← eq] at d
  exact ⟨a.support,⇑a,d⟩

theorem p4Q2PZ37BIE_family (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (good : ∀ i, GoodV (D i) (T i)) (inv : ∀ i, Function.Involutive (T i)) :
    ∃ P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ,
      (∀ i f, ⇑(P i f) =ᵐ[μ] ProjE b (D i) (T i) (⇑f)) ∧
      (∀ i f, P i (P i f) = P i f) ∧ (∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ) ∧
      (∀ i f, P i f = f ↔ ∀ᵐ U ∂μ, f (T i U) = f U) ∧
      ∀ x : Lp ℝ 2 μ, (∀ y : Lp ℝ 2 μ, (∀ i, ∀ᵐ U ∂μ, y (T i U) = y U) → ⟪y,x⟫_ℝ = 0) →
        ∀ ε : ℝ, 0 < ε → ∃ (S : Finset (ℕ × Lp ℝ 2 μ)) (w : ℕ × Lp ℝ 2 μ → ℝ),
          ‖x - ∑ j ∈ S, w j • (j.2-P j.1 j.2)‖ < ε := by
  choose P h using fun i => p4Q2PZ37BIE_real b μ hi (D i) (T i) (good i) (inv i)
  exact ⟨P,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1,fun i => (h i).2.2.2,
    fun x hx => p4Q2PZ37BIE_approx P (fun i => (h i).2.2.1) x
      (fun y hy => hx y fun i => ((h i).2.2.2 y).mp (hy i))⟩

theorem p4Q2PZ37BIE_spacetime :
    ∃ m : Set.Iic (inferInstance : MeasurableSpace Cfg),
      m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg) := by
  have c : Continuous HideE := by
    apply continuous_pi
    intro l
    by_cases h : l.2 = 0
    · simp only [h,ite_true]
      exact continuous_const
    simp only [h,ite_false]
    exact continuous_apply _
  exact ⟨⟨_,c.measurable.comap_le⟩,rfl⟩

theorem p4Q2PZ37BIE_kernel (μ : Measure Cfg)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (space : m.val = MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg))
    (T : Cfg → Cfg) (ht : GoodV SixZ T)
    (act : ∀ U i, Six (T U) Fan Slot i =
      Six U Fan Slot (PermZ (GenS (0,false) (0,true)) i))
    (x : Lp ℝ 2 μ) (q : condExpL2 ℝ ℝ m.property x = 0)
    (approx : ∃ (g : Lp ℝ 2 μ) (f : Cfg → ℝ), Continuous f ∧ ⇑g =ᵐ[μ] f ∧
      (∀ (z : Site) (U : Cfg), f (fun l => T U (l.1-z,l.2)) = f (fun l => U (l.1-z,l.2))) ∧
      ‖x-g‖ ≤ ‖x‖/2) :
    x = 0 := by
  obtain ⟨g,f,cf,eg,inv,bd⟩ := approx
  have eq : f = f ∘ HideE := by
    funext U
    symm
    exact (p4Q2PZ37BIC_classify T ht act f cf).mp inv U (HideE U) fun l hl => if_neg hl
  have mg : Measurable[m.val] f := by
    rw [space,eq]
    exact cf.measurable.comp (show Measurable[MeasurableSpace.comap HideE (inferInstance : MeasurableSpace Cfg)] HideE from measurable_iff_comap_le.mpr le_rfl)
  have a : AEStronglyMeasurable[m.val] (⇑g) μ := ⟨f,mg.stronglyMeasurable,eg⟩
  have z := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) m.property x g a
  rw [q] at z
  change ⟪(0 : Lp ℝ 2 μ),g⟫_ℝ = ⟪x,g⟫_ℝ at z
  rw [inner_zero_left] at z
  have t := real_inner_le_norm x (x-g)
  rw [inner_sub_right,← z,sub_zero,real_inner_self_eq_norm_sq] at t
  apply norm_eq_zero.mp
  nlinarith only [norm_nonneg x,t,mul_le_mul_of_nonneg_left bd (norm_nonneg x)]

theorem p4Q2PZ37BIE_frame (μ : Measure Cfg)
    (m : Set.Iic (inferInstance : MeasurableSpace Cfg))
    (P : ℕ → Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (fix : ∀ i (g : lpMeas ℝ ℝ m.val 2 μ), P i g.val = g.val)
    (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (S : Finset ℕ) (C : ℝ) (hc : 0 ≤ C)
    (synth : ∀ x : Lp ℝ 2 μ, condExpL2 ℝ ℝ m.property x = 0 →
      ∃ g : ℕ → Lp ℝ 2 μ, (∑ i ∈ S, ‖g i‖^2) ≤ C*‖x‖^2 ∧
        ‖x - ∑ i ∈ S, (g i-P i (g i))‖ ≤ ‖x‖/2) (f : Lp ℝ 2 μ) :
    ‖f-(condExpL2 ℝ ℝ m.property f).val‖^2 ≤ (4*C)*(∑ i ∈ S, ‖f-P i f‖^2) := by
  refine p4Q2PZ37BID_floor μ m P fix f S (4*C) (by positivity) ?_
  intro x q
  obtain ⟨g,c,d⟩ := synth x q
  refine ⟨fun i => (2:ℝ) • g i,?_,?_⟩
  · calc
      _ = 4 * ∑ i ∈ S, ‖g i‖^2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
        ring
      _ ≤ _ := by linarith only [c]
  have a := (real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left d (norm_nonneg x))
  rw [inner_sub_right,real_inner_self_eq_norm_sq,inner_sum] at a
  have e (i : ℕ) : ⟪x-P i x,(2:ℝ) • g i⟫_ℝ = 2*⟪x,g i-P i (g i)⟫_ℝ := by
    rw [real_inner_smul_right,inner_sub_right,inner_sub_left,sym]
  simp_rw [e]
  rw [← Finset.mul_sum]
  linarith only [a]

theorem p4Q2PZ37BIE_angle {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (idem : ∀ i f, P i (P i f) = P i f)
    (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (S : Finset ℕ) (ne : S.Nonempty) (C : ℝ) (hc : 0 < C)
    (f q : H) (fix : ∀ i, P i q = q)
    (bd : ‖f-q‖^2 ≤ 4*C*(∑ i ∈ S, ‖f-P i f‖^2)) :
    ∃ i ∈ S, (∀ j ∈ S, ‖f-P j f‖^2 ≤ ‖f-P i f‖^2) ∧
      ‖P i f-q‖^2 ≤ (1-1/(4*C*(S.card : ℝ)))*‖f-q‖^2 := by
  obtain ⟨i,hi,best⟩ := S.exists_max_image (fun j => ‖f-P j f‖^2) ne
  refine ⟨i,hi,best,?_⟩
  have h : (∑ j ∈ S, ‖f-P j f‖^2) ≤ (S.card:ℝ)*‖f-P i f‖^2 := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum best
  have a : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
  have orth : ⟪P i (f-q),(f-q)-P i (f-q)⟫_ℝ = 0 := by
    rw [sym,map_sub,idem,sub_self,inner_zero_right]
  have cover : ‖f-q‖^2 ≤ 4*(1:ℝ)^2*(C*(S.card:ℝ))*‖(f-q)-P i (f-q)‖^2 := by
    rw [map_sub,fix,sub_sub_sub_cancel_right]
    linarith only [bd,mul_le_mul_of_nonneg_left h hc.le]
  have z := p4Q2PZ37BHY_angle _ _ orth 1 (C*(S.card:ℝ)) (by positivity) cover
  rw [map_sub,fix,one_pow,mul_one,← mul_assoc] at z
  exact z

theorem p4Q2PZ37BIE_detect (f : Cfg → ℝ) (cf : Continuous f)
    (U V : Cfg) (same : ∀ l : IE, l.2 ≠ 0 → V l = U l) (diff : f V ≠ f U) :
    ∃ (T : Cfg → Cfg) (z : Site) (W : Cfg), GoodV SixZ T ∧ Function.Involutive T ∧
      f (fun l => T W (l.1-z,l.2)) ≠ f (fun l => W (l.1-z,l.2)) := by
  obtain ⟨T,good,act,_,_,inv⟩ := p4Q2PZ37BHZ_action
  let g := GenS (0,false) (0,true)
  by_contra h
  apply diff
  apply (p4Q2PZ37BIC_classify (T g) (good g) (act g) f cf).mp _ U V same
  intro z W
  exact Classical.byContradiction fun d => h ⟨T g,z,W,good g,inv _ _,d⟩

theorem p4Q2PZ37BIE_max (S : Finset ℕ) (ne : S.Nonempty)
    (Y : ℕ → Cfg → ℝ) (cy : ∀ i ∈ S, Continuous (Y i)) :
    ∃ X : Cfg → ℝ, Continuous X ∧ (∀ U i, i ∈ S → (Y i U)^2 ≤ X U) ∧
      ∀ U, ∃ i ∈ S, (Y i U)^2 = X U := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty ne)
  | @insert p S _ ih =>
    have cp := (cy p (Finset.mem_insert_self _ _)).pow 2
    by_cases h : S.Nonempty
    · obtain ⟨X,cx,up,att⟩ := ih h (fun i hi => cy i (Finset.mem_insert_of_mem hi))
      refine ⟨fun U => max ((Y p U)^2) (X U),cp.max cx,?_,?_⟩
      · intro U i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact le_max_left _ _
        · exact (up U i hi).trans (le_max_right _ _)
      intro U
      rcases le_total ((Y p U)^2) (X U) with a|a
      · obtain ⟨i,hi,e⟩ := att U
        exact ⟨i,Finset.mem_insert_of_mem hi,e.trans (max_eq_right a).symm⟩
      exact ⟨p,Finset.mem_insert_self _ _,(max_eq_left a).symm⟩
    · have e := Finset.not_nonempty_iff_eq_empty.mp h
      subst S
      exact ⟨fun U => (Y p U)^2,cp,by simp,by simp⟩

theorem p4Q2PZ37BIE_choose (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (ne : S.Nonempty) (Y : ℕ → Cfg → ℝ) (cy : ∀ i ∈ S, Continuous (Y i)) :
    ∃ (i : ℕ) (X : Cfg → ℝ), i ∈ S ∧ Continuous X ∧
      (∀ U j, j ∈ S → (Y j U)^2 ≤ X U) ∧ (∀ U, ∃ j ∈ S, (Y j U)^2 = X U) ∧
      (∀ j ∈ S, Mom μ (Y j) ≤ Mom μ (Y i)) ∧
      (∫ U, X U ∂μ) ≤ (S.card : ℝ)*Mom μ (Y i) := by
  obtain ⟨X,cx,up,att⟩ := p4Q2PZ37BIE_max S ne Y cy
  obtain ⟨i,hi,best⟩ := S.exists_max_image (fun j => Mom μ (Y j)) ne
  refine ⟨i,X,hi,cx,up,att,best,?_⟩
  have iy (j) (hj : j ∈ S) : Integrable (fun U => (Y j U)^2) μ :=
    p4Q2PZ37BHD_int μ _ ((cy j hj).pow 2)
  have bd : (∫ U, X U ∂μ) ≤ ∫ U, ∑ j ∈ S, (Y j U)^2 ∂μ := by
    refine integral_mono (p4Q2PZ37BHD_int μ _ cx) (integrable_finset_sum _ iy) ?_
    intro U
    obtain ⟨j,hj,e⟩ := att U
    exact e.symm.trans_le (Finset.single_le_sum (f := fun k => (Y k U)^2)
      (fun _ _ => sq_nonneg _) hj)
  rw [integral_finset_sum _ iy] at bd
  refine bd.trans ((Finset.sum_le_sum best).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

theorem p4Q2PZ37BIE_cont (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T)
    (f : Cfg → ℝ) (cf : Continuous f) :
    Continuous (ProjE b D T f) := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  exact (cf.add (cr.mul (cf.comp ht.1))).div (continuous_const.add cr)
    (fun U => (add_pos zero_lt_one (pr U)).ne')

theorem p4Q2PZ37BIE_adapt (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (g : Cfg → ℝ) (cg : Continuous g) (r : ℝ) (k : ℕ)
    (W : ℕ → (Cfg → ℝ) → Prop)
    (gen : ∀ j < k, ∀ h, W j h → Continuous h →
      ∃ (S : Finset ℕ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
        let Y := fun i U => h U-ProjE b (D i) (T i) h U
        S.Nonempty ∧ (∀ i ∈ S, GoodV (D i) (T i) ∧ Function.Involutive (T i) ∧
          ∀ U, g (T i U) = g U) ∧
        (∀ X : Cfg → ℝ, Continuous X → (∀ U i, i ∈ S → (Y i U)^2 ≤ X U) →
          (S.card:ℝ)*(r*Mom μ h) ≤ ∫ U, X U ∂μ) ∧
        ∀ i ∈ S, (∀ l ∈ S, Mom μ (Y l) ≤ Mom μ (Y i)) →
          W (j+1) (ProjE b (D i) (T i) h))
    (f : Cfg → ℝ) (cf : Continuous f) (start : W 0 f) :
    ∃ h, Continuous h ∧ W k h ∧ (∫ U, f U*g U ∂μ) = (∫ U, h U*g U ∂μ) ∧
      Mom μ h ≤ Real.exp (-r*k)*Mom μ f := by
  induction k with
  | zero => exact ⟨f,cf,start,rfl,by simp⟩
  | succ j ih =>
    obtain ⟨h,ch,wh,stay,dec⟩ := ih (fun l hl => gen l (Nat.lt_succ_of_lt hl))
    obtain ⟨S,D,T,ne,valid,area,next⟩ := gen j (Nat.lt_succ_self _) h wh ch
    let Y := fun i U => h U-ProjE b (D i) (T i) h U
    have cy (i) (hi' : i ∈ S) : Continuous (Y i) :=
      ch.sub (p4Q2PZ37BIE_cont b _ _ (valid i hi').1 h ch)
    obtain ⟨i,X,mem,cx,up,_,best,bd⟩ := p4Q2PZ37BIE_choose μ S ne Y cy
    have loss : r*Mom μ h ≤ Mom μ (Y i) :=
      le_of_mul_le_mul_left ((area X cx up).trans bd)
        (by exact_mod_cast Finset.card_pos.mpr ne : 0 < (S.card:ℝ))
    obtain ⟨ht,inv,fix⟩ := valid i mem
    let p := ProjE b (D i) (T i) h
    have cp : Continuous p := p4Q2PZ37BIE_cont b _ _ ht h ch
    obtain ⟨eq,py⟩ := p4Q2PZ37BHZ_pairing b μ hi _ _ ht inv h p g ch cp cg fix rfl
    refine ⟨p,cp,next i mem best,stay.trans eq,?_⟩
    change Mom μ h = Mom μ (Y i) + Mom μ p at py
    have nn : 0 ≤ Mom μ h := integral_nonneg fun _ => sq_nonneg _
    have first : Mom μ p ≤ (1-r)*Mom μ h := by linarith only [py,loss]
    rw [Nat.cast_succ,mul_add,mul_one,add_comm (-r * (j:ℝ)),Real.exp_add,mul_assoc]
    exact first.trans (mul_le_mul (by linarith only [Real.add_one_le_exp (-r)]) dec nn
      (Real.exp_pos _).le)

theorem p4Q2PZ37BIE_area (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset ℕ) (Y : ℕ → Cfg → ℝ) (h e : Cfg → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (ch : Continuous h) (ce : Continuous e) (err : Mom μ e ≤ Mom μ h/2)
    (hit : ∀ U, ∃ i ∈ S, (S.card:ℝ)*(2*r)*((h U)^2-(e U)^2) ≤ (Y i U)^2)
    (X : Cfg → ℝ) (cx : Continuous X) (up : ∀ U i, i ∈ S → (Y i U)^2 ≤ X U) :
    (S.card:ℝ)*(r*Mom μ h) ≤ ∫ U, X U ∂μ := by
  have ih : Integrable (fun U => (h U)^2) μ := p4Q2PZ37BHD_int μ _ (ch.pow 2)
  have ie : Integrable (fun U => (e U)^2) μ := p4Q2PZ37BHD_int μ _ (ce.pow 2)
  have bd : (∫ U, (S.card : ℝ)*(2*r)*((h U)^2-(e U)^2) ∂μ) ≤ ∫ U, X U ∂μ := by
    refine integral_mono ((ih.sub ie).const_mul _) (p4Q2PZ37BHD_int μ _ cx) ?_
    intro U
    obtain ⟨i,hi,hb⟩ := hit U
    exact hb.trans (up U i hi)
  rw [integral_const_mul,integral_sub ih ie] at bd
  refine le_trans ?_ bd
  have a := mul_le_mul_of_nonneg_left err (show 0 ≤ (S.card : ℝ)*r by positivity)
  change (S.card : ℝ)*(r*Mom μ h) ≤ (S.card : ℝ)*(2*r)*(Mom μ h-Mom μ e)
  linarith only [a]

theorem p4Q2PZ37BIE_restart :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (b : ℝ), 1 ≤ b →
      ∀ (μ : Measure Cfg) [IsProbabilityMeasure μ],
      (∀ D : Finset IE, SK b D ∘ₘ μ = μ) →
      (∀ z : Site, MeasurePreserving (MoveD z) μ μ) →
      ∀ i j : Ix, i ≠ j → ∃ T : Cfg → Cfg, GoodV SixZ T ∧ Function.Involutive T ∧
      ∀ (g : Cfg → ℝ), Continuous g → (∀ U, g (T U) = g U) →
      ∀ (r : ℝ) (k : ℕ) (W : ℕ → (Cfg → ℝ) → Prop),
      W 0 (ProjE b SixZ T (DD i j)) →
      (∀ j < k, ∀ h, W j h → Continuous h →
      ∃ (S : Finset ℕ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
        let Y := fun i U => h U-ProjE b (D i) (T i) h U
        S.Nonempty ∧ (∀ i ∈ S, GoodV (D i) (T i) ∧ Function.Involutive (T i) ∧
          ∀ U, g (T i U) = g U) ∧
        (∀ X : Cfg → ℝ, Continuous X → (∀ U i, i ∈ S → (Y i U)^2 ≤ X U) →
          (S.card:ℝ)*(r*Mom μ h) ≤ ∫ U, X U ∂μ) ∧
        ∀ i ∈ S, (∀ l ∈ S, Mom μ (Y l) ≤ Mom μ (Y i)) →
          W (j+1) (ProjE b (D i) (T i) h)) →
      ∃ h, Continuous h ∧ W k h ∧ (∫ U, DD i j U*g U ∂μ) = (∫ U, h U*g U ∂μ) ∧
        Mom μ h ≤ Real.exp (-r*k)*((1-δ)*Mom μ (DD i j)) := by
  obtain ⟨δ,d,step⟩ := p4Q2PZ37BID_uniform
  refine ⟨δ,d,?_⟩
  intro b hb μ _ hi stat i j ne
  obtain ⟨T,ht,inv,loss⟩ := step b hb μ hi stat i j ne
  refine ⟨T,ht,inv,?_⟩
  intro g cg fix r k W start gen
  have cf := (p4Q2PZ37BGW_cont i j).2
  have cp := p4Q2PZ37BIE_cont b SixZ T ht (DD i j) cf
  obtain ⟨stay,_⟩ := p4Q2PZ37BHZ_pairing b μ hi _ _ ht inv _ _ g cf cp cg fix rfl
  obtain ⟨h,ch,wh,eq,bd⟩ := p4Q2PZ37BIE_adapt b μ hi g cg r k W gen _ cp start
  exact ⟨h,ch,wh,stay.trans eq,bd.trans (mul_le_mul_of_nonneg_left loss (Real.exp_pos _).le)⟩

theorem p4Q2PZ37BIE_repeat (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (f : Cfg → ℝ) (r : ℝ) (hr : 0 < r) :
    let p := ProjE b D T f
    ProjE b D T p = p ∧ (Mom μ (ProjE b D T p) ≤ (1-r)*Mom μ p → Mom μ p = 0) := by
  intro p
  have pos := (p4Q2PZ37BGX_ratio b D T ht.1).2
  have e : ProjE b D T p = p := by
    funext U
    have a : p (T U) = p U :=
      (p4Q2PZ37BHE_pair _ T inv pos (p4Q2PZ37BHE_ratio b D T inv) f U).1
    change (p U+RatioX b D T U*p (T U))/(1+RatioX b D T U) = p U
    rw [a]
    exact (div_eq_iff (add_pos zero_lt_one (pos U)).ne').mpr (by ring)
  refine ⟨e,?_⟩
  rw [e]
  intro h
  have nn : 0 ≤ Mom μ p := integral_nonneg fun _ => sq_nonneg _
  exact le_antisymm (le_of_mul_le_mul_left (by linarith only [h] : r*Mom μ p ≤ r*0) hr) nn

theorem p4Q2PZ37BIE_flux (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (w v : ℕ → ℝ)
    (cycle : ∀ z ∈ NodesI S p i j, FluxH S p i j v z = 0) :
    (∑ z ∈ NodesI S p i j, |FluxH S p i j w z|) ≤ 2*∑ l ∈ S, |w l-v l| := by
  let N := NodesI S p i j
  let B := fun (x : NodeH) (a : ℝ) (z : NodeH) => if x = z then a else 0
  have single (x : NodeH) (hx : x ∈ N) (a : ℝ) :
      (∑ z ∈ N, |B x a z|) = |a| := by
    rw [Finset.sum_eq_single_of_mem x hx]
    · simp [B]
    intro z _ ne
    simp [B,Ne.symm ne]
  let d := fun l => w l-v l
  let C := fun z l => |B (p l,i l) (d l) z| + |B (p l,j l) (d l) z|
  have b (z : NodeH) (hz : z ∈ N) : |FluxH S p i j w z| ≤ ∑ l ∈ S, C z l := by
    have e : FluxH S p i j w z = ∑ l ∈ S, (B (p l,i l) (d l) z-B (p l,j l) (d l) z) := by
      have a : FluxH S p i j w z = FluxH S p i j w z - FluxH S p i j v z := by
        rw [cycle z hz,sub_zero]
      refine a.trans ?_
      dsimp only
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      unfold B d
      split_ifs <;> ring
    rw [e]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => abs_sub _ _)
  refine (Finset.sum_le_sum b).trans ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have a : (p l,i l) ∈ N := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
  have c : (p l,j l) ∈ N := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)
  unfold C
  rw [Finset.sum_add_distrib,single _ a,single _ c,two_mul]

theorem p4Q2PZ37BIE_near (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (dlr : ∀ D : Finset IE, SK b D ∘ₘ μ = μ)
    (stat : ∀ z : Site, MeasurePreserving (MoveD z) μ μ)
    (S : Finset ℕ) (p : ℕ → IP) (i j : ℕ → Ix) (w v u y : ℕ → ℝ)
    (time : ∀ z ∈ NodesI S p i j, z.1.2.val.1 = 0)
    (cycle : ∀ z ∈ NodesI S p i j, FluxH S p i j v z = 0)
    (A : ℝ) (ha : 0 ≤ A) (cap : (∑ l ∈ S, u l) ≤ 1)
    (localCost : ∀ l ∈ S, |y l-SideI μ (p l) (i l) (j l) (w l)| +
      2*|w l-v l| *(256*(4*CN)/b^2) ≤ A*u l) :
    |∑ l ∈ S, y l| ≤ A := by
  let c := 256*(4*CN)/b^2
  have hc : 0 ≤ c := by unfold c; positivity
  let X := BlockI μ S p i j w
  let Y := ∑ l ∈ S, y l
  have flow : |X| ≤ (2*∑ l ∈ S, |w l-v l|)*c :=
    (p4Q2PZ37BID_flux b hb μ dlr stat S p i j w time).trans
      (mul_le_mul_of_nonneg_right (p4Q2PZ37BIE_flux S p i j w v cycle) hc)
  have err : |Y-X| ≤ ∑ l ∈ S, |y l-SideI μ (p l) (i l) (j l) (w l)| := by
    change |(∑ l ∈ S, y l) - ∑ l ∈ S, SideI μ (p l) (i l) (j l) (w l)| ≤ _
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  refine (congrArg abs (sub_add_cancel Y X).symm).trans_le
    ((abs_add_le _ _).trans ((add_le_add err flow).trans ?_))
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum localCost).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right ha cap

theorem p4Q2PZ37BIE_far (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f h g : Cfg → ℝ) (cf : Continuous f) (ch : Continuous h) (cg : Continuous g)
    (t r m a L : ℝ) (k : ℕ) (hm : 0 < m) (ha : 0 < a) (hL : 0 ≤ L)
    (dist : t-r ≤ k) (start : Mom μ f*Mom μ g ≤ L^2)
    (stay : (∫ U, f U*g U ∂μ) = ∫ U, h U*g U ∂μ)
    (dec : Mom μ h ≤ Real.exp (-(12*m*a)*k)*Mom μ f) :
    |∫ U, f U*g U ∂μ| ≤ L ∧
    |∫ U, f U*g U ∂μ| ≤ L*Real.exp (-(6*m*a)*(t-r)) := by
  constructor
  · exact (sq_le_sq.mp ((p4Q2PZ37BGW_cs μ _ _ cf cg).trans start)).trans_eq (abs_of_nonneg hL)
  have nn : 0 ≤ Mom μ g := integral_nonneg fun _ => sq_nonneg _
  have ed : -(12*m*a)*(k : ℝ) ≤ -(6*m*a)*(t-r) + -(6*m*a)*(t-r) := by
    linarith only [mul_le_mul_of_nonneg_left dist (by positivity : 0 ≤ 12*m*a)]
  have bound : (∫ U, f U*g U ∂μ)^2 ≤ (L*Real.exp (-(6*m*a)*(t-r)))^2 := by
    rw [stay]
    refine (p4Q2PZ37BGW_cs μ _ _ ch cg).trans ((mul_le_mul_of_nonneg_right dec nn).trans ?_)
    rw [mul_assoc,mul_pow,pow_two (Real.exp _),← Real.exp_add,mul_comm (L^2)]
    exact mul_le_mul (Real.exp_le_exp.mpr ed) start
      (mul_nonneg (integral_nonneg fun _ => sq_nonneg _) nn) (Real.exp_pos _).le
  exact (sq_le_sq.mp bound).trans_eq (abs_of_nonneg (mul_nonneg hL (Real.exp_pos _).le))

theorem p4Q2PZ37BIE_spatial (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A L B : ℝ) (hL : 0 ≤ L) (cap : L*Real.exp (6*m*B) ≤ C) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (large : ∀ᶠ n in atTop, 1 ≤ β n)
    (mix : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∃ (t r : ℝ) (k : ℕ) (f g : Cfg → ℝ) (W : ℕ → (Cfg → ℝ) → Prop),
        DistX l (i n) ≤ 3*t ∧ a n*r ≤ B ∧ t-r ≤ k ∧
        Continuous f ∧ Continuous g ∧ F n l = (∫ U, f U*g U ∂(μ n)) ∧
        Mom (μ n) f*Mom (μ n) g ≤ L^2 ∧ W 0 f ∧
        (∀ j < k, ∀ h, W j h → Continuous h →
      ∃ (S : Finset ℕ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg),
        let Y := fun i U => h U-ProjE (β n) (D i) (T i) h U
        S.Nonempty ∧ (∀ i ∈ S, GoodV (D i) (T i) ∧ Function.Involutive (T i) ∧
          ∀ U, g (T i U) = g U) ∧
        (∀ X : Cfg → ℝ, Continuous X → (∀ U i, i ∈ S → (Y i U)^2 ≤ X U) →
          (S.card:ℝ)*((12*m*a n)*Mom (μ n) h) ≤ ∫ U, X U ∂(μ n)) ∧
        ∀ i ∈ S, (∀ l ∈ S, Mom (μ n) (Y l) ≤ Mom (μ n) (Y i)) →
          W (j+1) (ProjE (β n) (D i) (T i) h)))
    (far : ∀ᶠ n in atTop, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      ∀ k ∈ s n, b n k = l ↔ k = l)
    (stat : ∀ᶠ n in atTop, ∀ z : Site, MeasurePreserving (MoveD z) (μ n) (μ n))
    (near : ∀ᶠ n in atTop, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      ∃ (S : Finset ℕ) (p : ℕ → IP) (u v : ℕ → Ix) (w z d y : ℕ → ℝ),
        (∀ o ∈ NodesI S p u v, o.1.2.val.1 = 0) ∧
        (∀ o ∈ NodesI S p u v, FluxH S p u v z o = 0) ∧
        (∑ t ∈ s n, if b n t = l then F n t else 0) = ∑ j ∈ S, y j ∧
        (∑ j ∈ S, d j) ≤ 1 ∧
        ∀ j ∈ S, |y j-SideI (μ n) (p j) (u j) (v j) (w j)| +
          2*|w j-z j| *(256*(4*CN)/(β n)^2) ≤ a n*C*DecayX l (i n) m (a n)*d j) :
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
        obtain ⟨y,cy,_,stay,dec⟩ := p4Q2PZ37BIE_adapt (β n) (μ n) (hi n) g cg
          (12*m*a n) k W gen f cf init
        obtain ⟨raw,tail⟩ := p4Q2PZ37BIE_far (μ n) f y g cf cy cg t r m (a n) L k hm
          (scale n).1 hL dist start stay dec
        rw [eq]
        have env := p4Q2PZ37BHI_far _ L m (a n) (DistX l (i n)) t r B (6*m*a n)
          hL hm.le (scale n).1.le sep radius le_rfl raw (fun _ => tail)
        exact p4Q2PZ37BGF_tail _ C m (a n) _ hC
          (env.trans (mul_le_mul_of_nonneg_right cap (Real.exp_pos _).le)) h
      · intro k hk' ne
        exact if_neg (fun e => ne ((hfar l hl h k hk').1 e))
    obtain ⟨S,p,u,v,w,z,d,y,time,cycle,eq,total,localCost⟩ := hnear l hl h
    rw [eq]
    have ha' := (scale n).1
    exact p4Q2PZ37BIE_near (β n) hg (μ n) (hi n) hs S p u v w z d y time cycle _
      (by positivity) total localCost
  have pos (n : ℕ) : 0 ≤ RowX (s n) (i n) (F n) (b n) (a n) m := by
    have h := (scale n).1
    apply Finset.sum_nonneg
    intro l _
    positivity
  have lim : Tendsto (fun n => a n*C*(A+2/(m/2))^3) atTop (𝓝 0) := by
    simpa using (ha.mul_const C).mul_const ((A+2/(m/2))^3)
  exact ⟨bd,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Filter.Eventually.of_forall pos) bd⟩


theorem p4Q2PZ37BIE_finite (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (dlr : ∀ D : Finset IE, SK b D ∘ₘ μ = μ)
    (S : Finset ℕ) (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg)
    (good : ∀ i ∈ S, GoodV (D i) (T i)) :
    ∃ f : Cfg → ℝ, Continuous f ∧ (∀ i ∈ S, ∀ U, f (T i U) = f U) ∧
      ∀ g : Cfg → ℝ, Continuous g →
      (∀ U V : Cfg, (∀ l : IE, l.2 ≠ 0 → V l = U l) → g V = g U) →
      1 ≤ 194*Real.exp 24*b^2*Mom μ (fun U => f U-g U) := by
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((S.biUnion D).image (fun e => e.1 0))
  let e : IE := (fun _ => t,0)
  have off (i) (hi : i ∈ S) : e ∉ D i := fun he =>
    ht (Finset.mem_image.mpr ⟨e,Finset.mem_biUnion.mpr ⟨i,hi,he⟩,rfl⟩)
  let f := fun U : Cfg => chi (U e)
  have cf : Continuous f := p4Q2PZ37AWJ_char_cont.comp (continuous_apply _)
  refine ⟨f,cf,fun i hi U => congrArg chi (p4Q2PZ37BHE_out _ _ (good i hi) U e (off i hi)),?_⟩
  intro g cg space
  obtain ⟨p,j,h⟩ := p4Q2PZ37BGL_chart e
  let u := fun V => (f V-g V)^2
  have cu : Continuous u := (cf.sub cg).pow 2
  let q := fun U => ∫ V, u V ∂(SK b {e} U)
  have bd (U : Cfg) : 1 ≤ 194*Real.exp 24*b^2*q U := by
    have a := p4Q2PZ37BIB_kernel e U b 1 (-g U) 1 hb
    simp only [one_pow,one_mul,mul_one,← sub_eq_add_neg] at a
    have eq (y : G) : g (Put U e y) = g U := by
      apply space
      intro l hl
      exact if_neg (fun h' => hl (congrArg Prod.snd h'))
    have c : Continuous (fun V => (f V-g U)^2) := (cf.sub continuous_const).pow 2
    change 1 ≤ 194*Real.exp 24*b^2*(∫ V, (f V-g U)^2 ∂(SK b {e} U)) at a
    rw [p4Q2PZ37BGL_kernel e p j h U b _ c] at a
    unfold q
    rw [p4Q2PZ37BGL_kernel e p j h U b _ cu]
    unfold u
    simp_rw [eq]
    exact a
  have m := p4Q2PZ37BBZ_integrate b {e} μ u (by rw [dlr]; exact p4Q2PZ37BHD_int μ _ cu)
  rw [dlr] at m
  have iq : Integrable q μ := m.1
  have a : (∫ _ : Cfg, (1:ℝ) ∂μ) ≤ ∫ U, 194*Real.exp 24*b^2*q U ∂μ :=
    integral_mono (integrable_const _) (iq.const_mul _) bd
  rw [integral_const_mul,integral_const,probReal_univ,one_smul] at a
  have eq : Mom μ (fun U => f U-g U) = ∫ U, q U ∂μ := m.2
  rw [eq]
  exact a

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_real
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_approx
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_family
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_spacetime
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_frame
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_angle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_max
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_choose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_adapt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_area
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_restart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_repeat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_far
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_spatial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BIE_finite
