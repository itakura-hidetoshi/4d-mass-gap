import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLocalWilsonLossUniformHaarConcentrationV5_PZ37BGY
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
local instance bgzProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BGZ_orbit (x y : G) :
    (∑ k : Fin 4, CoordZ x k * CoordZ y k) = chi (x⁻¹*y) := by
  have e (k : Fin 4) : chi ((Quat k*x)⁻¹*(y⁻¹*x)) = CoordZ y k := by
    rw [show (Quat k*x)⁻¹*(y⁻¹*x) = x⁻¹*(y*Quat k)⁻¹*x by group,
      (p4Q2PZ37BDJ_char 0).2.2.2.1,p4Q2PZ37BGH_inv]
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using
      (p4Q2PZ37BCO_character (Quat k*y) y).2
  have h := p4Q2PZ37BGH_orbit (y⁻¹*x) x
  simp_rw [e] at h
  rw [← p4Q2PZ37BGH_inv (y⁻¹*x),mul_inv_rev,inv_inv] at h
  exact h

theorem p4Q2PZ37BGZ_chord (x y : G) :
    Chord x y ^ 2 = ∑ k : Fin 4, (CoordZ x k - CoordZ y k)^2 := by
  have h : chi (1 : G) = 1 := by
    rw [(p4Q2PZ37BCO_character 1 1).1]
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    norm_num
  rw [p4Q2PZ37BGM_square]
  simp_rw [show ∀ a b : ℝ, (a-b)^2 = a*a+b*b-2*(a*b) by intros; ring]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    p4Q2PZ37BGZ_orbit,p4Q2PZ37BGZ_orbit,p4Q2PZ37BGZ_orbit,inv_mul_cancel,inv_mul_cancel,h]
  ring

theorem p4Q2PZ37BGZ_grid (b : ℝ) (hb : 1 ≤ b) :
    ∃ N : ℕ, (N : ℝ) ≤ 9*b ∧ ∃ f : G → (Fin 4 → Fin N),
      ∀ x y, f x = f y → Chord x y ≤ 1/(2*b) := by
  have bp : 0 < b := by linarith
  let N := ⌊8*b⌋₊ + 1
  let z := fun (x : G) (k : Fin 4) => 4*b*(1 + CoordZ x k)
  have lo (x : G) (k : Fin 4) : 0 ≤ z x k :=
    mul_nonneg (by positivity) (by linarith only [(abs_le.mp (p4Q2PZ37AWJ_char_abs (Quat k*x))).1])
  have bd (x : G) (k : Fin 4) : ⌊z x k⌋₊ < N := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    unfold z
    nlinarith only [mul_le_mul_of_nonneg_left
      (abs_le.mp (p4Q2PZ37AWJ_char_abs (Quat k*x))).2 bp.le]
  let f : G → (Fin 4 → Fin N) := fun x k => ⟨_,bd x k⟩
  refine ⟨N,?_,f,?_⟩
  · unfold N
    push_cast
    linarith only [hb,Nat.floor_le (by positivity : 0 ≤ 8*b)]
  intro x y he
  have small (k : Fin 4) : (CoordZ x k - CoordZ y k)^2 ≤ (1/(4*b))^2 := by
    have q : ⌊z x k⌋₊ = ⌊z y k⌋₊ := congrArg Fin.val (congrFun he k)
    have a := Nat.lt_floor_add_one (z x k)
    have c := Nat.floor_le (lo x k)
    rw [q] at a c
    have d := Nat.floor_le (lo y k)
    have e := Nat.lt_floor_add_one (z y k)
    unfold z at a c d e
    have ab : |CoordZ x k - CoordZ y k| ≤ 1/(4*b) := by
      apply (le_div_iff₀ (by positivity : 0 < 4*b)).mpr
      rw [← abs_of_pos (show 0 < 4*b by positivity),← abs_mul]
      exact abs_le.mpr ⟨by linarith only [c,e],by linarith only [a,d]⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ab 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [p4Q2PZ37BGZ_chord]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => small k)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  push_cast
  field_simp
  ring

theorem p4Q2PZ37BGZ_cover (b : ℝ) (hb : 1 ≤ b) :
    ∃ s : Finset G, (s.card : ℝ) ≤ (9*b)^4 ∧
      ∀ y : G, ∃ x ∈ s, 1/(2*b) ≤ BumpY (1/b) (x⁻¹*y) := by
  obtain ⟨N,hn,f,hf⟩ := p4Q2PZ37BGZ_grid b hb
  let g := Function.invFun f
  let s := Finset.univ.image g
  refine ⟨s,?_,?_⟩
  · have h : s.card ≤ N^4 := by
      unfold s
      refine Finset.card_image_le.trans ?_
      simp
    exact (show (s.card : ℝ) ≤ (N : ℝ)^4 by exact_mod_cast h).trans
      (pow_le_pow_left₀ (by positivity) hn 4)
  intro y
  refine ⟨g (f y),Finset.mem_image.mpr ⟨f y,Finset.mem_univ _,rfl⟩,?_⟩
  have hp : 0 < b := by linarith
  have h := hf (g (f y)) y (Function.invFun_eq ⟨y,rfl⟩)
  refine le_min ((div_le_iff₀ (by positivity : 0 < 2*b)).mpr (by linarith)) ?_
  apply le_trans _ (le_max_right _ _)
  change 1/(2*b) ≤ 1/b - Chord (g (f y)) y
  linarith only [h,show 1/b = 2*(1/(2*b)) by field_simp]

theorem p4Q2PZ37BGZ_volume (b : ℝ) (hb : 1 ≤ b) :
    1/(2*b*(9*b)^4) ≤ ∫ y, BumpY (1/b) y ∂DH := by
  have hp : 0 < b := by linarith
  obtain ⟨s,hs,h⟩ := p4Q2PZ37BGZ_cover b hb
  obtain ⟨hc,hn,_,hm⟩ := p4Q2PZ37BGY_bump (1/b) (by positivity)
  let u := fun x y : G => BumpY (1/b) (x⁻¹*y)
  have iu (x : G) : Integrable (u x) DH :=
    (hc.comp (continuous_const.mul continuous_id) : Continuous (u x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq (x : G) : (∫ y, u x y ∂DH) = ∫ y, BumpY (1/b) y ∂DH := by
    have mp : MeasurePreserving (fun y => x⁻¹*y) DH DH := by
      simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G x⁻¹ 1
    have z := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable hc.stronglyMeasurable
    rw [mp.map_eq] at z
    exact z.symm
  have z : (∫ _y : G, 1/(2*b) ∂DH) ≤ ∫ y, ∑ x ∈ s, u x y ∂DH := by
    refine integral_mono (integrable_const _) (integrable_finset_sum _ (fun x _ => iu x)) ?_
    intro y
    obtain ⟨x,hx,hy⟩ := h y
    exact hy.trans (Finset.single_le_sum (f := fun a => u a y) (fun a _ => hn _) hx)
  rw [integral_const,probReal_univ,one_smul,integral_finset_sum _ (fun x _ => iu x)] at z
  simp_rw [eq] at z
  rw [Finset.sum_const,nsmul_eq_mul] at z
  rw [show 1/(2*b*(9*b)^4) = 1/(2*b)/(9*b)^4 by field_simp]
  exact (div_le_iff₀ (by positivity : 0 < (9*b)^4)).mpr
    (z.trans ((mul_le_mul_of_nonneg_right hs hm.le).trans_eq (mul_comm _ _)))


theorem p4Q2PZ37BGZ_error (b : ℝ) (hb : 1 ≤ b) :
    ErrZ b = (6 + Real.log 13122 + 5*Real.log b)/b := by
  have hp : 0 < b := by linarith
  change (6 + Real.log (2*b*(9*b)^4))/b = _
  rw [show 2*b*(9*b)^4 = 13122*b^5 by ring,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  push_cast
  ring

theorem p4Q2PZ37BGZ_cap (b : ℝ) (hb : 1 ≤ b) (v : Ix → G) (x : G) :
    ∃ u : G → ℝ, Continuous u ∧ (∀ y, 0 ≤ u y) ∧ (∀ y, u y ≤ 1) ∧
      (∀ y, 0 < u y → 6 - (GapY v x + 6*(1/b)) ≤ Pot v y) ∧
      Real.exp (-(KZ b)) ≤ ∫ y, u y ∂DH := by
  have bp : 0 < b := by linarith
  let t := 1/b
  obtain ⟨hc,hn,hb',_⟩ := p4Q2PZ37BGY_bump t (by unfold t; positivity)
  let T := fun y : G => x⁻¹*y
  have mp : MeasurePreserving T DH DH := by
    simpa only [T,mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G x⁻¹ 1
  refine ⟨fun y => BumpY t (T y),hc.comp (continuous_const.mul continuous_id),
    fun y => hn (T y),fun y => hb' (T y),?_,?_⟩
  · intro y hy
    have h : Chord x y < t := by
      have z : 0 < max 0 (t - Chord x y) := hy.trans_le (min_le_right _ _)
      exact sub_pos.mp ((lt_max_iff.mp z).resolve_left (lt_irrefl _))
    change 6 - (6 - Pot v x + 6*t) ≤ Pot v y
    linarith only [p4Q2PZ37BGY_lip v x y,h]
  · have eq := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable hc.stronglyMeasurable
    rw [mp.map_eq] at eq
    rw [← eq]
    rw [Real.exp_neg,Real.exp_log (by positivity : 0 < 2*b*(9*b)^4),← one_div]
    exact p4Q2PZ37BGZ_volume b hb

theorem p4Q2PZ37BGZ_rate (b : ℝ) (hb : 1 ≤ b) (v : Ix → G) (x : G) :
    AvgY v b ≤ GapY v x + ErrZ b := by
  have bp : 0 < b := by linarith
  obtain ⟨u,hu,hn,ht',near,mass⟩ := p4Q2PZ37BGZ_cap b hb v x
  have p := p4Q2PZ37BGX_mass v b _ (KZ b) bp.le u hu hn ht' near mass
  have h := p4Q2PZ37BGX_pressure v b _ p
  have eq (y : G) : b * (6 - Pot v y) * Wt v b y = b * (GapY v y * Wt v b y) :=
    mul_assoc _ _ _
  simp_rw [eq] at h
  rw [integral_const_mul,mul_div_assoc] at h
  apply le_of_mul_le_mul_left _ bp
  change _ ≤ b * (GapY v x + (6 + KZ b)/b)
  rw [mul_add,mul_div_cancel₀ _ bp.ne']
  exact h.trans_eq (by field_simp; ring)


theorem p4Q2PZ37BGZ_min (v : Ix → G) :
    ∃ x : G, (∀ y, GapY v x ≤ GapY v y) ∧
      ∀ b : ℝ, 1 ≤ b → 0 ≤ AvgY v b - GapY v x ∧ AvgY v b - GapY v x ≤ ErrZ b := by
  obtain ⟨x,h,m⟩ := p4Q2PZ37BGY_min v
  exact ⟨x,h,fun b hb => ⟨sub_nonneg.mpr (m b),by linarith only [p4Q2PZ37BGZ_rate b hb v x]⟩⟩

theorem p4Q2PZ37BGZ_gap (v : Ix → G) (x : G) :
    GapY v x = ∑ i : Ix, (1 - chi (x*v i)) := by
  rw [Finset.sum_sub_distrib,show (∑ _i : Ix, (1 : ℝ)) = 6 by norm_num [Fintype.card_prod]]

theorem p4Q2PZ37BGZ_pair (v : Ix → G) (i k : Ix) (x : G) :
    En (v i) (v k) ≤ 2*((1 - chi (x*v i)) + (1 - chi (x*v k))) := by
  have z := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (p4Q2PZ37BGT_triangle (v i) (v k) x⁻¹) 2
  have eq (l : Ix) : Chord x⁻¹ (v l)^2 = 2*(1 - chi (x*v l)) := by
    rw [p4Q2PZ37BGM_square]
    change 2*(1 - chi ((x⁻¹)⁻¹*v l)) = _
    rw [inv_inv]
  nlinarith only [z,p4Q2PZ37BGM_square (v i) (v k),eq i,eq k,
    sq_nonneg (Chord x⁻¹ (v i) - Chord x⁻¹ (v k))]

theorem p4Q2PZ37BGZ_anchor (v : Ix → G) (i : Ix) (x : G) :
    GapY v ((v i)⁻¹) = AnchorZ v i ∧ AnchorZ v i ≤ 14 * GapY v x := by
  refine ⟨p4Q2PZ37BGZ_gap _ _,?_⟩
  have h : 1 - chi (x*v i) ≤ GapY v x := by
    rw [p4Q2PZ37BGZ_gap]
    exact Finset.single_le_sum (f := fun l => 1 - chi (x*v l))
      (fun l _ => sub_nonneg.mpr (le_trans (le_abs_self _) (p4Q2PZ37AWJ_char_abs _)))
      (Finset.mem_univ i)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun k _ => p4Q2PZ37BGZ_pair v i k x)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← p4Q2PZ37BGZ_gap v x,
    Finset.sum_const,nsmul_eq_mul,show ((Finset.univ : Finset Ix).card : ℝ) = 6 by norm_num [Fintype.card_prod]]
  linarith only [h]

theorem p4Q2PZ37BGZ_iff (v : Ix → G) (i : Ix) :
    (∃ x : G, GapY v x = 0) ↔ ∀ k, v k = v i := by
  have one : chi (1 : G) = 1 := by
    rw [(p4Q2PZ37BCO_character 1 1).1]
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    norm_num
  constructor
  · rintro ⟨x,hx⟩ k
    have h : En (v i) (v k) ≤ AnchorZ v i :=
      Finset.single_le_sum (f := fun l => En (v i) (v l))
        (fun l _ => sub_nonneg.mpr (le_trans (le_abs_self _) (p4Q2PZ37AWJ_char_abs _)))
        (Finset.mem_univ k)
    obtain ⟨r,_,hr,u,hu⟩ := p4Q2PZ37BGK_norm ((v i)⁻¹*v k)
    have hz : r = 0 := by nlinarith only [hr,h,(p4Q2PZ37BGZ_anchor v i x).2,hx]
    rw [hz,Complex.ofReal_zero,zero_smul] at hu
    have he : (v i)⁻¹*v k = 1 := Subtype.ext (sub_eq_zero.mp hu).symm
    exact (inv_mul_eq_one.mp he).symm
  · intro h
    refine ⟨(v i)⁻¹,?_⟩
    rw [p4Q2PZ37BGZ_gap]
    exact Finset.sum_eq_zero (fun l _ => by rw [h l,inv_mul_cancel,one,sub_self])

theorem p4Q2PZ37BGZ_loop (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (i k : Ix) (U : Cfg) :
    En (Six U p j i) (Six U p j k) ≤ 2*(WE (p i) U + WE (p k) U) := by
  have hit (l : Ix) : chi (IH U (p l)) = chi (U e * Six U p j l) := by
    have ht := p4Q2PZ37BGL_face U (p l) (j l) (U e)
    rw [congrFun chart.2.2 l,show Put U e (U e) = U by
      funext t; by_cases he : t = e <;> simp [he]] at ht
    exact ht
  change _ ≤ 2*((1 - chi (IH U (p i))) + (1 - chi (IH U (p k))))
  rw [hit i,hit k]
  exact p4Q2PZ37BGZ_pair (Six U p j) i k (U e)

theorem p4Q2PZ37BGZ_wilson (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j) (i : Ix) :
    (∫ U, ∑ l : Ix, WE (p l) U ∂μ) ≤
      (∫ U, AnchorZ (Six U p j) i ∂μ) + ErrZ b := by
  let x := fun U => (Six U p j i)⁻¹
  have cs (l : Ix) : Continuous (fun U => Six U p j l) := p4Q2PZ37BGM_cont (p l) (j l)
  have eq (U : Cfg) : GapY (Six U p j) (x U) = ∑ l : Ix, En (Six U p j i) (Six U p j l) := by
    rw [Finset.sum_sub_distrib,show (∑ _i : Ix, (1 : ℝ)) = 6 by norm_num [Fintype.card_prod]]
  have cx : Continuous (fun U => GapY (Six U p j) (x U)) := by
    simp_rw [eq]
    exact continuous_finset_sum _ fun l _ => continuous_const.sub
      (p4Q2PZ37AWJ_char_cont.comp ((cs i).inv.mul (cs l)))
  have z := p4Q2PZ37BGX_weak b (by linarith) μ hi e p j chart
    (fun U => GapY (Six U p j) (x U) + 6*(1/b)) (cx.add continuous_const) (KZ b)
    (fun U => p4Q2PZ37BGZ_cap b hb _ _)
  have ix := cx.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  rw [integral_add ix (integrable_const _),integral_const,probReal_univ,one_smul] at z
  simp_rw [eq] at z
  exact z.trans_eq (by ring)

theorem p4Q2PZ37BGZ_Q (b : ℝ) (hb : 1 ≤ b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (j i k : Ix) :
    Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤
      128*((∫ U, AnchorZ (Six U Fan Slot) j ∂μ) + ErrZ b) := by
  have z := p4Q2PZ37BGZ_wilson b hb μ hi RootE Fan Slot p4Q2PZ37BGO_chart j
  have int (l : Ix) : Integrable (WE (Fan l)) μ := by
    have hc : Continuous (WE (Fan l)) := continuous_const.sub
      (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (Fan l)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bd (l : Ix) := le_trans (integral_mono (int l)
    (integrable_finset_sum _ (fun r _ => int r))
    (show WE (Fan l) ≤ fun U => ∑ r : Ix, WE (Fan r) U from fun U =>
      Finset.single_le_sum (f := fun r => WE (Fan r) U)
        (fun r _ => sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _)))
        (Finset.mem_univ l))) z
  by_cases ne : i = k
  · subst k
    have h := (integral_nonneg (μ := μ) (f := WE (Fan i)) (fun _ =>
      sub_nonneg.mpr ((le_abs_self _).trans (p4Q2PZ37AWJ_char_abs _)))).trans (bd i)
    simp only [sub_self,Finset.sum_const_zero,zero_pow (by decide : 2 ≠ 0),integral_zero]
    exact mul_nonneg (by norm_num) h
  exact (p4Q2PZ37BGT_cov μ RootE Fan Slot p4Q2PZ37BGO_chart i k ne 0 _ (bd i) (bd k)).1

theorem p4Q2PZ37BGZ_balance (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (T : Cfg → Cfg) (ht : Continuous T) (w : Obs)
    (g : Cfg → ℝ) (sym : ∀ U, g (T U) = g U) (r : ℝ)
    (dev : ∀ U, |w U * IW b D U - g U| ≤ r * IW b D U)
    (back : ∀ U, |w (T U) * IW b D (T U) - g (T U)| ≤ r * IW b D U) :
    Mom μ (fun U => w U - w (T U) * RatioX b D T U) ≤ (2*r)^2 := by
  have cr := (p4Q2PZ37BGX_ratio b D T ht).1
  refine p4Q2PZ37BGX_moment μ _ (w.continuous.sub ((w.continuous.comp ht).mul cr)) _ (fun U => ?_)
  have hp : 0 < IW b D U := Real.exp_pos _
  have h := back U
  rw [sym] at h
  have d := dev U
  apply le_of_mul_le_mul_right _ hp
  change |w U - w (T U) * (IW b D (T U) / IW b D U)| * IW b D U ≤ 2*r*IW b D U
  have ab (x : ℝ) : |x| * IW b D U = |x * IW b D U| := by rw [abs_mul,abs_of_pos hp]
  rw [ab,sub_mul,mul_assoc (w (T U)),div_mul_cancel₀ _ hp.ne']
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp d).1,(abs_le.mp h).2],
    by linarith only [(abs_le.mp d).2,(abs_le.mp h).1]⟩

theorem p4Q2PZ37BGZ_near (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (hb : 1 ≤ β) (j₀ : Ix)
    (s : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (L : KeysX → ℝ) (hl : ∀ q, 0 ≤ L q)
    (control : ∀ q : KeysX, ∃ T : Cfg → Cfg, GoodV (DomV q.1 q.2) T ∧
      (∀ U, DeltaE (Six (T U) Fan Slot) q.1 q.2 = -DeltaE (Six U Fan Slot) q.1 q.2) ∧
      Mom μ (fun U => GroupX s p w q U - GroupX s p w q (T U) * RatioX β (DomV q.1 q.2) T U) *
        (128*((∫ U, AnchorZ (Six U Fan Slot) j₀ ∂μ) + ErrZ β)) ≤ 4*a^2*(L q*u)^2) :
    |∑ n ∈ s, TermX μ (p n).1 (p n).2 (w n)| ≤ a*(∑ q, L q)*u := by
  rw [p4Q2PZ37BGX_pairs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show a*(∑ q, L q)*u = ∑ q, a*(L q)*u by
    rw [Finset.mul_sum,Finset.sum_mul]]
  refine Finset.sum_le_sum fun q _ => ?_
  obtain ⟨T,ht,anti,v⟩ := control q
  have z := (p4Q2PZ37BGY_tilt β μ hi q.1 q.2 T ht anti (GroupX s p w q)).2
  have h := z.trans ((mul_le_mul_of_nonneg_left (p4Q2PZ37BGZ_Q β hb μ hi j₀ q.1 q.2)
    (integral_nonneg (fun _ => sq_nonneg _))).trans v)
  have hp := hl q
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [h]

theorem p4Q2PZ37BGZ_row (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (hb : 1 ≤ β) (j₀ : Ix)
    (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX)
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, DecayX l i m a ≤ a → |F l| ≤ C * Real.exp (-((2*m)*a)*DistX l i))
    (near : ∀ l ∈ s, a < DecayX l i m a →
      ∃ (t : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (L : KeysX → ℝ) (R H : ℝ),
        (∑ k ∈ s, if b k = l then F k else 0) = (∑ n ∈ t, TermX μ (p n).1 (p n).2 (w n)) + R ∧
        (∀ q, 0 ≤ L q) ∧
        (∀ q : KeysX, ∃ T : Cfg → Cfg, GoodV (DomV q.1 q.2) T ∧
          (∀ U, DeltaE (Six (T U) Fan Slot) q.1 q.2 = -DeltaE (Six U Fan Slot) q.1 q.2) ∧
          Mom μ (fun U => GroupX t p w q U - GroupX t p w q (T U) * RatioX β (DomV q.1 q.2) T U) *
            (128*((∫ U, AnchorZ (Six U Fan Slot) j₀ ∂μ) + ErrZ β)) ≤ 4*a^2*(L q*DecayX l i m a)^2) ∧
        |R| ≤ a*H*DecayX l i m a ∧ (∑ q, L q) + H ≤ C)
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
      have z := p4Q2PZ37BGZ_near β μ hi hb j₀ t p w a (DecayX l i m a) ha.le (Real.exp_pos _).le L hl' control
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


theorem p4Q2PZ37BGZ_uniform (β : ℕ → ℝ) (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (hi : ∀ n, ∀ S : Finset IE, SK (β n) S ∘ₘ μ n = μ n)
    (hb : ∀ n, 1 ≤ β n) (j₀ : Ix) (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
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
            GroupX t p w q (T U) * RatioX (β n) (DomV q.1 q.2) T U) *
            (128*((∫ U, AnchorZ (Six U Fan Slot) j₀ ∂(μ n)) + ErrZ (β n))) ≤ 4*(a n)^2*(L q*DecayX l (i n) m (a n))^2) ∧
        |R| ≤ a n*H*DecayX l (i n) m (a n) ∧ (∑ q, L q) + H ≤ C)
    (far : ∀ n, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n → ∀ k ∈ s n, b n k = l ↔ k = l) :
    (∀ n, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
    Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have bd (n : ℕ) := p4Q2PZ37BGZ_row (β n) (μ n) (hi n) (hb n) j₀ (s n) (i n) (F n) (b n) (a n) m C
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

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_chord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_grid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_volume
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_cap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_min
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_anchor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_iff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_loop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_Q
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_balance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGZ_uniform
