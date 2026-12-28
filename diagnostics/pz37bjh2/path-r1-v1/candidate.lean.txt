import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLocalIncidenceSignedWilsonV1_PZ37BJG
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
local instance bjhProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BJH_finite {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    [CompleteSpace H] (F : Finset ℕ) (x : H)
    (orth : ∀ y, (∀ i ∈ F, P i y = y) → ⟪y,x⟫_ℝ = 0) :
    x ∈ closure (Set.range (fun v : H => ∑ i ∈ F, (v-P i v))) := by
  let A : H →ₗ[ℝ] H := ∑ i ∈ F, (LinearMap.id - P i)
  have app (v : H) : A v = ∑ i ∈ F, (v-P i v) := by
    simp only [A,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.id_apply]
  have eq : (fun v : H => ∑ i ∈ F, (v-P i v)) = ⇑A := funext fun v => (app v).symm
  rw [eq]
  change x ∈ (LinearMap.range A).topologicalClosure
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  apply orth y
  have e := (Submodule.mem_orthogonal _ _).mp hy (A y) ⟨y,rfl⟩
  rw [app,sum_inner] at e
  have z : (∑ i ∈ F, ‖y-P i y‖^2) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) e
    intro i _
    have a : ⟪y-P i y,P i y⟫_ℝ = 0 := by
      rw [← sym,map_sub,idem,sub_self,inner_zero_left]
    rw [← real_inner_self_eq_norm_sq,inner_sub_right,a,sub_zero]
  intro i hi
  have a := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖y-P j y‖)).mp z i hi
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp a))).symm

theorem p4Q2PZ37BJH_dense {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    [CompleteSpace H] (x : H) (orth : ∀ y, (∀ i, P i y = y) → ⟪y,x⟫_ℝ = 0) :
    x ∈ closure {u : H | ∃ (n : ℕ) (v : H), (∑ i ∈ Finset.range n, (v-P i v)) = u} := by
  obtain ⟨q,_,lim,_,test,_,_⟩ := p4Q2PZ37BJE_layers P sym idem (fun i => i) x orth
  have t : Tendsto (fun n => x-q n) atTop (𝓝 x) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub lim
  refine isClosed_closure.mem_of_tendsto t (Eventually.of_forall fun n => ?_)
  refine closure_mono ?_ (p4Q2PZ37BJH_finite P sym idem (Finset.range n) (x-q n)
    (fun y h => test n y (fun i hi => h i (Finset.mem_range.mpr hi))))
  rintro _ ⟨v,rfl⟩
  exact ⟨n,v,rfl⟩

theorem p4Q2PZ37BJH_dual {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    (x v : H) (F : Finset ℕ) (δ : ℝ) (pos : 0 < δ)
    (angle : δ*(∑ i ∈ F, ‖v-P i v‖^2) ≤ ‖∑ i ∈ F, (v-P i v)‖^2) :
    2*δ*⟪x,∑ i ∈ F, (v-P i v)⟫_ℝ ≤ (∑ i ∈ F, ‖x-P i x‖^2) + δ*‖∑ i ∈ F, (v-P i v)‖^2 := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left angle pos.le))
  rw [inner_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have a : ⟪P i x,v-P i v⟫_ℝ = 0 := by
    rw [sym,map_sub,idem,sub_self,inner_zero_right]
  have b := sq_nonneg ‖(x-P i x)-δ • (v-P i v)‖
  rw [norm_sub_sq_real,inner_smul_right,inner_sub_left,a,sub_zero,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs] at b
  linarith only [b]

theorem p4Q2PZ37BJH_gap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    [CompleteSpace H] (x : H) (orth : ∀ y, (∀ i, P i y = y) → ⟪y,x⟫_ℝ = 0)
    (δ : ℝ) (pos : 0 < δ)
    (angle : ∀ (n : ℕ) (v : H), δ*(∑ i ∈ Finset.range n, ‖v-P i v‖^2) ≤
      ‖∑ i ∈ Finset.range n, (v-P i v)‖^2)
    (M : ℝ) (cap : ∀ F : Finset ℕ, (∑ i ∈ F, ‖x-P i x‖^2) ≤ M) : δ*‖x‖^2 ≤ M := by
  let S := {u : H | 2*δ*⟪x,u⟫_ℝ ≤ M + δ*‖u‖^2}
  have closed : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have h : x ∈ S := by
    refine closure_minimal ?_ closed (p4Q2PZ37BJH_dense P sym idem x orth)
    rintro _ ⟨n,v,rfl⟩
    exact (p4Q2PZ37BJH_dual P sym idem x v _ δ pos (angle n v)).trans
      (add_le_add (cap _) le_rfl)
  change 2*δ*⟪x,x⟫_ℝ ≤ M + δ*‖x‖^2 at h
  rw [real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem p4Q2PZ37BJH_budget {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : Finset ℕ) (r : ℕ → H) (δ : ℝ) (w : ℕ → ℕ → ℝ)
    (rows : ∀ i ∈ F, (∑ j ∈ F, w i j) ≤ 1-δ)
    (diag : ∀ i ∈ F, 0 ≤ w i i)
    (loss : ∀ i ∈ F, ∀ j ∈ F, i ≠ j →
      -(w i j * ‖r i‖^2 + w j i * ‖r j‖^2) ≤ 2*⟪r i,r j⟫_ℝ) :
    δ*(∑ i ∈ F, ‖r i‖^2) ≤ ‖∑ i ∈ F, r i‖^2 := by
  let a := fun i j => w i j * ‖r i‖^2
  have cap : (∑ i ∈ F, ∑ j ∈ F, a i j) ≤ (1-δ)*(∑ i ∈ F, ‖r i‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    unfold a
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (rows i hi) (sq_nonneg _)
  have h : (∑ i ∈ F, 2*‖r i‖^2) ≤ ∑ i ∈ F, ∑ j ∈ F,
      (2*⟪r i,r j⟫_ℝ + a i j + a j i) := by
    apply Finset.sum_le_sum
    intro i hi
    have eq : 2*‖r i‖^2 = ∑ j ∈ F, if i = j then 2*‖r j‖^2 else 0 := by simp [hi]
    rw [eq]
    apply Finset.sum_le_sum
    intro j hj
    split_ifs with e
    · subst j
      rw [real_inner_self_eq_norm_sq]
      have t : 0 ≤ a i i := mul_nonneg (diag i hi) (sq_nonneg _)
      linarith only [t]
    · unfold a
      linarith only [loss i hi j hj e]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← inner_sum,← sum_inner,
    real_inner_self_eq_norm_sq] at h
  have e : (∑ i ∈ F, ∑ j ∈ F, a j i) = ∑ i ∈ F, ∑ j ∈ F, a i j := Finset.sum_comm
  rw [e] at h
  linarith only [cap,h]

theorem p4Q2PZ37BJH_near {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    (z : ℕ → Site)
    (comm : ∀ i j, z i 0 ≠ z j 0 ∨ FarE (z i) (z j) ∨ ColorE (z i) = ColorE (z j) →
      ∀ y, P i (P j y) = P j (P i y))
    (F : Finset ℕ) (v : H) (δ : ℝ)
    (w : ℕ → ℕ → ℝ)
    (nn : ∀ i j, 0 ≤ w i j)
    (rows : ∀ i ∈ F, (∑ j ∈ F, w i j) ≤ 1-δ)
    (loss : ∀ i ∈ F, ∀ j ∈ F, z i 0 = z j 0 → ¬ FarE (z i) (z j) →
      ColorE (z i) ≠ ColorE (z j) →
      -(w i j * ‖v-P i v‖^2 + w j i * ‖v-P j v‖^2) ≤ 2*⟪v-P i v,v-P j v⟫_ℝ) :
    δ*(∑ i ∈ F, ‖v-P i v‖^2) ≤ ‖∑ i ∈ F, (v-P i v)‖^2 := by
  refine p4Q2PZ37BJH_budget F (fun i => v-P i v) δ w rows (fun i _ => nn i i) ?_
  intro i hi j hj _
  by_cases h : z i 0 ≠ z j 0 ∨ FarE (z i) (z j) ∨ ColorE (z i) = ColorE (z j)
  · rw [p4Q2PZ37BJG_positive P sym idem i j (comm i j h) v]
    exact le_trans (neg_nonpos.mpr (add_nonneg (mul_nonneg (nn i j) (sq_nonneg _))
      (mul_nonneg (nn j i) (sq_nonneg _)))) (by positivity)
  exact loss i hi j hj (by by_contra t; exact h (Or.inl t))
    (fun t => h (Or.inr (Or.inl t))) (fun t => h (Or.inr (Or.inr t)))

theorem p4Q2PZ37BJH_actual (b : ℝ) (hb : |b| < 1/72) (μ : Measure Cfg) [IsProbabilityMeasure μ]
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
        ∃ z : ℕ → Site, (∀ i, T i = JumpZ (z i) A) ∧
        (∀ i j, z i 0 ≠ z j 0 ∨ FarE (z i) (z j) ∨ ColorE (z i) = ColorE (z j) →
          ∀ x, P i (P j x) = P j (P i x)) ∧
        ∀ x : Lp ℝ 2 μ, condExpL2 ℝ ℝ m.property x = 0 →
        x ∈ closure {u : Lp ℝ 2 μ | ∃ (n : ℕ) (v : Lp ℝ 2 μ),
          (∑ i ∈ Finset.range n, (v-P i v)) = u} ∧
        ∀ δ : ℝ, 0 < δ →
          (∀ (n : ℕ) (v : Lp ℝ 2 μ), ∃ w : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ w i j) ∧
            (∀ i ∈ Finset.range n, (∑ j ∈ Finset.range n, w i j) ≤ 1-δ) ∧
            ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, z i 0 = z j 0 → ¬ FarE (z i) (z j) →
              ColorE (z i) ≠ ColorE (z j) →
              -(w i j * ‖v-P i v‖^2 + w j i * ‖v-P j v‖^2) ≤ 2*⟪v-P i v,v-P j v⟫_ℝ) →
          ∀ M : ℝ, (∀ F : Finset ℕ, (∑ i ∈ F, ‖x-P i x‖^2) ≤ M) → δ*‖x‖^2 ≤ M := by
  obtain ⟨m,A,D,T,space,ha,act,good,inv,cover,only,P,rep,z,ez,comm,layers⟩ :=
    p4Q2PZ37BJE_actual b hb μ hi
  obtain ⟨R,r,idem,sym,_⟩ := p4Q2PZ37BIE_family b μ hi D T good inv
  have eq : R = P := by
    funext i
    apply LinearMap.ext
    intro y
    exact Lp.ext ((r i y).trans (rep i y).symm)
  subst R
  refine ⟨m,A,D,T,space,ha,act,good,inv,cover,only,P,rep,z,ez,comm,?_⟩
  intro x hx
  obtain ⟨q,_,lim,_,test,_,_⟩ := layers x hx
  have orth (y : Lp ℝ 2 μ) (fy : ∀ i, P i y = y) : ⟪y,x⟫_ℝ = 0 := by
    have t : Tendsto (fun n => x-q n) atTop (𝓝 x) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub lim
    have e : Tendsto (fun n => ⟪y,x-q n⟫_ℝ) atTop (𝓝 ⟪y,x⟫_ℝ) :=
      (tendsto_const_nhds (x := y)).inner t
    have zero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    exact tendsto_nhds_unique e (zero.congr
      (fun n => (test n y (fun i _ => fy i)).symm))
  refine ⟨p4Q2PZ37BJH_dense P sym idem x orth,?_⟩
  intro δ pos data
  apply p4Q2PZ37BJH_gap P sym idem x orth δ pos
  intro n v
  obtain ⟨w,nn,rows,loss⟩ := data n v
  exact p4Q2PZ37BJH_near P sym idem z comm _ v δ w nn rows loss

theorem p4Q2PZ37BJH_moment (i j n : ℕ) :
    (∏ k ∈ Finset.range n, ((i:ℂ)+k+j+2)) * (∫ g, Mv (i+n) j g ∂DH) =
    (∏ k ∈ Finset.range n, ((i:ℂ)+k+1)) * (∫ g, Mv i j g ∂DH) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (p4Q2PZ37BIZ_ladder (i+n) j).1
    push_cast at h
    rw [Finset.prod_range_succ,Finset.prod_range_succ,← Nat.add_assoc i n 1,mul_assoc,h]
    rw [← mul_assoc,mul_comm (∏ k ∈ Finset.range n, ((i:ℂ)+k+j+2)),mul_assoc,ih]
    ring

theorem p4Q2PZ37BJH_series (b : ℝ) (D : Finset IE) (U : ℕ → Cfg)
    (c : ℕ → ℕ → ℝ) (S W : ℝ)
    (lim : Tendsto (fun n => ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i j *
      (IW b D (U i)*(1-2/(1+IW b D (U j)/IW b D (U i))))) atTop (𝓝 S))
    (cap : ∀ n : ℕ, (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (|c i j| * ((IW b D (U j)-IW b D (U i))^2/(IW b D (U j)+IW b D (U i))) +
       |c j i-c i j| * |IW b D (U j)*(1-2/(1+IW b D (U i)/IW b D (U j)))|)) ≤ W) :
    2*|S| ≤ W := by
  exact le_of_tendsto (lim.abs.const_mul 2) (Eventually.of_forall fun n =>
    (p4Q2PZ37BJG_signed b (Finset.range n) D U c).trans (cap n))

theorem p4Q2PZ37BJH_tuned (a F : ℕ → ℝ) (b : ℕ → ℝ) (C E q : ℝ)
    (ha : ∀ n, 0 < a n) (hc : 0 ≤ C) (hq : 0 ≤ q) (small : 6*q < 1)
    (data : ∀ᶠ n in atTop, ∃ (u : ℕ → ℝ) (v : ℕ → Fin 6 → ℝ) (d L k N : ℕ) (r : ℝ)
        (S : ℝ) (D : Finset IE) (U : ℕ → Cfg) (c : ℕ → ℕ → ℝ) (W : ℝ),
      u 0 ≤ E ∧ 0 ≤ E ∧ (∀ m, u (m+1) ≤ ∑ j, v m j) ∧
      (∀ m j, v m j ≤ q*u m) ∧ (6*q)^d ≤ a n*(1-6*q) ∧
      (k:ℝ)*Real.log 4 + Real.log (1/a n) ≤ N*r ∧
      (∀ l : ℕ, (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, (|c i j| * ((IW (b n) D (U j)-IW (b n) D (U i))^2/
        (IW (b n) D (U j)+IW (b n) D (U i))) + |c j i-c i j| *
        |IW (b n) D (U j)*(1-2/(1+IW (b n) D (U i)/IW (b n) D (U j)))|)) ≤ W*6^k) ∧
      W ≤ 2*C*(2/3:ℝ)^k * Real.exp (-(N*r)) ∧
      Tendsto (fun l => ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, c i j * (IW (b n) D (U i)*
        (1-2/(1+IW (b n) D (U j)/IW (b n) D (U i))))) atTop (𝓝 S) ∧
      |F n - S| ≤ ∑ j ∈ Finset.range L, u (d+j)) :
    ∀ᶠ n in atTop, |F n| ≤ a n*(C+E) := by
  apply p4Q2PZ37BJE_tuned a F C E q ha hc hq small
  filter_upwards [data] with n h
  obtain ⟨u,v,d,L,k,N,r,S,D,U,c,W,h0,he,st,bd,far,cost,cap,rate,lim,rem⟩ := h
  refine ⟨u,v,d,L,k,N,r,h0,he,st,bd,far,cost,?_⟩
  have z := (p4Q2PZ37BJH_series (b n) D U c S _ lim cap).trans
    (mul_le_mul_of_nonneg_right rate (by positivity))
  have e : 2*C*(2/3:ℝ)^k * Real.exp (-(N*r)) * 6^k = 2*(C*((4:ℝ)^k*Real.exp (-(N*r)))) := by
    rw [show (4:ℝ)^k = 6^k*(2/3:ℝ)^k by rw [← mul_pow]; norm_num]
    ring
  rw [e] at z
  have sub := (abs_sub_abs_le_abs_sub _ _).trans rem
  linarith only [sub,z]

theorem p4Q2PZ37BJH_incidence (z : Site) (F : Finset Site)
    (near : ∀ w ∈ F, z 0 = w 0 ∧ ¬ FarE z w ∧ ColorE z ≠ ColorE w) :
    F.card ≤ 342 := by
  let code := fun w : Site => fun d : Fin 3 => Fin.ofNat 7 (w d.succ - z d.succ + 3).toNat
  have inj : Set.InjOn code (↑(insert z F) : Set Site) := by
    have h (w : Site) (hw : w ∈ (↑(insert z F) : Set Site)) :
        z 0 = w 0 ∧ ∀ d : Fin 4, ¬ (z d+3 < w d ∨ w d+3 < z d) := by
      rcases Finset.mem_insert.mp hw with rfl|a
      · exact ⟨rfl,fun d => by omega⟩
      exact ⟨(near w a).1,fun d t => (near w a).2.1 ⟨d,t⟩⟩
    intro u hu v hv eq
    obtain ⟨a,b⟩ := h u hu
    obtain ⟨c,e⟩ := h v hv
    funext d
    refine Fin.cases (motive := fun i => u i = v i) (a.symm.trans c) ?_ d
    intro i
    have r := congrArg Fin.val (congrFun eq i)
    change (u i.succ - z i.succ + 3).toNat % 7 = (v i.succ - z i.succ + 3).toNat % 7 at r
    specialize b i.succ
    specialize e i.succ
    omega
  have count := Finset.card_le_univ ((insert z F).image code)
  rw [Finset.card_image_of_injOn inj,Finset.card_insert_of_notMem
    (show z ∉ F from fun h => (near z h).2.2 rfl)] at count
  have size : Fintype.card (Fin 3 → Fin 7) = 343 := by simp
  rw [size] at count
  omega

theorem p4Q2PZ37BJH_count (z : ℕ → Site) (F : Finset ℕ) (i : ℕ)
    (inj : Set.InjOn z (↑F : Set ℕ)) :
    (F.filter (fun j => z i 0 = z j 0 ∧ ¬ FarE (z i) (z j) ∧
      ColorE (z i) ≠ ColorE (z j))).card ≤ 342 := by
  let N := F.filter (fun j => z i 0 = z j 0 ∧ ¬ FarE (z i) (z j) ∧
    ColorE (z i) ≠ ColorE (z j))
  have h : Set.InjOn z (↑N : Set ℕ) := inj.mono (fun _ h => (Finset.mem_filter.mp h).1)
  change N.card ≤ 342
  rw [← Finset.card_image_of_injOn h]
  apply p4Q2PZ37BJH_incidence (z i)
  intro w hw
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
  exact (Finset.mem_filter.mp hj).2

theorem p4Q2PZ37BJH_uniform {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : ℕ → H →ₗ[ℝ] H) (sym : ∀ i f g, ⟪P i f,g⟫_ℝ = ⟪f,P i g⟫_ℝ)
    (idem : ∀ i z, P i (P i z) = P i z)
    (z : ℕ → Site)
    (comm : ∀ i j, z i 0 ≠ z j 0 ∨ FarE (z i) (z j) ∨ ColorE (z i) = ColorE (z j) →
      ∀ y, P i (P j y) = P j (P i y))
    (F : Finset ℕ) (v : H) (inj : Set.InjOn z (↑F : Set ℕ))
    (κ : ℝ) (nn : 0 ≤ κ) (small : 342*κ < 1)
    (loss : ∀ i ∈ F, ∀ j ∈ F, z i 0 = z j 0 → ¬ FarE (z i) (z j) →
      ColorE (z i) ≠ ColorE (z j) →
      -(κ * ‖v-P i v‖^2 + κ * ‖v-P j v‖^2) ≤ 2*⟪v-P i v,v-P j v⟫_ℝ) :
    0 < 1-342*κ ∧ (1-342*κ)*(∑ i ∈ F, ‖v-P i v‖^2) ≤ ‖∑ i ∈ F, (v-P i v)‖^2 := by
  let N := fun i j => z i 0 = z j 0 ∧ ¬ FarE (z i) (z j) ∧ ColorE (z i) ≠ ColorE (z j)
  refine ⟨sub_pos.mpr small,p4Q2PZ37BJH_near P sym idem z comm F v _
    (fun i j => if N i j then κ else 0) ?_ ?_ ?_⟩
  · intro i j
    change 0 ≤ (if N i j then κ else 0)
    split_ifs
    · exact nn
    · exact le_rfl
  · intro i _
    have c : ((F.filter (N i)).card : ℝ) ≤ 342 := by
      exact_mod_cast p4Q2PZ37BJH_count z F i inj
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,sub_sub_cancel]
    exact mul_le_mul_of_nonneg_right c nn
  · intro i hi j hj t f e
    have a : N i j := ⟨t,f,e⟩
    have b : N j i := ⟨t.symm,fun ⟨d,h⟩ => f ⟨d,h.elim Or.inr Or.inl⟩,Ne.symm e⟩
    simp only [if_pos a,if_pos b]
    exact loss i hi j hj t f e


end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_actual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_tuned
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_incidence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BJH_uniform
