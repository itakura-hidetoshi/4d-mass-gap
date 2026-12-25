import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralExchangeAntisymmetryTwoFaceFloorV5_PZ37BGW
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
local instance bgxProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BGX_correct (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k)
    (ε : ℝ) (he : ε ≤ 1)
    (hi' : (∫ U, WE (Fan i) U ∂μ) ≤ ε) (hk : (∫ U, WE (Fan k) U ∂μ) ≤ ε) :
    Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤
      128*ε - 64*ε^2 - 4*Real.exp (-(12*|b|)) := by
  have z := p4Q2PZ37BGV_cov μ RootE Fan Slot p4Q2PZ37BGO_chart i k ne ε he hi' hk
  have h := p4Q2PZ37BGW_floor b μ hi i k ne ε
  dsimp only at z h
  linarith only [z,h]

theorem p4Q2PZ37BGX_ratio (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) (ht : Continuous T) :
    Continuous (RatioX b D T) ∧ ∀ U, 0 < RatioX b D T U := by
  have hw := p4Q2PZ37AYF_weight_cont b D
  exact ⟨(hw.comp ht).div hw (fun _ => (Real.exp_pos _).ne'),
    fun _ => div_pos (Real.exp_pos _) (Real.exp_pos _)⟩

theorem p4Q2PZ37BGX_change (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : Continuous T)
    (lift : ∀ A : Cfg, ∃ S : (↥D → G) → (↥D → G),
      MeasurePreserving S (HaarU D) (HaarU D) ∧ ∀ x, T (Patch D A x) = Patch D A (S x))
    (f : Obs) :
    (∫ U, f (T U) * RatioX b D T U ∂μ) = ∫ U, f U ∂μ := by
  have dlr (g : Cfg → ℝ) (hg : Continuous g) :
      Integrable (fun U => ∫ V, g V ∂Single b D U) μ ∧
      (∫ V, g V ∂μ) = ∫ U, ∫ V, g V ∂Single b D U ∂μ := by
    have h := p4Q2PZ37BBZ_integrate b D μ g
      (by rw [hi D]; exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hi D] at h
    exact h
  have cf : Continuous (fun U => f (T U) * RatioX b D T U) := (f.continuous.comp ht).mul (p4Q2PZ37BGX_ratio b D T ht).1
  have hx := dlr _ cf
  have hy := dlr _ f.continuous
  rw [hx.2,hy.2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  obtain ⟨S,hS,hs⟩ := lift A
  have hp : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  let ν := (HaarU D).map (Patch D A)
  letI : IsProbabilityMeasure (HaarU D) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : ↥D => DH))
    infer_instance
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hp.measurable.aemeasurable
  have pres : MeasurePreserving T ν ν := by
    refine ⟨ht.measurable,?_⟩
    unfold ν
    rw [Measure.map_map ht.measurable hp.measurable,
      show T ∘ Patch D A = Patch D A ∘ S from funext hs,
      ← Measure.map_map hp.measurable hS.measurable,hS.map_eq]
  have avg (g : Cfg → ℝ) (hg : Continuous g) :
      Av D g A = ∫ V, g V ∂ν := by
    exact (integral_map_of_stronglyMeasurable (μ := HaarU D) hp.measurable hg.stronglyMeasurable).symm
  change (∫ V, f (T V) * RatioX b D T V ∂Single b D A) = (∫ V, f V ∂Single b D A)
  rw [p4Q2PZ37AYY_single_expectation b D A _ cf,
    p4Q2PZ37AYY_single_expectation b D A _ f.continuous]
  unfold p4Q2PZ37AYF_conditional
  have hw := p4Q2PZ37AYF_weight_cont b D
  have gx : Continuous (fun U => f (T U) * RatioX b D T U * IW b D U) := cf.mul hw
  have gy : Continuous (fun U => f U * IW b D U) := f.continuous.mul hw
  rw [avg _ gx,avg _ gy]
  have ee := integral_map_of_stronglyMeasurable (μ := ν) pres.measurable gy.stronglyMeasurable
  rw [pres.map_eq] at ee
  have identity (U : Cfg) : f (T U) * RatioX b D T U * IW b D U =
      f (T U) * IW b D (T U) := by
    rw [mul_assoc,div_mul_cancel₀ _ (show IW b D U ≠ 0 from (Real.exp_pos _).ne')]
  simp_rw [identity]
  exact congrArg (fun x : ℝ => x / Av D (IW b D) A) ee.symm

theorem p4Q2PZ37BGX_loss (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (f : Obs) (e : IE) :
    let z := Residual b f e
    (∫ U, (z (T U))^2 ∂μ) ≤ CostQ b μ f e + LossX b μ D T f e := by
  intro z
  let g : Obs := z*z
  have hz : CostQ b μ f e = ∫ U, g U ∂μ := p4Q2PZ37BCA_square μ z
  have h := p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 g
  have cr := (p4Q2PZ37BGX_ratio b D T ht.1).1
  have cg : Continuous (fun U => g (T U)) := g.continuous.comp ht.1
  have cs : Continuous (fun U => (z (T U))^2) := (z.continuous.comp ht.1).pow 2
  have ci : Continuous (fun U => max (1 - RatioX b D T U) 0 * (z (T U))^2) :=
    ((continuous_const.sub cr).max continuous_const).mul cs
  have int (u : Cfg → ℝ) (hu : Continuous u) : Integrable u μ :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ip : Integrable (fun U => g (T U) * RatioX b D T U) μ := int _ (cg.mul cr)
  rw [hz,← h]
  change _ ≤ (∫ U, g (T U) * RatioX b D T U ∂μ) +
    ∫ U, max (1 - RatioX b D T U) 0 * (z (T U))^2 ∂μ
  rw [← integral_add ip (int _ ci)]
  refine integral_mono (int _ cs) (ip.add (int _ ci)) (fun U => ?_)
  change (z (T U))^2 ≤ z (T U)*z (T U)*RatioX b D T U +
    max (1-RatioX b D T U) 0 * (z (T U))^2
  linarith only [mul_le_mul_of_nonneg_right (le_max_left (1-RatioX b D T U) 0)
    (sq_nonneg (z (T U)))]

theorem p4Q2PZ37BGX_step (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (f : Obs) (e : IE)
    (X Y : Cfg → Cfg) (hx : GoodV D X) (hy : GoodV D Y)
    (step : ∀ U, ∃ y : G, Y U = Put (X U) e y) :
    Mom μ (fun U => f (X U) - f (Y U)) ≤ BillX b μ D X Y f e := by
  let z := Residual b f e
  let g : Obs := z*z
  have bound (T : Cfg → Cfg) (ht : GoodV D T) :
      (∫ U, g (T U) ∂μ) ≤ CostQ b μ f e + LossX b μ D T f e := by
    have a : (fun U => g (T U)) = (fun U => (z (T U))^2) := by
      funext U
      exact (sq _).symm
    rw [a]
    exact p4Q2PZ37BGX_loss b μ hi D T ht f e
  have ix : Integrable (fun U => g (X U)) μ := (g.continuous.comp hx.1).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have iy : Integrable (fun U => g (Y U)) μ := (g.continuous.comp hy.1).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have il := ((f.continuous.comp hx.1).sub (f.continuous.comp hy.1)).pow 2
  have cmp : Mom μ (fun U => f (X U) - f (Y U)) ≤
      ∫ U, 2 * (g (X U) + g (Y U)) ∂μ := by
    refine integral_mono (il.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((ix.add iy).const_mul _) (fun U => ?_)
    obtain ⟨y,h⟩ := step U
    change (f (X U) - f (Y U))^2 ≤ 2 * ((f (X U) - CStep b f e (X U)) *
      (f (X U) - CStep b f e (X U)) + (f (Y U) - CStep b f e (Y U)) * (f (Y U) - CStep b f e (Y U)))
    rw [h,p4Q2PZ37BGT_common]
    nlinarith only [sq_nonneg (f (X U) + f (Put (X U) e y) - 2*CStep b f e (X U))]
  rw [integral_const_mul,integral_add ix iy] at cmp
  exact cmp.trans (by linarith only [bound X hx,bound Y hy])

theorem p4Q2PZ37BGX_triple (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (f : Obs)
    (a : IdxU) (ha : a ∈ PairsU i k) (X : Cfg → Cfg) (hx : GoodV (DomV i k) X) :
    ∃ P Q : Fin 3 → Cfg → Cfg, (∀ t, GoodV (DomV i k) (P t) ∧ GoodV (DomV i k) (Q t) ∧
      ∀ U, ∃ y, Q t U = Put (P t U) (LinkU i k (a,t)) y) ∧
      (∀ U, f (X U) - f (EndV i k a (X U)) = ∑ t, (f (P t U) - f (Q t U))) ∧
      Mom μ (fun U => f (X U) - f (EndV i k a (X U))) ≤
        3 * ∑ t : Fin 3, BillX b μ (DomV i k) (P t) (Q t) f (LinkU i k (a,t)) := by
  obtain ⟨he,hd,nd⟩ := p4Q2PZ37BGV_mem i k ne a ha
  let e := Arm a
  let d := Arm (MateU i k a)
  let c := MarkU i k e.2
  let Y := PairV e d FirstV ∘ X
  let Z := PairV e d (MidV c) ∘ Y
  let T := EndV i k a ∘ X
  obtain ⟨hy,hz,ht,s1,s2,s3,_⟩ := p4Q2PZ37BGV_block _ e d he hd nd c X hx
  let P : Fin 3 → Cfg → Cfg := ![X,Y,Z]
  let Q : Fin 3 → Cfg → Cfg := ![Y,Z,T]
  have cp : ∀ t, Continuous (P t) := by
    intro t
    fin_cases t
    · exact hx.1
    · exact hy.1
    · exact hz.1
  have cq : ∀ t, Continuous (Q t) := by
    intro t
    fin_cases t
    · exact hy.1
    · exact hz.1
    · exact ht.1
  have tel (U : Cfg) : f (X U) - f (T U) = ∑ t, (f (P t U) - f (Q t U)) := by
    rw [Fin.sum_univ_three]
    change f (X U) - f (T U) = f (X U) - f (Y U) + (f (Y U) - f (Z U)) + (f (Z U) - f (T U))
    ring
  have edges : ∀ t, GoodV (DomV i k) (P t) ∧ GoodV (DomV i k) (Q t) ∧
      ∀ U, ∃ y, Q t U = Put (P t U) (LinkU i k (a,t)) y := by
    intro t
    fin_cases t
    · exact ⟨hx,hy,s1⟩
    · exact ⟨hy,hz,s2⟩
    · exact ⟨hz,ht,s3⟩
  refine ⟨P,Q,edges,tel,?_⟩
  refine (p4Q2PZ37BGU_path Finset.univ μ f P Q cp cq _ ((f.continuous.comp hx.1).sub
    (f.continuous.comp ht.1)) tel).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro t _
  exact p4Q2PZ37BGX_step b μ hi _ f _ _ _ (edges t).1 (edges t).2.1 (edges t).2.2

theorem p4Q2PZ37BGX_path (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i k : Ix) (ne : i ≠ k) (f : Obs)
    (loc : Local FullT f) :
    ∃ P Q : IdxU → Fin 3 → Cfg → Cfg,
      (∀ a ∈ PairsU i k, ∀ t, GoodV (DomV i k) (P a t) ∧ GoodV (DomV i k) (Q a t) ∧
        ∀ U, ∃ y, Q a t U = Put (P a t U) (LinkU i k (a,t)) y) ∧
      (∀ U, f U - f (SwapV i k U) = ∑ a ∈ PairsU i k, ∑ t, (f (P a t U) - f (Q a t U))) ∧
      Mom μ (fun U => f U - f (SwapV i k U)) ≤
        ((StepsU i k).card : ℝ) * ∑ z ∈ StepsU i k,
          BillX b μ (DomV i k) (P z.1 z.2) (Q z.1 z.2) f (LinkU i k z) := by
  obtain ⟨F,X,Y,hf,ev,good,step,tel⟩ := p4Q2PZ37BGV_chain i k ne (PairsU i k) (Finset.Subset.refl _)
  have eq (U : Cfg) : f (F U) = f (SwapV i k U) := by
    apply loc
    intro l hl
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
    rw [ev]
    have cov := (p4Q2PZ37BGU_pairs i k ne).2.2.2.2.1 a
    by_cases h : MateU i k a = a
    · rw [if_neg (fun z => (Finset.mem_filter.mp (cov.mpr z)).2 h)]
      exact ((p4Q2PZ37BGU_signed i k ne a U).2 h).symm
    rw [if_pos (cov.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))]
  have data (a : IdxU) : ∃ P Q : Fin 3 → Cfg → Cfg, a ∈ PairsU i k →
      (∀ t, GoodV (DomV i k) (P t) ∧ GoodV (DomV i k) (Q t) ∧
        ∀ U, ∃ y, Q t U = Put (P t U) (LinkU i k (a,t)) y) ∧
      (∀ U, f (X a U) - f (Y a U) = ∑ t, (f (P t U) - f (Q t U))) ∧
      Mom μ (fun U => f (X a U) - f (Y a U)) ≤
        3 * ∑ t : Fin 3, BillX b μ (DomV i k) (P t) (Q t) f (LinkU i k (a,t)) := by
    by_cases ha : a ∈ PairsU i k
    · obtain ⟨P,Q,r⟩ := p4Q2PZ37BGX_triple b μ hi i k ne f a ha (X a) (good a).1
      refine ⟨P,Q,fun _ => ?_⟩
      rw [step a ha]
      exact r
    exact ⟨fun _ => id,fun _ => id,fun h => False.elim (ha h)⟩
  choose P Q h using data
  refine ⟨P,Q,fun a ha => (h a ha).1,?_,?_⟩
  · intro U
    rw [← eq U,tel f U]
    exact Finset.sum_congr rfl fun a ha => (h a ha).2.1 U
  have m := p4Q2PZ37BGU_path (PairsU i k) μ f X Y (fun a => (good a).1.1) (fun a => (good a).2.1)
    (fun U => f U - f (F U)) (f.continuous.sub (f.continuous.comp hf.1)) (tel f)
  simp_rw [eq] at m
  refine m.trans ?_
  change _ ≤ ((PairsU i k ×ˢ (Finset.univ : Finset (Fin 3))).card : ℝ) *
    ∑ t ∈ PairsU i k ×ˢ (Finset.univ : Finset (Fin 3)), BillX b μ (DomV i k) (P t.1 t.2) (Q t.1 t.2) f (LinkU i k t)
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
    Finset.sum_product,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  exact (h a ha).2.2

theorem p4Q2PZ37BGX_pressure (v : Ix → G) (b L : ℝ) (hL : Real.exp L ≤ Part v b) :
    (∫ y : G, (b * (6 - Pot v y)) * Wt v b y ∂DH) / Part v b ≤ 6*b - L := by
  obtain ⟨hc,_,_⟩ := p4Q2PZ37BGI_six v
  have hw : Continuous (Wt v b) := (continuous_const.mul hc).rexp
  have pos : 0 < Part v b := (Real.exp_pos _).trans_le hL
  have ct : Continuous (fun y => b * (6 - Pot v y) * Wt v b y) :=
    (continuous_const.mul (continuous_const.sub hc)).mul hw
  have iw := hw.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have it := ct.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have z : (∫ y : G, b*(6-Pot v y)*Wt v b y ∂DH) ≤
      ∫ y : G, (6*b-L-1)*Wt v b y + Real.exp L ∂DH := by
    refine integral_mono it ((iw.const_mul _).add (integrable_const _)) (fun y => ?_)
    change b*(6-Pot v y)*Wt v b y ≤ (6*b-L-1)*Wt v b y + Real.exp L
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (L-b*Pot v y))
      (show 0 ≤ Wt v b y from (Real.exp_pos _).le)
    have eq : Real.exp (L-b*Pot v y)*Wt v b y = Real.exp L := by
      rw [← Real.exp_add,sub_add_cancel]
    rw [eq] at e
    linarith only [e]
  rw [integral_add (iw.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at z
  apply (div_le_iff₀ pos).mpr
  exact z.trans (by linarith only [hL])

theorem p4Q2PZ37BGX_mass (v : Ix → G) (b δ K : ℝ) (hb : 0 ≤ b)
    (u : G → ℝ) (hu : Continuous u) (hn : ∀ y, 0 ≤ u y) (ht : ∀ y, u y ≤ 1)
    (near : ∀ y, 0 < u y → 6 - δ ≤ Pot v y)
    (mass : Real.exp (-K) ≤ ∫ y, u y ∂DH) :
    Real.exp (b*(6-δ)-K) ≤ Part v b := by
  obtain ⟨hc,_,_⟩ := p4Q2PZ37BGI_six v
  have hw : Continuous (Wt v b) := (continuous_const.mul hc).rexp
  have iw := hw.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have iu := hu.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  rw [sub_eq_add_neg,Real.exp_add]
  refine (mul_le_mul_of_nonneg_left mass (Real.exp_pos _).le).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (iu.const_mul _) iw fun y => ?_
  change Real.exp (b*(6-δ))*u y ≤ Real.exp (b*Pot v y)
  rcases (hn y).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact (Real.exp_pos _).le
  exact (mul_le_of_le_one_right (Real.exp_pos _).le (ht y)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (near y h) hb))

theorem p4Q2PZ37BGX_wilson (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j)
    (L : Cfg → ℝ) (cl : Continuous L) (hl : ∀ U, Real.exp (L U) ≤ Part (Six U p j) b) :
    b * (∫ U, ∑ i : Ix, WE (p i) U ∂μ) ≤ 6*b - ∫ U, L U ∂μ := by
  let f := fun U => b * ∑ i : Ix, WE (p i) U
  have cw (i : Ix) : Continuous (WE (p i)) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (p i)))
  have cf : Continuous f := continuous_const.mul (continuous_finset_sum _ (fun i _ => cw i))
  have h := p4Q2PZ37BBZ_integrate b {e} μ f
    (by rw [hi {e}]; exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hi {e}] at h
  have il := cl.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have z : (∫ U, f U ∂μ) ≤ ∫ U, 6*b - L U ∂μ := by
    rw [h.2]
    refine integral_mono h.1 ((integrable_const _).sub il) (fun U => ?_)
    change (∫ V, f V ∂(SK b {e} U)) ≤ 6*b - L U
    rw [p4Q2PZ37BGL_kernel e p j chart U b f cf]
    have eq (y : G) : f (Put U e y) = b * (6 - Pot (Six U p j) y) := by
      have hit (i : Ix) : chi (IH (Put U e y) (p i)) = chi (y * Six U p j i) := by
        have ht := p4Q2PZ37BGL_face U (p i) (j i) y
        rwa [congrFun chart.2.2 i] at ht
      unfold f
      simp_rw [hit]
      rw [Finset.sum_sub_distrib,show (∑ _i : Ix, (1 : ℝ)) = 6 by norm_num [Fintype.card_prod]]
    simp_rw [eq]
    exact p4Q2PZ37BGX_pressure _ b _ (hl U)
  rw [integral_sub (integrable_const _) il,integral_const,probReal_univ,one_smul] at z
  unfold f at z
  rw [integral_const_mul] at z
  exact z

theorem p4Q2PZ37BGX_weak (b : ℝ) (hb : 0 < b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j)
    (δ : Cfg → ℝ) (cd : Continuous δ) (K : ℝ)
    (mass : ∀ U, ∃ u : G → ℝ, Continuous u ∧ (∀ y, 0 ≤ u y) ∧ (∀ y, u y ≤ 1) ∧
      (∀ y, 0 < u y → 6 - δ U ≤ Pot (Six U p j) y) ∧ Real.exp (-K) ≤ ∫ y, u y ∂DH) :
    (∫ U, ∑ i : Ix, WE (p i) U ∂μ) ≤ (∫ U, δ U ∂μ) + K/b := by
  have h := p4Q2PZ37BGX_wilson b μ hi e p j chart (fun U => b*(6-δ U)-K)
    ((continuous_const.mul (continuous_const.sub cd)).sub continuous_const)
    (fun U => by
      obtain ⟨u,hu,hn,ht,h,m⟩ := mass U
      exact p4Q2PZ37BGX_mass _ b _ K hb.le u hu hn ht h m)
  have idel := cd.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ii : Integrable (fun U => 6 - δ U) μ := (integrable_const _).sub idel
  rw [integral_sub (ii.const_mul b) (integrable_const K),integral_const_mul,
    integral_sub (integrable_const _) idel,integral_const,integral_const,probReal_univ,
    one_smul,one_smul] at h
  apply le_of_mul_le_mul_left _ hb
  rw [mul_add,mul_div_cancel₀ _ hb.ne']
  linarith only [h]

theorem p4Q2PZ37BGX_pairs (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) :
    (∑ n ∈ s, TermX μ (p n).1 (p n).2 (w n)) =
      ∑ q : KeysX, ∫ U, (GroupX s p w q) U * DeltaE (Six U Fan Slot) q.1 q.2 ∂μ := by
  have one (q : KeysX) :
      (∑ n ∈ SubX s p q, TermX μ (p n).1 (p n).2 (w n)) =
        ∫ U, (GroupX s p w q) U * DeltaE (Six U Fan Slot) q.1 q.2 ∂μ := by
    calc
      _ = ∑ n ∈ SubX s p q, TermX μ q.1 q.2 (w n) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [(Finset.mem_filter.mp hn).2]
      _ = ∫ U, (∑ n ∈ SubX s p q, w n U) * DeltaE (Six U Fan Slot) q.1 q.2 ∂μ :=
        p4Q2PZ37BGW_block _ μ q.1 q.2 w
      _ = _ := by simp only [ContinuousMap.sum_apply]
  simp_rw [← one]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem p4Q2PZ37BGX_moment (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (g : Cfg → ℝ) (cg : Continuous g) (r : ℝ) (hr : ∀ U, |g U| ≤ r) :
    Mom μ g ≤ r^2 := by
  have ig := (cg.pow 2).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have z : (∫ U, (g U)^2 ∂μ) ≤ ∫ _U : Cfg, r^2 ∂μ := by
    refine integral_mono ig (integrable_const _) (fun U => ?_)
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hr U) 2)
  rw [integral_const,probReal_univ,one_smul] at z
  exact z

theorem p4Q2PZ37BGX_Q (μ : Measure Cfg) [IsProbabilityMeasure μ] (i k : Ix) :
    Mom μ (fun U => DeltaE (Six U Fan Slot) i k) ≤ 12^2 := by
  refine p4Q2PZ37BGX_moment μ _ (p4Q2PZ37BGW_cont i k).2 12 (fun U => ?_)
  let v := Six U Fan Slot
  let s := (Finset.univ.erase i).erase k
  have h : s.card ≤ 6 := by
    exact (Finset.card_le_univ s).trans (by norm_num [Fintype.card_prod])
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have z : (∑ _l ∈ s, (2:ℝ)) ≤ 12 := by
    rw [Finset.sum_const,nsmul_eq_mul]
    have q : (s.card : ℝ) ≤ 6 := by exact_mod_cast h
    linarith only [q]
  refine le_trans (Finset.sum_le_sum ?_) z
  intro l _
  change |(1 - chi ((v k)⁻¹*v l)) - (1 - chi ((v i)⁻¹*v l))| ≤ 2
  obtain ⟨a,b⟩ := abs_le.mp (p4Q2PZ37AWJ_char_abs ((v k)⁻¹*v l))
  obtain ⟨c,d⟩ := abs_le.mp (p4Q2PZ37AWJ_char_abs ((v i)⁻¹*v l))
  exact abs_le.mpr ⟨by linarith only [b,c],by linarith only [a,d]⟩

theorem p4Q2PZ37BGX_scale (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (i k : Ix) (w : Obs) (a L : ℝ) (ha : 0 ≤ a)
    (g : Cfg → ℝ) (sym : ∀ U, g (SwapV i k U) = g U)
    (dev : ∀ U, |w U - g U| ≤ a*L) :
    Mom μ (fun U => w U - w (SwapV i k U)) ≤ 4*a^2*L^2 := by
  have ct := (p4Q2PZ37BGW_cont i k).1
  rw [show 4*a^2*L^2 = (2*(|a| * L))^2 by rw [← sq_abs a]; ring]
  refine p4Q2PZ37BGX_moment μ _ (w.continuous.sub (w.continuous.comp ct)) _ (fun U => ?_)
  have e := dev (SwapV i k U)
  rw [sym] at e
  change |w U - w (SwapV i k U)| ≤ 2 * (|a| * L)
  rw [abs_of_nonneg ha]
  have z := dev U
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp z).1,(abs_le.mp e).2],
    by linarith only [(abs_le.mp z).2,(abs_le.mp e).1]⟩

theorem p4Q2PZ37BGX_near (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (a u : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (L : KeysX → ℝ) (hl : ∀ q, 0 ≤ L q)
    (control : ∀ q, MeasurePreserving (SwapV q.1 q.2) μ μ ∧
      ∃ g : Cfg → ℝ, (∀ U, g (SwapV q.1 q.2 U) = g U) ∧
        ∀ U, |(GroupX s p w q) U - g U| ≤ a*(L q*u)) :
    |∑ n ∈ s, TermX μ (p n).1 (p n).2 (w n)| ≤ a*(12*∑ q, L q)*u := by
  rw [p4Q2PZ37BGX_pairs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show a*(12*∑ q, L q)*u = ∑ q, a*(12*L q)*u by
    rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]]
  refine Finset.sum_le_sum fun q _ => ?_
  obtain ⟨mp,g,sym,dev⟩ := control q
  have z := p4Q2PZ37BGW_bound μ q.1 q.2 mp (GroupX s p w q)
  have v := p4Q2PZ37BGX_scale μ q.1 q.2 (GroupX s p w q) a (L q*u) ha g sym dev
  have h := z.trans (mul_le_mul v (p4Q2PZ37BGX_Q μ q.1 q.2)
    (integral_nonneg (fun _ => sq_nonneg _)) (by positivity))
  have hp := hl q
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [h]

theorem p4Q2PZ37BGX_row (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX)
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (mix : ∀ l ∈ s, DecayX l i m a ≤ a → |F l| ≤ C * Real.exp (-((2*m)*a)*DistX l i))
    (near : ∀ l ∈ s, a < DecayX l i m a →
      NearX μ (∑ k ∈ s, if b k = l then F k else 0) a C (DecayX l i m a))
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
      have z := p4Q2PZ37BGX_near μ t p w a (DecayX l i m a) ha.le (Real.exp_pos _).le L hl' control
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


theorem p4Q2PZ37BGX_uniform (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (s : ℕ → Finset GridX) (i : ℕ → GridX) (F : ℕ → GridX → ℝ) (b : ℕ → GridX → GridX)
    (a : ℕ → ℝ) (m C A : ℝ) (hm : 0 < m) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 0)) (scale : ∀ n, 0 < a n ∧ a n ≤ A)
    (mix : ∀ n, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n →
      |F n l| ≤ C * Real.exp (-((2*m)*a n)*DistX l (i n)))
    (near : ∀ n, ∀ l ∈ s n, a n < DecayX l (i n) m (a n) →
      NearX (μ n) (∑ k ∈ s n, if b n k = l then F n k else 0) (a n) C (DecayX l (i n) m (a n)))
    (far : ∀ n, ∀ l ∈ s n, DecayX l (i n) m (a n) ≤ a n → ∀ k ∈ s n, b n k = l ↔ k = l) :
    (∀ n, RowX (s n) (i n) (F n) (b n) (a n) m ≤ a n*C*(A+2/(m/2))^3) ∧
    Tendsto (fun n => RowX (s n) (i n) (F n) (b n) (a n) m) atTop (𝓝 0) := by
  have bd (n : ℕ) := p4Q2PZ37BGX_row (μ n) (s n) (i n) (F n) (b n) (a n) m C
    (scale n).1 hC (mix n) (near n) (far n) A (scale n).2 hm
  have pos (n : ℕ) : 0 ≤ RowX (s n) (i n) (F n) (b n) (a n) m := by
    have h := (scale n).1
    apply Finset.sum_nonneg
    intro l _
    positivity
  have lim : Tendsto (fun n => a n*C*(A+2/(m/2))^3) atTop (𝓝 0) := by
    simpa using (ha.mul_const C).mul_const ((A+2/(m/2))^3)
  exact ⟨bd,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim pos bd⟩

theorem p4Q2PZ37BGX_unit (b : ℝ) (hb : 0 < b) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j) :
    (∫ U, ∑ i : Ix, WE (p i) U ∂μ) ≤ 6 := by
  have hl (U : Cfg) : Real.exp 0 ≤ Part (Six U p j) b := by
    rw [Real.exp_zero]
    obtain ⟨hc,h,hz⟩ := p4Q2PZ37BGI_six (Six U p j)
    exact (p4Q2PZ37BGI_normalizer _ 6 b hc h hz).2.2
  have z := p4Q2PZ37BGX_wilson b μ hi e p j chart (fun _ => 0) continuous_const hl
  rw [integral_zero,sub_zero,mul_comm 6 b] at z
  exact le_of_mul_le_mul_left z hb

theorem p4Q2PZ37BGX_cap (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (T : Cfg → Cfg) (ht : Continuous T) (f : Obs) (e : IE)
    (r : ℝ) (bd : ∀ U, |Residual b f e (T U)| ≤ r) :
    0 ≤ LossX b μ D T f e ∧ LossX b μ D T f e ≤ r^2 := by
  obtain ⟨cr,hr⟩ := p4Q2PZ37BGX_ratio b D T ht
  have cs : Continuous (fun U => (Residual b f e (T U))^2) :=
    ((Residual b f e).continuous.comp ht).pow 2
  have ci : Continuous (fun U => max (1 - RatioX b D T U) 0 * (Residual b f e (T U))^2) :=
    ((continuous_const.sub cr).max continuous_const).mul cs
  refine ⟨integral_nonneg (fun _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)),?_⟩
  have h : LossX b μ D T f e ≤ ∫ _U : Cfg, r^2 ∂μ := by
    refine integral_mono (ci.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _) (fun U => ?_)
    have mx : max (1 - RatioX b D T U) 0 ≤ 1 :=
      max_le (sub_le_self _ (hr U).le) zero_le_one
    refine (mul_le_of_le_one_left (sq_nonneg _) mx).trans ?_
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (bd U) 2)
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_correct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_change
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_triple
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_pressure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_weak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_pairs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_Q
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_unit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGX_cap
