import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralGibbsIncidenceSignedCovarianceV5_PZ37BGT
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
local instance bguProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BGU_pairs (i k : Ix) (ne : i ≠ k) :
    (Finset.univ.filter (fun z : Ix × Ix => z.1 ≠ z.2)).card = 30 ∧
    Function.Injective Arm ∧ Function.Involutive (MateU i k) ∧
    (∀ a : IdxU, Move (AxisU i k) (MarkU i k) (Arm a) = Arm (MateU i k a) ∧
      MarkU i k (Arm a).2 = MarkU i k (Arm (MateU i k a)).2 ∧
      (MateU i k a = a → MarkU i k (Arm a).2 = false)) ∧
    (∀ a : IdxU, a ∈ ActiveU i k ↔ a ∈ PairsU i k ∨ MateU i k a ∈ PairsU i k) ∧
    (∀ a ∈ PairsU i k, MateU i k a ∉ PairsU i k) ∧
    (PairsU i k).card = (if i.2 = k.2 then 6 else 9) ∧
    (StepsU i k).card = (if i.2 = k.2 then 18 else 27) := by
  have inv : ∀ x y : Ix, ∀ a : IdxU, MateU x y (MateU x y a) = a := by decide +kernel
  have mov : ∀ x y : Ix, ∀ a : IdxU,
      Move (AxisU x y) (MarkU x y) (Arm a) = Arm (MateU x y a) ∧
      MarkU x y (Arm a).2 = MarkU x y (Arm (MateU x y a)).2 ∧
      (MateU x y a = a → MarkU x y (Arm a).2 = false) := by decide +kernel
  have cover : ∀ x y : Ix, ∀ a : IdxU,
      MateU x y a ≠ a ↔ RankU a < RankU (MateU x y a) ∨ RankU (MateU x y a) < RankU a := by
    decide +kernel
  have count : ∀ x y : Ix, x ≠ y → (PairsU x y).card = (if x.2 = y.2 then 6 else 9) := by
    decide +kernel
  refine ⟨by decide +kernel,p4Q2PZ37BGQ_arms.1,inv i k,mov i k,?_,?_,count i k ne,?_⟩
  · intro a
    have mem (w : IdxU) : w ∈ PairsU i k ↔ RankU w < RankU (MateU i k w) :=
      ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    have act : a ∈ ActiveU i k ↔ MateU i k a ≠ a :=
      ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    rw [act,mem,mem,inv i k a]
    exact cover i k a
  · intro a ha hm
    have h := (Finset.mem_filter.mp hm).2
    rw [inv i k a] at h
    exact (not_lt_of_ge (Finset.mem_filter.mp ha).2.le) h
  · change ((PairsU i k) ×ˢ (Finset.univ : Finset (Fin 3))).card = _
    rw [Finset.card_product,count i k ne,Finset.card_univ,Fintype.card_fin]
    split <;> norm_num

theorem p4Q2PZ37BGU_support (i k : Ix) (ne : i ≠ k) (U V : Cfg) (b : ℝ) :
    let D := (ActiveU i k).image Arm
    (if i.2 = k.2 then ∃ d : Fin 3, D = WingsT d else D = FullT) ∧
    D.card = (if i.2 = k.2 then 12 else 18) ∧
    (Inc D).card = (if i.2 = k.2 then 56 else 72) ∧
    IW b D U / IW b D V ≤ Real.exp ((if i.2 = k.2 then 112 else 144)*|b|) := by
  intro D
  have sub : ∀ x y : Ix, x ≠ y → x.2 = y.2 →
      ∃ d : Fin 3, ∀ a : IdxU, MateU x y a ≠ a ↔ a.1.1 ≠ d := by decide +kernel
  have full : ∀ x y : Ix, x.2 ≠ y.2 → ∀ a : IdxU, MateU x y a ≠ a := by decide +kernel
  obtain ⟨all,part⟩ := p4Q2PZ37BGT_geometry U V b
  by_cases h : i.2 = k.2
  · obtain ⟨d,hd⟩ := sub i k ne h
    have eq : D = WingsT d := by
      unfold D
      apply congrArg (Finset.image Arm)
      ext a
      simp only [Finset.mem_filter,hd]
    simp only [if_pos h]
    exact ⟨⟨d,eq⟩,eq.symm ▸ part d⟩
  · have eq : D = FullT := by
      unfold D
      apply congrArg (Finset.image Arm)
      ext a
      exact ⟨fun _ => Finset.mem_univ _,fun ha => Finset.mem_filter.mpr ⟨ha,full i k h a⟩⟩
    simp only [if_neg h]
    exact ⟨eq,eq.symm ▸ all⟩

theorem p4Q2PZ37BGU_signed (i k : Ix) (ne : i ≠ k) (a : IdxU) (U : Cfg) :
    let F := Field (AxisU i k) (MarkU i k) U
    let e := Arm a
    let d := Arm (MateU i k a)
    let c := MarkU i k e.2
    (F e,F d) = (InvT c (U d),InvT c (U e)) ∧
      (MateU i k a = a → F e = U e) := by
  intro F e d c
  obtain ⟨_,_,inv,mov,_⟩ := p4Q2PZ37BGU_pairs i k ne
  have h1 : Move (AxisU i k) (MarkU i k) e = d := (mov a).1
  have h2 : Move (AxisU i k) (MarkU i k) d = e :=
    (mov (MateU i k a)).1.trans (congrArg Arm (inv a))
  have h3 : MarkU i k d.2 = c := (mov a).2.1.symm
  have he : F e = InvT c (U d) := by
    change (if c = true then (U (Move (AxisU i k) (MarkU i k) e))⁻¹ else U (Move (AxisU i k) (MarkU i k) e)) = _
    rw [h1]
  refine ⟨Prod.ext he ?_,?_⟩
  · change (if MarkU i k d.2 = true then (U (Move (AxisU i k) (MarkU i k) d))⁻¹ else U (Move (AxisU i k) (MarkU i k) d)) = _
    rw [h2,h3]
  · intro ha
    have hf : c = false := (mov a).2.2 ha
    have hd : d = e := congrArg Arm ha
    rw [he,hd,hf]
    rfl

theorem p4Q2PZ37BGU_dlr (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : Continuous T)
    (lift : ∀ A : Cfg, ∃ S : (↥D → G) → (↥D → G),
      MeasurePreserving S (HaarU D) (HaarU D) ∧ ∀ x, T (Patch D A x) = Patch D A (S x))
    (f : Obs) (hn : ∀ U, 0 ≤ f U) :
    (∫ U, f (T U) ∂μ) ≤ Real.exp (2*(Inc D).card*|b|) * (∫ U, f U ∂μ) := by
  let R := Real.exp (2*(Inc D).card*|b|)
  have dlr (g : Cfg → ℝ) (hg : Continuous g) :
      Integrable (fun U => ∫ V, g V ∂Single b D U) μ ∧
      (∫ V, g V ∂μ) = ∫ U, ∫ V, g V ∂Single b D U ∂μ := by
    have h := p4Q2PZ37BBZ_integrate b D μ g
      (by rw [hi D]; exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [hi D] at h
    exact h
  have cf : Continuous (fun U => f (T U)) := f.continuous.comp ht
  have hx := dlr _ cf
  have hy := dlr _ f.continuous
  rw [hx.2,hy.2,← integral_const_mul]
  refine integral_mono hx.1 (hy.1.const_mul _) (fun A => ?_)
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
  have bd := p4Q2PZ37BGT_gibbs ν D b T ht pres f hn
  have avg (g : Cfg → ℝ) (hg : Continuous g) :
      Av D g A = ∫ V, g V ∂ν := by
    exact (integral_map_of_stronglyMeasurable (μ := HaarU D) hp.measurable hg.stronglyMeasurable).symm
  change (∫ V, f (T V) ∂Single b D A) ≤ R * (∫ V, f V ∂Single b D A)
  rw [p4Q2PZ37AYY_single_expectation b D A _ cf,
    p4Q2PZ37AYY_single_expectation b D A _ f.continuous]
  unfold p4Q2PZ37AYF_conditional
  have hw := p4Q2PZ37AYF_weight_cont b D
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right
  · have gx : Continuous (fun U => f (T U) * IW b D U) := cf.mul hw
    have gy : Continuous (fun U => f U * IW b D U) := f.continuous.mul hw
    rw [avg _ gx,avg _ gy]
    exact bd
  · rw [avg _ hw]
    exact integral_nonneg (fun _ => (Real.exp_pos _).le)

theorem p4Q2PZ37BGU_step (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (f : Obs) (e : IE)
    (X Y : Cfg → Cfg) (hx : Continuous X) (hy : Continuous Y)
    (step : ∀ U, ∃ y : G, Y U = Put (X U) e y)
    (lift : ∀ T : Cfg → Cfg, T = X ∨ T = Y → ∀ A : Cfg,
      ∃ S : (↥D → G) → (↥D → G), MeasurePreserving S (HaarU D) (HaarU D) ∧
        ∀ x, T (Patch D A x) = Patch D A (S x)) :
    Mom μ (fun U => f (X U) - f (Y U)) ≤
      4 * Real.exp (2*(Inc D).card*|b|) * CostQ b μ f e :=
  p4Q2PZ37BGT_heat b μ f e X Y hx hy step _ (fun g hg =>
    ⟨p4Q2PZ37BGU_dlr b μ hi D X hx (lift X (Or.inl rfl)) g hg,
     p4Q2PZ37BGU_dlr b μ hi D Y hy (lift Y (Or.inr rfl)) g hg⟩)

theorem p4Q2PZ37BGU_path {ι : Type} (J : Finset ι) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f : Obs) (X Y : ι → Cfg → Cfg) (hx : ∀ t, Continuous (X t)) (hy : ∀ t, Continuous (Y t))
    (g : Cfg → ℝ) (hg : Continuous g)
    (tel : ∀ U, g U = ∑ t ∈ J, (f (X t U) - f (Y t U))) :
    Mom μ g ≤ (J.card : ℝ) * ∑ t ∈ J, Mom μ (fun U => f (X t U) - f (Y t U)) := by
  let w := fun t U => f (X t U) - f (Y t U)
  have hw (t : ι) : Continuous (fun U => w t U ^ 2) :=
    ((f.continuous.comp (hx t)).sub (f.continuous.comp (hy t))).pow 2
  have hi (t : ι) (_ : t ∈ J) : Integrable (fun U => w t U ^ 2) μ :=
    (hw t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have bd (U : Cfg) : g U ^ 2 ≤ (J.card : ℝ) * ∑ t ∈ J, w t U ^ 2 := by
    rw [tel]
    simpa [w] using
      Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun t => w t U)
  have hc : Continuous (fun U => (J.card : ℝ) * ∑ t ∈ J, w t U ^ 2) :=
    continuous_const.mul (continuous_finset_sum _ (fun t _ => hw t))
  have h := integral_mono ((hg.pow 2).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)) (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) bd
  rw [integral_const_mul,integral_finset_sum J (f := fun t U => w t U ^ 2) hi] at h
  exact h

theorem p4Q2PZ37BGU_load (i k : Ix) (ne : i ≠ k) (s : Finset Site) (D : Finset IE)
    (u : IE → ℝ) (hu : ∀ e ∈ D, 0 ≤ u e) (R : ℝ) (hr : 0 ≤ R)
    (w : Site → (IdxU × Fin 3) → ℝ) (m : Site → ℝ)
    (sub : ∀ x ∈ s, ∀ t ∈ StepsU i k, AtU (LinkU i k t) x ∈ D)
    (cost : ∀ x ∈ s, ∀ t ∈ StepsU i k, w x t ≤ 4*R*u (AtU (LinkU i k t) x))
    (path : ∀ x ∈ s, m x ≤ ((StepsU i k).card : ℝ) * ∑ t ∈ StepsU i k, w x t) :
    (∑ x ∈ s, m x) ≤ (if i.2 = k.2 then 1296 else 2916)*R * ∑ e ∈ D, u e := by
  let J := StepsU i k
  have per (t : IdxU × Fin 3) (ht : t ∈ J) :
      (∑ x ∈ s, w x t) ≤ 4*R * ∑ e ∈ D, u e := by
    let F := AtU (LinkU i k t)
    have inj : Function.Injective F := fun x y h => add_left_cancel (congrArg Prod.fst h)
    have ss : s.image F ⊆ D := by
      intro e he
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      exact sub x hx t ht
    refine (Finset.sum_le_sum (fun x hx => cost x hx t ht)).trans ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have z := Finset.sum_le_sum_of_subset_of_nonneg ss (fun e he _ => hu e he)
    rw [Finset.sum_image inj.injOn] at z
    exact z
  have card : J.card = (if i.2 = k.2 then 18 else 27) :=
    (p4Q2PZ37BGU_pairs i k ne).2.2.2.2.2.2.2
  refine (Finset.sum_le_sum path).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum per) (Nat.cast_nonneg J.card)).trans_eq ?_
  change (J.card : ℝ) * (∑ _t ∈ J, 4*R * ∑ e ∈ D, u e) = _
  rw [Finset.sum_const,nsmul_eq_mul,card]
  split <;> norm_num <;> ring

theorem p4Q2PZ37BGU_sphere (x y z : G) :
    (chi (z*x) + chi (z*y))^2 + Chord x y ^ 2 ≤ 4 := by
  obtain ⟨q,hq⟩ := p4Q2PZ37BGG_odd
  have cyc (a b : G) : chi (a*b) = chi (b*a) := by
    simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one] using (p4Q2PZ37BCO_character (b*a) a).2
  have neg (a : G) : chi (a*(y*q)) = -chi (a*y) := by
    rw [← mul_assoc,cyc (a*y) q,hq]
  have h := pow_le_pow_left₀ (abs_nonneg _) (p4Q2PZ37BGL_chord x (y*q) z) 2
  rw [sq_abs,neg,sub_neg_eq_add,p4Q2PZ37BGM_square] at h
  rw [p4Q2PZ37BGM_square]
  change _ ≤ 2*(1-chi (x⁻¹*(y*q))) at h
  rw [neg] at h
  change _ + 2*(1-chi (x⁻¹*y)) ≤ 4
  linarith only [h]

theorem p4Q2PZ37BGU_point (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (i k : Ix) (ne : i ≠ k) (U : Cfg) :
    let s := WE (p i) U + WE (p k) U
    (DeltaE (Six U p j) i k)^2 + 16*s^2 ≤ 64*s := by
  intro s
  let v := Six U p j
  have eq (l : Ix) : chi (U e * v l) = chi (IH U (p l)) := by
    have h := p4Q2PZ37BGL_face U (p l) (j l) (U e)
    rw [congrFun chart.2.2 l] at h
    have he : Put U e (U e) = U := by
      funext t
      by_cases ht : t = e <;> simp [ht]
    rw [he] at h
    exact h.symm
  have sphere := p4Q2PZ37BGU_sphere (v i) (v k) (U e)
  rw [eq,eq] at sphere
  have bound := (p4Q2PZ37BGL_projection v i k ne).2
  rw [p4Q2PZ37BGM_signed v i k ne] at bound
  have sq := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs] at sq
  change (DeltaE v i k)^2 + 16*((1-chi (IH U (p i)))+(1-chi (IH U (p k))))^2 ≤
    64*((1-chi (IH U (p i)))+(1-chi (IH U (p k))))
  nlinarith only [sphere,sq]

theorem p4Q2PZ37BGU_cov (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j)
    (i k : Ix) (ne : i ≠ k) (c ε : ℝ) (he : ε ≤ 1)
    (hi : (∫ U, WE (p i) U ∂μ) ≤ ε) (hk : (∫ U, WE (p k) U ∂μ) ≤ ε) :
    let f := SideE p j i k k
    let g := SideE p j i k i
    let s := fun U => WE (p i) U + WE (p k) U
    Mom μ (fun U => DeltaE (Six U p j) i k) + 16*Mom μ (fun U => s U - 2*ε) ≤
      128*ε - 64*ε^2 ∧
    CrossE μ f f c + CrossE μ g g c - 2*CrossE μ f g c ≤ 128*ε - 64*ε^2 := by
  intro f g s
  let d := fun U => DeltaE (Six U p j) i k
  have cw (l : Ix) : Continuous (WE (p l)) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (p l)))
  have cs : Continuous s := (cw i).add (cw k)
  have cd : Continuous d := by
    unfold d
    simp_rw [p4Q2PZ37BGN_split p j i k]
    exact (p4Q2PZ37BGN_side p j i k k).sub (p4Q2PZ37BGN_side p j i k i)
  have int (u : Cfg → ℝ) (h : Continuous u) : Integrable u μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have av : (∫ U, s U ∂μ) ≤ 2*ε := by
    unfold s
    rw [integral_add (int _ (cw i)) (int _ (cw k))]
    linarith only [hi,hk]
  have h1 : Integrable (fun U => d U ^ 2) μ := int _ (cd.pow 2)
  have h2 : Integrable (fun U => (s U - 2*ε)^2) μ := int _ ((cs.sub continuous_const).pow 2)
  have h3 : (∫ U, d U^2 + 16*(s U - 2*ε)^2 ∂μ) ≤
      ∫ U, (64*(1-ε))*s U + 64*ε^2 ∂μ := by
    refine integral_mono (h1.add (h2.const_mul _)) (((int s cs).const_mul _).add (integrable_const _)) ?_
    intro U
    have h : d U^2 + 16*(s U)^2 ≤ 64*s U := p4Q2PZ37BGU_point e p j chart i k ne U
    change d U^2 + 16*(s U - 2*ε)^2 ≤ 64*(1-ε)*s U + 64*ε^2
    nlinarith only [h]
  rw [integral_add h1 (h2.const_mul _),integral_add ((int s cs).const_mul _) (integrable_const _),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at h3
  have main : Mom μ d + 16*Mom μ (fun U => s U - 2*ε) ≤ 128*ε - 64*ε^2 := by
    have ha := mul_le_mul_of_nonneg_left av (show 0 ≤ 64*(1-ε) by linarith only [he])
    nlinarith only [ha,h3]
  refine ⟨main,(p4Q2PZ37BGN_identity μ p j i k c).symm.le.trans ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 16)
    (integral_nonneg (μ := μ) (fun U => sq_nonneg (s U - 2*ε))))).trans main

theorem p4Q2PZ37BGU_first (v : Ix → G) (g : G) (b : ℝ) :
    Term v g b 1 = (b * Proj v g / 4) / Part v b := by
  have ct (k : G) : Continuous (fun y : G => chi (y*k)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  have eq (y : G) : SymU v g b 1 y = b * ∑ i, chi (y*g)*chi (y*v i) := by
    simp only [Nat.factorial_one,Nat.cast_one,pow_one,div_one,← Finset.mul_sum]
    ring
  change (∫ y : G, SymU v g b 1 y ∂DH) / Part v b = _
  simp_rw [eq]
  rw [integral_const_mul,integral_finset_sum (Finset.univ : Finset Ix)
    (f := fun i y => chi (y*g)*chi (y*v i)) (fun i _ =>
      ((ct g).mul (ct (v i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h (i : Ix) : chi ((v i)⁻¹*g) = chi (g⁻¹*v i) := by
    rw [← p4Q2PZ37BGH_inv ((v i)⁻¹*g),mul_inv_rev,inv_inv]
  simp_rw [p4Q2PZ37BGH_mixed,h]
  rw [← Finset.sum_div,← mul_div_assoc]

theorem p4Q2PZ37BGU_sign (v : Ix → G) (g : G) (b : ℝ) (n : ℕ) (hn : Odd n) :
    0 ≤ (b * Proj v g) * Term v g b n ∧
    (b * Proj v g = 0 → Term v g b n = 0) := by
  obtain ⟨T,hT,ht⟩ := p4Q2PZ37BGJ_reflection v g
  obtain ⟨hc,hb,hz⟩ := p4Q2PZ37BGI_six v
  have pos : 0 < Part v b := lt_of_lt_of_le zero_lt_one (p4Q2PZ37BGI_normalizer _ _ b hc hb hz).2.2
  let F := SymU v g b n
  let d := b * Proj v g
  have cf : Continuous F :=
    (p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)).mul
      (((continuous_const.mul hc).pow n).div_const _)
  have hi := cf.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have eq (y : G) : b * Pot v y - b * Pot v (T y) = 2*(d * chi (y*g)) := by
    rw [← mul_sub,(ht y).2]
    unfold d
    ring
  have h (y : G) : 0 ≤ d*(F y + F (T y)) := by
    let x := b * Pot v y
    let z := b * Pot v (T y)
    have diff : x-z = 2*(d*chi (y*g)) := eq y
    have aux : 0 ≤ (d*chi (y*g)) * (x^n - z^n) := by
      rcases le_total x z with a|a
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [diff,a]) (sub_nonpos.mpr (hn.pow_le_pow.mpr a))
      · exact mul_nonneg (by linarith only [diff,a]) (sub_nonneg.mpr (hn.pow_le_pow.mpr a))
    change 0 ≤ d * (chi (y*g)*(x^n / (n.factorial : ℝ)) + chi (T y*g)*(z^n / (n.factorial : ℝ)))
    rw [(ht y).1,neg_mul,← sub_eq_add_neg,← mul_sub,← sub_div,← mul_assoc,← mul_div_assoc]
    exact div_nonneg aux (by positivity)
  change 0 ≤ d * ((∫ y, F y ∂DH) / Part v b) ∧ (d = 0 → (∫ y, F y ∂DH) / Part v b = 0)
  constructor
  · have a : 0 ≤ ∫ y, d*(F y + F (T y)) ∂DH := integral_nonneg (fun y => h y)
    have z := integral_map_of_stronglyMeasurable (μ := DH) hT.measurable cf.stronglyMeasurable
    rw [hT.map_eq] at z
    have hi' : Integrable (fun y => F (T y)) DH := hT.integrable_comp_of_integrable hi
    rw [integral_const_mul,integral_add hi hi',← z] at a
    rw [← mul_div_assoc]
    exact div_nonneg (by linarith only [a]) pos.le
  · intro hd
    have anti (y : G) : F (T y) = -F y := by
      have e := eq y
      rw [hd,zero_mul,mul_zero,sub_eq_zero] at e
      change chi (T y*g)*((b*Pot v (T y))^n / (n.factorial : ℝ)) = -(chi (y*g)*((b*Pot v y)^n / (n.factorial : ℝ)))
      rw [(ht y).1,← e,neg_mul]
    rw [p4Q2PZ37BGG_anti DH _ hT F cf.stronglyMeasurable anti,zero_div]

theorem p4Q2PZ37BGU_zero (v : Ix → G) (g : G) (b : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    Low v g b N = 0 ↔ b * Proj v g = 0 := by
  let J := Finset.filter (fun n => ¬ Even n) (Finset.range N)
  let d := b * Proj v g
  have one : 1 ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN,by norm_num⟩
  have odd (n : ℕ) (h : n ∈ J) : Odd n := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp h).2
  change (∑ n ∈ J, Term v g b n) = 0 ↔ d = 0
  constructor
  · intro hz
    have h := Finset.single_le_sum (f := fun n => d * Term v g b n)
      (fun n hn => (p4Q2PZ37BGU_sign v g b n (odd n hn)).1) one
    rw [← Finset.mul_sum,hz,mul_zero] at h
    change d * Term v g b 1 ≤ 0 at h
    rw [p4Q2PZ37BGU_first] at h
    obtain ⟨hc,hb,hm⟩ := p4Q2PZ37BGI_six v
    have hp : 0 < Part v b := lt_of_lt_of_le zero_lt_one (p4Q2PZ37BGI_normalizer _ _ b hc hb hm).2.2
    by_contra hd
    have hpos : 0 < d * (d / 4 / Part v b) := by
      rw [← mul_div_assoc,← mul_div_assoc,← pow_two]
      exact div_pos (div_pos (sq_pos_of_ne_zero hd) (by norm_num)) hp
    exact (not_lt_of_ge h) hpos
  · intro hd
    exact Finset.sum_eq_zero (fun n hn => (p4Q2PZ37BGU_sign v g b n (odd n hn)).2 hd)

theorem p4Q2PZ37BGU_cancel (v : Ix → G) (g h : G) (b : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    Low v g b N = Low v h b N ↔ b * (Proj v g - Proj v h) = 0 := by
  obtain ⟨r,u,_,_,hu⟩ := p4Q2PZ37BGK_direction g h
  have proj : Proj v g - Proj v h = r * Proj v u := by
    have symm (x y : G) : chi (x⁻¹*y) = chi (y⁻¹*x) := by
      rw [← p4Q2PZ37BGH_inv (x⁻¹*y),mul_inv_rev,inv_inv]
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [symm g,symm h,symm u]
    exact hu ((v i)⁻¹)
  have term (n : ℕ) : Term v g b n - Term v h b n = r * Term v u b n := by
    have ct (x : G) : Continuous (SymU v x b n) :=
      (p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)).mul
        (((continuous_const.mul (p4Q2PZ37BGI_six v).1).pow n).div_const _)
    have hi (x : G) : Integrable (SymU v x b n) DH :=
      (ct x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← sub_div,← mul_div_assoc,← integral_sub (hi g) (hi h),← integral_const_mul]
    apply congrArg (fun a : ℝ => a / Part v b)
    apply integral_congr_ae
    filter_upwards with y
    change chi (y*g)*((b*Pot v y)^n / (n.factorial : ℝ)) - chi (y*h)*((b*Pot v y)^n / (n.factorial : ℝ)) = r*(chi (y*u)*((b*Pot v y)^n / (n.factorial : ℝ)))
    rw [← sub_mul,hu,mul_assoc]
  rw [← sub_eq_zero,← Finset.sum_sub_distrib,proj]
  simp_rw [term]
  rw [← Finset.mul_sum,mul_left_comm b r,mul_eq_zero,mul_eq_zero,
    p4Q2PZ37BGU_zero v u b N hN]

theorem p4Q2PZ37BGU_odd (v : Ix → G) (i k : Ix) (ne : i ≠ k) (b : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    Low v (v i) b N = Low v (v k) b N ↔ b = 0 ∨ DeltaE v i k = 0 := by
  rw [p4Q2PZ37BGU_cancel v (v i) (v k) b N hN,p4Q2PZ37BGM_signed v i k ne,mul_eq_zero]

theorem p4Q2PZ37BGU_entropy (a b q R L D : ℝ)
    (ha : 0 < a) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < R) (hl : 0 < L) (hd : 0 < D) :
    b^2 * q * (4*L^2*R) ≤ a^2 * D ↔
      Real.log 4 + 2*Real.log L + Real.log R + 2*Real.log |b| - 2*Real.log a - Real.log D ≤
        -Real.log q := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity : b^2 ≠ 0) hq.ne',Real.log_mul (by positivity : 4*L^2 ≠ 0) hr.ne',
    Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity),Real.log_mul (by positivity) hd.ne',
    ← sq_abs b,Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem p4Q2PZ37BGU_tuned (a b q R L D : ℕ → ℝ) (K : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ᶠ n in atTop, 1 ≤ |b n|)
    (hq : ∀ᶠ n in atTop, Real.exp (-(12*|b n|)) ≤ q n)
    (hr : ∀ᶠ n in atTop, Real.exp (12*|b n|) ≤ R n)
    (hl : ∀ᶠ n in atTop, 1 ≤ L n) (hd : ∀ᶠ n in atTop, D n ≤ K) :
    ∀ᶠ n in atTop, a n^2 * D n < b n^2 * q n * (4*L n^2*R n) := by
  have lim : Tendsto (fun n => a n^2 * K) atTop (𝓝 0) := by simpa using (ha.pow 2).mul_const K
  filter_upwards [hb,hq,hr,hl,hd,lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with n bn qn rn ln dn an
  have sq : 1 ≤ b n^2 := by
    rw [← sq_abs]
    nlinarith only [bn,sq_nonneg (|b n| - 1)]
  have len : 1 ≤ L n^2 := by nlinarith only [ln,sq_nonneg (L n - 1)]
  have h := sq.trans (le_mul_of_one_le_right (sq_nonneg _) (p4Q2PZ37BGS_floor (b n) (q n) (R n) qn rn))
  have z := (mul_le_mul_of_nonneg_left dn (sq_nonneg (a n))).trans_lt an
  have w := h.trans (le_mul_of_one_le_right (zero_le_one.trans h) len)
  linarith only [z,w]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_pairs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_signed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_dlr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_load
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_sphere
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_point
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_cov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_first
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_sign
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_odd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGU_tuned
