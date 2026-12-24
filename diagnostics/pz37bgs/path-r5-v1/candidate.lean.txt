import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLinkWilsonVarianceWeightedCongestionV5_PZ37BGR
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
local instance bgsProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BGS_count (i k : Ix) (ne : i ≠ k) :
    (∑ a : Ix × Fin 3, (CoefS i k a.1)^2) = 60 := by
  have h (u : Ix) : (CoefS i k u)^2 =
      (1 : ℝ) + (if k = u then 15 else 0) - (if i = u then 1 else 0) := by
    by_cases hk : k = u
    · subst u
      norm_num [ne]
    by_cases hi : i = u
    · subst u
      norm_num [hk]
    norm_num [hk, hi, Ne.symm hi, Ne.symm hk]
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  norm_num [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Fintype.card_prod]

theorem p4Q2PZ37BGS_cover (e : IE) : ∃ p : IP, ∃ j : Fin 4, IR p j = e := by
  have covers : ∀ l : IE, ∃ p : IP, ∃ j : Fin 4, IR p j = l := by
    intro l
    obtain ⟨x,d⟩ := l
    by_cases h : d = 0
    · subst d
      exact ⟨(x,⟨(0,1),by decide⟩),0,rfl⟩
    · exact ⟨(x,⟨(0,d),Fin.pos_of_ne_zero h⟩),3,rfl⟩
  let face : IE → IP := fun l => Classical.choose (covers l)
  exact ⟨face e, Classical.choose_spec (covers e)⟩

theorem p4Q2PZ37BGS_sum (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ D : Finset IE, SK b D ∘ₘ μ = μ) (r : IE ≃ IE) (i k : Ix) (ne : i ≠ k)
    (f : Obs) (hf : ∀ U, f U = SideS r i k k U)
    (ε : ℝ) (hw : ∀ p : IP, (∫ U, WE p U ∂μ) ≤ ε) :
    (∑ e ∈ Foot r, CostQ b μ f e) ≤ 120*ε := by
  have inj : Function.Injective (fun a => r (Arm a)) :=
    r.injective.comp p4Q2PZ37BGQ_arms.1
  rw [Finset.sum_image inj.injOn]
  calc
    _ ≤ ∑ a : Ix × Fin 3, 2*(CoefS i k a.1)^2 * ε := by
      apply Finset.sum_le_sum
      rintro ⟨u,t⟩ _
      obtain ⟨p,j,hj⟩ := p4Q2PZ37BGS_cover (r (Arm (u,t)))
      have lip : ∀ U y, |f U - f (Put U (IR p j) y)| ≤
          CoefS i k u * Chord (U (IR p j)) y := by
        intro U y
        rw [hj, hf, hf]
        exact p4Q2PZ37BGR_direct r U y i k u t ne
      have h := p4Q2PZ37BGR_variance b μ hi f p j (CoefS i k u) lip
      rw [hj] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hw p) (mul_nonneg (by norm_num) (sq_nonneg _)))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, p4Q2PZ37BGS_count i k ne]; ring

theorem p4Q2PZ37BGS_exchange (b : ℝ) (hb : |b| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ D : Finset IE, SK b D ∘ₘ μ = μ) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧
      (∀ s t, T (s+t) = T s * T t) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      ∀ e : IE, ∃ r : IE ≃ IE, r RootE = e ∧ MeasurePreserving (ReadAt r) μ μ ∧
      ∀ i k : Ix, i ≠ k → ∃ f : Obs, (∀ U, f U = SideS r i k k U) ∧
      ∀ ε : ℝ, (∀ p : IP, (∫ U, WE p U ∂μ) ≤ ε) →
        Heat(T,I2[μ] f) ≤ 120*ε ∧
        Mom μ (fun U => SideS r i k k U - SideS r i k i U) ≤ (46080/95)*ε := by
  obtain ⟨μ,hp,_,T,hi,_,_,hc,hz,hm,_,ht,_,_,_,hd⟩ := p4Q2PZ37BGQ_decomposition b hb
  refine ⟨μ,hp,T,hi,hc,hz,hm,ht,?_⟩
  intro e
  obtain ⟨r,_,he,_,hr,hs⟩ := p4Q2PZ37BGP_frame b hb μ hi e
  refine ⟨r,he,hr,?_⟩
  intro i k ne
  obtain ⟨_,cont,loc⟩ := p4Q2PZ37BGP_local r i k k
  let f : Obs := ⟨SideS r i k k,cont⟩
  refine ⟨f,fun _ => rfl,?_⟩
  intro ε hw
  obtain ⟨eq,_,bound⟩ := hd (Foot r) f loc
  have heat : Heat(T,I2[μ] f) ≤ 120*ε := by
    rw [eq]
    simp_rw [← p4Q2PZ37BGQ_conditional b μ hi f]
    exact p4Q2PZ37BGS_sum b μ hi r i k ne f (fun _ => rfl) ε hw
  refine ⟨heat,?_⟩
  obtain ⟨S,hS,eqS⟩ := p4Q2PZ37BGP_exchange b hb μ hi r hr hs i k
  have h := bound S hS
  have same : (fun U => f U - f (S U)) = (fun U => SideS r i k k U - SideS r i k i U) := by
    funext U
    exact congrArg (fun z => f U - z) (eqS U)
  rw [same] at h
  linarith only [heat,h]

theorem p4Q2PZ37BGS_cov (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (r : IE ≃ IE) (i k : Ix) (c : ℝ) :
    Mom μ (fun U => SideS r i k k U - SideS r i k i U) =
      CrossE μ (SideS r i k k) (SideS r i k k) c +
      CrossE μ (SideS r i k i) (SideS r i k i) c -
      2 * CrossE μ (SideS r i k k) (SideS r i k i) c :=
  p4Q2PZ37BGN_cov μ _ _ (p4Q2PZ37BGP_local r i k k).2.1
    (p4Q2PZ37BGP_local r i k i).2.1 c

theorem p4Q2PZ37BGS_copy (μ : Measure Cfg) (S : Finset IE) (e d : IE)
    (he : e ∈ S) (hd : d ∉ S) (V : Cfg → Cfg) (hv : ∀ U, V U e = U d)
    (hm : Measurable (fun U => MixCfg U (V U) S))
    (null : μ {U | U e = U d} = 0) :
    Measure.MutuallySingular (μ.map (fun U => MixCfg U (V U) S)) μ := by
  refine ⟨{U | U e ≠ U d}, (measurableSet_eq_fun (measurable_pi_apply e)
    (measurable_pi_apply d)).compl, ?_, ?_⟩
  · have meas : MeasurableSet {U : Cfg | U e ≠ U d} :=
      (measurableSet_eq_fun (measurable_pi_apply e) (measurable_pi_apply d)).compl
    rw [Measure.map_apply hm meas]
    have hz : (fun U => MixCfg U (V U) S) ⁻¹' {U | U e ≠ U d} = ∅ := by
      ext U
      simp [he, hd, hv]
    rw [hz, measure_empty]
  · have heq : {U : Cfg | U e ≠ U d}ᶜ = {U | U e = U d} := by ext; simp
    rw [heq, null]

theorem p4Q2PZ37BGS_swap (x y : G) :
    (x*y)*y⁻¹ = x ∧ x⁻¹*(x*y) = y ∧ (x⁻¹*y)⁻¹ = y⁻¹*x ∧
    x*(x⁻¹*y) = y := by
  simp

theorem p4Q2PZ37BGS_haar :
    MeasurePreserving (fun z : G × G => (z.1*z.2,z.2)) (Measure.prod DH DH) (Measure.prod DH DH) ∧
    MeasurePreserving (fun z : G × G => (z.1,z.1*z.2⁻¹)) (Measure.prod DH DH) (Measure.prod DH DH) ∧
    MeasurePreserving (fun z : G × G => (z.2⁻¹*z.1,z.2)) (Measure.prod DH DH) (Measure.prod DH DH) := by
  letI : Measure.IsHaarMeasure (normalizedCompactHaar G) := by unfold normalizedCompactHaar; infer_instance
  letI : Measure.IsMulRightInvariant DH := by infer_instance
  have sw : MeasurePreserving Prod.swap (Measure.prod DH DH) (Measure.prod DH DH) := Measure.measurePreserving_swap
  refine ⟨measurePreserving_mul_prod DH DH, ?_, ?_⟩
  · exact (measurePreserving_prod_mul DH DH).comp
      ((MeasurePreserving.id DH).prod (normalizedCompactHaar_measurePreserving_inv G))
  · exact sw.comp (measurePreserving_prod_inv_mul_swap DH DH)

theorem p4Q2PZ37BGS_barrier {ι : Type} (J : Finset ι) (w : ℕ → ι → ℝ)
    (n : ℕ) (b : ℝ) (h : ∀ p ∈ J, |w n p - w 0 p| ≤ 2) :
    (∑ t ∈ Finset.range n, ∑ p ∈ J, (w (t+1) p - w t p)) =
      (∑ p ∈ J, (w n p - w 0 p)) ∧
    Real.exp (b * (∑ t ∈ Finset.range n, ∑ p ∈ J, (w (t+1) p - w t p))) ≤
      Real.exp (2 * J.card * |b|) := by
  have eq : (∑ t ∈ Finset.range n, ∑ p ∈ J, (w (t+1) p - w t p)) =
      ∑ p ∈ J, (w n p - w 0 p) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun p _ => Finset.sum_range_sub (fun t => w t p) n)
  refine ⟨eq,?_⟩
  rw [eq, Real.exp_le_exp]
  have z := (Finset.abs_sum_le_sum_abs (fun p => w n p - w 0 p) J).trans
    (Finset.sum_le_sum h)
  rw [Finset.sum_const, nsmul_eq_mul] at z
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left z (abs_nonneg b)).trans_eq (by ring)

theorem p4Q2PZ37BGS_entropy (a b ε R D : ℝ) (ha : 0 < a) (hb : b ≠ 0)
    (hd : 0 < D) (he : 0 < ε) (hr : 0 < R) :
    b^2 * (18*(120*ε)) * (324*R) ≤ a^2 * D ↔
      Real.log 18 + Real.log 324 + Real.log R + 2*Real.log |b| - 2*Real.log a - Real.log D ≤
        -Real.log (120*ε) :=
  p4Q2PZ37BGR_scale a b D (120*ε) R ha hb hd (by positivity) hr

theorem p4Q2PZ37BGS_flow {ι : Type} [DecidableEq ι] (s : Finset ι)
    (F : ι → ℝ) (b : ι → ι) (stay : ∀ k ∈ s, b k ∈ s) :
    (∑ l ∈ s, F l) = ∑ l ∈ s, ∑ k ∈ s, if b k = l then F k else 0 :=
  p4Q2PZ37BGE_balance s F (fun k => if b k = k then 0 else F k)
    (fun l => ∑ k ∈ s, if b k = l then F k else 0) b stay (p4Q2PZ37BGF_flow s F b)

theorem p4Q2PZ37BGS_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (β : ℝ) (hb : |β| ≤ 1/6912) (r : ℕ) (u v c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (rate : 3*((2*m)*a) ≤ 7/23040) (pref : max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ)) ≤ C)
    (mix : ∀ l ∈ s, ∃ n : ℕ, (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) ≤ 3 * (n : ℝ) ∧ |F l| ≤ u*v ∧
      (r < n → |F l| ≤ c * Real.exp (-(7/23040 : ℝ)*((n-r : ℕ) : ℝ))))
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (r' : IE ≃ IE) (t : Finset Site) (D : Finset IE) (w : Site → IE → ℝ)
        (z : IE → ℝ) (ρ : Site → IE → ℝ) (R : ℝ), 0 ≤ R ∧
        (∀ x ∈ t, ShiftR r' x ⊆ D) ∧ (∀ e ∈ D, 0 ≤ z e) ∧
        (∀ x ∈ t, ∀ e ∈ ShiftR r' x, ρ x e ≤ R) ∧
        (∀ x ∈ t, ∀ e ∈ ShiftR r' x, |w x e| ≤ ρ x e * z e) ∧
        |∑ k ∈ s, if b k = l then F k else 0| ≤
          (∑ x ∈ t, (ShiftR r' x).card * |∑ e ∈ ShiftR r' x, w x e|) ∧
        324*R*(∑ e ∈ D, z e) ≤ a*C*Real.exp (-(m*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (_stay : ∀ k ∈ s, b k ∈ s) (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    (∑ l ∈ s, a^3 * Real.exp ((m/2*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) *
      |∑ k ∈ s, if b k = l then F k else 0|) ≤ a*C*(A+2/(m/2))^3 := by
  refine p4Q2PZ37BGR_row s i F b a m C ha hC β hb r u v c hu hv rate pref mix ?_ far _stay A haA hm
  intro l hl h
  obtain ⟨r',t,D,w,z,ρ,R,hr,sub,hz,bd,step,hg,budget⟩ := near l hl h
  exact ⟨R,∑ e ∈ D, z e,hr,hg.trans (p4Q2PZ37BGR_congestion r' t D w z ρ R hr sub hz bd step),budget⟩

theorem p4Q2PZ37BGS_floor (b ε R : ℝ) (low : Real.exp (-(12*|b|)) ≤ ε)
    (high : Real.exp (12*|b|) ≤ R) : 1 ≤ R*ε := by
  have h := mul_le_mul high low (Real.exp_pos _).le ((Real.exp_pos _).le.trans high)
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h

theorem p4Q2PZ37BGS_obstruction (a b ε R D : ℕ → ℝ) (K : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ᶠ n in atTop, 1 ≤ |b n|)
    (low : ∀ᶠ n in atTop, Real.exp (-(12*|b n|)) ≤ ε n)
    (high : ∀ᶠ n in atTop, Real.exp (12*|b n|) ≤ R n)
    (hd : ∀ᶠ n in atTop, D n ≤ K) :
    ∀ᶠ n in atTop, a n^2 * D n < b n^2 * (18*(120*ε n)) * (324*R n) := by
  have lim : Tendsto (fun n => a n^2 * K) atTop (𝓝 0) := by
    simpa using (ha.pow 2).mul_const K
  filter_upwards [hb,low,high,hd,lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with n bn en rn dn an
  have sq : 1 ≤ b n^2 := by
    rw [← sq_abs]
    nlinarith only [bn,sq_nonneg (|b n| - 1)]
  have h := sq.trans (le_mul_of_one_le_right (sq_nonneg _) (p4Q2PZ37BGS_floor (b n) (ε n) (R n) en rn))
  have z := (mul_le_mul_of_nonneg_left dn (sq_nonneg (a n))).trans_lt an
  linarith only [z,h]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_cov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_copy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_barrier
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_flow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGS_obstruction
