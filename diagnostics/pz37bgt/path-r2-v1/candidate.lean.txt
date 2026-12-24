import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralHeatWilsonExchangeHaarBarrierV5_PZ37BGS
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
local instance bgtProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BGT_density (D : Finset IE) (U V : Cfg) (b : ℝ) :
    IW b D U / IW b D V ≤ Real.exp (2 * (Inc D).card * |b|) := by
  have he (x : G) : specialUnitaryWilsonPlaquetteEnergy 2 x = 1 - chi x := by
    rw [(p4Q2PZ37BCO_character x 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  have absbd : |Act (Inc D) U - Act (Inc D) V| ≤ 2 * (Inc D).card := by
    unfold p4Q2PZ37AYE_action
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ Inc D, (2 : ℝ) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [he,he]
        have hu := abs_le.mp (p4Q2PZ37AWJ_char_abs (IH U p))
        have hv := abs_le.mp (p4Q2PZ37AWJ_char_abs (IH V p))
        exact abs_le.mpr ⟨by linarith only [hu,hv],by linarith only [hu,hv]⟩
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  unfold p4Q2PZ37AYF_weight
  rw [← Real.exp_sub,Real.exp_le_exp,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_neg,mul_comm]
  exact mul_le_mul_of_nonneg_right absbd (abs_nonneg b)

theorem p4Q2PZ37BGT_geometry (U V : Cfg) (b : ℝ) :
    (Finset.card FullT = 18 ∧ (Inc FullT).card = 72 ∧
      IW b FullT U / IW b FullT V ≤ Real.exp (144*|b|)) ∧
    ∀ d : Fin 3, (WingsT d).card = 12 ∧ (Inc (WingsT d)).card = 56 ∧
      IW b (WingsT d) U / IW b (WingsT d) V ≤ Real.exp (112*|b|) := by
  have all : (Inc FullT).card = 72 := by decide +kernel
  have part : ∀ d : Fin 3, (WingsT d).card = 12 ∧ (Inc (WingsT d)).card = 56 := by
    intro d
    fin_cases d <;> decide +kernel
  refine ⟨⟨?_,all,?_⟩,fun d => ⟨(part d).1,(part d).2,?_⟩⟩
  · rw [Finset.card_image_of_injective _ p4Q2PZ37BGQ_arms.1]
    norm_num [Fintype.card_prod]
  · have h := p4Q2PZ37BGT_density FullT U V b
    rw [all] at h
    norm_num at h
    exact h
  · have h := p4Q2PZ37BGT_density (WingsT d) U V b
    rw [(part d).2] at h
    norm_num at h
    exact h

theorem p4Q2PZ37BGT_signed (c : Bool) :
    let P := Measure.prod DH DH
    let A := fun z : G × G => (z.1*z.2,z.2)
    let B := fun z : G × G => (z.1,InvT c (z.1*z.2⁻¹))
    let C := fun z : G × G => (InvT c ((InvT c z.2)⁻¹*z.1),z.2)
    MeasurePreserving A P P ∧ MeasurePreserving B P P ∧ MeasurePreserving C P P ∧
    ∀ x y, C (B (A (x,y))) = (InvT c y,InvT c x) := by
  intro P A B C
  have hi : MeasurePreserving (InvT c) DH DH := by
    cases c
    · exact MeasurePreserving.id DH
    · exact normalizedCompactHaar_measurePreserving_inv G
  have inv (x : G) : InvT c (InvT c x) = x := by cases c <;> simp
  obtain ⟨ha,hb,hc⟩ := p4Q2PZ37BGS_haar
  have right := (MeasurePreserving.id DH).prod hi
  refine ⟨ha,right.comp hb,?_,?_⟩
  · have h := (hi.prod hi).comp (hc.comp right)
    have eq : Prod.map (InvT c) (InvT c) ∘
        ((fun z : G × G => (z.2⁻¹*z.1,z.2)) ∘ Prod.map id (InvT c)) = C := by
      funext z
      exact Prod.ext rfl (inv z.2)
    rw [eq] at h
    exact h
  · intro x y
    dsimp only [A,B,C]
    cases c <;> simp

theorem p4Q2PZ37BGT_common (b : ℝ) (f : Obs) (e : IE) (U : Cfg) (y : G) :
    CStep b f e (Put U e y) = CStep b f e U := by
  let D : Finset IE := {e}
  let x : ↥D → G := fun _ => y
  have eq : Patch D U x = Put U e y := by
    funext t
    by_cases h : t = e
    · subst t
      simp [p4Q2PZ37AYF_patch,D,x]
    · have hn : t ∉ D := fun ht => h (Finset.mem_singleton.mp ht)
      simp only [p4Q2PZ37AYF_patch,dif_neg hn,if_neg h]
  rw [← eq]
  change (∫ V, f V ∂Single b D (Patch D U x)) = ∫ V, f V ∂Single b D U
  rw [p4Q2PZ37AYY_single_expectation b D (Patch D U x) f f.continuous,
      p4Q2PZ37AYY_single_expectation b D U f f.continuous]
  exact p4Q2PZ37AYY_conditional_patch b D U f x

theorem p4Q2PZ37BGT_heat (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f : Obs) (e : IE) (X Y : Cfg → Cfg) (hx : Continuous X) (hy : Continuous Y)
    (step : ∀ U, ∃ y : G, Y U = Put (X U) e y)
    (R : ℝ) (dom : ∀ g : Obs, (∀ U, 0 ≤ g U) →
      (∫ U, g (X U) ∂μ) ≤ R * (∫ U, g U ∂μ) ∧
      (∫ U, g (Y U) ∂μ) ≤ R * (∫ U, g U ∂μ)) :
    Mom μ (fun U => f (X U) - f (Y U)) ≤ 4*R*CostQ b μ f e := by
  let z := Residual b f e
  let g : Obs := z*z
  obtain ⟨dx,dy⟩ := dom g (fun U => mul_self_nonneg (z U))
  have ix : Integrable (fun U => g (X U)) μ := (g.continuous.comp hx).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have iy : Integrable (fun U => g (Y U)) μ := (g.continuous.comp hy).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have il := ((f.continuous.comp hx).sub (f.continuous.comp hy)).pow 2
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
  have hz : CostQ b μ f e = ∫ U, g U ∂μ := p4Q2PZ37BCA_square μ z
  rw [hz]
  exact cmp.trans (by linarith only [dx,dy])

theorem p4Q2PZ37BGT_lower (v : Ix → G) (g : G) (b : ℝ) :
    Real.exp (-(12*|b|)) ≤
      (∫ y : G, (1 - chi (y*g)) * Wt v b y ∂DH) / Part v b := by
  obtain ⟨hc,hb,hz⟩ := p4Q2PZ37BGI_six v
  obtain ⟨_,top,bot⟩ := p4Q2PZ37BGI_normalizer (Pot v) 6 b hc hb hz
  have pos : 0 < Part v b := lt_of_lt_of_le zero_lt_one bot
  have cc : Continuous (fun y : G => chi (y*g)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  have cw : Continuous (Wt v b) := (continuous_const.mul hc).rexp
  let a := Real.exp (-(|b| * 6))
  have lo : a ≤ ∫ y : G, (1 - chi (y*g)) * Wt v b y ∂DH := by
    have ia := cc.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
    have e : (∫ y : G, (1 - chi (y*g))*a ∂DH) = a := by
      simp_rw [sub_mul,one_mul]
      rw [integral_sub (integrable_const a) (ia.mul_const a),p4Q2PZ37BGG_haar,
        integral_const,probReal_univ,one_smul,sub_zero]
    have ca : Continuous (fun y : G => (1 - chi (y*g))*a) := (continuous_const.sub cc).mul continuous_const
    have cb : Continuous (fun y : G => (1 - chi (y*g))*Wt v b y) := (continuous_const.sub cc).mul cw
    refine e.ge.trans (integral_mono (ca.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (cb.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun y => ?_))
    have t : |b * Pot v y| ≤ |b| * 6 := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg b)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_le.mp t).1)
      (sub_nonneg.mpr (abs_le.mp (p4Q2PZ37AWJ_char_abs _)).2)
  apply (le_div_iff₀ pos).mpr
  refine (mul_le_mul_of_nonneg_left top (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,show -(12*|b|)+|b| * 6 = -(|b| * 6) by ring]
  exact lo

theorem p4Q2PZ37BGT_wilson (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (q : IP) :
    Real.exp (-(12*|b|)) ≤ ∫ U, WE q U ∂μ := by
  let e := IR q 0
  obtain ⟨p,j,hp⟩ := p4Q2PZ37BGL_chart e
  have hc : Continuous (WE q) := continuous_const.sub
    (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont q))
  have h := p4Q2PZ37BBZ_integrate b {e} μ (WE q)
    (by rw [hi {e}]; exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hi {e}] at h
  rw [h.2]
  let a := Real.exp (-(12*|b|))
  have eq : (∫ _U : Cfg, a ∂μ) = a := by rw [integral_const,probReal_univ,one_smul]
  refine eq.ge.trans (integral_mono (integrable_const a) h.1 (fun U => ?_))
  change a ≤ (∫ V, WE q V ∂(SK b {e} U))
  rw [p4Q2PZ37BGL_kernel e p j hp U b (WE q) hc]
  have hh (y : G) : WE q (Put U e y) = 1 - chi (y * Stap U q 0) :=
    congrArg (fun t : ℝ => 1-t) (p4Q2PZ37BGL_face U q 0 y)
  simp_rw [hh]
  exact p4Q2PZ37BGT_lower (Six U p j) (Stap U q 0) b

theorem p4Q2PZ37BGT_scale (a b R D : ℕ → ℝ) (K : ℝ) (μ : ℕ → Measure Cfg)
    [∀ n, IsProbabilityMeasure (μ n)] (hi : ∀ n, ∀ S : Finset IE, SK (b n) S ∘ₘ μ n = μ n)
    (q : ℕ → IP) (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ᶠ n in atTop, 1 ≤ |b n|)
    (high : ∀ᶠ n in atTop, Real.exp (12*|b n|) ≤ R n)
    (hd : ∀ᶠ n in atTop, D n ≤ K) :
    ∀ᶠ n in atTop, a n^2 * D n < b n^2 * (18*(120*(∫ U, WE (q n) U ∂(μ n)))) * (324*R n) :=
  p4Q2PZ37BGS_obstruction a b (fun n => ∫ U, WE (q n) U ∂(μ n)) R D K ha hb
    (Eventually.of_forall (fun n => p4Q2PZ37BGT_wilson (b n) (μ n) (hi n) (q n))) high hd

theorem p4Q2PZ37BGT_triangle (x y z : G) :
    Chord x y ≤ Chord z x + Chord z y := by
  obtain ⟨r,u,hr,hr2,hu⟩ := p4Q2PZ37BGK_direction x y
  have h : chi (1 : G) = 1 := by
    rw [(p4Q2PZ37BCO_character 1 1).1]
    change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
    norm_num
  have t := hu u⁻¹
  rw [inv_mul_cancel,h,mul_one] at t
  change Real.sqrt (2 - 2*chi (x⁻¹*y)) ≤ _
  rw [← hr2,Real.sqrt_sq hr]
  linarith only [t,(abs_le.mp (p4Q2PZ37BGL_chord z x u⁻¹)).1,
    (abs_le.mp (p4Q2PZ37BGL_chord z y u⁻¹)).2]

theorem p4Q2PZ37BGT_point (e : IE) (p : Ix → IP) (j : Ix → Fin 4)
    (chart : Chart e p j) (i k : Ix) (ne : i ≠ k) (U : Cfg) :
    (DeltaE (Six U p j) i k)^2 ≤ 64 * (WE (p i) U + WE (p k) U) := by
  let v := Six U p j
  let z := (U e)⁻¹
  have eq (l : Ix) : Chord z (v l)^2 = 2*WE (p l) U := by
    have h := p4Q2PZ37BGL_face U (p l) (j l) (U e)
    rw [congrFun chart.2.2 l] at h
    have he : Put U e (U e) = U := by
      funext t
      by_cases ht : t = e <;> simp [ht]
    rw [he] at h
    rw [p4Q2PZ37BGM_square]
    change 2*(1-chi (((U e)⁻¹)⁻¹*v l)) = 2*(1-chi (IH U (p l)))
    rw [inv_inv,h]
  have bound := (p4Q2PZ37BGL_projection v i k ne).2
  rw [p4Q2PZ37BGM_signed v i k ne] at bound
  have sq := pow_le_pow_left₀ (abs_nonneg _) (bound.trans
    (mul_le_mul_of_nonneg_left (p4Q2PZ37BGT_triangle (v i) (v k) z) (by norm_num))) 2
  rw [sq_abs] at sq
  change (DeltaE v i k)^2 ≤ _
  nlinarith only [sq,eq i,eq k,sq_nonneg (Chord z (v i) - Chord z (v k))]

theorem p4Q2PZ37BGT_cov (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (e : IE) (p : Ix → IP) (j : Ix → Fin 4) (chart : Chart e p j)
    (i k : Ix) (ne : i ≠ k) (c ε : ℝ)
    (hi : (∫ U, WE (p i) U ∂μ) ≤ ε) (hk : (∫ U, WE (p k) U ∂μ) ≤ ε) :
    let f := SideE p j i k k
    let g := SideE p j i k i
    Mom μ (fun U => DeltaE (Six U p j) i k) ≤ 128*ε ∧
      CrossE μ f f c + CrossE μ g g c - 2*CrossE μ f g c ≤ 128*ε := by
  intro f g
  have int (l : Ix) : Integrable (WE (p l)) μ := by
    have hc : Continuous (WE (p l)) := continuous_const.sub
      (p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont (p l)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cont : Continuous (fun U => DeltaE (Six U p j) i k) := by
    simp_rw [p4Q2PZ37BGN_split p j i k]
    exact (p4Q2PZ37BGN_side p j i k k).sub (p4Q2PZ37BGN_side p j i k i)
  have bd : Mom μ (fun U => DeltaE (Six U p j) i k) ≤
      ∫ U, 64 * (WE (p i) U + WE (p k) U) ∂μ :=
    integral_mono ((cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((int i).add (int k)).const_mul _) (p4Q2PZ37BGT_point e p j chart i k ne)
  rw [integral_const_mul,integral_add (int i) (int k)] at bd
  have h := bd.trans (show 64 * ((∫ U, WE (p i) U ∂μ) + (∫ U, WE (p k) U ∂μ)) ≤ 128*ε by
    linarith only [hi,hk])
  exact ⟨h,(p4Q2PZ37BGN_identity μ p j i k c).symm.le.trans h⟩

theorem p4Q2PZ37BGT_gibbs (ν : Measure Cfg) [IsProbabilityMeasure ν] (D : Finset IE)
    (b : ℝ) (T : Cfg → Cfg) (ht : Continuous T) (hp : MeasurePreserving T ν ν)
    (f : Obs) (hn : ∀ U, 0 ≤ f U) :
    (∫ U, f (T U) * IW b D U ∂ν) ≤
      Real.exp (2 * (Inc D).card * |b|) * (∫ U, f U * IW b D U ∂ν) := by
  let R := Real.exp (2 * (Inc D).card * |b|)
  have hw := p4Q2PZ37AYF_weight_cont b D
  have eq : (∫ U, f (T U) * IW b D (T U) ∂ν) = ∫ U, f U * IW b D U ∂ν := by
    have ct : Continuous (fun U => f U * IW b D U) := f.continuous.mul hw
    have ee := integral_map_of_stronglyMeasurable (μ := ν) hp.measurable ct.stronglyMeasurable
    rw [hp.map_eq] at ee
    exact ee.symm
  rw [← eq,← integral_const_mul]
  refine integral_mono (((f.continuous.comp ht).mul hw).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((continuous_const.mul ((f.continuous.mul hw).comp ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun U => ?_)
  change f (T U)*IW b D U ≤ R * (f (T U)*IW b D (T U))
  rw [mul_left_comm R]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (show 0 < IW b D (T U) from Real.exp_pos _)).mp
    (p4Q2PZ37BGT_density D U (T U) b)) (hn _)

theorem p4Q2PZ37BGT_gap (n : ℕ) (a : ℝ) (ha : 0 < a) (h : (1/2 : ℝ)^n ≤ a) :
    Real.log ((6 : ℝ)^n) - Real.log a ≤ Real.log (n.factorial : ℝ) - Real.log ((1/12 : ℝ)^n) := by
  have hf : 1 ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  have hp : 0 < (n.factorial : ℝ) := lt_of_lt_of_le zero_lt_one hf
  rw [← Real.log_div (by positivity) ha.ne',← Real.log_div hp.ne' (by positivity),
    Real.log_le_log_iff (by positivity) (by positivity),div_le_div_iff₀ ha (by positivity),← mul_pow]
  rw [show (6 : ℝ)*(1/12) = 1/2 by norm_num]
  exact h.trans (le_mul_of_one_le_left ha.le hf)

theorem p4Q2PZ37BGT_row
    (s : Finset (Fin 3 → ℤ)) (i : (Fin 3 → ℤ)) (F : (Fin 3 → ℤ) → ℝ) (b : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (a m C : ℝ) (ha : 0 < a) (hC : 0 ≤ C)
    (β : ℝ) (hb : |β| ≤ 1/6912) (r : ℕ) (u v c : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (rate : 3*((2*m)*a) ≤ 7/23040) (pref : max (u*v) c * Real.exp ((7/23040 : ℝ)*(r : ℝ)) ≤ C)
    (mix : ∀ l ∈ s, ∃ n : ℕ, (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs) ≤ 3 * (n : ℝ) ∧ |F l| ≤ u*v ∧
      (r < n → |F l| ≤ c * Real.exp (-(7/23040 : ℝ)*((n-r : ℕ) : ℝ))))
    (near : ∀ l ∈ s, a < Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) →
      ∃ (t : Finset ℕ) (n : ℕ) (code : ℕ → Fin n → Ix) (g : G) (v : Ix → G) (w : ℕ → ℝ),
        Set.InjOn code ↑t ∧ (1/2 : ℝ)^n ≤ a ∧
        (∀ j ∈ t, |w j| ≤ C * Real.exp (-(m*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) ∧
        (∑ k ∈ s, if b k = l then F k else 0) =
          ∑ j ∈ t, ((β^n / (n.factorial : ℝ)) *
            (∫ y : G, chi (y*g) * (∏ d : Fin n, chi (y*v (code j d))) ∂DH)) * w j)
    (far : ∀ l ∈ s, Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) ≤ a → ∀ k ∈ s, b k = l ↔ k = l)
    (_stay : ∀ k ∈ s, b k ∈ s) (A : ℝ) (haA : a ≤ A) (hm : 0 < m) :
    (∑ l ∈ s, a^3 * Real.exp ((m/2*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)) *
      |∑ k ∈ s, if b k = l then F k else 0|) ≤ a*C*(A+2/(m/2))^3 := by
  refine p4Q2PZ37BGR_row s i F b a m C ha hC β hb r u v c hu hv rate pref mix ?_ far _stay A haA hm
  intro l hl h
  obtain ⟨t,n,code,g,v',w,inj,cut,bd,eq⟩ := near l hl h
  have z := p4Q2PZ37BGG_residual t n code inj β (1/12) a C
    (Real.exp (-(m*a)*(((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))) (by norm_num)
    (hb.trans (by norm_num)) ha hC (Real.exp_pos _).le g v' w bd (p4Q2PZ37BGT_gap n a ha cut)
  rw [← eq] at z
  refine ⟨1,|∑ k ∈ s, if b k = l then F k else 0| / 324,zero_le_one,?_,?_⟩
  · exact le_of_eq (by ring)
  · linarith only [z]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_geometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_signed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_common
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_heat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_triangle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_point
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_cov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_gibbs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGT_row
