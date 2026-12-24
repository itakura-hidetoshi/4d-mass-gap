import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralEdgeTransportLocalPathsHeatComparisonV5_PZ37BGP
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
set_option maxHeartbeats 18000000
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
local instance bgqProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BGQ_finite (b : ℝ) (S J : Finset IE) (sub : J ⊆ S) (A : Cfg)
    (f : Obs) (hl : Local J f) :
    ⟪Lift b S A f,-Gen b S A (Lift b S A f)⟫_ℝ = ∑ e ∈ J, CostQ b (Single b S A) f e := by
  let w := fun e => CostQ b (Single b S A) f e
  have zero (e : IE) (_h : e ∈ S) (he : e ∉ J) : w e = 0 := by
    have eq : CStep b f e = f := ContinuousMap.ext fun X =>
      congrFun (p4Q2PZ37BBG_outside b e J he f f.continuous hl) X
    change ‖Lift b S A (f - CStep b f e)‖^2 = 0
    rw [eq,sub_self,map_zero,norm_zero]
    norm_num
  rw [p4Q2PZ37AZU_generator_energy,p4Q2PZ37AZU_dirichlet_residual_sum]
  refine Eq.trans ?_ (Finset.sum_subset sub zero).symm
  refine Eq.trans ?_ (Finset.sum_attach S w)
  apply Finset.sum_congr rfl
  intro e _
  rw [p4Q2PZ37AZS_refresh_toLp]
  change ‖Lift b S A f - Lift b S A (CStep b f e.val)‖^2 =
    ‖Lift b S A (f - CStep b f e.val)‖^2
  rw [map_sub]

theorem p4Q2PZ37BGQ_conditional (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (f : Obs) (e : IE) :
    CostQ b μ f e = ∫ U, (f U - μ[(fun X => f X) | Ext {e}] U)^2 ∂μ := by
  have hd := p4Q2PZ37BBZ_dlr b {e} μ (hi _) f f.continuous.measurable
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  refine (p4Q2PZ37BCA_square μ (Residual b f e)).trans ?_
  apply integral_congr_ae
  filter_upwards [hd] with U h
  change (f U - CStep b f e U)*(f U - CStep b f e U) = _
  change CStep b f e U = μ[(fun X => f X) | Ext {e}] U at h
  rw [h,pow_two]

theorem p4Q2PZ37BGQ_remainder (b : ℝ) (S : Finset IE) (A : Cfg)
    (x : Hil[Single b S A]) (t : ℝ) (ht : 0 < t) :
    |t⁻¹ * ⟪x,x - T2 b S A t x⟫_ℝ - ⟪x,-Gen b S A x⟫_ℝ| ≤ ‖Gen b S A x‖^2 * t := by
  let g := Gen b S A x
  let y := fun s : ℝ => T2 b S A s x
  let u := fun s : ℝ => ⟪x,y s⟫_ℝ - s * ⟪x,g⟫_ℝ
  have y0 : y 0 = x := by unfold y; rw [p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply]
  have hd (s : ℝ) : HasDerivAt u ⟪g,y s - x⟫_ℝ s := by
    have h : HasDerivAt (fun r : ℝ => ⟪x,y r⟫_ℝ) ⟪x,Gen b S A (y s)⟫_ℝ s :=
      (innerSL ℝ x).hasFDerivAt.comp_hasDerivAt s (p4Q2PZ37BAA_semigroup_derivative b S A x s)
    have h' := h.sub ((hasDerivAt_id' s).mul_const ⟪x,g⟫_ℝ)
    rw [one_mul] at h'
    have heq : ⟪g,y s⟫_ℝ = ⟪x,Gen b S A (y s)⟫_ℝ := by
      unfold g
      rw [p4Q2PZ37AZU_generator_inner_symmetric]
    rw [inner_sub_right,heq,real_inner_comm x g]
    exact h'
  have bd (s : ℝ) (hs : s ∈ Set.Icc 0 t) : ‖⟪g,y s - x⟫_ℝ‖ ≤ ‖g‖^2 * t := by
    have ho := p4Q2PZ37BCD_orbit b S A x ⟨s,hs.1⟩ 0
    change ‖y s - y 0‖ ≤ ‖g‖ * ‖s - (0:ℝ)‖ at ho
    rw [y0,sub_zero,Real.norm_of_nonneg hs.1] at ho
    rw [Real.norm_eq_abs,pow_two,mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (ho.trans (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg g))) (norm_nonneg g))
  have h := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) bd (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le)
  rw [sub_zero,Real.norm_of_nonneg ht.le,Real.norm_eq_abs] at h
  have eq : t⁻¹ * ⟪x,x - T2 b S A t x⟫_ℝ - ⟪x,-Gen b S A x⟫_ℝ =
      t⁻¹ * (u 0 - u t) := by
    change t⁻¹ * ⟪x,x - y t⟫_ℝ - ⟪x,-g⟫_ℝ = _
    unfold u
    rw [y0,inner_sub_right,inner_neg_right]
    field_simp
    ring
  rw [eq,abs_mul,abs_of_pos (inv_pos.mpr ht),abs_sub_comm,inv_mul_le_iff₀ ht]
  exact h.trans_eq (mul_comm _ _)

theorem p4Q2PZ37BGQ_short (b : ℝ) (S J : Finset IE) (sub : J ⊆ S) (A : Cfg)
    (f : Obs) (hl : Local J f) (t : NNReal) (ht : 0 < (t : ℝ)) :
    |(t : ℝ)⁻¹ * (‖Lift b S A f‖^2 - Pair b t S A f f) -
      (∑ e ∈ J, CostQ b (Single b S A) f e)| ≤
        ((J.card : ℝ)*(2*‖Lift b S A f‖))^2 * (t : ℝ) := by
  have h := p4Q2PZ37BGQ_remainder b S A (Lift b S A f) t ht
  rw [inner_sub_right,real_inner_self_eq_norm_sq,p4Q2PZ37BGQ_finite b S J sub A f hl] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (p4Q2PZ37BCD_generator b S J sub A f hl) 2) ht.le)

theorem p4Q2PZ37BGQ_static (b : ℝ) (hb : |b| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (S : ℕ → Finset IE) (A : ℕ → Cfg) (hs : ∀ J : Finset IE, ∀ᶠ n in atTop, J ⊆ S n)
    (J : Finset IE) (f : Obs) :
    Tendsto (fun n => ∑ e ∈ J, CostQ b (Single b (S n) (A n)) f e) atTop
      (𝓝 (∑ e ∈ J, CostQ b μ f e)) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert e J he ih =>
    have h := p4Q2PZ37BCA_norm μ (fun n => Single b (S n) (A n))
      (fun g => p4Q2PZ37BCE_static b hb μ hi g S A hs) (Residual b f e)
    simp only [Finset.sum_insert he]
    exact (h.pow 2).add ih

theorem p4Q2PZ37BGQ_decomposition (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧
      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧
      (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧
      ∀ (J : Finset IE) (f : Obs), Local J f →
        Heat(T,I2[μ] f) = (∑ e ∈ J, ∫ U, (f U - μ[(fun X => f X) | Ext {e}] U)^2 ∂μ) ∧
        BddAbove (Set.range fun n : ℕ => Q(T,I2[μ] f,n)) ∧
        ∀ S : Cfg → Cfg, MeasurePreserving S μ μ →
          Mom μ (fun U => f U - f (S U)) / 2 ≤ (192/95)*Heat(T,I2[μ] f) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hq⟩ := p4Q2PZ37BGP_heat beta hb
  letI : IsProbabilityMeasure μ := hp
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,?_⟩
  intro J f hf
  refine ⟨?_,hq J f hf⟩
  let g : D := ⟨f,(hd f).2 ⟨J,hf⟩⟩
  let x := I2[μ] f
  let v := ∑ e ∈ J, CostQ beta μ f e
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  have nrm := p4Q2PZ37BCD_norm beta μ T hz f S A (ht 0 g g S A hs)
  have stat := p4Q2PZ37BGQ_static beta hb μ hi S A hs J f
  have bound (n : ℕ) : |Q(T,x,n) - v| ≤ ((J.card : ℝ)*(2*‖x‖))^2 * DT(n) := by
    let t := Real.toNNReal DT(n)
    have eq : (t : ℝ) = DT(n) := Real.coe_toNNReal _ (by positivity)
    have pos : 0 < (t : ℝ) := by rw [eq]; positivity
    change |DT(n)⁻¹ * ⟪x,x - T t x⟫_ℝ - v| ≤ _
    rw [inner_sub_right,real_inner_self_eq_norm_sq,← eq]
    apply le_of_tendsto_of_tendsto
      ((((nrm.pow 2).sub (ht t g g S A hs)).const_mul (t : ℝ)⁻¹).sub stat).abs
      ((((nrm.const_mul 2).const_mul (J.card : ℝ)).pow 2).mul_const (t : ℝ))
    filter_upwards [hs J] with l h
    exact p4Q2PZ37BGQ_short beta (S l) J h (A l) f hf t pos
  obtain ⟨V,hV,hlim,_⟩ := p4Q2PZ37BCK_closed T (p4Q2PZ37BCK_steps T hn ha hadj)
  have lim := (hlim x ((hV x).2 (hq J f hf).1)).2
  have z : Tendsto (fun n : ℕ => ((J.card : ℝ)*(2*‖x‖))^2 * DT(n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (((J.card : ℝ)*(2*‖x‖))^2)
  have eq : Heat(T,x) = v := sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto (lim.sub_const v).abs z (Eventually.of_forall bound)))
  exact eq.trans (Finset.sum_congr rfl fun e _ => p4Q2PZ37BGQ_conditional beta μ hi f e)

theorem p4Q2PZ37BGQ_arms :
    Function.Injective Arm ∧ ∀ r : IE ≃ IE, (Foot r).card = 18 := by
  let code := fun e : IE => (e.2, 5 * e.1 0 + e.1 1 + 2 * e.1 2 + 3 * e.1 3)
  have test : ∀ a b : Ix × Fin 3, code (Arm a) = code (Arm b) → a = b := by
    unfold code
    decide
  have inj : Function.Injective Arm := fun a b h => test a b (congrArg code h)
  have count (L : Ix × Fin 3 → IE) (h : Function.Injective L) :
      (Finset.image L Finset.univ).card = 18 := by
    rw [Finset.card_image_of_injective _ h]
    norm_num [Fintype.card_prod]
  exact ⟨inj,fun r => count (fun a => r (Arm a)) (r.injective.comp inj)⟩

theorem p4Q2PZ37BGQ_congestion (r : IE ≃ IE) (s : Finset Site) (e : IE) :
    (s.filter (fun x => ∃ l ∈ Foot r, (l.1 + x,l.2) = e)).card ≤ 18 := by
  have bound (D : Finset IE) (hd : D.card = 18) :
      (s.filter (fun x => ∃ l ∈ D, (l.1 + x,l.2) = e)).card ≤ 18 := by
    have sub : s.filter (fun x => ∃ l ∈ D, (l.1 + x,l.2) = e) ⊆
        D.image (fun l => e.1 - l.1) := by
      intro x hx
      obtain ⟨l,hl,h⟩ := (Finset.mem_filter.mp hx).2
      have eq : l.1 + x = e.1 := congrArg Prod.fst h
      exact Finset.mem_image.mpr ⟨l,hl,by rw [← eq,add_comm,add_sub_cancel_right]⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans hd.le)
  exact bound (Foot r) (p4Q2PZ37BGQ_arms.2 r)

theorem p4Q2PZ37BGQ_untouched (r : IE ≃ IE) (U V : Cfg) (l : Ix)
    (a : ∀ t : Fin 3, U (r (Arm (l,t))) = V (r (Arm (l,t)))) :
    Six (ReadAt r U) Fan Slot l = Six (ReadAt r V) Fan Slot l := by

    rcases l with ⟨d,b⟩
    cases b
    · refine (p4Q2PZ37BGO_words (ReadAt r U) d).1.trans (Eq.trans ?_ (p4Q2PZ37BGO_words (ReadAt r V) d).1.symm)
      exact congrArg₂ (fun x y : G => x * y⁻¹)
        (congrArg₂ (fun x y : G => x * y⁻¹) (a 0) (a 1)) (a 2)
    · refine (p4Q2PZ37BGO_words (ReadAt r U) d).2.trans (Eq.trans ?_ (p4Q2PZ37BGO_words (ReadAt r V) d).2.symm)
      exact congrArg₂ (fun x y : G => x * y)
        (congrArg₂ (fun x y : G => x⁻¹ * y⁻¹) (a 0) (a 1)) (a 2)

theorem p4Q2PZ37BGQ_change (v w : Ix → G) (i k u : Ix) (ne : i ≠ k)
    (same : ∀ l, l ≠ u → v l = w l) :
    let s := (Finset.univ.erase i).erase k
    |(∑ l ∈ s, En (v k) (v l)) - (∑ l ∈ s, En (w k) (w l))| ≤
      (if k = u then 4 else if u ∈ s then 1 else 0) * Chord (v u) (w u) := by
  intro s
  let d := fun l => En (v k) (v l) - En (w k) (w l)
  rw [← Finset.sum_sub_distrib]
  change |∑ l ∈ s, d l| ≤ _
  have aux (x y z : G) : |En z x - En z y| ≤ Chord x y := by
    change |(1 - chi (z⁻¹*x)) - (1 - chi (z⁻¹*y))| ≤ _
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact p4Q2PZ37BGL_chord x y z⁻¹
  have sym (x y : G) : En x y = En y x := by
    change 1 - chi (x⁻¹*y) = 1 - chi (y⁻¹*x)
    rw [← p4Q2PZ37BGH_inv (x⁻¹*y),mul_inv_rev,inv_inv]
  by_cases h : k = u
  · rw [if_pos h]
    have hk : k ∈ (Finset.univ.erase i) := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
    have card : s.card = 4 := by
      unfold s
      rw [Finset.card_erase_of_mem hk,Finset.card_erase_of_mem (Finset.mem_univ i)]
      norm_num [Fintype.card_prod]
    have bd (l : Ix) (hl : l ∈ s) : |d l| ≤ Chord (v u) (w u) := by
      have lne : l ≠ u := fun e => (Finset.mem_erase.mp hl).1 (e.trans h.symm)
      unfold d
      rw [h,same l lne,sym (v u) (w l),sym (w u) (w l)]
      exact aux _ _ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum bd).trans ?_)
    rw [Finset.sum_const,card,nsmul_eq_mul]
    norm_num
  rw [if_neg h]
  have zero (l : Ix) (_hl : l ∈ s) (hn : l ≠ u) : d l = 0 := by
    unfold d
    rw [same k h,same l hn,sub_self]
  by_cases hu : u ∈ s
  · rw [if_pos hu,one_mul,Finset.sum_eq_single_of_mem u hu zero]
    unfold d
    rw [same k h]
    exact aux _ _ _
  · rw [if_neg hu,zero_mul,Finset.sum_eq_zero (fun l hl => zero l hl (fun e => hu (e ▸ hl))),abs_zero]

theorem p4Q2PZ37BGQ_update (r : IE ≃ IE) (U : Cfg) (y : G) (i k u : Ix)
    (t : Fin 3) (ne : i ≠ k) :
    let V := Put U (r (Arm (u,t))) y
    let s := (Finset.univ.erase i).erase k
    |SideE Fan Slot i k k (ReadAt r U) - SideE Fan Slot i k k (ReadAt r V)| ≤
      (if k = u then 4 else if u ∈ s then 1 else 0) *
        Chord (Six (ReadAt r U) Fan Slot u) (Six (ReadAt r V) Fan Slot u) := by
  intro V s
  have same (l : Ix) (h : l ≠ u) :
      Six (ReadAt r U) Fan Slot l = Six (ReadAt r V) Fan Slot l := by
    apply p4Q2PZ37BGQ_untouched r U V l
    intro j
    have hn : r (Arm (l,j)) ≠ r (Arm (u,t)) :=
      fun e => h (congrArg Prod.fst (p4Q2PZ37BGQ_arms.1 (r.injective e)))
    exact (if_neg hn).symm
  exact p4Q2PZ37BGQ_change (Six (ReadAt r U) Fan Slot) (Six (ReadAt r V) Fan Slot) i k u ne same

theorem p4Q2PZ37BGQ_gibbs (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f : Obs) (e : IE) (B : Set Cfg) (hm : MeasurableSet B)
    (d M : ℝ) (_hd : 0 ≤ d) (_hM : 0 ≤ M)
    (good : ∀ U ∉ B, |Residual b f e U| ≤ d)
    (bad : ∀ U ∈ B, |Residual b f e U| ≤ M) :
    CostQ b μ f e ≤ d^2 + μ.real B * M^2 := by
  let z := Residual b f e
  have hi : Integrable (fun U => z U * z U) μ :=
    (z.continuous.mul z.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (B.indicator (fun _ : Cfg => M^2)) μ := (integrable_const _).indicator hm
  refine (p4Q2PZ37BCA_square μ z).le.trans ?_
  have h : (∫ U, z U * z U ∂μ) ≤ ∫ U, d^2 + B.indicator (fun _ => M^2) U ∂μ := by
    refine integral_mono hi ((integrable_const _).add hj) ?_
    intro U
    change z U * z U ≤ d^2 + B.indicator (fun _ => M^2) U
    rw [← pow_two,← sq_abs]
    by_cases hu : U ∈ B
    · rw [Set.indicator_of_mem hu]
      exact (pow_le_pow_left₀ (abs_nonneg _) (bad U hu) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [Set.indicator_of_notMem hu,add_zero]
      exact pow_le_pow_left₀ (abs_nonneg _) (good U hu) 2
  rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul,
    integral_indicator hm,setIntegral_const,smul_eq_mul] at h
  exact h

theorem p4Q2PZ37BGQ_entropy (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (f : Obs) (J : Finset IE) (hj : J.card = 18)
    (B : IE → Set Cfg) (hm : ∀ e ∈ J, MeasurableSet (B e))
    (d M E : ℝ) (hd : 0 ≤ d) (hM : 0 ≤ M)
    (good : ∀ e ∈ J, ∀ U ∉ B e, |Residual b f e U| ≤ d)
    (bad : ∀ e ∈ J, ∀ U ∈ B e, |Residual b f e U| ≤ M)
    (tail : ∀ e ∈ J, μ.real (B e) ≤ Real.exp (-E)) :
    (∑ e ∈ J, CostQ b μ f e) ≤ Real.exp (Real.log 18) * (d^2 + Real.exp (-E)*M^2) := by
  calc
    _ ≤ ∑ _e ∈ J, (d^2 + Real.exp (-E)*M^2) := by
      refine Finset.sum_le_sum fun e he => ?_
      exact (p4Q2PZ37BGQ_gibbs b μ f e (B e) (hm e he) d M hd hM (good e he) (bad e he)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (tail e he) (sq_nonneg _)))
    _ = _ := by rw [Finset.sum_const,hj,nsmul_eq_mul,Real.exp_log (by norm_num : (0:ℝ) < 18)]; norm_num

theorem p4Q2PZ37BGQ_scale (a b D m : ℝ) (ha : 0 < a) (hb : b ≠ 0)
    (hd : 0 < D) (hm : 0 < m) :
    b^2 * (18*m) ≤ a^2 * D ↔
      Real.log 18 + 2*Real.log |b| - 2*Real.log a - Real.log D ≤ -Real.log m := by
  have h1 : 0 < b^2 := sq_pos_of_ne_zero hb
  have h2 : 0 < a^2 := by positivity
  rw [← Real.log_le_log_iff (mul_pos h1 (by positivity)) (mul_pos h2 hd),
    Real.log_mul h1.ne' (by positivity),Real.log_mul h2.ne' hd.ne',
    Real.log_mul (by norm_num : (18:ℝ) ≠ 0) hm.ne',← sq_abs b,
    Real.log_pow,Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

theorem p4Q2PZ37BGQ_obstruction (a b D m : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (K : ℝ) (hD : ∀ᶠ n in atTop, D n ≤ K)
    (hb : ∀ᶠ n in atTop, 1 ≤ |b n|) (c : ℝ) (hc : 0 < c)
    (hm : ∀ᶠ n in atTop, c ≤ m n) :
    ∀ᶠ n in atTop, a n ^ 2 * D n < b n ^ 2 * (18*m n) := by
  have h : Tendsto (fun n => a n ^ 2 * K) atTop (𝓝 0) := by simpa using (ha.pow 2).mul_const K
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < 18*c by positivity)),hb,hm,hD] with n hn hbn hmn hd
  have hsq : 1 ≤ b n ^ 2 := by
    rw [← sq_abs]
    nlinarith only [hbn,sq_nonneg (|b n| - 1)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
    (lt_of_lt_of_le hn (by nlinarith only [hmn,hc,mul_nonneg (sub_nonneg.mpr hsq) (hc.le.trans hmn)]))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_conditional
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_remainder
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_short
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_static
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_decomposition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_arms
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_congestion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_untouched
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_change
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_update
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_gibbs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGQ_obstruction
