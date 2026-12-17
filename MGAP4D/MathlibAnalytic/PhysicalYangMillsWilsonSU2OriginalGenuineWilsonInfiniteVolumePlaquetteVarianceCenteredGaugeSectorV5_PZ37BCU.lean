import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeGaugeInvariantEntropyYoshidaV5_PZ37BCT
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
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bcuProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "NN" => p4Q2PZ37BAA_nonnegative

local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local notation "Tilt" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) (a : ℝ) (X : Cfg) =>
  1 + (f X - (∫ Y, f Y ∂μ))/(2*a))
local notation "Cost" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) (a : ℝ) =>
  ∫ X, Psi (Tilt μ f a X) ∂μ)
local notation "Amp" => (fun (J F : Finset IE) (a b h : ℝ) =>
  2*a*b*((1 + 4*(Finset.card F : ℝ))*Real.sqrt (2*h) + (Finset.card J : ℝ)/9))


local notation "RG(" T "," x "," y ")" =>
  (Tendsto (fun h : ℝ => h⁻¹ • (T (Real.toNNReal h) x - x)) (𝓝[>] (0 : ℝ)) (𝓝 y))

local notation "DT(" n ")" => ((1/2 : ℝ) ^ (n : ℕ))
local notation "Q(" T "," x "," n ")" =>
  (DT(n)⁻¹ * ⟪x,x - T (Real.toNNReal DT(n)) x⟫_ℝ)
local notation "En(" T "," x ")" => (⨆ n : ℕ, Q(T,x,n))

local notation "Phi" => (fun x : ℝ => x * Real.log x)
local notation "Rate(" t ")" => (Real.exp (-(7/20 : ℝ)*(t : ℝ)))
local notation "Hx(" μ "," x "," y ")" =>
  (⟪y,x⟫_ℝ - Phi ⟪I2[μ] 1,x⟫_ℝ)

local notation "Abs" => p4Q2PZ37BAX_absL2
local notation "R" => p4Q2PZ37AZF_refresh
local notation "qβ" => p4Q2PZ37AYV_rate


local notation "Site" => IntegerHypercubicVertex
local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Tip" => (fun e : IE => integerHypercubicShift (Prod.fst e) (Prod.snd e))
local notation "Src" => (fun s : Link => ite (Prod.snd s = true) (Prod.fst (Prod.fst s)) (Tip (Prod.fst s)))
local notation "Dst" => (fun s : Link => ite (Prod.snd s = true) (Tip (Prod.fst s)) (Prod.fst (Prod.fst s)))
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Gauge" => (fun (h : Site → G) (U : Cfg) (e : IE) => h (Prod.fst e) * U e * (h (Tip e))⁻¹)
local notation "Joins" => (fun (p : Walk) (a b : Site) =>
  List.foldr (fun (s : Link) (k : Site → Prop) (v : Site) => v = Src s ∧ k (Dst s))
    (fun v => v = b) p a)
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "W" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "Supp" => (fun p : Walk => List.toFinset (List.map Prod.fst p))
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))


local notation "DH" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "Wt" => p4Q2PZ37AYF_weight
local notation "CondD" => p4Q2PZ37AYF_conditional
local notation "ActD" => (fun (D : Finset IE) (h : Site → G) (x : D → G) (e : D) =>
  h (Prod.fst (Subtype.val e)) * x e * (h (Tip (Subtype.val e)))⁻¹)
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "PB" => (fun (h : Site → G) (f : Obs) =>
  (ContinuousMap.mk (fun U => f (Gauge h U)) (Continuous.comp (ContinuousMap.continuous f) (p4Q2PZ37BCP_cont h)) : Obs))
local notation "Pull" => (fun (h : Site → G) {μ ν : Measure Cfg}
    (m : MeasurePreserving (Gauge h) μ ν) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Gauge h) m : Hil[ν] →ₗᵢ[ℝ] Hil[μ]))
local notation "RefL" => p4Q2PZ37AZS_refreshL2
local notation "RefC" => p4Q2PZ37AZS_refreshMap
local notation "Gen" => p4Q2PZ37AZU_generator

local notation "Pone" => (fun (h : Site → G) {μ : Measure Cfg}
    (m : MeasurePreserving (Gauge h) μ μ) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Gauge h) m : L μ →ₗᵢ[ℝ] L μ))

local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopF" => W (Face SqFace)

theorem p4Q2PZ37BCU_haar (D : Finset IE) :
    Measure.IsOpenPosMeasure (DH D) := by
  letI : Measure.IsMulLeftInvariant (normalizedCompactHaar G) := by
    constructor
    intro a
    simpa using (normalizedCompactHaar_measurePreserving_mul_left_right G a 1).map_eq
  letI : Measure.IsOpenPosMeasure (normalizedCompactHaar G) :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ
      (by simp)
  unfold p4Q2PZ37AYF_haar
  infer_instance

theorem p4Q2PZ37BCU_conditional (beta : ℝ) (D : Finset IE) (f : Obs)
    (hl : Local D f) (hn : ∀ U, 0 ≤ f U) (U : Cfg) (hu : 0 < f U) (A : Cfg) :
    0 < R beta D f A := by
  unfold p4Q2PZ37AZF_refresh
  rw [p4Q2PZ37AYY_single_expectation beta D A f f.continuous]
  apply div_pos _ (p4Q2PZ37AYF_normalizer_pos beta D A)
  letI := p4Q2PZ37AYF_haar_probability D
  letI := p4Q2PZ37BCU_haar D
  let x : D → G := fun e => U e.val
  have hx : f (Patch D A x) = f U := by
    apply hl
    intro e he
    simp [p4Q2PZ37AYF_patch,he,x]
  have hc : Continuous (fun y : D → G => f (Patch D A y) * Wt beta D (Patch D A y)) :=
    (f.continuous.mul (p4Q2PZ37AYF_weight_cont beta D)).comp
      ((p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id))
  exact integral_pos_of_integrable_nonneg_nonzero (x := x) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun y => mul_nonneg (hn _) (Real.exp_pos _).le)
    (mul_pos (hx.symm ▸ hu : 0 < f (Patch D A x)) (Real.exp_pos _)).ne'

theorem p4Q2PZ37BCU_positive (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (hi : p4Q2PZ37AYY_singleKernel beta D ∘ₘ μ = μ)
    (f : Obs) (hl : Local D f) (hn : ∀ U, 0 ≤ f U) (U : Cfg) (hu : 0 < f U) :
    0 < ∫ X, f X ∂μ := by
  rw [← (p4Q2PZ37BBZ_invariant beta μ D).mp hi f]
  have hp := p4Q2PZ37BCU_conditional beta D f hl hn U hu
  have hc := p4Q2PZ37AZF_refresh_cont beta D f f.continuous
  rw [integral_pos_iff_support_of_nonneg (fun A => (hp A).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hs : Function.support (R beta D f) = Set.univ :=
    Set.eq_univ_of_forall (fun A => (hp A).ne')
  rw [hs,measure_univ]
  exact zero_lt_one

theorem p4Q2PZ37BCU_face :
    ∃ z : G, (z : Matrix (Fin 2) (Fin 2) ℂ) = -1 ∧
      LoopF (fun _ => 1) = 1 ∧ LoopF (fun e => if e = IR SqFace 0 then z else 1) = -1 := by
  let z : G := ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    simp [Matrix.det_neg]⟩
  have hv (a : G) : LoopF (fun e => if e = IR SqFace 0 then a else 1) = chi a := by
    let p := SqFace
    have h1 : IR p 1 ≠ IR p 0 := fun h => by
      have bad : (1 : Fin 4) = 0 := congrArg Prod.snd h
      exact (by decide : (1 : Fin 4) ≠ 0) bad
    have h2 : IR p 2 ≠ IR p 0 := fun h => by
      have bad : (1 : ℤ) = 0 := congrArg (fun e : IE => e.1 1) h
      exact one_ne_zero bad
    have h3 : IR p 3 ≠ IR p 0 := fun h => by
      have bad : (1 : Fin 4) = 0 := congrArg Prod.snd h
      exact (by decide : (1 : Fin 4) ≠ 0) bad
    change chi (Hol (fun e => if e = IR p 0 then a else 1) (Face p)) = chi a
    refine (congrArg chi (p4Q2PZ37BCO_face p (fun e => if e = IR p 0 then a else 1)).2).trans ?_
    simp [p4Q2PZ37AYE_holonomy,h1,h2,h3]
  refine ⟨z,rfl,?_,?_⟩
  · have h : chi (1 : G) = 1 := by
      rw [(p4Q2PZ37BCO_character 1 1).1]
      change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
      norm_num
    simpa using (hv 1).trans h
  · rw [hv,(p4Q2PZ37BCO_character z 1).1]
    change (Matrix.trace (-1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = -1
    norm_num

theorem p4Q2PZ37BCU_variance (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ D : Finset IE, p4Q2PZ37AYY_singleKernel beta D ∘ₘ μ = μ) (c : ℝ) :
    0 < ∫ X, (LoopF X - c)^2 ∂μ := by
  obtain ⟨hc,hl,_⟩ := p4Q2PZ37BCO_observable (Face SqFace)
  let f : Obs := ⟨fun X => (LoopF X - c)^2,(hc.sub continuous_const).pow 2⟩
  have hloc : Local (Supp (Face SqFace)) f := by
    intro X Y h
    exact congrArg (fun t : ℝ => (t-c)^2) (hl X Y h)
  obtain ⟨z,_,ha,hb⟩ := p4Q2PZ37BCU_face
  have ex : ∃ X, LoopF X ≠ c := by
    by_contra! h
    linarith only [ha,hb,h (fun _ => 1),h (fun e => if e = IR SqFace 0 then z else 1)]
  obtain ⟨X,hX⟩ := ex
  exact p4Q2PZ37BCU_positive beta μ _ (hi _) f hloc (fun _ => sq_nonneg _) X
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hX))

local notation "Cent(" μ ")" => (fun U : Cfg => LoopF U - (∫ X, LoopF X ∂μ))

theorem p4Q2PZ37BCU_witness (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ D : Finset IE, p4Q2PZ37AYY_singleKernel beta D ∘ₘ μ = μ)
    (hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ)
    (C : Submodule ℝ Hil[μ])
    (hm : ∀ x : Hil[μ], x ∈ C ↔ (∀ h : Site → G, Pull h (hg h) x = x) ∧ (∫ X, x X ∂μ) = 0) :
    Nontrivial C ∧ 0 < (∫ X, (Cent(μ) X)^2 ∂μ) ∧
      ∃ x : Hil[μ], x ∈ C ∧ x ≠ 0 ∧ ∀ᵐ X ∂μ, x X = Cent(μ) X := by
  have hc := (p4Q2PZ37BCO_observable (Face SqFace)).1
  let f : Obs := ⟨Cent(μ),hc.sub continuous_const⟩
  let x := I2[μ] f
  have ae : ∀ᵐ X ∂μ, x X = Cent(μ) X :=
    ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) f
  have mem : x ∈ C := by
    apply (hm x).mpr
    constructor
    · intro h
      have eq : PB h f = f := by
        ext U
        exact congrArg (fun t : ℝ => t - (∫ X, LoopF X ∂μ))
          (p4Q2PZ37BCO_closed (Face SqFace) (Prod.fst SqFace) (p4Q2PZ37BCO_face SqFace U).1 h U)
      exact (p4Q2PZ37BCQ_pull h (hg h) f).trans (congrArg (I2[μ]) eq)
    · rw [integral_congr_ae ae,integral_sub
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
      simp
  have hv := p4Q2PZ37BCU_variance beta μ hi (∫ X, LoopF X ∂μ)
  have ne : x ≠ 0 := by
    intro hz
    rw [hz] at ae
    apply hv.ne'
    calc
      _ = ∫ _X : Cfg, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae,Lp.coeFn_zero ℝ (2 : ℝ≥0∞) μ] with X h k
        have hh : Cent(μ) X = 0 := h.symm.trans k
        exact (congrArg (fun t : ℝ => t^2) hh).trans (by norm_num)
      _ = 0 := integral_zero _ _
  exact ⟨⟨⟨⟨x,mem⟩,0,fun h => ne (congrArg Subtype.val h)⟩⟩,hv,x,mem,ne,ae⟩

theorem p4Q2PZ37BCU_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
      ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]), (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧ ∃ hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ, (∃ C : Submodule ℝ Hil[μ], (Nontrivial C ∧ 0 < (∫ X, (Cent(μ) X)^2 ∂μ) ∧ ∃ x : Hil[μ], x ∈ C ∧ x ≠ 0 ∧ ∀ᵐ X ∂μ, x X = Cent(μ) X) ∧ IsClosed (C : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ C ↔ (∀ h : Site → G, Pull h (hg h) x = x) ∧ (∫ X, x X ∂μ) = 0) ∧ (∀ t x, x ∈ C → T t x ∈ C) ∧ ∃ B : NNReal → C →L[ℝ] C, (∀ t (x : C), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧
      (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : C, Continuous (fun t => B t x)) ∧ (∀ t (x y : C), ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) ∧ (∀ t (x : C), ‖B t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖B t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖) ∧ ∃ A : Submodule ℝ (C × C), IsClosed (A : Set (C × C)) ∧ (∀ x y : C, (x,y) ∈ A ↔ RG(B,x,y)) ∧
      (∀ x y : C, (x,y) ∈ A → RG(T,x.val,y.val)) ∧ (∀ x y z : C, (x,y) ∈ A → (x,z) ∈ A → y = z) ∧ Dense {x : C | ∃ y : C, (x,y) ∈ A} ∧ (∀ x y : C, (x,y) ∈ A ↔ ∀ u v : C, (u,v) ∈ A → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ) ∧ (∀ x y : C, (x,y) ∈ A → (1-72*|beta|)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ ∧ (95/96)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ) ∧ (∀ a : ℝ, a < 1-72*|beta| → ∃ Rv : C →L[ℝ] C, ‖Rv‖ ≤ (1-72*|beta|-a)⁻¹ ∧
      ∀ f x : C, Rv f = x ↔ (x,-f - a • x) ∈ A) ∧ {a : ℝ | ¬ ∃ Rv : C →L[ℝ] C, ∀ f x : C, Rv f = x ↔ (x,-f - a • x) ∈ A} ⊆ Set.Ici (1-72*|beta|)) ∧ (∃ K : Submodule ℝ Hil[μ], IsClosed (K : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x) ∧ (∀ t x, x ∈ K → T t x ∈ K) ∧ (∀ (p : Walk) (a : Site), Joins p a a → ∀ t : NNReal, T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs)) ∈ K) ∧ ∃ B : NNReal → K →L[ℝ] K, (∀ t (x : K), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧ (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : K, Continuous (fun t => B t x)) ∧ (∀ t (x y : K), ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) ∧ (∀ t (x : K), (∫ X, (B t x).val X ∂μ) = ∫ X, x.val X ∂μ) ∧ (∀ t (x : K), NN μ x.val → NN μ (B t x).val) ∧
      (∀ t (x : K), (∫ X, x.val X ∂μ) = 0 → ‖B t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖B t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖)) ∧ (∀ (h : Site → G) (t : NNReal) (x : Hil[μ]), T t (Pull h (hg h) x) = Pull h (hg h) (T t x)) ∧ (∀ (p : Walk) (a : Site), Joins p a a → ∀ (h : Site → G) (t : NNReal), Pull h (hg h) (T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) = T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) ∧ (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧ (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧ (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) → Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧ (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧ (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧ (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧ (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧ (∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) → ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J → Cost μ f.val a ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∃ V : Submodule ℝ Hil[μ], Dense (V : Set Hil[μ]) ∧ (∀ x, x ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧ (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧ (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧ (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧ (∀ b : ℝ, IsClosed {x : Hil[μ] | x ∈ V ∧ En(T,x) ≤ b}) ∧ (∀ x y : Hil[μ], RG(T,x,y) → x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ) ∧ (∀ x ∈ V, I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x) ∈ V ∧ En(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x)) ≤ En(T,x)) ∧ (∀ x ∈ V, (1-72*|beta|)*‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ En(T,x) ∧ ‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(T,x)) ∧ (∀ x y : Hil[μ], (∀ᵐ X ∂μ, x X = Real.exp (y X)) → (∀ t : NNReal, (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ) ∧ (x ∈ V → y ∈ V → (7/20)*Ent μ (fun X => x X) ≤ (En(T,x+y) - En(T,x-y))/4)) ∧ (∀ (x : Hil[μ]), NN μ x → ∀ t : NNReal, Ent μ (fun X => T t x X) ≤ Rate(t)*Ent μ (fun X => x X)) ∧ ∃ S : NNReal → L μ →L[ℝ] L μ,
      (∀ h t u, S t (Pone h (hg h) u) = Pone h (hg h) (S t u)) ∧ (∃ K : Submodule ℝ Hil[μ], IsClosed (K : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x) ∧
      ∃ B : NNReal → K →L[ℝ] K, (∀ t (x : K), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧ (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : K, Continuous (fun t => B t x)) ∧ Dense {x : K | x.val ∈ V} ∧
      (∀ x : K, (x.val ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(B,x,n))) ∧ En(B,x) = En(T,x.val)) ∧ (∀ x : K, x.val ∈ V → (1-72*|beta|)*‖x.val - (∫ X, x.val X ∂μ) • I2[μ] 1‖^2 ≤ En(B,x) ∧ ‖x.val - (∫ X, x.val X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(B,x)) ∧
      (∀ x y : K, (∀ᵐ X ∂μ, x.val X = Real.exp (y.val X)) → x.val ∈ V → y.val ∈ V → (7/20)*Ent μ (fun X => x.val X) ≤ (En(B,x+y) - En(B,x-y))/4) ∧ (∀ x : K, NN μ x.val → ∀ t : NNReal, Ent μ (fun X => (B t x).val X) ≤ Rate(t)*Ent μ (fun X => x.val X)) ∧
      ∃ F : Submodule ℝ (L μ), IsClosed (F : Set (L μ)) ∧ (∀ u : L μ, u ∈ F ↔ ∀ h : Site → G, Pone h (hg h) u = u) ∧ (∀ x : K, Embed μ x.val ∈ F) ∧
      ∃ U : NNReal → F →L[ℝ] F, (∀ t (u : F), (U t u).val = S t u.val) ∧ U 0 = 1 ∧ (∀ s t, U (s+t) = U s * U t) ∧ (∀ t u, ‖U t u‖ ≤ ‖u‖) ∧ (∀ t (u : F), 0 ≤ u.val → 0 ≤ (U t u).val) ∧
      (∀ t (u : F), (∫ X, (U t u).val X ∂μ) = ∫ X, u.val X ∂μ) ∧ (∀ u : F, 0 ≤ u.val → Integrable (fun X => Psi (u.val X)) μ → ∀ t : NNReal, Integrable (fun X => Psi ((U t u).val X)) μ ∧ Ent μ (fun X => (U t u).val X) ≤ Rate(t)*Ent μ (fun X => u.val X) ∧
      ((∫ X, u.val X ∂μ) = 1 → (∫ X, |(U t u).val X - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun X => u.val X))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧ ∀ (p : Walk) (a : Site), Joins p a a → ∀ d : ℕ,
      (∀ h : Site → G, ∀ X, R beta (Ball (Supp p) d) (W p) (Gauge h X) = R beta (Ball (Supp p) d) (W p) X) ∧ |(∫ X, (U t u).val X * R beta (Ball (Supp p) d) (W p) X ∂μ) - (∫ X, W p X ∂μ)| ≤ ((2*1*((Supp p).card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) *
      (Real.sqrt (2*Ent μ (fun X => u.val X))*Real.exp (-(7/40 : ℝ)*(t : ℝ)))))) ∧ (∀ t v, S t (Embed μ v) = Embed μ (T t v)) ∧ (∀ t (F : L μ →L[ℝ] L μ), (∀ v, F (Embed μ v) = Embed μ (T t v)) → S t = F) ∧ S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧ (∀ t u, ‖S t u‖ ≤ ‖u‖) ∧ (∀ t u, (∫ U, S t u U ∂μ) = ∫ U, u U ∂μ) ∧ (∀ t u, 0 ≤ u → 0 ≤ S t u) ∧ (∀ t, S t (Embed μ (I2[μ] 1)) = Embed μ (I2[μ] 1)) ∧ (∀ u : L μ, 0 ≤ u → Integrable (fun X => Psi (u X)) μ → ∀ t : NNReal, Integrable (fun X => Psi (S t u X)) μ ∧ Ent μ (fun X => S t u X) ≤ Rate(t)*Ent μ (fun X => u X) ∧ ((∫ U, u U ∂μ) = 1 → (∫ U, |S t u U - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧ ∀ (F : Finset IE) (d : ℕ) (O : Obs) (M : ℝ), 0 ≤ M → (∀ U, |O U| ≤ M) → Local F O →
      |(∫ U, S t u U * R beta (Ball F d) O U ∂μ) - (∫ U, O U ∂μ)| ≤ ((2*M*(F.card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))))) ∧ ∀ (p q : Walk) (a b : Site), Joins p a a → Joins q b b → ∃ f g : D, (∀ U, f.val U = W p U) ∧ (∀ U, g.val U = W q U) ∧ (∀ h : Site → G, ∀ U, f.val (Gauge h U) = f.val U ∧ g.val (Gauge h U) = g.val U) ∧ (∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball (Supp q) (k-1)) (Supp p) → Cost μ f.val 1 ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp (Supp p) (Supp q) 1 1 (Cost μ f.val 1) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∀ (u : L μ), 0 ≤ u → Integrable (fun X => Psi (u X)) μ → (∫ U, u U ∂μ) = 1 → ∀ (t : NNReal) (d : ℕ), |(∫ U, S t u U * R beta (Ball (Supp q) d) g.val U ∂μ) - (∫ U, g.val U ∂μ)| ≤
      ((2*1*((Supp q).card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))) := by
  obtain ⟨μ,hp,D,T,hi,hg,center,rest⟩ := p4Q2PZ37BCT_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨C,hcl,hm,tail⟩ := center
  exact ⟨μ,hp,D,T,hi,hg,⟨C,p4Q2PZ37BCU_witness beta μ hi hg C hm,hcl,hm,tail⟩,rest⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCU_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCU_conditional
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCU_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCU_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCU_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCU_witness
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCU_joint
