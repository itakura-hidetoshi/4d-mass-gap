import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeGaugeInvariantHeatBathRestrictionV5_PZ37BCR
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
local instance bcsProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCS_centered (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ) :
    ∃ C : Submodule ℝ Hil[μ], IsClosed (C : Set Hil[μ]) ∧
      ∀ x : Hil[μ], x ∈ C ↔ (∀ h : Site → G, Pull h (hg h) x = x) ∧ (∫ X, x X ∂μ) = 0 := by
  obtain ⟨K,cl,hk⟩ := p4Q2PZ37BCR_fixed μ hg
  let e := I2[μ] (1 : Obs)
  let Z := (innerSL ℝ e).ker
  have cz : IsClosed (Z : Set Hil[μ]) := (innerSL ℝ e).isClosed_ker
  refine ⟨K ⊓ Z,cl.inter cz,?_⟩
  intro x
  change (x ∈ K ∧ ⟪I2[μ] (1 : Obs),x⟫_ℝ = 0) ↔ _
  rw [hk,p4Q2PZ37BCF_mean]

theorem p4Q2PZ37BCS_stable (μ : Measure Cfg)
    (hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ)
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (comm : ∀ (h : Site → G) (t : NNReal) (x : Hil[μ]), T t (Pull h (hg h) x) = Pull h (hg h) (T t x))
    (hm : ∀ t (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0)
    (C : Submodule ℝ Hil[μ])
    (hC : ∀ x : Hil[μ], x ∈ C ↔ (∀ h : Site → G, Pull h (hg h) x = x) ∧ (∫ X, x X ∂μ) = 0)
    (t : NNReal) (x : Hil[μ]) (hx : x ∈ C) : T t x ∈ C := by
  obtain ⟨fixx,zero⟩ := (hC x).mp hx
  refine (hC _).mpr ⟨?_,hm t x zero⟩
  intro h
  rw [← comm,fixx h]

theorem p4Q2PZ37BCS_adjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E)
    (hs : ∀ x y : E, ⟪B x,y⟫_ℝ = ⟪x,B y⟫_ℝ) : B.adjoint = B := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right,hs]

theorem p4Q2PZ37BCS_lift (μ : Measure Cfg) (C : Submodule ℝ Hil[μ])
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]) (B : NNReal → C →L[ℝ] C)
    (act : ∀ t (x : C), (B t x).val = T t x.val)
    (x y : C) (h : RG(B,x,y)) : RG(T,x.val,y.val) := by
  have h' := (C.subtypeL.continuous.tendsto y).comp h
  refine h'.congr ?_
  intro a
  change a⁻¹ • ((B (Real.toNNReal a) x).val - x.val) =
    a⁻¹ • (T (Real.toNNReal a) x.val - x.val)
  rw [act]

theorem p4Q2PZ37BCS_coercive (μ : Measure Cfg) (C : Submodule ℝ Hil[μ])
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]) (B : NNReal → C →L[ℝ] C)
    (act : ∀ t (x : C), (B t x).val = T t x.val) (c : ℝ)
    (he : ∀ t : NNReal, ∀ x : C, (1-Real.exp (-c*(t : ℝ)))*‖x.val‖^2 ≤ ⟪x.val,x.val-T t x.val⟫_ℝ)
    (x y : C) (h : RG(B,x,y)) : c*‖x‖^2 ≤ ⟪x,-y⟫_ℝ := by
  exact p4Q2PZ37BCI_coercive T x.val y.val c (p4Q2PZ37BCS_lift μ C T B act x y h) (fun t => he t x)

theorem p4Q2PZ37BCS_spectrum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : NNReal → E →L[ℝ] E)
    (hz : B 0 = 1) (ha : ∀ s t, B (s+t) = B s * B t)
    (hc : ∀ x, Continuous (fun t => B t x)) (hs : ∀ t, (B t).adjoint = B t)
    (c : ℝ) (he : ∀ x y : E, RG(B,x,y) → c*‖x‖^2 ≤ ⟪x,-y⟫_ℝ) :
    ∃ A : Submodule ℝ (E × E), IsClosed (A : Set (E × E)) ∧
      (∀ x y : E, (x,y) ∈ A ↔ RG(B,x,y)) ∧
      (∀ x y z : E, (x,y) ∈ A → (x,z) ∈ A → y = z) ∧
      Dense {x : E | ∃ y : E, (x,y) ∈ A} ∧
      (∀ x y : E, (x,y) ∈ A ↔ ∀ u v : E, (u,v) ∈ A → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ) ∧
      (∀ x y : E, (x,y) ∈ A → c*‖x‖^2 ≤ ⟪x,-y⟫_ℝ) ∧
      (∀ a : ℝ, a < c → ∃ Rv : E →L[ℝ] E, ‖Rv‖ ≤ (c-a)⁻¹ ∧
        ∀ f x : E, Rv f = x ↔ (x,-f - a • x) ∈ A) ∧
      {a : ℝ | ¬ ∃ Rv : E →L[ℝ] E, ∀ f x : E, Rv f = x ↔ (x,-f - a • x) ∈ A} ⊆ Set.Ici c := by
  obtain ⟨A,cl,eq,hu,hd,sa⟩ := p4Q2PZ37BCI_graph B hz ha hc hs
  have co (x y : E) (h : (x,y) ∈ A) := he x y ((eq x y).mp h)
  have inv (a : ℝ) (h : a < c) := p4Q2PZ37BCJ_inverse A sa c a h co
  refine ⟨A,cl,eq,hu,hd,sa,co,inv,?_⟩
  intro a h
  change c ≤ a
  apply le_of_not_gt
  intro lt
  obtain ⟨Rv,_,hr⟩ := inv a lt
  exact h ⟨Rv,hr⟩

theorem p4Q2PZ37BCS_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
      ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]), (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧ ∃ hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ, (∃ C : Submodule ℝ Hil[μ], IsClosed (C : Set Hil[μ]) ∧
      (∀ x : Hil[μ], x ∈ C ↔ (∀ h : Site → G, Pull h (hg h) x = x) ∧ (∫ X, x X ∂μ) = 0) ∧ (∀ t x, x ∈ C → T t x ∈ C) ∧
      ∃ B : NNReal → C →L[ℝ] C, (∀ t (x : C), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧
      (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : C, Continuous (fun t => B t x)) ∧ (∀ t (x y : C), ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) ∧
      (∀ t (x : C), ‖B t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖B t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖) ∧
      ∃ A : Submodule ℝ (C × C), IsClosed (A : Set (C × C)) ∧ (∀ x y : C, (x,y) ∈ A ↔ RG(B,x,y)) ∧
      (∀ x y : C, (x,y) ∈ A → RG(T,x.val,y.val)) ∧ (∀ x y z : C, (x,y) ∈ A → (x,z) ∈ A → y = z) ∧
      Dense {x : C | ∃ y : C, (x,y) ∈ A} ∧ (∀ x y : C, (x,y) ∈ A ↔ ∀ u v : C, (u,v) ∈ A → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ) ∧
      (∀ x y : C, (x,y) ∈ A → (1-72*|beta|)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ ∧ (95/96)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ) ∧ (∀ a : ℝ, a < 1-72*|beta| → ∃ Rv : C →L[ℝ] C, ‖Rv‖ ≤ (1-72*|beta|-a)⁻¹ ∧
      ∀ f x : C, Rv f = x ↔ (x,-f - a • x) ∈ A) ∧ {a : ℝ | ¬ ∃ Rv : C →L[ℝ] C, ∀ f x : C, Rv f = x ↔ (x,-f - a • x) ∈ A} ⊆ Set.Ici (1-72*|beta|)) ∧
      (∃ K : Submodule ℝ Hil[μ], IsClosed (K : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x) ∧ (∀ t x, x ∈ K → T t x ∈ K) ∧ (∀ (p : Walk) (a : Site), Joins p a a → ∀ t : NNReal, T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs)) ∈ K) ∧
      ∃ B : NNReal → K →L[ℝ] K, (∀ t (x : K), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧ (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : K, Continuous (fun t => B t x)) ∧ (∀ t (x y : K), ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) ∧ (∀ t (x : K), (∫ X, (B t x).val X ∂μ) = ∫ X, x.val X ∂μ) ∧ (∀ t (x : K), NN μ x.val → NN μ (B t x).val) ∧
      (∀ t (x : K), (∫ X, x.val X ∂μ) = 0 → ‖B t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖B t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖)) ∧ (∀ (h : Site → G) (t : NNReal) (x : Hil[μ]), T t (Pull h (hg h) x) = Pull h (hg h) (T t x)) ∧
      (∀ (p : Walk) (a : Site), Joins p a a → ∀ (h : Site → G) (t : NNReal), Pull h (hg h) (T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) =
      T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) ∧ (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧ (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧ (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) → Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧ (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧ (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧ (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧ (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧ (∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) → ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J → Cost μ f.val a ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∃ V : Submodule ℝ Hil[μ], Dense (V : Set Hil[μ]) ∧
      (∀ x, x ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧ (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧ (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧ (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧ (∀ b : ℝ, IsClosed {x : Hil[μ] | x ∈ V ∧ En(T,x) ≤ b}) ∧ (∀ x y : Hil[μ], RG(T,x,y) → x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ) ∧ (∀ x ∈ V, I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x) ∈ V ∧ En(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x)) ≤ En(T,x)) ∧ (∀ x ∈ V, (1-72*|beta|)*‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ En(T,x) ∧ ‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(T,x)) ∧ (∀ x y : Hil[μ], (∀ᵐ X ∂μ, x X = Real.exp (y X)) →
      (∀ t : NNReal, (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ) ∧ (x ∈ V → y ∈ V → (7/20)*Ent μ (fun X => x X) ≤ (En(T,x+y) - En(T,x-y))/4)) ∧ (∀ (x : Hil[μ]), NN μ x → ∀ t : NNReal, Ent μ (fun X => T t x X) ≤ Rate(t)*Ent μ (fun X => x X)) ∧ ∃ S : NNReal → L μ →L[ℝ] L μ, (∀ t v, S t (Embed μ v) = Embed μ (T t v)) ∧ (∀ t (F : L μ →L[ℝ] L μ), (∀ v, F (Embed μ v) = Embed μ (T t v)) → S t = F) ∧ S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧
      (∀ t u, ‖S t u‖ ≤ ‖u‖) ∧ (∀ t u, (∫ U, S t u U ∂μ) = ∫ U, u U ∂μ) ∧ (∀ t u, 0 ≤ u → 0 ≤ S t u) ∧ (∀ t, S t (Embed μ (I2[μ] 1)) = Embed μ (I2[μ] 1)) ∧ (∀ u : L μ, 0 ≤ u → Integrable (fun X => Psi (u X)) μ → ∀ t : NNReal, Integrable (fun X => Psi (S t u X)) μ ∧ Ent μ (fun X => S t u X) ≤ Rate(t)*Ent μ (fun X => u X) ∧ ((∫ U, u U ∂μ) = 1 → (∫ U, |S t u U - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧ ∀ (F : Finset IE) (d : ℕ) (O : Obs) (M : ℝ), 0 ≤ M → (∀ U, |O U| ≤ M) → Local F O →
      |(∫ U, S t u U * R beta (Ball F d) O U ∂μ) - (∫ U, O U ∂μ)| ≤ ((2*M*(F.card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))))) ∧ ∀ (p q : Walk) (a b : Site), Joins p a a → Joins q b b → ∃ f g : D, (∀ U, f.val U = W p U) ∧ (∀ U, g.val U = W q U) ∧
      (∀ h : Site → G, ∀ U, f.val (Gauge h U) = f.val U ∧ g.val (Gauge h U) = g.val U) ∧ (∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball (Supp q) (k-1)) (Supp p) → Cost μ f.val 1 ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤
      min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp (Supp p) (Supp q) 1 1 (Cost μ f.val 1) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∀ (u : L μ), 0 ≤ u → Integrable (fun X => Psi (u X)) μ → (∫ U, u U ∂μ) = 1 → ∀ (t : NNReal) (d : ℕ), |(∫ U, S t u U * R beta (Ball (Supp q) d) g.val U ∂μ) - (∫ U, g.val U ∂μ)| ≤
      ((2*1*((Supp q).card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))) := by
  obtain ⟨μ,hp,D,T,hi,hg,sector,comm,loops,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,rest⟩ :=
    p4Q2PZ37BCR_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨C,cl,hC⟩ := p4Q2PZ37BCS_centered μ hg
  letI : CompleteSpace C := cl.completeSpace_coe
  have hs := p4Q2PZ37BCS_stable μ hg T comm hcenter C hC
  obtain ⟨B,act,bz,ba,bn,bc⟩ := p4Q2PZ37BCR_restrict μ C T hs hn hz ha hc
  have symmB := p4Q2PZ37BCR_symmetric μ C T B act hadj
  have adjB (t : NNReal) := p4Q2PZ37BCS_adjoint (B t) (symmB t)
  have zero (x : C) := ((hC x.val).mp x.property).2
  have co := p4Q2PZ37BCS_coercive μ C T B act (1-72*|beta|)
    (fun t x => (he t x.val (zero x)).2.2)
  obtain ⟨A,ca,eq,hu,den,sa,bound,inv,spec⟩ :=
    p4Q2PZ37BCS_spectrum B bz ba bc adjB (1-72*|beta|) co
  refine ⟨μ,hp,D,T,hi,hg,?_,sector,comm,loops,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,rest⟩
  refine ⟨C,cl,hC,hs,B,act,bz,ba,bn,bc,symmB,?_,A,ca,eq,?_,hu,den,sa,?_,inv,spec⟩
  · intro t x
    change ‖(B t x).val‖ ≤ _ ∧ ‖(B t x).val‖ ≤ _
    rw [act]
    exact ⟨(he t x.val (zero x)).1,(he t x.val (zero x)).2.1⟩
  · intro x y h
    exact p4Q2PZ37BCS_lift μ C T B act x y ((eq x y).mp h)
  · intro x y h
    have lower : (95/96 : ℝ) ≤ 1-72*|beta| := by linarith
    exact ⟨bound x y h,(mul_le_mul_of_nonneg_right lower (sq_nonneg ‖x‖)).trans (bound x y h)⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCS_centered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCS_stable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCS_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCS_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCS_coercive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCS_spectrum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCS_joint
