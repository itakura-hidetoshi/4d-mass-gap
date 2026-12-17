import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeGeneratorCoercivityV5_PZ37BCI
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
local instance bcjProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem p4Q2PZ37BCJ_estimate (c a : ℝ) (ha : a < c) (x y : E)
    (he : c * ‖x‖^2 ≤ ⟪x,-y⟫_ℝ) :
    ‖x‖ ≤ (c-a)⁻¹ * ‖-y - a • x‖ := by
  have hd := sub_pos.mpr ha
  rw [le_inv_mul_iff₀ hd]
  have k := (le_abs_self ⟪x,-y - a • x⟫_ℝ).trans (abs_real_inner_le_norm _ _)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at k
  by_cases hx : 0 < ‖x‖
  · apply le_of_mul_le_mul_left _ hx
    linarith only [he,k]
  · rw [le_antisymm (le_of_not_gt hx) (norm_nonneg _),mul_zero]
    exact norm_nonneg _

theorem p4Q2PZ37BCJ_dual [CompleteSpace E] {U : Type} [AddCommGroup U] [Module ℝ U]
    (A : U →ₗ[ℝ] E) (l : U →ₗ[ℝ] ℝ) (M : ℝ) (h : ∀ u, |l u| ≤ M * ‖A u‖) :
    ∃ z : E, ∀ u, ⟪A u,z⟫_ℝ = l u := by
  have well (u v : U) (e : A u = A v) : l u = l v := by
    have k := h (u-v)
    rw [map_sub,map_sub,e,sub_self,norm_zero,mul_zero] at k
    exact sub_eq_zero.mp (abs_nonpos_iff.mp k)
  have pre (x : LinearMap.range A) : ∃ u, A u = x.val := x.property
  choose p hp using pre
  let F : LinearMap.range A →ₗ[ℝ] ℝ :=
    { toFun := fun x => l (p x)
      map_add' := by
        intro x y
        change l (p (x+y)) = l (p x) + l (p y)
        rw [← map_add]
        apply well
        change A (p (x+y)) = A (p x + p y)
        exact (hp (x+y)).trans ((map_add A _ _).trans (congrArg₂ (· + ·) (hp x) (hp y))).symm
      map_smul' := by
        intro r x
        change l (p (r • x)) = r • l (p x)
        rw [← map_smul]
        apply well
        change A (p (r • x)) = A (r • p x)
        exact (hp (r • x)).trans ((map_smul A r _).trans (congrArg (fun z : E => r • z) (hp x))).symm }
  have hf (x : LinearMap.range A) : ‖F x‖ ≤ M * ‖x‖ := by
    rw [Real.norm_eq_abs]
    have k := h (p x)
    rw [hp] at k
    exact k
  obtain ⟨g,hg,_⟩ := Real.exists_extension_norm_eq _ (F.mkContinuous M hf)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm g,?_⟩
  intro u
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply]
  let x : LinearMap.range A := ⟨A u,u,rfl⟩
  exact (hg x).trans (well (p x) u (hp x))

theorem p4Q2PZ37BCJ_solve [CompleteSpace E] (W : Submodule ℝ (E × E))
    (hs : ∀ x y : E, (x,y) ∈ W ↔ ∀ u v : E, (u,v) ∈ W → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ)
    (c a : ℝ) (ha : a < c) (he : ∀ x y : E, (x,y) ∈ W → c * ‖x‖^2 ≤ ⟪x,-y⟫_ℝ)
    (f : E) : ∃ x : E, (x,-f - a • x) ∈ W := by
  let A : W →ₗ[ℝ] E := (-(LinearMap.snd ℝ E E) - a • LinearMap.fst ℝ E E).comp W.subtype
  let l : W →ₗ[ℝ] ℝ := (innerSL ℝ f).toLinearMap.comp ((LinearMap.fst ℝ E E).comp W.subtype)
  have h (p : W) : |l p| ≤ (‖f‖ * (c-a)⁻¹) * ‖A p‖ := by
    rw [mul_assoc]
    exact (abs_real_inner_le_norm f p.val.1).trans (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BCJ_estimate c a ha _ _ (he _ _ p.property)) (norm_nonneg f))
  obtain ⟨x,hx⟩ := p4Q2PZ37BCJ_dual A l _ h
  refine ⟨x,(hs _ _).mpr ?_⟩
  intro u v huv
  have k := hx ⟨(u,v),huv⟩
  change ⟪-v - a • u,x⟫_ℝ = ⟪f,u⟫_ℝ at k
  rw [inner_sub_left,inner_neg_left,real_inner_smul_left] at k
  rw [inner_sub_right,inner_neg_right,real_inner_smul_right]
  have e : ⟪f,u⟫_ℝ = ⟪u,f⟫_ℝ := real_inner_comm _ _
  linarith only [e,k]

theorem p4Q2PZ37BCJ_inverse [CompleteSpace E] (W : Submodule ℝ (E × E))
    (hs : ∀ x y : E, (x,y) ∈ W ↔ ∀ u v : E, (u,v) ∈ W → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ)
    (c a : ℝ) (ha : a < c) (he : ∀ x y : E, (x,y) ∈ W → c * ‖x‖^2 ≤ ⟪x,-y⟫_ℝ) :
    ∃ R : E →L[ℝ] E, ‖R‖ ≤ (c-a)⁻¹ ∧ ∀ f x : E, R f = x ↔ (x,-f - a • x) ∈ W := by
  choose r hr using p4Q2PZ37BCJ_solve W hs c a ha he
  have bound (f x : E) (h : (x,-f - a • x) ∈ W) : ‖x‖ ≤ (c-a)⁻¹ * ‖f‖ := by
    have k := p4Q2PZ37BCJ_estimate c a ha _ _ (he _ _ h)
    rw [show -(-f - a • x) - a • x = f by abel] at k
    exact k
  have unique (f x : E) (h : (x,-f - a • x) ∈ W) : r f = x := by
    have k := W.sub_mem (hr f) h
    change (r f - x,(-f - a • r f) - (-f - a • x)) ∈ W at k
    rw [show (-f - a • r f) - (-f - a • x) = -(0:E) - a • (r f - x) by
      rw [smul_sub]; abel] at k
    have q := bound 0 _ k
    rw [norm_zero,mul_zero] at q
    exact sub_eq_zero.mp (norm_le_zero_iff.mp q)
  let B : E →ₗ[ℝ] E :=
    { toFun := r
      map_add' := by
        intro f g
        apply unique
        have k := W.add_mem (hr f) (hr g)
        change (r f + r g,(-f - a • r f) + (-g - a • r g)) ∈ W at k
        rw [show -(f+g) - a • (r f + r g) = (-f - a • r f) + (-g - a • r g) by
          rw [smul_add]; abel]
        exact k
      map_smul' := by
        intro t f
        change r (t • f) = t • r f
        apply unique
        have k := W.smul_mem t (hr f)
        change (t • r f,t • (-f - a • r f)) ∈ W at k
        rw [smul_sub,smul_neg,smul_comm t a] at k
        exact k }
  have hB (f : E) : ‖B f‖ ≤ (c-a)⁻¹ * ‖f‖ := bound f _ (hr f)
  refine ⟨B.mkContinuous _ hB,B.mkContinuous_norm_le (inv_nonneg.mpr (sub_pos.mpr ha).le) hB,?_⟩
  intro f x
  change r f = x ↔ _
  exact ⟨fun h => h ▸ hr f,unique f x⟩


theorem p4Q2PZ37BCJ_restrict (W : Submodule ℝ (E × E))
    (hs : ∀ x y : E, (x,y) ∈ W ↔ ∀ u v : E, (u,v) ∈ W → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ)
    (e : E) (he : ⟪e,e⟫_ℝ = 1) (h0 : (e,0) ∈ W)
    (C : Submodule ℝ E) (hc : ∀ x : E, x ∈ C ↔ ⟪e,x⟫_ℝ = 0) (x y : C) :
    (x.val,y.val) ∈ W ↔ ∀ u v : C, (u.val,v.val) ∈ W → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ := by
  constructor
  · intro h u v k
    exact (hs _ _).mp h _ _ k
  intro h
  apply (hs _ _).mpr
  intro u v k
  have hv : v ∈ C := by
    apply (hc _).mpr
    have m := (hs _ _).mp k _ _ h0
    rw [inner_zero_left] at m
    exact m.symm
  let z := u - ⟪e,u⟫_ℝ • e
  have hz : z ∈ C := (hc _).mpr (p4Q2PZ37BCG_projection e u he).1
  have hw : (z,v) ∈ W := by
    have m := W.sub_mem k (W.smul_mem ⟪e,u⟫_ℝ h0)
    change (z,v - ⟪e,u⟫_ℝ • (0:E)) ∈ W at m
    rwa [smul_zero,sub_zero] at m
  have m := h ⟨z,hz⟩ ⟨v,hv⟩ hw
  change ⟪v,x.val⟫_ℝ = ⟪u - ⟪e,u⟫_ℝ • e,y.val⟫_ℝ at m
  rwa [inner_sub_left,real_inner_smul_left,(hc _).mp y.property,mul_zero,sub_zero] at m

theorem p4Q2PZ37BCJ_spectrum [CompleteSpace E] (W : Submodule ℝ (E × E))
    (hs : ∀ x y : E, (x,y) ∈ W ↔ ∀ u v : E, (u,v) ∈ W → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ)
    (e : E) (he : ⟪e,e⟫_ℝ = 1) (h0 : (e,0) ∈ W)
    (c : ℝ) (hb : ∀ x y : E, (x,y) ∈ W → ⟪e,x⟫_ℝ = 0 → c * ‖x‖^2 ≤ ⟪x,-y⟫_ℝ) :
    ∃ C : Submodule ℝ E, (∀ x : E, x ∈ C ↔ ⟪e,x⟫_ℝ = 0) ∧ IsClosed (C : Set E) ∧
      (∀ a : ℝ, a < c → ∃ R : C →L[ℝ] C, ‖R‖ ≤ (c-a)⁻¹ ∧
        ∀ f x : C, R f = x ↔ (x.val,-f.val - a • x.val) ∈ W) ∧
      {a : ℝ | ¬ ∃ R : C →L[ℝ] C, ∀ f x : C, R f = x ↔ (x.val,-f.val - a • x.val) ∈ W}
        ⊆ Set.Ici c := by
  let C := (innerSL ℝ e).ker
  have hc (x : E) : x ∈ C ↔ ⟪e,x⟫_ℝ = 0 := Iff.rfl
  have cl : IsClosed (C : Set E) := (innerSL ℝ e).isClosed_ker
  letI : CompleteSpace C := cl.completeSpace_coe
  let V := W.comap (C.subtype.prodMap C.subtype)
  have sv (x y : C) : (x,y) ∈ V ↔ ∀ u v : C, (u,v) ∈ V → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ :=
    p4Q2PZ37BCJ_restrict W hs e he h0 C hc x y
  have bv (x y : C) (h : (x,y) ∈ V) : c * ‖x‖^2 ≤ ⟪x,-y⟫_ℝ :=
    hb x.val y.val h ((hc _).mp x.property)
  have inv (a : ℝ) (ha : a < c) := p4Q2PZ37BCJ_inverse V sv c a ha bv
  refine ⟨C,hc,cl,inv,?_⟩
  intro a h
  change c ≤ a
  apply le_of_not_gt
  intro ha
  obtain ⟨R,_,hr⟩ := inv a ha
  exact h ⟨R,hr⟩

end

theorem p4Q2PZ37BCJ_resolvent (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧
      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧
      (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧
      (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧ (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧
        ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧ (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧
      (∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) →
        ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J → Cost μ f.val a ≤ Real.log 2 ∧
        |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖))
            (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧
      ∃ W : Submodule ℝ (Hil[μ] × Hil[μ]), IsClosed (W : Set (Hil[μ] × Hil[μ])) ∧ (∀ x y : Hil[μ], (x,y) ∈ W ↔ RG(T,x,y)) ∧
        (∀ x y z : Hil[μ], (x,y) ∈ W → (x,z) ∈ W → y = z) ∧ Dense {x : Hil[μ] | ∃ y : Hil[μ], (x,y) ∈ W} ∧
        (∀ x y : Hil[μ], (x,y) ∈ W ↔ ∀ u v : Hil[μ], (u,v) ∈ W → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ) ∧ (I2[μ] 1,0) ∈ W ∧ (∀ x y : Hil[μ], (x,y) ∈ W → (∫ X, y X ∂μ) = 0) ∧
        (∀ x y : Hil[μ], (x,y) ∈ W → (∫ X, x X ∂μ) = 0 →
          (1-72*|beta|)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ ∧ (95/96)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ) ∧
        ∃ C : Submodule ℝ Hil[μ], (∀ x : Hil[μ], x ∈ C ↔ (∫ X, x X ∂μ) = 0) ∧ IsClosed (C : Set Hil[μ]) ∧
          (∀ a : ℝ, a < 1-72*|beta| → ∃ R : C →L[ℝ] C, ‖R‖ ≤ (1-72*|beta|-a)⁻¹ ∧
            ∀ f x : C, R f = x ↔ (x.val,-f.val - a • x.val) ∈ W) ∧
          {a : ℝ | ¬ ∃ R : C →L[ℝ] C, ∀ f x : C, R f = x ↔ (x.val,-f.val - a • x.val) ∈ W}
            ⊆ Set.Ici (1-72*|beta|) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    W,hw,eq,hu,hden,hs,h1,hmean,hco⟩ := p4Q2PZ37BCI_generator beta hb
  letI : IsProbabilityMeasure μ := hp
  have unit : ⟪I2[μ] (1 : Obs),I2[μ] (1 : Obs)⟫_ℝ = 1 := by
    rw [p4Q2PZ37BCF_mean,integral_congr_ae (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞))
      (μ := μ) (𝕜 := ℝ) (1 : Obs))]
    simp
  obtain ⟨C,hC,cl,inv,spec⟩ := p4Q2PZ37BCJ_spectrum W hs (I2[μ] (1 : Obs)) unit h1 (1-72*|beta|)
    (fun x y h k => (hco x y h ((p4Q2PZ37BCF_mean μ x).symm.trans k)).1)
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    W,hw,eq,hu,hden,hs,h1,hmean,hco,C,?_,cl,inv,spec⟩
  intro x
  rw [hC,p4Q2PZ37BCF_mean]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCJ_estimate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCJ_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCJ_solve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCJ_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCJ_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCJ_spectrum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCJ_resolvent
