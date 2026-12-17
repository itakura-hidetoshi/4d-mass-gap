import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeEnergyEntropyYoshidaV5_PZ37BCH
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
local instance bciProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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
local notation "Av(" T "," x "," t ")" =>
  (∫ s in (0 : ℝ)..t, T (Real.toNNReal s) x)

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem p4Q2PZ37BCI_average (T : NNReal → E →L[ℝ] E) (hz : T 0 = 1)
    (hc : ∀ x, Continuous (fun t => T t x)) (x : E) :
    Tendsto (fun h : ℝ => h⁻¹ • Av(T,x,h)) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  let f := fun s : ℝ => T s.toNNReal x
  have hf : Continuous f := (hc x).comp continuous_real_toNNReal
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 0)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter (hf.continuousAt)
  have e : f 0 = x := by simp [f,hz]
  simpa only [zero_add,intervalIntegral.integral_same,sub_zero,e] using
    h.tendsto_slope_zero_right

theorem p4Q2PZ37BCI_orbit (T : NNReal → E →L[ℝ] E) (hz : T 0 = 1)
    (ha : ∀ s t, T (s+t) = T s * T t) (hc : ∀ x, Continuous (fun t => T t x))
    (x : E) (t : ℝ) (ht : 0 ≤ t) :
    RG(T,Av(T,x,t),T t.toNNReal x - x) := by
  let f := fun s : ℝ => T s.toNNReal x
  have hf : Continuous f := (hc x).comp continuous_real_toNNReal
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  apply (h.tendsto_slope_zero_right.sub (p4Q2PZ37BCI_average T hz hc x)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 ≤ r := le_of_lt (show 0 < r from hr)
  have shift : T r.toNNReal (Av(T,x,t)) = ∫ s in r..t+r, f s := by
    rw [← (T r.toNNReal).intervalIntegral_comp_comm (hf.intervalIntegrable 0 t)]
    have e : (∫ s in (0 : ℝ)..t, T r.toNNReal (f s)) = ∫ s in (0 : ℝ)..t, f (s+r) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      change T r.toNNReal (T s.toNNReal x) = T (s+r).toNNReal x
      rw [Real.toNNReal_add hs.1 hr',add_comm s.toNNReal,ha,ContinuousLinearMap.mul_apply]
    rw [e,intervalIntegral.integral_comp_add_right,zero_add]
  change r⁻¹ • ((∫ s in (0:ℝ)..t+r, f s) - Av(T,x,t)) - r⁻¹ • Av(T,x,r) =
    r⁻¹ • (T r.toNNReal (Av(T,x,t)) - Av(T,x,t))
  rw [shift,← smul_sub,sub_right_comm]
  exact congrArg (fun z : E => r⁻¹ • (z - Av(T,x,t)))
    (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 (t+r))
      (hf.intervalIntegrable 0 r))

theorem p4Q2PZ37BCI_dense (T : NNReal → E →L[ℝ] E) (hz : T 0 = 1)
    (ha : ∀ s t, T (s+t) = T s * T t) (hc : ∀ x, Continuous (fun t => T t x)) :
    Dense {x : E | ∃ y : E, RG(T,x,y)} := by
  intro x
  apply mem_closure_of_tendsto (p4Q2PZ37BCI_average T hz hc x)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := p4Q2PZ37BCI_orbit T hz ha hc x t (le_of_lt (show 0 < t from ht))
  refine ⟨t⁻¹ • (T t.toNNReal x - x),?_⟩
  apply (h.const_smul t⁻¹).congr'
  filter_upwards with r
  rw [map_smul,← smul_sub,smul_comm]

theorem p4Q2PZ37BCI_adjoint (T : NNReal → E →L[ℝ] E) (hz : T 0 = 1)
    (ha : ∀ s t, T (s+t) = T s * T t) (hc : ∀ x, Continuous (fun t => T t x))
    (hs : ∀ t, (T t).adjoint = T t) (x y : E) :
    RG(T,x,y) ↔ ∀ u v : E, RG(T,u,v) → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ := by
  have symm (t : NNReal) (a b : E) : ⟪T t a,b⟫_ℝ = ⟪a,T t b⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,hs]
  constructor
  · intro h u v k
    have l : Tendsto (fun r : ℝ => ⟪r⁻¹ • (T r.toNNReal u - u),x⟫_ℝ)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪v,x⟫_ℝ) := k.inner tendsto_const_nhds
    apply tendsto_nhds_unique l
    apply ((tendsto_const_nhds (x := u)).inner h).congr'
    filter_upwards with r
    rw [real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,symm]
  intro h
  apply (p4Q2PZ37BCI_average T hz hc y).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply congrArg (fun z : E => t⁻¹ • z)
  apply ext_inner_left ℝ
  intro u
  have k := h _ _ (p4Q2PZ37BCI_orbit T hz ha hc u t (le_of_lt (show 0 < t from ht)))
  rw [inner_sub_left,symm,← inner_sub_right] at k
  refine Eq.trans ?_ k.symm
  have ci (w : E) : Continuous (fun s : ℝ => T s.toNNReal w) :=
    (hc w).comp continuous_real_toNNReal
  calc
    ⟪u,Av(T,y,t)⟫_ℝ = ∫ s in (0:ℝ)..t, ⟪u,T s.toNNReal y⟫_ℝ :=
      ((innerSL ℝ u).intervalIntegral_comp_comm ((ci y).intervalIntegrable 0 t)).symm
    _ = ∫ s in (0:ℝ)..t, ⟪y,T s.toNNReal u⟫_ℝ := by
      apply intervalIntegral.integral_congr
      intro s _
      change ⟪u,T s.toNNReal y⟫_ℝ = ⟪y,T s.toNNReal u⟫_ℝ
      rw [← symm,real_inner_comm]
    _ = ⟪y,Av(T,u,t)⟫_ℝ :=
      (innerSL ℝ y).intervalIntegral_comp_comm ((ci u).intervalIntegrable 0 t)
    _ = ⟪Av(T,u,t),y⟫_ℝ := real_inner_comm _ _

theorem p4Q2PZ37BCI_graph (T : NNReal → E →L[ℝ] E) (hz : T 0 = 1)
    (ha : ∀ s t, T (s+t) = T s * T t) (hc : ∀ x, Continuous (fun t => T t x))
    (hs : ∀ t, (T t).adjoint = T t) :
    ∃ Gph : Submodule ℝ (E × E), IsClosed (Gph : Set (E × E)) ∧
      (∀ x y : E, (x,y) ∈ Gph ↔ RG(T,x,y)) ∧
      (∀ x y z : E, (x,y) ∈ Gph → (x,z) ∈ Gph → y = z) ∧
      Dense {x : E | ∃ y : E, (x,y) ∈ Gph} ∧
      ∀ x y : E, (x,y) ∈ Gph ↔ ∀ u v : E, (u,v) ∈ Gph → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ := by
  let P := fun p : E × E => ∀ u v : E, RG(T,u,v) → ⟪v,p.1⟫_ℝ = ⟪u,p.2⟫_ℝ
  let W : Submodule ℝ (E × E) :=
    { carrier := {p | P p}
      zero_mem' := by intro u v _; simp
      add_mem' := by
        intro p q hp hq u v h
        change ⟪v,p.1 + q.1⟫_ℝ = ⟪u,p.2 + q.2⟫_ℝ
        rw [inner_add_right,inner_add_right,hp u v h,hq u v h]
      smul_mem' := by
        intro a p hp u v h
        change ⟪v,a • p.1⟫_ℝ = ⟪u,a • p.2⟫_ℝ
        rw [real_inner_smul_right,real_inner_smul_right,hp u v h] }
  have eq (x y : E) : (x,y) ∈ W ↔ RG(T,x,y) := (p4Q2PZ37BCI_adjoint T hz ha hc hs x y).symm
  refine ⟨W,?_,eq,fun x y z h k => tendsto_nhds_unique ((eq x y).mp h) ((eq x z).mp k),?_,?_⟩
  · change IsClosed {p : E × E | ∀ u v : E, RG(T,u,v) → ⟪v,p.1⟫_ℝ = ⟪u,p.2⟫_ℝ}
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [eq]
    exact p4Q2PZ37BCI_dense T hz ha hc
  · intro x y
    simp only [eq]
    exact p4Q2PZ37BCI_adjoint T hz ha hc hs x y

end


theorem p4Q2PZ37BCI_coercive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : NNReal → E →L[ℝ] E) (x y : E) (c : ℝ) (hg : RG(T,x,y))
    (he : ∀ t : NNReal, (1 - Real.exp (-c*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x - T t x⟫_ℝ) :
    c*‖x‖^2 ≤ ⟪x,-y⟫_ℝ := by
  have hd : HasDerivAt (fun r : ℝ => Real.exp (-c*r)) (-c) 0 := by
    simpa only [mul_zero,Real.exp_zero,one_mul] using (Real.hasDerivAt_exp (-c*0)).comp (0 : ℝ) (hasDerivAt_const_mul (-c))
  have hl : Tendsto (fun r : ℝ => -(r⁻¹ * (Real.exp (-c*r) - 1)) * ‖x‖^2)
      (𝓝[>] (0 : ℝ)) (𝓝 (c*‖x‖^2)) := by
    simpa only [zero_add,mul_zero,Real.exp_zero,smul_eq_mul,neg_neg] using
      (hd.tendsto_slope_zero_right.neg.mul_const (‖x‖^2))
  have hr : Tendsto (fun r : ℝ => ⟪x,-(r⁻¹ • (T r.toNNReal x - x))⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪x,-y⟫_ℝ) := tendsto_const_nhds.inner hg.neg
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [self_mem_nhdsWithin] with r h
  have h0 : 0 < r := h
  have k := mul_le_mul_of_nonneg_left (he r.toNNReal) (inv_nonneg.mpr h0.le)
  rw [Real.coe_toNNReal _ h0.le] at k
  rw [← smul_neg,neg_sub,real_inner_smul_right]
  exact le_trans (le_of_eq (by ring)) k

theorem p4Q2PZ37BCI_generator (beta : ℝ) (hb : |beta| ≤ 1/6912) :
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
        ∀ x y : Hil[μ], (x,y) ∈ W → (∫ X, x X ∂μ) = 0 →
          (1-72*|beta|)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ ∧ (95/96)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd⟩ :=
    p4Q2PZ37BCH_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨W,hw,eq,hu,hden,hs⟩ := p4Q2PZ37BCI_graph T hz ha hc hadj
  have h1 : (I2[μ] 1,0) ∈ W := by
    apply (eq _ _).mpr
    simp only [ho,sub_self,smul_zero]
    exact tendsto_const_nhds
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    W,hw,eq,hu,hden,hs,h1,?_,?_⟩
  · intro x y h
    have k := (hs x y).mp h _ _ h1
    rw [inner_zero_left,p4Q2PZ37BCF_mean] at k
    exact k.symm
  intro x y h hx
  have k := p4Q2PZ37BCI_coercive T x y (1-72*|beta|) ((eq x y).mp h)
    (fun t => (he t x hx).2.2)
  exact ⟨k,(mul_le_mul_of_nonneg_right (p4Q2PZ37BCG_rate beta hb 0).1 (sq_nonneg ‖x‖)).trans k⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCI_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCI_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCI_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCI_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCI_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCI_coercive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCI_generator
