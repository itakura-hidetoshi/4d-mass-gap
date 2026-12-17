import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeGaugeWilsonLoopMixingV5_PZ37BCO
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
local instance bcpProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCP_cont (h : Site → G) : Continuous (Gauge h) := by
  apply continuous_pi
  intro e
  exact (continuous_const.mul (continuous_apply e)).mul continuous_const

theorem p4Q2PZ37BCP_haar (D : Finset IE) (h : Site → G) :
    MeasurePreserving (ActD D h) (DH D) (DH D) := by
  letI := p4Q2PZ37AYF_haar_probability D
  let a : D → G → G := fun e x => h e.val.1 * x * (h (Tip e.val))⁻¹
  have ha (e : D) : MeasurePreserving (a e) (normalizedCompactHaar G) (normalizedCompactHaar G) :=
    normalizedCompactHaar_measurePreserving_mul_left_right G (h e.val.1) (h (Tip e.val))⁻¹
  have hi : iIndepFun (fun e : D => fun x : D → G => a e (x e)) (DH D) := by
    unfold p4Q2PZ37AYF_haar
    exact iIndepFun_pi (μ := fun _ : D => normalizedCompactHaar G)
      (X := a) (fun e => (ha e).measurable.aemeasurable)
  have hm (e : D) : Measurable (fun x : D → G => a e (x e)) :=
    (ha e).measurable.comp (measurable_pi_apply e)
  refine ⟨measurable_pi_lambda _ hm,?_⟩
  change (DH D).map (fun x e => a e (x e)) = DH D
  rw [(iIndepFun_iff_map_fun_eq_pi_map (fun e : D => (hm e).aemeasurable)).mp hi]
  unfold p4Q2PZ37AYF_haar
  congr 1
  funext e
  change (Measure.pi (fun _ : D => normalizedCompactHaar G)).map (a e ∘ Function.eval e) = _
  rw [← Measure.map_map (ha e).measurable (measurable_pi_apply e), Measure.pi_map_eval]
  simpa using (ha e).map_eq

theorem p4Q2PZ37BCP_average (D : Finset IE) (h : Site → G) (A : Cfg)
    (f : Cfg → ℝ) (hf : Continuous f) :
    Av D (fun U => f (Gauge h U)) A = Av D f (Gauge h A) := by
  let act := ActD D h
  have hp (x : D → G) : Gauge h (Patch D A x) = Patch D (Gauge h A) (act x) := by
    funext e
    by_cases he : e ∈ D <;> simp [p4Q2PZ37AYF_patch,he,act]
  have hm : MeasurePreserving act (DH D) (DH D) := p4Q2PZ37BCP_haar D h
  have hc : Continuous (Patch D (Gauge h A)) := by
    have hc' : Continuous (fun x : D → G => (Gauge h A,x)) := continuous_const.prodMk continuous_id
    exact (p4Q2PZ37AYF_patch_cont D).comp hc'
  unfold p4Q2PZ37AYF_average
  calc
    _ = ∫ x, f (Patch D (Gauge h A) (act x)) ∂DH D := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => congrArg f (hp x))
    _ = ∫ x, f (Patch D (Gauge h A) x) ∂(Measure.map act (DH D)) :=
      (integral_map_of_stronglyMeasurable hm.measurable (hf.comp hc).stronglyMeasurable).symm
    _ = _ := by rw [hm.map_eq]

theorem p4Q2PZ37BCP_conditional (beta : ℝ) (D : Finset IE) (h : Site → G) (A : Cfg)
    (f : Cfg → ℝ) (hf : Continuous f) :
    CondD beta D (fun U => f (Gauge h U)) A = CondD beta D f (Gauge h A) := by
  have hw (U : Cfg) : Wt beta D (Gauge h U) = Wt beta D U := by
    unfold p4Q2PZ37AYF_weight
    rw [p4Q2PZ37BCO_action]
  have hc := p4Q2PZ37AYF_weight_cont beta D
  unfold p4Q2PZ37AYF_conditional
  rw [← p4Q2PZ37BCP_average D h A (fun U => f U * Wt beta D U) (hf.mul hc),
    ← p4Q2PZ37BCP_average D h A (Wt beta D) hc]
  simp only [hw]

theorem p4Q2PZ37BCP_finite (beta : ℝ) (D : Finset IE) (h : Site → G) (A : Cfg) :
    MeasurePreserving (Gauge h) (Single beta D A) (Single beta D (Gauge h A)) := by
  have hc := p4Q2PZ37BCP_cont h
  refine ⟨hc.measurable,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f : Obs := g.toContinuousMap
  change (∫ U, f U ∂(Measure.map (Gauge h) (Single beta D A))) = ∫ U, f U ∂Single beta D (Gauge h A)
  rw [integral_map_of_stronglyMeasurable hc.measurable f.continuous.stronglyMeasurable,
    p4Q2PZ37AYY_single_expectation beta D A (fun U => f (Gauge h U)) (f.continuous.comp hc),
    p4Q2PZ37AYY_single_expectation beta D (Gauge h A) f f.continuous]
  exact p4Q2PZ37BCP_conditional beta D h A f f.continuous

theorem p4Q2PZ37BCP_invariant (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ)
    (h : Site → G) : MeasurePreserving (Gauge h) μ μ := by
  have hc := p4Q2PZ37BCP_cont h
  refine ⟨hc.measurable,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  let f : Obs := g.toContinuousMap
  let u : Obs := ⟨fun U => f (Gauge h U),f.continuous.comp hc⟩
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  have hu := p4Q2PZ37BCE_static beta hb μ hi u S A hs
  have hf := p4Q2PZ37BCE_static beta hb μ hi f S (fun n => Gauge h (A n)) hs
  change (∫ U, f U ∂(Measure.map (Gauge h) μ)) = ∫ U, f U ∂μ
  rw [integral_map_of_stronglyMeasurable hc.measurable f.continuous.stronglyMeasurable]
  refine tendsto_nhds_unique hu (hf.congr ?_)
  intro n
  change (∫ U, f U ∂Single beta (S n) (Gauge h (A n))) = ∫ U, f (Gauge h U) ∂Single beta (S n) (A n)
  rw [← (p4Q2PZ37BCP_finite beta (S n) h (A n)).map_eq,
    integral_map_of_stronglyMeasurable hc.measurable f.continuous.stronglyMeasurable]

theorem p4Q2PZ37BCP_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
      ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]), (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧ (∀ h : Site → G, MeasurePreserving (Gauge h) μ μ) ∧ (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧ (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) → Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧ (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧ (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧ (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧ (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧ (∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) →
      ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J → Cost μ f.val a ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∃ V : Submodule ℝ Hil[μ], Dense (V : Set Hil[μ]) ∧
      (∀ x, x ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧ (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧ (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧ (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧ (∀ b : ℝ, IsClosed {x : Hil[μ] | x ∈ V ∧ En(T,x) ≤ b}) ∧
      (∀ x y : Hil[μ], RG(T,x,y) → x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ) ∧ (∀ x ∈ V, I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x) ∈ V ∧ En(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x)) ≤ En(T,x)) ∧ (∀ x ∈ V, (1-72*|beta|)*‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ En(T,x) ∧ ‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(T,x)) ∧ (∀ x y : Hil[μ], (∀ᵐ X ∂μ, x X = Real.exp (y X)) →
      (∀ t : NNReal, (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ) ∧ (x ∈ V → y ∈ V → (7/20)*Ent μ (fun X => x X) ≤ (En(T,x+y) - En(T,x-y))/4)) ∧ (∀ (x : Hil[μ]), NN μ x → ∀ t : NNReal, Ent μ (fun X => T t x X) ≤ Rate(t)*Ent μ (fun X => x X)) ∧
      ∃ S : NNReal → L μ →L[ℝ] L μ, (∀ t v, S t (Embed μ v) = Embed μ (T t v)) ∧ (∀ t (F : L μ →L[ℝ] L μ), (∀ v, F (Embed μ v) = Embed μ (T t v)) → S t = F) ∧ S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧
      (∀ t u, ‖S t u‖ ≤ ‖u‖) ∧ (∀ t u, (∫ U, S t u U ∂μ) = ∫ U, u U ∂μ) ∧ (∀ t u, 0 ≤ u → 0 ≤ S t u) ∧ (∀ t, S t (Embed μ (I2[μ] 1)) = Embed μ (I2[μ] 1)) ∧ (∀ u : L μ, 0 ≤ u → Integrable (fun X => Psi (u X)) μ → ∀ t : NNReal, Integrable (fun X => Psi (S t u X)) μ ∧
      Ent μ (fun X => S t u X) ≤ Rate(t)*Ent μ (fun X => u X) ∧ ((∫ U, u U ∂μ) = 1 → (∫ U, |S t u U - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧ ∀ (F : Finset IE) (d : ℕ) (O : Obs) (M : ℝ), 0 ≤ M → (∀ U, |O U| ≤ M) → Local F O →
      |(∫ U, S t u U * R beta (Ball F d) O U ∂μ) - (∫ U, O U ∂μ)| ≤ ((2*M*(F.card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))))) ∧
      ∀ (p q : Walk) (a b : Site), Joins p a a → Joins q b b → ∃ f g : D, (∀ U, f.val U = W p U) ∧ (∀ U, g.val U = W q U) ∧
      (∀ h : Site → G, ∀ U, f.val (Gauge h U) = f.val U ∧ g.val (Gauge h U) = g.val U) ∧ (∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball (Supp q) (k-1)) (Supp p) →
      Cost μ f.val 1 ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤
      min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp (Supp p) (Supp q) 1 1 (Cost μ f.val 1) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧
      ∀ (u : L μ), 0 ≤ u → Integrable (fun X => Psi (u X)) μ → (∫ U, u U ∂μ) = 1 → ∀ (t : NNReal) (d : ℕ), |(∫ U, S t u U * R beta (Ball (Supp q) d) g.val U ∂μ) - (∫ U, g.val U ∂μ)| ≤
      ((2*1*((Supp q).card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))) := by
  obtain ⟨μ,hp,D,T,hi,rest⟩ := p4Q2PZ37BCO_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  exact ⟨μ,hp,D,T,hi,fun h => p4Q2PZ37BCP_invariant beta hb μ hi h,rest⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCP_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCP_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCP_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCP_conditional
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCP_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCP_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCP_joint
