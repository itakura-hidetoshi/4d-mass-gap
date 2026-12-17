import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeL1EntropyYoshidaV5_PZ37BCN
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
local instance bcoProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCO_transport (h : Site → G) (U : Cfg) (p : Walk)
    (a b : Site) (hp : Joins p a b) :
    Hol (Gauge h U) p = h a * Hol U p * (h b)⁻¹ := by
  have step (s : Link) : Val (Gauge h U) s = h (Src s) * Val U s * (h (Dst s))⁻¹ := by
    rcases s with ⟨e,r⟩
    cases r <;> simp [mul_assoc]
  induction p generalizing a with
  | nil =>
    change a = b at hp
    subst a
    simp
  | cons s p ih =>
    change a = Src s ∧ Joins p (Dst s) b at hp
    simp only [List.map_cons,List.prod_cons]
    calc
      _ = (h (Src s) * Val U s * (h (Dst s))⁻¹) * (h (Dst s) * Hol U p * (h b)⁻¹) :=
        congrArg₂ (fun x y : G => x * y) (step s) (ih (Dst s) hp.2)
      _ = h a * (Val U s * Hol U p) * (h b)⁻¹ := by
        rw [hp.1]
        group

theorem p4Q2PZ37BCO_character (a b : G) :
    chi a = (Matrix.trace (a : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 ∧
    chi (b * a * b⁻¹) = chi a := by
  have tr (g : G) : chi g = (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 := by
    unfold p4Q2PZ35C_originalOneLinkCharacter specialUnitaryWilsonPlaquetteEnergy
    ring
  have cyc (u v : G) : chi (u*v) = chi (v*u) := by
    rw [tr,tr]
    change (Matrix.trace ((u : Matrix (Fin 2) (Fin 2) ℂ) * (v : Matrix (Fin 2) (Fin 2) ℂ))).re / 2 =
      (Matrix.trace ((v : Matrix (Fin 2) (Fin 2) ℂ) * (u : Matrix (Fin 2) (Fin 2) ℂ))).re / 2
    rw [Matrix.trace_mul_comm]
  exact ⟨tr a, by rw [cyc (b*a) b⁻¹,inv_mul_cancel_left]⟩

theorem p4Q2PZ37BCO_closed (p : Walk) (a : Site) (hp : Joins p a a)
    (h : Site → G) (U : Cfg) : W p (Gauge h U) = W p U := by
  change chi (Hol (Gauge h U) p) = chi (Hol U p)
  rw [p4Q2PZ37BCO_transport h U p a a hp]
  exact (p4Q2PZ37BCO_character _ _).2

theorem p4Q2PZ37BCO_observable (p : Walk) :
    Continuous (W p) ∧ Local (Supp p) (W p) ∧ (∀ U, |W p U| ≤ 1) := by
  have hc : Continuous (fun U : Cfg => Hol U p) := by
    induction p with
    | nil => exact continuous_const
    | cons s p ih =>
      have hs : Continuous (fun U : Cfg => Val U s) := by
        by_cases h : s.2 = true
        · simpa only [if_pos h] using (continuous_apply s.1 : Continuous (fun U : Cfg => U s.1))
        · simpa only [if_neg h] using (continuous_apply s.1 : Continuous (fun U : Cfg => U s.1)).inv
      simp only [List.map_cons,List.prod_cons]
      exact hs.mul ih
  refine ⟨p4Q2PZ37AWJ_char_cont.comp hc,?_,fun U => p4Q2PZ37AWJ_char_abs _⟩
  intro U V h
  apply congrArg chi
  apply congrArg List.prod
  apply List.map_congr_left
  intro s hs
  have k := h s.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,hs,rfl⟩))
  change (if s.2 then U s.1 else (U s.1)⁻¹) = (if s.2 then V s.1 else (V s.1)⁻¹)
  rw [k]

theorem p4Q2PZ37BCO_face (p : IntegerHypercubicPlaquette) (U : Cfg) :
    Joins (Face p) p.1 p.1 ∧ Hol U (Face p) = p4Q2PZ37AYE_holonomy U p := by
  constructor
  · change p.1 = (IR p 0).1 ∧ Tip (IR p 0) = (IR p 1).1 ∧
      Tip (IR p 1) = Tip (IR p 2) ∧ (IR p 2).1 = Tip (IR p 3) ∧ (IR p 3).1 = p.1
    refine ⟨rfl,rfl,?_,rfl,rfl⟩
    change p.1 + integerHypercubicUnit p.2.1.1 +
      integerHypercubicUnit p.2.1.2 =
      p.1 + integerHypercubicUnit p.2.1.2 +
      integerHypercubicUnit p.2.1.1
    exact add_right_comm _ _ _
  · simp [p4Q2PZ37AYE_holonomy,mul_assoc]

theorem p4Q2PZ37BCO_action (P : Finset IntegerHypercubicPlaquette)
    (h : Site → G) (U : Cfg) :
    p4Q2PZ37AYE_action P (Gauge h U) = p4Q2PZ37AYE_action P U := by
  unfold p4Q2PZ37AYE_action
  apply Finset.sum_congr rfl
  intro p _
  have k := p4Q2PZ37BCO_closed (Face p) p.1 (p4Q2PZ37BCO_face p U).1 h U
  change chi (Hol (Gauge h U) (Face p)) = chi (Hol U (Face p)) at k
  rw [(p4Q2PZ37BCO_face p (Gauge h U)).2,(p4Q2PZ37BCO_face p U).2] at k
  unfold p4Q2PZ35C_originalOneLinkCharacter at k
  linarith only [k]

theorem p4Q2PZ37BCO_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
      ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]), (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧ (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧ (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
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
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    V,hden,hV,hlim,hsm,hpar,hcl,gen,clip,poin,mlsi,dec,S,agree,uniq,sz,sa,bound,mass,pos,one,mix⟩ :=
    p4Q2PZ37BCN_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,he,hbnd,
    V,hden,hV,hlim,hsm,hpar,hcl,gen,clip,poin,mlsi,dec,S,agree,uniq,sz,sa,bound,mass,pos,one,mix,?_⟩
  intro p q a b hpa hqb
  obtain ⟨cp,lp,bp⟩ := p4Q2PZ37BCO_observable p
  obtain ⟨cq,lq,bq⟩ := p4Q2PZ37BCO_observable q
  let f : D := ⟨⟨W p,cp⟩,(hd _).mpr ⟨Supp p,lp⟩⟩
  let g : D := ⟨⟨W q,cq⟩,(hd _).mpr ⟨Supp q,lq⟩⟩
  refine ⟨f,g,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · exact fun h U => ⟨p4Q2PZ37BCO_closed p a hpa h U,p4Q2PZ37BCO_closed q b hqb h U⟩
  · exact hbnd (Supp p) (Supp q) f g lp lq 1 1 zero_lt_one zero_le_one bp bq
  · intro u hu huI hu1 t d
    exact ((mix u hu huI t).2.2 hu1).2 (Supp q) d g.val 1 zero_le_one bq lq

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCO_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCO_character
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCO_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCO_observable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCO_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCO_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCO_joint
