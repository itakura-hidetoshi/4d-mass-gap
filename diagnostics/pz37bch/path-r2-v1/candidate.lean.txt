import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeCenteredL2DecayV5_PZ37BCG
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
local instance bchProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BCH_limit (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ μ = μ)
    (f : Obs) (a : ℝ) (S : ℕ → Finset IE) (A : ℕ → Cfg)
    (hs : ∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) :
    Tendsto (fun n => Cost (Single beta (S n) (A n)) f a) atTop (𝓝 (Cost μ f a)) := by
  let K : C(ℝ × Cfg, ℝ) := ⟨fun p => Psi (1 + (f p.2 - p.1)/(2*a)),
    p4Q2PZ37BBC_psi_continuous.comp
      (continuous_const.add (((f.continuous.comp continuous_snd).sub continuous_fst).div_const _))⟩
  let m := ∫ X, f X ∂μ
  let ν := fun n => Single beta (S n) (A n)
  let u := fun n => K.curry (∫ X, f X ∂ν n)
  let v := K.curry m
  have hu : Tendsto u atTop (𝓝 v) :=
    (K.curry.continuous.tendsto m).comp (p4Q2PZ37BCE_static beta hb μ hi f S A hs)
  have hv := p4Q2PZ37BCE_static beta hb μ hi v S A hs
  change Tendsto (fun n => ∫ X, u n X ∂ν n) atTop (𝓝 (∫ X, v X ∂μ))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hu (ε/2) (half_pos he),
    Metric.tendsto_nhds.mp hv (ε/2) (half_pos he)] with n hn hk
  have h (w : Obs) : Integrable w (ν n) :=
    w.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : dist (∫ X, u n X ∂ν n) (∫ X, v X ∂ν n) < ε/2 := by
    rw [Real.dist_eq,← integral_sub (h (u n)) (h v)]
    rw [dist_eq_norm] at hn
    exact lt_of_le_of_lt (p4Q2PZ37BBX_bound (ν n) (u n - v)) hn
  exact (dist_triangle _ (∫ X, v X ∂ν n) _).trans_lt
    ((add_lt_add hd hk).trans_eq (add_halves ε))

theorem p4Q2PZ37BCH_density (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (J : Finset IE) (f : Cfg → ℝ) (hc : Continuous f) (hl : Local J f)
    (a : ℝ) (ha : 0 < a) (hf : ∀ X, |f X| ≤ a) :
    Continuous (Tilt μ f a) ∧ Local J (Tilt μ f a) ∧
    ∃ u : L μ, Tilt μ f a =ᵐ[μ] (fun X => u X) ∧ 0 ≤ u ∧ (∫ X, u X ∂μ) = 1 ∧
      Integrable (fun X => Psi (u X)) μ ∧ Ent μ (fun X => u X) = Cost μ f a ∧
      Cost μ f a ≤ Real.log 2 := by
  obtain ⟨_,_,_,hH,hL,hB,u,he,hu,hm⟩ := p4Q2PZ37BBP_density μ J f hc hl a ha hf
  obtain ⟨hp,hEnt⟩ := p4Q2PZ37BBP_entropy μ (Tilt μ f a) hH hB u he hm
  have eq : Ent μ (fun X => u X) = Cost μ f a := by
    rw [p4Q2PZ37BBC_entropy_corrected μ _ (L1.integrable_coeFn u) hp,hm]
    have h0 : Psi 1 = 0 := by simp
    rw [h0,sub_zero]
    apply integral_congr_ae
    filter_upwards [he] with X h
    exact congrArg Psi h.symm
  exact ⟨hH,hL,u,he,hu,hm,hp,eq,eq.ge.trans hEnt⟩

theorem p4Q2PZ37BCH_finite (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg) (t : NNReal)
    (F : Finset IE) (d : ℕ) (hD : Ball F d ⊆ S)
    (g : Cfg → ℝ) (hg : Continuous g) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ U, |g U| ≤ M) (hlg : Local F g)
    (J : Finset IE) (f : Cfg → ℝ) (hc : Continuous f) (hl : Local J f)
    (a : ℝ) (ha : 0 < a) (hf : ∀ U, |f U| ≤ a)
    (v : L (Single beta S A)) (hv : f =ᵐ[Single beta S A] (fun U => v U))
    (r : ℕ) (hd : Disjoint (Ball F d) (Ball J r)) :
    let mu := Single beta S A
    let T := T1 beta S A t
    |(∫ U, T v U * g U ∂mu) - (∫ U, T v U ∂mu) * (∫ U, g U ∂mu)| ≤
      2*a*M*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Cost mu f a) + (J.card : ℝ)/9) *
        Real.exp (-(7/80 : ℝ)*(t : ℝ) -
          (7/11520 : ℝ)*min ((r : ℝ)+1) ((d : ℝ)+1)) := by
  intro mu T
  let H := fun U => 1 + (f U - (∫ X, f X ∂mu))/(2*a)
  obtain ⟨hH,hL,u,he,hu,hm,hp,hEnt,_⟩ := p4Q2PZ37BCH_density mu J f hc hl a ha hf
  have heq : ∀ᵐ U ∂mu, u U = 1 + (v U - (∫ X, v X ∂mu))/(2*a) := by
    filter_upwards [he,hv] with U h k
    change H U = u U at h
    rw [← h]
    unfold H
    rw [k,integral_congr_ae hv]
  have hcov := p4Q2PZ37BBP_identity beta S A t v u a ha heq g hg M hgb
  have h := p4Q2PZ37BBO_joint beta S hS hb A u hu hm hp t F d hD g hg M hM hgb hlg
    J H hH hL he r hd
  dsimp only at hcov
  rw [hcov,abs_mul,abs_of_pos (show 0 < 2*a by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ 2*a by positivity)) ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [hEnt]
  exact le_of_eq (by ring)

theorem p4Q2PZ37BCH_distance (beta : ℝ) (S : Finset IE)
    (hS : S.Nonempty) (hb : |beta| ≤ 1 / 6912) (A : Cfg) (t : NNReal)
    (F : Finset IE) (k : ℕ) (hk : 0 < k) (hD : Ball F ((k-1)/2) ⊆ S)
    (g : Cfg → ℝ) (hg : Continuous g) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ U, |g U| ≤ M) (hlg : Local F g)
    (J : Finset IE) (f : Cfg → ℝ) (hc : Continuous f) (hl : Local J f)
    (a : ℝ) (ha : 0 < a) (hf : ∀ U, |f U| ≤ a)
    (v : L (Single beta S A)) (hv : f =ᵐ[Single beta S A] (fun U => v U))
    (hd : Disjoint (Ball F (k-1)) J) :
    let mu := Single beta S A
    let T := T1 beta S A t
    |(∫ U, T v U * g U ∂mu) - (∫ U, T v U ∂mu) * (∫ U, g U ∂mu)| ≤
      2*a*M*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Cost mu f a) + (J.card : ℝ)/9) *
        Real.exp (-(7/80 : ℝ)*(t : ℝ) -
          (7/23040 : ℝ)*(k : ℝ)) := by
  let d := (k-1)/2
  let r := k-1-d
  have hsum : d+r = k-1 := by dsimp [r,d]; omega
  have hsep := p4Q2PZ37BBQ_separate F J d r (by rw [hsum]; exact hd)
  have h := p4Q2PZ37BCH_finite beta S hS hb A t F d hD g hg M hM hgb hlg
    J f hc hl a ha hf v hv r hsep
  have h1 : (k : ℝ) ≤ 2*((r : ℝ)+1) := by
    exact_mod_cast (show k ≤ 2*(r+1) by dsimp [r,d]; omega)
  have h2 : (k : ℝ) ≤ 2*((d : ℝ)+1) := by
    exact_mod_cast (show k ≤ 2*(d+1) by dsimp [d]; omega)
  have hmin : (k : ℝ)/2 ≤ min ((r : ℝ)+1) ((d : ℝ)+1) :=
    le_min (by linarith only [h1]) (by linarith only [h2])
  intro mu T
  refine le_trans h (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith only [hmin]

theorem p4Q2PZ37BCH_transfer (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ U : Finset IE, p4Q2PZ37AYY_singleKernel beta U ∘ₘ μ = μ)
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (J F : Finset IE) (f g : D)
    (hl : Local J f.val) (hlg : Local F g.val) (a b : ℝ) (ha : 0 < a) (hb' : 0 ≤ b)
    (hf : ∀ U, |f.val U| ≤ a) (hgb : ∀ U, |g.val U| ≤ b) (t : NNReal)
    (k : ℕ) (hk : 0 < k) (hd : Disjoint (Ball F (k-1)) J) :
    |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ -
        (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ 2*a*b*((1 + 4*(F.card : ℝ))*Real.sqrt (2*Cost μ f.val a) + (J.card : ℝ)/9) *
      Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)) := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  let ν := fun n => Single beta (S n) (A n)
  have hc := p4Q2PZ37BCH_limit beta hb μ hi f.val a S A hs
  let B : ℝ → ℝ := fun h => Amp J F a b h *
    Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ))
  have hB : Continuous B := by unfold B; fun_prop
  apply le_of_tendsto_of_tendsto (p4Q2PZ37BCE_transfer beta hb μ hi D T ht t f g S A hs).abs
    ((hB.tendsto _).comp hc)
  let e := Classical.choice (inferInstance : Nonempty IE)
  filter_upwards [hs {e},hs (Ball F ((k-1)/2))] with n hn hD
  let v := Embed (ν n) (I2[ν n] f.val)
  have hv : (fun X => f.val X) =ᵐ[ν n] (fun X => v X) :=
    ((p4Q2PZ37BAY_toL1_ae (ν n) (I2[ν n] f.val)).trans
      (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := ν n) (𝕜 := ℝ) f.val)).symm
  have h := p4Q2PZ37BCH_distance beta (S n) ⟨e,Finset.singleton_subset_iff.mp hn⟩ hb
    (A n) t F k hk hD g.val g.val.continuous b hb' hgb hlg J f.val f.val.continuous hl
    a ha hf v hv hd
  dsimp only at h
  rw [p4Q2PZ37BAZ_semigroupL1_mass,← integral_congr_ae hv] at h
  have eq := congrArg (fun z : ℝ => |z - (∫ X, f.val X ∂ν n) * (∫ X, g.val X ∂ν n)|)
    (p4Q2PZ37BCA_pair beta (S n) (A n) t f.val g.val)
  exact eq.le.trans h


theorem p4Q2PZ37BCH_energy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (r : ℝ) (h : ‖y‖ ≤ r * ‖x‖) :
    (1-r)*‖x‖^2 ≤ ⟪x,x-y⟫_ℝ := by
  have k := (le_abs_self ⟪x,y⟫_ℝ).trans ((abs_real_inner_le_norm x y).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg x)))
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  linarith only [k]

theorem p4Q2PZ37BCH_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal,
        ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧
      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧
      (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧
      (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧
      (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 →
        ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧
        ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧
        (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧
      ∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val →
        ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) →
        ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J →
        Cost μ f.val a ≤ Real.log 2 ∧
        |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤
          min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖))
            (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ))) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,_,hpair,hdec⟩ :=
    p4Q2PZ37BCG_gap beta hb
  letI : IsProbabilityMeasure μ := hp
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,hl,hc,ht,ho,hadj,hpos,hm,hcenter,hct,?_,?_⟩
  · intro t x hx
    obtain ⟨h,k⟩ := hdec t x hx
    exact ⟨h,k,p4Q2PZ37BCH_energy _ _ _ h⟩
  intro J F f g hf hg a b hpa hpb hfa hgb t k hk hsep
  obtain ⟨_,_,_,_,_,_,_,_,he⟩ := p4Q2PZ37BCH_density μ J f.val f.val.continuous hf a hpa hfa
  refine ⟨he,le_min ?_ (p4Q2PZ37BCH_transfer beta hb μ hi D T ht J F f g hf hg a b hpa hpb
    hfa hgb t k hk hsep)⟩
  have avg (w : Obs) : ⟪I2[μ] 1,I2[μ] w⟫_ℝ = ∫ X, w X ∂μ := by
    rw [p4Q2PZ37BCF_mean]
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) w)
  have h := hpair t (I2[μ] f.val) (I2[μ] g.val)
  rw [avg,avg] at h
  exact h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCH_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCH_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCH_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCH_distance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCH_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCH_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCH_joint
