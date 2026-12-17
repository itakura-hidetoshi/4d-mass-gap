import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeSemigroupLawV5_PZ37BCC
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
local instance bcdProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "R" => p4Q2PZ37AZF_refresh
local notation "Q" => p4Q2PZ37AYV_rate
local notation "Step" => (fun (b : ℝ) (K : Cfg → ℝ) (e : IE) => R b (Singleton.singleton e : Finset IE) K)
local notation "NextJ" => (fun (J : Finset IE) (e : IE) =>
  ite (e ∈ J) (Finset.erase J e ∪ p4Q2PZ37AZC_neighbors e) J)
local notation "Coef" => (fun (t : NNReal) (n : ℕ) => ((Nat.factorial n : ℝ)⁻¹) * (t : ℝ)^n)
local notation "Wt" => (fun (S : Finset IE) (t : NNReal) (w : List IE) =>
  Real.exp (-((t : ℝ)*(Finset.card S : ℝ))) * Coef t (List.length w))

local notation "Mass" => (fun (S : Finset IE) (t : NNReal) (n : ℕ) =>
  Real.exp (-((Finset.card S : ℝ)*(t : ℝ))) * ((t : ℝ)^n / (Nat.factorial n : ℝ)))


local notation "Pad" => (fun (b : ℝ) (S : Finset IE) (H : Cfg → ℝ) (e : IE) =>
  ite (e ∈ S) (Step b H e) H)

local notation "Mom" => (fun (b : ℝ) (S : Finset IE) (A : Cfg) (f g : Cfg → ℝ)
  (w : List IE) => ∫ U, List.foldl (Pad b S) f w U * g U ∂Single b S A)
local notation "RS" => p4Q2PZ37BAA_refreshSum
local notation "Lift" => (fun (b : ℝ) (S : Finset IE) (A : Cfg) =>
  ContinuousMap.toLp (2 : ℝ≥0∞) (Single b S A) ℝ)
local notation "CStep" => (fun (b : ℝ) (f : C(Cfg,ℝ)) (e : IE) =>
  p4Q2PZ37AZS_refreshMap b (Singleton.singleton e : Finset IE) f)
local notation "CP" => (fun (b : ℝ) (S : Finset IE) (f : C(Cfg,ℝ)) (e : IE) =>
  ite (e ∈ S) (CStep b f e) f)
local notation "Gen" => p4Q2PZ37AZU_generator
local notation "Psum" => (fun (b : ℝ) (S U : Finset IE) (A : Cfg) =>
  Gen b S A + (Finset.card U : ℝ) • (1 : Hil[Single b S A] →L[ℝ] Hil[Single b S A]))

theorem p4Q2PZ37BCD_generator (beta : ℝ) (S J : Finset IE) (hJS : J ⊆ S)
    (A : Cfg) (f : Obs) (hl : Local J f) :
    ‖Gen beta S A (Lift beta S A f)‖ ≤ (J.card : ℝ) * (2 * ‖Lift beta S A f‖) := by
  let I : Obs →L[ℝ] Hil[Single beta S A] := Lift beta S A
  let Y := fun e : IE => I (CP beta S f e) - I f
  have he : (∑ e ∈ S, Y e) = Gen beta S A (I f) := by
    change (∑ e ∈ S, (Lift beta S A (CP beta S f e) - Lift beta S A f)) = _
    rw [Finset.sum_sub_distrib,p4Q2PZ37BBU_action beta S S (Finset.Subset.refl S) A f,
      Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ]
    change (Gen beta S A + (S.card : ℝ) • (1 : Hil[Single beta S A] →L[ℝ] Hil[Single beta S A]))
      (I f) - (S.card : ℝ) • I f = _
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,add_sub_cancel_right]
  have hout (e : IE) (h : e ∈ S) (hj : e ∉ J) : Y e = 0 := by
    have h' : CP beta S f e = f := by
      change (if e ∈ S then CStep beta f e else f) = f
      rw [if_pos h]
      apply ContinuousMap.ext
      intro X
      exact congrFun (p4Q2PZ37BBG_outside beta e J hj f f.continuous hl) X
    unfold Y
    rw [h',sub_self]
  change ‖Gen beta S A (I f)‖ ≤ (J.card : ℝ) * (2 * ‖I f‖)
  rw [← he,← Finset.sum_subset hJS hout]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ J, 2 * ‖I f‖ := by
      apply Finset.sum_le_sum
      intro e hj
      have h := hJS hj
      have hd : ({e} : Finset IE) ⊆ S := Finset.singleton_subset_iff.mpr h
      have hr : I (CP beta S f e) = p4Q2PZ37AZS_refreshL2 beta {e} S hd A (I f) := by
        change I (if e ∈ S then CStep beta f e else f) = _
        rw [if_pos h]
        exact (p4Q2PZ37AZS_refresh_toLp beta {e} S hd A f).symm
      unfold Y
      rw [hr,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        (p4Q2PZ37AZS_refresh_contract beta {e} S hd A (I f)) le_rfl)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem p4Q2PZ37BCD_orbit (beta : ℝ) (S : Finset IE) (A : Cfg)
    (u : Hil[Single beta S A]) (s t : NNReal) :
    ‖T2 beta S A s u - T2 beta S A t u‖ ≤
      ‖Gen beta S A u‖ * ‖(s : ℝ) - (t : ℝ)‖ := by
  refine (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (p4Q2PZ37BAA_semigroup_derivative beta S A u x).hasDerivWithinAt)
    ?_ t.property s.property
  intro x hx
  have h : Gen beta S A (T2 beta S A x u) = T2 beta S A x (Gen beta S A u) :=
    p4Q2PZ37BAA_exp_intertwine (x • Gen beta S A) (x • Gen beta S A) (Gen beta S A)
      (fun y => by rw [ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply]) u
  rw [h]
  exact p4Q2PZ37BAA_semigroup_contract beta S A x hx _

theorem p4Q2PZ37BCD_finite (beta : ℝ) (S J : Finset IE) (hJS : J ⊆ S)
    (A : Cfg) (f g : Obs) (hl : Local J f) (s t : NNReal) :
    |Pair beta s S A f g - Pair beta t S A f g| ≤
      ‖Lift beta S A g‖ * ((J.card : ℝ) * (2 * ‖Lift beta S A f‖) * ‖(s : ℝ) - (t : ℝ)‖) := by
  change |⟪Lift beta S A g,T2 beta S A s (Lift beta S A f)⟫_ℝ -
    ⟪Lift beta S A g,T2 beta S A t (Lift beta S A f)⟫_ℝ| ≤ _
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((p4Q2PZ37BCD_orbit beta S A (Lift beta S A f) s t).trans
      (mul_le_mul_of_nonneg_right (p4Q2PZ37BCD_generator beta S J hJS A f hl)
        (norm_nonneg _))) (norm_nonneg _))

theorem p4Q2PZ37BCD_norm (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]) (hz : T 0 = 1)
    (f : Obs) (S : ℕ → Finset IE) (A : ℕ → Cfg)
    (h0 : Tendsto (fun n => Pair beta 0 (S n) (A n) f f) atTop
      (𝓝 ⟪I2[μ] f,T 0 (I2[μ] f)⟫_ℝ)) :
    Tendsto (fun n => ‖Lift beta (S n) (A n) f‖) atTop (𝓝 ‖I2[μ] f‖) := by
  rw [hz,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq] at h0
  have hsq : Tendsto (fun n => ‖Lift beta (S n) (A n) f‖ ^ 2) atTop
      (𝓝 (‖I2[μ] f‖ ^ 2)) := by
    apply h0.congr'
    filter_upwards with n
    let u := Lift beta (S n) (A n) f
    change ⟪u,T2 beta (S n) (A n) 0 u⟫_ℝ = ‖u‖ ^ 2
    rw [p4Q2PZ37BAA_semigroup_zero,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

theorem p4Q2PZ37BCD_local (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ])
    (de : DenseRange (fun f : D => I2[μ] f.val)) (hz : T 0 = 1)
    (ht : ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ))
    (J : Finset IE) (f : D) (hl : Local J f.val) (s t : NNReal) :
    ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤
      (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖ := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  let e := fun g : D => I2[μ] g.val
  have nrm (g : D) := p4Q2PZ37BCD_norm beta μ T hz g.val S A (ht 0 g g S A hs)
  let y := T s (e f) - T t (e f)
  let C := (J.card : ℝ) * (2 * ‖e f‖) * ‖(s : ℝ) - (t : ℝ)‖
  have hall (x : Hil[μ]) : |⟪x,y⟫_ℝ| ≤ ‖x‖ * C := by
    refine de.induction_on (p := fun z => |⟪z,y⟫_ℝ| ≤ ‖z‖ * C)
      x (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro g
    unfold y
    rw [inner_sub_right]
    have hh := (nrm g).mul ((((nrm f).const_mul 2).const_mul (J.card : ℝ)).mul_const
      ‖(s : ℝ) - (t : ℝ)‖)
    apply le_of_tendsto_of_tendsto ((ht s f g S A hs).sub (ht t f g S A hs)).abs hh
    filter_upwards [hs J] with n h
    exact p4Q2PZ37BCD_finite beta (S n) J h (A n) f.val g.val hl s t
  change ‖y‖ ≤ C
  by_cases hy : 0 < ‖y‖
  · have h := hall y
    rw [real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _),pow_two] at h
    exact le_of_mul_le_mul_left h hy
  · exact (le_of_not_gt hy).trans (by unfold C; positivity)

theorem p4Q2PZ37BCD_dense {H V : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (e : V → H) (de : DenseRange e) (T : NNReal → H →L[ℝ] H)
    (hn : ∀ t, ‖T t‖ ≤ 1) (hc : ∀ v, Continuous (fun t => T t (e v))) (x : H) :
    Continuous (fun t => T t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨v,hm,hv⟩ := Metric.mem_closure_iff.mp (de x) (ε / 3) he
  obtain ⟨w,rfl⟩ := hm
  have hb (s : NNReal) : dist (T s x) (T s (e w)) < ε / 3 := by
    rw [dist_eq_norm,← map_sub]
    refine ((T s).le_opNorm _).trans_lt ?_
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hn s) (norm_nonneg _))
    rw [one_mul,← dist_eq_norm]
    exact hv
  filter_upwards [Metric.tendsto_nhds.mp ((hc w).tendsto t) (ε / 3) he] with s h
  change dist (T s (e w)) (T t (e w)) < ε / 3 at h
  refine (dist_triangle _ (T s (e w)) _).trans_lt ?_
  have h' := dist_triangle (T s (e w)) (T t (e w)) (T t x)
  rw [dist_comm (T t (e w)) (T t x)] at h'
  linarith [hb s,hb t]

theorem p4Q2PZ37BCD_strong (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs)
      (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧
      DenseRange (fun f : D => I2[μ] f.val) ∧
      (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧
      (∀ s t, T (s+t) = T s * T t) ∧
      (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal,
        ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤
          (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧
      (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧
      ∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg),
        (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) →
        Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop
          (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ) := by
  obtain ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,ht⟩ := p4Q2PZ37BCC_semigroup beta hb
  letI : IsProbabilityMeasure μ := hp
  have h := p4Q2PZ37BCD_local beta μ D T de hz ht
  refine ⟨μ,hp,D,T,hi,hd,de,hn,hz,ha,h,?_,ht⟩
  apply p4Q2PZ37BCD_dense _ de T hn
  intro f
  obtain ⟨J,hJ⟩ := (hd _).mp f.property
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let C := (J.card : ℝ) * (2 * ‖I2[μ] f.val‖)
  have hlim : Tendsto (fun s : NNReal => C * ‖(s : ℝ) - (t : ℝ)‖) (𝓝 t) (𝓝 0) := by
    have hc : Continuous (fun s : NNReal => C * ‖(s : ℝ) - (t : ℝ)‖) := by fun_prop
    simpa using hc.tendsto t
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => h J f hJ s t) hlim

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCD_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCD_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCD_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCD_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCD_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCD_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCD_strong
