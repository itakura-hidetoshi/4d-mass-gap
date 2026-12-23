import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSecondMomentDomainV5_PZ37BFQ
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

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000

set_option quotPrecheck false
local notation "StepFR(" P "," U "," c "," f ")" =>
  (∑ i, ((f (c i) : ℝ) : ℂ) • P (U i))
set_option quotPrecheck true

/-- A small quadratic error controls operator norm for a symmetric map. -/
theorem p4Q2PZ37BFR_polar {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (sym : T.adjoint = T) (e : ℝ) (he : 0 < e) (small : e ≤ 1)
    (h : ∀ x, |(⟪x,T x⟫_ℂ).re| ≤ e^2 / 2 * ‖x‖^2) : ‖T‖ ≤ e := by
  apply ContinuousLinearMap.opNorm_le_bound _ he.le
  intro x
  have a := (abs_le.mp (h (x + T x))).2
  have b := (abs_le.mp (h (x - T x))).1
  have p := parallelogram_law_with_norm ℂ x (T x)
  have k := ContinuousLinearMap.adjoint_inner_left T (T x) x
  rw [sym] at k
  have t : (⟪T x,T x⟫_ℂ).re = ‖T x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
    inner_sub_right,← k,Complex.add_re,Complex.sub_re,t] at a b
  have le : e^2 ≤ 1 := by nlinarith
  apply le_of_sq_le_sq _ (mul_nonneg he.le (norm_nonneg _))
  rw [mul_pow]
  linarith only [a,b,sq_nonneg (‖T x‖),congrArg (fun z : ℝ => e^2 * z) p,
    mul_le_mul_of_nonneg_right le (sq_nonneg (‖T x‖))]

/-- Finite simple spectral sums use only products on measurable sets. -/
theorem p4Q2PZ37BFR_finite {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Set ℝ → H →L[ℂ] H)
    (zero : P ∅ = 0) (sa : ∀ A, MeasurableSet A → (P A).adjoint = P A)
    (mul : ∀ A D, MeasurableSet A → MeasurableSet D → P A * P D = P (A ∩ D))
    {ι : Type} [Fintype ι] (U : ι → Set ℝ) (c : ι → ℝ)
    (meas : ∀ i, MeasurableSet (U i)) (disj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    (∀ f : ContinuousMap ℝ ℝ, StepFR(P,U,c,f).adjoint = StepFR(P,U,c,f)) ∧
    (∀ f g : ContinuousMap ℝ ℝ, StepFR(P,U,c,(f*g)) = StepFR(P,U,c,f) * StepFR(P,U,c,g)) ∧
    ∀ {κ : Type} [Fintype κ] (V : κ → Set ℝ) (d : κ → ℝ), (∀ j, MeasurableSet (V j)) →
      (∀ i j, Disjoint (U i) (V j)) → ∀ f g : ContinuousMap ℝ ℝ,
        StepFR(P,U,c,f) * StepFR(P,V,d,g) = 0 := by
  refine ⟨?_,?_,?_⟩
  · intro f
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smulₛₗ,sa _ (meas i)]
    simp
  · intro f g
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,Finset.sum_eq_single i]
    · rw [smul_mul_assoc,mul_smul_comm,mul _ _ (meas i) (meas i),inter_self,
        smul_smul,ContinuousMap.mul_apply,Complex.ofReal_mul]
    · intro j _ h
      rw [smul_mul_assoc,mul_smul_comm,mul _ _ (meas i) (meas j),
        Set.disjoint_iff_inter_eq_empty.mp (disj (Ne.symm h)),zero,smul_zero,smul_zero]
    · simp
  · intro κ inst V d mv sep f g
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,mul _ _ (meas i) (mv j),
      Set.disjoint_iff_inter_eq_empty.mp (sep i j),zero,smul_zero,smul_zero]

/-- One common scalar law controls the quadrature error for every vector. -/
theorem p4Q2PZ37BFR_error {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (diag : ∀ x A, MeasurableSet A → (μ x).real A = (⟪x,P A x⟫_ℂ).re)
    (total : ∀ x, (μ x).real univ = ‖x‖^2)
    {ι : Type} [Fintype ι] (U : ι → Set ℝ) (c : ι → ℝ)
    (meas : ∀ i, MeasurableSet (U i)) (disj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (B : Set ℝ) (cover : (⋃ i, U i) = B)
    (f : ContinuousMap ℝ ℝ) (x : H) (hi : IntegrableOn (fun s => f s) B (μ x))
    (e : ℝ) (he : 0 ≤ e) (osc : ∀ i, ∀ s ∈ U i, |f (c i) - f s| ≤ e) :
    |(⟪x,StepFR(P,U,c,f) x⟫_ℂ).re - ∫ s in B, f s ∂μ x| ≤ e * ‖x‖^2 := by
  have sub (i : ι) : U i ⊆ B := cover ▸ Set.subset_iUnion U i
  have add := integral_iUnion_fintype meas disj (fun i => hi.mono_set (sub i))
  rw [cover] at add
  have mass := integral_iUnion_fintype (μ := μ x) (f := fun _ => (1:ℝ)) meas disj
    (fun _ => (integrable_const _).integrableOn)
  simp only [cover,setIntegral_const,smul_eq_mul,mul_one] at mass
  have re : (⟪x,StepFR(P,U,c,f) x⟫_ℂ).re = ∑ i, f (c i) * (μ x).real (U i) := by
    rw [ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,diag _ _ (meas i)]
  rw [re,add,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have bound : (∑ i, e * (μ x).real (U i)) ≤ e * ‖x‖^2 := by
    rw [← Finset.mul_sum,← mass,← total x]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ B)) he
  refine le_trans (Finset.sum_le_sum ?_) bound
  intro i _
  have h := norm_setIntegral_le_of_norm_le_const (μ := μ x) (s := U i)
    (f := fun s => f (c i) - f s) (measure_lt_top _ _)
    (fun s hs => by rw [Real.norm_eq_abs]; exact osc i s hs)
  rw [integral_sub (integrable_const _) (hi.mono_set (sub i)), setIntegral_const,
    smul_eq_mul,mul_comm _ (f (c i)),Real.norm_eq_abs] at h
  exact h

/-- Uniform diagonal estimates imply an operator norm limit, and identify
its diagonal without any vector dependent subsequence. -/
theorem p4Q2PZ37BFR_limit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : ℕ → H →L[ℂ] H) (L : H → ℝ)
    (sym : ∀ n, (T n).adjoint = T n)
    (est : ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ x,
      |(⟪x,T n x⟫_ℂ).re - L x| ≤ e * ‖x‖^2) :
    ∃ A : H →L[ℂ] H, Tendsto T atTop (𝓝 A) ∧ A.adjoint = A ∧
      ∀ x, L x = (⟪x,A x⟫_ℂ).re := by
  have cau : CauchySeq T := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    let d := min (ε/2) 1
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨N,hN⟩ := eventually_atTop.1 (est (d^2/4) (by positivity))
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (p4Q2PZ37BFR_polar _ ?_ d hd (min_le_right _ _) ?_)
      (lt_of_le_of_lt (min_le_left _ _) (half_lt_self he))
    · rw [map_sub,sym,sym]
    · intro x
      rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
      obtain ⟨a,b⟩ := abs_le.mp (hN i hi x)
      obtain ⟨c,f⟩ := abs_le.mp (hN j hj x)
      exact abs_le.mpr ⟨by linarith only [a,f],by linarith only [b,c]⟩
  obtain ⟨A,hA⟩ := cauchySeq_tendsto_of_complete cau
  refine ⟨A,hA,?_,?_⟩
  · have h := (ContinuousLinearMap.adjoint.continuous.tendsto A).comp hA
    exact tendsto_nhds_unique h (hA.congr' (Eventually.of_forall fun n => (sym n).symm))
  · intro x
    have ht : Tendsto (fun n => (⟪x,T n x⟫_ℂ).re) atTop (𝓝 (⟪x,A x⟫_ℂ).re) :=
      (show Continuous (fun U : H →L[ℂ] H => (⟪x,U x⟫_ℂ).re) by fun_prop).continuousAt.tendsto.comp hA
    refine tendsto_nhds_unique ?_ ht
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [est (ε / (‖x‖^2+1)) (by positivity)] with n hn
    rw [Real.dist_eq]
    refine (hn x).trans_lt ?_
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith

/-- The supplied finite partitions may differ between bands. No nesting or
operator limits are assumed. We use strong countable additivity of the PVM. -/
theorem p4Q2PZ37BFR_resolution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (P : Set ℝ → H →L[ℂ] H)
    (zero : P ∅ = 0) (sa : ∀ A, MeasurableSet A → (P A).adjoint = P A)
    (mul : ∀ A D, MeasurableSet A → MeasurableSet D → P A * P D = P (A ∩ D))
    (one : P univ = 1)
    (sigma : ∀ {ι : Type} [Countable ι] (U : ι → Set ℝ), (∀ i, MeasurableSet (U i)) →
      Pairwise (fun i j => Disjoint (U i) (U j)) → ∀ x, HasSum (fun i => P (U i) x) (P (⋃ i, U i) x))
    (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (B : ℕ → Set ℝ) (meas : ∀ i, MeasurableSet (B i))
    (disj : Pairwise (fun i j => Disjoint (B i) (B j))) (cover : (⋃ i, B i) = univ)
    (bd : ∀ i, ∃ l r, B i ⊆ Icc l r)
    (N : ℕ → ℕ → ℕ) (U : ∀ i k, Fin (N i k) → Set ℝ) (c : ∀ i k, Fin (N i k) → ℝ)
    (hm : ∀ i k j, MeasurableSet (U i k j))
    (hd : ∀ i k, Pairwise (fun j l => Disjoint (U i k j) (U i k l)))
    (hu : ∀ i k, (⋃ j, U i k j) = B i)
    (mesh : ∀ i (f : ContinuousMap ℝ ℝ) (e : ℝ), 0 < e → ∀ᶠ k in atTop,
      ∀ j, ∀ s ∈ U i k j, |f (c i k j) - f s| ≤ e) :
    ∃ F : ℕ → ContinuousMap ℝ ℝ →ₗ[ℝ] (H →L[ℂ] H),
      (∀ i f, Tendsto (fun k => StepFR(P,(U i k),(c i k),f)) atTop (𝓝 (F i f))) ∧
      (∀ i f, (F i f).adjoint = F i f) ∧
      (∀ i f g, F i (f*g) = F i f * F i g) ∧
      (∀ i j, i ≠ j → ∀ f g, F i f * F j g = 0) ∧
      (∀ i x (f : ContinuousMap ℝ ℝ), IntegrableOn (fun s => f s) (B i) (μ x) ∧
        (∫ s in B i, f s ∂μ x) = (⟪x,F i f x⟫_ℂ).re) ∧
      (∀ i, F i 1 = P (B i)) ∧ ∀ x, HasSum (fun i => F i 1 x) x := by
  have total (x : H) : (μ x).real univ = ‖x‖ ^ 2 := by
    change (μ x univ).toReal = _
    rw [mass _ _ MeasurableSet.univ,one,ContinuousLinearMap.one_apply,ENNReal.toReal_ofReal (sq_nonneg _)]
  have diag (x : H) (A : Set ℝ) (h : MeasurableSet A) :
      (μ x).real A = (⟪x,P A x⟫_ℂ).re := by
    change (μ x A).toReal = _
    have hx := ContinuousLinearMap.adjoint_inner_left (P A) (P A x) x
    have e := mul A A h h
    rw [inter_self] at e
    rw [sa _ h,← ContinuousLinearMap.mul_apply,e] at hx
    rw [mass _ _ h,ENNReal.toReal_ofReal (sq_nonneg _),← hx]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hi (i : ℕ) (x : H) (f : ContinuousMap ℝ ℝ) : IntegrableOn (fun s => f s) (B i) (μ x) := by
    obtain ⟨l,r,h⟩ := bd i
    exact (f.continuous.integrableOn_Icc).mono_set h
  let T := fun i k (f : ContinuousMap ℝ ℝ) => StepFR(P,(U i k),(c i k),f)
  have fin := fun i k => p4Q2PZ37BFR_finite P zero sa mul (U i k) (c i k) (hm i k) (hd i k)
  have lim (i : ℕ) (f : ContinuousMap ℝ ℝ) :=
    p4Q2PZ37BFR_limit (fun k => T i k f) (fun x => ∫ s in B i, f s ∂μ x)
      (fun k => (fin i k).1 f) (fun e he =>
      (mesh i f e he).mono fun k hk x =>
        p4Q2PZ37BFR_error P μ diag total (U i k) (c i k) (hm i k) (hd i k)
          (B i) (hu i k) f x (hi i x f) e he.le hk)
  choose A ht hsa hs using lim
  let F : ℕ → ContinuousMap ℝ ℝ →ₗ[ℝ] (H →L[ℂ] H) := fun i => {
    toFun := A i
    map_add' := by
      intro f g
      apply tendsto_nhds_unique (ht i (f+g))
      refine ((ht i f).add (ht i g)).congr' (Eventually.of_forall fun k => ?_)
      simp only [T,ContinuousMap.add_apply,Complex.ofReal_add,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro a f
      change A i (a • f) = a • A i f
      apply tendsto_nhds_unique (ht i (a • f))
      refine ((ht i f).const_smul (a:ℂ)).congr' (Eventually.of_forall fun k => ?_)
      simp only [T,Finset.smul_sum,ContinuousMap.smul_apply,smul_eq_mul,Complex.ofReal_mul,smul_smul] }
  have unit (i : ℕ) : F i 1 = P (B i) := by
    apply tendsto_nhds_unique (ht i 1)
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
    have h (x : H) := sigma (U i k) (hm i k) (hd i k) x
    ext x
    have hx := (h x).unique (hasSum_fintype _)
    rw [hu] at hx
    simpa only [T,ContinuousMap.one_apply,Complex.ofReal_one,one_smul,ContinuousLinearMap.sum_apply] using hx
  refine ⟨F,ht,hsa,?_,?_,fun i x f => ⟨hi i x f,hs i f x⟩,unit,?_⟩
  · intro i f g
    apply tendsto_nhds_unique (ht i (f*g))
    exact ((ht i f).mul (ht i g)).congr' (Eventually.of_forall fun k => ((fin i k).2.1 f g).symm)
  · intro i j ne f g
    apply tendsto_nhds_unique ((ht i f).mul (ht j g))
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => Eq.symm ?_)
    refine (fin i k).2.2 (U j k) (c j k) (hm j k) ?_ f g
    intro p q
    apply (disj ne).mono
    · rw [← hu i k]
      exact Set.subset_iUnion (U i k) p
    · rw [← hu j k]
      exact Set.subset_iUnion (U j k) q
  · intro x
    have h := sigma B meas disj x
    rw [cover,one,ContinuousLinearMap.one_apply] at h
    simpa only [unit] using h

/-- The graph input is tested against the finite sums for the coordinate.
No band calculus or second moment identity is supplied here. -/
theorem p4Q2PZ37BFR_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup D] [Module ℂ D] (X : D →ₗ[ℂ] H) (dense : DenseRange X)
    (S : H →L[ℂ] H) (τ : ℕ → ℝ) (Ntest C : D → ℕ → ℝ) (t m : ℝ)
    (ht0 : 0 < t) (tk : Tendsto τ atTop (𝓝 t)) (hn : ∀ f, Tendsto (Ntest f) atTop (𝓝 ‖X f‖))
    (hc : ∀ f, Tendsto (C f) atTop (𝓝 (⟪X f,S (X f)⟫_ℂ).re))
    (h : ∀ f, ∀ᶠ n in atTop, 0 ≤ C f n ∧ C f n ≤ Real.exp (-m * τ n) * Ntest f n ^ 2)
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ) [∀ x, IsFiniteMeasure (μ x)]
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (one : ∀ x, P univ x = x) (zero : ∀ x, P ∅ x = 0)
    (pos : ∀ x, P (Iio 0) x = 0)
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (lap : ∀ x, (⟪x,S x⟫_ℂ).re = ∫ y, Real.exp (-y * t) ∂μ x)
    (Q : Submodule ℂ (H × H)) (hcQ : IsClosed (Q : Set (H × H))) (ha : Q.adjoint = Q)
    (sa : ∀ A, MeasurableSet A → (P A).adjoint = P A)
    (sigma : ∀ {ι : Type} [Countable ι] (U : ι → Set ℝ), (∀ i, MeasurableSet (U i)) →
      Pairwise (fun i j => Disjoint (U i) (U j)) → ∀ x, HasSum (fun i => P (U i) x) (P (⋃ i, U i) x))
    (B : ℕ → Set ℝ) (meas : ∀ i, MeasurableSet (B i))
    (disj : Pairwise (fun i j => Disjoint (B i) (B j))) (cover : (⋃ i, B i) = univ)
    (bd : ∀ i, ∃ l r, B i ⊆ Icc l r)
    (N : ℕ → ℕ → ℕ) (U : ∀ i k, Fin (N i k) → Set ℝ) (c : ∀ i k, Fin (N i k) → ℝ)
    (hm : ∀ i k j, MeasurableSet (U i k j))
    (hd : ∀ i k, Pairwise (fun j l => Disjoint (U i k j) (U i k l)))
    (hu : ∀ i k, (⋃ j, U i k j) = B i)
    (mesh : ∀ i (f : ContinuousMap ℝ ℝ) (e : ℝ), 0 < e → ∀ᶠ k in atTop,
      ∀ j, ∀ s ∈ U i k j, |f (c i k j) - f s| ≤ e)
    (coord : ∀ i x, ∃ y, (P (B i) x,y) ∈ Q ∧
      Tendsto (fun k => StepFR(P,(U i k),(c i k),(ContinuousMap.id ℝ)) x) atTop (𝓝 y)) :
    {z : ℂ | ¬ (∃ R : H →L[ℂ] H, ∀ f x : H, R f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  have join (A E : Set ℝ) (ma : MeasurableSet A) (me : MeasurableSet E) :
      P A * P E = P (A ∩ E) := by
    ext x
    exact mul A E ma me x
  obtain ⟨F,ht,adj,prod,cross,scalar,unit,res⟩ := p4Q2PZ37BFR_resolution P
    (ContinuousLinearMap.ext zero) sa join (ContinuousLinearMap.ext one) sigma μ mass B
      meas disj cover bd N U c hm hd hu mesh
  refine p4Q2PZ37BFQ_gap X dense S τ Ntest C t m ht0 tk hn hc h P μ mass one zero pos mul lap
    Q hcQ ha B F adj prod cross scalar meas disj cover res ?_
  intro i x
  obtain ⟨y,hy,lim⟩ := coord i x
  have ev := (show Continuous (fun T : H →L[ℂ] H => T x) by fun_prop).continuousAt.tendsto.comp
    (ht i (ContinuousMap.id ℝ))
  rw [unit,tendsto_nhds_unique ev lim]
  exact hy

/-- A volume-independent exponential row budget for three spatial axes.
The same one-dimensional geometric series is used on both half-lines. -/
theorem p4Q2PZ37BFR_lattice (c : ℝ) (hc : 0 < c) (s : Finset ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
      Real.exp (-c * ((i.natAbs : ℝ) + j.natAbs + k.natAbs))) ≤
      ((1 - Real.exp (-c))⁻¹ + (1 - Real.exp (-c))⁻¹ - 1)^3 := by
  let q := Real.exp (-c)
  let w := fun i : ℤ => q ^ i.natAbs
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have geo := hasSum_geometric_of_lt_one (Real.exp_pos (-c)).le hq
  have a : HasSum (fun n : ℕ => w n) ((1-q)⁻¹) := by simpa [w,q] using geo
  have b : HasSum (fun n : ℕ => w (- (n : ℤ))) ((1-q)⁻¹) := by simpa [w,q] using geo
  have hs : HasSum w ((1-q)⁻¹ + (1-q)⁻¹ - 1) := by
    have u := HasSum.of_nat_of_neg (f := w) a b
    simpa only [show w 0 = 1 by simp [w]] using u
  have hp (i : ℤ) : 0 ≤ w i := pow_nonneg (Real.exp_pos _).le _
  have le := (hs.summable.sum_le_tsum s (fun i _ => hp i)).trans_eq hs.tsum_eq
  have eq (i j k : ℤ) : Real.exp (-c * ((i.natAbs : ℝ) + j.natAbs + k.natAbs)) =
      w i * (w j * w k) := by
    unfold w q
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  simp only [eq,← Finset.mul_sum,← Finset.sum_mul]
  have h := pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hp i)) le 3
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc,q] using h

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFR_polar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFR_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFR_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFR_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFR_resolution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFR_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFR_lattice
