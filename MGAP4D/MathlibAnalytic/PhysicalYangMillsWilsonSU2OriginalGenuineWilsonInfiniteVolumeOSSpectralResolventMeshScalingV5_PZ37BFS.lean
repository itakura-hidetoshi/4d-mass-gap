import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralProjectionBandCalculusV5_PZ37BFR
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

theorem p4Q2PZ37BFS_grid (B : Set ℝ) (meas : MeasurableSet B) (bd : ∃ l r, B ⊆ Icc l r) :
    ∃ (N : ℕ → ℕ) (U : ∀ k, Fin (N k) → Set ℝ) (c : ∀ k, Fin (N k) → ℝ),
    (∀ k j, MeasurableSet (U k j)) ∧
    (∀ k, Pairwise (fun j l => Disjoint (U k j) (U k l))) ∧
    (∀ k, (⋃ j, U k j) = B) ∧
    (∀ (f : ContinuousMap ℝ ℝ) (e : ℝ), 0 < e → ∀ᶠ k in atTop,
      ∀ j, ∀ s ∈ U k j, |f (c k j) - f s| ≤ e) := by
  obtain ⟨l,r,hb⟩ := bd
  let d (k : ℕ) := (k : ℝ) + 1
  have dp (k : ℕ) : 0 < d k := by unfold d; positivity
  choose N hN using fun k : ℕ => exists_nat_gt ((r-l)*d k)
  let U := fun k (j : Fin (N k)) => B ∩ (fun s : ℝ => (s-l)*d k) ⁻¹'
    Ico (j.val : ℝ) ((j.val : ℝ)+1)
  let c := fun k (j : Fin (N k)) => l + (j.val : ℝ) / d k
  refine ⟨N,U,c,fun k j => meas.inter (measurableSet_Ico.preimage (by fun_prop)),?_,?_,?_⟩
  · intro k i j hij
    apply Set.disjoint_left.mpr
    rintro s ⟨_,hi⟩ ⟨_,hj⟩
    exact hij (Fin.ext ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hi.1)).mpr hi |>.symm.trans
      ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) hj.1)).mpr hj)))
  · intro k
    apply Set.Subset.antisymm (iUnion_subset fun j => inter_subset_left)
    intro s hs
    have h0 := mul_nonneg (sub_nonneg.mpr (hb hs).1) (dp k).le
    have hj : ⌊(s-l)*d k⌋₊ < N k := by
      exact_mod_cast (Nat.floor_le h0).trans_lt
        ((mul_le_mul_of_nonneg_right (sub_le_sub_right (hb hs).2 l) (dp k).le).trans_lt (hN k))
    exact mem_iUnion.mpr ⟨⟨_,hj⟩,hs,Nat.floor_le h0,Nat.lt_floor_add_one _⟩
  · intro f e he
    obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous
        (show ContinuousOn f (Icc l r) from f.continuous.continuousOn)) e he
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
      with k hk
    intro j s hs
    have h1 : (j.val : ℝ) / d k ≤ s-l := (div_le_iff₀ (dp k)).mpr hs.2.1
    have h2 : s-l < ((j.val : ℝ)+1) / d k := (lt_div_iff₀ (dp k)).mpr hs.2.2
    rw [add_div] at h2
    change 1 / d k < δ at hk
    have h3 : c k j ≤ s := by unfold c; linarith
    have h4 : c k j ∈ Icc l r :=
      ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) (dp k).le),h3.trans (hb hs.1).2⟩
    rw [← Real.dist_eq]
    apply le_of_lt
    apply hf _ h4 _ (hb hs.1)
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h3)]
    unfold c
    linarith

theorem p4Q2PZ37BFS_unique {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T U : H →L[ℂ] H) (a : T.adjoint = T) (b : U.adjoint = U)
    (eq : ∀ x, (⟪x,T x⟫_ℂ).re = (⟪x,U x⟫_ℂ).re) : T = U := by
  by_contra ne
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let e := min (‖T-U‖ / 2) 1
  have he : 0 < e := lt_min (half_pos pos) zero_lt_one
  have small : e ≤ 1 := min_le_right _ _
  have lt : e < ‖T-U‖ := (min_le_left _ _).trans_lt (half_lt_self pos)
  apply lt.not_ge
  apply p4Q2PZ37BFR_polar (T-U) (by rw [map_sub,a,b]) e he small
  intro x
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,eq,sub_self,abs_zero]
  positivity

theorem p4Q2PZ37BFS_restrict {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : Set ℝ → H →L[ℂ] H) (μ : H → Measure ℝ)
    (mass : ∀ x A, MeasurableSet A → μ x A = ENNReal.ofReal (‖P A x‖ ^ 2))
    (mul : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ x, P A (P B x) = P (A ∩ B) x)
    (A : Set ℝ) (ma : MeasurableSet A) (x : H) : μ (P A x) = (μ x).restrict A := by
  ext D md
  rw [Measure.restrict_apply md,mass _ D md,mass _ _ (md.inter ma),mul D A md ma]

theorem p4Q2PZ37BFS_coord {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Set ℝ) (F : ContinuousMap ℝ ℝ →ₗ[ℝ] (H →L[ℂ] H))
    (adj : ∀ f, (F f).adjoint = F f)
    (prod : ∀ f g, F (f*g) = F f * F g)
    (μ : H → Measure ℝ) (pos : ∀ x, μ x (Iio 0) = 0)
    (scalar : ∀ x (f : ContinuousMap ℝ ℝ),
      (∫ s in A, f s ∂μ x) = (⟪x,F f x⟫_ℂ).re)
    (Q : Submodule ℂ (H × H)) (R : H →L[ℂ] H)
    (inv : ∀ f x : H, R f = x ↔ (x,f + (-1 : ℂ) • x) ∈ Q)
    (g : ContinuousMap ℝ ℝ) (weight : ∀ s : ℝ, 0 ≤ s → g s * (1+s) = 1)
    (loc : R * F 1 = F g) (x : H) : (F 1 x,F (ContinuousMap.id ℝ) x) ∈ Q := by
  let f : ContinuousMap ℝ ℝ := 1 + ContinuousMap.id ℝ
  have ident : F (g*f) = F 1 := by
    apply p4Q2PZ37BFS_unique _ _ (adj _) (adj _)
    intro y
    rw [← scalar,← scalar]
    apply integral_congr_ae
    have h : ∀ᵐ s ∂μ y, 0 ≤ s := by
      rw [ae_iff]
      simpa only [not_le,Iio_def] using pos y
    filter_upwards [ae_restrict_of_ae h] with s hs
    exact weight s hs
  have hR : R * F f = F 1 := by
    calc
      _ = R * (F 1 * F f) := by rw [← prod,one_mul]
      _ = F 1 := by rw [← mul_assoc,loc,← prod,ident]
  have h := (inv (F f x) (F 1 x)).mp (show (R * F f) x = F 1 x by rw [hR])
  simpa [f,add_comm] using h

theorem p4Q2PZ37BFS_gap {H : Type} {D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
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
    (R : H →L[ℂ] H) (rs : R.adjoint = R)
    (inv : ∀ f x : H, R f = x ↔ (x,f + (-1 : ℂ) • x) ∈ Q)
    (comm : ∀ i, P (B i) * R = R * P (B i))
    (g : ContinuousMap ℝ ℝ) (weight : ∀ s : ℝ, 0 ≤ s → g s * (1+s) = 1)
    (diag : ∀ x, (⟪x,R x⟫_ℂ).re = ∫ s, g s ∂μ x) :
    {z : ℂ | ¬ (∃ V : H →L[ℂ] H, ∀ f x : H, V f = x ↔ (x,f + z • x) ∈ Q)} ⊆
      Complex.ofReal '' Ici m := by
  choose N U c hm hd hu mesh using fun i => p4Q2PZ37BFS_grid (B i) (meas i) (bd i)
  have join (A E : Set ℝ) (ma : MeasurableSet A) (me : MeasurableSet E) :
      P A * P E = P (A ∩ E) := by
    ext x
    exact mul A E ma me x
  obtain ⟨F,_ht,adj,prod,cross,scalar,unit,res⟩ := p4Q2PZ37BFR_resolution P
    (ContinuousLinearMap.ext zero) sa join (ContinuousLinearMap.ext one) sigma μ mass B
      meas disj cover bd N U c hm hd hu mesh
  refine p4Q2PZ37BFQ_gap X dense S τ Ntest C t m ht0 tk hn hc h P μ mass one zero pos mul lap
    Q hcQ ha B F adj prod cross scalar meas disj cover res ?_
  intro i x
  have nonneg (y : H) : μ y (Iio 0) = 0 := by
    rw [mass _ _ measurableSet_Iio,pos]
    simp
  have loc : R * F i 1 = F i g := by
    rw [unit]
    refine p4Q2PZ37BFS_unique _ _ ?sym (adj _ _) ?_
    case sym =>
      rw [← ContinuousLinearMap.star_eq_adjoint,star_mul,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.star_eq_adjoint,rs,sa _ (meas i),comm]
    · intro y
      have hj : P (B i) * (R * P (B i)) = R * P (B i) := by
        rw [← mul_assoc,comm,mul_assoc,join _ _ (meas i) (meas i),inter_self]
      have he := ContinuousLinearMap.adjoint_inner_left (P (B i)) ((R * P (B i)) y) y
      rw [sa _ (meas i),← ContinuousLinearMap.mul_apply,hj] at he
      rw [← he,ContinuousLinearMap.mul_apply,diag,
        p4Q2PZ37BFS_restrict P μ mass mul _ (meas i) y,(scalar i y g).2]
  exact p4Q2PZ37BFS_coord (B i) (F i) (adj i) (prod i) μ nonneg
    (fun y f => (scalar i y f).2) Q R inv g weight loc x

theorem p4Q2PZ37BFS_scale (a m : ℝ) (ha : 0 < a) (hm : 0 < m) :
    a * (1 - Real.exp (-(m*a)))⁻¹ ≤ a + 1/m := by
  have h : 0 < m*a := mul_pos hm ha
  have hd := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))
  have le := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m*a))
    (Real.exp_pos (-(m*a))).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at le
  rw [← div_eq_mul_inv,div_le_iff₀ hd]
  field_simp
  rw [mul_comm m a] at le
  linarith only [le]

theorem p4Q2PZ37BFS_lattice (a A m : ℝ) (ha : 0 < a) (haA : a ≤ A)
    (hm : 0 < m) (s : Finset ℤ) :
    a^3 * (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
      Real.exp (-(m*a) * ((i.natAbs : ℝ) + j.natAbs + k.natAbs))) ≤ (A + 2/m)^3 := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (p4Q2PZ37BFR_lattice (m*a) (mul_pos hm ha) s) (pow_nonneg ha.le 3))
  rw [← mul_pow]
  have hp := Real.exp_pos (-(m*a))
  have hd := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hm ha)))
  have hi : 1 ≤ (1 - Real.exp (-(m*a)))⁻¹ := by
    rw [← one_div,le_div_iff₀ hd]
    linarith
  apply pow_le_pow_left₀ (mul_nonneg ha.le (by linarith))
  rw [show (2 : ℝ)/m = 1/m + 1/m by ring]
  linarith only [p4Q2PZ37BFS_scale a m ha hm,haA]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFS_grid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFS_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFS_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFS_coord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFS_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFS_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFS_lattice
