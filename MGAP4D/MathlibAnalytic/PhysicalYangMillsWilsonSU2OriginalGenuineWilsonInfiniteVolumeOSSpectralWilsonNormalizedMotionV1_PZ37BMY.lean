import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxialFluxV1_PZ37BMX
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ComplexOrder Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 600000

set_option maxRecDepth 6000

theorem p4Q2PZ37BMY_tail (F ρ : ℝ → ℝ) (k m : ℝ)
    (f : Continuous F) (r : Continuous ρ) (hf : F (-1) = 0) (hf' : F 1 = 0)
    (hr : ρ (-1) = 0) (pos : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < ρ x)
    (df : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt F ((m-x)*ρ x) x)
    (dr : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt ρ ((k-x/(1-x^2))*ρ x) x)
    (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : k*F u ≤ (1-u)*ρ u := by
  let d := fun x => ρ x * (k*(m-1)+1+x/(1+x))
  apply sub_nonpos.mp
  refine p4Q2PZ37BMX_barrier (fun x => k*F x-(1-x)*ρ x) d (by fun_prop) ?_
    (by simp [hf,hr]) (by simp [hf']) ?_ u hu
  · intro x hx
    have a : 0 < 1+x := by linarith [hx.1]
    have b : 0 < 1-x := by linarith [hx.2]
    convert ((df x hx).const_mul k).sub (((hasDerivAt_id' x).const_sub 1).mul (dr x hx)) using 1
    unfold d
    rw [show 1-x^2 = (1-x)*(1+x) by ring]
    field_simp
    ring
  · intro x hx y hy hxy h
    have a : 0 < 1+x := by linarith [hx.1]
    have b : 0 < 1+y := by linarith [hy.1]
    have e : x/(1+x) ≤ y/(1+y) := by
      rw [div_le_div_iff₀ a b]
      linarith
    unfold d at h ⊢
    have t := pos_of_mul_pos_right h (pos x hx).le
    exact mul_nonneg (pos y hy).le (by linarith)

theorem p4Q2PZ37BMY_drift (u m g k h R : ℝ)
    (hu : |u| ≤ 1) (s : 1-u ≤ R) (hm : |1-m| ≤ 2*R)
    (hg : |g| ≤ R) (a : 0 ≤ k*h) (b : k*h ≤ 1-u) :
    |m-u+u*g-k*h| ≤ 4*R ∧ |m-u+3*u*g-k*h| ≤ 6*R := by
  have q : |u*g| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hg
  rw [abs_le] at hm q hu
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem p4Q2PZ37BMY_step (j k M N D B : ℝ) (hj : 0 ≤ j)
    (hm : 0 ≤ M) (mean : k*B ≤ 5/2) (stein : N = B*M+j*D)
    (flux : k*D ≤ M) : k*N ≤ (5/2+j)*M := by
  rw [stein]
  linarith [mul_le_mul_of_nonneg_right mean hm, mul_le_mul_of_nonneg_left flux hj]

theorem p4Q2PZ37BMY_six (M : ℕ → ℝ) (h : M 0 = 1)
    (step : ∀ j : ℕ, j < 6 → M (j+1) ≤ (5/2+(j:ℝ))*M j) :
    M 6 ≤ 675675/64 := by
  have h0 := step 0 (by decide)
  have h1 := step 1 (by decide)
  have h2 := step 2 (by decide)
  have h3 := step 3 (by decide)
  have h4 := step 4 (by decide)
  have h5 := step 5 (by decide)
  norm_num at h0 h1 h2 h3 h4 h5
  linarith

theorem p4Q2PZ37BMY_variance (v p m : ℝ) (hp : 0 ≤ p)
    (lo : (1-m)/3*p ≤ v) (cap : p ≤ 2*(1-m)) : p^2/6 ≤ v := by
  linarith [mul_le_mul_of_nonneg_right cap hp]

theorem p4Q2PZ37BMY_motion (a b h D y g u J p r t : ℝ)
    (ht : 0 ≤ t) (hu : |u| ≤ 1) (hy : |y| ≤ 2*t)
    (hg : |g| ≤ t^2) (hh : |h| ≤ 2*t^4) (hd : |D| ≤ 4*t^2)
    (hj : |J| ≤ 6*t^2) (hp : |p-u^2| ≤ 1) (hr : |r| ≤ 2*t^2) :
    |a^3*h*D-a^2*b*y*g*(u*J+g*(p-u^2))-(3/2)*a*b^2*g*u*r-b^3*y*r/2| ≤
      8*(|a| *t^2+|b| *t)^3 := by
  have e : |u*J+g*(p-u^2)| ≤ 7*t^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) hu)
      (mul_le_of_le_one_right (abs_nonneg _) hp)).trans (by linarith)
  have x : |a^3*h*D| ≤ |a|^3*(2*t^4)*(4*t^2) := by
    rw [abs_mul,abs_mul,abs_pow]
    gcongr
  have z : |a^2*b*y*g*(u*J+g*(p-u^2))| ≤ |a|^2*|b| *(2*t)*t^2*(7*t^2) := by
    simp only [abs_mul,abs_pow]
    gcongr
  have w : |(3/2)*a*b^2*g*u*r| ≤ (3/2)*|a| *|b|^2*t^2*1*(2*t^2) := by
    simp only [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
    gcongr
  have v : |b^3*y*r/2| ≤ |b|^3*(2*t)*(2*t^2)/2 := by
    rw [abs_div,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    gcongr
  have tri (x y : ℝ) : |x-y| ≤ |x|+|y| := by
    rw [sub_eq_add_neg, ← abs_neg y]
    exact abs_add_le _ _
  refine (tri _ _).trans ?_
  refine (add_le_add (tri _ _) v).trans ?_
  refine (add_le_add (add_le_add (tri _ _) w) le_rfl).trans ?_
  linarith [show 0 ≤ |a|^2*|b| *t^5 by positivity,
    show 0 ≤ |a| *|b|^2*t^4 by positivity,show 0 ≤ |b|^3*t^3 by positivity]

theorem p4Q2PZ37BMY_normalize (x a b k t σ C : ℝ)
    (hk : 0 < k) (ht : 0 ≤ t) (hs : 0 < σ) (hc : 0 ≤ C)
    (large : 1 ≤ k*t^2) (scale : |a|/k+|b|/Real.sqrt k ≤ C*σ)
    (motion : |x| ≤ 8*(|a| *t^2+|b| *t)^3) :
    (x/σ^3)^2 ≤ 64*C^6*(k*t^2)^6 := by
  have sk := Real.sqrt_pos.mpr hk
  have e : 1 ≤ Real.sqrt k*t := by
    have q : 1 ≤ (Real.sqrt k*t)^2 := by rw [mul_pow,Real.sq_sqrt hk.le]; exact large
    nlinarith [mul_nonneg sk.le ht]
  have z : |a| *t^2+|b| *t ≤ C*σ*(k*t^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right scale (by positivity : 0 ≤ k*t^2))
    have f : |a|/k+|b|/Real.sqrt k = (|a|+|b| *Real.sqrt k)/k := by
      rw [add_div]
      congr 1
      rw [div_eq_div_iff sk.ne' hk.ne', mul_assoc, ← sq, Real.sq_sqrt hk.le]
    rw [f, ← mul_assoc, div_mul_cancel₀ _ hk.ne']
    linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ |b| *t by positivity)]
  have w : |x/σ^3| ≤ 8*C^3*(k*t^2)^3 := by
    rw [abs_div,abs_of_pos (pow_pos hs 3), div_le_iff₀ (pow_pos hs 3)]
    exact motion.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) z 3) (by norm_num : (0:ℝ) ≤ 8)).trans (by apply le_of_eq; ring))
  rw [← sq_abs]
  rw [sq]
  exact (mul_le_mul w w (abs_nonneg _) (by positivity)).trans (by apply le_of_eq; ring)

theorem p4Q2PZ37BMY_average {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (x R : Ω → ℝ) (C : ℝ) (ix : Integrable (fun w => (x w)^2) μ)
    (ir : Integrable (fun w => (R w)^6) μ)
    (pt : ∀ w, (x w)^2 ≤ 64*C^6*(R w)^6)
    (mom : (∫ w, (R w)^6 ∂μ) ≤ 675675/64) :
    (∫ w, (x w)^2 ∂μ) ≤ 675675*C^6 := by
  have h := integral_mono ix (ir.const_mul (64*C^6)) pt
  rw [integral_const_mul] at h
  linarith [mul_le_mul_of_nonneg_left mom (show 0 ≤ C^6 by positivity)]

theorem p4Q2PZ37BMY_absolute {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω → ℝ) (B : ℝ)
    (i : Integrable x μ) (ix : Integrable (fun w => (x w)^2) μ)
    (l : (∫ w, (x w)^2 ∂μ) ≤ B) : (∫ w, |x w| ∂μ) ≤ (1+B)/2 := by
  have h := integral_mono (i.abs.const_mul 2) ((integrable_const (1:ℝ)).add ix)
    (show (fun w => 2*|x w|) ≤ (fun w => (1:ℝ)+(x w)^2) from fun w => by
      nlinarith [sq_nonneg (1-|x w|),sq_abs (x w)])
  change (∫ w, 2*|x w| ∂μ) ≤ ∫ w, (1:ℝ)+(x w)^2 ∂μ at h
  rw [integral_const_mul, integral_add (integrable_const (1:ℝ)) ix] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith

theorem p4Q2PZ37BMY_coupled (S T : Finset ℕ) (d : ℕ → ℝ) (e : ℕ → ℕ → ℝ)
    (L : ℝ) (hd : ∀ i ∈ S, 0 ≤ d i)
    (row : ∀ i ∈ S, ∑ j ∈ T, |e i j| ≤ L*d i) :
    |∑ i ∈ S, ∑ j ∈ T, e i j| ≤ L * ∑ i ∈ S, |d i| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [abs_of_nonneg (hd i hi)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (row i hi)

theorem p4Q2PZ37BMY_split (C W : ℝ) (hc : 0 < C) (hw : 0 ≤ W) :
    C-C^2/(C+W) ≤ min C W := by
  apply le_min
  · exact sub_le_self _ (by positivity)
  · rw [sub_le_comm,le_div_iff₀ (by positivity : 0 < C+W)]
    nlinarith [sq_nonneg W]

theorem p4Q2PZ37BMY_trial (δ m b τ : ℕ → ℝ) (n : ℕ) (a X : ℝ)
    (ha : a ≤ 1) (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (total : (∑ i ∈ Finset.range n, δ i) = X-1)
    (pos : ∀ i < n, 0 < δ i) (hm : ∀ i < n, 0 < m i)
    (ht : ∀ i < n, 0 < τ i) (hb : ∀ i < n, 0 ≤ b i)
    (test : (∑ i ∈ Finset.range n, min ((δ i)^2*m i) (2704*(b i/τ i))) ≤ 38) :
    ∃ t α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧
      (∑ i ∈ Finset.range n, ((δ i)⁻¹+(1+t i)^2*m i)*(α i-α (i+1))^2) +
      (∑ i ∈ Finset.range n, (t i)^2*(b i/τ i)*(α (i+1))^2) ≤ 1/30 := by
  let C := fun i => (δ i)^2*m i
  let A := fun i => C i + 2704*(b i/τ i)
  let ρ := fun i (t : ℝ) => (1+t)^2*m i
  let V := fun i (t : ℝ) => t^2*(b i/τ i)
  have curv (i : ℕ) (hi : i < n) : 0 < A i := by
    exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos (pos i hi) 2) (hm i hi))
      (mul_nonneg (by norm_num) (div_nonneg (hb i hi) (ht i hi).le))
  have gram (i : ℕ) (_ : i < n) (t : ℝ) :
      (δ i)^2*ρ i t+2704*V i t = C i+2*C i*t+A i*t^2 := by
    unfold ρ V A C
    ring
  have cost : (∑ i ∈ Finset.range n, (C i-(C i)^2/A i)) ≤ 38 := by
    apply le_trans _ test
    refine Finset.sum_le_sum ?_
    intro i hi
    have q := Finset.mem_range.mp hi
    exact p4Q2PZ37BMY_split (C i) (2704*(b i/τ i))
      (mul_pos (pow_pos (pos i q) 2) (hm i q))
      (mul_nonneg (by norm_num) (div_nonneg (hb i q) (ht i q).le))
  obtain ⟨t,α,_,h0,hn,h⟩ := p4Q2PZ37BMV_trial δ A C C ρ V n a X ha time scale total
    pos curv (fun i hi t => mul_nonneg (sq_nonneg _) (hm i hi).le)
    (fun i hi t => mul_nonneg (sq_nonneg _) (div_nonneg (hb i hi) (ht i hi).le)) gram cost
  exact ⟨t,α,h0,hn,h⟩


end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_drift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_motion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_normalize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_absolute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_coupled
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMY_trial
