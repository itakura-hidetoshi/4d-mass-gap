import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarRotationV1_PZ37BMW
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

theorem p4Q2PZ37BMX_barrier (H d : ℝ → ℝ) (h : Continuous H)
    (der : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt H (d x) x)
    (left : H (-1) = 0) (right : H 1 = 0)
    (sg : ∀ x ∈ Ioo (-1:ℝ) 1, ∀ y ∈ Ioo (-1:ℝ) 1, x < y → 0 < d x → 0 ≤ d y)
    (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : H u ≤ 0 := by
  by_contra! bad
  obtain ⟨x,hx,ex⟩ := exists_hasDerivAt_eq_slope H d hu.1 h.continuousOn
    (fun x t => der x ⟨t.1,t.2.trans hu.2⟩)
  obtain ⟨y,hy,ey⟩ := exists_hasDerivAt_eq_slope H d hu.2 h.continuousOn
    (fun y t => der y ⟨hu.1.trans t.1,t.2⟩)
  rw [left,sub_zero] at ex
  rw [right,zero_sub] at ey
  have e := sg x ⟨hx.1,hx.2.trans hu.2⟩ y ⟨hu.1.trans hy.1,hy.2⟩
    (hx.2.trans hy.1) (by rw [ex]; exact div_pos bad (sub_pos.mpr hu.1))
  rw [ey] at e
  exact (not_lt.mpr e) (div_neg_of_neg_of_pos (neg_neg_of_pos bad) (sub_pos.mpr hu.2))

theorem p4Q2PZ37BMX_affine (H w : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a)
    (h : Continuous H) (hw : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < w x)
    (der : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt H (w x * (a*x+b)) x)
    (left : H (-1) = 0) (right : H 1 = 0)
    (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : H u ≤ 0 := by
  refine p4Q2PZ37BMX_barrier H (fun x => w x * (a*x+b)) h der left right ?_ u hu
  intro x hx y hy hxy hp
  have px : 0 < a*x+b := pos_of_mul_pos_right hp (hw x hx).le
  exact mul_nonneg (hw y hy).le (by linarith [mul_le_mul_of_nonneg_left hxy.le ha])

theorem p4Q2PZ37BMX_flux (ρ : ℝ → ℝ) (m x : ℝ) (h : Continuous ρ) :
    HasDerivAt (fun t => ∫ v in (-1:ℝ)..t, (m-v)*ρ v) ((m-x)*ρ x) x := by
  have c : Continuous (fun v => (m-v)*ρ v) := by fun_prop
  exact (c.integral_hasStrictDerivAt (-1) x).hasDerivAt

theorem p4Q2PZ37BMX_density (k x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun v : ℝ => (1-v^2)*(Real.sqrt (1-v^2)*Real.exp (k*v)))
      ((k*(1-x^2)-3*x)*(Real.sqrt (1-x^2)*Real.exp (k*x))) x := by
  have hp : 0 < 1-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)]
  have p : HasDerivAt (fun v : ℝ => 1-v^2) (-2*x) x := by
    convert ((hasDerivAt_id' x).pow 2).const_sub 1 using 1
    ring
  have hs := Real.sqrt_pos.2 hp
  convert p.mul ((p.sqrt hp.ne').mul ((hasDerivAt_id' x).const_mul k).exp) using 1
  have e : (1-x^2)*(-2*x/(2*Real.sqrt (1-x^2))) = -x*Real.sqrt (1-x^2) := by
    rw [← mul_div_assoc,div_eq_iff (by positivity)]
    linarith [congrArg (fun t : ℝ => x*t) (Real.sq_sqrt hp.le)]
  simp only [Pi.mul_apply]
  linarith [congrArg (fun t : ℝ => t*Real.exp (k*x)) e]

theorem p4Q2PZ37BMX_upper (F G ρ : ℝ → ℝ) (k m : ℝ) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (f : Continuous F) (g : Continuous G)
    (hf : F (-1) = 0) (hf' : F 1 = 0) (hg : G (-1) = 0) (hg' : G 1 = 0)
    (pos : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < ρ x)
    (df : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt F ((m-x)*ρ x) x)
    (dg : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt G ((k*(1-x^2)-3*x)*ρ x) x)
    (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : F u ≤ (1+m)/3*G u := by
  let c := (1+m)/3
  have hc : 0 ≤ c := by unfold c; linarith
  apply sub_nonpos.mp
  refine p4Q2PZ37BMX_affine (fun x => F x-c*G x)
    (fun x => (1+x)*ρ x) (k*c) (m-k*c) (mul_nonneg hk hc)
    (by fun_prop) (fun x hx => mul_pos (by linarith [hx.1,hx.2]) (pos x hx)) ?_
    (by simp [hf,hg]) (by simp [hf',hg']) u hu
  intro x hx
  convert (df x hx).sub ((dg x hx).const_mul c) using 1
  unfold c
  ring

theorem p4Q2PZ37BMX_lower (F G ρ : ℝ → ℝ) (k m : ℝ) (hk : 0 ≤ k)
    (hm : m ≤ 1) (f : Continuous F) (g : Continuous G)
    (hf : F (-1) = 0) (hf' : F 1 = 0) (hg : G (-1) = 0) (hg' : G 1 = 0)
    (pos : ∀ x ∈ Ioo (-1:ℝ) 1, 0 < ρ x)
    (df : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt F ((m-x)*ρ x) x)
    (dg : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt G ((k*(1-x^2)-3*x)*ρ x) x)
    (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : (1-m)/3*G u ≤ F u := by
  let c := (1-m)/3
  have hc : 0 ≤ c := by unfold c; linarith
  apply sub_nonpos.mp
  refine p4Q2PZ37BMX_affine (fun x => c*G x-F x)
    (fun x => (1-x)*ρ x) (k*c) (k*c-m) (mul_nonneg hk hc)
    (by fun_prop) (fun x hx => mul_pos (by linarith [hx.1,hx.2]) (pos x hx)) ?_
    (by simp [hf,hg]) (by simp [hf',hg']) u hu
  intro x hx
  convert ((dg x hx).const_mul c).sub (df x hx) using 1
  unfold c
  ring

theorem p4Q2PZ37BMX_ratio (F G m : ℝ) (hm : m ≤ 1) (hg : 0 < G)
    (lo : (1-m)/3*G ≤ F) (hi : F ≤ (1+m)/3*G) :
    0 ≤ F/G ∧ F/G ≤ 2/3 := by
  have l := (le_div_iff₀ hg).mpr lo
  have r := (div_le_iff₀ hg).mpr hi
  constructor <;> linarith

theorem p4Q2PZ37BMX_square (u y z w g : ℝ) (sphere : u^2+y^2+z^2+w^2 = 1) :
    (g*(1-u^2))^2+(-g*u*y)^2+(-g*u*z)^2+(-g*u*w)^2 = g^2*(1-u^2) := by
  linarith [congrArg (fun t : ℝ => g^2*u^2*t) sphere]

theorem p4Q2PZ37BMX_orthogonal (u y z w g : ℝ) :
    (-g*u*y)*((z^2+w^2)/2)+(-g*u*z)*(-y*z/2)+(-g*u*w)*(-y*w/2) = 0 := by
  ring

theorem p4Q2PZ37BMX_mixed (u y z w g a b : ℝ) (sphere : u^2+y^2+z^2+w^2 = 1)
    (lo : 0 ≤ g) (hi : g ≤ 2/3) :
    (a*(g*(1-u^2)))^2+(a*(-g*u*y)+b*((z^2+w^2)/2))^2+
    (a*(-g*u*z)+b*(-y*z/2))^2+(a*(-g*u*w)+b*(-y*w/2))^2 ≤
      2/3*(a^2*(g*(1-u^2))+b^2*((z^2+w^2)/2)) := by
  have p : 0 ≤ 1-u^2 := by linarith [sq_nonneg y,sq_nonneg z,sq_nonneg w]
  have q := (p4Q2PZ37BMW_speed u y z w sphere).1
  linarith [congrArg (fun t : ℝ => a^2*t) (p4Q2PZ37BMX_square u y z w g sphere),
    congrArg (fun t : ℝ => a*b*t) (p4Q2PZ37BMX_orthogonal u y z w g),
    mul_le_mul_of_nonneg_left q (sq_nonneg b),
    mul_nonneg (sq_nonneg b) (add_nonneg (sq_nonneg z) (sq_nonneg w)),
    mul_nonneg (sq_nonneg a) (mul_nonneg (mul_nonneg lo (sub_nonneg.mpr hi)) p)]

theorem p4Q2PZ37BMX_trial (δ m b τ : ℕ → ℝ) (n : ℕ) (a X : ℝ)
    (ha : a ≤ 1) (time : (n:ℝ)*a = 4) (scale : X*(1-a/2)^(2*n) = 1)
    (total : (∑ i ∈ Finset.range n, δ i) = X-1)
    (pos : ∀ i < n, 0 < δ i) (hm : ∀ i < n, 0 < m i)
    (ht : ∀ i < n, 0 < τ i) (hb : ∀ i < n, 0 ≤ b i)
    (fee : ∀ i < n, b i ≤ 2/3*m i)
    (test : (∑ i ∈ Finset.range n, m i/τ i) ≤ 57/2704) :
    ∃ t α : ℕ → ℝ, α 0 = 1 ∧ α n = 0 ∧
      (∑ i ∈ Finset.range n, ((δ i)⁻¹+(1+t i)^2*m i)*(α i-α (i+1))^2) +
      (∑ i ∈ Finset.range n, (t i)^2*(b i/τ i)*(α (i+1))^2) ≤ 1/30 := by
  have test' : (∑ i ∈ Finset.range n, m i/(3/4*τ i)) ≤ 19/676 := by
    have e (i : ℕ) : m i/(3/4*τ i) = 4/3*(m i/τ i) := by
      rw [div_eq_mul_inv, mul_inv_rev]
      norm_num
      ring
    simp only [e, ← Finset.mul_sum]
    linarith
  obtain ⟨t,α,h0,hn,h⟩ := p4Q2PZ37BMW_trial δ m (fun i => 3/4*b i)
    (fun i => 3/4*τ i) n a X ha time scale total pos hm
    (fun i hi => mul_pos (by norm_num) (ht i hi))
    (fun i hi => mul_nonneg (by norm_num) (hb i hi))
    (fun i hi => by linarith [fee i hi]) test'
  have e (i : ℕ) : 3/4*b i/(3/4*τ i) = b i/τ i := mul_div_mul_left _ _ (by norm_num)
  simp only [e] at h
  exact ⟨t,α,h0,hn,h⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_barrier
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_affine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMX_trial
