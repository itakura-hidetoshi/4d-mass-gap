import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonScoreDecimationV1_PZ37BLX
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

theorem p4Q2PZ37BLY_density (h l t : ℝ → ℝ) (H L T : ℝ)
    (hh : HasDerivAt h H 0) (hl : HasDerivAt l L 0) (ht : HasDerivAt t T 0)
    (pos : 0 < h 0) :
    HasDerivAt (fun s => Real.log (h s)+l s/2+t s) (H/h 0+L/2+T) 0 := by
  exact ((hh.log pos.ne').add (hl.div_const 2)).add ht

theorem p4Q2PZ37BLY_wilson (d f A div H L T : ℝ)
    (joint : d = -div-(H+L/2+T)) (base : f = -div-2*H) (space : A = -div-L) :
    2*d = f+A-2*T := by linarith

theorem p4Q2PZ37BLY_poisson {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hb : IsCoercive B)
    (f : E) (G : E → E) (invariant : ∀ x y, B (G x) (G y) = B x y)
    (onto : Function.Surjective G) (fixed : ∀ y, ⟪f,G y⟫_ℝ = ⟪f,y⟫_ℝ) :
    ∃ ψ, (∀ y, B ψ y = ⟪f,y⟫_ℝ) ∧ G ψ = ψ := by
  obtain ⟨ψ,h,u⟩ := p4Q2PZ37BLS_poisson B hb f
  refine ⟨ψ,h,u _ ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  rw [invariant,h,fixed]

theorem p4Q2PZ37BLY_fit {E W F Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : F →ₗ[ℝ] Y) (V : F) (K : W →ₗ[ℝ] F) (ker : ∀ b, A (K b) = 0)
    (L : F →ₗ[ℝ] E) (g : E) (R : ℝ)
    (trial : ∃ b, 64*‖L (V-K b)-g‖^2 ≤ R) :
    ∃ c : W, A (V-K c) = A V ∧ (∀ b, ⟪L (V-K c)-g,L (K b)⟫_ℝ = 0) ∧
      64*‖L (V-K c)-g‖^2 ≤ R := by
  obtain ⟨c,h,p,z⟩ := p4Q2PZ37BLX_fixed A V K ker L g
  obtain ⟨b,hb⟩ := trial
  exact ⟨c,h,p,by linarith only [hb,z b,sq_nonneg ‖L (K (c-b))‖]⟩

theorem p4Q2PZ37BLY_even {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f g : E) (J C ρ : ℝ) (hd : ‖d‖^2 = J) (he : ‖e‖^2 = J)
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (corr : ⟪f,g⟫_ℝ = ρ) (cross : ⟪d,e⟫_ℝ = -C)
    (one : ⟪d,f⟫_ℝ = 1) (two : ⟪e,g⟫_ℝ = 1) (left : ⟪d,g⟫_ℝ = 0) (right : ⟪e,f⟫_ℝ = 0) :
    ‖(1+ρ) • (d+e)-(f+g)‖^2 = (1+ρ)^2*(2*J-1-2*C)-(1-ρ^2) := by
  rw [norm_sub_sq_real,real_inner_smul_left,inner_add_left,inner_add_right,inner_add_right,
    one,two,left,right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    norm_add_sq_real,norm_add_sq_real,hd,he,hf,hg,corr,cross]
  ring

theorem p4Q2PZ37BLY_odd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f g : E) (J C ρ : ℝ) (hd : ‖d‖^2 = J) (he : ‖e‖^2 = J)
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (corr : ⟪f,g⟫_ℝ = ρ) (cross : ⟪d,e⟫_ℝ = -C)
    (one : ⟪d,f⟫_ℝ = 1) (two : ⟪e,g⟫_ℝ = 1) (left : ⟪d,g⟫_ℝ = 0) (right : ⟪e,f⟫_ℝ = 0) :
    ‖(1-ρ) • (d-e)-(f-g)‖^2 = (1-ρ)^2*(2*J-1+2*C)-(1-ρ^2) := by
  rw [norm_sub_sq_real,real_inner_smul_left,inner_sub_left,inner_sub_right,inner_sub_right,
    one,two,left,right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    norm_sub_sq_real,norm_sub_sq_real,hd,he,hf,hg,corr,cross]
  ring

theorem p4Q2PZ37BLY_split (J C ρ U V R : ℝ) (r : R = 1-ρ^2)
    (p : U = (1+ρ)^2*(2*J-1-2*C)-R) (m : V = (1-ρ)^2*(2*J-1+2*C)-R) :
    R^2*((2*J-1)^2-4*C^2) = (R+U)*(R+V) ∧
    U+V = 4*((1+ρ^2)*J-1-2*ρ*C) ∧
    4*R^2*J = 4*R+(1-ρ)^2*U+(1+ρ)^2*V := by
  rw [p,m,r]
  constructor
  · ring
  constructor <;> ring

theorem p4Q2PZ37BLY_regression {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f : E) (J C ρ : ℝ) (hd : ‖d‖^2 = J) (he : ‖e‖^2 = J)
    (hf : ‖f‖ = 1) (one : ⟪d,f⟫_ℝ = 1) (fixed : ⟪e,f⟫_ℝ = 0)
    (cross : ⟪d,e⟫_ℝ = -C) :
    ‖d-f+ρ • e‖^2 = (1+ρ^2)*J-1-2*ρ*C := by
  have z : ⟪f,e⟫_ℝ = 0 := by rw [real_inner_comm,fixed]
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right,inner_sub_left,
    z,cross,one,hf,hd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]
  ring

theorem p4Q2PZ37BLY_bound (J ρ U V R E : ℝ) (hr : 0 < R) (lo : -1 ≤ ρ) (hi : ρ ≤ 1)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hj : 0 ≤ J)
    (energy : 4*R^2*J = 4*R+(1-ρ)^2*U+(1+ρ)^2*V)
    (total : U+V = 4*E) (small : 64*E ≤ R) :
    R*J ≤ 17/16 ∧ J*E ≤ 61/3600 := by
  have x : (1-ρ)^2 ≤ 4 := by nlinarith
  have y : (1+ρ)^2 ≤ 4 := by nlinarith
  have b : R*J ≤ 17/16 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [energy,total,small,mul_le_mul_of_nonneg_right x hu,mul_le_mul_of_nonneg_right y hv]
  exact ⟨b,by linarith only [b,mul_le_mul_of_nonneg_left small hj]⟩

theorem p4Q2PZ37BLY_cap (Δ R U V : ℝ) (hr : 0 < R) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (factor : R^2*Δ = (R+U)*(R+V)) (small : 16*(U+V) ≤ R) :
    1 ≤ Δ ∧ Δ ≤ (31/30:ℝ)^2 := by
  have h : 0 < R^2 := by positivity
  have e : R+U+(R+V) ≤ 33/16*R := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ h
    linarith only [factor,mul_nonneg hr.le hu,mul_nonneg hr.le hv,mul_nonneg hu hv]
  apply le_of_mul_le_mul_left _ h
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ R+U+(R+V)) e 2
  linarith only [factor,b,sq_nonneg (U-V),h]

theorem p4Q2PZ37BLY_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f g x y : E) (ρ m t b : ℝ) (diag : ⟪d-e,x-y⟫_ℝ = 2*m)
    (obs : ⟪f-g,x-y⟫_ℝ = 2*(m-t)) (loss : ‖x-y‖^2 = 2*b) :
    2*(t-ρ*m)^2 ≤ b*‖(1-ρ) • (d-e)-(f-g)‖^2 := by
  let w := (1-ρ) • (d-e)-(f-g)
  have z : ⟪w,x-y⟫_ℝ = 2*(t-ρ*m) := by
    dsimp [w]
    rw [inner_sub_left,real_inner_smul_left,diag,obs]
    ring
  have h := real_inner_le_norm w (x-y)
  have j := real_inner_le_norm (-w) (x-y)
  rw [inner_neg_left,norm_neg,z] at j
  rw [z] at h
  have aa : |2*(t-ρ*m)| ≤ ‖w‖*‖x-y‖ := abs_le.mpr ⟨by linarith only [j],h⟩
  have a := pow_le_pow_left₀ (abs_nonneg _) aa 2
  rw [sq_abs,mul_pow ‖w‖,loss] at a
  change 2*(t-ρ*m)^2 ≤ b*‖w‖^2
  linarith only [a]

theorem p4Q2PZ37BLY_obstruction (Δ R U V b z : ℝ)
    (hr : 0 < R) (hu : 0 ≤ U) (hv : 0 ≤ V) (hb : 0 < b)
    (factor : R^2*Δ = (R+U)*(R+V)) (dual : 2*z^2 ≤ b*V)
    (test : 31*b*R < 450*z^2) :
    (16/15:ℝ)^2 < Δ := by
  have bad : 31*R < 225*V := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ R^2 by positivity)
  linarith only [factor,mul_lt_mul_of_pos_left bad hr,mul_nonneg hu (add_nonneg hr.le hv)]

theorem p4Q2PZ37BLY_modes (a : ℝ) (ha : 0 < a) (top : a ≤ 1/2) :
    0 ≤ 1-3*a/2 ∧ ((1-a/2)+(1-3*a/2))/2 = 1-a ∧
    31*a*(1-(1-a)^2) < 450*(((1-a/2)-(1-3*a/2))/2)^2 := by
  refine ⟨by linarith,by ring,?_⟩
  linarith only [mul_pos ha ha,mul_pos (mul_pos ha ha) ha]

theorem p4Q2PZ37BLY_time (D C : ℕ → ℝ) (a k M : ℝ)
    (pos : 1 ≤ D 0) (low : 1 ≤ (D 0)^2-4*(C 0)^2)
    (high : (D 0)^2-4*(C 0)^2 ≤ (31/30:ℝ)^2)
    (step : ∀ j, D (j+1) = D j-2*(C j)^2/D j)
    (next : ∀ j, C (j+1) = (C j)^2/D j)
    (ha : 0 < a) (hk : 0 < k) (cost : a*D 0 ≤ M) (time : 40*k*M ≤ 1) :
    ∃ i : ℕ, D (i+2) ≤ 16/15 ∧ 5*k*((2:ℝ)^(i+2)*a) ≤ 1 := by
  let s := Real.sqrt ((D 0)^2-4*(C 0)^2)
  have h : s^2 = (D 0)^2-4*(C 0)^2 := Real.sq_sqrt (by linarith)
  have p : 0 ≤ s := Real.sqrt_nonneg _
  have b : 1 ≤ s := by nlinarith
  have c : s ≤ 31/30 := by nlinarith
  have d : s ≤ D 0 := by nlinarith [sq_nonneg (C 0)]
  obtain ⟨i,il,ih⟩ := p4Q2PZ37BLX_dyadic (D 0) pos
  exact ⟨i,p4Q2PZ37BLX_window D C s a k M i b c d h.symm step next ha hk cost time il ih⟩

theorem p4Q2PZ37BLY_scale (J R a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hj : 0 ≤ J) (lower : c*a ≤ R) (energy : R*J ≤ 17/16) :
    a*(2*J-1) ≤ 17/(8*c) := by
  rw [le_div_iff₀ (by positivity : 0 < 8*c)]
  linarith only [energy,mul_pos hc ha,mul_le_mul_of_nonneg_right lower hj]

theorem p4Q2PZ37BLY_cost (A C K v p P M : ℝ) (hp : 1/4 ≤ p) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (parts : v^2 ≤ C*(A+5/4*v)) (cost : K ≤ 16*A+9*(5/4*v))
    (tail : (p-1/8)^2 ≤ P*v^2) (hP : 0 ≤ P)
    (budget : 2*C+A ≤ M) (hm : 0 < M) (hd : 0 < K) :
    1 ≤ 64*P*M^2 ∧ 1/(896*M) ≤ p^2/(2*K) := by
  obtain ⟨prob,k⟩ := p4Q2PZ37BLV_probability p v A C K M P hp hc ha parts tail hP budget cost
  refine ⟨prob,?_⟩
  rw [div_le_div_iff₀ (by positivity : 0 < 896*M) (by positivity : 0 < 2*K)]
  have t : 1/16 ≤ p^2 := by nlinarith
  linarith only [k,mul_le_mul_of_nonneg_right t hm.le]

theorem p4Q2PZ37BLY_witness {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f g x y : E) (ρ m t b : ℝ)
    (fx : ⟪f,x⟫_ℝ = m) (gy : ⟪g,y⟫_ℝ = m)
    (fy : ⟪f,y⟫_ℝ = t) (gx : ⟪g,x⟫_ℝ = t)
    (dx : ⟪d,x⟫_ℝ = ⟪f,x⟫_ℝ) (ey : ⟪e,y⟫_ℝ = ⟪g,y⟫_ℝ)
    (dy : ⟪d,y⟫_ℝ = 0) (ex : ⟪e,x⟫_ℝ = 0) (loss : ‖x-y‖^2 = 2*b) :
    2*(t-ρ*m)^2 ≤ b*‖(1-ρ) • (d-e)-(f-g)‖^2 := by
  refine p4Q2PZ37BLY_dual d e f g x y ρ m t b ?_ ?_ loss
  · rw [inner_sub_left,inner_sub_right,inner_sub_right,dx,ey,dy,ex,fx,gy]
    ring
  rw [inner_sub_left,inner_sub_right,inner_sub_right,fx,gy,fy,gx]
  ring

theorem p4Q2PZ37BLY_exclude (Δ U V a : ℝ) (ha : 0 < a) (top : a ≤ 1/2)
    (hu : 0 ≤ U) (hv : 0 ≤ V)
    (factor : (1-(1-a)^2)^2*Δ = (1-(1-a)^2+U)*(1-(1-a)^2+V))
    (dual : 2*(((1-a/2)-(1-3*a/2))/2)^2 ≤ a*V) :
    (16/15:ℝ)^2 < Δ := by
  exact p4Q2PZ37BLY_obstruction Δ _ U V a _ (by nlinarith) hu hv ha factor dual
    (p4Q2PZ37BLY_modes a ha top).2.2

theorem p4Q2PZ37BLY_reflection (G H : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) (x y m δ : ℝ)
    (hg : ∀ j, Tendsto (G j) atTop (𝓝 (g j))) (hh : ∀ j, Tendsto (H j) atTop (𝓝 (h j)))
    (hx : Tendsto g atTop (𝓝 x)) (hy : Tendsto h atTop (𝓝 y))
    (hm : 0 < m) (hd : 0 < δ)
    (coerc : ∀ j n, m*G j n ≤ H j n) (lower : ∀ j n, δ ≤ G j n) :
    m*δ ≤ y ∧ 0 < y := by
  have t := p4Q2PZ37BLW_common G H g h x y m δ hg hh hx hy hm hd coerc lower
  have b : δ ≤ x := ge_of_tendsto hx (Eventually.of_forall (fun j =>
    ge_of_tendsto (hg j) (Eventually.of_forall (lower j))))
  exact ⟨(mul_le_mul_of_nonneg_left b hm.le).trans t.2.2,t.2.1⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_poisson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_fit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_odd
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_regression
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_cap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_modes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_witness
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_exclude
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLY_reflection
