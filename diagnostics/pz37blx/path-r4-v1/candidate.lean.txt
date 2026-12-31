import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonPhaseScoreBarrierV1_PZ37BLWH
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

theorem p4Q2PZ37BLX_fixed {E W F Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (A : F →ₗ[ℝ] Y) (V : F) (K : W →ₗ[ℝ] F) (ker : ∀ b, A (K b) = 0)
    (L : F →ₗ[ℝ] E) (g : E) :
    ∃ c : W, A (V-K c) = A V ∧
      (∀ b, ⟪L (V-K c)-g,L (K b)⟫_ℝ = 0) ∧
      ∀ b, ‖L (V-K b)-g‖^2 = ‖L (V-K c)-g‖^2 + ‖L (K (c-b))‖^2 := by
  obtain ⟨c,h,p⟩ := p4Q2PZ37BLS_best (L.comp K) (L V-g)
  have e (b : W) : L (V-K b)-g = L V-g-(L.comp K) b := by
    rw [map_sub,LinearMap.comp_apply]
    abel
  refine ⟨c,by rw [map_sub,ker,sub_zero],?_,?_⟩
  · intro b
    rw [e]
    exact h b
  intro b
  rw [e b,e c]
  exact p b

theorem p4Q2PZ37BLX_score {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f : E) (J C q : ℝ) (hd : ‖d‖^2 = J) (he : ‖e‖^2 = J)
    (unit : ‖f‖ = 1) (ibp : ⟪d,f⟫_ℝ = 1) (fixed : ⟪e,f⟫_ℝ = 0)
    (cross : ⟪d,e⟫_ℝ = -C) :
    (2*J-1)^2-4*C^2 = 1+4*J*‖d-f+q • e‖^2-4*(C-q*J)^2 := by
  have z : ⟪f,e⟫_ℝ = 0 := by rw [real_inner_comm,fixed]
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_right,inner_sub_left,
    z,cross,ibp,unit,hd,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]
  ring

theorem p4Q2PZ37BLX_floor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f : E) (J C : ℝ) (hd : ‖d‖^2 = J) (he : ‖e‖^2 = J)
    (unit : ‖f‖ = 1) (ibp : ⟪d,f⟫_ℝ = 1) (fixed : ⟪e,f⟫_ℝ = 0)
    (cross : ⟪d,e⟫_ℝ = -C) :
    1 ≤ J ∧ 1 ≤ (2*J-1)^2-4*C^2 := by
  have h := real_inner_le_norm d f
  rw [unit,ibp,mul_one] at h
  have hj : 1 ≤ J := by nlinarith
  have pos : 0 < J := by linarith
  refine ⟨hj,?_⟩
  rw [p4Q2PZ37BLX_score d e f J C (C/J) hd he unit ibp fixed cross,
    div_mul_cancel₀ C pos.ne',sub_self]
  nlinarith [mul_nonneg pos.le (sq_nonneg ‖d-f+(C/J) • e‖)]

theorem p4Q2PZ37BLX_trial (J C q E : ℝ)
    (score : (2*J-1)^2-4*C^2 = 1+4*J*E-4*(C-q*J)^2)
    (small : J*E ≤ 61/3600) :
    (2*J-1)^2-4*C^2 ≤ (31/30:ℝ)^2 := by
  linarith only [score,small,sq_nonneg (C-q*J)]

theorem p4Q2PZ37BLX_local (J C R S₀ T a : ℝ)
    (ha : 0 < a) (diag : 2*J = 1+R+S₀+2*T)
    (loss : 2 ≤ a*(1+R+S₀+2*T+2*C))
    (hp : 0 ≤ 2*J-1-2*C) (cap : (2*J-1)^2-4*C^2 ≤ (31/30:ℝ)^2) :
    (2-a)*(R+S₀+2*(T-C)) ≤ a*(31/30:ℝ)^2 := by
  have e : R+S₀+2*(T-C) = 2*J-1-2*C := by linarith
  rw [e]
  have k : 2-a ≤ a*((2*J-1)+2*C) := by
    have m := congrArg (fun z : ℝ => a*z) diag
    change a*(2*J) = a*(1+R+S₀+2*T) at m
    linarith only [loss,m]
  linarith only [mul_le_mul_of_nonneg_right k hp,mul_le_mul_of_nonneg_left cap ha.le]

theorem p4Q2PZ37BLX_decimate (D C x y z : ℝ) (hd : 0 < D) :
    D/2*(x^2+z^2)-2*C*x*z+(D/2*(z^2+y^2)-2*C*z*y) =
    (D-2*C^2/D)/2*(x^2+y^2)-2*(C^2/D)*x*y+D*(z-C*(x+y)/D)^2 := by
  field_simp; ring

theorem p4Q2PZ37BLX_mid (D C x y : ℝ) (hd : 0 < D) :
    ∃ z : ℝ, (D/2*(x^2+z^2)-2*C*x*z+(D/2*(z^2+y^2)-2*C*z*y) =
      (D-2*C^2/D)/2*(x^2+y^2)-2*(C^2/D)*x*y) ∧
    ∀ w : ℝ, (D-2*C^2/D)/2*(x^2+y^2)-2*(C^2/D)*x*y ≤
      D/2*(x^2+w^2)-2*C*x*w+(D/2*(w^2+y^2)-2*C*w*y) := by
  refine ⟨C*(x+y)/D,?_,?_⟩
  · rw [p4Q2PZ37BLX_decimate D C _ _ _ hd,sub_self]
    ring
  intro w
  rw [p4Q2PZ37BLX_decimate D C x y w hd]
  exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))

theorem p4Q2PZ37BLX_invariant (D C : ℝ) (hd : 0 < D) :
    (D-2*C^2/D)^2-4*(C^2/D)^2 = D^2-4*C^2 := by
  field_simp; ring

theorem p4Q2PZ37BLX_chain (D C : ℕ → ℝ) (s : ℝ) (hs : 1 ≤ s)
    (start : s ≤ D 0) (root : (D 0)^2-4*(C 0)^2 = s^2)
    (step : ∀ i, D (i+1) = D i-2*(C i)^2/D i)
    (next : ∀ i, C (i+1) = (C i)^2/D i) (i : ℕ) :
    s ≤ D i ∧ (D i)^2-4*(C i)^2 = s^2 ∧
      2*D i*(D (i+1)-s) = (D i-s)^2 := by
  have aux (j : ℕ) : s ≤ D j ∧ (D j)^2-4*(C j)^2 = s^2 := by
    induction j with
    | zero => exact ⟨start,root⟩
    | succ j ih =>
      have h : 0 < D j := by linarith [ih.1]
      rw [step,next]
      refine ⟨?_,(p4Q2PZ37BLX_invariant (D j) (C j) h).trans ih.2⟩
      rw [le_sub_comm,div_le_iff₀ h]
      linarith only [ih.2,sq_nonneg (D j-s)]
  obtain ⟨a,b⟩ := aux i
  have h : 0 < D i := by linarith
  refine ⟨a,b,?_⟩
  rw [step]
  have e := div_mul_cancel₀ (2*(C i)^2) h.ne'
  linarith only [e,b]

theorem p4Q2PZ37BLX_decay (D : ℕ → ℝ) (s : ℝ) (hs : 1 ≤ s)
    (low : ∀ i, s ≤ D i) (step : ∀ i, 2*D i*(D (i+1)-s) = (D i-s)^2)
    (i : ℕ) : (2:ℝ)^i*(D i-s) ≤ D 0-s := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : 0 < D i := by linarith [low i]
    have b : 2*(D (i+1)-s) ≤ D i-s := by
      apply le_of_mul_le_mul_right _ h
      linarith only [step i,mul_nonneg (sub_nonneg.mpr (low i)) (show 0 ≤ s by linarith)]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans ih

theorem p4Q2PZ37BLX_finish (s x y z : ℝ) (hs : 1 ≤ s) (cap : s ≤ 31/30)
    (hx : s ≤ x) (hy : s ≤ y) (near : x-s ≤ 1)
    (one : 2*x*(y-s) = (x-s)^2) (two : 2*y*(z-s) = (y-s)^2) :
    z ≤ 16/15 := by
  have a : y-s ≤ 1/4 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < x)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 1-(x-s) by linarith)]
  have b : z-s ≤ 1/32 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < y)
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1/4-(y-s) by linarith)]
  linarith

theorem p4Q2PZ37BLX_window (D C : ℕ → ℝ) (s a k M : ℝ) (i : ℕ)
    (hs : 1 ≤ s) (cap : s ≤ 31/30) (start : s ≤ D 0)
    (root : (D 0)^2-4*(C 0)^2 = s^2)
    (step : ∀ j, D (j+1) = D j-2*(C j)^2/D j)
    (next : ∀ j, C (j+1) = (C j)^2/D j)
    (ha : 0 < a) (hk : 0 < k) (cost : a*D 0 ≤ M) (time : 40*k*M ≤ 1)
    (lo : D 0 ≤ (2:ℝ)^i) (hi : (2:ℝ)^i ≤ 2*D 0) :
    D (i+2) ≤ 16/15 ∧ 5*k*((2:ℝ)^(i+2)*a) ≤ 1 := by
  have h := p4Q2PZ37BLX_chain D C s hs start root step next
  have d := p4Q2PZ37BLX_decay D s hs (fun j => (h j).1) (fun j => (h j).2.2) i
  have near : D i-s ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^i)
    linarith
  refine ⟨p4Q2PZ37BLX_finish s (D i) (D (i+1)) (D (i+2)) hs cap (h i).1
    (h (i+1)).1 near (h i).2.2 (h (i+1)).2.2,?_⟩
  rw [pow_add]
  linarith only [time,mul_le_mul_of_nonneg_left cost hk.le,
    mul_le_mul_of_nonneg_right hi (mul_nonneg hk.le ha.le)]

theorem p4Q2PZ37BLX_dyadic (x : ℝ) (hx : 1 ≤ x) :
    ∃ i : ℕ, x ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 2*x := by
  have ex : ∃ i : ℕ, x ≤ (2:ℝ)^i := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)
    exact ⟨i,hi.le⟩
  let n := Nat.find ex
  refine ⟨n,Nat.find_spec ex,?_⟩
  cases hn : n with
  | zero => simp only [pow_zero]; linarith
  | succ j =>
    have h : j < Nat.find ex := by change j < n; omega
    have b := lt_of_not_ge (Nat.find_min ex h)
    rw [pow_succ]
    linarith

theorem p4Q2PZ37BLX_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u f b : E) (unit : ‖f‖ = 1) (hu : ‖u‖ ≤ 1) (overlap : 1/2 ≤ ⟪u,f⟫_ℝ)
    (orth : ⟪f,b⟫_ℝ = 0) (Q : ℝ) (project : 1+‖b‖^2 ≤ Q) (cap : Q ≤ 16/15)
    (p A C v K P M : ℝ) (ibp : ⟪u,((15/16:ℝ) • (f+b))⟫_ℝ ≤ p)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (parts : v^2 ≤ C*(A+5/4*v))
    (cost : K ≤ 16*A+9*(5/4*v)) (tail : (p-1/8)^2 ≤ P*v^2) (hP : 0 ≤ P)
    (budget : 2*C+A ≤ M) :
    1/4 ≤ p ∧ 1 ≤ 64*P*M^2 ∧ K ≤ 28*M := by
  have t := p4Q2PZ37BLT_same u f b unit hu overlap orth (by linarith) p A C v K ibp ha hc parts cost
  exact ⟨t.2.1,p4Q2PZ37BLV_probability p v A C K M P t.2.1 hc ha parts tail hP budget cost⟩

theorem p4Q2PZ37BLX_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (pos : ∀ y, 0 ≤ ⟪y,B y⟫_ℝ)
    (symm : ∀ y z, ⟪y,B z⟫_ℝ = ⟪z,B y⟫_ℝ)
    (u s : E) (x : ℕ → E) (eqn : x 0 = u+B u) (unit : ‖x 0‖ = 1)
    (short : ⟪x 0,B (x 0)⟫_ℝ ≤ 1) (hx : ∀ j, ‖x j‖ ≤ 1)
    (n : ℕ) (P : E →ₗ[ℝ] E) (proj : ∀ y, ‖P y‖ ≤ ‖y‖)
    (zero : P s = 0) (tower : ‖x n‖ ≤ ‖P (x 0)‖)
    (b : E) (orth : ⟪x 0,b⟫_ℝ = 0) (defS : s = (15/16:ℝ) • (x 0+b))
    (Q : ℝ) (project : 1+‖b‖^2 ≤ Q) (cap : Q ≤ 16/15)
    (q a L k : ℝ) (step : ∀ j, B (a • x j) = x j-x (j+1))
    (hk : 0 < k) (budget : 5*k*((n:ℝ)*a) ≤ 1)
    (hq : 0 ≤ q) (ha : 0 < a) (low : L ≤ q*a) (high : 16*(q*a) ≤ k) :
    ‖P (x 0)‖ ≤ 1/4 ∧
    k*L/8 ≤ q*(a*⟪u,B u⟫_ℝ)-2*q^2*(a^2*‖B u‖^2) := by
  have small : 15*‖b‖^2 ≤ 1 := by linarith
  have gain : 15/16 ≤ 2*⟪x 0,s⟫_ℝ-‖s‖^2 := by
    rw [defS,real_inner_smul_right,inner_add_right,orth,real_inner_self_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 15/16),mul_pow,
      norm_add_sq_real,orth,unit]
    linarith
  exact p4Q2PZ37BLS_common B pos symm u s x eqn unit short hx n P proj zero tower gain
    q a L k step hk budget hq ha low high


theorem p4Q2PZ37BLX_glue {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d e f : E) (J : ℝ) (hd : ‖d‖^2 = J) (he : ‖e‖^2 = J)
    (unit : ‖f‖ = 1) (left : ⟪d,f⟫_ℝ = 1) (right : ⟪e,f⟫_ℝ = 1)
    (markov : ⟪d-f,e-f⟫_ℝ = 0) :
    ‖d+e-f‖^2 = 2*J-1 := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_comm e f,left,right,unit] at markov
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_left,hd,he,left,right,unit]
  linarith

theorem p4Q2PZ37BLX_telescope {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z u v : E) (D C x y : ℝ) (hz : ‖z‖^2 = D) (hu : ‖u‖^2 = D)
    (loc : ⟪z,u⟫_ℝ = -C) (far : ⟪z,v⟫_ℝ = 0) :
    ‖x • z+(y • u+v)‖^2 = D*x^2-2*C*x*y+‖y • u+v‖^2 ∧
    ‖y • u‖^2 = D*y^2 := by
  constructor
  · rw [norm_add_sq_real,real_inner_smul_left,inner_add_right,real_inner_smul_right,
      loc,far,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hz]
    ring
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hu,mul_comm]

theorem p4Q2PZ37BLX_blocked (D C s : ℝ) (hs : 0 ≤ s) (hd : s ≤ D)
    (inv : D^2-4*C^2 = s^2) (bad : (16/15:ℝ)^2 < D^2-4*C^2) :
    16/15 < D := by
  have t : 16/15 < s := by nlinarith
  exact t.trans_le hd

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_score
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_decimate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_mid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_finish
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_dyadic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_glue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_telescope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLX_blocked
