import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonEarlyVelocityV1_PZ37BMN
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

theorem p4Q2PZ37BMO_six (β κ z v u : ℝ) (hk : 0 ≤ κ) (six : κ ≤ 6*β)
    (trans : 1 ≤ (4+κ)*z) (axial : 3*z ≤ (3+2*κ)*v)
    (hu : 0 ≤ u) (cap : u ≤ 1) :
    3 ≤ (4+6*β)*(3+12*β)*(u*v+(1-u)*z) := by
  obtain ⟨a,b⟩ := p4Q2PZ37BMG_axis κ z v hk trans axial
  have d : 0 < (4+κ)*(3+2*κ) := by positivity
  have h : 3/((4+κ)*(3+2*κ)) ≤ u*v+(1-u)*z := by
    linarith only [mul_le_mul_of_nonneg_left a hu,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr cap)]
  have k : (4+κ)*(3+2*κ) ≤ (4+6*β)*(3+12*β) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have j := (div_le_iff₀ d).mp h
  have e := le_trans (show 0 ≤ 3/((4+κ)*(3+2*κ)) by positivity) h
  linarith only [j,mul_le_mul_of_nonneg_right k e]

theorem p4Q2PZ37BMO_support {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (g w : E) (a D N L : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ D)
    (var : 3*N ≤ D*(‖g‖^2-‖w‖^2))
    (low : ‖g‖^2-⟪g,w⟫_ℝ ≤ a*‖g‖^2) (cap : ‖g‖^2 ≤ L) :
    3*N ≤ 2*a*D*L := by
  have t := sq_nonneg ‖g-w‖
  rw [norm_sub_sq_real] at t
  have h : ‖g‖^2-‖w‖^2 ≤ 2*a*L := by
    linarith only [t,low,mul_le_mul_of_nonneg_left cap ha]
  linarith only [var,mul_le_mul_of_nonneg_left h hd]

theorem p4Q2PZ37BMO_detect {X : Type} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ) (δ θ : ℝ) (order : δ < θ)
    (hit : 0 < ∫ z, (x z-δ)*(θ-x z) ∂μ) :
    ∃ z, δ < x z ∧ x z < θ := by
  by_contra h
  have u : (∫ z, (x z-δ)*(θ-x z) ∂μ) ≤ 0 := by
    apply integral_nonpos
    intro z
    by_cases p : δ < x z
    · have j : θ ≤ x z := le_of_not_gt (fun t => h ⟨z,p,t⟩)
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact (not_lt_of_ge u) hit

theorem p4Q2PZ37BMO_decay (a x y : ℝ) (n : ℕ) (hx : 0 ≤ x) (xy : x ≤ y)
    (hy : a*y ≤ 2) (ha : 0 ≤ a) (time : 2 ≤ ((n:ℝ)+1)*a) :
    (1+y)*(1-a*y/2)^(n+1) ≤ (1+x)*(1-a*x/2)^(n+1) := by
  have v : 0 ≤ 1-a*y/2 := by linarith
  have u : 0 ≤ 1-a*x/2 := by nlinarith
  have h := p4Q2PZ37BMI_tangent (1-a*x/2) (1-a*y/2) u v n
  have j : 1-a*y/2 ≤ (1+x)*(((n:ℝ)+1)*a/2) := by
    have t : 0 ≤ a*y := mul_nonneg ha (hx.trans xy)
    nlinarith only [t,time,hx,mul_le_mul_of_nonneg_left time hx]
  have k := mul_le_mul_of_nonneg_right j
    (mul_nonneg (sub_nonneg.mpr xy) (pow_nonneg v n))
  rw [pow_succ (1-a*y/2) n] at h ⊢
  linarith only [k,mul_le_mul_of_nonneg_left h (show 0 ≤ 1+x by linarith)]

theorem p4Q2PZ37BMO_weight (x δ θ u v : ℝ) (ord : δ ≤ θ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (left : x ≤ θ → v ≤ u) (right : θ ≤ x → u ≤ v) :
    v^2*((x-δ)*(θ-x)) ≤ (θ-δ)*(u^2*(θ-x)) := by
  have h : 0 ≤ (u^2-v^2)*(θ-x) := by
    rcases le_total x θ with e | e
    · exact mul_nonneg (by nlinarith [left e]) (sub_nonneg.mpr e)
    · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith [right e]) (sub_nonpos.mpr e)
  linarith only [mul_nonneg (sub_nonneg.mpr ord) h,sq_nonneg (v*(θ-x))]

theorem p4Q2PZ37BMO_band {X : Type} [MeasurableSpace X] (μ : Measure X)
    (x : X → ℝ) (a δ θ : ℝ) (n : ℕ)
    (ha : 0 ≤ a) (time : 2 ≤ ((n:ℝ)+1)*a)
    (ht : 0 < θ) (ord : δ < θ) (edge : a*θ < 2)
    (hx : ∀ z, 0 ≤ x z) (cap : ∀ z, a*x z ≤ 2)
    (ib : Integrable (fun z => (x z-δ)*(θ-x z)) μ)
    (iw : Integrable (fun z => ((1+x z)*(1-a*x z/2)^(n+1))^2*(θ-x z)) μ) :
    ((1+θ)*(1-a*θ/2)^(n+1))^2*(∫ z, (x z-δ)*(θ-x z) ∂μ) ≤
      (θ-δ)*(∫ z, ((1+x z)*(1-a*x z/2)^(n+1))^2*(θ-x z) ∂μ) := by
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono (ib.const_mul _) (iw.const_mul _)
  intro z
  have v : 0 ≤ 1-a*θ/2 := by linarith
  have u : 0 ≤ 1-a*x z/2 := by linarith [cap z]
  have h := hx z
  exact p4Q2PZ37BMO_weight (x z) δ θ _ _ ord.le (by positivity) (by positivity)
    (fun e => p4Q2PZ37BMO_decay a (x z) θ n h e edge.le ha time)
    (fun e => p4Q2PZ37BMO_decay a θ (x z) n ht.le e (cap z) ha time)

theorem p4Q2PZ37BMO_low {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (g : E) (δ θ v b : ℝ)
    (ord : δ < θ) (upper : θ ≤ 1) (hv : 0 < v) (hit : 0 < b)
    (sym : ∀ x y, ⟪x,B y⟫_ℝ = ⟪B x,y⟫_ℝ)
    (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ)
    (band : v^2*b ≤ (θ-δ)*(θ*‖g+B g‖^2-⟪g+B g,B (g+B g)⟫_ℝ)) :
    0 < ‖g+B g‖ ∧ ‖g+B g‖^2 ≤ 2*⟪g,g+B g⟫_ℝ ∧
      ⟪g+B g,B (g+B g)⟫_ℝ < θ*‖g+B g‖^2 := by
  have h : 0 < θ*‖g+B g‖^2-⟪g+B g,B (g+B g)⟫_ℝ :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) band) (by linarith)
  have mass : 0 < ‖g‖ := by
    by_contra! e
    have z := norm_eq_zero.mp (le_antisymm e (norm_nonneg _))
    subst g
    simp at h
  have j : ⟪g+B g,B (g+B g)⟫_ℝ ≤ ‖g+B g‖^2 := by
    linarith only [h,mul_le_mul_of_nonneg_right upper (sq_nonneg ‖g+B g‖)]
  have t := p4Q2PZ37BML_same B g sym pos ((p4Q2PZ37BMJ_reverse B g sym).mp j) mass
  exact ⟨t.1,t.2.1,by linarith⟩

theorem p4Q2PZ37BMO_clock (a θ k R : ℝ) (n : ℕ) (hk : 0 < k)
    (clock : 5*k*((n:ℝ)*a) ≤ 1) (drift : 1-(n:ℝ)*a*θ ≤ R)
    (cap : 31*R^2 ≤ 1) (ht : 0 ≤ θ) :
    4*k < θ := by
  have u : R < 1/5 := by nlinarith
  have h : 4/5 < (n:ℝ)*a*θ := by linarith
  linarith only [mul_lt_mul_of_pos_left h hk,mul_le_mul_of_nonneg_right clock ht]

theorem p4Q2PZ37BMO_fee {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (e Y : E) (z G : H) (c b a m t L : ℝ)
    (response : c = ⟪z,G⟫_ℝ-⟪e,Y⟫_ℝ)
    (variance : ‖Y‖^2 ≤ 1-c^2) (price : 30*(‖e‖^2+‖z‖^2) ≤ 1)
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hb : 0 ≤ b) (avg : b ≤ c)
    (grad : m*‖G‖^2 ≤ t*L) :
    a*m*(31*b^2-1) ≤ a*t*L := by
  have h := p4Q2PZ37BMN_test e Y z G c b response variance price
  have u : 31*b^2-1 ≤ ‖G‖^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left u hm).trans grad) ha]

theorem p4Q2PZ37BMO_constant (b : ℝ) (hb : 3441693/10000000 ≤ b) :
    213762/100000 < 4/5*(31*b^2-1) := by
  nlinarith

theorem p4Q2PZ37BMO_gradient {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u s : E) (L S : ℝ) (hu : ‖u‖ ≤ L) (hs : ‖s‖ ≤ S) :
    |⟪u,s⟫_ℝ| ≤ L*S := by
  exact (abs_real_inner_le_norm u s).trans
    (mul_le_mul hu hs (norm_nonneg _) ((norm_nonneg _).trans hu))

theorem p4Q2PZ37BMO_hessian {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u s v : E) (L S V : ℝ) (hu : ‖u‖ ≤ L) (hs : ‖s‖ ≤ S) (hv : ‖v‖ ≤ V) :
    |⟪u,s+v⟫_ℝ| ≤ L*(S+V) := by
  exact p4Q2PZ37BMO_gradient u (s+v) L (S+V) hu
    ((norm_add_le s v).trans (add_le_add hs hv))

theorem p4Q2PZ37BMO_contract {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r s : E) (q : ℝ) (proj : ⟪r,s⟫_ℝ = ‖s‖^2)
    (minor : (1-q)*‖r‖^2 ≤ ‖r-s‖^2) :
    ‖s‖^2 ≤ q*‖r‖^2 := by
  rw [norm_sub_sq_real,proj] at minor
  linarith

theorem p4Q2PZ37BMO_power (I : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (n : ℕ)
    (step : ∀ i < n, I (i+1) ≤ q*I i) : I n ≤ q^n*I 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (ih (fun i hi => step i (by omega))) hq
    rw [pow_succ]
    linarith only [h,step n (by omega)]

theorem p4Q2PZ37BMO_bridge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s u v : E) (m W : ℝ) (hm : 0 < m) (proj : ⟪s,u⟫_ℝ = ‖u‖^2)
    (poisson : W = ⟪s-u,v⟫_ℝ) (gap : m*‖v‖^2 ≤ W) :
    m*W ≤ ‖s‖^2-‖u‖^2 := by
  have h := sq_nonneg ‖s-u-m • v‖
  rw [norm_sub_sq_real,real_inner_smul_right,← poisson,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,norm_sub_sq_real,proj] at h
  linarith only [h,mul_le_mul_of_nonneg_left gap hm.le]

theorem p4Q2PZ37BMO_resolve (I P S m W t : ℝ)
    (hi : 60*I ≤ 1) (hn : 0 ≤ I) (hm : 0 < m) (ht : 0 < t)
    (bridge : m*W ≤ S-I) (budget : 60*S ≤ m*t)
    (trial : P ≤ I+W/t) : 30*P ≤ 1 := by
  have a : W/t ≤ 1/60 := by
    rw [div_le_iff₀ ht]
    apply le_of_mul_le_mul_left _ hm
    linarith
  linarith

theorem p4Q2PZ37BMO_dual (P Q D E R Z A h p U K : ℝ)
    (split : P = A+D) (left : -R ≤ D)
    (gain : Q ≤ P-4/1575*Z+E)
    (cost : P+E ≤ 1/30+4/1575*Z)
    (reverse : P-Q ≤ U)
    (signed : p+2*(h-A)+2*(U+R) ≤ K) :
    30*Q ≤ 1 ∧ p-2*(Q-h) ≤ K := by
  constructor <;> linarith

theorem p4Q2PZ37BMO_curvature (F U p h A C : ℝ)
    (boch : F = 1-2*U+p+2*h) (weighted : p+2*(h-A) ≤ C)
    (cap : 30*A ≤ 1) : F+2*U ≤ 16/15+C := by
  linarith

theorem p4Q2PZ37BMO_cost (F U p h P K A v T H L R d : ℝ)
    (boch : F = 1-2*U+p+2*h) (budget : 30*P ≤ 1)
    (signed : p-2*(P-h) ≤ K) (hu : 0 ≤ U) (hd : 0 < d)
    (hl : 0 ≤ L) (hr : 0 ≤ R)
    (acc : d*A ≤ H*R^2+L*(R*Real.sqrt F)) (vel : d*v ≤ L*R)
    (cost : T ≤ 16*A+9*(5/4*v)) :
    30*P ≤ 1 ∧ T ≤ (16*(H*R^2+L*(R*Real.sqrt (16/15+K)))+45/4*L*R)/d := by
  exact ⟨budget,p4Q2PZ37BMK_cost F U p h P (P-h) K A v T H L R d
    boch (by ring) budget signed hu hd hl hr acc vel cost⟩

theorem p4Q2PZ37BMO_uniform (F U T A v H L d R C J : ℝ)
    (hu : 0 ≤ U) (hf : F+2*U ≤ J^2) (hj : 0 ≤ J)
    (hd : 0 < d) (hr : 0 ≤ R) (hl : 0 ≤ L) (hh : 0 ≤ H)
    (bound : H*R^2+L*R ≤ C*d)
    (acc : d*A ≤ H*R^2+L*(R*Real.sqrt F)) (vel : d*v ≤ L*R)
    (cost : T ≤ 16*A+9*(5/4*v)) :
    T ≤ C*(16*(1+J)+45/4) := by
  have z : Real.sqrt F ≤ J := by
    have w := Real.sqrt_le_sqrt (show F ≤ J^2 by linarith)
    rwa [Real.sqrt_sq hj] at w
  have x : L*R ≤ C*d := by linarith [mul_nonneg hh (sq_nonneg R)]
  have y := mul_le_mul_of_nonneg_left z (mul_nonneg hl hr)
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_left cost hd.le,acc,vel,bound,x,y,
    mul_le_mul_of_nonneg_right x hj,mul_nonneg hl hr]

theorem p4Q2PZ37BMO_common {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → ℕ → E) (y : ℕ → E) (G A : ℕ → ℝ) (g a m r c : ℝ)
    (hg : Tendsto G atTop (𝓝 g)) (ha : Tendsto A atTop (𝓝 a))
    (diag : ∀ n, ∀ i < 4, m ≤ ‖x n i‖^2)
    (close : ∀ n, ∀ i < 4, ‖x n i-y n‖^2 ≤ r)
    (sum : ∀ n, G n = ‖∑ i ∈ Finset.range 4, x n i‖^2)
    (margin : 24*r < 16*m) (hc : 0 < c) (coerc : ∀ n, c*G n ≤ A n) :
    0 < g ∧ 0 < a ∧ c*g ≤ a := by
  apply p4Q2PZ37BMM_limit G A g a m (4*r) c hg ha (by linarith) hc _ coerc
  intro n
  rw [sum n]
  linarith only [p4Q2PZ37BMN_orbit (x n) (y n) m r (diag n) (close n)]

theorem p4Q2PZ37BMO_joint (I : ℕ → ℝ) (n : ℕ)
    (q P m W t F U T A v H L d R C J p h B : ℝ)
    (hq : 0 ≤ q) (step : ∀ i < n, I (i+1) ≤ q*I i)
    (mix : 60*(q^n*I 0) ≤ 1) (hn : 0 ≤ I n)
    (hm : 0 < m) (ht : 0 < t) (bridge : m*W ≤ I 0-I n)
    (budget : 60*I 0 ≤ m*t) (trial : P ≤ I n+W/t)
    (boch : F = 1-2*U+p+2*h) (action : 30*B ≤ 1)
    (weighted : p+2*(h-B)+16/15 ≤ J^2)
    (hu : 0 ≤ U) (hj : 0 ≤ J)
    (hd : 0 < d) (hr : 0 ≤ R) (hl : 0 ≤ L) (hh : 0 ≤ H)
    (bound : H*R^2+L*R ≤ C*d)
    (acc : d*A ≤ H*R^2+L*(R*Real.sqrt F)) (vel : d*v ≤ L*R)
    (cost : T ≤ 16*A+9*(5/4*v)) :
    60*I n ≤ 1 ∧ 30*P ≤ 1 ∧ T ≤ C*(16*(1+J)+45/4) := by
  have hi : 60*I n ≤ 1 := by linarith only [mix,p4Q2PZ37BMO_power I q hq n step]
  have hf := p4Q2PZ37BMO_curvature F U p h B (J^2-16/15) boch (by linarith) action
  exact ⟨hi,p4Q2PZ37BMO_resolve (I n) P (I 0) m W t hi hn hm ht bridge budget trial,
    p4Q2PZ37BMO_uniform F U T A v H L d R C J hu (by linarith) hj hd hr hl hh
      bound acc vel cost⟩

theorem p4Q2PZ37BMO_score (a c S Y : ℝ) (ha : 0 < a) (small : a < 1)
    (corr : 1-a ≤ c) (hs : 0 ≤ S) (var : Y ≤ 1-c^2) (test : c^2 ≤ S*Y) :
    (1-a)^2/(2*a-a^2) ≤ S := by
  rw [div_le_iff₀ (show 0 < 2*a-a^2 by nlinarith)]
  have h : (1-a)^2 ≤ c^2 := by nlinarith
  have u : Y ≤ 2*a-a^2 := by linarith
  exact h.trans (test.trans (mul_le_mul_of_nonneg_left u hs))

theorem p4Q2PZ37BMO_obstacle (a β F U S p h : ℝ)
    (lower : (1-a)^2/(2*a-a^2) ≤ S) (space : -16*β*U ≤ p)
    (temporal : S-β*U ≤ h) (boch : F = 1-2*U+p+2*h) :
    1+2*((1-a)^2/(2*a-a^2)) ≤ F+(2+18*β)*U := by
  linarith only [lower,space,temporal,boch]

theorem p4Q2PZ37BMO_scaled (F U T A v H L d R C J p h B P I S m W t : ℝ)
    (boch : F = 1-2*U+p+2*h) (action : 30*B ≤ 1)
    (weighted : p+2*(h-B)-2*U+16/15 ≤ J^2)
    (hj : 0 ≤ J) (hd : 0 < d) (hr : 0 ≤ R) (hl : 0 ≤ L) (hh : 0 ≤ H)
    (bound : H*R^2+L*R ≤ C*d)
    (acc : d*A ≤ H*R^2+L*(R*Real.sqrt F)) (vel : d*v ≤ L*R)
    (cost : T ≤ 16*A+9*(5/4*v))
    (hi : 60*I ≤ 1) (hn : 0 ≤ I) (hm : 0 < m) (ht : 0 < t)
    (bridge : m*W ≤ S-I) (budget : 60*S ≤ m*t) (trial : P ≤ I+W/t) :
    60*I ≤ 1 ∧ 30*P ≤ 1 ∧ T ≤ C*(16*(1+J)+45/4) := by
  have hf : F+2*0 ≤ J^2 := by linarith
  exact ⟨hi,p4Q2PZ37BMO_resolve I P S m W t hi hn hm ht bridge budget trial,
    p4Q2PZ37BMO_uniform F 0 T A v H L d R C J le_rfl hf hj hd hr hl hh
    bound acc vel cost⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_low
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_clock
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_fee
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_constant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_gradient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_hessian
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_bridge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_resolve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_curvature
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_common
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_score
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_obstacle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BMO_scaled
