import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonPeriodicBandV1_PZ37BNH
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

theorem p4Q2PZ37BNI_color {V : Type} (S : Finset V) (N : V → Finset V)
    (small : ∀ x, (N x).card ≤ 12) (symm : ∀ x y, y ∈ N x → x ∈ N y)
    (simple : ∀ x, x ∉ N x) :
    ∃ c : V → Fin 13, ∀ x ∈ S, ∀ y ∈ S, y ∈ N x → c x ≠ c y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨c,hc⟩ := ih
    have miss : ∃ a : Fin 13, a ∉ (N x).image c := by
      by_contra! hall
      have sub : (Finset.univ : Finset (Fin 13)) ⊆ (N x).image c := fun i _ => hall i
      have m := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (small x))
      norm_num at m
    obtain ⟨a,ha⟩ := miss
    refine ⟨fun y => if y = x then a else c y, ?_⟩
    intro u hu v hv edge
    rcases Finset.mem_insert.mp hu with he|hu
    · subst u
      have ne : v ≠ x := by intro e; subst v; exact simple x edge
      simp only [if_neg ne]
      exact fun e => ha (Finset.mem_image.mpr ⟨v,edge,e.symm⟩)
    · have ne : u ≠ x := by intro e; subst u; exact hx hu
      rcases Finset.mem_insert.mp hv with he|hv
      · subst v
        simp only [if_neg ne]
        exact fun e => ha (Finset.mem_image.mpr ⟨u,symm u x edge,e⟩)
      · have nv : v ≠ x := by intro e; subst v; exact hx hv
        simp only [if_neg ne,if_neg nv]
        exact hc u hu v hv edge

theorem p4Q2PZ37BNI_block (X Y a s H : ℝ) (pa : 0 < a)
    (small : 2048*s ≤ a) (unit : a ≤ 1)
    (raw : H ≤ (1+s^2)*(X^2+Y^2)+2*s*X*Y+s*Y^2) :
    H ≤ (1+1025*s^2/a)*(X^2+(1+a/512)*Y^2) := by
  have q := sq_nonneg (1024*s*X-a*Y)
  have p := mul_le_mul_of_nonneg_right unit (sq_nonneg (s*X))
  have t := mul_le_mul_of_nonneg_right unit (sq_nonneg (s*Y))
  have u := mul_le_mul_of_nonneg_right small (mul_nonneg pa.le (sq_nonneg Y))
  have v := mul_nonneg pa.le (sq_nonneg (s*Y))
  rw [show 1+1025*s^2/a = (a+1025*s^2)/a by rw [add_div,div_self pa.ne'],div_mul_eq_mul_div,le_div_iff₀ pa]
  linarith [mul_le_mul_of_nonneg_left raw pa.le,sq_nonneg (s*Y),
    mul_nonneg (sq_nonneg a) (sq_nonneg Y)]

theorem p4Q2PZ37BNI_tensor {ι : Type} (S : Finset ι) (v w : ι → ℝ)
    (c : ℝ) (loc : ∀ i ∈ S, 0 ≤ v i ∧ v i ≤ Real.exp c * w i) :
    ∏ i ∈ S, v i ≤ Real.exp ((S.card:ℝ)*c) * ∏ i ∈ S, w i := by
  calc
    _ ≤ ∏ i ∈ S, Real.exp c*w i :=
      Finset.prod_le_prod (fun i hi => (loc i hi).1) (fun i hi => (loc i hi).2)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Real.exp_nat_mul]

theorem p4Q2PZ37BNI_volume (N a η : ℝ) (pa : 0 < a)
    (budget : 26624^2*N*η^2 ≤ a^2) :
    N*(1025*(13*η)^2/a) ≤ a/2048 := by
  rw [← mul_div_assoc,div_le_iff₀ pa]
  linarith [sq_nonneg a]

theorem p4Q2PZ37BNI_vacuum (A B a q : ℝ) (pa : 0 < a) (pq : 0 ≤ q)
    (top : A ≤ 1+a/1024) (gap : 7*a/16 ≤ A-B)
    (trial : 1 ≤ A*(1-q)+B*q) : q ≤ 1/448 := by
  apply le_of_mul_le_mul_left _ pa
  linarith [mul_le_mul_of_nonneg_right gap pq]

theorem p4Q2PZ37BNI_overlap (q d p : ℝ) (bound : q ≤ 1/448)
    (ground : d^2 ≤ 2*q) (face : p^2 ≤ q) : d < 1/14 ∧ p < 1/20 := by
  constructor <;> nlinarith

theorem p4Q2PZ37BNI_ratio {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (adj : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ)
    (x : E) (r : ℝ) (step : r*‖x‖ ≤ ‖T x‖) :
    r*‖T x‖ ≤ ‖T (T x)‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have cs := (le_abs_self _).trans (abs_real_inner_le_norm x (T (T x)))
  rw [← adj,real_inner_self_eq_norm_sq] at cs
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  linarith [mul_le_mul_of_nonneg_right step (norm_nonneg (T x))]

theorem p4Q2PZ37BNI_iterate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (adj : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ)
    (f : E) (r : ℝ) (pr : 0 ≤ r) (unit : ‖f‖ = 1)
    (ray : r ≤ ⟪f,T f⟫_ℝ) (n : ℕ) :
    r^n ≤ ‖T^[n] f‖ ∧ r*‖T^[n] f‖ ≤ ‖T (T^[n] f)‖ := by
  induction n with
  | zero =>
    have h := ray.trans ((le_abs_self _).trans (abs_real_inner_le_norm f (T f)))
    rw [unit,one_mul] at h
    change r^0 ≤ ‖f‖ ∧ r*‖f‖ ≤ ‖T f‖
    rw [unit,pow_zero,mul_one]
    exact ⟨le_rfl,h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 pr).trans ih.2,
      p4Q2PZ37BNI_ratio T adj _ r ih.2⟩

theorem p4Q2PZ37BNI_linear (r : ℝ) (pr : 0 ≤ r) (n : ℕ) :
    1-(n:ℝ)*(1-r) ≤ r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [mul_le_mul_of_nonneg_right ih pr,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1-r))]

theorem p4Q2PZ37BNI_clock (r : ℝ) (L : ℕ) (large : 47 ≤ L)
    (rate : (L:ℝ)*(1-r) ≤ 501/1000) : (1:ℝ)/8+1/20+1/7 < r^(2*L) := by
  have l : (47:ℝ) ≤ L := by exact_mod_cast large
  have pr : 0 ≤ r := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (L:ℝ) by linarith) h.le]
  let q := L/4
  let s := L%4
  have eq : L = 4*q+s := by dsimp [q,s]; omega
  have tail : (s:ℝ) ≤ 3 := by exact_mod_cast (show s ≤ 3 by dsimp [s]; omega)
  have part : 4*(q:ℝ) ≤ L := by exact_mod_cast (show 4*q ≤ L by omega)
  have hq : (874:ℝ)/1000 ≤ r^q := by
    have h := p4Q2PZ37BNI_linear r pr q
    by_cases t : 0 ≤ 1-r
    · linarith [mul_le_mul_of_nonneg_right part t]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) q) (le_of_not_ge t)]
  have hs : (935:ℝ)/1000 ≤ r^(2*s) := by
    have h := p4Q2PZ37BNI_linear r pr (2*s)
    push_cast at h
    by_cases t : 0 ≤ 1-r
    · linarith [mul_le_mul_of_nonneg_right tail t,mul_le_mul_of_nonneg_right l t]
    · linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) s) (le_of_not_ge t)]
  rw [show 2*L = q*8+2*s by omega,pow_add,pow_mul]
  exact lt_of_lt_of_le (by norm_num)
    (mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 874/1000) hq 8)
      hs (by norm_num) (by positivity))

theorem p4Q2PZ37BNI_loss {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U P : E →ₗ[ℝ] E) (f h : E) (short : ∀ x, ‖U x‖ ≤ ‖x‖)
    (orth : ∀ x, ‖x-P x‖ ≤ ‖x‖) (vac : U (P f) = P f) :
    ‖U f‖ ≤ ‖U (h-P h)‖+‖P f‖+‖f-h‖ := by
  have e : U f = (U (h-P h)+P f)+U ((f-h)-P (f-h)) := by
    simp only [map_sub,vac]
    abel
  calc
    _ = _ := congrArg norm e
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
      ((short _).trans (orth (f-h))))

theorem p4Q2PZ37BNI_survival {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T P : E →ₗ[ℝ] E) (f h : E) (L : ℕ) (large : 47 ≤ L)
    (adj : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ)
    (unit : ‖f‖ = 1) (r : ℝ) (pr : 0 ≤ r)
    (ray : r ≤ ⟪f,T f⟫_ℝ) (rate : (L:ℝ)*(1-r) ≤ 501/1000)
    (U : E →ₗ[ℝ] E) (half : ∀ x, U x = T^[2*L] x)
    (short : ∀ x, ‖U x‖ ≤ ‖x‖) (orth : ∀ x, ‖x-P x‖ ≤ ‖x‖)
    (vac : U (P f) = P f) (projection : ‖P f‖ ≤ 1/20)
    (density : ‖f-h‖ ≤ 1/7) : 1/64 < ‖U (h-P h)‖^2 := by
  have a := (p4Q2PZ37BNI_clock r L large rate).trans_le
    (p4Q2PZ37BNI_iterate T adj f r pr unit ray (2*L)).1
  rw [← half f] at a
  have b : 1/8 < ‖U (h-P h)‖ := by
    linarith [p4Q2PZ37BNI_loss U P f h short orth vac]
  nlinarith

theorem p4Q2PZ37BNI_direction (r a b G : ℝ) (pa : 0 < a) (gp : 0 ≤ G)
    (band : r ≤ 1-7*a/16) (test : (1-r)^2 ≤ b*G) (fee : b ≤ a^2/4) :
    49/64 ≤ G := by
  apply le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
  linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 7*a/16)
    (show 7*a/16 ≤ 1-r by linarith) 2,mul_le_mul_of_nonneg_right fee gp]

theorem p4Q2PZ37BNI_loop (m a : ℝ) (L n : ℕ)
    (hm : 0 ≤ m) (drop : a/16 ≤ 1-m)
    (time : (n:ℝ)*a = 4) : (m^L)^n ≤ Real.exp (-(L:ℝ)/4) := by
  rw [← pow_mul]
  have p := pow_le_pow_left₀ hm (show m ≤ Real.exp (-a/16) by
    linarith [Real.add_one_le_exp (-a/16)]) (L*n)
  rw [← Real.exp_nat_mul] at p
  push_cast at p
  have t : (L:ℝ)*n*(-a/16) = -(L:ℝ)/4 := by
    have q : (L:ℝ)*((n:ℝ)*a) = (L:ℝ)*4 := congrArg (fun x : ℝ => (L:ℝ)*x) time
    linarith
  rwa [t] at p

theorem p4Q2PZ37BNI_band (A B C x y l u : ℝ)
    (xp : 0 < x) (yp : 0 < y) (ap : 0 < A) (bp : 0 < B)
    (ground : x^2 ≤ B) (upper : B ≤ x*A)
    (pair : 2*x*y ≤ A^2-B) (moment : B^2-C ≤ x*y*(A^2-B))
    (lo : l*((A^2-B)*B) ≤ B^2-C) (hi : (A^2-B)*A^2 ≤ 2*u*B^2) :
    l ≤ y/x ∧ y/x ≤ u := by
  have h := p4Q2PZ37BNH_period x y A B C xp yp ap bp ground upper pair moment
  have p : 0 < A^2-B := lt_of_lt_of_le (by positivity) pair
  refine ⟨le_trans ((le_div_iff₀ (mul_pos p bp)).mpr lo) h.1,h.2.trans ?_⟩
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < B^2)]
  linarith

theorem p4Q2PZ37BNI_limit (F : ℕ → ℝ) (c : ℝ) (lim : Tendsto F atTop (𝓝 c))
    (bound : ∀ i, 1/64 < F i) : 1/64 ≤ c := by
  exact ge_of_tendsto lim (Eventually.of_forall fun i => (bound i).le)

theorem p4Q2PZ37BNI_axes (F : ℕ → Fin 4 → ℝ) (G : Fin 4 → ℝ)
    (lim : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (G i)))
    (bound : ∀ n i, 1/64 < F n i) : ∀ i, 0 < G i := by
  have h := p4Q2PZ37BNH_state F G (1/64) lim (fun n i => (bound n i).le)
  exact fun i => lt_of_lt_of_le (by norm_num) (h i)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_color
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_tensor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_volume
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_vacuum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_linear
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_clock
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_loss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_survival
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_direction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_loop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BNI_axes
