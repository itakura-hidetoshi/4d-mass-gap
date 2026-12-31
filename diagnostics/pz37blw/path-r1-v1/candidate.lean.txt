import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSignedPlaquetteWindowV1_PZ37BLV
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

theorem p4Q2PZ37BLW_minor {X : Type} [MeasurableSpace X] (μ : Measure X)
    (d c w : X → ℝ) (l h ε : ℝ) (hc : ∀ x, c x ≤ d x)
    (low : ∀ x, l ≤ w x) (high : ∀ x, w x ≤ h)
    (idens : Integrable d μ) (ic : Integrable c μ)
    (iw : Integrable (fun x => d x*w x) μ) (ij : Integrable (fun x => c x*w x) μ)
    (mass : (∫ x, d x ∂μ) = 1) (part : (∫ x, c x ∂μ) = ε) :
    (1-ε)*l ≤ (∫ x, d x*w x ∂μ) - (∫ x, c x*w x ∂μ) ∧
    (∫ x, d x*w x ∂μ) - (∫ x, c x*w x ∂μ) ≤ (1-ε)*h := by
  have b : Integrable (fun x => d x-c x) μ := idens.sub ic
  rw [← mass, ← part, ← integral_sub idens ic, ← integral_sub iw ij,
    ← integral_mul_const, ← integral_mul_const]
  constructor
  · apply integral_mono (b.mul_const l) (iw.sub ij)
    intro x
    change (d x-c x)*l ≤ d x*w x-c x*w x
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (low x) (sub_nonneg.mpr (hc x))
  apply integral_mono (iw.sub ij) (b.mul_const h)
  intro x
  change d x*w x-c x*w x ≤ (d x-c x)*h
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_left (high x) (sub_nonneg.mpr (hc x))

theorem p4Q2PZ37BLW_density (k u m M Z : ℝ) (hm : 0 < m) (hk : m ≤ k)
    (hu : 0 ≤ u) (hz : 0 < Z) (cap : Z ≤ M) :
    m/M*u ≤ k*u/Z := by
  have hM := hz.trans_le cap
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hM hz]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hk hu) cap hz.le
    (mul_nonneg (hm.le.trans hk) hu)

theorem p4Q2PZ37BLW_envelope (m M c : ℝ) (w : ℕ → ℝ)
    (hm : 0 < m) (hM : m ≤ M)
    (step : ∀ i, w (i+1) ≤ (1-m/M)*w i) (hc : w 0 ≤ c) (i : ℕ) :
    w i ≤ c*(1-m/M)^i ∧ 1-m/M < 1 := by
  have hp := hm.trans_le hM
  have hq : 0 ≤ 1-m/M := sub_nonneg.mpr ((div_le_one hp).mpr hM)
  exact ⟨(p4Q2PZ37BLV_width _ _ hq step i).trans
    (mul_le_mul_of_nonneg_right hc (pow_nonneg hq i)),sub_lt_self _ (div_pos hm hp)⟩

theorem p4Q2PZ37BLW_split {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (D : W →ₗ[ℝ] E) (v : E) :
    ∃ c : W, (∀ b, ⟪v-D c,D b⟫_ℝ = 0) ∧
      ‖v‖^2 = ‖v-D c‖^2+‖D c‖^2 ∧
      (∀ g : E, (∀ b, ⟪D b,g⟫_ℝ = 0) → ⟪v-D c,g⟫_ℝ = ⟪v,g⟫_ℝ) ∧
      (∀ b, ‖v-D c‖^2 ≤ ‖v-D b‖^2) ∧
      (∀ b, ‖v-D b‖^2 = ‖v-D c‖^2 → D b = D c) := by
  obtain ⟨c,orth,dist⟩ := p4Q2PZ37BLS_best D v
  refine ⟨c,orth,?_,?_,?_,?_⟩
  · simpa using dist 0
  · intro g hg
    rw [inner_sub_left,hg,sub_zero]
  · intro b
    rw [dist b]
    exact le_add_of_nonneg_right (sq_nonneg _)
  intro b hb
  have h : ‖D (c-b)‖ = 0 := by nlinarith [dist b]
  exact (sub_eq_zero.mp (by rw [← map_sub]; exact norm_eq_zero.mp h : D c-D b = 0)).symm

theorem p4Q2PZ37BLW_response {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v z g : E) (hg : ⟪v-z,g⟫_ℝ = 0) (unit : ⟪v,g⟫_ℝ = 1)
    (a β B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ β) (cost : β*‖z‖^2 ≤ B) :
    1 ≤ ‖z‖*‖g‖ ∧ a*β ≤ a*B*‖g‖^2 := by
  rw [inner_sub_left,unit] at hg
  have one : 1 ≤ ‖z‖*‖g‖ := by linarith [real_inner_le_norm z g]
  have sq : 1 ≤ ‖z‖^2*‖g‖^2 := by rw [← mul_pow]; nlinarith
  refine ⟨one,?_⟩
  linarith only [mul_le_mul_of_nonneg_left sq (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_right cost (mul_nonneg ha (sq_nonneg ‖g‖))]

theorem p4Q2PZ37BLW_mixed {R : Type} [Ring R] (x y z w t a b c d : R) :
    (x-y)*a+a*(x-y)+(y-z)*b+b*(y-z)+(z-w)*c+c*(z-w)+(w-t)*d+d*(w-t)+
      2*((x-y)*(b+c+d)+a*((y-z)+(z-w)+(w-t))+(y-z)*(c+d)+b*((z-w)+(w-t))+
        (z-w)*d+c*(w-t))+
      ((x+y)*a-a*(x+y))+((y+z)*b-b*(y+z))+((z+w)*c-c*(z+w))+((w+t)*d-d*(w+t)) =
    2*(x*(a+b+c+d)-(a+b+c+d)*t) := by
  refine Classical.byContradiction (fun hne => hne ?_)
  clear hne
  noncomm_ring

theorem p4Q2PZ37BLW_ward {R : Type} [Ring R] (χ : R →+ ℝ)
    (cyc : ∀ a b, χ (a*b) = χ (b*a)) (x t P E H : R) (ht : t*P = P*x) :
    χ ((x^2-2*x*t+t^2+2*(x*E-E*t)+H)*P) = χ (H*P) := by
  have h : (x*E-E*t)*P = x*(E*P)-(E*P)*x := by
    rw [sub_mul,mul_assoc,mul_assoc E t,ht,mul_assoc E P]
  have a : χ ((x*E-E*t)*P) = 0 := by rw [h,map_sub,cyc x,sub_self]
  rw [add_mul,add_mul,map_add,map_add,p4Q2PZ37BLV_trace χ cyc x t P ht,
    mul_assoc 2, two_mul,map_add,a]
  ring

theorem p4Q2PZ37BLW_connection (x y z : ℝ) :
    2*x*y+2*z*(x-y) = x^2+y^2+z^2-(x-y-z)^2 := by
  ring

theorem p4Q2PZ37BLW_divergence {ι : Type} (I : Finset ι)
    (x y z : ι → ℝ) (R J r : ℝ)
    (frame : R = J+∑ i ∈ I, (2*x i*y i+2*z i*(x i-y i)))
    (bound : J+(∑ i ∈ I, (x i^2+y i^2+z i^2)) ≤ r) : R ≤ r := by
  rw [frame]
  apply le_trans _ bound
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  rw [p4Q2PZ37BLW_connection]
  exact sub_le_self _ (sq_nonneg _)

theorem p4Q2PZ37BLW_face (a b c d δ U H : ℝ) (hd : 0 ≤ δ)
    (signed : -H ≤ U+2*δ*(a*b+a*c+a*d+b*c+b*d+c*d)) :
    -H ≤ U+3*δ*(a^2+b^2+c^2+d^2) := by
  have p : 0 ≤ (a-b)^2+(a-c)^2+(a-d)^2+(b-c)^2+(b-d)^2+(c-d)^2 := by positivity
  linarith only [signed,mul_nonneg hd p]

theorem p4Q2PZ37BLW_space {ι : Type} (I : Finset ι)
    (u e δ : ι → ℝ) (a n β s S : ℝ)
    (hb : 0 ≤ β) (_hs : 0 ≤ s) (_ha : 0 ≤ a)
    (signed : S ≤ ∑ i ∈ I, β*(u i+3*δ i*e i))
    (U F Q : ℝ) (curl : (∑ i ∈ I, u i) ≤ U)
    (curv : (∑ i ∈ I, δ i^2) ≤ F) (fourth : (∑ i ∈ I, e i^2) ≤ Q)
    (cap : β*(U+3*((F+Q)/2)) ≤ s*n*a) : S ≤ s*(n*a) := by
  have c : (∑ i ∈ I, δ i*e i) ≤ (F+Q)/2 := by
    have k : (∑ i ∈ I, δ i*e i) ≤ ∑ i ∈ I, (δ i^2+e i^2)*(1/2:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (δ i-e i)]
    rw [← Finset.sum_mul,Finset.sum_add_distrib] at k
    linarith
  have b : (∑ i ∈ I, β*(u i+3*δ i*e i)) ≤ β*(U+3*((F+Q)/2)) := by
    simp_rw [mul_assoc (3:ℝ)]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith) hb
  linarith only [signed,b,cap]

theorem p4Q2PZ37BLW_temporal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z v : E) (a β B b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ β)
    (best : ‖z‖^2 ≤ ‖v‖^2) (cost : B = β*‖z‖^2)
    (trial : a*β*‖v‖^2 ≤ b) : B*a ≤ b := by
  rw [cost]
  linarith only [trial,mul_le_mul_of_nonneg_left best (mul_nonneg ha hb)]

theorem p4Q2PZ37BLW_sharp (a t k n R S B r s b : ℝ)
    (ha : 0 < a) (ht : a < t) (hk : 0 < k) (lo : t-a ≤ n*a) (hi : n*a ≤ t)
    (time : 5*k*t ≤ 1) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hr : R ≤ r) (space : S ≤ s*(n*a)) (temp : B*a ≤ b)
    (slack : (r+s*t)*(t-a)+2*b ≤ 16/15*(t-a)) :
    5*k*(n*a) ≤ 1 ∧ 15*n*(R+S-1)+30*B ≤ n := by
  refine ⟨(mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 5*k)).trans time, ?_⟩
  have e : R+S ≤ r+s*t := add_le_add hr (space.trans (mul_le_mul_of_nonneg_left hi hs))
  have f : 0 ≤ 16/15-(r+s*t) := by
    apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr ht)
    linarith
  apply le_of_mul_le_mul_right _ ha
  linarith only [temp,slack,mul_le_mul_of_nonneg_left lo f,
    mul_le_mul_of_nonneg_right (sub_le_sub_left e (16/15)) (show 0 ≤ n*a by linarith)]

theorem p4Q2PZ37BLW_gap (t r s b k : ℝ) (ht : 0 < t) (hk : 0 < k)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (time : 5*k*t ≤ 1)
    (small : (r+s*t)*t+2*b < 16/15*t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a ≤ ε →
      ∃ n : ℕ, 0 < (n:ℝ) ∧ (n:ℝ)*a ≤ t ∧ 5*k*((n:ℝ)*a) ≤ 1 ∧
        ∀ R S B : ℝ, R ≤ r → S ≤ s*((n:ℝ)*a) → B*a ≤ b →
          15*(n:ℝ)*(R+S-1)+30*B ≤ n := by
  let d := 16/15-(r+s*t)
  have hd : 0 < d := by
    apply pos_of_mul_pos_left _ ht.le
    dsimp [d]
    linarith
  have room : 0 < d*t-2*b := by dsimp [d]; linarith
  refine ⟨min (t/2) ((d*t-2*b)/d),by positivity,?_⟩
  intro a ha he
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  have hta : a < t := by linarith
  have slack := (le_div_iff₀ hd).mp h₂
  dsimp [d] at slack
  let n := ⌊t/a⌋₊
  have lo : t < ((n:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (t/a))
  have hi : (n:ℝ)*a ≤ t := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht.le ha.le))
  refine ⟨n,pos_of_mul_pos_left (by linarith : 0 < (n:ℝ)*a) ha.le,hi,
    (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 5*k)).trans time,?_⟩
  intro R S B hr hS hB
  exact (p4Q2PZ37BLW_sharp a t k n R S B r s b ha hta hk (by linarith)
    hi time hs hb hr hS hB (by linarith)).2

theorem p4Q2PZ37BLW_cost (p v A C K P X Y Z M : ℝ) (hp : 1/4 ≤ p)
    (hc : 0 ≤ C) (ha : 0 ≤ A) (parts : v^2 ≤ C*(A+5/4*v))
    (tail : (p-1/8)^2 ≤ P*v^2) (hP : 0 ≤ P)
    (acc : A ≤ X+Y+C*(Z+1/15)) (cap : 2*C+X+Y+C*(Z+1/15) ≤ M)
    (cost : K ≤ 16*A+9*(5/4*v)) :
    1 ≤ 64*P*M^2 ∧ K ≤ 28*M := by
  exact p4Q2PZ37BLV_probability p v A C K M P hp hc ha parts tail hP (by linarith) cost

theorem p4Q2PZ37BLW_common (G H : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) (x y m δ : ℝ)
    (hg : ∀ j, Tendsto (G j) atTop (𝓝 (g j))) (hh : ∀ j, Tendsto (H j) atTop (𝓝 (h j)))
    (hx : Tendsto g atTop (𝓝 x)) (hy : Tendsto h atTop (𝓝 y))
    (hm : 0 < m) (hd : 0 < δ)
    (coerc : ∀ j n, m*G j n ≤ H j n) (lower : ∀ j n, δ ≤ G j n) :
    0 < x ∧ 0 < y ∧ m*x ≤ y := by
  have b : δ ≤ x := ge_of_tendsto hx (Eventually.of_forall (fun j =>
    ge_of_tendsto (hg j) (Eventually.of_forall (lower j))))
  have c := p4Q2PZ37BLT_limit G H g h x y m hg hh hx hy coerc
  exact ⟨hd.trans_le b,(mul_pos hm (hd.trans_le b)).trans_le c,c⟩

theorem p4Q2PZ37BLW_contract {X : Type} (a w L H C : ℕ → ℝ) (u : ℕ → X → ℝ)
    (M m : ℝ) (hm : 0 < m) (hM : m ≤ M)
    (wid : ∀ i, w i = H i-L i) (ord : ∀ i, L i ≤ H i)
    (lo : ∀ i, (1-m/M)*L i ≤ L (i+1)-C i)
    (hi : ∀ i, H (i+1)-C i ≤ (1-m/M)*H i)
    (ha : ∀ i, m ≤ a i) (hx : ∀ i x, 0 ≤ u i x) (upper : ∀ i x, u i x*m ≤ M)
    (osc : ∀ i x, |a i*u (i+1) x-a i*u i x| ≤ u i x*w i)
    (norm : ∀ i, |a (i+1)-a i| ≤ w i) :
    (∃ h : X → ℝ, ∀ x, Tendsto (fun i => u i x) atTop (𝓝 (h x))) ∧
    ∃ r, Tendsto a atTop (𝓝 r) := by
  have hp := hm.trans_le hM
  refine p4Q2PZ37BLV_iterate u a w M m (1-m/M) hm hp.le
    (sub_nonneg.mpr ((div_le_one hp).mpr hM)) (sub_lt_self _ (div_pos hm hp))
    ?_ ?_ ha hx upper osc norm
  · intro i
    rw [wid (i+1),wid i]
    linarith only [lo i,hi i]
  intro i
  rw [wid i]
  exact sub_nonneg.mpr (ord i)

theorem p4Q2PZ37BLW_barrier (a β G B R S k n : ℝ)
    (hn : 0 < n) (hk : 0 < k) (hg : 0 < G) (hb : 0 ≤ B)
    (speed : a*β ≤ a*B*G) (time : 5*k*(n*a) ≤ 1)
    (excess : 16/15*G < (R+S)*G+10*k*a*β) :
    16/15 < R+S+2*B/n := by
  apply p4Q2PZ37BLV_noWindow a n k R S B hn hk time hb
  by_contra! hnw
  linarith only [excess,mul_le_mul_of_nonneg_left speed hk.le,mul_le_mul_of_nonneg_right hnw hg.le]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_minor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_envelope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_ward
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_connection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_divergence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_space
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_temporal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_sharp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_common
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLW_barrier
