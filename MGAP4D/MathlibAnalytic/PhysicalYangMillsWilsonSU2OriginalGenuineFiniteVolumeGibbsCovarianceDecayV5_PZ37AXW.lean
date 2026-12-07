import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineLocalObservableHaarInsertionCrossRatioV5_PZ37AXV
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! Genuine finite-volume Wilson Gibbs covariance decay from AXV.
The only kernel used in the physical conclusion is the positive Wilson
partition kernel already proved in AXV to give the actual local expectations.
The abstract cross-ratio estimate is transported by exact Fubini identities.
No assertion about the continuum limit or physical mass gap is made. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

section CompactIntegral
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [FirstCountableTopology X]
  [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] (mu : Measure Y) [IsFiniteMeasure mu]

omit [SecondCountableTopology Y] in
theorem p4Q2PZ37AXW_continuous_parameter_integral (F : X → Y → ℝ)
    (hF : Continuous (Function.uncurry F)) : Continuous (fun x => ∫ y, F x y ∂mu) := by
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ p : X × Y, ‖Function.uncurry F p‖ ≤ C :=
    hF.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  have hs (u : X) : Continuous (F u) := hF.comp (continuous_const.prodMk continuous_id)
  have ht (y : Y) : Continuous (fun u => F u y) :=
    hF.comp (continuous_id.prodMk continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (fun _ : Y => C)
  · exact Eventually.of_forall (fun u => (hs u).aestronglyMeasurable)
  · exact Eventually.of_forall (fun u => Eventually.of_forall (fun y => hC (u,y)))
  · exact integrable_const C
  · exact Eventually.of_forall (fun y => (ht y).continuousAt)
end CompactIntegral

section KernelDefs
variable {X : Type*} [MeasurableSpace X]
def p4Q2PZ37AXW_left (mu : Measure X) (k : X × X → ℝ) (x : X) : ℝ :=
  ∫ y, k (x,y) ∂mu
def p4Q2PZ37AXW_right (mu : Measure X) (k : X × X → ℝ) (y : X) : ℝ :=
  ∫ x, k (x,y) ∂mu
def p4Q2PZ37AXW_mass (mu : Measure X) (k : X × X → ℝ) : ℝ :=
  ∫ p, k p ∂(Measure.prod mu mu)
end KernelDefs

section Kernel
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (mu : Measure X) [IsProbabilityMeasure mu]
local notation "L" => p4Q2PZ37AXW_left mu
local notation "R" => p4Q2PZ37AXW_right mu
local notation "Z" => p4Q2PZ37AXW_mass mu
local notation "P" => (Measure.prod mu mu)

theorem p4Q2PZ37AXW_left_cont (k : X × X → ℝ) (hk : Continuous k) : Continuous (L k) := by
  unfold p4Q2PZ37AXW_left
  exact p4Q2PZ37AXW_continuous_parameter_integral mu (fun x y => k (x,y)) hk

theorem p4Q2PZ37AXW_right_cont (k : X × X → ℝ) (hk : Continuous k) : Continuous (R k) := by
  unfold p4Q2PZ37AXW_right
  exact p4Q2PZ37AXW_continuous_parameter_integral mu (fun y x => k (x,y))
    (hk.comp (continuous_snd.prodMk continuous_fst))

theorem p4Q2PZ37AXW_mass_iterated (k : X × X → ℝ) (hk : Continuous k) :
    Z k = ∫ x, ∫ y, k (x,y) ∂mu ∂mu := by
  unfold p4Q2PZ37AXW_mass
  exact integral_prod _ (hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem p4Q2PZ37AXW_mass_left (k : X × X → ℝ) (hk : Continuous k) :
    (∫ x, L k x ∂mu) = Z k :=
  (p4Q2PZ37AXW_mass_iterated mu k hk).symm

theorem p4Q2PZ37AXW_mass_right (k : X × X → ℝ) (hk : Continuous k) :
    (∫ y, R k y ∂mu) = Z k := by
  unfold p4Q2PZ37AXW_right p4Q2PZ37AXW_mass
  exact (integral_prod_symm _ (hk.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure mu] in
theorem p4Q2PZ37AXW_left_nonneg (k : X × X → ℝ) (hk : ∀ p, 0 ≤ k p) (x : X) :
    0 ≤ L k x := integral_nonneg (fun y => hk (x,y))

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure mu] in
theorem p4Q2PZ37AXW_right_nonneg (k : X × X → ℝ) (hk : ∀ p, 0 ≤ k p) (y : X) :
    0 ≤ R k y := integral_nonneg (fun x => hk (x,y))

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] [SecondCountableTopology X] [IsProbabilityMeasure mu] in
theorem p4Q2PZ37AXW_left_moment (k : X × X → ℝ) (f : X → ℝ) :
    (∫ x, ∫ y, f x * k (x,y) ∂mu ∂mu) = ∫ x, f x * L k x ∂mu := by
  simp only [p4Q2PZ37AXW_left,integral_const_mul]

theorem p4Q2PZ37AXW_right_moment (k : X × X → ℝ) (hk : Continuous k)
    (g : X → ℝ) (hg : Continuous g) :
    (∫ x, ∫ y, g y * k (x,y) ∂mu ∂mu) = ∫ y, g y * R k y ∂mu := by
  have hc : Continuous (fun p : X × X => g p.2 * k p) := (hg.comp continuous_snd).mul hk
  have hi : Integrable (Function.uncurry (fun x y => g y * k (x,y))) P :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hi]
  simp only [p4Q2PZ37AXW_right,integral_const_mul]

theorem p4Q2PZ37AXW_cross_integrated (k : X × X → ℝ) (hk : Continuous k)
    (c : ℝ)
    (hcross : ∀ x x' y y', k (x,y)*k (x',y') ≤ c*(k (x,y')*k (x',y)))
    (x y : X) :
    k (x,y)*Z k ≤ c*(L k x*R k y) ∧ L k x*R k y ≤ c*(k (x,y)*Z k) := by
  have hl : Continuous (fun q : X × X => k (x,y)*k q) := continuous_const.mul hk
  have hr : Continuous (fun q : X × X => k (q.1,y)*k (x,q.2)) :=
    (hk.comp (continuous_fst.prodMk continuous_const)).mul
      (hk.comp (continuous_const.prodMk continuous_snd))
  have hi (a b : X × X → ℝ) (ha : Continuous a) (hb : Continuous b)
      (h : ∀ q, a q ≤ c*b q) :
      (∫ q, a q ∂P) ≤ c*(∫ q, b q ∂P) := by
    rw [← integral_const_mul]
    exact integral_mono
      (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h
  have hlval : (∫ q : X × X, k (x,y)*k q ∂P) = k (x,y)*Z k := by
    simp only [integral_const_mul,p4Q2PZ37AXW_mass]
  have hrval : (∫ q : X × X, k (q.1,y)*k (x,q.2) ∂P) = L k x*R k y := by
    calc
      _ = (∫ q, k (q,y) ∂mu) * (∫ q, k (x,q) ∂mu) :=
        integral_prod_mul (μ := mu) (ν := mu) (fun q => k (q,y)) (fun q => k (x,q))
      _ = _ := mul_comm _ _
  constructor
  · have h := hi _ _ hl hr (fun q => by
      simpa only [mul_comm (k (x,q.2)) (k (q.1,y))] using hcross x q.1 y q.2)
    rwa [hlval,hrval] at h
  · have h := hi _ _ hr hl (fun q => by
      simpa only [mul_comm (k (x,q.2)) (k (q.1,y))] using hcross x q.1 q.2 y)
    rwa [hrval,hlval] at h

theorem p4Q2PZ37AXW_cross_abs (a b c : ℝ) (hc : 1 ≤ c)
    (h1 : a ≤ c*b) (h2 : b ≤ c*a) : |a-b| ≤ (c-1)*b := by
  by_cases h : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hm := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)
    nlinarith only [h2,hm]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    linarith only [h1]

theorem p4Q2PZ37AXW_kernel_covariance_bound (k : X × X → ℝ) (hk : Continuous k)
    (hz : 0 < Z k)
    (c M N : ℝ) (hc : 1 ≤ c) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hcross : ∀ x x' y y', k (x,y)*k (x',y') ≤ c*(k (x,y')*k (x',y)))
    (f g : X → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfB : ∀ x, |f x| ≤ M) (hgB : ∀ y, |g y| ≤ N) :
    |(∫ p : X × X, (f p.1*g p.2)*k p ∂P) / Z k -
      ((∫ x, f x*L k x ∂mu)/Z k) * ((∫ y, g y*R k y ∂mu)/Z k)| ≤ M*N*(c-1) := by
  let z := Z k
  let l := L k
  let r := R k
  let u := ∫ p : X × X, (f p.1*g p.2)*k p ∂P
  let v := ∫ x, f x*l x ∂mu
  let w := ∫ y, g y*r y ∂mu
  let F := fun p : X × X => (f p.1*g p.2)*(k p*z-l p.1*r p.2)
  let C := M*N*(c-1)
  have hl : Continuous l := p4Q2PZ37AXW_left_cont mu k hk
  have hr : Continuous r := p4Q2PZ37AXW_right_cont mu k hk
  have hmaj : Continuous (fun p : X × X => C*(l p.1*r p.2)) :=
    continuous_const.mul ((hl.comp continuous_fst).mul (hr.comp continuous_snd))
  have hpoint (p : X × X) : |F p| ≤ C*(l p.1*r p.2) := by
    have h1 := p4Q2PZ37AXW_cross_integrated mu k hk c hcross p.1 p.2
    have hd := p4Q2PZ37AXW_cross_abs (k p*z) (l p.1*r p.2) c hc h1.1 h1.2
    have hfg : |f p.1| * |g p.2| ≤ M*N :=
      mul_le_mul (hfB p.1) (hgB p.2) (abs_nonneg _) hM
    calc
      |F p| = (|f p.1| * |g p.2|) * |k p*z-l p.1*r p.2| := by simp only [F,abs_mul]
      _ ≤ (M*N)*((c-1)*(l p.1*r p.2)) :=
        mul_le_mul hfg hd (abs_nonneg _) (mul_nonneg hM hN)
      _ = _ := by ring
  have hnorm := norm_integral_le_of_norm_le (μ := P) (f := F)
    (hmaj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall (fun p => by simpa only [Real.norm_eq_abs] using hpoint p))
  rw [Real.norm_eq_abs,integral_const_mul,integral_prod_mul (μ := mu) (ν := mu) l r] at hnorm
  change |∫ p, F p ∂P| ≤ C * ((∫ x, L k x ∂mu) * (∫ y, R k y ∂mu)) at hnorm
  rw [p4Q2PZ37AXW_mass_left mu k hk,p4Q2PZ37AXW_mass_right mu k hk] at hnorm
  have heq : F = fun p : X × X => ((f p.1*g p.2)*k p)*z - (f p.1*l p.1)*(g p.2*r p.2) := by
    funext p
    dsimp only [F]
    ring
  have h1 : Continuous (fun p : X × X => ((f p.1*g p.2)*k p)*z) :=
    (((hf.comp continuous_fst).mul (hg.comp continuous_snd)).mul hk).mul continuous_const
  have h2 : Continuous (fun p : X × X => (f p.1*l p.1)*(g p.2*r p.2)) :=
    ((hf.mul hl).comp continuous_fst).mul ((hg.mul hr).comp continuous_snd)
  have hi : (∫ p, F p ∂P) = u*z-v*w := by
    rw [heq,integral_sub
      (h1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_mul_const,integral_prod_mul (μ := mu) (ν := mu) (fun x => f x*l x) (fun y => g y*r y)]
  have habs : |u*z-v*w| ≤ C*(z*z) := by
    rw [← hi]
    exact hnorm
  change |u/z-(v/z)*(w/z)| ≤ C
  have hfrac : u/z-(v/z)*(w/z) = (u*z-v*w)/(z*z) := by
    field_simp [hz.ne']
  rw [hfrac,abs_div,abs_of_pos (mul_pos hz hz)]
  exact (div_le_iff₀ (mul_pos hz hz)).2 habs
end Kernel

section Physical
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Haar" => normalizedCompactHaar G
local notation "Edge" => PeriodicHypercubicEdge
local notation "Patch" => p4Q2PZ37AXT_patch
local notation "K" => p4Q2PZ37AXV_kernel
local notation "W" => p4Q2PZ37AXV_weight
local notation "Ex" => p4Q2PZ37AXV_expectation
local notation "Eps" => p4Q2PZ37AXV_epsilon
local notation "Depends" => p4Q2PZ37AWO_depends
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "QFaces" => p4Q2PZ37AXU_anchorFaces
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G
variable {n : ℕ} [NeZero n]
local notation "Cfg" => (Edge n → G)
local notation "H" => (Measure.pi (fun _ : Edge n => Haar))

theorem p4Q2PZ37AXW_genuine_kernel_cont (beta : ℝ) (D E : Finset (Edge n))
    (hDE : Disjoint D E) (A : Cfg) : Continuous (fun p : Cfg × Cfg => K beta D E A p.1 p.2) := by
  let F := fun (p : Cfg × Cfg) (z : Cfg) => W beta (Patch D (Patch E z p.2) p.1)
  have hc1 : Continuous (fun q : (Cfg × Cfg) × Cfg => Patch E q.2 q.1.2) :=
    p4Q2PZ37AXV_patch_cont E (fun q : (Cfg × Cfg) × Cfg => q.2) (fun q : (Cfg × Cfg) × Cfg => q.1.2) continuous_snd
      (continuous_snd.comp continuous_fst)
  have hc2 : Continuous (fun q : (Cfg × Cfg) × Cfg => Patch D (Patch E q.2 q.1.2) q.1.1) :=
    p4Q2PZ37AXV_patch_cont D (fun q : (Cfg × Cfg) × Cfg => Patch E q.2 q.1.2)
      (fun q : (Cfg × Cfg) × Cfg => q.1.1) hc1 (continuous_fst.comp continuous_fst)
  have hc : Continuous (Function.uncurry F) := (p4Q2PZ37AXV_weight_cont beta).comp hc2
  have h := p4Q2PZ37AXW_continuous_parameter_integral H F hc
  have heq : (fun p : Cfg × Cfg => K beta D E A p.1 p.2) = fun p => ∫ z, F p z ∂H := by
    funext p
    rw [p4Q2PZ37AXV_kernel_freeze beta D E A p.1 p.2]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp only [F]
    rw [p4Q2PZ37AXV_assemble_freeze D E hDE A p.1 p.2 z]
  rw [heq]
  exact h

theorem p4Q2PZ37AXW_gibbs_covariance_bound (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (d : ℕ) (hsep : Sep D E d)
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Depends D f) (hge : Depends E g)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hfB : ∀ x, |f x| ≤ M) (hgB : ∀ y, |g y| ≤ N) :
    |Ex beta (fun U => f U*g U)-Ex beta f*Ex beta g| ≤
      M*N*(Real.exp (Eps alpha eta D d)-1) := by
  let A : Cfg := fun _ => 1
  let k := fun p : Cfg × Cfg => K beta D E A p.1 p.2
  let z := p4Q2PZ37AXW_mass H k
  have hk : Continuous k := p4Q2PZ37AXW_genuine_kernel_cont beta D E hDE A
  have hzEq : z = ∫ X, ∫ Y, K beta D E A X Y ∂H ∂H :=
    p4Q2PZ37AXW_mass_iterated H k hk
  have hz : 0 < z := by
    rw [hzEq,← p4Q2PZ37AXV_joint_normalizer beta D E hDE A]
    exact p4Q2PZ37AXV_normalizer_pos (n := n) beta
  have hc : 1 ≤ Real.exp (Eps alpha eta D d) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (p4Q2PZ37AXV_epsilon_nonneg alpha eta ha.le D d)
  have cross (x x' y y' : Cfg) :
      k (x,y)*k (x',y') ≤ Real.exp (Eps alpha eta D d)*(k (x,y')*k (x',y)) :=
    p4Q2PZ37AXV_cross_upper beta eta alpha ha he hb D E hDE A x x' y y' d hsep
  have hbound := p4Q2PZ37AXW_kernel_covariance_bound H k hk
    hz
    (Real.exp (Eps alpha eta D d)) M N hc hM hN cross f g hf hg hfB hgB
  have hfg : Continuous (fun p : Cfg × Cfg => (f p.1*g p.2)*k p) :=
    ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).mul hk
  have hJ := integral_prod (μ := H) (ν := H) _ (hfg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  rw [p4Q2PZ37AXV_joint_expectation beta D E hDE A f g hf hg hfd hge,
    p4Q2PZ37AXV_left_expectation beta D E hDE A f hf hfd,
    p4Q2PZ37AXV_right_expectation beta D E hDE A g hg hge,
    ← hzEq,p4Q2PZ37AXW_left_moment H k f,p4Q2PZ37AXW_right_moment H k hk g hg,← hJ]
  exact hbound

theorem p4Q2PZ37AXW_exp_sub_one_le (a : ℝ) :
    Real.exp a-1 ≤ a*Real.exp a := by
  have h := Real.add_one_le_exp (-a)
  have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos a).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hm
  nlinarith only [hm]

theorem p4Q2PZ37AXW_gibbs_covariance_exponential (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset (Edge n)) (hDE : Disjoint D E) (d : ℕ) (hsep : Sep D E d)
    (f g : Cfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Depends D f) (hge : Depends E g)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hfB : ∀ x, |f x| ≤ M) (hgB : ∀ y, |g y| ≤ N) :
    |Ex beta (fun U => f U*g U)-Ex beta f*Ex beta g| ≤
      M*N*(4*((QFaces D).card : ℝ)*(alpha/21))*
        Real.exp (4*((QFaces D).card : ℝ)*(alpha/21))*Real.exp (-eta*(d : ℝ)) := by
  let C : ℝ := 4*((QFaces D).card : ℝ)*(alpha/21)
  let t : ℝ := Real.exp (-eta*(d : ℝ))
  have hC : 0 ≤ C := by positivity
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have ht1 : t ≤ 1 := by
    change Real.exp (-eta*(d : ℝ)) ≤ 1
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg he.le (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))])
  have hE : Eps alpha eta D d = C*t := by
    unfold p4Q2PZ37AXV_epsilon C t
    ring
  have hCt : C*t ≤ C := by nlinarith only [mul_nonneg hC (sub_nonneg.mpr ht1)]
  have h1 := p4Q2PZ37AXW_gibbs_covariance_bound beta eta alpha ha he hb D E hDE d hsep
    f g hf hg hfd hge M N hM hN hfB hgB
  rw [hE] at h1
  calc
    _ ≤ M*N*(Real.exp (C*t)-1) := h1
    _ ≤ M*N*((C*t)*Real.exp (C*t)) :=
      mul_le_mul_of_nonneg_left (p4Q2PZ37AXW_exp_sub_one_le _) (mul_nonneg hM hN)
    _ ≤ M*N*((C*t)*Real.exp C) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCt) (mul_nonneg hC ht)) (mul_nonneg hM hN)
    _ = _ := by unfold C t; ring
end Physical
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_continuous_parameter_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_left_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_right_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_mass_iterated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_mass_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_mass_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_left_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_right_nonneg
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_left_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_right_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_cross_integrated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_cross_abs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_kernel_covariance_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_genuine_kernel_cont
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_gibbs_covariance_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_exp_sub_one_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXW_gibbs_covariance_exponential
