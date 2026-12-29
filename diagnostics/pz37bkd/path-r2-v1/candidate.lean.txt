import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonPositiveChannelsV1_PZ37BKC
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

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G
local notation "DH" => (normalizedCompactHaar G)
local notation "DP" => (Measure.prod DH DH)
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "QY" => (fun i : Fin 3 => p4Q2PZ35B_quaternionFamily (Fin.succ i))
local notation "PY" => (fun (u : Fin 5 → G) (x : G) => ∑ k, chi (x*u k))
local notation "LY" => (fun (u v : Fin 5 → G) (b : ℝ) (p : G × G) =>
  b*(chi (Prod.fst p*Prod.snd p) + PY u (Prod.fst p) + PY v (Prod.snd p)))
local notation "FY" => (fun (q : ℝ) (f g : G → ℝ) (p : G × G) =>
  q*chi (Prod.fst p*Prod.snd p) + f (Prod.fst p) + g (Prod.snd p))
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Site" => IntegerHypercubicVertex
local notation "Obs" => C(Cfg, ℝ)
set_option quotPrecheck false
local notation "ShiftE" => (fun (a : Site) (e : IE) =>
  ((Prod.fst e + a, Prod.snd e) : IE))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
local notation "Axis" => (fun (i : Fin 4) (n : ℕ) =>
  (fun j : Fin 4 => if j = i then (n : ℤ) else 0 : Site))
local notation "Perm4" => Equiv.Perm (Fin 4)
local notation "Bits" => (Fin 4 → Bool)
local notation "Un" => integerHypercubicUnit
local notation "Position" => (fun (σ : Perm4) (b : Bits) (x : Site) =>
  (fun j => ite (b (Equiv.symm σ j) = true) (-x (Equiv.symm σ j)) (x (Equiv.symm σ j)) : Site))
local notation "Offset" => (fun (σ : Perm4) (b : Bits) (i : Fin 4) =>
  ite (b i = true) (-Un (σ i)) (0 : Site))
local notation "Move" => (fun (σ : Perm4) (b : Bits) (e : IE) =>
  ((Position σ b (Prod.fst e) + Offset σ b (Prod.snd e), σ (Prod.snd e)) : IE))
local notation "Field" => (fun (σ : Perm4) (b : Bits) (U : Cfg) (e : IE) =>
  ite (b (Prod.snd e) = true) ((U (Move σ b e))⁻¹) (U (Move σ b e)))
local notation "IdAxes" => (Equiv.refl (Fin 4))
local notation "TimeBit" => (fun i : Fin 4 => decide (i = 0))
local notation "Theta" => (Field IdAxes TimeBit)
local notation "PathOS(" μ "," f "," g "," n ")" =>
  (∫ U, f (Theta U) * g (Tr (-Axis 0 n) U) ∂μ)
local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "WilsonX" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))
local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopY" => WilsonX (Face SqFace)
local notation "Spatial" => (Field (Equiv.swap (0 : Fin 4) 2) (fun _ => false))
local notation "IP" => IntegerHypercubicPlaquette
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "IW" => p4Q2PZ37AYF_weight
local notation "SK" => p4Q2PZ37AYY_singleKernel
local notation "Single" => p4Q2PZ37AYY_single
local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "RefJ" => p4Q2PZ37AZF_refresh
local notation "SingleZ" => p4Q2PZ37AYY_single
local notation "BlockZ" => (fun p : IP => ({IR p 0,IR p 2} : Finset IE))

local notation "DefC" => (fun {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : H →L[ℝ] H) (x y : H) => ⟪x,y⟫_ℝ - ⟪x,A y⟫_ℝ)
local notation "NegC" => (fun (x : ℝ) => max (-x) 0)

theorem p4Q2PZ37BKD_represent {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H)
    (ad : A.adjoint = A)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (sep : ∀ x y : H, (∀ g : D, ⟪j g,x⟫_ℝ = ⟪j g,y⟫_ℝ) → x = y)
    (f : D) (closed : ∀ n : ℕ, ∃ g : D, ∀ U, g.val U = f.val (Tr (-Axis 0 (2*n)) U))
    (s : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i) :
    ∃ p : ℕ → D, (∀ i, j (p i) = (A^(2*i)) (j f)) ∧
      (∑ i ∈ s, ∑ k ∈ s, NegC (q i*(q k*PathOS(μ,(p i).val,(p k).val,2)))) = 0 := by
  choose p hp using closed
  have rep (i : ℕ) : j (p i) = (A^(2*i)) (j f) := by
    apply sep
    intro g
    have e := mat g (p i) 0
    rw [pow_zero,ContinuousLinearMap.one_apply] at e
    rw [e,mat]
    have z : Axis 0 0 = 0 := by ext; simp
    apply integral_congr_ae
    filter_upwards with U
    have zz : Tr (-Axis 0 0) U = U := by
      funext e'
      change U (e'.1 + -(-Axis 0 0), e'.2) = U e'
      rw [z,neg_zero,neg_zero,add_zero]
    exact congrArg (fun x : ℝ => g.val (Theta U) * x)
      ((congrArg (fun V => (p i).val V) zz).trans (hp i U))
  exact ⟨p,rep,(p4Q2PZ37BKC_wilson μ D j A ad mat p (j f) rep s q hq).2⟩

theorem p4Q2PZ37BKD_kernel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (i j : ℕ) :
    ⟪(A^(2*i)) y,(A^(2*j)) y⟫_ℝ = ‖(A^(i+j)) y‖^2 := by
  have move (n : ℕ) (v : H) : ⟪(A^n) y,v⟫_ℝ = ⟪y,(A^n) v⟫_ℝ := by
    induction n generalizing v with
    | zero => simp
    | succ n ih =>
      have e := ContinuousLinearMap.adjoint_inner_left A v ((A^n) y)
      rw [ad] at e
      calc
        _ = ⟪A ((A^n) y),v⟫_ℝ := by rw [pow_succ',ContinuousLinearMap.mul_apply]
        _ = ⟪y,(A^n) (A v)⟫_ℝ := e.trans (ih (A v))
        _ = _ := by rw [pow_succ,ContinuousLinearMap.mul_apply]
  rw [move,← real_inner_self_eq_norm_sq,p4Q2PZ37BJW_move A ad,
    show i+j+(i+j) = 2*i+2*j by omega,pow_add A (2*i),ContinuousLinearMap.mul_apply]

theorem p4Q2PZ37BKD_expand {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (s : Finset ℕ) (q : ℕ → ℝ) :
    let v := ∑ i ∈ s, q i • (A^(2*i)) y
    let b := fun k : ℕ => ‖(A^k) y‖^2
    ‖v‖^2 = ∑ i ∈ s, ∑ k ∈ s, q i*(q k*b (i+k)) ∧
    ⟪v,(A^2) v⟫_ℝ = ∑ i ∈ s, ∑ k ∈ s, q i*(q k*b (i+k+1)) := by
  intro v b
  have e := (p4Q2PZ37BFO_average s q (fun i => (A^(2*i)) y) (0:H) A
    (fun _ _ => inner_zero_left _)).2
  constructor
  · simpa only [pow_zero,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq,
      p4Q2PZ37BKD_kernel A ad] using e 0
  · simpa only [p4Q2PZ37BKC_even A ad] using e 2

theorem p4Q2PZ37BKD_window {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (unit : ‖y‖ = 1) (N : ℕ) :
    let v := ∑ i ∈ Finset.range N, (A^(2*i)) y
    let b := fun i : ℕ => ‖(A^i) y‖^2
    let S := ∑ i ∈ Finset.range N, b i
    S ≤ ‖v‖ ∧ ‖v‖^2 - ⟪v,(A^2) v⟫_ℝ = S - ∑ i ∈ Finset.range N, b (i+N) := by
  intro v b S
  have eq : ⟪y,v⟫_ℝ = S := by
    unfold v S
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [mul_zero,pow_zero,ContinuousLinearMap.one_apply,zero_add] using
      p4Q2PZ37BKD_kernel A ad y 0 i
  constructor
  · rw [← eq]
    exact (le_abs_self _).trans (by simpa only [unit,one_mul] using abs_real_inner_le_norm y v)
  · have e := p4Q2PZ37BKD_expand A ad y (Finset.range N) (fun _ => 1)
    simp only [one_smul,one_mul] at e
    unfold v S
    rw [e.1,e.2,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    have t := Finset.sum_range_sub (fun k => b (i+k)) N
    simp only [← Nat.add_assoc,Nat.add_zero,Finset.sum_sub_distrib] at t
    rw [Finset.sum_sub_distrib]
    change (∑ k ∈ Finset.range N, b (i+k)) - (∑ k ∈ Finset.range N, b (i+k+1)) =
      b i - b (i+N)
    linarith only [t]

theorem p4Q2PZ37BKD_rate {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (unit : ‖y‖ = 1) (N : ℕ)
    (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (span : 1 ≤ a*N)
    (low : h*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2) :
    let v := ∑ i ∈ Finset.range N, (A^(2*i)) y
    0 < ‖v‖ ∧ 1-a/h ≤ ⟪v,(A^2) v⟫_ℝ / ‖v‖^2 := by
  intro v
  obtain ⟨lower,loss⟩ := p4Q2PZ37BKD_window A ad y unit N
  have hv : h ≤ a*‖v‖ := calc
    h ≤ h*(a*N) := le_mul_of_one_le_right hh.le span
    _ = a*(h*N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (low.trans lower) ha.le
  have hp : 0 < ‖v‖ := pos_of_mul_pos_right (hh.trans_le hv) ha.le
  have tail : 0 ≤ ∑ i ∈ Finset.range N, ‖(A^(i+N)) y‖^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have bound : ‖v‖^2 - ⟪v,(A^2) v⟫_ℝ ≤ ‖v‖ :=
    loss.le.trans ((sub_le_self _ tail).trans lower)
  have u : 1 ≤ a/h*‖v‖ := by rw [div_mul_eq_mul_div,le_div_iff₀ hh,one_mul]; exact hv
  refine ⟨hp,(le_div_iff₀ (pow_pos hp 2)).mpr ?_⟩
  nlinarith only [bound,mul_le_mul_of_nonneg_right u hp.le]

theorem p4Q2PZ37BKD_prefix (b : ℕ → ℝ) (anti : Antitone b) (cap : b 0 ≤ 1)
    (N k : ℕ) (hn : 0 < N) (hk : k ≤ N) (h : ℝ) (short : (k:ℝ) ≤ h*N/2)
    (low : h*N ≤ ∑ i ∈ Finset.range N, b i) (pos : 0 ≤ b k) :
    h/2 ≤ b k := by
  have bd : (∑ i ∈ Finset.range N, b i) ≤ (k:ℝ) + N*b k := by
    have aux (m : ℕ) : (∑ i ∈ Finset.range (k+m), b i) ≤ (k:ℝ) + (↑(k+m) : ℝ)*b k := by
      induction m with
      | zero =>
        rw [Nat.add_zero]
        have u : (∑ i ∈ Finset.range k, b i) ≤ ∑ _i ∈ Finset.range k, (1:ℝ) :=
          Finset.sum_le_sum fun i _ => (anti (Nat.zero_le i)).trans cap
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at u
        exact u.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) pos))
      | succ m ih =>
        rw [show k+m.succ = k+m+1 by omega,Finset.sum_range_succ,Nat.cast_succ]
        linarith only [ih,anti (Nat.le_add_right k m)]
    simpa only [Nat.add_sub_of_le hk] using aux (N-k)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by exact_mod_cast hn)
  linarith only [bd,low,short]

theorem p4Q2PZ37BKD_entropy {ι : Type} (s : Finset ι) (w cost : ι → ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1) (L bad S : ℝ)
    (N : ℕ) (budget : (∑ i ∈ s, w i*(cost i + Real.log (w i))) ≤ L)
    (paths : N*(∑ i ∈ s, Real.exp (-(cost i))) ≤ S + bad)
    (leak : bad ≤ N*Real.exp (-L)/2) :
    Real.exp (-L)/2*N ≤ S := by
  have e := p4Q2PZ37BKA_entropy s w cost pos prob L budget
  linarith only [paths,leak,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg N)]

theorem p4Q2PZ37BKD_band {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N k : ℕ) (hn : 0 < N) (hk : k ≤ N) (h : ℝ) (short : (k:ℝ) ≤ h*N/2)
    (low : h*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2)
    (W err : ℝ) (tail : ‖(A^k) y‖^2 ≤ W + err) (small : err ≤ h/4) :
    h/4 ≤ W := by
  have anti : Antitone (fun i : ℕ => ‖(A^i) y‖^2) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [pow_succ' A n,ContinuousLinearMap.mul_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hnorm)) 2
  have e := p4Q2PZ37BKD_prefix _ anti (by simp [unit]) N k hn hk h short low (sq_nonneg _)
  linarith only [e,tail,small]

theorem p4Q2PZ37BKD_extend {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y x : H) :
    (∀ i : ℕ, 0 ≤ ⟪x,(A^2) ((A^(2*i)) y)⟫_ℝ) ↔
    (∀ s : Finset ℕ, ∀ q : ℕ → ℝ, (∀ i ∈ s, 0 ≤ q i) →
      0 ≤ ⟪∑ i ∈ s, q i • (A^(2*i)) y,(A^2) x⟫_ℝ) := by
  have sym (z : H) : ⟪z,(A^2) x⟫_ℝ = ⟪x,(A^2) z⟫_ℝ := by
    have m (u v : H) : ⟪A u,v⟫_ℝ = ⟪u,A v⟫_ℝ := by
      simpa only [ad] using ContinuousLinearMap.adjoint_inner_left A v u
    rw [sq,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ← m,← m x,real_inner_comm]
  constructor
  · intro h s q hq
    rw [sum_inner]
    apply Finset.sum_nonneg
    intro i hi
    rw [real_inner_smul_left,sym]
    exact mul_nonneg (hq i hi) (h i)
  · intro h i
    have e := h {i} (fun _ => 1) (fun _ _ => zero_le_one)
    rw [Finset.sum_singleton,one_smul,sym] at e
    exact e

theorem p4Q2PZ37BKD_collect {H ι : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (s : Finset ι) (t : ι → ℕ) (w : ι → ℝ) (p : ℕ → H) :
    (∑ i ∈ s, w i • p (t i)) =
      ∑ k ∈ s.image t, (∑ i ∈ s, if t i = k then w i else 0) • p k := by
  simp only [Finset.sum_smul,ite_smul,zero_smul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_image_of_mem t hi]

theorem p4Q2PZ37BKD_overlap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y v z : H) (unit : ‖y‖ = 1) (S C m r : ℝ) (bound : S ≤ ⟪y,v⟫_ℝ)
    (mix : ‖v-z‖ ≤ C*Real.exp (-(m*r))) (small : C*Real.exp (-(m*r)) ≤ S/2) :
    S/2 ≤ ⟪y,z⟫_ℝ := by
  have b := (le_abs_self _).trans (abs_real_inner_le_norm y (v-z))
  rw [unit,one_mul,inner_sub_right] at b
  linarith only [b,bound,mix,small]

theorem p4Q2PZ37BKD_fixed (q a h S : ℝ) (ha : 0 < a) (hq : a < h*(1-q^2))
    (window : (1-q^2)*S ≤ 1) (positive : 0 < 1-q^2) :
    S < h/a := by
  apply (lt_div_iff₀ ha).mpr
  apply lt_of_mul_lt_mul_left _ positive.le
  nlinarith only [hq,mul_le_mul_of_nonneg_right window ha.le]

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_represent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_expand
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_prefix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_collect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKD_fixed
