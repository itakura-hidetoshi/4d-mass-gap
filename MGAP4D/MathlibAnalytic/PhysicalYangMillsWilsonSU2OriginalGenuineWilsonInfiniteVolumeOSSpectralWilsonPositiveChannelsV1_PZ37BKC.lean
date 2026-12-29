import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSignedLayerV1_PZ37BKB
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

theorem p4Q2PZ37BKC_discriminant (u v b : ℝ) (hv : 0 ≤ v)
    (quad : ∀ t : ℝ, 0 ≤ u + 2*t*b + t^2*v) : b^2 ≤ u*v := by
  rcases hv.eq_or_lt with h | h
  · subst v
    by_cases e : b = 0
    · simp [e]
    have a := quad ((-u-1)/(2*b))
    have k : 2*((-u-1)/(2*b))*b = -u-1 := by field_simp
    rw [k,mul_zero] at a
    linarith
  · have a := quad (-b/v)
    field_simp at a
    linarith

theorem p4Q2PZ37BKC_gram {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (hn : ‖A‖ ≤ 1) (x y : H) :
    (DefC A x y)^2 ≤ DefC A x x * DefC A y y := by
  have pos (v : H) : 0 ≤ DefC A v v := by
    apply sub_nonneg.mpr
    rw [real_inner_self_eq_norm_sq,sq]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm v (A v))).trans
      (mul_le_mul_of_nonneg_left ((A.le_opNorm v).trans
        (mul_le_of_le_one_left (norm_nonneg _) hn)) (norm_nonneg _))
  have sym : ⟪y,A x⟫_ℝ = ⟪x,A y⟫_ℝ := by
    have t := ContinuousLinearMap.adjoint_inner_left A y x
    rw [ad,show ⟪A x,y⟫_ℝ = ⟪y,A x⟫_ℝ from real_inner_comm _ _] at t
    exact t
  apply p4Q2PZ37BKC_discriminant _ _ _ (pos y)
  intro t
  have a := pos (x+t • y)
  dsimp only at a ⊢
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,sym,show ⟪y,x⟫_ℝ = ⟪x,y⟫_ℝ from real_inner_comm _ _] at a
  linarith only [a]

theorem p4Q2PZ37BKC_negative {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (hn : ‖A‖ ≤ 1) (x y : H) :
    NegC ⟪x,A y⟫_ℝ ≤ max (Real.sqrt (DefC A x x * DefC A y y) - ⟪x,y⟫_ℝ) 0 := by
  have b := Real.sqrt_le_sqrt (p4Q2PZ37BKC_gram A ad hn x y)
  rw [Real.sqrt_sq_eq_abs] at b
  have c := (le_abs_self _).trans b
  dsimp only at c ⊢
  exact max_le_max (by linarith only [c]) le_rfl

theorem p4Q2PZ37BKC_nearFar {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (hn : ‖A‖ ≤ 1)
    (s : Finset ι) (v : ι → H) (C m a : ℝ) (hc : 0 ≤ C)
    (d : ι → ι → ℝ)
    (mix : ∀ i ∈ s, ∀ j ∈ s, -⟪v i,A (v j)⟫_ℝ ≤ C * Real.exp (-(m*a)*d i j)) :
    (∑ i ∈ s, ∑ j ∈ s, NegC ⟪v i,A (v j)⟫_ℝ) ≤
      ∑ i ∈ s, ∑ j ∈ s, min
        (max (Real.sqrt (DefC A (v i) (v i)*DefC A (v j) (v j)) - ⟪v i,v j⟫_ℝ) 0)
        (C * Real.exp (-(m*a)*d i j)) := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact le_min (p4Q2PZ37BKC_negative A ad hn _ _) (max_le (mix i hi j hj) (by positivity))

theorem p4Q2PZ37BKC_even {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (i j : ℕ) :
    ⟪(A^(2*i)) y,(A^2) ((A^(2*j)) y)⟫_ℝ = ‖(A^(i+j+1)) y‖^2 := by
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
    show i+j+1+(i+j+1) = 2*i+(2+2*j) by omega,pow_add A (2*i),pow_add A 2,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]

theorem p4Q2PZ37BKC_wilson {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H)
    (ad : A.adjoint = A)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (f : ℕ → D) (y : H) (rep : ∀ i, j (f i) = (A^(2*i)) y)
    (s : Finset ℕ) (q : ℕ → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i) :
    let K := fun i k => q i * (q k * PathOS(μ,(f i).val,(f k).val,2))
    (∀ i ∈ s, ∀ k ∈ s, K i k = q i*(q k*‖(A^(i+k+1)) y‖^2)) ∧
    (∑ i ∈ s, ∑ k ∈ s, NegC (K i k)) = 0 := by
  intro K
  have e (i k : ℕ) : K i k = q i*(q k*‖(A^(i+k+1)) y‖^2) := by
    unfold K
    rw [← mat,rep,rep,p4Q2PZ37BKC_even A ad]
  refine ⟨fun i _ k _ => e i k,Finset.sum_eq_zero ?_⟩
  intro i hi
  apply Finset.sum_eq_zero
  intro k hk
  rw [e]
  exact max_eq_right (neg_nonpos.mpr (mul_nonneg (hq i hi) (mul_nonneg (hq k hk) (sq_nonneg _))))

theorem p4Q2PZ37BKC_entropy {ι : Type} (s : Finset ι) (K : ι → ℝ)
    (Z : ℝ) (hz : 0 < Z) (total : ∑ i ∈ s, K i = Z) (nonneg : ∀ i ∈ s, 0 ≤ K i) :
    let J := s.filter (fun i => 0 < K i)
    let w := fun i => K i / Z
    (∀ i ∈ J, 0 < w i) ∧ (∑ i ∈ J, w i) = 1 ∧
    (∑ i ∈ J, w i * (-Real.log (K i) + Real.log (w i))) = -Real.log Z := by
  intro J w
  have pos (i : ι) (hi : i ∈ J) : 0 < K i := (Finset.mem_filter.mp hi).2
  have t : ∑ i ∈ J, K i = Z := by
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ s) ?_) total
    intro i hi no
    exact le_antisymm (le_of_not_gt fun h => no (Finset.mem_filter.mpr ⟨hi,h⟩)) (nonneg i hi)
  have prob : ∑ i ∈ J, w i = 1 := by
    unfold w
    rw [← Finset.sum_div,t,div_self hz.ne']
  refine ⟨fun i hi => div_pos (pos i hi) hz,prob,?_⟩
  calc
    _ = ∑ i ∈ J, w i * (-Real.log Z) := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold w
      rw [Real.log_div (pos i hi).ne' hz.ne']
      ring
    _ = _ := by rw [← Finset.sum_mul,prob,one_mul]

theorem p4Q2PZ37BKC_rate (a d Z : ℝ) (hz : Z ≤ 1) (loss : 1-Z ≤ a*d)
    (small : a*d ≤ 1/2) : 0 < Z ∧ 0 ≤ -Real.log Z ∧ -Real.log Z ≤ 2*a*d := by
  have p : 0 < Z := by linarith
  have t := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at t
  have h : Z⁻¹ ≤ 1+2*(1-Z) := by
    rw [← one_div,div_le_iff₀ p]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 2*Z-1 by linarith)]
  exact ⟨p,by linarith only [Real.log_le_sub_one_of_pos p,hz],by linarith only [t,h,loss]⟩

theorem p4Q2PZ37BKC_shift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (hn : ‖A‖ ≤ 1)
    (y : H) (unit : ‖y‖ = 1) (N : ℕ) (hN : 0 < N) (a d : ℝ)
    (small : a*d ≤ 1/2) (low : Real.exp (-(a*d)*(N:ℝ)) ≤ ‖(A^N) y‖^2) :
    let z := ‖(A^N) y‖⁻¹ • (A^N) y
    let Z := ⟪z,(A^2) z⟫_ℝ
    0 < Z ∧ 0 ≤ -Real.log Z ∧ -Real.log Z ≤ 2*a*d := by
  intro z Z
  obtain ⟨un,loss⟩ := p4Q2PZ37BKA_shift A ad y unit N hN a d low
  change ‖z‖ = 1 at un
  change 1-‖A z‖^2 ≤ a*d at loss
  have e : Z = ‖A z‖^2 := by
    have h := p4Q2PZ37BJW_move A ad z z 1
    rw [pow_one,real_inner_self_eq_norm_sq] at h
    exact h.symm
  rw [e]
  apply p4Q2PZ37BKC_rate a d _ _ loss small
  have b := A.le_opNorm z
  rw [un,mul_one] at b
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (b.trans hn) 2

local notation "RowC" => (fun {ι : Type} (r t : ℝ) (w : ι → ℝ) (i j : ι) =>
  r*((1-t)*w j + (if j = i then t else 0)))

theorem p4Q2PZ37BKC_channels {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (prob : ∑ i ∈ s, w i = 1) (pos : ∀ i ∈ s, 0 < w i)
    (r t : ℝ) (hr : 0 < r) (ht : 0 ≤ t) (hu : t < 1) (i : ι) (hi : i ∈ s) :
    (∀ j ∈ s, 0 < RowC r t w i j) ∧ (∑ j ∈ s, RowC r t w i j) = r := by
  constructor
  · intro j hj
    exact mul_pos hr (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu) (pos j hj))
      (by split <;> first | exact ht | exact le_rfl))
  · dsimp only
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,prob]
    simp only [Finset.sum_ite_eq',if_pos hi]
    ring

theorem p4Q2PZ37BKC_rankOne {ι : Type} (r : ℝ) (w : ι → ℝ)
    (i j k l : ι) :
    RowC r 0 w i j = r*w j ∧
    RowC r 0 w i j * RowC r 0 w k l = RowC r 0 w i l * RowC r 0 w k j := by
  simp only [ite_self,sub_zero,one_mul,add_zero]
  exact ⟨True.intro,mul_comm _ _⟩

theorem p4Q2PZ37BKC_iterate {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (unit : ‖y‖ = 1)
    (s : Finset ι) (T : ι → ι → ℝ) (r : ℝ) (hr : 0 < r)
    (low : r ≤ ⟪y,A y⟫_ℝ) (rows : ∀ i ∈ s, ∑ j ∈ s, T i j = r)
    (F : ℕ → ι → ℝ) (init : ∀ i ∈ s, F 0 i = 1)
    (step : ∀ n i, i ∈ s → F (n+1) i = ∑ j ∈ s, T i j * F n j)
    (N : ℕ) (i : ι) (hi : i ∈ s) :
    F (4*N) i = r^(4*N) ∧ F (4*N) i ≤ ‖((A^2)^N) y‖^2 := by
  have e (n : ℕ) : ∀ k ∈ s, F n k = r^n := by
    induction n with
    | zero => simpa using init
    | succ n ih =>
      intro k hk
      rw [step n k hk,pow_succ',← rows k hk,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => by rw [ih j hj,rows k hk]
  refine ⟨e _ i hi,?_⟩
  rw [e _ i hi,← pow_mul A,show 4*N = 2*(2*N) by omega,pow_mul r 2]
  exact p4Q2PZ37BKB_power A ad y unit r hr low (2*N)

theorem p4Q2PZ37BKC_fixed (a d r : ℝ) (hr : 0 < r) (tiny : a*d < 1-r) :
    a*d < -Real.log r := by
  linarith only [tiny,Real.log_le_sub_one_of_pos hr]

theorem p4Q2PZ37BKC_cancel (b : ℝ) (hb : 0 ≤ b) :
    NegC (-b) + NegC b = b := by
  dsimp only
  rw [neg_neg,max_eq_left hb,max_eq_right (neg_nonpos.mpr hb),add_zero]

theorem p4Q2PZ37BKC_decay {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (hn : ‖A‖ ≤ 1) (y : H)
    (n : ℕ) (h : 0 < n) : ‖(A^n) y‖^2 ≤ ⟪y,(A^2) y⟫_ℝ := by
  have t := (p4Q2PZ37BGC_time A ad hn y (fun i => ‖(A^i) y‖^2) (fun _ => rfl)).1
    (show 1 ≤ n from h)
  have u := p4Q2PZ37BJW_move A ad y y 1
  rw [real_inner_self_eq_norm_sq] at u
  change ‖(A^n) y‖^2 ≤ ‖(A^1) y‖^2 at t
  rw [u] at t
  exact t

theorem p4Q2PZ37BKC_mixture (a m s p : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : 0 < s) (hm : 0 ≤ m) (N : ℕ)
    (span : 4*a*m*N ≤ p*Real.log a⁻¹) :
    let C := fun n : ℕ => a^s * (Real.exp (-(a*m)))^(4*n) + (1-a^s)*(0:ℝ)^(4*n)
    C 0 = 1 ∧ a^(s+p) ≤ C N ∧ a^s * Real.exp (-(a*m)) ≤ a^s := by
  intro C
  refine ⟨?_,?_,?_⟩
  · simp only [C,mul_zero,pow_zero,mul_one]; ring
  · unfold C
    have t : a^s ≤ 1 := Real.rpow_le_one ha.le ha1 hs.le
    rw [Real.rpow_add ha]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr t) (by positivity)))
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos ha s).le
    rw [Real.rpow_def_of_pos ha,← Real.exp_nat_mul]
    rw [Real.log_inv] at span
    apply Real.exp_le_exp.mpr
    push_cast
    linarith only [span]
  · exact mul_le_of_le_one_right (Real.rpow_pos_of_pos ha s).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le hm)))

theorem p4Q2PZ37BKC_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (unit : ‖y‖ = 1)
    (a L c δ τ : ℝ) (ha : 0 < a) (hl : 0 ≤ L) (hc : 0 < c)
    (hd : 0 < δ) (ht : 0 ≤ τ) (N : ℕ) (span : 4*a*N ≤ τ)
    (low : Real.exp (-(a*L)) ≤ ⟪y,A y⟫_ℝ)
    (small : 4*L*a ≤ 1/2) (gap : c*a ≤ 1-‖A^2‖)
    (W : ℝ → ℝ) (tail : ∀ M : ℝ, 0 ≤ M →
      ‖((A^2)^N) y‖^2 ≤ W M + Real.exp (-δ*M)) :
    Real.exp (-δ*(Real.log (2/Real.exp (-L*τ))/δ)) ≤ Real.exp (-L*τ)/2 ∧
    Real.exp (-L*τ)/2 ≤ W (Real.log (2/Real.exp (-L*τ))/δ) ∧
    0 < ‖A^2‖ ∧ c/2 ≤ -Real.log ‖A^2‖/(2*a) ∧ -Real.log ‖A^2‖/(2*a) ≤ 4*L := by
  let b := Real.exp (-L*τ)
  let M := Real.log (2/b)/δ
  have hb : 0 < b := Real.exp_pos _
  have h1 : b ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) ht)
  have hm : 0 ≤ M := div_nonneg (Real.log_nonneg ((le_div_iff₀ hb).mpr (by linarith))) hd.le
  have e : Real.exp (-δ*M) = b/2 := by
    unfold M
    rw [neg_mul,show δ*(Real.log (2/b)/δ) = Real.log (2/b) by field_simp,
      Real.exp_neg,Real.exp_log (by positivity)]
    field_simp
  have lower : b ≤ ‖((A^2)^N) y‖^2 := by
    refine le_trans ?_ (p4Q2PZ37BKB_long A ad y unit a L low N)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left span hl]
  refine ⟨e.le,?_,p4Q2PZ37BKB_mass A ad y unit a L c ha hc.le low small gap⟩
  change b/2 ≤ W M
  linarith only [lower,tail M hm,e]

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_discriminant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_negative
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_nearFar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_channels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_rankOne
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_mixture
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKC_joint
