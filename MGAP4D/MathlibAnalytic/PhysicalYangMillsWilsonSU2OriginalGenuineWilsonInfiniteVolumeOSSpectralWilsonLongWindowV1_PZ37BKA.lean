import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBlockSeparationV1_PZ37BJZ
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

local notation "SwapK" => (fun (B D : G) =>
  Prod.map (fun X : G => X*B) (fun Y : G => Y⁻¹*D⁻¹))
local notation "RawK" => (fun (B D : G) (u v : Fin 5 → G) (b : ℝ) (p : G × G) =>
  b*(chi (Prod.fst p*B*(Prod.snd p)⁻¹*D⁻¹) + PY u (Prod.fst p) + PY v ((Prod.snd p)⁻¹)))
local notation "TestK" => (fun (B D : G) (q : ℝ) (f g : G → ℝ) (p : G × G) =>
  q*chi (Prod.fst p*B*(Prod.snd p)⁻¹*D⁻¹) + f (Prod.fst p) + g (Prod.snd p))
local notation "LiftK" => (fun (B : G) (u : Fin 5 → G) (i : Fin 5) => B⁻¹*u i)

theorem p4Q2PZ37BKA_haar (B D : G) : MeasurePreserving (SwapK B D) DP DP := by
  have a : MeasurePreserving (fun X : G => X*B) DH DH := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 B
  have c : MeasurePreserving (fun Y : G => Y*D⁻¹) DH DH := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 D⁻¹
  have d : MeasurePreserving (fun Y : G => Y⁻¹*D⁻¹) DH DH :=
    c.comp (normalizedCompactHaar_measurePreserving_inv G)
  refine ⟨a.measurable.prodMap d.measurable,?_⟩
  rw [← Measure.map_prod_map _ _ a.measurable d.measurable,a.map_eq,d.map_eq]

theorem p4Q2PZ37BKA_chart (B D : G) (u v : Fin 5 → G) (b q : ℝ)
    (f g : G → ℝ) (p : G × G) :
    LY (LiftK B u) (LiftK D⁻¹ v) b (SwapK B D p) = RawK B D u v b p ∧
    FY q (fun x => f (x*B⁻¹)) (fun y => g ((y*D)⁻¹)) (SwapK B D p) = TestK B D q f g p := by
  rcases p with ⟨X,Y⟩
  have e (x t : G) (w : Fin 5 → G) : (∑ i, chi (x*t*(t⁻¹*w i))) = ∑ i, chi (x*w i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg chi (show x*t*(t⁻¹*w i) = x*w i by group)
  dsimp only [Prod.map]
  rw [e X B u,e Y⁻¹ D⁻¹ v,← mul_assoc (X*B) Y⁻¹ D⁻¹,
    show X*B*B⁻¹ = X by group,show (Y⁻¹*D⁻¹*D)⁻¹ = Y by group]
  exact ⟨rfl,rfl⟩

theorem p4Q2PZ37BKA_pull (B D : G) (J : G × G → ℝ) (cj : Continuous J) :
    (∫ p, J (SwapK B D p) ∂DP) = ∫ p, J p ∂DP := by
  have ht := p4Q2PZ37BKA_haar B D
  have e := integral_map_of_stronglyMeasurable (μ := DP) ht.measurable cj.stronglyMeasurable
  rw [ht.map_eq] at e
  exact e.symm

theorem p4Q2PZ37BKA_pair (B D : G) (u v : Fin 5 → G) (b q : ℝ)
    (f g : G → ℝ) (cf : Continuous f) (cg : Continuous g) :
    q^2*(∫ p, Real.exp (RawK B D u v b p) ∂DP) ≤
    18*(1+864*|b|)^2*(∫ p, (TestK B D q f g p)^2*Real.exp (RawK B D u v b p) ∂DP) := by
  let l := LY (LiftK B u) (LiftK D⁻¹ v) b
  let h := FY q (fun x => f (x*B⁻¹)) (fun y => g ((y*D)⁻¹))
  have ca : Continuous (fun x => f (x*B⁻¹)) := cf.comp (continuous_id.mul continuous_const)
  have cd : Continuous (fun y => g ((y*D)⁻¹)) := cg.comp (continuous_id.mul continuous_const).inv
  have cp (m : Fin 5 → G) : Continuous (PY m) :=
    continuous_finset_sum _ fun _ _ => p4Q2PZ37AWJ_char_cont.comp (continuous_id.mul continuous_const)
  have cc : Continuous (fun p : G × G => chi (p.1*p.2)) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_fst.mul continuous_snd)
  have cl : Continuous l :=
    continuous_const.mul ((cc.add ((cp _).comp continuous_fst)).add ((cp _).comp continuous_snd))
  have ch : Continuous h :=
    (((continuous_const.mul cc).add (ca.comp continuous_fst)).add (cd.comp continuous_snd))
  have w := p4Q2PZ37BJY_local (LiftK B u) (LiftK D⁻¹ v) b q _ _ ca cd
  have e := p4Q2PZ37BKA_chart B D u v b q f g
  have z := p4Q2PZ37BKA_pull B D (fun p => Real.exp (l p)) cl.rexp
  have m := p4Q2PZ37BKA_pull B D (fun p => (h p)^2*Real.exp (l p)) ((ch.pow 2).mul cl.rexp)
  simp only [l,fun p => (e p).1] at z
  simp only [l,h,fun p => (e p).1,fun p => (e p).2] at m
  rw [z,m]
  exact w

theorem p4Q2PZ37BKA_cost (b q : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset IE) (hi : SK b S ∘ₘ μ = μ) (R : Obs)
    (raw : ∀ U : Cfg, ∃ (B D : G) (u v : Fin 5 → G) (f g : G → ℝ), Continuous f ∧ Continuous g ∧
      0 < (∫ p, Real.exp (RawK B D u v b p) ∂DP) ∧
      RefJ b S (R*R) U * (∫ p, Real.exp (RawK B D u v b p) ∂DP) =
        ∫ p, (TestK B D q f g p)^2 * Real.exp (RawK B D u v b p) ∂DP) :
    q^2 ≤ 18*(1+864*|b|)^2*‖I2[μ] R‖^2 := by
  have low (U : Cfg) : q^2 ≤ 18*(1+864*|b|)^2 * RefJ b S (R*R) U := by
    obtain ⟨B,D,u,v,f,g,cf,cg,hz,h⟩ := raw U
    apply le_of_mul_le_mul_right _ hz
    rw [mul_assoc,h]
    exact p4Q2PZ37BKA_pair B D u v b q f g cf cg
  have m := p4Q2PZ37BJA_refresh b μ S hi (fun _ => 1) measurable_const
    (integrable_const _) (fun _ _ _ => rfl) (R*R)
  simp only [one_mul,ContinuousMap.mul_apply] at m
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner,m,← integral_const_mul]
  have it := (p4Q2PZ37AZF_refresh_cont b S (R*R) (R*R).continuous).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  simpa using integral_mono (integrable_const (q^2)) (it.const_mul (18*(1+864*|b|)^2)) low

theorem p4Q2PZ37BKA_entropy {ι : Type} (s : Finset ι) (w cost : ι → ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1) (L : ℝ)
    (budget : (∑ i ∈ s, w i*(cost i + Real.log (w i))) ≤ L) :
    Real.exp (-L) ≤ ∑ i ∈ s, Real.exp (-(cost i)) := by
  have step (i : ι) (hi : i ∈ s) :
      Real.exp (-L)*((1+L)*w i - w i*(cost i + Real.log (w i))) ≤ Real.exp (-(cost i)) := by
    have h := (p4Q2PZ37BJY_entropy (Real.log (w i) + -L) (-(cost i))).1
    rw [Real.exp_add,Real.exp_log (pos i hi)] at h
    linarith only [h]
  have t := Finset.sum_le_sum step
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum,prob] at t
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left budget (Real.exp_pos (-L)).le]) t

theorem p4Q2PZ37BKA_signed {ι : Type} (s : Finset ι) (w cost : ι → ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1) (L C bad : ℝ)
    (budget : (∑ i ∈ s, w i*(cost i + Real.log (w i))) ≤ L)
    (paths : (∑ i ∈ s, Real.exp (-(cost i))) ≤ C + bad)
    (leak : bad ≤ Real.exp (-L)/2) : Real.exp (-L)/2 ≤ C := by
  linarith only [p4Q2PZ37BKA_entropy s w cost pos prob L budget,paths,leak]

theorem p4Q2PZ37BKA_rows {ι : Type} (s : Finset ι) (K : ι → ι → ℝ)
    (w cost : ι → ι → ℝ) (L : ℝ)
    (pos : ∀ i ∈ s, ∀ j ∈ s, 0 < w i j)
    (prob : ∀ i ∈ s, ∑ j ∈ s, w i j = 1)
    (budget : ∀ i ∈ s, (∑ j ∈ s, w i j*(cost i j + Real.log (w i j))) ≤ L)
    (minor : ∀ i ∈ s, ∀ j ∈ s, Real.exp (-(cost i j)) ≤ K i j)
    (F : ℕ → ι → ℝ) (b : ℝ) (hb : 0 ≤ b) (start : ∀ i ∈ s, b ≤ F 0 i)
    (step : ∀ n i, i ∈ s → (∑ j ∈ s, K i j * F n j) ≤ F (n+1) i)
    (n : ℕ) : ∀ i ∈ s, Real.exp (-L*(n:ℝ))*b ≤ F n i := by
  induction n with
  | zero => simpa using start
  | succ n ih =>
    intro i hi
    have r := (p4Q2PZ37BKA_entropy s (w i) (cost i) (pos i hi) (prob i hi) L
      (budget i hi)).trans (Finset.sum_le_sum (minor i hi))
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add,mul_comm (Real.exp (-L*(n:ℝ))),mul_assoc]
    refine (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ Real.exp (-L*(n:ℝ))*b)).trans ?_
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (ih j hj)
      ((Real.exp_pos _).le.trans (minor i hi j hj)))).trans (step n i hi)

theorem p4Q2PZ37BKA_endpoint (C : ℕ → ℝ) (unit : C 0 = 1)
    (nonneg : ∀ n, 0 ≤ C n) (conv : ∀ n, C (n+1)^2 ≤ C n*C (n+2))
    (r : ℝ) (hr : 0 < r) (N : ℕ) (hn : 0 < N) (low : r^N ≤ C N) :
    r*C N ≤ C (N+1) := by
  have prev (k : ℕ) (bad : C (k+2) < r*C (k+1)) : C (k+1) < r*C k := by
    have pos : 0 < C (k+1) := by
      by_contra! h
      exact bad.not_ge ((mul_nonpos_of_nonneg_of_nonpos hr.le h).trans (nonneg _))
    have pk : 0 < C k := by
      by_contra! hk
      exact (sq_pos_of_pos pos).not_ge ((conv k).trans
        (mul_nonpos_of_nonpos_of_nonneg hk (nonneg _)))
    have z := mul_lt_mul_of_pos_left bad pk
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith only [conv k,z]
  have aux (k : ℕ) (bad : C (k+1) < r*C k) : C (k+1) < r^(k+1) := by
    induction k with
    | zero => simpa [unit] using bad
    | succ k ih =>
      rw [pow_succ' r (k+1)]
      exact bad.trans (mul_lt_mul_of_pos_left (ih (prev k bad)) hr)
  by_contra! h
  cases N with
  | zero => omega
  | succ k => exact (aux k (prev k h)).not_ge low

local notation "ShiftK" => (fun {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (U : E →L[ℝ] E) (y : E) (n : ℕ) => ‖(U^n) y‖⁻¹ • (U^n) y)

theorem p4Q2PZ37BKA_shift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (y : E) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (a D : ℝ)
    (low : Real.exp (-(a*D)*(N:ℝ)) ≤ ‖(U^N) y‖^2) :
    ‖ShiftK U y N‖ = 1 ∧ 1-‖U (ShiftK U y N)‖^2 ≤ a*D := by
  let C := fun k : ℕ => ‖(U^k) y‖^2
  have init : C 0 = 1 := by simp [C,unit]
  have l : Real.exp (-(a*D))^N ≤ C N := by
    rw [← Real.exp_nat_mul,mul_comm]
    exact low
  have e := p4Q2PZ37BKA_endpoint C init (fun _ => sq_nonneg _)
    (p4Q2PZ37BGB_moments U ad y C (fun _ => rfl)) _ (Real.exp_pos _) N hn l
  have pos : 0 < ‖(U^N) y‖ := by
    by_contra! h
    have t := le_antisymm h (norm_nonneg _)
    rw [t] at low
    linarith only [low,Real.exp_pos (-(a*D)*(N:ℝ))]
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  · have t : 1-a*D ≤ Real.exp (-(a*D)) := by linarith only [Real.add_one_le_exp (-(a*D))]
    have h := (mul_le_mul_of_nonneg_right t (show 0 ≤ C N from sq_nonneg _)).trans e
    change (1-a*D)*‖(U^N) y‖^2 ≤ ‖(U^(N+1)) y‖^2 at h
    rw [pow_succ' U N,ContinuousLinearMap.mul_apply] at h
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),mul_pow,inv_pow,inv_mul_eq_div]
    linarith only [(le_div_iff₀ (sq_pos_of_pos pos)).mpr h]

theorem p4Q2PZ37BKA_poly {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (y : E) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (a p k : ℝ) (ha : 0 < a) (hp : 0 ≤ p) (hk : 0 < k)
    (span : k*Real.log a⁻¹ ≤ a*N) (low : a^p ≤ ‖(U^N) y‖^2) :
    ‖ShiftK U y N‖ = 1 ∧ 1-‖U (ShiftK U y N)‖^2 ≤ a*(p/k) := by
  apply p4Q2PZ37BKA_shift U ad y unit N hn a (p/k)
  apply le_trans _ low
  rw [Real.rpow_def_of_pos ha]
  apply Real.exp_le_exp.mpr
  rw [Real.log_inv] at span
  have e := mul_le_mul_of_nonneg_right span hp
  field_simp
  linarith only [e]

theorem p4Q2PZ37BKA_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (hn : ‖U‖ ≤ 1) (y : E) (unit : ‖y‖ = 1)
    (N : ℕ) (hN : 0 < N) (a D : ℝ) (ha : 0 < a) (hd : 0 ≤ D)
    (low : Real.exp (-(a*D)*(N:ℝ)) ≤ ‖(U^N) y‖^2)
    (V : Submodule ℝ E) (hv : ShiftK U y N ∈ V) (x : E) (hx : x ∈ V)
    (normal : ∀ v ∈ V, a*⟪ShiftK U y N,v⟫_ℝ = (1+a)*⟪x,v⟫_ℝ - ⟪U x,U v⟫_ℝ) :
    1/(1+D) ≤ ⟪ShiftK U y N,x⟫_ℝ := by
  obtain ⟨un,loss⟩ := p4Q2PZ37BKA_shift U ad y unit N hN a D low
  have h := p4Q2PZ37BJX_detect U hn a ha V _ x hx normal (ShiftK U y N) hv 1 1 D
    (by positivity) (by rw [real_inner_self_eq_norm_sq,un]; norm_num) zero_le_one
    (by rw [un]; norm_num) (by rw [un,one_pow]; exact loss)
  simpa only [one_pow] using h

theorem p4Q2PZ37BKA_branches {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (y : E) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (a D : ℝ)
    (s : Finset ι) (w cost : ι → ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1) (L bad : ℝ)
    (budget : (∑ i ∈ s, w i*(cost i + Real.log (w i))) ≤ L)
    (paths : (∑ i ∈ s, Real.exp (-(cost i))) ≤ ⟪y,(U^(N+N)) y⟫_ℝ + bad)
    (leak : bad ≤ Real.exp (-L)/2) (span : L + Real.log 2 ≤ a*D*N) :
    ‖ShiftK U y N‖ = 1 ∧ 1-‖U (ShiftK U y N)‖^2 ≤ a*D := by
  rw [← p4Q2PZ37BJW_move U ad,real_inner_self_eq_norm_sq] at paths
  apply p4Q2PZ37BKA_shift U ad y unit N hn a D
  refine le_trans ?_ (p4Q2PZ37BKA_signed s w cost pos prob L _ bad budget paths leak)
  have eq : Real.exp (-L)/2 = Real.exp (-L - Real.log 2) := by
    rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [eq]
  exact Real.exp_le_exp.mpr (by linarith only [span])

theorem p4Q2PZ37BKA_local {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E →L[ℝ] E) (hn : ‖U‖ ≤ 1) (z v : E) (a D M : ℝ)
    (loss : ‖z‖^2-‖U z‖^2 ≤ a*D) (approx : ‖v-z‖^2 ≤ a*M) :
    ‖v‖^2-‖U v‖^2 ≤ a*(2*D+2*M) := by
  let e := v-z
  have ve : v = z+e := by dsimp [e]; abel
  have c := (U.le_opNorm (z-e)).trans (mul_le_of_le_one_left (norm_nonneg _) hn)
  have h := pow_le_pow_left₀ (norm_nonneg _) c 2
  rw [map_sub,norm_sub_sq_real,norm_sub_sq_real] at h
  change ‖e‖^2 ≤ a*M at approx
  rw [ve,map_add,norm_add_sq_real,norm_add_sq_real]
  linarith only [loss,approx,h,sq_nonneg ‖U e‖]

theorem p4Q2PZ37BKA_hit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z v y : E) (h d : ℝ) (hit : h ≤ ⟪y,z⟫_ℝ) (err : ‖y‖*‖v-z‖ ≤ d) :
    h-d ≤ ⟪y,v⟫_ℝ := by
  have e := (abs_real_inner_le_norm y (v-z)).trans err
  rw [inner_sub_right] at e
  linarith only [hit,(abs_le.mp e).1]

theorem p4Q2PZ37BKA_mass {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U) (y : E) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (a D c : ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (low : Real.exp (-(a*D)*(N:ℝ)) ≤ ‖(U^N) y‖^2)
    (small : D*a ≤ 1/2) (gap : c*a ≤ 1-‖U‖) :
    0 < ‖U‖ ∧ c/2 ≤ -Real.log ‖U‖/(2*a) ∧ -Real.log ‖U‖/(2*a) ≤ D := by
  obtain ⟨un,h⟩ := p4Q2PZ37BKA_shift U ad y unit N hn a D low
  have e := U.le_opNorm (ShiftK U y N)
  rw [un,mul_one] at e
  have b : ‖U‖ ≤ 1 := by linarith only [gap,mul_nonneg hc ha.le]
  apply p4Q2PZ37BJU_reverse _ a c D ha hc small gap
  have t := pow_le_pow_left₀ (norm_nonneg _) e 2
  nlinarith only [h,t,mul_nonneg (norm_nonneg U) (sub_nonneg.mpr b)]

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_chart
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_signed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_poly
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_test
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_branches
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_hit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKA_mass
