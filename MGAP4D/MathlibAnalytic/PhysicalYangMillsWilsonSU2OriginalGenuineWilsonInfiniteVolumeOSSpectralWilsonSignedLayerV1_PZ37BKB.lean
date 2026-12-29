import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonLongWindowV1_PZ37BKA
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

local notation "RootB" => ((0, ⟨(1,2), by decide⟩) : IP)
local notation "FaceB" => (fun (z : Site) (p : IP) => ((Prod.fst p + z,Prod.snd p) : IP))
local notation "HaarB" => p4Q2PZ37AYF_haar
local notation "AvB" => p4Q2PZ37AYF_average
local notation "FillB" => (fun (S : Finset IE) (e : Fin 2 ≃ ↥S) (p : G × G) (l : ↥S) =>
  ![Prod.fst p,Prod.snd p] (Equiv.symm e l))

theorem p4Q2PZ37BKB_root :
    (Inc {IR RootB 0}).card = 6 ∧ (Inc {IR RootB 2}).card = 6 ∧
    Inc {IR RootB 0} ∩ Inc {IR RootB 2} = {RootB} ∧
    (Inc (BlockZ RootB)).card = 11 := by
  decide +kernel

theorem p4Q2PZ37BKB_move (z : Site) (p : IP) (i : Fin 4) :
    IR (FaceB z p) i = ShiftE z (IR p i) := by
  have h (k : Fin 4) : integerHypercubicShift (p.1+z) k =
      integerHypercubicShift p.1 k + z := by
    unfold integerHypercubicShift
    abel
  fin_cases i
  · rfl
  · exact congrArg (fun t => (t,integerHypercubicPlaquetteSecondAxis p))
      (h (integerHypercubicPlaquetteFirstAxis p))
  · exact congrArg (fun t => (t,integerHypercubicPlaquetteFirstAxis p))
      (h (integerHypercubicPlaquetteSecondAxis p))
  · rfl

theorem p4Q2PZ37BKB_star (z : Site) (l : IE) :
    Inc {ShiftE z l} = (Inc {l}).image (FaceB z) := by
  ext p
  constructor
  · intro hp
    obtain ⟨k,hk,j,hj⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
    refine Finset.mem_image.mpr ⟨FaceB (-z) p,?_,?_⟩
    · refine (p4Q2PZ37AYE_incident_mem _ _).mpr ⟨l,Finset.mem_singleton_self _,j,?_⟩
      rw [p4Q2PZ37BKB_move,hj,Finset.mem_singleton.mp hk]
      simp
    · simp
  · intro hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k,hk,j,hj⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hq
    refine (p4Q2PZ37AYE_incident_mem _ _).mpr ⟨_,Finset.mem_singleton_self _,j,?_⟩
    rw [p4Q2PZ37BKB_move,hj,Finset.mem_singleton.mp hk]

theorem p4Q2PZ37BKB_incidence (z : Site) :
    (Inc {IR (FaceB z RootB) 0}).card = 6 ∧ (Inc {IR (FaceB z RootB) 2}).card = 6 ∧
    Inc {IR (FaceB z RootB) 0} ∩ Inc {IR (FaceB z RootB) 2} = {FaceB z RootB} := by
  have inj : Function.Injective (FaceB z) := by
    intro p q e
    have t := congrArg (FaceB (-z)) e
    simpa using t
  obtain ⟨a,b,c,_⟩ := p4Q2PZ37BKB_root
  rw [p4Q2PZ37BKB_move,p4Q2PZ37BKB_move,p4Q2PZ37BKB_star,p4Q2PZ37BKB_star,
    Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]
  refine ⟨a,b,?_⟩
  rw [← Finset.image_inter _ _ inj,c,Finset.image_singleton]

theorem p4Q2PZ37BKB_haar (S : Finset IE) (e : Fin 2 ≃ ↥S) :
    MeasurePreserving (FillB S e) DP (HaarB S) := by
  have a := MeasurePreserving.symm MeasurableEquiv.finTwoArrow
    (measurePreserving_finTwoArrow DH)
  have b := measurePreserving_arrowCongr' (fun _ : Fin 2 => DH) (fun _ : ↥S => DH)
    e (MeasurableEquiv.refl G) (fun _ => MeasurePreserving.id DH)
  exact b.comp a

theorem p4Q2PZ37BKB_average (S : Finset IE) (e : Fin 2 ≃ ↥S) (U : Cfg)
    (f : Cfg → ℝ) (cf : Continuous f) :
    AvB S f U = ∫ p, f (Patch S U (FillB S e p)) ∂DP := by
  have mp := p4Q2PZ37BKB_haar S e
  have hp : Continuous (Patch S U) :=
    (p4Q2PZ37AYF_patch_cont S).comp (continuous_const.prodMk continuous_id)
  have h := integral_map_of_stronglyMeasurable (μ := DP) mp.measurable
    (cf.comp hp).stronglyMeasurable
  rw [mp.map_eq] at h
  exact h

theorem p4Q2PZ37BKB_conditional (b : ℝ) (S : Finset IE) (e : Fin 2 ≃ ↥S)
    (U : Cfg) (f : Obs) :
    RefJ b S f U =
    (∫ p, f (Patch S U (FillB S e p))*IW b S (Patch S U (FillB S e p)) ∂DP) /
    (∫ p, IW b S (Patch S U (FillB S e p)) ∂DP) := by
  change (∫ V, f V ∂Single b S U) = _
  rw [p4Q2PZ37AYY_single_expectation b S U _ f.continuous]
  unfold p4Q2PZ37AYF_conditional
  have w := p4Q2PZ37AYF_weight_cont b S
  rw [p4Q2PZ37BKB_average S e U (fun V => f V * IW b S V) (f.continuous.mul w),p4Q2PZ37BKB_average S e U _ w]

local notation "PlusB" => (fun (x : ℝ) => max x 0)
local notation "MinusB" => (fun (x : ℝ) => max (-x) 0)
local notation "LayerB" => (fun (μ : Measure Cfg) (f g : Obs) => PathOS(μ,f,g,1))

theorem p4Q2PZ37BKB_split (x : ℝ) :
    0 ≤ PlusB x ∧ 0 ≤ MinusB x ∧ PlusB x - MinusB x = x ∧
      PlusB x * MinusB x = 0 := by
  dsimp only
  rcases le_total 0 x with h | h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    exact ⟨h,le_rfl,sub_zero _,mul_zero _⟩
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    exact ⟨le_rfl,neg_nonneg.mpr h,by abel,zero_mul _⟩

theorem p4Q2PZ37BKB_layer {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (s : Finset ι) (w : ι → ℝ) (f : ι → D) (Ω : H)
    (center : ∀ i ∈ s, ⟪Ω,j (f i)⟫_ℝ = 0) :
    let y := ∑ i ∈ s, w i • j (f i)
    let K := fun i k => w i * (w k * LayerB μ (f i).val (f k).val)
    ⟪Ω,y⟫_ℝ = 0 ∧ ⟪y,A y⟫_ℝ =
      (∑ i ∈ s, ∑ k ∈ s, PlusB (K i k)) - (∑ i ∈ s, ∑ k ∈ s, MinusB (K i k)) := by
  intro y K
  obtain ⟨o,e⟩ := p4Q2PZ37BFO_average s w (fun i => j (f i)) Ω A center
  refine ⟨o,?_⟩
  have r := e 1
  rw [pow_one] at r
  refine r.trans ?_
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have h := mat (f i) (f k) 1
  rw [pow_one] at h
  rw [h]
  exact (p4Q2PZ37BKB_split (K i k)).2.2.1.symm

theorem p4Q2PZ37BKB_compare {ι : Type} (s : Finset ι) (K : ι → ι → ℝ)
    (w cost : ι × ι → ℝ) (L R : ℝ)
    (good : Finset (ι × ι)) (sub : good ⊆ s ×ˢ s)
    (pos : ∀ i ∈ good, 0 < w i) (prob : ∑ i ∈ good, w i = 1)
    (budget : (∑ i ∈ good, w i * (cost i + Real.log (w i))) ≤ L)
    (minor : ∀ i ∈ good, Real.exp (-(cost i)) ≤ K i.1 i.2)
    (leak : (∑ i ∈ s, ∑ k ∈ s, MinusB (K i k)) ≤ R) :
    Real.exp (-L)-R ≤
      (∑ i ∈ s, ∑ k ∈ s, PlusB (K i k)) - (∑ i ∈ s, ∑ k ∈ s, MinusB (K i k)) := by
  refine sub_le_sub ?_ leak
  have t := p4Q2PZ37BKA_entropy good w cost pos prob L budget
  let P := fun i : ι × ι => PlusB (K i.1 i.2)
  have u : (∑ i ∈ good, Real.exp (-(cost i))) ≤ ∑ i ∈ good, P i :=
    Finset.sum_le_sum fun i hi => (minor i hi).trans (le_max_left _ _)
  have v : (∑ i ∈ good, P i) ≤ ∑ i ∈ s ×ˢ s, P i :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _)
  rw [Finset.sum_product] at v
  exact t.trans (u.trans v)

theorem p4Q2PZ37BKB_budget {ι : Type} (s : Finset ι) (K : ι → ι → ℝ)
    (err : ι → ι → ℝ) (R : ℝ)
    (lo : ∀ i ∈ s, ∀ k ∈ s, -err i k ≤ K i k)
    (pos : ∀ i ∈ s, ∀ k ∈ s, 0 ≤ err i k)
    (total : (∑ i ∈ s, ∑ k ∈ s, err i k) ≤ R) :
    (∑ i ∈ s, ∑ k ∈ s, MinusB (K i k)) ≤ R := by
  refine le_trans (Finset.sum_le_sum ?_) total
  intro i hi
  apply Finset.sum_le_sum
  intro k hk
  exact max_le (by linarith only [lo i hi k hk]) (pos i hi k hk)

theorem p4Q2PZ37BKB_power {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (unit : ‖y‖ = 1)
    (r : ℝ) (hr : 0 < r) (low : r ≤ ⟪y,A y⟫_ℝ) (n : ℕ) :
    (r^2)^n ≤ ‖(A^n) y‖^2 := by
  let C := fun k : ℕ => ‖(A^k) y‖^2
  have c0 : C 0 = 1 := by simp [C,unit]
  have e := low.trans ((le_abs_self _).trans (abs_real_inner_le_norm y (A y)))
  rw [unit,one_mul] at e
  have c1 : r^2 ≤ C 1 := by
    simpa [C] using pow_le_pow_left₀ hr.le e 2
  obtain ⟨pos,rat⟩ := p4Q2PZ37BGB_ratio C (by rw [c0]; exact one_pos)
    ((sq_pos_of_pos hr).trans_le c1) (p4Q2PZ37BGB_moments A ad y C (fun _ => rfl))
  have u (k : ℕ) : r^2 ≤ C (k+1)/C k := by
    induction k with
    | zero => simpa only [c0,div_one] using c1
    | succ k ih => exact ih.trans (rat k)
  change (r^2)^n ≤ C n
  induction n with
  | zero => rw [pow_zero,c0]
  | succ k ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans ((le_div_iff₀ (pos k)).mp (u k))

theorem p4Q2PZ37BKB_long {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (unit : ‖y‖ = 1)
    (a L : ℝ) (low : Real.exp (-(a*L)) ≤ ⟪y,A y⟫_ℝ) (N : ℕ) :
    Real.exp (-(a*(4*L))*(N:ℝ)) ≤ ‖((A^2)^N) y‖^2 := by
  rw [← pow_mul]
  have e := p4Q2PZ37BKB_power A ad y unit _ (Real.exp_pos _) low (2*N)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul] at e
  refine le_trans ?_ e
  apply Real.exp_le_exp.mpr
  push_cast
  exact le_of_eq (by ring)

theorem p4Q2PZ37BKB_polynomial {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (unit : ‖y‖ = 1)
    (a L p : ℝ) (ha : 0 < a) (low : Real.exp (-(a*L)) ≤ ⟪y,A y⟫_ℝ)
    (N : ℕ) (span : 4*a*L*N ≤ p*Real.log a⁻¹) :
    a^p ≤ ‖((A^2)^N) y‖^2 := by
  refine le_trans ?_ (p4Q2PZ37BKB_long A ad y unit a L low N)
  rw [Real.rpow_def_of_pos ha]
  rw [Real.log_inv] at span
  exact Real.exp_le_exp.mpr (by linarith only [span])

theorem p4Q2PZ37BKB_wilson {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H)
    (ad : A.adjoint = A)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (s : Finset ι) (q : ι → ℝ) (f : ι → D) (Ω : H)
    (center : ∀ i ∈ s, ⟪Ω,j (f i)⟫_ℝ = 0)
    (unit : ‖∑ i ∈ s, q i • j (f i)‖ = 1)
    (good : Finset (ι × ι)) (sub : good ⊆ s ×ˢ s)
    (w cost : ι × ι → ℝ) (pos : ∀ i ∈ good, 0 < w i) (prob : ∑ i ∈ good, w i = 1)
    (a L R d p : ℝ) (ha : 0 < a)
    (budget : (∑ i ∈ good, w i * (cost i + Real.log (w i))) ≤ L)
    (minor : ∀ i ∈ good, Real.exp (-(cost i)) ≤
      q i.1 * (q i.2 * LayerB μ (f i.1).val (f i.2).val))
    (leak : (∑ i ∈ s, ∑ k ∈ s, MinusB (q i * (q k * LayerB μ (f i).val (f k).val))) ≤ R)
    (margin : Real.exp (-(a*d)) ≤ Real.exp (-L)-R)
    (N : ℕ) (span : 4*a*d*N ≤ p*Real.log a⁻¹) :
    let y := ∑ i ∈ s, q i • j (f i)
    ⟪Ω,y⟫_ℝ = 0 ∧ a^p ≤ ‖((A^2)^N) y‖^2 := by
  intro y
  obtain ⟨o,e⟩ := p4Q2PZ37BKB_layer μ D j A mat s q f Ω center
  refine ⟨o,p4Q2PZ37BKB_polynomial A ad y unit a d p ha ?_ N span⟩
  unfold y
  rw [e]
  exact margin.trans (p4Q2PZ37BKB_compare s
    (fun i k => q i * (q k * LayerB μ (f i).val (f k).val)) w cost L R good sub pos prob budget minor leak)

local notation "PosB" => (Fin 3 → ℤ)

theorem p4Q2PZ37BKB_spatial (s : Finset PosB) (a A m C : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (hc : 0 ≤ C)
    (K : PosB → PosB → ℝ) (sym : ∀ i j, K i j = K j i)
    (env : ∀ i ∈ s, ∀ l ∈ s, -K i l ≤ C * Real.exp (-(m*a) *
      (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs)))
    (q : PosB → ℝ) (pos : ∀ i ∈ s, 0 ≤ q i) :
    (∑ i ∈ s, ∑ j ∈ s, MinusB (q i * (q j * K i j))) ≤
      C/a^3*(A+2/m)^3*(∑ i ∈ s, (q i)^2) := by
  let R := fun i j => MinusB (K i j)
  have r (i j : PosB) : R i j = R j i := by unfold R; rw [sym i j]
  have e := p4Q2PZ37BJZ_rows s a A m C ha haA hm hc R r (by
    intro i hi j hj
    rw [abs_of_nonneg (show 0 ≤ R i j from le_max_right _ _)]
    exact max_le (env i hi j hj) (by positivity)) q
  refine le_trans ?_ e
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  apply max_le
  · rw [← mul_assoc,← mul_neg]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (pos i hi) (pos j hj))
  · exact mul_nonneg (mul_nonneg (pos i hi) (pos j hj)) (le_max_right _ _)

theorem p4Q2PZ37BKB_bands (a C : ℕ → ℝ) (W : ℕ → ℝ → ℝ) (k t : ℝ)
    (ha : ∀ n, 0 < a n) (lim : Tendsto a atTop (𝓝 0)) (hk : 0 < k) (ht : 0 ≤ t)
    (bounds : ∀ M : ℝ, 0 ≤ M → ∀ᶠ n in atTop,
      (a n)^(t*M)*W n M ≤ C n ∧ C n ≤ W n M + (a n)^(k*M)) :
    (∃ p c : ℝ, 0 ≤ p ∧ 0 < c ∧ ∀ᶠ n in atTop, c*(a n)^p ≤ C n) ↔
    (∃ M p c : ℝ, 0 ≤ M ∧ 0 ≤ p ∧ 0 < c ∧ ∀ᶠ n in atTop, c*(a n)^p ≤ W n M) := by
  constructor
  · rintro ⟨p,c,hp,hc,h⟩
    let M := (p+1)/k
    have hm : 0 ≤ M := by unfold M; positivity
    have e : k*M = p+1 := by unfold M; field_simp
    refine ⟨M,p,c/2,hm,hp,by positivity,?_⟩
    filter_upwards [h,bounds M hm,lim.eventually (Iio_mem_nhds (by positivity : 0 < c/2))] with n l b u
    have v := b.2
    rw [e,Real.rpow_add (ha n),Real.rpow_one] at v
    have g : a n < c/2 := u
    linarith only [l,v,mul_le_mul_of_nonneg_left g.le (Real.rpow_pos_of_pos (ha n) p).le]
  · rintro ⟨M,p,c,hm,hp,hc,h⟩
    refine ⟨t*M+p,c,by positivity,hc,?_⟩
    filter_upwards [h,bounds M hm] with n l b
    rw [Real.rpow_add (ha n)]
    refine le_trans ?_ b.1
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left l (Real.rpow_pos_of_pos (ha n) _).le

theorem p4Q2PZ37BKB_margin (a L R d b : ℝ) (ha : 0 < a) (sum : 0 ≤ d+b)
    (small : 2*a*(d+b) ≤ 1) (energy : L ≤ a*d) (negative : R ≤ a*b) :
    Real.exp (-(a*(2*(d+b)))) ≤ Real.exp (-L)-R := by
  have t := p4Q2PZ37BGB_rate a (d+b) 1 1 one_pos ha sum small le_rfl
  rw [show -(a*(2*(d+b))) = -(d+b)*(2*a) by ring]
  linarith only [t,energy,negative,Real.add_one_le_exp (-L)]

theorem p4Q2PZ37BKB_mass {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A)
    (y : H) (unit : ‖y‖ = 1) (a L c : ℝ) (ha : 0 < a) (hc : 0 ≤ c)
    (low : Real.exp (-(a*L)) ≤ ⟪y,A y⟫_ℝ)
    (small : 4*L*a ≤ 1/2) (gap : c*a ≤ 1-‖A^2‖) :
    0 < ‖A^2‖ ∧ c/2 ≤ -Real.log ‖A^2‖/(2*a) ∧ -Real.log ‖A^2‖/(2*a) ≤ 4*L := by
  have ad2 : (A^2).adjoint = A^2 := by
    rw [sq]
    change (A.comp A).adjoint = A.comp A
    rw [ContinuousLinearMap.adjoint_comp,ad]
  exact p4Q2PZ37BKA_mass (A^2) ad2 y unit 1 Nat.one_pos a (4*L) c ha hc
    (p4Q2PZ37BKB_long A ad y unit a L low 1) small gap

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_root
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_move
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_star
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_incidence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_conditional
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_long
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_polynomial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_spatial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_bands
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_margin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKB_mass
