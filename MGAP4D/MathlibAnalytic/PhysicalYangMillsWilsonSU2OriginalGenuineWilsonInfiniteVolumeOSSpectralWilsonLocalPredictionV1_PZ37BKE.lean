import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTimeWindowV1_PZ37BKD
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

local notation "RawK" => (fun (B D : G) (u v : Fin 5 → G) (b : ℝ) (p : G × G) =>
  b*(chi (Prod.fst p*B*(Prod.snd p)⁻¹*D⁻¹) + PY u (Prod.fst p) + PY v ((Prod.snd p)⁻¹)))
local notation "TestK" => (fun (B D : G) (q : ℝ) (f g : G → ℝ) (p : G × G) =>
  q*chi (Prod.fst p*B*(Prod.snd p)⁻¹*D⁻¹) + f (Prod.fst p) + g (Prod.snd p))

local notation "PosZ" => (Fin 3 → ℤ)
local notation "DistE" => (fun (i l : PosZ) =>
  (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))
local notation "Chord" => (fun (g h : G) => Real.sqrt (2 - 2 * chi (g⁻¹*h)))

theorem p4Q2PZ37BKE_variance (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : Cfg → Cfg)
    (ht : MeasurePreserving T μ μ) (c : ℝ) :
    0 < ∫ U, (LoopY (T U) - c)^2 ∂μ := by
  obtain ⟨hc,_,_⟩ := p4Q2PZ37BCO_observable (Face SqFace)
  have ct : Continuous (fun U : Cfg => (LoopY U - c)^2) := (hc.sub continuous_const).pow 2
  have e := integral_map_of_stronglyMeasurable (μ := μ) ht.measurable ct.stronglyMeasurable
  rw [ht.map_eq] at e
  exact (p4Q2PZ37BCU_variance b μ hi c).trans_eq e

theorem p4Q2PZ37BKE_link (x y u v : G) :
    (chi (x*u*y) - chi (x*v*y))^2 ≤ 2*(1-chi (u⁻¹*v)) := by
  rw [p4Q2PZ37BJY_cyc (x*u) y,p4Q2PZ37BJY_cyc (x*v) y,
    ← mul_assoc,← mul_assoc y x v,← p4Q2PZ37BIB_chord]
  simpa only [sq_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (p4Q2PZ37BGL_chord u v (y*x)) 2

theorem p4Q2PZ37BKE_square (x y u v a b c d : G) :
    (chi (x*y*u*v) - chi (a*b*c*d))^2 ≤
      8*((1-chi (x⁻¹*a)) + (1-chi (y⁻¹*b)) + (1-chi (u⁻¹*c)) + (1-chi (v⁻¹*d))) := by
  have p := p4Q2PZ37BKE_link 1 (y*u*v) x a
  have q := p4Q2PZ37BKE_link a (u*v) y b
  have r := p4Q2PZ37BKE_link (a*b) v u c
  have t := p4Q2PZ37BKE_link (a*b*c) 1 v d
  simp only [one_mul,mul_one,← mul_assoc] at p q t
  have alg (i j k l m : ℝ) : (i-m)^2 ≤
      4*((i-j)^2+(j-k)^2+(k-l)^2+(l-m)^2) := by
    nlinarith only [sq_nonneg (i-2*j+k),sq_nonneg (k-2*l+m),sq_nonneg (i-2*k+m)]
  linarith only [p,q,r,t,alg (chi (x*y*u*v)) (chi (a*y*u*v)) (chi (a*b*u*v))
    (chi (a*b*c*v)) (chi (a*b*c*d))]

theorem p4Q2PZ37BKE_projection {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : H →L[ℝ] H) (f p : H) (X Y : E)
    (v : ‖X‖^2 = ‖f‖^2) (w : ‖Y‖^2 = ‖p‖^2)
    (cross : ⟪X,Y⟫_ℝ = ⟪A f,p⟫_ℝ) :
    ‖X-Y‖^2 = ‖f‖^2 - ‖A f‖^2 + ‖A f-p‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,v,w,cross]
  ring

theorem p4Q2PZ37BKE_wilson {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (D : Submodule ℝ Obs)
    (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (ad : A.adjoint = A)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (f p : D) (P : Obs) (move : ∀ U, P U = p.val (Tr (-Axis 0 1) U))
    (even : ∀ U, f.val (Theta U) = f.val U)
    (vf : ‖I2[μ] f.val‖^2 = ‖j f‖^2) (vp : ‖I2[μ] P‖^2 = ‖j p‖^2) :
    ‖I2[μ] (f.val-P)‖^2 = ‖j f‖^2 - ‖A (j f)‖^2 + ‖A (j f)-j p‖^2 := by
  rw [map_sub]
  apply p4Q2PZ37BKE_projection A (j f) (j p) _ _ vf vp
  have h := ContinuousLinearMap.adjoint_inner_left A (j p) (j f)
  rw [ad] at h
  have e := mat f p 1
  rw [pow_one] at e
  rw [p4Q2PZ37BJR_inner,h,e]
  apply integral_congr_ae
  filter_upwards with U
  rw [even,move]

theorem p4Q2PZ37BKE_floor (b q : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (S : Finset IE) (hi : SK b S ∘ₘ μ = μ) (R : Obs)
    (raw : ∀ U : Cfg, ∃ (B D : G) (u v : Fin 5 → G) (f g : G → ℝ), Continuous f ∧ Continuous g ∧
      0 < (∫ p, Real.exp (RawK B D u v b p) ∂DP) ∧
      RefJ b S (R*R) U * (∫ p, Real.exp (RawK B D u v b p) ∂DP) =
        ∫ p, (TestK B D q f g p)^2 * Real.exp (RawK B D u v b p) ∂DP)
    (a L V : ℝ) (error : ‖I2[μ] R‖^2 ≤ a*L*V) :
    q^2 ≤ 18*(1+864*|b|)^2*(a*L*V) :=
  (p4Q2PZ37BKA_cost b q μ S hi R raw).trans
    (mul_le_mul_of_nonneg_left error (by positivity))

theorem p4Q2PZ37BKE_entropy {ι : Type} (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (F : Obs) (s : Finset ι) (w cost : ι → ℝ) (L : ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1)
    (budget : (∑ i ∈ s, w i*(cost i + Real.log (w i))) ≤ L)
    (g : ι → Cfg → ℝ) (ig : ∀ i ∈ s, Integrable (g i) μ)
    (lower : ∀ i ∈ s, Real.exp (-(cost i)) ≤ ∫ U, g i U ∂μ)
    (cover : ∀ U, (∑ i ∈ s, g i U) ≤ F U*F U) :
    Real.exp (-L) ≤ ‖I2[μ] F‖^2 := by
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner]
  refine (p4Q2PZ37BKA_entropy s w cost pos prob L budget).trans
    ((Finset.sum_le_sum lower).trans ?_)
  have hf : Integrable (fun U => F U*F U) μ :=
    (F.continuous.mul F.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have it : Integrable (fun U => ∑ i ∈ s, g i U) μ := integrable_finset_sum _ ig
  have e := integral_mono it hf cover
  rw [integral_finset_sum s ig] at e
  exact e

theorem p4Q2PZ37BKE_tilt (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (R : Obs) (t d : ℝ) (ht : 0 < t)
    (E : Cfg → ℝ) (ce : Continuous E) (major : ∀ U, R U*R U ≤ E U)
    (moment : (∫ U, Real.exp (t*(E U-d)) ∂μ) ≤ 1) :
    ‖I2[μ] R‖^2 ≤ d := by
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner]
  have it : Integrable (fun U => R U*R U) μ :=
    (R.continuous.mul R.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ie : Integrable (fun U => Real.exp (t*(E U-d))) μ :=
    (continuous_const.mul (ce.sub continuous_const)).rexp.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have point (U : Cfg) : t*(R U*R U-d)+1 ≤ Real.exp (t*(E U-d)) :=
    (show t*(R U*R U-d)+1 ≤ t*(E U-d)+1 by
      linarith only [mul_le_mul_of_nonneg_left (major U) ht.le]).trans (Real.add_one_le_exp _)
  have subint : Integrable (fun U => R U*R U-d) μ := it.sub (integrable_const d)
  have scaled : Integrable (fun U => t*(R U*R U-d)) μ := subint.const_mul t
  have h : (∫ U, t*(R U*R U-d)+1 ∂μ) ≤ 1 :=
    (integral_mono (scaled.add (integrable_const (1:ℝ))) ie point).trans moment
  rw [integral_add scaled (integrable_const (1:ℝ)),integral_const_mul,
    integral_sub it (integrable_const d)] at h
  simp at h
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

theorem p4Q2PZ37BKE_near {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset PosZ) (r : PosZ → E) (d : ℝ) (a A m C : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (hc : 0 ≤ C)
    (near : PosZ → Finset PosZ) (M : ℝ)
    (size : ∀ i ∈ s, ((near i).card : ℝ) ≤ M)
    (err : ∀ i ∈ s, ‖r i‖^2 ≤ d)
    (mix : ∀ i ∈ s, ∀ j ∈ s, j ∉ near i →
      |⟪r i,r j⟫_ℝ| ≤ C * Real.exp (-(m*a) * DistE i j))
    (hd : 0 ≤ d) (i : PosZ) (hi : i ∈ s) :
    (∑ j ∈ s, |⟪r i,r j⟫_ℝ|) ≤ M*d + C/a^3*(A+2/m)^3 := by
  let g := fun j : PosZ => if j ∈ near i then d else (0:ℝ)
  have small : (∑ j ∈ s, g j) ≤ M*d := by
    unfold g
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have sub : s.filter (fun j => j ∈ near i) ⊆ near i := fun j hj => (Finset.mem_filter.mp hj).2
    have count : ((s.filter (fun j => j ∈ near i)).card : ℝ) ≤ (near i).card := by
      exact_mod_cast Finset.card_le_card sub
    exact mul_le_mul_of_nonneg_right (count.trans (size i hi)) hd
  let h := fun j : PosZ => |⟪r i,r j⟫_ℝ| - g j
  have far : (∑ j ∈ s, h j) ≤ C/a^3*(A+2/m)^3 := by
    apply p4Q2PZ37BGC_row s a A m ha haA hm i h (C/a^3) (by positivity)
    intro j hj
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity : a^3 ≠ 0)]
    by_cases u : j ∈ near i
    · have est : ‖r i‖*‖r j‖ ≤ d := by
        nlinarith only [err i hi,err j hj,sq_nonneg (‖r i‖-‖r j‖)]
      unfold h g
      rw [if_pos u]
      exact (sub_nonpos.mpr ((abs_real_inner_le_norm _ _).trans est)).trans
        (mul_nonneg hc (Real.exp_pos _).le)
    · simpa only [h,g,if_neg u,sub_zero] using mix i hi j hj u
  unfold h at far
  rw [Finset.sum_sub_distrib] at far
  linarith only [small,far]

theorem p4Q2PZ37BKE_schur (s : Finset PosZ) (K : PosZ → PosZ → ℝ)
    (sym : ∀ i j, K i j = K j i) (q : PosZ → ℝ) (L : ℝ)
    (row : ∀ i ∈ s, (∑ j ∈ s, |K i j|) ≤ L) :
    (∑ i ∈ s, ∑ j ∈ s, q i*q j*K i j) ≤ L*(∑ i ∈ s, (q i)^2) := by
  have bound : (∑ i ∈ s, ∑ j ∈ s, (q i)^2*|K i j|) ≤ L*(∑ i ∈ s, (q i)^2) := by
    rw [mul_comm L,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (row i hi) (sq_nonneg _)
  have second : (∑ i ∈ s, ∑ j ∈ s, (q j)^2*|K i j|) ≤ L*(∑ i ∈ s, (q i)^2) := by
    rw [Finset.sum_comm]
    convert bound using 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sym j i]
  have step : 2*(∑ i ∈ s, ∑ j ∈ s, q i*q j*K i j) ≤
      (∑ i ∈ s, ∑ j ∈ s, (q i)^2*|K i j|) + (∑ i ∈ s, ∑ j ∈ s, (q j)^2*|K i j|) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    rcases le_total 0 (K i j) with h | h
    · rw [abs_of_nonneg h]
      nlinarith only [mul_nonneg (sq_nonneg (q i-q j)) h]
    · rw [abs_of_nonpos h]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (q i+q j)) h]
  change _ ≤ L * _
  linarith only [step,bound,second]


theorem p4Q2PZ37BKE_mix {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset PosZ) (r : PosZ → E) (q : PosZ → ℝ) (L : ℝ)
    (row : ∀ i ∈ s, (∑ j ∈ s, |⟪r i,r j⟫_ℝ|) ≤ L) :
    ‖∑ i ∈ s, q i • r i‖^2 ≤ L*(∑ i ∈ s, (q i)^2) := by
  have b := p4Q2PZ37BKE_schur s (fun i j => ⟪r i,r j⟫_ℝ)
    (fun i j => real_inner_comm _ _) q L row
  apply le_trans (le_of_eq _) b
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right,mul_assoc]

theorem p4Q2PZ37BKE_window {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (f : H) (a L b τ : ℝ)
    (ha : 0 < a) (hl : 0 ≤ L) (hb : 0 < b) (small : 2*a*L ≤ 1)
    (lo : b ≤ ‖f‖^2) (loss : ‖f‖^2 - ‖A f‖^2 ≤ a*L*b)
    (N : ℕ) (span : a*N ≤ τ) :
    (Real.exp (-L*(2*τ))*b)*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) f‖^2 := by
  have e := p4Q2PZ37BGB_propagate A ad f (fun n => ‖(A^n) f‖^2) (fun _ => rfl)
    a L b hb ha hl small (by simpa using lo) (by simpa using loss)
  calc
    _ = ∑ _i ∈ Finset.range N, Real.exp (-L*(2*τ))*b := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply le_trans _ (e i)
      apply mul_le_mul_of_nonneg_right _ hb.le
      apply Real.exp_le_exp.mpr
      have u : (i:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hi).le
      have v := (mul_le_mul_of_nonneg_left u ha.le).trans span
      linarith only [mul_le_mul_of_nonneg_left v hl]

theorem p4Q2PZ37BKE_joint {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (f p : H)
    (s : Finset PosZ) (r : PosZ → E) (q : PosZ → ℝ)
    (a L B τ d T m C M : ℝ) (ha : 0 < a) (hl : 0 ≤ L) (small : 2*a*L ≤ 1)
    (haT : a ≤ T) (hm : 0 < m) (hc : 0 ≤ C) (hd : 0 ≤ d)
    (near : PosZ → Finset PosZ) (size : ∀ i ∈ s, ((near i).card : ℝ) ≤ M)
    (err : ∀ i ∈ s, ‖r i‖^2 ≤ d)
    (mix : ∀ i ∈ s, ∀ j ∈ s, j ∉ near i →
      |⟪r i,r j⟫_ℝ| ≤ C * Real.exp (-(m*a) * DistE i j))
    (identity : ‖∑ i ∈ s, q i • r i‖^2 = ‖f‖^2 - ‖A f‖^2 + ‖A f-p‖^2)
    (variance : Real.exp (-B) ≤ ‖f‖^2)
    (cost : (M*d+C/a^3*(T+2/m)^3)*(∑ i ∈ s, (q i)^2) ≤ a*L*Real.exp (-B))
    (N : ℕ) (span : a*N ≤ τ) :
    (Real.exp (-L*(2*τ))*Real.exp (-B))*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) f‖^2 := by
  have row := p4Q2PZ37BKE_near s r d a T m C ha haT hm hc near M size err mix hd
  have e := (p4Q2PZ37BKE_mix s r q _ row).trans cost
  rw [identity] at e
  exact p4Q2PZ37BKE_window A ad f a L _ τ ha hl (Real.exp_pos _) small variance
    ((le_add_of_nonneg_right (sq_nonneg _)).trans e) N span

theorem p4Q2PZ37BKE_band {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (f : H) (a L b δ τ M : ℝ)
    (ha : 0 < a) (hl : 0 ≤ L) (hb : 0 < b) (small : 2*a*L ≤ 1)
    (lo : b ≤ ‖f‖^2) (loss : ‖f‖^2 - ‖A f‖^2 ≤ a*L*b)
    (k : ℕ) (span : a*k ≤ τ)
    (W : ℝ) (tail : ‖(A^k) f‖^2 ≤ W + Real.exp (-δ*M))
    (cut : Real.exp (-δ*M) ≤ Real.exp (-L*(2*τ))*b/2) :
    Real.exp (-L*(2*τ))*b/2 ≤ W := by
  have e := p4Q2PZ37BGB_propagate A ad f (fun n => ‖(A^n) f‖^2) (fun _ => rfl)
    a L b hb ha hl small (by simpa using lo) (by simpa using loss) k
  have u : Real.exp (-L*(2*τ)) ≤ Real.exp (-L*(2*a*k)) := by
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left span hl]
  linarith only [e,tail,cut,mul_le_mul_of_nonneg_right u hb.le]

theorem p4Q2PZ37BKE_mass {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (f : H) (unit : ‖f‖ = 1)
    (a c L : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (small : 2*a*L ≤ 1)
    (loss : 1 - ‖A f‖^2 ≤ a*L)
    (gap : c*a ≤ 1-‖A^2‖) :
    0 < ‖A^2‖ ∧ c/2 ≤ -Real.log ‖A^2‖/(2*a) ∧ -Real.log ‖A^2‖/(2*a) ≤ L := by
  have e := ContinuousLinearMap.adjoint_inner_left A (A f) f
  rw [ad,real_inner_self_eq_norm_sq,← ContinuousLinearMap.mul_apply,← sq] at e
  have v := (le_abs_self _).trans (abs_real_inner_le_norm f ((A^2) f))
  rw [unit,one_mul] at v
  have w := (A^2).le_opNorm f
  rw [unit,mul_one] at w
  exact p4Q2PZ37BJU_reverse _ a c L ha hc (by linarith only [small]) gap
    (by linarith only [loss,e,v,w])

theorem p4Q2PZ37BKE_hidden {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →L[ℝ] H) (x : H) (unit : ‖x‖ = 1) (fix : U x = x) (a c : ℝ)
    (ha : 0 < a) (hc : 0 < c) : ¬ c*a ≤ 1-‖U‖ := by
  have h := U.le_opNorm x
  rw [fix,unit,mul_one] at h
  linarith only [h,mul_pos hc ha]

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_link
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_tilt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_schur
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKE_hidden
