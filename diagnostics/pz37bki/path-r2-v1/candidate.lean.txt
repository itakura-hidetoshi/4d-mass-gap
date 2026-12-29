import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonNormalizedEventsV1_PZ37BKH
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

local notation "IH" => p4Q2PZ37AYE_holonomy
local notation "HaarU" => p4Q2PZ37AYF_haar
local notation "GoodV" => (fun (D : Finset IE) (T : Cfg → Cfg) =>
  Continuous T ∧ ∀ A : Cfg, ∃ S : (↥D → G) → (↥D → G),
    MeasurePreserving S (HaarU D) (HaarU D) ∧ ∀ x, T (Patch D A x) = Patch D A (S x))
local notation "RatioX" => (fun (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) (U : Cfg) =>
  IW b D (T U) / IW b D U)
local notation "VecR" => (fun (x y z : ℤ) (d : Fin 4) =>
  ite (d = 0) (0:ℤ) (ite (d = 1) x (ite (d = 2) y z)))
local notation "TileR" => (fun (N : ℕ) (p : Site) =>
  ∃ i j k : Fin N, p = VecR (2*(i:ℤ)) (2*(j:ℤ)) (2*(k:ℤ)))
local notation "GridR" => (fun N : ℕ => Finset.image
  (fun x : Fin N × Fin N × Fin N => VecR (2*(Fin.val (Prod.fst x):ℤ))
    (2*(Fin.val (Prod.fst (Prod.snd x)):ℤ)) (2*(Fin.val (Prod.snd (Prod.snd x)):ℤ))) Finset.univ)

local notation "BaseF" => (fun z : Site => ((z, ⟨(1,2), by decide⟩) : IP))
local notation "SideF" => (fun z : Site => ((z, ⟨(0,1), by decide⟩) : IP))
local notation "WallF" => (fun z : Site => ((z, ⟨(0,2), by decide⟩) : IP))
local notation "EnF" => (fun (U : Cfg) (p : IP) => 1-chi (IH U p))

local notation "SwapG" => (fun i : Fin 4 => if i = 0 then (3 : Fin 4) else if i = 3 then 0 else i)
local notation "SiteG" => (fun z : Site => (fun i => z (SwapG i) : Site))
local notation "FlipG" => (fun (U : Cfg) (e : IE) => U (SiteG (Prod.fst e),SwapG (Prod.snd e)))
local notation "OG" => (fun (c m : ℝ) (U : Cfg) (z : Site) => c*(EnF U (BaseF z)-m))
local notation "Quat" => p4Q2PZ35B_quaternionFamily
local notation "CoordZ" => (fun (x : G) (k : Fin 4) => chi (Quat k*x))
local notation "Local" => p4Q2PZ37AZE_local
local notation "Supp" => (fun p : Walk => List.toFinset (List.map Prod.fst p))

local notation "LoopG" => (fun i : ℕ => Face (BaseF (Axis 3 (2*i))))
local notation "MeanG" => (fun (N : ℕ) (U : Cfg) =>
  (∑ i ∈ Finset.range N, WilsonX (LoopG i) U)/(N:ℝ))
local notation "BoxG" => (fun N : ℕ =>
  Finset.biUnion (Finset.range N) (fun i => Supp (LoopG i)))
local notation "CutG" => (fun (s t : ℝ) => min 1 (max 0 (s*t-1/2)))

local notation "NormH" => (fun (N : ℕ) (m σ : ℝ) (U : Cfg) => (MeanG N U-m)/σ)
local notation "GateH" => (fun (s d t : ℝ) => min 1 (max 0 ((s*t-d)/d)))
local notation "SeedH" => (fun (t : ℝ) => max 0 (1-t^2))

theorem p4Q2PZ37BKI_drift (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (R Y : Obs) (d : ℝ) (hd : 0 < d)
    (small : ‖I2[μ] R‖^2 ≤ 1/2) (reach : ∀ U, 3*d ≤ Y U+d*R U) :
    9*d/4 ≤ ∫ U, Y U ∂μ := by
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner] at small
  have ii : Integrable (fun U => R U*R U) μ :=
    (R.continuous.mul R.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iy := Y.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const (5*d)) ((iy.const_mul 2).add (ii.const_mul d))
    (fun U => by
      change 5*d ≤ 2*Y U + d*(R U*R U)
      nlinarith only [reach U,mul_nonneg hd.le (sq_nonneg (R U-1))])
  change (∫ _U : Cfg, 5*d ∂μ) ≤ ∫ U, 2*Y U+d*(R U*R U) ∂μ at h
  simp only [integral_const,probReal_univ,one_smul] at h
  rw [integral_add (iy.const_mul 2) (ii.const_mul d),integral_const_mul,integral_const_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left small hd.le]

theorem p4Q2PZ37BKI_center (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (R Y F : Obs) (d t m : ℝ) (hd : 0 < d) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (I : Finset ℕ) (mean : ∀ i ∈ I, (∫ U, WilsonX (LoopG i) U ∂μ) = m)
    (zero : (∫ U, F U ∂μ) = 0)
    (flip : ∀ U, Y U = F U - t*(∑ i ∈ I, WilsonX (LoopG i) U))
    (small : ‖I2[μ] R‖^2 ≤ 1/2) (reach : ∀ U, 3*d ≤ Y U+d*R U) : False := by
  have h := p4Q2PZ37BKI_drift μ R Y d hd small reach
  have ii (i : ℕ) (_ : i ∈ I) : Integrable (fun U => WilsonX (LoopG i) U) μ :=
    (p4Q2PZ37BCO_observable (LoopG i)).1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fi := F.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  simp only [flip] at h
  rw [integral_sub fi ((integrable_finset_sum I ii).const_mul t),integral_const_mul,
    integral_finset_sum I ii,zero] at h
  have nn := Finset.sum_nonneg (s := I) (f := fun i => ∫ U, WilsonX (LoopG i) U ∂μ)
    (fun i hi => hm.trans_eq (mean i hi).symm : ∀ i ∈ I, 0 ≤ ∫ U, WilsonX (LoopG i) U ∂μ)
  linarith only [h,hd,mul_nonneg ht nn]

theorem p4Q2PZ37BKI_support (n N β σ d c : ℝ) (hn : 0 ≤ N) (hb : 0 < β)
    (hd : 0 < d) (floorσ : c ≤ β*σ) (move : 9*d/4*(N*σ) ≤ 2*n) :
    9*d*c/8*N ≤ β*n := by
  linarith only [mul_le_mul_of_nonneg_left move hb.le,
    mul_le_mul_of_nonneg_left floorσ (mul_nonneg hd.le hn)]

theorem p4Q2PZ37BKI_cost (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (R H : Obs) (n β k : ℝ) (hn : 0 < n) (hb : 0 ≤ β)
    (small : ‖I2[μ] R‖^2 ≤ 1/2) (cold : (∫ U, H U ∂μ) < 3*n/2)
    (pos : ∀ U, 0 ≤ H U)
    (ratio : ∀ U, (R U)^2 < 1 → Real.exp (-k) ≤ Real.exp (-2*β*(6*n-H U))) :
    6*β*n ≤ k := by
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner] at small
  by_contra! bad
  have ii : Integrable (fun U => R U*R U) μ :=
    (R.continuous.mul R.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ih := H.continuous.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const (3*n)) (ih.add (ii.const_mul (3*n)))
    (fun U => by
      change 3*n ≤ H U + 3*n*(R U*R U)
      by_cases e : (R U)^2 < 1
      · have z := Real.exp_le_exp.mp (ratio U e)
        have g : 3*n < H U := by nlinarith only [z,bad,hb]
        nlinarith only [g,mul_nonneg hn.le (sq_nonneg (R U))]
      · nlinarith only [pos U,mul_le_mul_of_nonneg_left (le_of_not_gt e) hn.le])
  change (∫ _U : Cfg, 3*n ∂μ) ≤ ∫ U, H U+3*n*(R U*R U) ∂μ at h
  simp only [integral_const,probReal_univ,one_smul] at h
  rw [integral_add ih (ii.const_mul (3*n)),integral_const_mul] at h
  linarith only [h,cold,mul_le_mul_of_nonneg_left small hn.le]

theorem p4Q2PZ37BKI_entropy {ι : Type} (s : Finset ι) (w k n : ι → ℝ)
    (L J β α N : ℝ) (hj : 0 < J)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1)
    (budget : (∑ i ∈ s, w i*(k i + Real.log 2 + Real.log (w i))) ≤ L)
    (size : ∀ i ∈ s, α*N ≤ β*n i) (cost : ∀ i ∈ s, 6*β*n i ≤ k i)
    (count : (∑ i ∈ s, Real.exp (-3*β*n i)) ≤ 2*J*Real.exp (α*N)) :
    Real.exp (-L)/J ≤ Real.exp (-2*α*N) := by
  rw [div_le_iff₀ hj]
  refine (p4Q2PZ37BKA_entropy s w (fun i => k i+Real.log 2) pos prob L budget).trans ?_
  calc
    _ ≤ ∑ i ∈ s, Real.exp (-3*α*N)/2 * Real.exp (-3*β*n i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [show Real.exp (-3*α*N)/2 = Real.exp (-3*α*N-Real.log 2) by
        rw [Real.exp_sub,Real.exp_log (by norm_num)],← Real.exp_add,Real.exp_le_exp]
      linarith only [size i hi,cost i hi]
    _ ≤ Real.exp (-3*α*N)/2 * (2*J*Real.exp (α*N)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left count (by positivity)
    _ = _ := by
      rw [show -2*α*N = -3*α*N + α*N by ring,Real.exp_add]
      ring

theorem p4Q2PZ37BKI_axis (u : G) (hu : chi u = 0) (c s : ℝ) (unit : c^2+s^2 = 1) :
    ∃ q : G, MeasurePreserving (fun x => q*x) DH DH ∧
      ∀ x : G, chi (q*x) = c*chi x+s*chi (x*u) := by
  obtain ⟨r,q,hr,h,e⟩ := p4Q2PZ37BHA_blend 1 u c s
  rw [inv_one,one_mul,hu,mul_zero,add_zero,unit] at h
  have er : r = 1 := by nlinarith only [hr,h]
  simp only [mul_one,er,one_mul] at e
  refine ⟨q,?_,fun x => (p4Q2PZ37BJY_cyc q x).trans (e x).symm⟩
  simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G q 1

theorem p4Q2PZ37BKI_rotation (u : G) (hu : chi u = 0) (c s : ℝ)
    (unit : c^2+s^2 = 1) (hc : 0 ≤ c) :
    ∃ a b : G, MeasurePreserving (fun x => a*x) DH DH ∧
      MeasurePreserving (fun x => b*x) DH DH ∧
      ∀ x : G, chi x-(chi (a*x)+chi (b*x))/2 ≤ s^2 := by
  obtain ⟨a,ha,ea⟩ := p4Q2PZ37BKI_axis u hu c s unit
  obtain ⟨b,hb,eb⟩ := p4Q2PZ37BKI_axis u hu c (-s) (by rw [neg_sq,unit])
  refine ⟨a,b,ha,hb,fun x => ?_⟩
  rw [ea,eb]
  have h : c ≤ 1 := by nlinarith only [unit,sq_nonneg s]
  nlinarith only [unit,mul_nonneg hc (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (abs_le.mp (p4Q2PZ37AWJ_char_abs x)).2)]

theorem p4Q2PZ37BKI_reflect (b : G) :
    MeasurePreserving (fun x : G => b*x⁻¹*b) DH DH ∧
    Function.Involutive (fun x : G => b*x⁻¹*b) := by
  refine ⟨(normalizedCompactHaar_measurePreserving_mul_left_right G b b).comp
    (normalizedCompactHaar_measurePreserving_inv G),?_⟩
  intro x
  change b*(b*x⁻¹*b)⁻¹*b = x
  group

local notation "TwI" => (fun (b : G → G) (p : G × G) =>
  (p.1,b p.1*p.2⁻¹*b p.1))

theorem p4Q2PZ37BKI_block (b : G → G) (cb : Continuous b) :
    Continuous (TwI b) ∧ Measurable (TwI b) ∧ Function.Involutive (TwI b) ∧
    (∀ p, (TwI b p).1 = p.1) ∧
    ∀ f : G × G → ℝ, Continuous f → (∫ p, f (TwI b p) ∂DP) = ∫ p, f p ∂DP := by
  have ct : Continuous (TwI b) :=
    continuous_fst.prodMk (((cb.comp continuous_fst).mul continuous_snd.inv).mul (cb.comp continuous_fst))
  refine ⟨ct,ct.measurable,?_,fun _ => rfl,?_⟩
  · rintro ⟨x,y⟩
    exact Prod.ext rfl ((p4Q2PZ37BKI_reflect (b x)).2 y)
  · intro f cf
    have it : Integrable (fun p => f (TwI b p)) DP :=
      (cf.comp ct).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have jf : Integrable f DP := cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ it,integral_prod _ jf]
    apply integral_congr_ae
    filter_upwards with x
    have hp := (p4Q2PZ37BKI_reflect (b x)).1
    have cx : Continuous (fun y => f (x,y)) := cf.comp (continuous_const.prodMk continuous_id)
    have e := integral_map_of_stronglyMeasurable (μ := DH) hp.measurable cx.stronglyMeasurable
    rw [hp.map_eq] at e
    exact e.symm

theorem p4Q2PZ37BKI_line (a m : ℝ) (ha : 0 < a) (hm : 0 < m) (s : Finset ℤ) :
    a*(∑ i ∈ s, Real.exp (-(m*a) * (i.natAbs : ℝ))) ≤ a+2/m := by
  let c := m*a
  have hc : 0 < c := mul_pos hm ha
  let q := Real.exp (-c)
  let w := fun i : ℤ => q ^ i.natAbs
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have geo := hasSum_geometric_of_lt_one (Real.exp_pos (-c)).le hq
  have rightSum : HasSum (fun n : ℕ => w n) ((1-q)⁻¹) := by simpa [w,q] using geo
  have b : HasSum (fun n : ℕ => w (- (n : ℤ))) ((1-q)⁻¹) := by simpa [w,q] using geo
  have hs : HasSum w ((1-q)⁻¹ + (1-q)⁻¹ - 1) := by
    have u := HasSum.of_nat_of_neg (f := w) rightSum b
    simpa only [show w 0 = 1 by simp [w]] using u
  have hp (i : ℤ) : 0 ≤ w i := pow_nonneg (Real.exp_pos _).le _
  have le := (hs.summable.sum_le_tsum s (fun i _ => hp i)).trans_eq hs.tsum_eq
  have eq (i : ℤ) : Real.exp (-(m*a)*(i.natAbs : ℝ)) = w i := by
    unfold w q c
    rw [← Real.exp_nat_mul,mul_comm]
  simp only [eq]
  refine (mul_le_mul_of_nonneg_left le ha.le).trans ?_
  unfold q c
  rw [show (2:ℝ)/m = 1/m+1/m by ring]
  linarith only [p4Q2PZ37BFS_scale a m ha hm]

theorem p4Q2PZ37BKI_row {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset PosZ) (r : PosZ → E) (q : PosZ → ℝ) (a m C D : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hc : 0 ≤ C)
    (z : PosZ → ℤ) (inj : Set.InjOn z (↑s : Set PosZ))
    (near : PosZ → PosZ → ℝ) (row : ∀ i ∈ s, ∑ j ∈ s, near i j ≤ D)
    (mix : ∀ i ∈ s, ∀ j ∈ s, |⟪r i,r j⟫_ℝ| ≤ near i j +
      C*Real.exp (-(m*a)*((z j-z i).natAbs : ℝ))) :
    ‖∑ i ∈ s, q i • r i‖^2 ≤ (D+C*((a+2/m)/a))*(∑ i ∈ s, (q i)^2) := by
  apply p4Q2PZ37BKE_mix
  intro i hi
  refine (Finset.sum_le_sum (mix i hi)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  refine add_le_add (row i hi) (mul_le_mul_of_nonneg_left ?_ hc)
  have jn : Set.InjOn (fun j => z j-z i) (↑s : Set PosZ) :=
    fun _ hx _ hy e => inj hx hy (sub_left_inj.mp e)
  have h := p4Q2PZ37BKI_line a m ha hm (s.image (fun j => z j-z i))
  rw [Finset.sum_image jn] at h
  rw [le_div_iff₀ ha,mul_comm]
  exact h

theorem p4Q2PZ37BKI_overlap {ι : Type} (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset ι) (R : ι → Obs) (T : Cfg → Cfg) (inv : Function.Involutive T)
    (small : ∀ i ∈ s, ‖I2[μ] (R i)‖^2 ≤ 1/2) (J : ℝ)
    (cover : ∀ U, (∑ i ∈ s, SeedH (R i (T U))) ≤ J) : (s.card : ℝ) ≤ 2*J := by
  have ii (i : ι) (_ : i ∈ s) : Integrable (fun U => SeedH (R i U)) μ :=
    (continuous_const.max (continuous_const.sub ((R i).continuous.pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : (∫ U, ∑ i ∈ s, SeedH (R i U) ∂μ) ≤ ∫ _U : Cfg, J ∂μ :=
    integral_mono (integrable_finset_sum s ii) (integrable_const J)
      (fun U => by simpa only [inv U] using cover (T U))
  rw [integral_finset_sum s ii] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  have b := (Finset.sum_le_sum (fun i hi => p4Q2PZ37BKH_seed μ (R i) (small i hi))).trans h
  rw [Finset.sum_const,nsmul_eq_mul] at b
  linarith only [b]

theorem p4Q2PZ37BKI_width {ι : Type} (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : ι → Finset IE) (T : ι → Cfg → Cfg)
    (s : Finset ι) (w k : ι → ℝ) (L J : ℝ) (hj : 0 < J)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1)
    (budget : (∑ i ∈ s, w i*(k i + Real.log 2 + Real.log (w i))) ≤ L)
    (ht : ∀ i ∈ s, GoodV (D i) (T i)) (inv : ∀ i ∈ s, Function.Involutive (T i))
    (R : ι → Obs) (small : ∀ i ∈ s, ‖I2[μ] (R i)‖^2 ≤ 1/2)
    (ratio : ∀ i ∈ s, ∀ U, (R i U)^2 < 1 → Real.exp (-k i) ≤ RatioX β (D i) (T i) U)
    (F : Obs) (ε d : ℝ) (hd : 0 < d)
    (σ b K ρ : ℝ) (hs : 0 < σ) (hr : 0 < ρ) (scale : σ ≤ K*ρ)
    (width : 3*d*K ≤ b)
    (gain : ∀ i ∈ s, ∀ U, b*ρ ≤ σ*(ε*F (T i U)+d*R i U))
    (overlap : ∀ U, (∑ i ∈ s, SeedH (R i (T i U))) ≤ J) :
    Real.exp (-L)/J ≤ ∫ U, GateH ε d (F U) ∂μ := by
  refine p4Q2PZ37BKH_push β μ hi D T s w k L J hj pos prob budget ht inv R small ratio F ε d hd ?_ overlap
  intro i hi' U
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_right width hr.le,
    mul_le_mul_of_nonneg_left scale hd.le,gain i hi' U]

theorem p4Q2PZ37BKI_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (d L J : ℝ) (hd : 0 < d) (hj : 0 < J)
    (mass : ∀ s : ℝ, s = 1 ∨ s = -1 → Real.exp (-L)/J ≤ ∫ U, GateH s d (F U) ∂μ)
    (k : ℕ) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v) (cap : v ≤ d^2*(Real.exp (-L)/J))
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd' : 0 < δ) (span : δ ≤ 4*a*k)
    (V : Submodule ℝ H) (dense : Dense (V : Set H)) (tiny : c*a ≤ 1)
    (localGap : ∀ x ∈ V, ‖x‖ = 1 → c*a ≤ 1-‖(A^2) x‖^2) :
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  refine p4Q2PZ37BKH_joint A hnorm y unit (fun i => I2[μ] (f i)) gram N k hn hk v hv
    short ?_ W err tail small a c δ ha hc hd' span V dense tiny localGap
  rw [p4Q2PZ37BKH_sum μ N hn m σ F f shape one]
  have massJ := p4Q2PZ37BKH_two μ F d _ hd mass
  apply le_of_mul_le_mul_right _ hj
  rw [mul_comm v]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cap.trans massJ) (sq_nonneg _)) hj.le

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_drift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_support
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_axis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_rotation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_line
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_width
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKI_joint
