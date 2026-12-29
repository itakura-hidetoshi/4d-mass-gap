import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAxisReflectionV1_PZ37BKG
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

theorem p4Q2PZ37BKH_face (z a b : ℤ) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (neg : z < 0) (pos : 0 < z+a+b) :
    a = 1 ∧ b = 1 ∧ z = -1 ∧ z+a = 0 ∧ z+b = 0 := by
  omega

theorem p4Q2PZ37BKH_split (a b c d : G) :
    chi (a*b*c⁻¹*d⁻¹) = chi ((d*c)⁻¹*(a*b)) := by
  rw [mul_inv_rev,mul_assoc (a*b) c⁻¹ d⁻¹]
  exact p4Q2PZ37BJY_cyc (a*b) (c⁻¹*d⁻¹)

theorem p4Q2PZ37BKH_box {X B ι : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace B] (ν : Measure B) (μ : Measure X) [IsProbabilityMeasure μ]
    (s : Finset ι) (p : B → ι → X → G) (cp : ∀ b i, Continuous (p b i))
    (f H : B → X → ℝ) (cf : ∀ b, Continuous (f b)) (ch : ∀ b, Continuous (H b))
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (β Z : ℝ) (hb : 0 ≤ β) (hz : 0 < Z) :
    0 ≤ (∫ b, w b * (∫ z : X × X, f b z.1*f b z.2*
      Real.exp (β*((∑ i ∈ s, chi ((p b i z.1)⁻¹*p b i z.2))-H b z.1-H b z.2))
        ∂μ.prod μ) ∂ν) / Z := by
  apply div_nonneg _ hz.le
  apply integral_nonneg
  intro b
  apply mul_nonneg (hw b)
  let g := fun x => f b x * Real.exp (-β*H b x)
  have cg : Continuous g := (cf b).mul (continuous_const.mul (ch b)).rexp
  apply (p4Q2PZ37BKG_cross μ s (p b) (cp b) g cg β hb).trans_eq
  apply integral_congr_ae
  filter_upwards with z
  have e (t : ℝ) : β*(t-H b z.1-H b z.2) = -β*H b z.1 + -β*H b z.2 + β*t := by ring
  unfold g
  rw [e,Real.exp_add,Real.exp_add]
  ring

theorem p4Q2PZ37BKH_limit (μ : ℕ → Measure Cfg) (ν : Measure Cfg) (θ : Cfg → Cfg)
    (ct : Continuous θ) (lim : ∀ f : Obs, Tendsto (fun n => ∫ U, f U ∂μ n) atTop
      (𝓝 (∫ U, f U ∂ν))) (F : Obs)
    (rp : ∀ᶠ n in atTop, 0 ≤ ∫ U, F (θ U)*F U ∂μ n) :
    0 ≤ ∫ U, F (θ U)*F U ∂ν := by
  let g : Obs := ⟨fun U => F (θ U)*F U,(F.continuous.comp ct).mul F.continuous⟩
  exact ge_of_tendsto (lim g) rp

theorem p4Q2PZ37BKH_pair (u v : Fin 5 → G) (β m : ℝ) :
    (∫ p, Real.exp (LY u v β p) ∂DP) ≤
    18*(1+864*|β|)^2*(∫ p : G × G, (chi (p.1*p.2)-m)^2*Real.exp (LY u v β p) ∂DP) := by
  simpa only [one_pow,one_mul,add_zero,sub_eq_add_neg] using
    p4Q2PZ37BJY_local u v β 1 (fun _ => -m) (fun _ => 0) continuous_const continuous_const

theorem p4Q2PZ37BKH_scatter {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ → E) (N : ℕ) (β : ℝ)
    (pair : ∀ i < N, 1 ≤ 18*(1+864*|β|)^2*‖r i‖^2)
    (orth : ∀ i < N, ∀ j < i, ⟪r j,r i⟫_ℝ = 0) :
    (N:ℝ) ≤ 18*(1+864*|β|)^2*‖∑ i ∈ Finset.range N, r i‖^2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have u := ih (fun i hi => pair i (by omega)) (fun i hi => orth i (by omega))
    have e : ⟪∑ i ∈ Finset.range n, r i,r n⟫_ℝ = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi => orth n (by omega) i (Finset.mem_range.mp hi)
    rw [Finset.sum_range_succ,norm_add_sq_real,e,Nat.cast_succ]
    linarith only [u,pair n (by omega)]

theorem p4Q2PZ37BKH_gibbs {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (H : X → ℝ) (ch : Continuous H) (β M : ℝ)
    (trial : Real.exp (-β*M) ≤ ∫ x, Real.exp (-β*H x) ∂μ) :
    β*(∫ x, H x*Real.exp (-β*H x) ∂μ) ≤
      (β*M+1)*(∫ x, Real.exp (-β*H x) ∂μ) := by
  let w := fun x => Real.exp (-β*H x)
  have cw : Continuous w := (continuous_const.mul ch).rexp
  have iw : Integrable w μ := cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ih : Integrable (fun x => H x*w x) μ :=
    (ch.mul cw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have point (x : X) : β*(H x*w x)-β*M*w x ≤ Real.exp (-β*M) := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (β*(H x-M))) (Real.exp_pos (-β*H x)).le
    rw [← Real.exp_add,show β*(H x-M)+ -β*H x = -β*M by ring] at e
    unfold w
    linarith only [e,Real.exp_pos (-β*H x)]
  have t := integral_mono ((ih.const_mul β).sub (iw.const_mul (β*M)))
    (integrable_const _) point
  change (∫ x, β*(H x*w x)-β*M*w x ∂μ) ≤ ∫ _x : X, Real.exp (-β*M) ∂μ at t
  rw [integral_sub (ih.const_mul β) (iw.const_mul (β*M)),integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul] at t
  unfold w at t
  linarith only [t,trial]

theorem p4Q2PZ37BKH_cold (μ : ℕ → Measure Cfg) [∀ n, IsProbabilityMeasure (μ n)]
    (N : ℕ → ℕ) (small : Tendsto (fun n => ∫ U, 1-MeanG (N n) U ∂μ n) atTop (𝓝 0))
    (bound : ∀ n U, |MeanG (N n) U| ≤ 1) :
    Tendsto (fun n => ∫ U, (MeanG (N n) U-1)^2 ∂μ n) atTop (𝓝 0) := by
  have cap (n : ℕ) : (∫ U, (MeanG (N n) U-1)^2 ∂μ n) ≤
      2*(∫ U, 1-MeanG (N n) U ∂μ n) := by
    have hc : Continuous (MeanG (N n)) :=
      (continuous_finset_sum (Finset.range (N n)) fun i _ =>
        (p4Q2PZ37BCO_observable (LoopG i)).1).div_const _
    rw [← integral_const_mul]
    apply integral_mono (((hc.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((continuous_const.mul
      (continuous_const.sub hc)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro U
    have h := pow_le_pow_left₀ (abs_nonneg _) (bound n U) 2
    rw [sq_abs] at h
    have aux (x : ℝ) (hx : x^2 ≤ (1:ℝ)^2) : (x-1)^2 ≤ 2*(1-x) := by linarith only [hx]
    exact aux (MeanG (N n) U) h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using small.const_mul (2:ℝ))
    (fun n => integral_nonneg fun _ => sq_nonneg _) cap

theorem p4Q2PZ37BKH_center (μ : Measure Cfg) [IsProbabilityMeasure μ] (F : Obs)
    (bd : ∀ U, |F U| ≤ 1) (m : ℝ) (hm : (∫ U, F U ∂μ) = m)
    (pos : 0 < ∫ U, (F U-m)^2 ∂μ) : |m| < 1 := by
  have hf : Integrable (fun U => F U) μ := F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun U => F U^2) μ := (F.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have cap : (∫ U, F U^2 ∂μ) ≤ 1 := by
    have e := integral_mono h2 (integrable_const (1:ℝ)) (fun U => by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bd U) 2)
    simpa using e
  have e : (fun U => (F U-m)^2) = fun U => F U^2-(2*m)*F U+m^2 := by funext U; ring
  have isub : Integrable (fun U => F U^2-(2*m)*F U) μ := h2.sub (hf.const_mul _)
  rw [e,integral_add isub (integrable_const (m^2)),
    integral_sub h2 (hf.const_mul _),integral_const_mul,hm,integral_const,probReal_univ,one_smul] at pos
  apply abs_lt.mpr
  constructor <;> nlinarith only [pos,cap,sq_nonneg (m-1),sq_nonneg (m+1)]

theorem p4Q2PZ37BKH_gate (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ D : Finset IE, SK β D ∘ₘ μ = μ) (N : ℕ) (hn : 0 < N)
    (m σ d : ℝ) (hs : 0 < σ) (hd : 0 < d) (room : |m|+d*σ < 1)
    (s : ℝ) (side : s = 1 ∨ s = -1) :
    0 < ∫ U, GateH s d (NormH N m σ U) ∂μ := by
  have hc := (p4Q2PZ37BKG_events β μ hi N hn s side).1
  have ct : Continuous (NormH N m σ) := (hc.sub continuous_const).div_const _
  have cg : Continuous (GateH s d) :=
    continuous_const.min (continuous_const.max (((continuous_const.mul continuous_id).sub
      continuous_const).div_const _))
  let f : Obs := ⟨fun U => GateH s d (NormH N m σ U),cg.comp ct⟩
  have loc : Local (BoxG N) f := by
    intro X Y h
    apply congrArg (fun t : ℝ => GateH s d ((t/(N:ℝ)-m)/σ))
    apply Finset.sum_congr rfl
    intro i hi'
    apply (p4Q2PZ37BCO_observable (LoopG i)).2.1 X Y
    intro e he
    exact h e (Finset.mem_biUnion.mpr ⟨i,hi',he⟩)
  obtain ⟨U,hU⟩ := p4Q2PZ37BKG_extreme N hn s side
  refine p4Q2PZ37BCU_positive β μ _ (hi _) f loc
    (fun _ => le_min zero_le_one (le_max_left _ _)) U ?_
  apply lt_min one_pos
  apply lt_of_lt_of_le _ (le_max_right _ _)
  apply div_pos _ hd
  apply sub_pos.mpr
  change d < s*((MeanG N U-m)/σ)
  rw [hU,← mul_div_assoc,lt_div_iff₀ hs]
  rcases side with e|e <;> rw [e] <;> linarith only [room,le_abs_self m,neg_le_abs m]

theorem p4Q2PZ37BKH_mix (μ : Measure Cfg) [IsProbabilityMeasure μ] (R : Obs)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset PosZ) (r : PosZ → E) (q : PosZ → ℝ) (d a A m C : ℝ)
    (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (hc : 0 ≤ C)
    (near : PosZ → Finset PosZ) (M : ℝ)
    (size : ∀ i ∈ s, ((near i).card : ℝ) ≤ M)
    (err : ∀ i ∈ s, ‖r i‖^2 ≤ d)
    (mix : ∀ i ∈ s, ∀ j ∈ s, j ∉ near i →
      |⟪r i,r j⟫_ℝ| ≤ C * Real.exp (-(m*a) * DistE i j))
    (hd : 0 ≤ d) (decomp : ‖I2[μ] R‖^2 ≤ ‖∑ i ∈ s, q i • r i‖^2)
    (small : (M*d+C/a^3*(A+2/m)^3)*(∑ i ∈ s, (q i)^2) ≤ 1/2) :
    ‖I2[μ] R‖^2 ≤ 1/2 := by
  exact decomp.trans ((p4Q2PZ37BKE_mix s r q _
    (p4Q2PZ37BKE_near s r d a A m C ha haA hm hc near M size err mix hd)).trans small)

theorem p4Q2PZ37BKH_seed (μ : Measure Cfg) [IsProbabilityMeasure μ] (R : Obs)
    (small : ‖I2[μ] R‖^2 ≤ 1/2) :
    1/2 ≤ ∫ U, SeedH (R U) ∂μ := by
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner] at small
  have it : Integrable (fun U => R U*R U) μ :=
    (R.continuous.mul R.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have isd : Integrable (fun U => SeedH (R U)) μ :=
    (continuous_const.max (continuous_const.sub (R.continuous.pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mono ((integrable_const (1:ℝ)).sub it) isd
    (fun U => by change 1-R U*R U ≤ max 0 (1-R U^2); rw [← sq]; exact le_max_right _ _)
  change (∫ U, 1-R U*R U ∂μ) ≤ ∫ U, SeedH (R U) ∂μ at h
  rw [integral_sub (integrable_const (1:ℝ)) it] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  linarith only [small,h]

theorem p4Q2PZ37BKH_push {ι : Type} (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : ι → Finset IE) (T : ι → Cfg → Cfg)
    (s : Finset ι) (w k : ι → ℝ) (L J : ℝ) (hj : 0 < J)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1)
    (budget : (∑ i ∈ s, w i*(k i + Real.log 2 + Real.log (w i))) ≤ L)
    (ht : ∀ i ∈ s, GoodV (D i) (T i)) (inv : ∀ i ∈ s, Function.Involutive (T i))
    (R : ι → Obs) (small : ∀ i ∈ s, ‖I2[μ] (R i)‖^2 ≤ 1/2)
    (ratio : ∀ i ∈ s, ∀ U, (R i U)^2 < 1 → Real.exp (-k i) ≤ RatioX β (D i) (T i) U)
    (F : Obs) (ε d : ℝ) (hd : 0 < d)
    (reach : ∀ i ∈ s, ∀ U, 3*d ≤ ε*F (T i U)+d*R i U)
    (overlap : ∀ U, (∑ i ∈ s, SeedH (R i (T i U))) ≤ J) :
    Real.exp (-L)/J ≤ ∫ U, GateH ε d (F U) ∂μ := by
  let h := fun (i : ι) (U : Cfg) => SeedH (R i U)
  let g := fun (i : ι) (U : Cfg) => h i (T i U)
  have ch (i : ι) : Continuous (h i) :=
    continuous_const.max (continuous_const.sub ((R i).continuous.pow 2))
  have cg (i : ι) (hi' : i ∈ s) : Continuous (g i) := (ch i).comp (ht i hi').1
  have cp : Continuous (fun U => GateH ε d (F U)) :=
    continuous_const.min (continuous_const.max (((continuous_const.mul F.continuous).sub
      continuous_const).div_const _))
  have good (i : ι) (U : Cfg) (p : 0 < h i U) : (R i U)^2 < 1 := by
    rcases lt_max_iff.mp p with a|a <;> linarith only [a]
  rw [div_le_iff₀ hj,mul_comm]
  refine p4Q2PZ37BKG_entropy β μ hi D T s w (fun i => k i+Real.log 2) L J pos prob budget
    ht inv g h cg (fun i _ => (ch i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (fun _ _ _ => le_max_left _ _) k ?_ ?_ ?_
    _ (cp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_
  · intro i hi'
    rw [show k i-(k i+Real.log 2) = -Real.log 2 by ring,Real.exp_neg,Real.exp_log (by norm_num)]
    simpa only [one_div] using p4Q2PZ37BKH_seed μ (R i) (small i hi')
  · exact fun i hi' U p => ratio i hi' U (good i U p)
  · intro i hi' U
    unfold g
    rw [inv i hi' U]
  · intro U
    by_cases a : 2*d ≤ ε*F U
    · have e : GateH ε d (F U) = 1 := min_eq_left
        (le_max_of_le_right ((le_div_iff₀ hd).mpr (by linarith only [a])))
      rw [e,mul_one]
      exact overlap U
    · have e : (∑ i ∈ s, g i U) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi'
        apply le_antisymm _ (le_max_left _ _)
        by_contra! p
        have u := good i (T i U) p
        have v := reach i hi' (T i U)
        rw [inv i hi' U] at v
        have t : R i (T i U) ≤ 1 := by nlinarith only [u,sq_nonneg (R i (T i U)-1)]
        linarith only [a,v,mul_le_mul_of_nonneg_left t hd.le]
      rw [e]
      exact mul_nonneg hj.le (le_min zero_le_one (le_max_left _ _))

theorem p4Q2PZ37BKH_two (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (F : Obs) (d p : ℝ) (hd : 0 < d)
    (mass : ∀ s : ℝ, s = 1 ∨ s = -1 → p ≤ ∫ U, GateH s d (F U) ∂μ) :
    d^2*p ≤ ‖I2[μ] F‖^2 := by
  let g := fun (s : ℝ) (U : Cfg) => GateH s d (F U)
  have ig (s : ℝ) : Integrable (g s) μ :=
    (continuous_const.min (continuous_const.max (((continuous_const.mul F.continuous).sub
      continuous_const).div_const _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hit (s : ℝ) (U : Cfg) (h : 0 < g s U) : d < s*F U := by
    have t : 0 < max 0 ((s*F U-d)/d) := lt_of_lt_of_le h (min_le_right _ _)
    rcases lt_max_iff.mp t with z|z
    · exact (lt_irrefl _ z).elim
    · rw [lt_div_iff₀ hd] at z
      linarith only [z]
  have h := p4Q2PZ37BKF_events μ F _ _ (ig (-1)) (ig 1) (-d) d p (by linarith only [hd])
    (mass (-1) (Or.inr rfl)) (mass 1 (Or.inl rfl))
    (fun U => ⟨min_le_left _ _,fun a => by linarith only [hit (-1) U a]⟩)
    (fun U => ⟨min_le_left _ _,fun a => by linarith only [hit 1 U a]⟩) 0
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner]
  simpa only [show (d- -d)/2 = d by ring,sub_zero,sq] using h

theorem p4Q2PZ37BKH_sum (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ) :
    ‖∑ i ∈ Finset.range N, I2[μ] (f i)‖^2 = (N:ℝ)^2*‖I2[μ] F‖^2 := by
  have e : (∑ i ∈ Finset.range N, f i) = (N:ℝ) • F := by
    ext U
    simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,one,shape]
    rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have h : (N:ℝ) ≠ 0 := by positivity
    have alg (x : ℝ) : (x-(N:ℝ)*m)/σ = (N:ℝ)*((x/N-m)/σ) := by
      rw [← mul_div_assoc,mul_sub,← mul_div_assoc,mul_comm (N:ℝ) x,show x*(N:ℝ)/N = x from (div_eq_iff h).mpr rfl]
    exact alg _
  rw [← map_sum,e,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

theorem p4Q2PZ37BKH_survival {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (d L J : ℝ) (hd : 0 < d) (hj : 0 < J)
    (mass : ∀ s : ℝ, s = 1 ∨ s = -1 → Real.exp (-L)/J ≤ ∫ U, GateH s d (F U) ∂μ) :
    d^2*(Real.exp (-L)/J)/2*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2 := by
  have e := p4Q2PZ37BKH_two μ F d _ hd mass
  refine (p4Q2PZ37BKG_prefix A hnorm y unit (fun i => I2[μ] (f i)) gram N 0 hn
    (Nat.zero_le _) (d^2*(Real.exp (-L)/J)) (by rw [Nat.cast_zero]; positivity) ?_).1
  rw [p4Q2PZ37BKH_sum μ N hn m σ F f shape one,mul_comm (d^2*_)]
  exact mul_le_mul_of_nonneg_left e (sq_nonneg _)

theorem p4Q2PZ37BKH_obstruction (b : ℕ → ℝ) (D v : ℝ) (N : ℕ)
    (mix : (∑ i ∈ Finset.range N, |b i|) ≤ D)
    (low : v/2*N ≤ ∑ i ∈ Finset.range N, b i) :
    v*N ≤ 2*D := by
  have h := (Finset.sum_le_sum (s := Finset.range N) (fun i _ => le_abs_self (b i))).trans mix
  linarith only [low,h]

theorem p4Q2PZ37BKH_joint {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (r : ℕ → E) (gram : ∀ i j, i ≤ j → ⟪r i,r j⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (N k : ℕ) (hn : 0 < N) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v)
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4) (variance : v*N^2 ≤ ‖∑ i ∈ Finset.range N, r i‖^2)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < δ) (span : δ ≤ 4*a*k)
    (V : Submodule ℝ H) (dense : Dense (V : Set H)) (tiny : c*a ≤ 1)
    (localGap : ∀ x ∈ V, ‖x‖ = 1 → c*a ≤ 1-‖(A^2) x‖^2) :
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  apply p4Q2PZ37BKG_joint A hnorm y unit r gram N k hn hk v hv short variance W err tail
    small a (c/2) δ ha (by positivity) hd span
  by_contra! h
  obtain ⟨x,hx,hu,e⟩ := p4Q2PZ37BJZ_dense (A^2) V dense (1-c/2*a)
    (by linarith only [tiny]) (by linarith only [h])
  linarith only [localGap x hx hu,e,sq_nonneg (1-‖(A^2) x‖)]

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_scatter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_gibbs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_cold
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_gate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_seed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_push
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_survival
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKH_joint
