import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSlabLineV1_PZ37BKF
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

theorem p4Q2PZ37BKG_swap (U : Cfg) (z : Site) (c m : ℝ) :
    OG c m (FlipG U) z = OG c m U (SiteG z) := by
  have a : SiteG (z+Un 1) = SiteG z + Un 1 := by funext i; fin_cases i <;> rfl
  have b : SiteG (z+Un 2) = SiteG z + Un 2 := by funext i; fin_cases i <;> rfl
  change c*((1-chi (U (SiteG z,1)*U (SiteG (z+Un 1),2)*
    (U (SiteG (z+Un 2),1))⁻¹*(U (SiteG z,2))⁻¹))-m) = _
  rw [a,b]
  rfl

theorem p4Q2PZ37BKG_axis {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) (rot : MeasurePreserving FlipG μ μ)
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (y : H) (c m : ℝ)
    (mat : ∀ n : ℕ, ⟪y,(A^(2*n)) y⟫_ℝ =
      ∫ U, OG c m U 0 * OG c m U (Axis 0 (2*n)) ∂μ) (n : ℕ) :
    (∫ U, OG c m U 0 * OG c m U (Axis 3 (2*n)) ∂μ) = ‖(A^n) y‖^2 := by
  have ct (z : Site) : Continuous (fun U => OG c m U z) :=
    continuous_const.mul ((p4Q2PZ37BHI_cont (BaseF z)).sub continuous_const)
  have e := integral_map_of_stronglyMeasurable (μ := μ) rot.measurable
    ((ct 0).mul (ct (Axis 3 (2*n)))).stronglyMeasurable
  rw [rot.map_eq] at e
  have k := p4Q2PZ37BKD_kernel A ad y 0 n
  simp only [mul_zero,pow_zero,ContinuousLinearMap.one_apply,zero_add] at k
  refine e.trans (Eq.trans ?_ ((mat n).symm.trans k))
  apply integral_congr_ae
  filter_upwards with U
  change OG c m (FlipG U) 0 * OG c m (FlipG U) (Axis 3 (2*n)) = _
  have a : SiteG (Axis 3 (2*n)) = Axis 0 (2*n) := by funext i; fin_cases i <;> rfl
  rw [p4Q2PZ37BKG_swap,p4Q2PZ37BKG_swap,a]
  rfl

theorem p4Q2PZ37BKG_row {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ → E) (b : ℕ → ℝ) (gram : ∀ i j, i ≤ j → ⟪r i,r j⟫_ℝ = b (j-i)) (n : ℕ) :
    ⟪∑ i ∈ Finset.range n, r i,r n⟫_ℝ = ∑ i ∈ Finset.range n, b (i+1) := by
  rw [sum_inner]
  have rev (k : ℕ) : (∑ i ∈ Finset.range k, b (k-i)) =
      ∑ i ∈ Finset.range k, b (i+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ',Finset.sum_range_succ (fun i => b (i+1)) k]
      simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  refine Eq.trans ?_ (rev n)
  exact Finset.sum_congr rfl fun i hi => gram i n (Finset.mem_range.mp hi).le

theorem p4Q2PZ37BKG_bounds {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ → E) (b : ℕ → ℝ) (gram : ∀ i j, i ≤ j → ⟪r i,r j⟫_ℝ = b (j-i))
    (pos : ∀ i, 0 ≤ b i) (anti : Antitone b) (N : ℕ) :
    N*(∑ i ∈ Finset.range N, b i) ≤ ‖∑ i ∈ Finset.range N, r i‖^2 ∧
    ‖∑ i ∈ Finset.range N, r i‖^2 ≤ 2*N*(∑ i ∈ Finset.range N, b i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have d := gram n n le_rfl
    rw [real_inner_self_eq_norm_sq,Nat.sub_self] at d
    have e := p4Q2PZ37BKG_row r b gram n
    have a : (∑ i ∈ Finset.range n, b (i+1)) + b 0 =
        (∑ i ∈ Finset.range n, b i) + b n :=
      (Finset.sum_range_succ' b n).symm.trans (Finset.sum_range_succ b n)
    have h : (n:ℝ)*b n ≤ ∑ i ∈ Finset.range n, b (i+1) := by
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.range n) (f := fun _ => b n)
          (g := fun i => b (i+1)) fun i hi => anti (Finset.mem_range.mp hi))
    rw [Finset.sum_range_succ b,Finset.sum_range_succ r,norm_add_sq_real,Nat.cast_succ]
    constructor
    · linarith only [ih.1,h,d,e,a]
    · linarith only [ih.2,d,e,a,pos 0,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pos n)]

theorem p4Q2PZ37BKG_convex (q : ℕ → ℝ) (M : ℝ) (cap : ∀ j, q j ≤ M)
    (rp : ∀ j, 0 ≤ 2*(q j-2*q (j+1)+q (j+2))) : Antitone q := by
  apply antitone_nat_of_succ_le
  intro j
  by_contra! h
  let d := q (j+1)-q j
  have hd : 0 < d := sub_pos.mpr h
  have slope (n : ℕ) : d ≤ q (j+n+1)-q (j+n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      change d ≤ q (j+n+2)-q (j+n+1)
      linarith only [rp (j+n),ih]
  have grow (n : ℕ) : q j + n*d ≤ q (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith only [ih,slope n]
  obtain ⟨n,hn⟩ := exists_nat_gt ((M-q j)/d)
  linarith only [(div_lt_iff₀ hd).mp hn,grow n,cap (j+n)]

local notation "RG" => (fun (b D : ℕ → ℝ) (M : ℝ) =>
  ∀ s : ℝ, s = 1 ∨ s = -1 →
    (∀ j, b j + s*D j ≤ M) ∧
    ∀ j, 0 ≤ 2*((b j+s*D j)-2*(b (j+1)+s*D (j+1))+(b (j+2)+s*D (j+2))))

theorem p4Q2PZ37BKG_diag (b D : ℕ → ℝ) (M : ℝ) (rp : RG b D M) (j : ℕ) :
    |D j-D (j+1)| ≤ b j-b (j+1) := by
  have h (s : ℝ) (hs : s = 1 ∨ s = -1) :=
    p4Q2PZ37BKG_convex (fun i => b i+s*D i) M (rp s hs).1 (rp s hs).2 (Nat.le_succ j)
  exact abs_le.mpr ⟨by linarith only [h 1 (Or.inl rfl)],by linarith only [h (-1) (Or.inr rfl)]⟩

theorem p4Q2PZ37BKG_corner (b P Q : ℕ → ℝ) (M : ℝ) (j : ℕ)
    (hp : RG b P M) (hq : RG b Q M) (meet : P (j+2) = Q (j+1)) :
    |P (j+1)-Q j| ≤ b j-b (j+2) := by
  obtain ⟨a,c⟩ := abs_le.mp (p4Q2PZ37BKG_diag b P M hp (j+1))
  obtain ⟨d,e⟩ := abs_le.mp (p4Q2PZ37BKG_diag b Q M hq j)
  exact abs_le.mpr ⟨by linarith only [a,e,meet],by linarith only [c,d,meet]⟩

theorem p4Q2PZ37BKG_line {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ → E) (b : ℕ → ℝ) (M : ℝ) (N : ℕ)
    (pos : ∀ i, 0 ≤ b i) (cap : b 1 ≤ b 0) (diag : ∀ i < N, ‖r i‖^2 ≤ 4*b 0)
    (data : ∀ j < N, ∀ i < j, ∃ P Q : ℕ → ℝ, RG b P M ∧ RG b Q M ∧
      P (j-i+1) = Q (j-i) ∧ ⟪r i,r j⟫_ℝ = 2*(P (j-i)-Q (j-i-1))) :
    ‖∑ i ∈ Finset.range N, r i‖^2 ≤ 12*N*b 0 := by
  let C := fun k => b (k-1)+b k
  have step (j : ℕ) (hj : j < N) (i : ℕ) (hi : i < j) :
      ⟪r i,r j⟫_ℝ ≤ 2*(C (j-i)-C (j-i+1)) := by
    obtain ⟨P,Q,hp,hq,meet,e⟩ := data j hj i hi
    have a : j-i-1+1 = j-i := by omega
    have d : j-i-1+2 = j-i+1 := by omega
    have t := p4Q2PZ37BKG_corner b P Q M (j-i-1) hp hq (by rw [a,d,meet])
    rw [a,d] at t
    unfold C
    rw [show j-i+1-1 = j-i by omega]
    linarith only [e,(abs_le.mp t).2]
  have h := p4Q2PZ37BKF_line r C (2*b 0) (4*b 0) N
    (by change b 0+b 1 ≤ _; linarith only [cap]) (fun i => add_nonneg (pos _) (pos _)) diag step
  linarith only [h]

theorem p4Q2PZ37BKG_power {X ι : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset ι) (v : ι → X → ℝ)
    (cv : ∀ i, Continuous (v i)) (K : X × X → ℝ) (ck : Continuous K)
    (gram : ∀ z : X × X, K z = ∑ i ∈ s, v i z.1*v i z.2)
    (f : X → ℝ) (cf : Continuous f) (n : ℕ) :
    0 ≤ ∫ z : X × X, f z.1*f z.2*K z^n ∂μ.prod μ := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero,mul_one,integral_prod_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    let g := fun (i : ι) (x : X) => f x*v i x
    have cg (i : ι) : Continuous (g i) := cf.mul (cv i)
    let F := fun (i : ι) (z : X × X) => g i z.1*g i z.2*K z^n
    have it (i : ι) : Integrable (F i) (μ.prod μ) :=
      ((((cg i).comp continuous_fst).mul ((cg i).comp continuous_snd)).mul
        (ck.pow n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have e : (fun z : X × X => f z.1*f z.2*K z^(n+1)) =
        fun z => ∑ i ∈ s, F i z := by
      funext z
      rw [pow_succ,← mul_assoc,gram z,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold F g
      rw [gram z]
      ring
    rw [e,integral_finset_sum s (fun i _ => it i)]
    exact Finset.sum_nonneg fun i _ => ih (g i) (cg i)

theorem p4Q2PZ37BKG_exp {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f K : X → ℝ) (cf : Continuous f) (ck : Continuous K)
    (mom : ∀ n : ℕ, 0 ≤ ∫ x, f x*K x^n ∂μ) (β : ℝ) (hb : 0 ≤ β) :
    0 ≤ ∫ x, f x*Real.exp (β*K x) ∂μ := by
  have series (t : ℝ) : HasSum (fun n : ℕ => t^n/(n.factorial:ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  let F := fun (n : ℕ) (x : X) => f x*((β*K x)^n/(n.factorial:ℝ))
  let B := fun (n : ℕ) (x : X) => |f x| *(|β*K x|^n/(n.factorial:ℝ))
  have cb : Continuous (fun x => β*K x) := continuous_const.mul ck
  have bd (x : X) : HasSum (fun n => B n x) (|f x| *Real.exp |β*K x|) :=
    (series |β*K x|).mul_left _
  have it : Integrable (fun x => ∑' n, B n x) μ := by
    simp_rw [fun x => (bd x).tsum_eq]
    exact (cf.abs.mul (Real.continuous_exp.comp cb.abs)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have conv : HasSum (fun n => ∫ x, F n x ∂μ) (∫ x, f x*Real.exp (β*K x) ∂μ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence (F := F)
      (f := fun x => f x*Real.exp (β*K x)) B (fun n =>
        (cf.mul ((cb.pow n).div_const _)).aestronglyMeasurable) ?_
      (Eventually.of_forall fun x => (bd x).summable) it
      (Eventually.of_forall fun x => (series (β*K x)).mul_left _)
    intro n
    filter_upwards with x
    simp only [F,B,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,Nat.abs_cast]
    exact le_rfl
  rw [← conv.tsum_eq]
  apply tsum_nonneg
  intro n
  have e : F n = fun x => (β^n/(n.factorial:ℝ))*(f x*K x^n) := by
    funext x
    unfold F
    rw [mul_pow]
    ring
  rw [e,integral_const_mul]
  exact mul_nonneg (by positivity) (mom n)

theorem p4Q2PZ37BKG_cross {X ι : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Finset ι) (p : ι → X → G)
    (cp : ∀ i, Continuous (p i)) (f : X → ℝ) (cf : Continuous f) (β : ℝ) (hb : 0 ≤ β) :
    0 ≤ ∫ z : X × X, f z.1*f z.2*
      Real.exp (β*(∑ i ∈ s, chi ((p i z.1)⁻¹*p i z.2))) ∂μ.prod μ := by
  let K := fun z : X × X => ∑ i ∈ s, chi ((p i z.1)⁻¹*p i z.2)
  let v := fun (i : ι × Fin 4) (x : X) => CoordZ (p i.1 x) i.2
  have cv (i : ι × Fin 4) : Continuous (v i) :=
    p4Q2PZ37AWJ_char_cont.comp (continuous_const.mul (cp i.1))
  have ck : Continuous K := continuous_finset_sum _ fun i _ =>
    p4Q2PZ37AWJ_char_cont.comp (((cp i).comp continuous_fst).inv.mul ((cp i).comp continuous_snd))
  have gram (z : X × X) : K z = ∑ i ∈ s ×ˢ (Finset.univ : Finset (Fin 4)), v i z.1*v i z.2 := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => (p4Q2PZ37BGZ_orbit (p i z.1) (p i z.2)).symm
  exact p4Q2PZ37BKG_exp (μ.prod μ) (fun z => f z.1*f z.2) K
    ((cf.comp continuous_fst).mul (cf.comp continuous_snd)) ck
    (p4Q2PZ37BKG_power μ _ v cv K ck gram f cf) β hb

local notation "LoopG" => (fun i : ℕ => Face (BaseF (Axis 3 (2*i))))
local notation "MeanG" => (fun (N : ℕ) (U : Cfg) =>
  (∑ i ∈ Finset.range N, WilsonX (LoopG i) U)/(N:ℝ))
local notation "BoxG" => (fun N : ℕ =>
  Finset.biUnion (Finset.range N) (fun i => Supp (LoopG i)))
local notation "CutG" => (fun (s t : ℝ) => min 1 (max 0 (s*t-1/2)))

theorem p4Q2PZ37BKG_extreme (N : ℕ) (hn : 0 < N) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ U : Cfg, MeanG N U = s := by
  have ex : ∃ g : G, chi g = s := by
    rcases hs with e|e
    · refine ⟨1,?_⟩
      rw [e,(p4Q2PZ37BCO_character 1 1).1]
      change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
      norm_num
    · obtain ⟨z,hz,_⟩ := p4Q2PZ37BCU_face
      refine ⟨z,?_⟩
      rw [e,(p4Q2PZ37BCO_character z 1).1,hz]
      norm_num
  obtain ⟨g,hg⟩ := ex
  let U : Cfg := fun e => if e.2 = 1 ∧ e.1 2 = 0 then g else 1
  have h (i : ℕ) : WilsonX (LoopG i) U = s := by
    refine (congrArg chi (p4Q2PZ37BCO_face (BaseF (Axis 3 (2*i))) U).2).trans ?_
    let z := Axis 3 (2*i)
    change chi (U (z,1)*U (z+Un 1,2)*(U (z+Un 2,1))⁻¹*(U (z,2))⁻¹) = s
    have a : U (z,1) = g := by apply if_pos; exact ⟨rfl,rfl⟩
    have b : U (z+Un 1,2) = 1 := by apply if_neg; exact fun e => (by decide : (2 : Fin 4) ≠ 1) e.1
    have c : U (z+Un 2,1) = 1 := by
      apply if_neg
      intro e
      have bad : (1 : ℤ) = 0 := e.2
      exact one_ne_zero bad
    have d : U (z,2) = 1 := by apply if_neg; exact fun e => (by decide : (2 : Fin 4) ≠ 1) e.1
    rw [a,b,c,d,inv_one,mul_one,mul_one,mul_one,hg]
  refine ⟨U,?_⟩
  have hN : (N:ℝ) ≠ 0 := by positivity
  change (∑ i ∈ Finset.range N, WilsonX (LoopG i) U)/(N:ℝ) = s
  rw [Finset.sum_congr rfl (fun i _ => h i),Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact (div_eq_iff hN).mpr (mul_comm _ _)

theorem p4Q2PZ37BKG_events (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ D : Finset IE, SK β D ∘ₘ μ = μ) (N : ℕ) (hn : 0 < N)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Continuous (MeanG N) ∧ 0 < ∫ U, CutG s (MeanG N U) ∂μ := by
  have hc : Continuous (MeanG N) :=
    (continuous_finset_sum (Finset.range N) fun i _ =>
      (p4Q2PZ37BCO_observable (LoopG i)).1).div_const _
  have cc : Continuous (CutG s) :=
    continuous_const.min (continuous_const.max ((continuous_const.mul continuous_id).sub continuous_const))
  let f : Obs := ⟨fun U => CutG s (MeanG N U),cc.comp hc⟩
  have loc : Local (BoxG N) f := by
    intro X Y h
    apply congrArg (CutG s)
    apply congrArg (fun t : ℝ => t/(N:ℝ))
    apply Finset.sum_congr rfl
    intro i hi'
    apply (p4Q2PZ37BCO_observable (LoopG i)).2.1 X Y
    intro e he
    exact h e (Finset.mem_biUnion.mpr ⟨i,hi',he⟩)
  obtain ⟨U,hU⟩ := p4Q2PZ37BKG_extreme N hn s hs
  refine ⟨hc,p4Q2PZ37BCU_positive β μ _ (hi _) f loc
    (fun _ => le_min zero_le_one (le_max_left _ _)) U ?_⟩
  change 0 < min (1:ℝ) (max 0 (s*MeanG N U-1/2))
  rw [hU]
  rcases hs with e|e <;> rw [e] <;> norm_num

theorem p4Q2PZ37BKG_variance (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ D : Finset IE, SK β D ∘ₘ μ = μ) (N : ℕ) (hn : 0 < N) :
    ∃ p : ℝ, 0 < p ∧ ∀ m : ℝ, p ≤ ∫ U, (MeanG N U-m)^2 ∂μ := by
  obtain ⟨hc,lo⟩ := p4Q2PZ37BKG_events β μ hi N hn (-1) (Or.inr rfl)
  have up := (p4Q2PZ37BKG_events β μ hi N hn 1 (Or.inl rfl)).2
  let g := fun (s : ℝ) (U : Cfg) => CutG s (MeanG N U)
  have ig (s : ℝ) : Integrable (g s) μ :=
    (continuous_const.min (continuous_const.max ((continuous_const.mul hc).sub
      continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let p := min (∫ U, g (-1) U ∂μ) (∫ U, g 1 U ∂μ)
  have hp : 0 < p := lt_min lo up
  refine ⟨((1/2-(-1/2))/2)^2*p,by positivity,fun m =>
    p4Q2PZ37BKF_events μ ⟨MeanG N,hc⟩ _ _ (ig (-1)) (ig 1)
      (-1/2) (1/2) p (by norm_num) (min_le_left _ _) (min_le_right _ _) ?_ ?_ m⟩
  · intro U
    refine ⟨min_le_left _ _,fun h => ?_⟩
    change MeanG N U ≤ -1/2
    have e : 0 < max 0 ((-1)*MeanG N U-1/2) := lt_of_lt_of_le h (min_le_right _ _)
    rcases lt_max_iff.mp e with t|t <;> linarith
  · intro U
    refine ⟨min_le_left _ _,fun h => ?_⟩
    change 1/2 ≤ MeanG N U
    have e : 0 < max 0 (1*MeanG N U-1/2) := lt_of_lt_of_le h (min_le_right _ _)
    rcases lt_max_iff.mp e with t|t <;> linarith

theorem p4Q2PZ37BKG_entropy {ι : Type} (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : ι → Finset IE) (T : ι → Cfg → Cfg)
    (s : Finset ι) (w cost : ι → ℝ) (L J : ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1)
    (budget : (∑ i ∈ s, w i*(cost i + Real.log (w i))) ≤ L)
    (ht : ∀ i ∈ s, GoodV (D i) (T i)) (inv : ∀ i ∈ s, Function.Involutive (T i))
    (g h : ι → Cfg → ℝ) (cg : ∀ i ∈ s, Continuous (g i))
    (ih : ∀ i ∈ s, Integrable (h i) μ) (nn : ∀ i ∈ s, ∀ U, 0 ≤ h i U)
    (k : ι → ℝ) (mass : ∀ i ∈ s, Real.exp (k i-cost i) ≤ ∫ U, h i U ∂μ)
    (ratio : ∀ i ∈ s, ∀ U, 0 < h i U → Real.exp (-k i) ≤ RatioX β (D i) (T i) U)
    (hit : ∀ i ∈ s, ∀ U, h i U ≤ g i (T i U))
    (F : Cfg → ℝ) (hf : Integrable F μ)
    (cover : ∀ U, (∑ i ∈ s, g i U) ≤ J*F U) :
    Real.exp (-L) ≤ J*(∫ U, F U ∂μ) := by
  apply p4Q2PZ37BKF_channels μ s w cost L J pos prob budget g
    (fun i hi' => (cg i hi').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ F hf cover
  intro i hi'
  have e := p4Q2PZ37BKF_transport β μ hi (D i) (T i) (ht i hi') (inv i hi')
    (g i) (h i) (cg i hi') (ih i hi') (k i) _ (mass i hi') (nn i hi') (ratio i hi') (hit i hi')
  rw [← Real.exp_add,show -k i+(k i-cost i) = -cost i by ring] at e
  exact e

theorem p4Q2PZ37BKG_prefix {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (r : ℕ → E) (gram : ∀ i j, i ≤ j → ⟪r i,r j⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (N k : ℕ) (hn : 0 < N) (hk : k ≤ N) (v : ℝ)
    (short : (k:ℝ) ≤ v*N/4) (variance : v*N^2 ≤ ‖∑ i ∈ Finset.range N, r i‖^2) :
    v/2*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2 ∧ v/4 ≤ ‖(A^k) y‖^2 := by
  let b := fun i : ℕ => ‖(A^i) y‖^2
  have anti : Antitone b := by
    apply antitone_nat_of_succ_le
    intro n
    unfold b
    rw [pow_succ' A n,ContinuousLinearMap.mul_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hnorm)) 2
  have e := (p4Q2PZ37BKG_bounds r b gram (fun _ => sq_nonneg _) anti N).2
  have low : v/2*N ≤ ∑ i ∈ Finset.range N, b i := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by positivity)
    linarith only [variance,e]
  have u := p4Q2PZ37BKD_prefix b anti (by simp [b,unit]) N k hn hk (v/2)
    (by linarith only [short]) low (sq_nonneg _)
  exact ⟨low,by rw [show v/4 = v/2/2 by ring]; exact u⟩

theorem p4Q2PZ37BKG_joint {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (r : ℕ → E) (gram : ∀ i j, i ≤ j → ⟪r i,r j⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (N k : ℕ) (hn : 0 < N) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v)
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4) (variance : v*N^2 ≤ ‖∑ i ∈ Finset.range N, r i‖^2)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd : 0 < δ) (span : δ ≤ 4*a*k)
    (gap : c*a ≤ 1-‖A^2‖) :
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  have late := (p4Q2PZ37BKG_prefix A hnorm y unit r gram N (2*k) hn hk v short variance).2
  rw [pow_mul] at late
  have kp : k ≠ 0 := by
    intro e
    rw [e,Nat.cast_zero,mul_zero] at span
    exact hd.not_ge span
  have hr : 0 < ‖A^2‖ := by
    apply norm_pos_iff.mpr
    intro e
    rw [e,zero_pow kp,ContinuousLinearMap.zero_apply,norm_zero] at late
    linarith only [late,hv]
  have hu : ‖A^2‖ ≤ 1 := by linarith only [gap,mul_pos hc ha]
  refine ⟨?_,hr,?_,?_⟩
  · rw [pow_mul] at tail
    linarith only [late,tail,small]
  · rw [le_div_iff₀ (by positivity : 0 < 2*a)]
    linarith only [gap,Real.log_le_sub_one_of_pos hr]
  · exact p4Q2PZ37BJU_ceiling (A^2) y (fun j => ‖((A^2)^j) y‖^2) (fun _ => rfl)
      0 k _ a δ 1 (v/4) le_rfl hr hu ha hd one_pos (by positivity) span
      (by simp [unit]) (by simpa only [zero_add] using late)

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_axis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_bounds
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_convex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_diag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_corner
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_line
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_exp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_extreme
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_events
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_prefix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKG_joint
