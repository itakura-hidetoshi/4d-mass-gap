import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAffinityV1_PZ37BKQ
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

local notation "Ix" => (Fin 3 × Bool)
local notation "Pot" => (fun (v : Ix → G) (y : G) => ∑ i : Ix, chi (y * v i))

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Proj" => (fun (v : Ix → G) (g : G) => ∑ i : Ix, chi (g⁻¹ * v i))
local notation "Wt" => (fun (v : Ix → G) (b : ℝ) (y : G) => Real.exp (b * Pot v y))
local notation "Part" => (fun (v : Ix → G) (b : ℝ) => ∫ y : G, Wt v b y ∂DH)
local notation "Resp" => (fun (v : Ix → G) (g : G) (b : ℝ) =>
  (∫ y : G, chi (y*g) * Wt v b y ∂DH) / Part v b)
local notation "Put" => (fun (U : Cfg) (e : IE) (y : G) (f : IE) => ite (f = e) y (U f))
local notation "Chart" => (fun (e : IE) (p : Ix → IP) (j : Ix → Fin 4) =>
  Function.Injective p ∧ Finset.image p Finset.univ = Inc (Singleton.singleton e) ∧ (fun i : Ix => IR (p i) (j i)) = (fun _i : Ix => e))
local notation "Stap" => (fun (U : Cfg) (p : IP) (j : Fin 4) =>
  ite (j = 0) (U (IR p 1) * (U (IR p 2))⁻¹ * (U (IR p 3))⁻¹)
    (ite (j = 1) ((U (IR p 2))⁻¹ * (U (IR p 3))⁻¹ * U (IR p 0))
    (ite (j = 2) ((U (IR p 1))⁻¹ * (U (IR p 0))⁻¹ * U (IR p 3))
    (U (IR p 2) * (U (IR p 1))⁻¹ * (U (IR p 0))⁻¹))))
local notation "Six" => (fun (U : Cfg) (p : Ix → IP) (j : Ix → Fin 4) (i : Ix) =>
  Stap U (p i) (j i))

local notation "PJ" => (fun i : ℕ => BaseF (Axis 3 (2*i)))
local notation "EJ" => (fun i : ℕ => ((Axis 3 (2*i),1) : IE))
local notation "CJ" => (fun (b : ℝ) (i : ℕ) (X : Obs) =>
  (⟨RefJ b {EJ i} X,p4Q2PZ37AZF_refresh_cont b {EJ i} X X.continuous⟩ : Obs))
local notation "OffJ" => (fun (i : ℕ) (U V : Cfg) => ∀ e : IE, e ≠ EJ i → U e = V e)
local notation "LocJ" => (fun (i : ℕ) (X : Obs) => ∀ U V : Cfg,
  (∀ k : Fin 4, U (IR (PJ i) k) = V (IR (PJ i) k)) → X U = X V)
local notation "RflJ" => (fun (D : Finset IE) (b : Cfg → IE → G) (U : Cfg) (e : IE) =>
  if e ∈ D then b U e * (U e)⁻¹ * b U e else U e)


local notation "CK" => (fun (b : ℝ) (C : Finset IE) (X : Obs) =>
  (⟨RefJ b C X,p4Q2PZ37AZF_refresh_cont b C X X.continuous⟩ : Obs))
local notation "OffK" => (fun (D : Finset IE) (U V : Cfg) => ∀ e ∉ D, U e = V e)
local notation "OwnK" => (fun (D C : Finset IE) (X : Obs) =>
  ∀ U V : Cfg, OffK D U V → (∀ e ∈ C, U e = V e) → X U = X V)
local notation "ClosedK" => (fun (D C : Finset IE) =>
  ∀ p ∈ Inc C, ∀ k : Fin 4, IR p k ∈ D → IR p k ∈ C)
local notation "EK" => (fun n : ℕ => ((Axis 3 n,1) : IE))
local notation "BeltK" => (fun N : ℕ => Finset.image EK (Finset.range (2*N)))
local notation "StepK" => (fun (D : Finset IE) (e f : IE) =>
  e ∈ D ∧ f ∈ D ∧ ∃ p : IP, ∃ i j : Fin 4, IR p i = e ∧ IR p j = f)
local notation "RadK" => (fun v : Ix → G => Real.sqrt (∑ i : Ix, ∑ j : Ix, chi ((v i)⁻¹*v j)))
local notation "ActK" => p4Q2PZ37AYE_action

local notation "ZL" => (fun (n r : ℕ) => Axis 3 n + Axis 2 r)
local notation "EL" => (fun (i : ℕ × ℕ) => ((ZL i.1 i.2,1) : IE))
local notation "StripL" => (fun N W : ℕ =>
  Finset.image EL ((Finset.range (2*N)) ×ˢ (Finset.range W)))
local notation "CutL" => (fun n r : ℕ => ((ZL n r,⟨(1,3),by decide⟩) : IP))
local notation "CrossL" => (fun n W : ℕ => Finset.image (CutL n) (Finset.range W))
local notation "RateL" => (fun t : ℝ => (Real.exp (2*t)-1)/(Real.exp (2*t)+1))
local notation "TurnL" => (fun (q : G) (x : G) => q*(q*x))
local notation "QL" => (fun (w q : G) (c s : ℝ) =>
  chi q = c ∧ ∀ z : G, chi (q*z) = c*chi z+s*chi (z*w))
local notation "GramL" => (fun (q : ℝ) (i j : ℕ) => (q^2)^(((j:ℤ)-(i:ℤ)).natAbs))

local notation "LeftM" => (fun (D : Finset IE) (n : ℕ) =>
  D.filter (fun e => e.1 3 ≤ (n:ℤ)))
local notation "FixM" => (fun (C : Finset IE) (X : Obs) => ∀ U V, OffK C U V → X U = X V)
local notation "AvM" => p4Q2PZ37AYF_average
local notation "TraceM" => (fun (S : Finset IP) (U : Cfg) => ∑ p ∈ S, chi (IH U p))
local notation "WeightM" => (fun (b : ℝ) (S : Finset IP) (U : Cfg) => Real.exp (-b*TraceM S U))
local notation "CenterM[" μ "]" => (fun (D : Finset IE) (X : Obs) =>
  ∀ H : Obs, FixM D H → ⟪I2[μ] H,I2[μ] X⟫_ℝ = 0)
local notation "ResidM" => (fun (b : ℝ) (D : Finset IE) (X : Obs) => X - CK b D X)
local notation "JumpM" => (fun (M : Obs) (T : Cfg → Cfg) (U : Cfg) => M (T U)-M U)
local notation "MixM" => (fun (R H : Obs) (T : Cfg → Cfg) (U : Cfg) =>
  1+(H U+H (T U))*(R U-1))
local notation "SwitchM" => (fun (T : Cfg → Cfg) (H : Obs) (t : ℝ) (U : Cfg) =>
  if t < H U+H (T U) then T U else U)
local notation "ScoreP" => (fun a j m n r s : ℝ =>
  1-((a^2-m)/r)^2-((a*j-n)/s)^2)

theorem p4Q2PZ37BKR_sphere (R : ℝ) (f g : ℝ → ℝ)
    (df : ∀ x, HasDerivAt f (g x) x) (cg : Continuous g) :
    (∫ t in (0:ℝ)..Real.pi, Real.exp (R*Real.cos t) * Real.sin t ^ 2 *
      ((3*Real.cos t-R*Real.sin t^2)*f (Real.cos t) -
        Real.sin t^2*g (Real.cos t))) = 0 := by
  let F := fun t : ℝ => Real.exp (R*Real.cos t)*Real.sin t^3*f (Real.cos t)
  let D := fun t : ℝ => Real.exp (R*Real.cos t) * Real.sin t ^ 2 *
      ((3*Real.cos t-R*Real.sin t^2)*f (Real.cos t) -
        Real.sin t^2*g (Real.cos t))
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df x).continuousAt
  have cd : Continuous D := by unfold D; fun_prop
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have h := ((((Real.hasDerivAt_cos t).const_mul R).exp).mul
      ((Real.hasDerivAt_sin t).pow 3)).mul ((df (Real.cos t)).comp t (Real.hasDerivAt_cos t))
    convert h using 1
    simp [D]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (cd.intervalIntegrable (0:ℝ) Real.pi)
  change (∫ t in (0:ℝ)..Real.pi, D t) = 0
  rw [h]
  simp [F]

theorem p4Q2PZ37BKR_block {X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (N : ℕ) (r : X → ℝ) (a : ℕ → X → ℝ)
    (L : ℝ) (hl : 0 < L)
    (ir : Integrable (fun x => (r x)^2) ν) (norm : (∫ x, (r x)^2 ∂ν) = 1)
    (ia : Integrable (fun x => (∏ i ∈ Finset.range N, a i x)^2) ν)
    (ip : Integrable (fun x => r x * ∏ i ∈ Finset.range N, a i x) ν)
    (cap : ∀ i < N, ∀ x, (a i x)^2 ≤ L^2) :
    (∫ x, r x * ∏ i ∈ Finset.range N, a i x ∂ν) ≤ L^N := by
  apply p4Q2PZ37BKQ_overlap ν r (fun x => ∏ i ∈ Finset.range N, a i x)
    (L^N) (pow_pos hl N) ir ia ip norm
  have b (x : X) : (∏ i ∈ Finset.range N, a i x)^2 ≤ (L^N)^2 := by
    rw [← Finset.prod_pow,show (L^N)^2 = (L^2)^N by rw [← pow_mul,← pow_mul,Nat.mul_comm]]
    simpa using (Finset.prod_le_prod (s := Finset.range N)
      (fun i _ => sq_nonneg (a i x)) (fun i hi => cap i (Finset.mem_range.mp hi) x))
  exact (integral_mono ia (integrable_const ((L^N)^2)) b).trans_eq (by simp)

theorem p4Q2PZ37BKR_average {X : Type} [MeasurableSpace X] (ν : Measure X)
    (N : ℕ) (r a : X → ℝ) (L : ℝ) (hl : 0 < L)
    (ir : Integrable (fun x => (r x)^2) ν) (norm : (∫ x, (r x)^2 ∂ν) = 1)
    (ia : Integrable (fun x => (a x)^2) ν) (ip : Integrable (fun x => r x*a x) ν)
    (M : ℕ → ℝ) (base : M 0 ≤ 1)
    (step : ∀ i < N, M (i+1) ≤ M i * L^2)
    (last : (∫ x, (a x)^2 ∂ν) ≤ M N) :
    (∫ x, r x*a x ∂ν) ≤ L^N := by
  apply p4Q2PZ37BKQ_overlap ν r a _ (pow_pos hl N) ir ia ip norm
  apply last.trans
  have h (i : ℕ) (hi : i ≤ N) : M i ≤ (L^i)^2 := by
    induction i with
    | zero => simpa using base
    | succ j ih =>
      rw [pow_succ L j,mul_pow]
      exact (step j hi).trans (mul_le_mul_of_nonneg_right (ih (by omega)) (sq_nonneg L))
  exact h N le_rfl

theorem p4Q2PZ37BKR_price (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H R : Obs) (K : ℝ) (lo : ∀ U, 0 ≤ H U)
    (cap : ∀ U, 0 ≤ R U ∧ R U ≤ K)
    (eq : ∀ U, R U-1 = (H U+H (T U))*(RatioX b D T U-1))
    (seed : ∀ U, 0 < H U → RatioX b D T U ≤ 1) :
    ‖I2[μ] (R-1)‖^2 ≤ K*(∫ U, H U ∂μ) := by
  let M : Obs := R-1
  have h := p4Q2PZ37BKM_exchange b μ hi D T ht inv H M
  have e : (∫ U, M U*M U ∂μ) = ∫ U, H U*((1-RatioX b D T U)*JumpM M T U) ∂μ := by
    rw [← h]
    apply integral_congr_ae
    filter_upwards with U
    exact congrArg (fun y => M U*y) (eq U)
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner]
  change (∫ U, M U*M U ∂μ) ≤ _
  rw [e,← integral_const_mul]
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  have c : Continuous (fun U => H U*((1-RatioX b D T U)*JumpM M T U)) :=
    H.continuous.mul ((continuous_const.sub cr).mul ((M.continuous.comp ht.1).sub M.continuous))
  refine integral_mono (p4Q2PZ37BHD_int μ _ c)
    ((p4Q2PZ37BHD_int μ H H.continuous).const_mul K) (fun U => ?_)
  change H U*((1-RatioX b D T U)*(R (T U)-1-(R U-1))) ≤ K*H U
  rw [mul_comm K]
  rcases (lo U).eq_or_lt with h₀|h₀
  · rw [← h₀,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ h₀.le
  have d : R (T U)-1-(R U-1) ≤ K := by linarith [(cap U).1,(cap (T U)).2]
  exact (mul_le_mul_of_nonneg_left d (sub_nonneg.mpr (seed U h₀))).trans
    (by nlinarith [mul_nonneg (pr U).le ((cap U).1.trans (cap U).2)])

theorem p4Q2PZ37BKR_obstruction (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H F A : Obs) (α B L : ℝ) (N : ℕ) (ha : 0 < α) (hb : 0 ≤ B)
    (act : ∀ U, A U = b*(ActK (Inc D) (T U)-ActK (Inc D) U))
    (rng : ∀ U, 0 ≤ H U ∧ H U ≤ 1)
    (seed : ∀ U, 0 < H U → α ≤ A U ∧ A U ≤ B)
    (aff : (∫ U, Real.exp (-(A U)/2) ∂μ) ≤ L^N) :
    ∃ R : Obs, (∀ U, R U-1 = (H U+H (T U))*(RatioX b D T U-1)) ∧
      (∀ U, 0 ≤ R U ∧ R U ≤ Real.exp B) ∧
      (∫ U, H U ∂μ) ≤ Real.exp (B/2)*L^N ∧
      (∫ U, F U*(R U-1) ∂μ)^2 ≤
        ‖I2[μ] F‖^2 * (Real.exp B * (Real.exp (B/2)*L^N)) := by
  obtain ⟨R,eq,cap,_⟩ := p4Q2PZ37BKM_density b μ hi D T ht inv H α B ha hb rng
    (fun U h => by rw [← act U]; exact seed U h)
  have m := (p4Q2PZ37BKQ_cost μ A H B (fun U => (rng U).2) (fun U h => (seed U h).2)).trans
    (mul_le_mul_of_nonneg_left aff (Real.exp_pos _).le)
  refine ⟨R,eq,cap,m,?_⟩
  have p := p4Q2PZ37BKR_price b μ hi D T ht inv H R (Real.exp B) (fun U => (rng U).1) cap eq
    (fun U h => by
      rw [p4Q2PZ37BKO_ratio,← act U]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha.le.trans (seed U h).1)))
  have cc : |⟪I2[μ] F,I2[μ] (R-1)⟫_ℝ| ≤ ‖I2[μ] F‖*‖I2[μ] (R-1)‖ := by
    simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (I2[μ] F) (I2[μ] (R-1))
  have k := pow_le_pow_left₀ (abs_nonneg _) cc 2
  rw [sq_abs,mul_pow,p4Q2PZ37BJR_inner] at k
  exact k.trans (mul_le_mul_of_nonneg_left
    (p.trans (mul_le_mul_of_nonneg_left m (Real.exp_pos _).le)) (sq_nonneg _))

theorem p4Q2PZ37BKR_soft (τ x : ℝ) (ht : 0 < τ) :
    |x/(τ+|x|)| ≤ 1 ∧ |x|-τ ≤ x*(x/(τ+|x|)) := by
  have hp : 0 < τ+|x| := by positivity
  constructor
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  rw [← mul_div_assoc,le_div_iff₀ hp]
  nlinarith [sq_abs x,sq_nonneg τ]

theorem p4Q2PZ37BKR_swap (ε s t : ℝ) (he : 0 ≤ ε) (hu : ε ≤ 1)
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    let p := (1+ε*(t-s)/2)/2
    let q := (1+ε*(s-t)/2)/2
    0 ≤ p ∧ p ≤ 1 ∧ p+q = 1 ∧ 1-p+q = 1+ε/2*(s-t) := by
  have h := mul_le_mul_of_nonneg_left (show |t-s| ≤ 2 by
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hs).2,(abs_le.mp ht).1],
      by linarith [(abs_le.mp hs).1,(abs_le.mp ht).2]⟩) he
  have k : |ε*(t-s)| ≤ 2 := by rw [abs_mul,abs_of_nonneg he]; linarith
  obtain ⟨a,b⟩ := abs_le.mp k
  dsimp
  refine ⟨by linarith,by linarith,by ring,by ring⟩

theorem p4Q2PZ37BKR_bound (b : ℝ) (D : Finset IE) (S : Obs) (hs : ∀ U, |S U| ≤ 1)
    (U : Cfg) : |CK b D S U| ≤ 1 := by
  letI := p4Q2PZ37AYY_single_probability b D U
  change |∫ V, S V ∂Single b D U| ≤ 1
  have h := norm_integral_le_integral_norm (μ := Single b D U) (fun V => S V)
  rw [Real.norm_eq_abs] at h
  exact h.trans ((integral_mono (p4Q2PZ37BHD_int (Single b D U) S S.continuous).norm
    (integrable_const (1:ℝ)) (fun V => by simpa only [Real.norm_eq_abs] using hs V)).trans_eq
      (by simp))

theorem p4Q2PZ37BKR_exchange (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (F S : Obs) :
    (∫ U, F U*(S U-CK b D S U) ∂μ) =
      ∫ U, (F U-CK b D F U)*S U ∂μ := by
  have a := p4Q2PZ37BKK_orth b μ hi D S _ (p4Q2PZ37BKM_fix b D F)
  have c := p4Q2PZ37BKK_orth b μ hi D F _ (p4Q2PZ37BKM_fix b D S)
  have h : ⟪I2[μ] F,I2[μ] (S-CK b D S)⟫_ℝ =
      ⟪I2[μ] (F-CK b D F),I2[μ] S⟫_ℝ := by
    rw [map_sub,inner_sub_right] at a c
    have e₁ : ⟪I2[μ] (CK b D S),I2[μ] F⟫_ℝ = ⟪I2[μ] F,I2[μ] (CK b D S)⟫_ℝ := real_inner_comm _ _
    have e₂ : ⟪I2[μ] (CK b D S),I2[μ] (CK b D F)⟫_ℝ =
        ⟪I2[μ] (CK b D F),I2[μ] (CK b D S)⟫_ℝ := real_inner_comm _ _
    rw [e₁,e₂] at c
    rw [map_sub,map_sub,inner_sub_right,inner_sub_left]
    linarith
  rw [p4Q2PZ37BJR_inner,p4Q2PZ37BJR_inner] at h
  exact h

theorem p4Q2PZ37BKR_collective (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (F : Obs)
    (ε τ : ℝ) (he : 0 ≤ ε) (hu : ε ≤ 1) (ht : 0 < τ) :
    ∃ S R : Obs, (∀ U, |S U| ≤ 1) ∧
      (∀ U, R U = 1+ε/2*(S U-CK b D S U)) ∧
      (∀ U, 1-ε ≤ R U ∧ R U ≤ 1+ε) ∧
      (∀ Y : Obs, FixM D Y → (∫ U, Y U*(R U-1) ∂μ) = 0) ∧
      1-ε ≤ (∫ U, Real.sqrt (R U) ∂μ) ∧
      ε/2*((∫ U, |F U-CK b D F U| ∂μ)-τ) ≤ ∫ U, F U*(R U-1) ∂μ := by
  let Z : Obs := F-CK b D F
  let S : Obs := ⟨fun U => Z U/(τ+|Z U|), Z.continuous.div
    (continuous_const.add Z.continuous.abs) (fun U => (by positivity : 0 < τ+|Z U|).ne')⟩
  have hs (U : Cfg) : |S U| ≤ 1 := (p4Q2PZ37BKR_soft τ (Z U) ht).1
  let P : Obs := CK b D S
  let R : Obs := ⟨fun U => 1+ε/2*(S U-P U),
    continuous_const.add (continuous_const.mul (S.continuous.sub P.continuous))⟩
  have rangeR (U : Cfg) : 1-ε ≤ R U ∧ R U ≤ 1+ε := by
    obtain ⟨s₁,s₂⟩ := abs_le.mp (hs U)
    have p : |P U| ≤ 1 := p4Q2PZ37BKR_bound b D S hs U
    obtain ⟨p₁,p₂⟩ := abs_le.mp p
    change 1-ε ≤ 1+ε/2*(S U-P U) ∧ 1+ε/2*(S U-P U) ≤ 1+ε
    constructor
    · linarith [mul_le_mul_of_nonneg_left (show -2 ≤ S U-P U by linarith) he]
    · linarith [mul_le_mul_of_nonneg_left (show S U-P U ≤ 2 by linarith) he]
  have factor (Y : Obs) : (∫ U, Y U*(R U-1) ∂μ) =
      ε/2*(∫ U, Y U*(S U-P U) ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    change Y U*(1+ε/2*(S U-P U)-1) = ε/2*(Y U*(S U-P U))
    ring
  refine ⟨S,R,hs,fun _ => rfl,rangeR,?_,?_,?_⟩
  · intro Y hY
    have h := p4Q2PZ37BKK_orth b μ hi D S Y hY
    rw [p4Q2PZ37BJR_inner] at h
    change (∫ U, Y U*(S U-P U) ∂μ) = 0 at h
    rw [factor,h,mul_zero]
  · have k : (∫ _U : Cfg, 1-ε ∂μ) = 1-ε := by simp
    rw [← k]
    refine integral_mono (integrable_const _)
      (p4Q2PZ37BHD_int μ (fun U => Real.sqrt (R U)) R.continuous.sqrt) (fun U => ?_)
    change 1-ε ≤ Real.sqrt (R U)
    have hε := mul_nonneg he (sub_nonneg.mpr hu)
    have k₁ : (1-ε)^2 ≤ R U := by linarith only [hε,(rangeR U).1]
    exact Real.le_sqrt_of_sq_le k₁
  rw [factor]
  change ε/2*((∫ U, |Z U| ∂μ)-τ) ≤ ε/2*(∫ U, F U*(S U-CK b D S U) ∂μ)
  rw [p4Q2PZ37BKR_exchange b μ hi D F S]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have iz := p4Q2PZ37BHD_int μ (fun U => |Z U|) Z.continuous.abs
  have ic : Integrable (fun _ : Cfg => τ) μ := integrable_const _
  have k : (∫ _U : Cfg, τ ∂μ) = τ := by simp
  rw [← k,← integral_sub iz ic]
  exact integral_mono (iz.sub ic)
    (p4Q2PZ37BHD_int μ (fun U => Z U*S U) (Z.continuous.mul S.continuous))
    (fun U => (p4Q2PZ37BKR_soft τ (Z U) ht).2)

theorem p4Q2PZ37BKR_pair (x y m : ℝ) : |x-y| ≤ |x-m|+|y-m| := by
  simpa only [abs_sub_comm m y] using abs_sub_le x m y

theorem p4Q2PZ37BKR_floor (a b d σ n ε τ g : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < σ) (hn : 0 < n) (he : 0 < ε)
    (pair : a ≤ b*σ*n*d) (price : b*σ*n*τ ≤ a/2)
    (gain : ε/2*(d-τ) ≤ g) :
    0 < g ∧ ε*a/(4*(b*σ*n)) ≤ g := by
  have hp : 0 < b*σ*n := by positivity
  have h : ε*a/(4*(b*σ*n)) ≤ g := by
    rw [div_le_iff₀ (by positivity : 0 < 4*(b*σ*n))]
    have h₁ : a/2 ≤ b*σ*n*(d-τ) := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₁ he.le,mul_le_mul_of_nonneg_left gain hp.le]
  exact ⟨lt_of_lt_of_le (by positivity) h,h⟩

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_sphere
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_price
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_soft
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_collective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKR_floor
