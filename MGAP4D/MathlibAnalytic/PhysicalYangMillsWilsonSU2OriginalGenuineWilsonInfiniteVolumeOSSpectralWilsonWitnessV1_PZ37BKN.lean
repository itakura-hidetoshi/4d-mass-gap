import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCutV1_PZ37BKM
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
local notation "RowN" => (fun N r : ℕ => Finset.image (fun i : ℕ => EL (2*i,r)) (Finset.range N))
local notation "UN" => (fun (N : ℕ) (x : G) (e : IE) => if e ∈ RowN N 1 then x*x else 1)
local notation "VN" => (fun (N : ℕ) (x y : G) (e : IE) =>
  if e ∈ RowN N 3 then x*x else if e = EL (0,5) then y*y else 1)
local notation "BN" => (fun (N : ℕ) (x y : G) (e : IE) =>
  if e ∈ RowN N 1 ∨ e ∈ RowN N 3 then x else if e = EL (0,5) then y else 1)

theorem p4Q2PZ37BKN_row (N W r : ℕ) (hr : r < W) :
    RowN N r ⊆ StripL N W ∧ (RowN N r).card = N := by
  constructor
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact p4Q2PZ37BKL_mem N W (2*i) r (by have := Finset.mem_range.mp hi; omega) hr
  · rw [Finset.card_image_of_injective _ (show Function.Injective (fun i : ℕ => EL (2*i,r)) from ?_), Finset.card_range]
    intro i j h
    have a : (2*i,r) = (2*j,r) := p4Q2PZ37BKL_grid h
    have b : 2*i = 2*j := congrArg Prod.fst a
    omega

theorem p4Q2PZ37BKN_unique (N r s : ℕ) (e : IE)
    (h : e ∈ RowN N r) (k : e ∈ RowN N s) : r = s := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨j,_,a⟩ := Finset.mem_image.mp k
  exact congrArg Prod.snd (p4Q2PZ37BKL_grid a.symm)

theorem p4Q2PZ37BKN_pair (N W : ℕ) (hn : 0 < N) (hw : 6 ≤ W) (x y : G) :
    ∃ T : Cfg → Cfg, GoodV (StripL N W) T ∧ Function.Involutive T ∧
      T (UN N x) = VN N x y ∧ ∀ U : Cfg, ∀ e ∉ StripL N W, T U e = U e := by
  have h := p4Q2PZ37BKJ_block (StripL N W) (fun _ => BN N x y)
    (fun _ => continuous_const) (fun _ _ _ => rfl)
  refine ⟨_,h.1,h.2.1,?_,h.2.2⟩
  funext e
  have five : e = EL (0,5) → e ∈ RowN N 5 := by
    intro he
    exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hn,he.symm⟩
  by_cases a : e ∈ RowN N 1
  · have c := (p4Q2PZ37BKN_row N W 1 (by omega)).1 a
    have b : e ∉ RowN N 3 := fun z => by have := p4Q2PZ37BKN_unique N 1 3 e a z; omega
    have d : e ≠ EL (0,5) := fun z => by have := p4Q2PZ37BKN_unique N 1 5 e a (five z); omega
    simp only [if_pos c,if_pos a,if_pos (Or.inl a : e ∈ RowN N 1 ∨ e ∈ RowN N 3),if_neg b,if_neg d]
    group
  by_cases b : e ∈ RowN N 3
  · have c := (p4Q2PZ37BKN_row N W 3 (by omega)).1 b
    simp only [if_pos c,if_neg a,if_pos b,if_pos (Or.inr b : e ∈ RowN N 1 ∨ e ∈ RowN N 3),inv_one,mul_one]
  by_cases d : e = EL (0,5)
  · have c := (p4Q2PZ37BKN_row N W 5 (by omega)).1 (five d)
    simp only [if_pos c,if_neg a,if_neg b,if_pos d,if_neg (not_or.mpr ⟨a,b⟩),inv_one,mul_one]
  simp only [if_neg a,if_neg b,if_neg d,if_neg (not_or.mpr ⟨a,b⟩),inv_one,mul_one,ite_self]

theorem p4Q2PZ37BKN_spin (t x : ℝ) (ht : 0 ≤ t) :
    t*x^2 ≤ x*(Real.exp (t*x)-Real.exp (-(t*x))) := by
  rcases le_total 0 x with h|h
  · have a := Real.add_one_le_exp (t*x)
    have b : Real.exp (-(t*x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith only [mul_le_mul_of_nonneg_left (show t*x ≤ Real.exp (t*x)-Real.exp (-(t*x)) by linarith) h]
  · have a := Real.add_one_le_exp (-(t*x))
    have b : Real.exp (t*x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith only [mul_le_mul_of_nonpos_left (show Real.exp (t*x)-Real.exp (-(t*x)) ≤ t*x by linarith) h]

theorem p4Q2PZ37BKN_moment (t : ℝ) (ht : 0 ≤ t)
    (hi : Integrable (fun y : G => (chi y)^2) DH)
    (hj : Integrable (fun y : G => chi y*(Real.exp (t*chi y)-Real.exp (-(t*chi y)))) DH) :
    t*(∫ y : G, (chi y)^2 ∂DH) ≤
      ∫ y : G, chi y*(Real.exp (t*chi y)-Real.exp (-(t*chi y))) ∂DH := by
  rw [← integral_const_mul]
  exact integral_mono (hi.const_mul t) hj (fun y => p4Q2PZ37BKN_spin t (chi y) ht)

theorem p4Q2PZ37BKN_six (b σ v Z₄ Z₆ f₄ f₆ : ℝ) (hb : 0 < b) (hs : 0 < σ)
    (hv : 0 < v) (z₄ : 0 < Z₄) (z₆ : 0 < Z₆)
    (a : 4*b*v ≤ 2*Z₄*f₄) (c : 6*b*v ≤ 2*Z₆*f₆) :
    0 < (2*b*v/Z₄+3*b*v/Z₆)/σ ∧
    (2*b*v/Z₄+3*b*v/Z₆)/σ ≤ (f₄+f₆)/σ := by
  refine ⟨by positivity,div_le_div_of_nonneg_right (add_le_add ?_ ?_) hs.le⟩
  · exact (div_le_iff₀ z₄).mpr (by linarith only [a])
  · exact (div_le_iff₀ z₆).mpr (by linarith only [c])

theorem p4Q2PZ37BKN_volume {Ω ι : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Finset ι)
    (H : ι → Ω → ℝ) (v : ℝ) (hi : ∀ i ∈ s, Integrable (H i) ν)
    (eq : ∀ i ∈ s, (∫ x, H i x ∂ν) = v) (cover : ∀ x, 1 ≤ ∑ i ∈ s, H i x) :
    1 ≤ (s.card:ℝ)*v := by
  have h := integral_mono (integrable_const (μ := ν) (1:ℝ)) (integrable_finset_sum s hi) cover
  rw [integral_finset_sum s hi,Finset.sum_congr rfl eq,Finset.sum_const,nsmul_eq_mul] at h
  simpa using h

theorem p4Q2PZ37BKN_price {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (H W : Ω → ℝ) (c v : ℝ) (hi : Integrable H ν)
    (hw : Integrable (fun x => H x*W x) ν) (h : ∀ x, 0 ≤ H x)
    (lo : ∀ x, Real.exp (-c) ≤ W x) (vol : v ≤ ∫ x, H x ∂ν)
    (z : 0 < ∫ x, W x ∂ν) (cap : (∫ x, W x ∂ν) ≤ 1) :
    Real.exp (-c)*v ≤ (∫ x, H x*W x ∂ν)/(∫ x, W x ∂ν) := by
  have a := integral_mono (hi.const_mul (Real.exp (-c))) hw
    (show ∀ x, Real.exp (-c)*H x ≤ H x*W x from fun x => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (lo x) (h x))
  rw [integral_const_mul] at a
  have e : 0 ≤ ∫ x, H x ∂ν := integral_nonneg (show 0 ≤ H from h)
  apply (le_div_iff₀ z).mpr
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vol (Real.exp_pos _).le) z.le).trans
    ((mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le e) cap).trans a)

theorem p4Q2PZ37BKN_overlap {ι : Type} (s : Finset ι) (H : ι → Obs) (P : Obs)
    (J : ℕ) (hp : ∀ U, 0 ≤ P U) (sub : ∀ i ∈ s, ∀ U, H i U ≤ P U)
    (count : ∀ U, (s.filter (fun i => H i U ≠ 0)).card ≤ J) (U : Cfg) :
    (∑ i ∈ s, H i U) ≤ (J:ℝ)*P U := by
  let t := s.filter (fun i => H i U ≠ 0)
  have a : (∑ i ∈ s, H i U) = ∑ i ∈ t, H i U := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    exact Classical.byContradiction fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
  rw [a]
  have c : (t.card:ℝ) ≤ J := by exact_mod_cast count U
  calc
    _ ≤ ∑ _i ∈ t, P U := Finset.sum_le_sum (fun i hi => sub i (Finset.mem_filter.mp hi).1 U)
    _ = (t.card:ℝ)*P U := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right c (hp U)

theorem p4Q2PZ37BKN_entropy {ι : Type} (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset ι) (H : ι → Obs) (P : Obs) (J : ℕ) (hj : 0 < J)
    (hp : ∀ U, 0 ≤ P U) (sub : ∀ i ∈ s, ∀ U, H i U ≤ P U)
    (count : ∀ U, (s.filter (fun i => H i U ≠ 0)).card ≤ J)
    (c v : ℝ) (piece : ∀ i ∈ s, Real.exp (-c)*v ≤ ∫ U, H i U ∂μ) :
    (s.card:ℝ)*(Real.exp (-c)*v)/J ≤ ∫ U, P U ∂μ := by
  have it := fun (i : ι) (_ : i ∈ s) => p4Q2PZ37BHD_int μ (H i) (H i).continuous
  have k := integral_mono (integrable_finset_sum s it)
    ((p4Q2PZ37BHD_int μ P P.continuous).const_mul (J:ℝ)) (p4Q2PZ37BKN_overlap s H P J hp sub count)
  change (∫ U, ∑ i ∈ s, H i U ∂μ) ≤ ∫ U, (J:ℝ)*P U ∂μ at k
  rw [integral_finset_sum s it,integral_const_mul] at k
  apply (div_le_iff₀ (by exact_mod_cast hj : (0:ℝ) < J)).mpr
  rw [mul_comm _ (J:ℝ)]
  have l := Finset.sum_le_sum piece
  rw [Finset.sum_const,nsmul_eq_mul] at l
  exact l.trans k

theorem p4Q2PZ37BKN_direct (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H F : Obs) (α B δ p : ℝ) (ha : 0 < α) (hd : 0 < δ) (hb : 0 ≤ B)
    (rangeH : ∀ U, 0 ≤ H U ∧ H U ≤ 1) (mass : p ≤ ∫ U, H U ∂μ)
    (seed : ∀ U, 0 < H U → α ≤ b*(ActK (Inc D) (T U)-ActK (Inc D) U) ∧
      b*(ActK (Inc D) (T U)-ActK (Inc D) U) ≤ B ∧ δ ≤ JumpM F T U) :
    ∃ R : Obs, (∀ U, 0 ≤ R U ∧ R U ≤ Real.exp B) ∧ ‖I2[μ] (R-1)‖^2 ≤ Real.exp B-1 ∧
      (1-Real.exp (-α))*δ*p/Real.exp B ≤ (∫ U, F U*(R U-1) ∂μ)/Real.exp B := by
  obtain ⟨R,eq,cap,price⟩ := p4Q2PZ37BKM_density b μ hi D T ht inv H α B ha hb rangeH
    (fun U h => ⟨(seed U h).1,(seed U h).2.1⟩)
  refine ⟨R,cap,price,div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le⟩
  simp_rw [eq]
  have pos := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))
  exact (mul_le_mul_of_nonneg_left mass (mul_nonneg pos hd.le)).trans
    (p4Q2PZ37BKM_mass b μ hi D T ht inv H F α B δ ha hd (fun U => (rangeH U).1) seed).2

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_spin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_volume
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_price
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKN_direct
