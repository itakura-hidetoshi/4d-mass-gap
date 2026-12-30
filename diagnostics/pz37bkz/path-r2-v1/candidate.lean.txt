import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonVolumeV1_PZ37BKY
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

local notation "BoxT" => (fun L : ℕ =>
  Finset.image (fun a : (Fin 4 → Fin (2*L+1)) × Fin 4 =>
    (((fun i => ((a.1 i).val : ℤ)-(L : ℤ)),a.2) : IE)) Finset.univ)

local notation "TintV" => (fun e : IE => (e.2,(∑ j : Fin 4, e.1 j) % 2))
local notation "FlatV" => (fun D : Finset IE => ∀ (p : IP) (k l : Fin 4),
  IR p k ∈ D → IR p l ∈ D → (IR p k).1 3 = (IR p l).1 3)
local notation "RowV" => (fun (D : Finset IE) (i : ℕ) => D.filter (fun e => e.1 3 = 2*(i:ℤ)))

local notation "AbsX" => (fun (μ : Measure Cfg) (V : Obs) => ∫ U, |V U| ∂μ)
local notation "NeedY[" μ "]" => (fun (E : Finset IE) (F : Obs) (q : ℝ) =>
  ∀ Y : Obs, FixM E Y → q ≤ 4*‖I2[μ] (F-Y)‖)

theorem p4Q2PZ37BKZ_field {ι : Type} [Fintype ι] (c x y a b : ι → ℝ)
    (mixed : ∀ i, a i = b i) :
    (∑ i, c i * (y i*x i-x i*y i)) = 0 ∧ (∑ i, c i * (a i-b i)) = 0 := by
  exact ⟨Finset.sum_eq_zero (fun i _ => by ring),
    Finset.sum_eq_zero (fun i _ => by rw [mixed i,sub_self,mul_zero])⟩

theorem p4Q2PZ37BKZ_transport {G₀ : Type} [Group G₀] (L g h a u : G₀)
    (z : G₀ → ℝ) :
    z ((g*L*h⁻¹)⁻¹*(g*a*g⁻¹)*(g*L*h⁻¹)*u) -
      z (h*(L⁻¹*a*L)*h⁻¹*u) = 0 := by
  apply sub_eq_zero.mpr
  apply congrArg z
  group

theorem p4Q2PZ37BKZ_correct {H : Type} [AddCommGroup H] [Module ℝ H]
    (X K : H →ₗ[ℝ] H) (M : H) (passive : K M = 0) (t : ℝ) :
    (X+t • K) M = X M ∧
    (X+t • K) ((X+t • K) M) = X (X M)+t • K (X M) := by
  simp [passive]

theorem p4Q2PZ37BKZ_square {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z L : H) (t : ℝ) :
    ‖Z+t • L‖^2 = ‖Z‖^2+2*t*⟪Z,L⟫_ℝ+t^2*‖L‖^2 := by
  rw [norm_add_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem p4Q2PZ37BKZ_cancel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z L : H) (h : L ≠ 0) :
    ‖Z+(-⟪Z,L⟫_ℝ/‖L‖^2) • L‖^2 = ‖Z‖^2-⟪Z,L⟫_ℝ^2/‖L‖^2 := by
  rw [p4Q2PZ37BKZ_square]
  have n := norm_ne_zero_iff.mpr h
  field_simp
  ring

theorem p4Q2PZ37BKZ_minimum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z L : H) (h : L ≠ 0) (t : ℝ) :
    ‖Z+(-⟪Z,L⟫_ℝ/‖L‖^2) • L‖ ≤ ‖Z+t • L‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [p4Q2PZ37BKZ_cancel Z L h,p4Q2PZ37BKZ_square]
  have n := norm_pos_iff.mpr h
  have e : ⟪Z,L⟫_ℝ^2/‖L‖^2*‖L‖^2 = ⟪Z,L⟫_ℝ^2 :=
    div_mul_cancel₀ _ (pow_ne_zero 2 n.ne')
  apply le_of_mul_le_mul_right _ (pow_pos n 2)
  linarith only [e,sq_nonneg (⟪Z,L⟫_ℝ+t*‖L‖^2)]

theorem p4Q2PZ37BKZ_orthogonal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z L M : H) (energy : ℝ) (h : ⟪M,Z⟫_ℝ = -energy) (k : ⟪M,L⟫_ℝ = 0) (t : ℝ) :
    energy ≤ ‖M‖*‖Z+t • L‖ := by
  have a := abs_real_inner_le_norm M (Z+t • L)
  rw [inner_add_right,inner_smul_right,k,mul_zero,add_zero,h,abs_neg] at a
  exact (le_abs_self _).trans a

theorem p4Q2PZ37BKZ_dual (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (Z L S : Obs) (cap : ∀ U, |S U| ≤ 1) (orth : (∫ U, S U*L U ∂μ) = 0)
    (t : ℝ) : (∫ U, S U*Z U ∂μ) ≤ AbsX μ (Z+t • L) := by
  have i := p4Q2PZ37BHD_int μ (fun U => S U*Z U) (S.continuous.mul Z.continuous)
  have j := p4Q2PZ37BHD_int μ (fun U => S U*L U) (S.continuous.mul L.continuous)
  have a := p4Q2PZ37BHD_int μ (fun U => |(Z+t • L) U|) (Z+t • L).continuous.abs
  refine le_trans (b := ∫ U, S U*Z U+t*(S U*L U) ∂μ) ?_
    (integral_mono (i.add (j.const_mul t)) a (fun U => ?_))
  · rw [integral_add i (j.const_mul t),integral_const_mul,orth,mul_zero,add_zero]
  · change S U*Z U+t*(S U*L U) ≤ |Z U+t*L U|
    rw [show S U*Z U+t*(S U*L U) = S U*(Z U+t*L U) by ring]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (cap U)

theorem p4Q2PZ37BKZ_paired (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V Z L : Obs) (t C : ℝ) (ht : 0 < t) (hc : 0 < C)
    (hn : I2[μ] L ≠ 0)
    (cost : ‖I2[μ] Z‖^2-⟪I2[μ] Z,I2[μ] L⟫_ℝ^2/‖I2[μ] L‖^2 ≤ C^2)
    (pos : 0 < 3*t^2*(∫ U, (V U)^2 ∂μ)-(∫ U, (V U)^4 ∂μ))
    (s : ℝ) (hs : s = -⟪I2[μ] Z,I2[μ] L⟫_ℝ/‖I2[μ] L‖^2)
    (hb : 0 < AbsX μ (Z+s • L)) :
    (3*t^2*(∫ U, (V U)^2 ∂μ)-(∫ U, (V U)^4 ∂μ))^2/((2*t^3)^2*C) ≤
      (AbsX μ V)^2/(AbsX μ (Z+s • L)) := by
  refine p4Q2PZ37BKY_fourth μ V (Z+s • L) t C ht hc hb ?_ pos
  apply le_of_sq_le_sq _ hc.le
  rw [map_add,map_smul,hs,p4Q2PZ37BKZ_cancel _ _ hn]
  exact cost

local notation "GridZ" => (fun (u : Fin 3 → ℕ) (i : ℕ) =>
  (![2*(u 0:ℤ),2*(u 1:ℤ),2*(u 2:ℤ),2*(i:ℤ)] : Site))
local notation "CellZ" => (fun (u : Fin 3 → ℕ) (i : ℕ) => BaseF (GridZ u i))
local notation "BinZ" => (fun (e : IE) (j : Fin 3) => ((e.1 j.castSucc).toNat / 2))
local notation "TimeZ" => (fun (e : IE) => ((e.1 3).toNat / 2))
local notation "HitZ" => (fun (E : Finset IE) (u : Fin 3 → ℕ) =>
  E.filter (fun e => BinZ e = u))
local notation "BadZ" => (fun (E : Finset IE) (N : ℕ) (u : Fin 3 → ℕ) =>
  (Finset.range N).filter (fun i => i ∈ (HitZ E u).image TimeZ))

theorem p4Q2PZ37BKZ_decode (u : Fin 3 → ℕ) (i : ℕ) (k : Fin 4) :
    BinZ (IR (CellZ u i) k) = u ∧ TimeZ (IR (CellZ u i) k) = i := by
  have a : (IR (CellZ u i) k).1 3 = 2*(i:ℤ) := by fin_cases k <;> rfl
  constructor
  · funext j
    have b : (IR (CellZ u i) k).1 j.castSucc = 2*(u j:ℤ) ∨
        (IR (CellZ u i) k).1 j.castSucc = 2*(u j:ℤ)+1 := by
      fin_cases j <;> fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl
    change ((IR (CellZ u i) k).1 j.castSucc).toNat / 2 = u j
    omega
  · change ((IR (CellZ u i) k).1 3).toNat / 2 = i
    omega

theorem p4Q2PZ37BKZ_frozen (E : Finset IE) (N : ℕ) (u : Fin 3 → ℕ)
    (Y : ℕ → Obs) (m σ : ℝ)
    (val : ∀ i U, Y i U = (WilsonX (Face (CellZ u i)) U-m)/σ)
    (i : ℕ) (hi : i ∈ Finset.range N) (good : i ∉ BadZ E N u) :
    FixM E (Y i) := by
  intro U V off
  have h (k : Fin 4) : U (IR (CellZ u i) k) = V (IR (CellZ u i) k) := by
    apply off
    intro he
    have d := p4Q2PZ37BKZ_decode u i k
    exact good (Finset.mem_filter.mpr ⟨hi,Finset.mem_image.mpr
      ⟨_,Finset.mem_filter.mpr ⟨he,d.1⟩,d.2⟩⟩)
  have eq : IH U (CellZ u i) = IH V (CellZ u i) := by
    unfold p4Q2PZ37AYE_holonomy
    rw [h 0,h 1,h 2,h 3]
  have e : WilsonX (Face (CellZ u i)) U = WilsonX (Face (CellZ u i)) V :=
    congrArg chi ((p4Q2PZ37BCO_face (CellZ u i) U).2.trans
      (eq.trans (p4Q2PZ37BCO_face (CellZ u i) V).2.symm))
  exact (val i U).trans ((congrArg (fun x : ℝ => (x-m)/σ) e).trans (val i V).symm)

theorem p4Q2PZ37BKZ_delete (E : Finset IE) (N : ℕ) (u : Fin 3 → ℕ)
    (Y : ℕ → Obs) (m σ : ℝ)
    (val : ∀ i U, Y i U = (WilsonX (Face (CellZ u i)) U-m)/σ) :
    FixM E ((N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, Y i)-
      (N:ℝ)⁻¹ • (∑ i ∈ BadZ E N u, Y i)) := by
  let s := BadZ E N u
  have sub : s ⊆ Finset.range N := Finset.filter_subset _ _
  have a : (∑ i ∈ Finset.range N, Y i)-(∑ i ∈ s, Y i) =
      ∑ i ∈ Finset.range N \ s, Y i := by
    exact sub_eq_of_eq_add (Finset.sum_sdiff sub).symm
  rw [← smul_sub,a]
  intro U V off
  simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply]
  have e : (∑ i ∈ Finset.range N \ s, Y i U) = ∑ i ∈ Finset.range N \ s, Y i V := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    obtain ⟨h,k⟩ := Finset.mem_sdiff.mp hi
    exact p4Q2PZ37BKZ_frozen E N u Y m σ val i h k U V off
  rw [e]

theorem p4Q2PZ37BKZ_pack (E : Finset IE) (N : ℕ) (s : Finset (Fin 3 → ℕ))
    (q : ℝ) (many : ∀ u ∈ s, (N:ℝ)*q ≤ 8*((BadZ E N u).card:ℝ)) :
    (s.card:ℝ)*N*q ≤ 8*(E.card:ℝ) := by
  have disj : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → Disjoint (HitZ E u) (HitZ E v) := by
    intro u _ v _ ne
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact ne ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2)
  have sub : (s.biUnion (HitZ E)) ⊆ E := by
    intro e he
    obtain ⟨u,_,h⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp h).1
  have c := Finset.card_le_card sub
  rw [Finset.card_biUnion (fun u hu v hv h => disj u hu v hv h)] at c
  have a : (∑ u ∈ s, ((HitZ E u).card:ℝ)) ≤ E.card := by exact_mod_cast c
  have k : ∀ u ∈ s, (N:ℝ)*q ≤ 8*((HitZ E u).card:ℝ) := by
    intro u hu
    have h : BadZ E N u ⊆ (HitZ E u).image TimeZ :=
      fun _ he => (Finset.mem_filter.mp he).2
    have t := (Finset.card_le_card h).trans Finset.card_image_le
    exact (many u hu).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast t) (by norm_num))
  have z := Finset.sum_le_sum k
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at z
  linarith only [a,z]

theorem p4Q2PZ37BKZ_volume (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (E : Finset IE) (F : Obs) (q : ℝ) (hq : 0 ≤ q) (need : NeedY[μ] E F q)
    (N R : ℕ) (hn : 0 < N) (s : Finset (Fin 3 → ℕ))
    (Y : (Fin 3 → ℕ) → ℕ → Obs) (m σ : ℝ)
    (val : ∀ u ∈ s, ∀ i U, Y u i U = (WilsonX (Face (CellZ u i)) U-m)/σ)
    (unit : ∀ u ∈ s, ∀ i < N, ‖I2[μ] (Y u i)‖ ≤ 1)
    (scale : 1024*(R:ℝ) ≤ (N:ℝ)*q^2)
    (err : ∀ u ∈ s, (N:ℝ)^2*‖I2[μ] (F-(N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, Y u i))‖^2 ≤
      (R:ℝ)*(16*N)) :
    (s.card:ℝ)*N*q ≤ 8*(E.card:ℝ) := by
  apply p4Q2PZ37BKZ_pack E N s q
  intro u hu
  have fix := p4Q2PZ37BKZ_delete E N u (Y u) m σ (val u hu)
  have h := p4Q2PZ37BKY_mask μ E F _ q need N hn (BadZ E N u) (Y u)
    (fun i hi => unit u hu i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) fix
  exact p4Q2PZ37BKY_count N R R hn le_rfl q _ _ hq scale (err u hu) h

theorem p4Q2PZ37BKZ_mirror (p a b c x y z w : ℝ)
    (rp : 2*p ≤ x+y+z+w)
    (x₁ : |x| ≤ b-c) (x₂ : |y| ≤ b-c)
    (y₁ : |z| ≤ a-b) (y₂ : |w| ≤ a-b) :
    p ≤ a-c := by
  linarith only [rp,(le_abs_self _).trans x₁,(le_abs_self _).trans x₂,
    (le_abs_self _).trans y₁,(le_abs_self _).trans y₂]

theorem p4Q2PZ37BKZ_shift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (m N : ℕ) (hm : 0 < m) (a : ℕ → ℝ)
    (base : a 0 ≤ 2) (pos : ∀ n, 0 ≤ a n) (diag : ∀ i, ‖X i‖^2 ≤ 4)
    (mirror : ∀ i n, ∃ x y z w : ℝ,
      2*⟪X i,X (i+2*m*(2*(n+1)))⟫_ℝ ≤ x+y+z+w ∧
      |x| ≤ a (2*n+1)-a (2*(n+1)) ∧ |y| ≤ a (2*n+1)-a (2*(n+1)) ∧
      |z| ≤ a (2*n)-a (2*n+1) ∧ |w| ≤ a (2*n)-a (2*n+1)) :
    ‖∑ i ∈ Finset.range N, X i‖^2 ≤ (m:ℝ)*(32*N) := by
  have h := p4Q2PZ37BKT_stride X (fun n => a (2*n)) base (fun n => pos _) diag
    (2*m) (by omega) (by
      intro i n
      obtain ⟨x,y,z,w,r,hx,hy,hz,hw⟩ := mirror i n
      exact p4Q2PZ37BKZ_mirror _ _ _ _ x y z w r hx hy hz hw) N
  push_cast at h
  linarith only [h]

theorem p4Q2PZ37BKZ_three {H : Type} [NormedAddCommGroup H]
    (x y z w : H) (C : ℝ)
    (a : ‖x-y‖^2 ≤ C) (b : ‖y-z‖^2 ≤ C) (c : ‖z-w‖^2 ≤ C) :
    ‖x-w‖^2 ≤ 9*C := by
  have h : ‖x-w‖ ≤ ‖x-y‖+‖y-z‖+‖z-w‖ := by
    simpa only [dist_eq_norm] using
      ((dist_triangle x z w).trans (add_le_add (dist_triangle x y z) le_rfl))
  have k := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [a,b,c,k,sq_nonneg (‖x-y‖-‖y-z‖),sq_nonneg (‖y-z‖-‖z-w‖),
    sq_nonneg (‖x-y‖-‖z-w‖)]

theorem p4Q2PZ37BKZ_cube (r : ℕ) :
    (Finset.univ.image (fun u : Fin 3 → Fin r => fun j => (u j).val)).card = r^3 := by
  have inj : Function.Injective (fun u : Fin 3 → Fin r => fun j => (u j).val) := by
    intro u v h
    funext j
    exact Fin.ext (congrFun h j)
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fun]
  simp only [Fintype.card_fin]

theorem p4Q2PZ37BKZ_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (b : ℝ) (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE)
    (zero : (∫ U, F U ∂μ) = 0) (d : ℝ) (hd : 0 < d)
    (C : Finset IE) (sub : C ⊆ D) (P Z : Obs) (T : ℝ → Cfg → Cfg)
    (good : ∀ s, GoodV D (T s)) (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (vel : ∀ U s, HasDerivAt (fun r => CK b C F (T r U)) (P (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => P (T r U)) (Z (T s U)) s)
    (ha' : 0 < AbsX μ P) (hb : 0 < AbsX μ Z)
    (pos : ∀ U, 0 < IW b D U) (same : ∀ s U, IW b D (T s U) = IW b D U)
    (t L : ℝ) (ht : 0 < t) (hl : 0 < L) (cost : ‖I2[μ] Z‖ ≤ L)
    (moment : 0 < 3*t^2*(∫ U, (P U)^2 ∂μ)-(∫ U, (P U)^4 ∂μ))
    (floor : 100*d ≤ (3*t^2*(∫ U, (P U)^2 ∂μ)-(∫ U, (P U)^4 ∂μ))^2/((2*t^3)^2*L))
    (k : ℕ) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v) (cap : v ≤ 16*d^2)
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd' : 0 < δ) (span : δ ≤ 4*a*k)
    (V : Submodule ℝ H) (dense : Dense (V : Set H)) (tiny : c*a ≤ 1)
    (localGap : ∀ x ∈ V, ‖x‖ = 1 → c*a ≤ 1-‖(A^2) x‖^2) :
    v/2*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2 ∧
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  have low := floor.trans (p4Q2PZ37BKY_fourth μ P Z t L ht hl hb cost moment)
  exact p4Q2PZ37BKY_joint μ A hnorm y unit N hn m σ F f shape one gram b hi D zero d hd C sub
    P Z T good mp start vel acc ha' hb pos same ((le_div_iff₀ hb).mp low) k hk v hv cap short
    W err tail small a c δ ha hc hd' span V dense tiny localGap

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_field
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_correct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_minimum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_paired
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_decode
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_frozen
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_delete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_pack
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_volume
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_mirror
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_three
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_cube
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKZ_joint
