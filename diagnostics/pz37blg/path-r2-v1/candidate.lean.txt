import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonLocalProbeV1_PZ37BLF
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

local notation "LinkGroupB" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local instance : IsTopologicalGroup LinkGroupB := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace LinkGroupB := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology LinkGroupB := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace LinkGroupB := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace LinkGroupB := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar LinkGroupB) :=
  normalizedCompactHaar_isProbabilityMeasure LinkGroupB
local notation "DH" => (normalizedCompactHaar LinkGroupB)
local notation "DP" => (Measure.prod DH DH)
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "QY" => (fun i : Fin 3 => p4Q2PZ35B_quaternionFamily (Fin.succ i))
local notation "PY" => (fun (u : Fin 5 → LinkGroupB) (x : LinkGroupB) => ∑ k, chi (x*u k))
local notation "LY" => (fun (u v : Fin 5 → LinkGroupB) (b : ℝ) (p : LinkGroupB × LinkGroupB) =>
  b*(chi (Prod.fst p*Prod.snd p) + PY u (Prod.fst p) + PY v (Prod.snd p)))
local notation "FY" => (fun (q : ℝ) (f g : LinkGroupB → ℝ) (p : LinkGroupB × LinkGroupB) =>
  q*chi (Prod.fst p*Prod.snd p) + f (Prod.fst p) + g (Prod.snd p))
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → LinkGroupB)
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

local notation "RawK" => (fun (B D : LinkGroupB) (u v : Fin 5 → LinkGroupB) (b : ℝ) (p : LinkGroupB × LinkGroupB) =>
  b*(chi (Prod.fst p*B*(Prod.snd p)⁻¹*D⁻¹) + PY u (Prod.fst p) + PY v ((Prod.snd p)⁻¹)))
local notation "TestK" => (fun (B D : LinkGroupB) (q : ℝ) (f g : LinkGroupB → ℝ) (p : LinkGroupB × LinkGroupB) =>
  q*chi (Prod.fst p*B*(Prod.snd p)⁻¹*D⁻¹) + f (Prod.fst p) + g (Prod.snd p))

local notation "PosZ" => (Fin 3 → ℤ)
local notation "DistE" => (fun (i l : PosZ) =>
  (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))
local notation "Chord" => (fun (g h : LinkGroupB) => Real.sqrt (2 - 2 * chi (g⁻¹*h)))

local notation "IH" => p4Q2PZ37AYE_holonomy
local notation "HaarU" => p4Q2PZ37AYF_haar
local notation "GoodV" => (fun (D : Finset IE) (T : Cfg → Cfg) =>
  Continuous T ∧ ∀ A : Cfg, ∃ S : (↥D → LinkGroupB) → (↥D → LinkGroupB),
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
local notation "CoordZ" => (fun (x : LinkGroupB) (k : Fin 4) => chi (Quat k*x))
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
local notation "Pot" => (fun (v : Ix → LinkGroupB) (y : LinkGroupB) => ∑ i : Ix, chi (y * v i))

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Proj" => (fun (v : Ix → LinkGroupB) (g : LinkGroupB) => ∑ i : Ix, chi (g⁻¹ * v i))
local notation "Wt" => (fun (v : Ix → LinkGroupB) (b : ℝ) (y : LinkGroupB) => Real.exp (b * Pot v y))
local notation "Part" => (fun (v : Ix → LinkGroupB) (b : ℝ) => ∫ y : LinkGroupB, Wt v b y ∂DH)
local notation "Resp" => (fun (v : Ix → LinkGroupB) (g : LinkGroupB) (b : ℝ) =>
  (∫ y : LinkGroupB, chi (y*g) * Wt v b y ∂DH) / Part v b)
local notation "Put" => (fun (U : Cfg) (e : IE) (y : LinkGroupB) (f : IE) => ite (f = e) y (U f))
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
local notation "RflJ" => (fun (D : Finset IE) (b : Cfg → IE → LinkGroupB) (U : Cfg) (e : IE) =>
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
local notation "RadK" => (fun v : Ix → LinkGroupB => Real.sqrt (∑ i : Ix, ∑ j : Ix, chi ((v i)⁻¹*v j)))
local notation "ActK" => p4Q2PZ37AYE_action

local notation "ZL" => (fun (n r : ℕ) => Axis 3 n + Axis 2 r)
local notation "EL" => (fun (i : ℕ × ℕ) => ((ZL i.1 i.2,1) : IE))
local notation "StripL" => (fun N W : ℕ =>
  Finset.image EL ((Finset.range (2*N)) ×ˢ (Finset.range W)))
local notation "CutL" => (fun n r : ℕ => ((ZL n r,⟨(1,3),by decide⟩) : IP))
local notation "CrossL" => (fun n W : ℕ => Finset.image (CutL n) (Finset.range W))
local notation "RateL" => (fun t : ℝ => (Real.exp (2*t)-1)/(Real.exp (2*t)+1))
local notation "TurnL" => (fun (q : LinkGroupB) (x : LinkGroupB) => q*(q*x))
local notation "QL" => (fun (w q : LinkGroupB) (c s : ℝ) =>
  chi q = c ∧ ∀ z : LinkGroupB, chi (q*z) = c*chi z+s*chi (z*w))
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

local notation "CofA[" Y "," Z "," h "," v "]" => ((Z h)*(Y v)-(Y h)*(Z v))
local notation "AltA[" X "," Y "," Z "," h "," f "," v "]" =>
  ((X f)*CofA[Y,Z,h,v]+(Y f)*CofA[Z,X,h,v]+(Z f)*CofA[X,Y,h,v])
local notation "LawA[" D "]" => (∀ f g, D (f*g) = D f*g+f*D g)
local notation "IBPA[" I "," D "," h "]" => (∀ f, I (D f) = I (D h*f))

section
variable {ι Ω κ : Type} [Fintype Ω]

theorem p4Q2PZ37BLG_cube [DecidableEq ι] :
    ∃ (e : ι → (ι → Bool) → ℝ) (τ : ι → Equiv.Perm (ι → Bool)),
      (∀ i w, (e i w)^2 = 1) ∧
      ∀ i j w, e j (τ i w) = if j = i then -e j w else e j w := by
  let f := fun (i : ι) (w : ι → Bool) (j : ι) => if j = i then !(w j) else w j
  have inv (i : ι) : Function.Involutive (f i) := by
    intro w
    funext j
    by_cases h : j = i <;> simp [f,h]
  refine ⟨fun i w => if w i then 1 else -1,fun i => ⟨f i,f i,inv i,inv i⟩,?_,?_⟩
  · intro i w
    change (if w i then (1:ℝ) else -1)^2 = 1
    split <;> norm_num
  · intro i j w
    change (if f i w j then (1:ℝ) else -1) = _
    by_cases h : j = i
    · subst j
      cases k : w i <;> simp [f,k]
    · simp [f,h]

theorem p4Q2PZ37BLG_scalar (x y : ℝ) :
    (x-y)*(x*|x|-y*|y|) ≤ (x-y)^2*(|x|+|y|) := by
  rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b
  · rw [abs_of_nonneg a,abs_of_nonneg b]
    exact le_of_eq (by ring)
  · rw [abs_of_nonneg a,abs_of_nonpos b]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) b,
      mul_nonneg a (sq_nonneg y)]
  · rw [abs_of_nonpos a,abs_of_nonneg b]
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg a (sq_nonneg y),
      mul_nonneg (sq_nonneg x) b]
  · rw [abs_of_nonpos a,abs_of_nonpos b]
    exact le_of_eq (by ring)

theorem p4Q2PZ37BLG_flip (x y : Ω → ℝ) (τ : Equiv.Perm Ω) (a : ℝ)
    (rev : ∀ w, x (τ w) = -x w) (step : ∀ w, y w - y (τ w) = 2*x w)
    (size : ∀ w, (x w)^2 = a) :
    (∑ w, x w*y w) = (Fintype.card Ω : ℝ)*a ∧
    (∑ w, x w*(y w*|y w|)) ≤ 2*a*∑ w, |y w| := by
  have k (w : Ω) : x w*y w + x (τ w)*y (τ w) = 2*a := by
    rw [rev,← size w]
    linear_combination x w * step w
  have h (w : Ω) : x w*(y w*|y w|) + x (τ w)*(y (τ w)*|y (τ w)|) ≤
      2*a*(|y w|+|y (τ w)|) := by
    have t := p4Q2PZ37BLG_scalar (y w) (y (τ w))
    rw [step,mul_pow,size] at t
    rw [rev]
    linarith only [t]
  have e : (∑ w, (x w*y w+x (τ w)*y (τ w))) = ∑ _w : Ω, 2*a :=
    Finset.sum_congr rfl (fun w _ => k w)
  have b := Finset.sum_le_sum (s := Finset.univ) (fun w _ => h w)
  rw [Finset.sum_add_distrib,Equiv.sum_comp τ (fun w => x w*y w),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  rw [Finset.sum_add_distrib,Equiv.sum_comp τ (fun w => x w*(y w*|y w|)),
    ← Finset.mul_sum,Finset.sum_add_distrib,Equiv.sum_comp τ (fun w => |y w|)] at b
  constructor <;> linarith only [e,b]

theorem p4Q2PZ37BLG_lower (y : Ω → ℝ) (s : ℝ) (hs : 0 ≤ s)
    (second : (∑ w, (y w)^2) = (Fintype.card Ω : ℝ)*s^2)
    (third : (∑ w, y w*(y w*|y w|)) ≤ 2*s^2*∑ w, |y w|) :
    (Fintype.card Ω : ℝ)*s ≤ Real.sqrt 2 * ∑ w, |y w| := by
  have h (w : Ω) : 2*(Real.sqrt 2*s)*(y w)^2 ≤
      y w*(y w*|y w|)+2*s^2*|y w| := by
    have b := mul_nonneg (abs_nonneg (y w)) (sq_nonneg (|y w|-Real.sqrt 2*s))
    rw [sub_sq,sq_abs,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at b
    nlinarith only [b,congrArg (fun z : ℝ => z*(Real.sqrt 2*s)) (sq_abs (y w))]
  have k := Finset.sum_le_sum (s := Finset.univ) (fun w _ => h w)
  rw [← Finset.mul_sum,second,Finset.sum_add_distrib,← Finset.mul_sum] at k
  rcases hs.eq_or_lt with h0|hp
  · rw [← h0,mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.sqrt 2*s^2 by positivity)
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linear_combination k + third - 2*s^2*(∑ w, |y w|)*e

theorem p4Q2PZ37BLG_velocity [Fintype ι] [DecidableEq ι]
    (e : ι → Ω → ℝ) (τ : ι → Equiv.Perm Ω) (v : ι → ℝ)
    (unit : ∀ i w, (e i w)^2 = 1)
    (flip : ∀ i j w, e j (τ i w) = if j = i then -e j w else e j w) :
    (Fintype.card Ω : ℝ)*Real.sqrt (∑ i, (v i)^2) ≤
      Real.sqrt 2 * ∑ w, |∑ i, e i w*v i| := by
  let x := fun i w => e i w*v i
  let y := fun w => ∑ i, x i w
  have step (i : ι) (w : Ω) : y w - y (τ i w) = 2*x i w := by
    unfold y
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · simp only [x,flip,if_true]
      ring
    · intro j _ hj
      simp [x,flip,hj]
    · simp
  have r (i : ι) := p4Q2PZ37BLG_flip (x i) y (τ i) ((v i)^2)
    (by intro w; simp [x,flip]) (step i) (by intro w; simp [x,mul_pow,unit])
  have swap (f : Ω → ℝ) : (∑ w, y w*f w) = ∑ i, ∑ w, x i w*f w := by
    unfold y
    simp only [Finset.sum_mul]
    exact Finset.sum_comm
  have root := Real.sq_sqrt (show 0 ≤ ∑ i, (v i)^2 by positivity)
  apply p4Q2PZ37BLG_lower y _ (Real.sqrt_nonneg _)
  · rw [root,Finset.mul_sum]
    simp only [pow_two]
    rw [swap y]
    exact Finset.sum_congr rfl fun i _ => by simpa only [pow_two] using (r i).1
  · rw [root,swap (fun w => y w*|y w|)]
    calc
      _ ≤ ∑ i, 2*(v i)^2*(∑ w, |y w|) := Finset.sum_le_sum fun i _ => (r i).2
      _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum]


theorem p4Q2PZ37BLG_orthogonal (a b : Ω → ℝ) (τ : Equiv.Perm Ω)
    (flip : ∀ w, a (τ w)*b (τ w) = -(a w*b w)) :
    (∑ w, a w*b w) = 0 := by
  have h := Equiv.sum_comp τ (fun w => a w*b w)
  simp only [flip,Finset.sum_neg_distrib] at h
  linarith

theorem p4Q2PZ37BLG_parseval [Fintype κ] (e : κ → Ω → ℝ) (v : κ → ℝ)
    (unit : ∀ i w, (e i w)^2 = 1)
    (sep : ∀ i j, i ≠ j → ∃ τ : Equiv.Perm Ω,
      ∀ w, e i (τ w)*e j (τ w) = -(e i w*e j w)) :
    (∑ w, (∑ i, e i w*v i)^2) = (Fintype.card Ω : ℝ)*∑ i, (v i)^2 := by
  classical
  let y := fun w => ∑ i, e i w*v i
  have h (i : κ) : (∑ w, e i w*y w) = (Fintype.card Ω : ℝ)*v i := by
    unfold y
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm,Finset.sum_eq_single i]
    · simp only [← pow_two,unit,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    · intro j _ hj
      obtain ⟨τ,ht⟩ := sep i j (Ne.symm hj)
      rw [← Finset.sum_mul,p4Q2PZ37BLG_orthogonal _ _ τ ht,zero_mul]
    · simp
  change (∑ w, (y w)^2) = _
  have expand (w : Ω) : (y w)^2 = ∑ i, e i w*y w*v i := by
    rw [pow_two]
    conv_lhs =>
      lhs
      unfold y
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [expand]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul,h,mul_assoc,pow_two]

theorem p4Q2PZ37BLG_rms (a : Ω → ℝ) :
    (∑ w, a w)^2 ≤ (Fintype.card Ω : ℝ)*∑ w, (a w)^2 := by
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) (fun _ => (1:ℝ)) a)

theorem p4Q2PZ37BLG_cost [Fintype κ] (e : κ → Ω → ℝ) (v : κ → ℝ)
    (unit : ∀ i w, (e i w)^2 = 1)
    (sep : ∀ i j, i ≠ j → ∃ τ : Equiv.Perm Ω,
      ∀ w, e i (τ w)*e j (τ w) = -(e i w*e j w)) :
    (∑ w, |∑ i, e i w*v i|) ≤ (Fintype.card Ω : ℝ)*Real.sqrt (∑ i, (v i)^2) := by
  have h := p4Q2PZ37BLG_rms (fun w => |∑ i, e i w*v i|)
  simp only [sq_abs,p4Q2PZ37BLG_parseval e v unit sep] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [h]

theorem p4Q2PZ37BLG_select [Nonempty Ω] (A B : Ω → ℝ) (S D : ℝ)
    (hs : 0 < S) (hd : 0 < D) (hb : ∀ w, 0 ≤ B w)
    (flat : ∀ w, B w = 0 → A w = 0)
    (speed : (Fintype.card Ω : ℝ)*S ≤ Real.sqrt 2*∑ w, A w)
    (cost : (∑ w, B w) ≤ (Fintype.card Ω : ℝ)*D) :
    ∃ w, 0 < B w ∧ S^2/(2*D) ≤ (A w)^2/B w := by
  have hn : 0 < (Fintype.card Ω : ℝ) := by positivity
  have h := pow_le_pow_left₀ (mul_nonneg hn.le hs.le) speed 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  have u : (Fintype.card Ω : ℝ)*S^2 ≤ 2*∑ w, (A w)^2 := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [h,p4Q2PZ37BLG_rms A]
  have ex : ∃ w, 0 < B w := by
    by_contra! no
    have z (w : Ω) := flat w (le_antisymm (no w) (hb w))
    simp only [z,Finset.sum_const_zero,mul_zero] at speed
    exact (not_lt_of_ge speed) (mul_pos hn hs)
  obtain ⟨w,hw⟩ := ex
  by_contra! no
  have hlt (i : Ω) (hi : 0 < B i) : (A i)^2*(2*D) < S^2*B i :=
    (div_lt_div_iff₀ hi (by positivity : 0 < 2*D)).mp (no i hi)
  have weak (i : Ω) : (A i)^2*(2*D) ≤ S^2*B i := by
    rcases (hb i).eq_or_lt with he|hp
    · simp [flat i he.symm,← he]
    · exact (hlt i hp).le
  have strict := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => weak i)
    ⟨w,Finset.mem_univ w,hlt w hw⟩
  rw [← Finset.sum_mul,← Finset.mul_sum] at strict
  linarith only [strict,mul_le_mul_of_nonneg_right u hd.le,
    mul_le_mul_of_nonneg_left cost (sq_nonneg S)]

end

theorem p4Q2PZ37BLG_walsh {ι Ω : Type} [DecidableEq ι]
    (e : ι → Ω → ℝ) (τ : ι → Equiv.Perm Ω)
    (unit : ∀ i w, (e i w)^2 = 1)
    (flip : ∀ i j w, e j (τ i w) = if j = i then -e j w else e j w) :
    (∀ s : Finset ι, ∀ w, (∏ i ∈ s, e i w)^2 = 1) ∧
    ∀ s t : Finset ι, s ≠ t → ∃ σ : Equiv.Perm Ω, ∀ w,
      (∏ i ∈ s, e i (σ w))*(∏ i ∈ t, e i (σ w)) =
      -((∏ i ∈ s, e i w)*(∏ i ∈ t, e i w)) := by
  constructor
  · intro s w
    rw [← Finset.prod_pow]
    simp [unit]
  have h (s : Finset ι) (j : ι) (w : Ω) :
      (∏ i ∈ s, e i (τ j w)) = if j ∈ s then -(∏ i ∈ s, e i w) else ∏ i ∈ s, e i w := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      by_cases a : j = i
      · subst j
        rw [Finset.prod_insert hi,Finset.prod_insert hi,ih]
        simp [flip,hi]
      · rw [Finset.prod_insert hi,Finset.prod_insert hi,ih]
        by_cases b : j ∈ s <;> simp [flip,a,Ne.symm a,b]
  intro s t ne
  have diff : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
    by_contra! he
    exact ne (Finset.ext he)
  obtain ⟨i,hi⟩ := diff
  refine ⟨τ i,?_⟩
  intro w
  rw [h,h]
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs,ht] at hi ⊢

theorem p4Q2PZ37BLG_integrate {Ω : Type} [Fintype Ω]
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (V : Ω → Obs) :
    (∫ U, ∑ w, |V w U| ∂μ) = ∑ w, AbsX μ (V w) := by
  classical
  have h (s : Finset Ω) : (∫ U, ∑ w ∈ s, |V w U| ∂μ) = ∑ w ∈ s, AbsX μ (V w) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert w s hw ih =>
      have a := p4Q2PZ37BHD_int μ (fun U => |V w U|) (V w).continuous.abs
      have b := p4Q2PZ37BHD_int μ (fun U => ∑ j ∈ s, |V j U|) (by fun_prop)
      simp only [Finset.sum_insert hw]
      rw [integral_add a b,ih]
  exact h Finset.univ

theorem p4Q2PZ37BLG_joint {ι Ω κ α : Type} [Fintype ι] [Fintype Ω]
    [Nonempty Ω] [Fintype κ] [DecidableEq ι]
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (V Z : Ω → Obs)
    (v : ι → Obs) (z : κ → Obs) (G : α → Obs)
    (e : ι → Ω → ℝ) (τ : ι → Equiv.Perm Ω)
    (unit : ∀ i w, (e i w)^2 = 1)
    (flip : ∀ i j w, e j (τ i w) = if j = i then -e j w else e j w)
    (s : κ → Finset ι) (inj : Function.Injective s)
    (vel : ∀ w U, V w U = ∑ i, e i w*v i U)
    (acc : ∀ w, Z w = ∑ j, (∏ i ∈ s j, e i w) • z j)
    (quiet : ∀ a j, ⟪I2[μ] (G a),I2[μ] (z j)⟫_ℝ = 0)
    (flat : ∀ w, AbsX μ (Z w) = 0 → AbsX μ (V w) = 0)
    (S D : Obs) (sp : ∀ U, S U = Real.sqrt (∑ i, (v i U)^2))
    (dp : ∀ U, D U = Real.sqrt (∑ i, (z i U)^2))
    (hs : 0 < ∫ U, S U ∂μ) (hd : 0 < ∫ U, D U ∂μ) :
    ∃ w, (∀ a, ⟪I2[μ] (G a),I2[μ] (Z w)⟫_ℝ = 0) ∧ 0 < AbsX μ (Z w) ∧
      (∫ U, S U ∂μ)^2/(2*(∫ U, D U ∂μ)) ≤ (AbsX μ (V w))^2/AbsX μ (Z w) := by
  have hi (F : Ω → Obs) : Integrable (fun U => ∑ w, |F w U|) μ :=
    p4Q2PZ37BHD_int μ (fun U => ∑ w, |F w U|) (by fun_prop)
  have a := p4Q2PZ37BHD_int μ (fun U => S U) S.continuous
  have b := p4Q2PZ37BHD_int μ (fun U => D U) D.continuous
  have speed : (∫ U, (Fintype.card Ω : ℝ)*S U ∂μ) ≤
      ∫ U, Real.sqrt 2*(∑ w, |V w U|) ∂μ := by
    refine integral_mono (a.const_mul _) ((hi V).const_mul _) ?_
    intro U
    change (Fintype.card Ω : ℝ)*S U ≤ Real.sqrt 2*(∑ w, |V w U|)
    simp only [sp,vel]
    exact p4Q2PZ37BLG_velocity e τ (fun i => v i U) unit flip
  obtain ⟨sq,sep⟩ := p4Q2PZ37BLG_walsh e τ unit flip
  have cost : (∫ U, ∑ w, |Z w U| ∂μ) ≤ ∫ U, (Fintype.card Ω : ℝ)*D U ∂μ := by
    refine integral_mono (hi Z) (b.const_mul _) ?_
    intro U
    change (∑ w, |Z w U|) ≤ (Fintype.card Ω : ℝ)*D U
    simp only [acc,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,dp]
    exact p4Q2PZ37BLG_cost (fun j w => ∏ i ∈ s j, e i w) (fun j => z j U)
      (fun j => sq (s j)) (fun j k h => sep _ _ (inj.ne h))
  rw [integral_const_mul,integral_const_mul,p4Q2PZ37BLG_integrate] at speed
  rw [p4Q2PZ37BLG_integrate,integral_const_mul] at cost
  obtain ⟨w,hw,hq⟩ := p4Q2PZ37BLG_select (fun w => AbsX μ (V w))
    (fun w => AbsX μ (Z w)) _ _ hs hd
    (fun w => integral_nonneg fun _ => abs_nonneg _) flat speed cost
  refine ⟨w,?_,hw,hq⟩
  intro j
  rw [acc]
  simp only [map_sum,map_smul,inner_sum,inner_smul_right,quiet,mul_zero,Finset.sum_const_zero]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_cube
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_scalar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_velocity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_parseval
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_rms
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_select
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_walsh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_integrate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLG_joint
