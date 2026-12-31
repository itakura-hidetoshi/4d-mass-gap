import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialMomentWindowV1_PZ37BLO
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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

local notation "GridZ" => (fun (u : Fin 3 → ℕ) (i : ℕ) =>
  (![2*(u 0:ℤ),2*(u 1:ℤ),2*(u 2:ℤ),2*(i:ℤ)] : Site))
local notation "CellZ" => (fun (u : Fin 3 → ℕ) (i : ℕ) => BaseF (GridZ u i))
local notation "CubeA" => (fun r : ℕ =>
  Finset.univ.image (fun u : Fin 3 → Fin r => fun j => (u j).val))

local notation "ArrowX" => (fun (V : Obs) (U : Cfg) => if 0 ≤ V U then (1:ℝ) else -1)
local notation "PairX" => (fun (μ : Measure Cfg) (V M : Obs) (S : Cfg → Cfg) =>
  ∫ U, ArrowX V U * M (S U) ∂μ)

local notation "IndexI" => (fun N : ℕ =>
  {p : Fin 3 × (Fin 3 → Fin (2*N+1)) × Fin (2*N) // (p.2.1 p.1).val < 2*N})
local notation "EdgeI" => (fun (N : ℕ) (p : IndexI N) =>
  (((![((p.val.2.1 0).val : ℤ)-N, ((p.val.2.1 1).val : ℤ)-N,
     ((p.val.2.1 2).val : ℤ)-N, (p.val.2.2.val : ℤ)] : Site), p.val.1.castSucc) : IE))

theorem p4Q2PZ37BLP_schur {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    (R : LinkGroupB → V →L[ℂ] V)
    (irr : ∀ W : Submodule ℂ V, W ≠ ⊥ → (∀ g x, x ∈ W → R g x ∈ W) → W = ⊤)
    (A : V →ₗ[ℂ] V) (comm : ∀ g x, A (R g x) = R g (A x)) :
    ∃ c : ℂ, ∀ x, A x = c • x := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue A
  have top := irr (Module.End.eigenspace A c) (Module.End.hasEigenvalue_iff.mp hc) (by
    intro g x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [comm,hx,map_smul])
  exact ⟨c,fun x => Module.End.mem_eigenspace_iff.mp (by rw [top]; exact Submodule.mem_top)⟩

theorem p4Q2PZ37BLP_average {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] [CompleteSpace V]
    (R : LinkGroupB → V →L[ℂ] V) (cr : Continuous R)
    (act : ∀ g h x, R (g*h) x = R g (R h x))
    (irr : ∀ W : Submodule ℂ V, W ≠ ⊥ → (∀ g x, x ∈ W → R g x ∈ W) → W = ⊤)
    (w : LinkGroupB → ℂ) (cw : Continuous w) (central : ∀ g h, w (g*h*g⁻¹) = w h) :
    ∃ c : ℂ, ∀ x : V, (∫ h, w h • R h x ∂DH) = c • x := by
  let F := fun h => w h • R h
  have cf : Continuous F := cw.smul cr
  have hi := cf.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  let A := ∫ h, F h ∂DH
  have ap (x : V) : A x = ∫ h, w h • R h x ∂DH :=
    ContinuousLinearMap.integral_apply hi x
  have comm (g : LinkGroupB) (x : V) : A (R g x) = R g (A x) := by
    have mp := normalizedCompactHaar_measurePreserving_mul_left_right LinkGroupB g g⁻¹
    have cx (z : V) : Continuous (fun h => w h • R h z) :=
      cw.smul (cr.clm_apply continuous_const)
    have eqn := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable
      (cx (R g x)).stronglyMeasurable
    rw [mp.map_eq] at eqn
    rw [ap,ap,eqn,← (R g).integral_comp_comm
      ((cx x).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _))]
    apply integral_congr_ae
    filter_upwards with h
    change w (g*h*g⁻¹) • R (g*h*g⁻¹) (R g x) = R g (w h • R h x)
    rw [central,← act,inv_mul_cancel_right,act,map_smul]
  obtain ⟨c,hc⟩ := p4Q2PZ37BLP_schur R irr A.toLinearMap comm
  exact ⟨c,fun x => (ap x).symm.trans (hc x)⟩

theorem p4Q2PZ37BLP_angle (t : ℝ) :
    (∫ x in (0:ℝ)..Real.pi, (3*Real.cos x-t*(1-Real.cos x^2)) *
       Real.sin x^2 * Real.exp (t*Real.cos x)) = 0 := by
  let f := fun x : ℝ => Real.sin x^3 * Real.exp (t*Real.cos x)
  let g := fun x : ℝ => (3*Real.cos x-t*(1-Real.cos x^2)) *
       Real.sin x^2 * Real.exp (t*Real.cos x)
  have d (x : ℝ) : HasDerivAt f (g x) x := by
    have h := ((Real.hasDerivAt_sin x).pow 3).mul
      (((Real.hasDerivAt_cos x).const_mul t).exp)
    have e : 1-Real.cos x^2 = Real.sin x^2 := by linarith [Real.sin_sq_add_cos_sq x]
    unfold g
    rw [e]
    convert h using 1
    norm_num
    ring
  have cg : Continuous g := by unfold g; fun_prop
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := Real.pi) (fun x _ => d x) (cg.intervalIntegrable _ _)
  simpa [f,g] using eqn

theorem p4Q2PZ37BLP_mix (A B C : ℝ) (hA : A < 0) (cross : A*C < B^2) :
    0 < A*B^2 + 2*B*(-B)*A + C*A^2 := by
  linarith only [mul_pos_of_neg_of_neg hA (sub_neg.mpr cross)]

theorem p4Q2PZ37BLP_best (G H : ℝ → ℝ) (t r : ℝ)
    (pos : ∀ x, 0 < G x) (touch : H t = r*G t)
    (a b c : ℝ) (shape : ∀ x, r*G x-H x = a*x^2+2*b*x+c)
    (ha : 0 < a) (det : a*c = b^2) :
    ∀ x, H x/G x ≤ H t/G t := by
  intro x
  rw [touch,mul_div_cancel_right₀ _ (pos t).ne',div_le_iff₀ (pos x)]
  have h : 0 ≤ a*(r*G x-H x) := by
    rw [shape]
    linarith only [sq_nonneg (a*x+b),det]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h ha)

open Manifold in
theorem p4Q2PZ37BLP_global {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [T2Space M] [BoundarylessManifold I M]
    (v : (x : M) → TangentSpace I x)
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (ε : ℝ) (he : 0 < ε)
    (loc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε))
    (x : M) : ∃! γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  obtain ⟨γ,h0,h⟩ := exists_isMIntegralCurve_of_isMIntegralCurveOn hv he loc x
  exact ⟨γ,⟨h0,h⟩,fun _ k => isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hv
    k.2 h (k.1.trans h0.symm)⟩

theorem p4Q2PZ37BLP_witness (d b e r : ℝ) (energy : 0 ≤ d-2*b+e)
    (probe : r ≤ 2*b-e) : r ≤ d := by
  linarith

theorem p4Q2PZ37BLP_residual {E : Type} [NormedAddCommGroup E]
    (v u : E) (K a : ℝ) (ha : 0 ≤ a) (hk : 0 ≤ K)
    (approx : ‖v-u‖ ≤ K*a) (size : ‖u‖ ≤ K*a) :
    ‖v‖^2 ≤ 4*K^2*a^2 := by
  have h : ‖v‖ ≤ 2*K*a := by linarith [norm_sub_norm_le v u]
  have hp : 0 ≤ 2*K*a := mul_nonneg (mul_nonneg (by norm_num) hk) ha
  linarith only [pow_le_pow_left₀ (norm_nonneg v) h 2,hp]

theorem p4Q2PZ37BLP_margin (q a c K d b L : ℝ)
    (hq : 0 ≤ q) (ha : 0 < a) (hc : 0 < c) (hk : 0 ≤ K)
    (low : L ≤ q*a) (high : 4*K*(q*a) ≤ c)
    (first : c*a ≤ d) (second : b ≤ K*a^2) :
    c*L/2 ≤ q*d-2*q^2*b := by
  have cap : max b 0 ≤ K*a^2 := max_le second (mul_nonneg hk (sq_nonneg a))
  linarith only [mul_le_mul_of_nonneg_left low hc.le,
    mul_le_mul_of_nonneg_left high (mul_nonneg hq ha.le),
    mul_le_mul_of_nonneg_left first hq,mul_le_mul_of_nonneg_left ((le_max_left b 0).trans cap) (sq_nonneg q)]

theorem p4Q2PZ37BLP_contrast {ι : Type} [Fintype ι] (w x : ι → ℝ) (q : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (m B δ : ℝ) (hd : 0 ≤ δ) (margin : δ ≤ m-2*B)
    (mean : m ≤ ∑ i, w i*((q:ℝ)*(1-x i)))
    (second : (∑ i, w i*((q:ℝ)*(1-x i))^2) ≤ B) :
    δ^2/16 ≤ (∑ i, w i*(x i)^q)-(∑ i, w i*((x i)^q)^2) := by
  have h := p4Q2PZ37BLO_gap w x q (δ/2) m B (by positivity) hw hn hx mean second
  linarith only [h,mul_le_mul_of_nonneg_left margin hd]

theorem p4Q2PZ37BLP_transport {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {g : Y → X} {T : Y → Y}
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g ν μ)
    (ht : MeasurePreserving T ν ν) :
    MeasurePreserving (g ∘ T ∘ f) μ μ := by
  apply Classical.byContradiction
  intro h
  exact h (hg.comp (ht.comp hf))

theorem p4Q2PZ37BLP_external {X Y : Type} (f : X → ℝ) (π : X → Y)
    (T : X → X) (keep : ∀ x, π (T x) = π x) (g : Y → ℝ) (x : X) :
    (f (T x)-g (π (T x)))-(f x-g (π x)) = f (T x)-f x := by
  rw [keep]
  ring

theorem p4Q2PZ37BLP_divergence (z d : ℝ) :
    Real.cos z*d + deriv (fun t => -Real.sin t*d) z = 0 := by
  have e : HasDerivAt (fun t => -Real.sin t*d) (-Real.cos z*d) z :=
    (Real.hasDerivAt_sin z).neg.mul_const d
  rw [e.deriv]
  ring

theorem p4Q2PZ37BLP_response {ι : Type} [Fintype ι] (w u : ι → ℝ)
    (m b : ℝ) (hm : 0 < m) (hb : 0 < b)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (mean : m ≤ ∑ i, w i*u i) (second : (∑ i, w i*(u i)^2) ≤ b) :
    m^2/(4*b) ≤ ∑ i ∈ Finset.univ.filter (fun i => m/2 ≤ u i), w i := by
  rw [div_le_iff₀ (by positivity),Finset.sum_filter]
  have h : ∀ i, 4*b*m*(w i*u i) - 2*b*m^2*w i - m^2*(w i*(u i)^2) ≤
      4*b^2*(if m/2 ≤ u i then w i else 0) := by
    intro i
    split
    · linarith only [mul_nonneg (hw i) (sq_nonneg (m*u i-2*b)),
        mul_nonneg (hw i) (mul_nonneg hb.le (sq_nonneg m))]
    · rename_i hi
      linarith only [mul_le_mul_of_nonneg_left (lt_of_not_ge hi).le
        (mul_nonneg (mul_nonneg hb.le hm.le) (hw i)),
        mul_nonneg (sq_nonneg m) (mul_nonneg (hw i) (sq_nonneg (u i)))]
  have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum,hn] at e
  apply le_of_mul_le_mul_left _ hb
  linarith only [e,mul_le_mul_of_nonneg_left mean (mul_nonneg hb.le hm.le),
    mul_le_mul_of_nonneg_left second (sq_nonneg m)]

theorem p4Q2PZ37BLP_budget (p S D K : ℝ) (hp : 0 ≤ p)
    (hs : p ≤ Real.pi*S) (hd : 0 < D) (hk : 2*D ≤ K) :
    p^2/(Real.pi^2*K) ≤ S^2/(2*D) := by
  have h := pow_le_pow_left₀ hp hs 2
  have pi := Real.pi_pos
  have pos : 0 < K := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hd.le,
    mul_le_mul_of_nonneg_left hk (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg S))]

theorem p4Q2PZ37BLP_limit (G H : ℕ → ℝ) (g h δ : ℝ)
    (hg : Tendsto G atTop (𝓝 g)) (hh : Tendsto H atTop (𝓝 h))
    (pos : 0 < g) (hd : 0 < δ) (low : ∀ n, δ^2/16*G n ≤ H n) :
    0 < h := by
  exact lt_of_lt_of_le (mul_pos (show 0 < δ^2/16 by positivity) pos) (p4Q2PZ37BLO_limit G H g h (δ^2/16) hg hh low)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_schur
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_angle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_mix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_best
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_global
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_witness
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_margin
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_contrast
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_external
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_divergence
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLP_limit
