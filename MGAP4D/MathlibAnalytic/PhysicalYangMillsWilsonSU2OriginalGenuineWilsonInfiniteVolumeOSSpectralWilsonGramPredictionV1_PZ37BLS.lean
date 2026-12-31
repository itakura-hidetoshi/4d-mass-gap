import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSingleSliceExchangeV1_PZ37BLR
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.Analysis.ODE.PicardLindelof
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

theorem p4Q2PZ37BLS_best {E W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (S : W →ₗ[ℝ] E) (f : E) :
    ∃ c : W, (∀ b, ⟪f-S c,S b⟫_ℝ = 0) ∧
      ∀ b, ‖f-S b‖^2 = ‖f-S c‖^2 + ‖S (c-b)‖^2 := by
  let K := LinearMap.range S
  obtain ⟨c,hc⟩ := K.starProjection_apply_mem f
  have ort (b : W) : ⟪f-S c,S b⟫_ℝ = 0 := by
    rw [hc]
    exact Submodule.starProjection_inner_eq_zero (K := K) f (S b) ⟨b,rfl⟩
  refine ⟨c,ort,fun b => ?_⟩
  have e : f-S b = f-S c+S (c-b) := by rw [map_sub]; abel
  rw [e,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (f-S c) (S (c-b)),
    ort,add_zero,zero_add]

theorem p4Q2PZ37BLS_gain {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f s : E) (unit : ‖f‖ = 1) :
    ‖f-s‖ ≤ 1/4 ↔ 15/16 ≤ 2*⟪f,s⟫_ℝ-‖s‖^2 := by
  have e : ‖f-s‖^2 = 1-2*⟪f,s⟫_ℝ+‖s‖^2 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,unit,real_inner_comm f s]
    ring
  constructor
  · intro h
    linarith only [e,pow_le_pow_left₀ (norm_nonneg _) h 2]
  · intro h
    nlinarith [norm_nonneg (f-s)]

theorem p4Q2PZ37BLS_refine {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f s v : E) (r : ℝ) (normal : r*‖v‖^2 = ⟪f-s,v⟫_ℝ) :
    ‖f-(s+r • v)‖^2 + r^2*‖v‖^2 = ‖f-s‖^2 := by
  rw [← sub_sub]
  generalize f-s = w at normal ⊢
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm w v,← normal]
  ring

theorem p4Q2PZ37BLS_projection {Ω : Type} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m₀) (f s : Lp ℝ 2 μ)
    (unit : ‖f‖ = 1) (zero : condExpL2 ℝ ℝ hm s = 0)
    (gain : 15/16 ≤ 2*⟪f,s⟫_ℝ-‖s‖^2) :
    ‖condExpL2 ℝ ℝ hm f‖ ≤ 1/4 := by
  have h := norm_condExpL2_le hm (f-s) (𝕜 := ℝ)
  rw [map_sub,zero,sub_zero] at h
  exact h.trans ((p4Q2PZ37BLS_gain f s unit).mpr gain)

theorem p4Q2PZ37BLS_slice {Ω : Type} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m₀) (F : ℕ → Lp ℝ 2 μ)
    (r : ℝ) (summ : Summable (fun j => ((1-r)*r^j) • F j)) :
    condExpL2 ℝ ℝ hm (∑' j : ℕ, ((1-r)*r^j) • F j) =
      ∑' j : ℕ, ((1-r)*r^j) • condExpL2 ℝ ℝ hm (F j) := by
  rw [(condExpL2 ℝ ℝ hm).map_tsum summ]
  simp only [map_smul]

theorem p4Q2PZ37BLS_markov {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (P : E →ₗ[ℝ] E) (x : ℕ → E)
    (start : P (x 0) = x 0) (step : ∀ n, P (x (n+1)) = T (P (x n)))
    (rev : ∀ u v, ⟪T u,v⟫_ℝ = ⟪u,T v⟫_ℝ) (n : ℕ) :
    P (x n) = (T^n) (x 0) ∧ ‖P (x n)‖^2 = ⟪x 0,P (x (n+n))⟫_ℝ := by
  have e (j : ℕ) : P (x j) = (T^j) (x 0) := by
    induction j with
    | zero => exact start
    | succ j ih => rw [step,ih,pow_succ']; rfl
  have move (j k : ℕ) : ⟪P (x j),P (x k)⟫_ℝ = ⟪x 0,P (x (j+k))⟫_ℝ := by
    induction j generalizing k with
    | zero => rw [start,zero_add]
    | succ j ih =>
      rw [step,rev,← step,ih,show j.succ+k = j+(k+1) by omega]
  exact ⟨e n,(real_inner_self_eq_norm_sq _).symm.trans (move n n)⟩

theorem p4Q2PZ37BLS_jump {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : E) (a : ℝ) (unit : ‖f‖ = 1) (stat : ‖g‖ = 1)
    (cost : ‖f-g‖^2 ≤ 2*a) : 1-⟪f,g⟫_ℝ ≤ a := by
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,unit,stat,real_inner_comm f g] at cost
  linarith

theorem p4Q2PZ37BLS_poisson {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (B : V →L[ℝ] V →L[ℝ] ℝ) (hb : IsCoercive B)
    (g : V) : ∃! ψ : V, ∀ w, B ψ w = ⟪g,w⟫_ℝ := by
  let L := hb.continuousLinearEquivOfBilin
  refine ⟨L.symm g,?_,?_⟩
  · intro w
    rw [← hb.continuousLinearEquivOfBilin_apply]
    exact congrArg (fun y => ⟪y,w⟫_ℝ) (L.apply_symm_apply g)
  · intro x h
    exact L.injective ((hb.unique_continuousLinearEquivOfBilin
      (v := x) (f := g) (fun w => (h w).symm)).symm.trans (L.apply_symm_apply g).symm)

theorem p4Q2PZ37BLS_angle (t : ℝ) :
    (∫ x in (0:ℝ)..Real.pi, (4*Real.cos x^2-1-t*Real.cos x*Real.sin x^2) *
       Real.sin x^2 * Real.exp (t*Real.cos x)) = 0 := by
  let f := fun x : ℝ => Real.cos x*Real.sin x^3 * Real.exp (t*Real.cos x)
  let g := fun x : ℝ => (4*Real.cos x^2-1-t*Real.cos x*Real.sin x^2) *
       Real.sin x^2 * Real.exp (t*Real.cos x)
  have d (x : ℝ) : HasDerivAt f (g x) x := by
    have h := ((Real.hasDerivAt_cos x).mul ((Real.hasDerivAt_sin x).pow 3)).mul
      (((Real.hasDerivAt_cos x).const_mul t).exp)
    unfold g
    convert h using 1
    norm_num
    linarith only [congrArg (fun z : ℝ => z*Real.sin x^2*Real.exp (t*Real.cos x))
      (Real.sin_sq_add_cos_sq x)]
  have cg : Continuous g := by unfold g; fun_prop
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := Real.pi) (fun x _ => d x) (cg.intervalIntegrable _ _)
  simpa [f,g] using eqn

theorem p4Q2PZ37BLS_second (m z y v : ℝ) (h : y = 5*z) (e : z = 4*v-1)
    (expand : m = y-6*z+9*v) : m = 1+5*v := by
  linarith

theorem p4Q2PZ37BLS_fourth (y z : ℝ) (hz : |z| ≤ 1) :
    (y-3*z)^4 ≤ 8*(y^4+81) := by
  have h := pow_le_pow_left₀ (abs_nonneg z) hz 4
  rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_abs] at h
  rw [one_pow] at h
  have q : 0 ≤ (y+3*z)^2*(5*(y-3*z)^2+2*(y^2+(3*z)^2)) := by positivity
  have e : 8*(y^4+81)-(y-3*z)^4 =
      (y+3*z)^2*(5*(y-3*z)^2+2*(y^2+(3*z)^2))+648*(1-(z^2)^2) := by ring
  apply sub_nonneg.mp
  rw [e]
  exact add_nonneg q (mul_nonneg (by norm_num) (sub_nonneg.mpr h))

theorem p4Q2PZ37BLS_link (v : Ix → LinkGroupB) (b : ℝ) (hb : 0 ≤ b)
    (D : LinkGroupB → ℝ) (cd : Continuous D)
    (second : (∫ y : LinkGroupB, Real.exp (b*RadK v*chi y) ∂DH) ≤
      ∫ y : LinkGroupB, D y^2*Real.exp (b*RadK v*chi y) ∂DH)
    (fourth : (∫ y : LinkGroupB, D y^4*Real.exp (b*RadK v*chi y) ∂DH) ≤
      8208*(∫ y : LinkGroupB, Real.exp (b*RadK v*chi y) ∂DH)) :
    ∃ u : LinkGroupB, Part v b/91 ≤ ∫ y, |D (y*u)| * Wt v b y ∂DH := by
  obtain ⟨u,_,_,shift⟩ := p4Q2PZ37BLO_radial v b hb
  refine ⟨u,?_⟩
  have z := shift (fun _ => 1) continuous_const
  simp only [one_mul] at z
  refine (le_of_le_of_eq ?_ (shift (fun y => |D y|) cd.abs).symm)
  let w := fun y : LinkGroupB => Real.exp (b*RadK v*chi y)
  have cw : Continuous w := (continuous_const.mul p4Q2PZ37AWJ_char_cont).rexp
  have i₁ : Integrable (fun y => |D y| * w y) DH := (cd.abs.mul cw).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have i₂ : Integrable (fun y => D y^2*w y) DH := ((cd.pow 2).mul cw).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have i₄ : Integrable (fun y => D y^4*w y) DH := ((cd.pow 4).mul cw).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have e := integral_mono (i₂.const_mul (3*91^2))
    ((i₁.const_mul (2*91^3)).add i₄) (fun y => by
      change 3*91^2*(D y^2*w y) ≤ 2*91^3*(|D y| * w y)+D y^4*w y
      linarith only [mul_le_mul_of_nonneg_right (p4Q2PZ37BLR_minor (D y))
        (show 0 ≤ w y from (Real.exp_pos _).le)])
  simp only [Pi.add_apply] at e
  rw [integral_add (i₁.const_mul (2*91^3)) i₄,integral_const_mul,integral_const_mul] at e
  change (∫ y, Wt v b y ∂DH)/91 ≤ ∫ y, |D y| * w y ∂DH
  rw [z]
  have nn : 0 ≤ ∫ y, w y ∂DH := integral_nonneg fun _ => (Real.exp_pos _).le
  unfold w at e nn ⊢
  linarith only [e,second,fourth,nn]

theorem p4Q2PZ37BLS_hessian (r C F J A : ℝ) (hr : 0 ≤ r) (cap : r ≤ 1)
    (hc : 0 ≤ C) (hf : 0 ≤ F) (hj : 0 ≤ J)
    (est : A ≤ (1-r)*F+r*C*J) : A ≤ F+C*J := by
  linarith only [est,mul_nonneg hr hf,mul_le_mul_of_nonneg_right cap (mul_nonneg hc hj)]

theorem p4Q2PZ37BLS_kernel {ι : Type} [Fintype ι] (P M : ι → ℝ) (C : ℝ)
    (cap : ∀ i, |M i| ≤ C) :
    |∑ i, P i*M i| ≤ C * ∑ i, |P i| := by
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm C]
  exact mul_le_mul_of_nonneg_left (cap i) (abs_nonneg _)

theorem p4Q2PZ37BLS_exchange {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u f s : E) (unit : ‖f‖ = 1) (hu : ‖u‖ ≤ 1) (overlap : 1/2 ≤ ⟪u,f⟫_ℝ)
    (gain : 15/16 ≤ 2*⟪f,s⟫_ℝ-‖s‖^2)
    (p A C v K : ℝ) (ibp : ⟪u,s⟫_ℝ ≤ p)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (parts : v^2 ≤ C*(A+5/4*v))
    (cost : K ≤ 16*A+9*(5/4*v)) :
    1/4 ≤ p ∧ K ≤ 16*A+9*(5/4*(2*C+A)) := by
  refine ⟨p4Q2PZ37BLR_speed u f (-s) hu overlap ?_ p ?_,
    p4Q2PZ37BLR_cost A C v K ha hc parts cost⟩
  · rw [← sub_eq_add_neg]
    exact (p4Q2PZ37BLS_gain f s unit).mpr gain
  · rw [inner_neg_right,neg_neg]
    exact ibp

theorem p4Q2PZ37BLS_common {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (pos : ∀ y, 0 ≤ ⟪y,B y⟫_ℝ)
    (symm : ∀ y z, ⟪y,B z⟫_ℝ = ⟪z,B y⟫_ℝ)
    (u s : E) (x : ℕ → E) (eqn : x 0 = u+B u) (unit : ‖x 0‖ = 1)
    (short : ⟪x 0,B (x 0)⟫_ℝ ≤ 1) (hx : ∀ j, ‖x j‖ ≤ 1)
    (n : ℕ) (P : E →ₗ[ℝ] E) (proj : ∀ y, ‖P y‖ ≤ ‖y‖)
    (zero : P s = 0) (tower : ‖x n‖ ≤ ‖P (x 0)‖)
    (gain : 15/16 ≤ 2*⟪x 0,s⟫_ℝ-‖s‖^2)
    (q a L k : ℝ) (step : ∀ j, B (a • x j) = x j-x (j+1))
    (hk : 0 < k) (budget : 5*k*((n:ℝ)*a) ≤ 1)
    (hq : 0 ≤ q) (ha : 0 < a) (low : L ≤ q*a) (high : 16*(q*a) ≤ k) :
    ‖P (x 0)‖ ≤ 1/4 ∧
    k*L/8 ≤ q*(a*⟪u,B u⟫_ℝ)-2*q^2*(a^2*‖B u‖^2) := by
  have rem := (proj (x 0-s)).trans ((p4Q2PZ37BLS_gain (x 0) s unit).mpr gain)
  rw [map_sub,zero,sub_zero] at rem
  exact ⟨rem,p4Q2PZ37BLR_construct B pos symm u x eqn unit short hx n
    (tower.trans rem) q a L k step hk budget hq ha low high⟩

theorem p4Q2PZ37BLS_obstruction {ι : Type} [Fintype ι] (w x : ι → ℝ)
    (n : ℕ) (a : ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hx : ∀ i, 0 ≤ x i)
    (short : (∑ i, w i*(1-x i)) ≤ a)
    (tail : (∑ i, w i*(x i)^n) ≤ 1/4) : 3/4 ≤ (n:ℝ)*a := by
  have h : ∀ i, w i-(n:ℝ)*(w i*(1-x i)) ≤ w i*(x i)^n := by
    intro i
    linarith only [mul_le_mul_of_nonneg_left (p4Q2PZ37BLO_lower (x i) (hx i) n) (hw i)]
  have e := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans tail
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hn] at e
  linarith only [e,mul_le_mul_of_nonneg_left short (Nat.cast_nonneg n)]

theorem p4Q2PZ37BLS_survive (G H : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) (x y δ : ℝ)
    (hg : ∀ j, Tendsto (G j) atTop (𝓝 (g j))) (hh : ∀ j, Tendsto (H j) atTop (𝓝 (h j)))
    (hx : Tendsto g atTop (𝓝 x)) (hy : Tendsto h atTop (𝓝 y))
    (px : 0 < x) (pd : 0 < δ)
    (bound : ∀ j n, δ^2/16*G j n ≤ H j n) : 0 < y := by
  exact lt_of_lt_of_le (mul_pos (show 0 < δ^2/16 by positivity) px)
    (p4Q2PZ37BLQ_dense G H g h x y (δ^2/16) hg hh hx hy bound)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_best
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_refine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_slice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_markov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_jump
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_poisson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_angle
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_second
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_fourth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_link
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_hessian
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_common
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLS_survive
