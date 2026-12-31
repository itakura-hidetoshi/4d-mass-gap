import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSchurTransferProbeV1_PZ37BLP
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

theorem p4Q2PZ37BLQ_haar :
    (∫ y : LinkGroupB, chi y ^ 2 ∂DH) = 1/4 := by
  have c : Continuous (fun y : LinkGroupB => chi y ^ 2) := p4Q2PZ37AWJ_char_cont.pow 2
  have ci := c.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have trans (g : LinkGroupB) :
      (∫ y : LinkGroupB, chi (y*g)^2 ∂DH) = ∫ y : LinkGroupB, chi y^2 ∂DH := by
    have mp : MeasurePreserving (fun y => y*g) DH DH := by
      simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right LinkGroupB 1 g
    have z := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable c.stronglyMeasurable
    rw [mp.map_eq] at z
    exact z.symm
  have ic (k : Fin 3) : Integrable (fun y : LinkGroupB => chi (y*Quat k.succ)^2) DH :=
    (c.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : (∫ y : LinkGroupB, 1-chi y^2 ∂DH) =
      ∫ y : LinkGroupB, ∑ k : Fin 3, chi (y*Quat k.succ)^2 ∂DH := by
    apply integral_congr_ae
    filter_upwards with y
    exact p4Q2PZ37BHA_frame y
  rw [integral_sub (integrable_const _) ci,integral_finset_sum _ (fun k _ => ic k)] at h
  simp only [trans,Finset.sum_const,Finset.card_univ,Fintype.card_fin,integral_const,
    probReal_univ,one_smul] at h
  norm_num at h
  linarith

theorem p4Q2PZ37BLQ_sine (t : ℝ) (u : ℕ → ℝ) (base : u 0 = 1)
    (first : u 1 = 2*Real.cos t)
    (step : ∀ n, u (n+2) = 2*Real.cos t*u (n+1)-u n) (n : ℕ) :
    u n * Real.sin t = Real.sin (((n:ℝ)+1)*t) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [base]
  | one =>
    rw [first, Nat.cast_one,show (1:ℝ)+1=2 by norm_num,Real.sin_two_mul]
    ring
  | more n ih jh =>
    let x := ((n:ℝ)+1+1)*t
    have e : Real.sin (x+t)+Real.sin (x-t) = 2*Real.cos t*Real.sin x := by
      rw [Real.sin_add,Real.sin_sub]
      ring
    rw [show x-t = ((n:ℝ)+1)*t by unfold x; ring,← ih] at e
    rw [step]
    push_cast at jh ⊢
    rw [show ((n:ℝ)+2+1)*t = x+t by unfold x; ring]
    change u (n+1)*Real.sin t = Real.sin x at jh
    rw [← jh] at e
    linarith only [e]

theorem p4Q2PZ37BLQ_gram (A B C : ℝ) (ha : A < 0) (cross : A*C < B^2) :
    0 < A*(-B/A)^2 + 2*B*(-B/A) + C := by
  have e : (A*(-B/A)^2+2*B*(-B/A)+C)*A^2 = A*B^2+2*B*(-B)*A+C*A^2 := by
    have ne := ha.ne
    have h : -B/A*A = -B := div_mul_cancel₀ _ ne
    calc
      _ = A*(-B/A*A)^2 + 2*B*(-B/A*A)*A + C*A^2 := by ring
      _ = _ := by rw [h]; ring
  apply pos_of_mul_pos_left _ (sq_nonneg A)
  rw [e]
  exact p4Q2PZ37BLP_mix A B C ha cross

theorem p4Q2PZ37BLQ_uniform {M : Type} [TopologicalSpace M] [CompactSpace M]
    (P : M → ℝ → Prop) (mono : ∀ x a b, a ≤ b → P x b → P x a)
    (loc : ∀ x, ∃ s ∈ 𝓝 x, ∃ b : ℝ, 0 < b ∧ ∀ y ∈ s, P y b) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, P x a := by
  let Q := fun s : Set M => ∃ b : ℝ, 0 < b ∧ ∀ x ∈ s, P x b
  have all : Q Set.univ := by
    refine isCompact_univ.induction_on (p := Q) ⟨1,by norm_num,by simp⟩ ?_ ?_ ?_
    · rintro s t h ⟨b,hb,k⟩
      exact ⟨b,hb,fun y hy => k y (h hy)⟩
    · rintro s t ⟨a,ha,f⟩ ⟨b,hb,g⟩
      refine ⟨min a b,lt_min ha hb,?_⟩
      rintro y (hy|hy)
      · exact mono y _ a (min_le_left _ _) (f y hy)
      · exact mono y _ b (min_le_right _ _) (g y hy)
    · intro x _
      rw [nhdsWithin_univ]
      exact loc x
  obtain ⟨a,ha,h⟩ := all
  exact ⟨a,ha,fun x => h x (Set.mem_univ x)⟩

open Manifold in
theorem p4Q2PZ37BLQ_complete {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [T2Space M] [BoundarylessManifold I M] [CompactSpace M]
    (v : (x : M) → TangentSpace I x)
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (loc : ∀ x : M, ∃ s ∈ 𝓝 x, ∃ b : ℝ, 0 < b ∧ ∀ y ∈ s,
      ∃ γ : ℝ → M, γ 0 = y ∧ IsMIntegralCurveOn γ v (Ioo (-b) b))
    (x : M) : ∃! γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  obtain ⟨a,ha,h⟩ := p4Q2PZ37BLQ_uniform
    (fun y b => ∃ γ : ℝ → M, γ 0 = y ∧ IsMIntegralCurveOn γ v (Ioo (-b) b))
    (by
      rintro y b c le ⟨γ,e,k⟩
      exact ⟨γ,e,k.mono (Ioo_subset_Ioo (neg_le_neg le) le)⟩) loc
  exact p4Q2PZ37BLP_global v hv a ha h x

theorem p4Q2PZ37BLQ_resolve {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ)
    (u f : E) (eqn : f = u+B u) (unit : ‖f‖ = 1) :
    ‖u‖ ≤ 1 ∧ ‖B u‖ ≤ 1 := by
  have h := real_inner_self_eq_norm_sq f
  rw [unit,eqn,inner_add_left,inner_add_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm u (B u)] at h
  constructor
  · nlinarith [pos u,sq_nonneg ‖B u‖]
  · nlinarith [pos u,sq_nonneg ‖u‖]

theorem p4Q2PZ37BLQ_trial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ)
    (symm : ∀ x y, ⟪x,B y⟫_ℝ = ⟪y,B x⟫_ℝ)
    (u f t : E) (eqn : f = u+B u)
    (test : 1/2 ≤ 2*⟪t,f⟫_ℝ-⟪t,t⟫_ℝ-⟪t,B t⟫_ℝ) :
    1/2 ≤ ⟪u,f⟫_ℝ := by
  have p := pos (u-t)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,symm u t] at p
  have h := real_inner_self_nonneg (x := u-t)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm t u] at h
  rw [eqn,inner_add_right] at test ⊢
  linarith only [p,h,test]

theorem p4Q2PZ37BLQ_probe {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ)
    (symm : ∀ x y, ⟪x,B y⟫_ℝ = ⟪y,B x⟫_ℝ)
    (u f h : E) (small : ‖u‖ ≤ 1) (overlap : 1/2 ≤ ⟪u,f⟫_ℝ)
    (approx : ‖f-B h‖ ≤ 1/4) (k : ℝ) (hk : 0 < k)
    (cost : k*⟪h,B h⟫_ℝ ≤ 1/4) : k/4 ≤ ⟪u,B u⟫_ℝ := by
  have e := real_inner_le_norm u (f-B h)
  rw [inner_sub_right] at e
  have low : 1/4 ≤ ⟪u,B h⟫_ℝ := by
    linarith only [e,overlap,mul_le_mul small approx (norm_nonneg _) zero_le_one]
  have z := pos (u-k • h)
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,symm h u] at z
  linarith only [z,mul_le_mul_of_nonneg_left low hk.le,mul_le_mul_of_nonneg_left cost hk.le]

theorem p4Q2PZ37BLQ_filtered {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ)
    (symm : ∀ x y, ⟪x,B y⟫_ℝ = ⟪y,B x⟫_ℝ)
    (u f t h : E) (eqn : f = u+B u) (unit : ‖f‖ = 1)
    (test : 1/2 ≤ 2*⟪t,f⟫_ℝ-⟪t,t⟫_ℝ-⟪t,B t⟫_ℝ)
    (approx : ‖f-B h‖ ≤ 1/4) (k : ℝ) (hk : 0 < k)
    (cost : k*⟪h,B h⟫_ℝ ≤ 1/4)
    (q a L : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (low : L ≤ q*a) (high : 16*(q*a) ≤ k) :
    k*L/8 ≤ q*(a*⟪u,B u⟫_ℝ)-2*q^2*(a^2*‖B u‖^2) := by
  obtain ⟨small,bound⟩ := p4Q2PZ37BLQ_resolve B pos u f eqn unit
  have ov := p4Q2PZ37BLQ_trial B pos symm u f t eqn test
  have lo := p4Q2PZ37BLQ_probe B pos symm u f h small ov approx k hk cost
  have hi := pow_le_pow_left₀ (norm_nonneg _) bound 2
  have z := p4Q2PZ37BLP_margin q a (k/4) 1 (a*⟪u,B u⟫_ℝ) (a^2*‖B u‖^2) L
    hq ha (by positivity) zero_le_one low (by linarith only [high])
    (by linarith only [mul_le_mul_of_nonneg_left lo ha.le])
    (by linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg a)])
  linarith only [z]

theorem p4Q2PZ37BLQ_orbit {G : Type} [Group G] (z : G → ℝ)
    (inv : ∀ g h, z (g*h) = z h) (x y : G) : z x = z y := by
  apply Classical.byContradiction
  intro h
  exact h (by simpa only [inv_mul_cancel_right] using inv (x*y⁻¹) y)

theorem p4Q2PZ37BLQ_vertical (z d : ℝ) :
    z*d + d/3*(-3*z) = 0 := by
  ring

theorem p4Q2PZ37BLQ_bracket (D U V : ℝ) (dU dV : ℝ)
    (comm : D = U-V) : (U+dV*dU)-(V+dU*dV)-D = 0 := by
  linarith

theorem p4Q2PZ37BLQ_weak {X : Type} [AddCommGroup X] [Module ℝ X] [Mul X]
    (I : X →ₗ[ℝ] ℝ) (U V : X →ₗ[ℝ] X) (dU dV : X)
    (hu : ∀ f, I (U f) = -I (dU*f)) (hv : ∀ f, I (V f) = -I (dV*f))
    (f : X) : I (dV*U f-dU*V f-(U (V f)-V (U f))) = 0 := by
  rw [map_sub,map_sub,map_sub,hu,hv]
  ring

theorem p4Q2PZ37BLQ_rate (p S D K : ℝ) (hp : 0 ≤ p)
    (hs : 2*p ≤ 3*Real.pi*S) (hd : 0 < D) (hk : 4*D ≤ K) :
    8*p^2/(9*Real.pi^2*K) ≤ S^2/(2*D) := by
  have pos : 0 < K := by linarith
  have pi := Real.pi_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 2*p) hs 2
  linarith only [mul_le_mul_of_nonneg_right h hd.le,
    mul_le_mul_of_nonneg_left hk (mul_nonneg (sq_nonneg Real.pi) (sq_nonneg S))]

theorem p4Q2PZ37BLQ_absorb (S D K r p : ℝ) (hd : 0 < D) (hk : 2*D ≤ K)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (speed : r*p ≤ S) :
    (r*p)^2/K ≤ S^2/(2*D) := by
  exact div_le_div₀ (sq_nonneg S) (pow_le_pow_left₀ (mul_nonneg hr hp) speed 2)
    (by positivity) hk

theorem p4Q2PZ37BLQ_dense (G H : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) (x y c : ℝ)
    (hg : ∀ j, Tendsto (G j) atTop (𝓝 (g j))) (hh : ∀ j, Tendsto (H j) atTop (𝓝 (h j)))
    (hx : Tendsto g atTop (𝓝 x)) (hy : Tendsto h atTop (𝓝 y))
    (bound : ∀ j n, c*G j n ≤ H j n) : c*x ≤ y := by
  exact p4Q2PZ37BLO_limit g h x y c hx hy fun j =>
    p4Q2PZ37BLO_limit (G j) (H j) (g j) (h j) c (hg j) (hh j) (bound j)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_sine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_uniform
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_complete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_resolve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_probe
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_filtered
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_vertical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_bracket
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_weak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_absorb
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLQ_dense
