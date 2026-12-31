import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonGramPredictionV1_PZ37BLS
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

theorem p4Q2PZ37BLT_diff (F D : ℝ → LinkGroupB → ℝ)
    (cf : Continuous (Function.uncurry F)) (cd : Continuous (Function.uncurry D))
    (h : ∀ t y, HasDerivAt (fun s => F s y) (D t y) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ y, F s y ∂DH) (∫ y, D t y ∂DH) t := by
  have cm (s : ℝ) : Continuous (F s) := cf.comp (continuous_const.prodMk continuous_id)
  have dm : Continuous (D t) := cd.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := t-1) (b := t+1) |>.prod
    (isCompact_univ (X := LinkGroupB))).exists_bound_of_continuousOn cd.continuousOn
  have hs : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) hs (Eventually.of_forall fun s => (cm s).aestronglyMeasurable)
    ((cm t).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _))
    dm.aestronglyMeasurable (Eventually.of_forall fun y s hsy => hC (s,y) ⟨hsy,Set.mem_univ _⟩)
    (integrable_const _) (Eventually.of_forall fun y s _ => h s y)).2

theorem p4Q2PZ37BLT_rotate (q : LinkGroupB) (hq : chi q = 0)
    (F D : ℝ → ℝ) (cf : Continuous F) (cd : Continuous D)
    (hd : ∀ x, HasDerivAt F (D x) x) :
    (∫ y : LinkGroupB, D (chi y)*chi (y*q)^2-F (chi y)*chi y ∂DH) = 0 := by
  let X := fun t : ℝ => fun y : LinkGroupB =>
    Real.cos t * chi y + Real.sin t * chi (y*q)
  let Y := fun t : ℝ => fun y : LinkGroupB =>
    -Real.sin t * chi y + Real.cos t * chi (y*q)
  have c := p4Q2PZ37AWJ_char_cont
  have cx : Continuous (Function.uncurry X) := by unfold X Function.uncurry; fun_prop
  have cy : Continuous (Function.uncurry Y) := by unfold Y Function.uncurry; fun_prop
  have dx (t : ℝ) (y : LinkGroupB) : HasDerivAt (fun s => X s y) (Y t y) t :=
    ((Real.hasDerivAt_cos t).mul_const _).add ((Real.hasDerivAt_sin t).mul_const _)
  have dy (t : ℝ) (y : LinkGroupB) : HasDerivAt (fun s => Y s y) (-X t y) t := by
    have h := ((Real.hasDerivAt_sin t).neg.mul_const (chi y)).add
      ((Real.hasDerivAt_cos t).mul_const (chi (y*q)))
    convert h using 1
    unfold X
    ring
  let H := fun x => ∫ r in (0:ℝ)..x, F r
  have dh (x : ℝ) : HasDerivAt H (F x) x :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have ch : Continuous H := continuous_iff_continuousAt.mpr fun x => (dh x).continuousAt
  have eqn (t : ℝ) : (∫ y, H (X t y) ∂DH) = ∫ y, H (chi y) ∂DH := by
    obtain ⟨r,u,hr,h,e⟩ := p4Q2PZ37BHA_blend 1 q (Real.cos t) (Real.sin t)
    rw [inv_one,one_mul,hq,mul_zero,add_zero,Real.cos_sq_add_sin_sq] at h
    have er : r = 1 := by nlinarith
    simp only [mul_one,er,one_mul] at e
    have mp : MeasurePreserving (fun y => y*u) DH DH := by
      simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right LinkGroupB 1 u
    have z := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable
      (ch.comp c).stronglyMeasurable
    rw [mp.map_eq] at z
    unfold X
    simp_rw [e]
    exact z.symm
  have first (t : ℝ) : (∫ y, F (X t y)*Y t y ∂DH) = 0 := by
    have z := p4Q2PZ37BLT_diff (fun s y => H (X s y)) (fun s y => F (X s y)*Y s y)
      (ch.comp cx) ((cf.comp cx).mul cy) (fun s y => (dh _).comp s (dx s y)) t
    simp_rw [eqn] at z
    exact z.unique (hasDerivAt_const _ _)
  have z := p4Q2PZ37BLT_diff (fun s y => F (X s y)*Y s y)
    (fun s y => D (X s y)*Y s y*Y s y+F (X s y)*(-X s y))
    ((cf.comp cx).mul cy) ((((cd.comp cx).mul cy).mul cy).add ((cf.comp cx).mul cx.neg))
    (fun s y => ((hd _).comp s (dx s y)).mul (dy s y)) 0
  simp_rw [first] at z
  have e := z.unique (hasDerivAt_const _ _)
  simpa [X,Y,sq,mul_assoc,sub_eq_add_neg] using e

theorem p4Q2PZ37BLT_stein (F D : ℝ → ℝ) (cf : Continuous F) (cd : Continuous D)
    (hd : ∀ x, HasDerivAt F (D x) x) :
    (∫ y : LinkGroupB, D (chi y)*(1-chi y^2)-3*F (chi y)*chi y ∂DH) = 0 := by
  let g := fun k : Fin 3 => fun y : LinkGroupB =>
    D (chi y)*chi (y*Quat k.succ)^2-F (chi y)*chi y
  have ig (k : Fin 3) : Integrable (g k) DH := by
    have c := p4Q2PZ37AWJ_char_cont
    have cg : Continuous (g k) := by unfold g; fun_prop
    exact cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eqn (y : LinkGroupB) : D (chi y)*(1-chi y^2)-3*F (chi y)*chi y =
      ∑ k : Fin 3, g k y := by
    unfold g
    rw [p4Q2PZ37BHA_frame,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const]
    simp
    ring
  simp_rw [eqn]
  rw [integral_finset_sum _ (fun k _ => ig k)]
  exact Finset.sum_eq_zero fun k _ => p4Q2PZ37BLT_rotate _ (p4Q2PZ37BHA_zero k) F D cf cd hd


theorem p4Q2PZ37BLT_polynomial (z t d : ℝ) (hz : 0 ≤ 1-z^2)
    (hd : d = t*(1-z^2)-3*z) :
    d*(228*(d+2*z)-2*d^3)+(1-z^2)*(228*(-2*t*z-1)+6*d^2*(2*t*z+3))+200 ≤
      2000*|d| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg d) (sq_nonneg (|d|-10)))
    (show 0 ≤ |d|+20 by positivity)
  have e : |d|^4 = d^4 := by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_abs,pow_mul]
  have m : 300*d^2 ≤ 2000*|d|+d^4 := by linarith only [h,e,sq_abs d]
  have l : (1-z^2)*(2*t*z+3) = 2*z*d+3+3*z^2 := by rw [hd]; ring
  have b : (1-z^2)*(-2*t*z-1) = -2*z*d-1-5*z^2 := by rw [hd]; ring
  rw [mul_add (1-z^2),mul_left_comm (1-z^2) 228,b,mul_left_comm (1-z^2) (6*d^2),l]
  linarith only [m,mul_nonneg (sq_nonneg d) (sq_nonneg (d-6*z)),
    mul_nonneg (sq_nonneg d) hz,sq_nonneg z]

theorem p4Q2PZ37BLT_response (t : ℝ) :
    (∫ y : LinkGroupB, Real.exp (t*chi y) ∂DH)/10 ≤
      ∫ y : LinkGroupB, |t*(1-chi y^2)-3*chi y| * Real.exp (t*chi y) ∂DH := by
  let d := fun x : ℝ => t*(1-x^2)-3*x
  let g := fun x : ℝ => 228*(d x+2*x)-2*d x^3
  let j := fun x : ℝ => 228*(-2*t*x-1)+6*d x^2*(2*t*x+3)
  let w := fun x : ℝ => Real.exp (t*x)
  let F := fun x => g x*w x
  let D := fun x => (j x+g x*t)*w x
  have cd : Continuous d := by unfold d; fun_prop
  have cg : Continuous g := by unfold g; fun_prop
  have cj : Continuous j := by unfold j; fun_prop
  have cw : Continuous w := by unfold w; fun_prop
  have cf : Continuous F := cg.mul cw
  have cD : Continuous D := (cj.add (cg.mul continuous_const)).mul cw
  have hd (x : ℝ) : HasDerivAt d (-2*t*x-3) x := by
    convert ((((hasDerivAt_id' x).pow 2).const_sub 1).const_mul t).sub
      ((hasDerivAt_id' x).const_mul 3) using 1
    norm_num
    ring
  have hg (x : ℝ) : HasDerivAt g (j x) x := by
    convert (((hd x).add ((hasDerivAt_id' x).const_mul 2)).const_mul 228).sub
      (((hd x).pow 3).const_mul 2) using 1
    unfold j
    norm_num
    ring
  have hf (x : ℝ) : HasDerivAt F (D x) x := by
    have hw : HasDerivAt w (w x*t) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul t).exp
    convert (hg x).mul hw using 1
    unfold D
    ring
  have c := p4Q2PZ37AWJ_char_cont
  let S := fun y : LinkGroupB => D (chi y)*(1-chi y^2)-3*F (chi y)*chi y
  have cs : Continuous S := by unfold S; fun_prop
  have i := cs.integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have a := (cw.comp c).integrable_of_hasCompactSupport (μ := DH) (HasCompactSupport.of_compactSpace _)
  have b := ((cd.comp c).abs.mul (cw.comp c)).integrable_of_hasCompactSupport
    (μ := DH) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (i.add (a.const_mul 200)) (b.const_mul 2000) (fun y => by
    have hz : 0 ≤ 1-chi y^2 := by
      rw [p4Q2PZ37BHA_frame]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have m : d (chi y)*g (chi y)+(1-chi y^2)*j (chi y)+200 ≤ 2000*|d (chi y)| :=
      p4Q2PZ37BLT_polynomial _ t _ hz rfl
    change S y+200*w (chi y) ≤ 2000*(|d (chi y)| * w (chi y))
    unfold S D F
    unfold d at m ⊢
    linarith only [mul_le_mul_of_nonneg_right m (show 0 ≤ w (chi y) from (Real.exp_pos _).le)])
  simp only [Pi.add_apply] at h
  rw [integral_add i (a.const_mul 200),integral_const_mul,integral_const_mul] at h
  have eqn : (∫ y, S y ∂DH) = 0 := p4Q2PZ37BLT_stein F D cf cD hf
  rw [eqn] at h
  simp only [Pi.mul_apply,Function.comp_apply,d,w] at h
  linarith only [h]

theorem p4Q2PZ37BLT_link (v : Ix → LinkGroupB) (b : ℝ) (hb : 0 ≤ b) :
    ∃ u : LinkGroupB, Part v b/10 ≤
      ∫ y, |b*RadK v*(1-chi (y*u)^2)-3*chi (y*u)| * Wt v b y ∂DH := by
  obtain ⟨u,_,_,shift⟩ := p4Q2PZ37BLO_radial v b hb
  refine ⟨u,?_⟩
  have z := shift (fun _ => 1) continuous_const
  simp only [one_mul] at z
  have c := p4Q2PZ37AWJ_char_cont
  have h : Continuous (fun y : LinkGroupB => |b*RadK v*(1-chi y^2)-3*chi y|) := by fun_prop
  refine le_of_le_of_eq ?_ (shift _ h).symm
  exact le_of_eq_of_le (congrArg (fun x : ℝ => x/10) z) (p4Q2PZ37BLT_response (b*RadK v))

theorem p4Q2PZ37BLT_transfer {X : Type} [MeasurableSpace X] (μ : Measure X)
    (k : X → X → ℝ) (h : X → ℝ) (r : ℝ) (hr : 0 < r) (hh : ∀ x, 0 < h x)
    (pos : ∀ x y, 0 ≤ k x y) (symm : ∀ x y, k x y = k y x)
    (eig : ∀ x, (∫ y, k x y*h y ∂μ) = r*h x) :
    ∃ p : X → X → ℝ, (∀ x y, 0 ≤ p x y) ∧ (∀ x, (∫ y, p x y ∂μ) = 1) ∧
      (∀ x y, h x^2*p x y = h y^2*p y x) ∧ (∀ y, (∫ x, h x^2*p x y ∂μ) = h y^2) := by
  let p := fun x y => k x y*h y/(r*h x)
  have row (x : X) : (∫ y, p x y ∂μ) = 1 := by
    unfold p
    rw [integral_div,eig,div_self (mul_pos hr (hh x)).ne']
  have bal (x y : X) : h x^2*p x y = h y^2*p y x := by
    unfold p
    rw [symm x y]
    have hx := hh x
    have hy := hh y
    field_simp
  refine ⟨p,fun x y => div_nonneg (mul_nonneg (pos x y) (hh y).le)
    (mul_pos hr (hh x)).le,row,bal,fun y => ?_⟩
  simp_rw [fun x => bal x y]
  rw [integral_const_mul,row,mul_one]

theorem p4Q2PZ37BLT_cancel {R : Type} [CommRing R] (P U : R → R) (e F : R)
    (add : ∀ x y, U (x+y) = U x+U y) (prod : ∀ x y, U (x*y) = U x*y+x*U y)
    (comm : ∀ x, U (P x) = P (U x+e*x)) :
    U (U (P F)) = P (U (U F)+2*e*U F+(U e+e^2)*F) := by
  have op : (fun x => U (U (P x))) =
      (fun x => P (U (U x)+2*e*U x+(U e+e^2)*x)) := by
    funext x
    rw [comm,comm,add,prod]
    congr 1
    ring
  exact Classical.byContradiction fun h => h (congrFun op F)

theorem p4Q2PZ37BLT_boundary (v w d s b : ℝ)
    (factor : d = -s-b+v+w) (poisson : w = -v) : -d = s+b := by
  linarith

theorem p4Q2PZ37BLT_optimal (B G c : ℝ) (hg : 0 < G) :
    2*c*B-c^2*G + G*(c-B/G)^2 = B^2/G ∧
    (15/16 ≤ 2*(B/G)*B-(B/G)^2*G ↔ 15*G ≤ 16*B^2) := by
  have e (x : ℝ) : 2*x*B-x^2*G + G*(x-B/G)^2 = B^2/G := by
    field_simp
    ring
  refine ⟨e c,?_⟩
  have a := e (B/G)
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at a
  rw [a,le_div_iff₀ hg]
  constructor <;> intro h <;> linarith

theorem p4Q2PZ37BLT_same {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u f b : E) (unit : ‖f‖ = 1) (hu : ‖u‖ ≤ 1) (overlap : 1/2 ≤ ⟪u,f⟫_ℝ)
    (orth : ⟪f,b⟫_ℝ = 0) (small : 15*‖b‖^2 ≤ 1)
    (p A C v K : ℝ) (ibp : ⟪u,((15/16:ℝ) • (f+b))⟫_ℝ ≤ p)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (parts : v^2 ≤ C*(A+5/4*v))
    (cost : K ≤ 16*A+9*(5/4*v)) :
    ‖f-((15/16:ℝ) • (f+b))‖ ≤ 1/4 ∧ 1/4 ≤ p ∧ K ≤ 16*A+9*(5/4*(2*C+A)) := by
  have g : 15/16 ≤ 2*⟪f,((15/16:ℝ) • (f+b))⟫_ℝ-‖(15/16:ℝ) • (f+b)‖^2 := by
    rw [real_inner_smul_right,inner_add_right,orth,real_inner_self_eq_norm_sq,
      norm_smul,mul_pow,norm_add_sq_real,orth,unit,Real.norm_eq_abs,sq_abs]
    linarith only [small]
  exact ⟨(p4Q2PZ37BLS_gain _ _ unit).mpr g,
    p4Q2PZ37BLS_exchange u f _ unit hu overlap g p A C v K ibp ha hc parts cost⟩

theorem p4Q2PZ37BLT_fisher (a r I p early : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hi : 0 ≤ I) (hp : 1/4 ≤ p) (he : early ≤ 1/8)
    (score : p ≤ early+r*Real.sqrt (I*a/2)) :
    1/(32*r^2*a) ≤ I := by
  have m : 1/8 ≤ r*Real.sqrt (I*a/2) := by linarith
  have n := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) m 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at n
  rw [div_le_iff₀ (by positivity : 0 < 32*r^2*a)]
  linarith only [n]

theorem p4Q2PZ37BLT_window (x : ℝ) (hx : x < 1) :
    15*(2*x/(1-x)) ≤ 1 ↔ 31*x ≤ 1 := by
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-x)]
  constructor <;> intro h <;> linarith

theorem p4Q2PZ37BLT_limit (G H : ℕ → ℕ → ℝ) (g h : ℕ → ℝ) (x y m : ℝ)
    (hg : ∀ j, Tendsto (G j) atTop (𝓝 (g j))) (hh : ∀ j, Tendsto (H j) atTop (𝓝 (h j)))
    (hx : Tendsto g atTop (𝓝 x)) (hy : Tendsto h atTop (𝓝 y))
    (bound : ∀ j n, m*G j n ≤ H j n) : m*x ≤ y := by
  exact p4Q2PZ37BLQ_dense G H g h x y m hg hh hx hy bound

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_diff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_rotate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_stein
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_polynomial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_link
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_boundary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_optimal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_same
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_fisher
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLT_limit
