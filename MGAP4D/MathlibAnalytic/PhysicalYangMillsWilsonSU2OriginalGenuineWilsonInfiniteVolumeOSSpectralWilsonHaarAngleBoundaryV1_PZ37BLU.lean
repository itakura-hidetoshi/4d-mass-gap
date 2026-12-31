import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonHaarProjectableExchangeV1_PZ37BLT
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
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

theorem p4Q2PZ37BLU_density (f : ℝ → ℝ) :
    (∫ x, f x ∂((volume.restrict (Ioc (0:ℝ) Real.pi)).withDensity
      (fun x => ENNReal.ofReal (2/Real.pi * Real.sin x^2)))) =
      (2/Real.pi) * ∫ x in (0:ℝ)..Real.pi, Real.sin x^2 * f x := by
  have c : Continuous (fun x : ℝ => 2/Real.pi * Real.sin x^2) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul c.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f,
    intervalIntegral.integral_of_le Real.pi_pos.le,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,mul_assoc]

theorem p4Q2PZ37BLU_mass :
    IsProbabilityMeasure ((volume.restrict (Ioc (0:ℝ) Real.pi)).withDensity
      (fun x => ENNReal.ofReal (2/Real.pi * Real.sin x^2))) := by
  let μ := (volume.restrict (Ioc (0:ℝ) Real.pi)).withDensity
    (fun x => ENNReal.ofReal (2/Real.pi * Real.sin x^2))
  have h : (μ univ).toReal = 1 := by
    have e := p4Q2PZ37BLU_density (fun _ => 1)
    simp only [integral_const,smul_eq_mul,mul_one,integral_sin_sq,Real.sin_zero,
      Real.sin_pi,zero_mul,sub_zero,zero_add] at e
    change μ.real univ = 1
    rw [e]
    field_simp
  have hn : μ univ ≠ ∞ := by intro a; rw [a,ENNReal.toReal_top] at h; norm_num at h
  exact ⟨by change μ univ = 1; rw [← ENNReal.ofReal_toReal hn,h,ENNReal.ofReal_one]⟩

theorem p4Q2PZ37BLU_angular (F D : ℝ → ℝ) (cf : Continuous F) (cd : Continuous D)
    (hd : ∀ x, HasDerivAt F (D x) x) :
    (∫ y, D (Real.cos y)*(1-Real.cos y^2)-3*F (Real.cos y)*Real.cos y
      ∂((volume.restrict (Ioc (0:ℝ) Real.pi)).withDensity
        (fun x => ENNReal.ofReal (2/Real.pi * Real.sin x^2)))) = 0 := by
  let g := fun y : ℝ => Real.sin y^2 *
    (D (Real.cos y)*(1-Real.cos y^2)-3*F (Real.cos y)*Real.cos y)
  let f := fun y : ℝ => -(Real.sin y^3 * F (Real.cos y))
  have d (y : ℝ) : HasDerivAt f (g y) y := by
    have h := (((Real.hasDerivAt_sin y).pow 3).mul
      ((hd _).comp y (Real.hasDerivAt_cos y))).neg
    convert h using 1
    unfold g
    norm_num [Function.comp_def]
    linarith only [congrArg (fun z : ℝ => z*Real.sin y^2*D (Real.cos y))
      (Real.sin_sq_add_cos_sq y)]
  have cg : Continuous g := by unfold g; fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := Real.pi) (fun y _ => d y) (cg.intervalIntegrable _ _)
  rw [p4Q2PZ37BLU_density]
  change 2/Real.pi * (∫ y in (0:ℝ)..Real.pi, g y) = 0
  rw [e]
  simp [f]

theorem p4Q2PZ37BLU_int {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (mx : Measurable X)
    (bx : ∀ x, X x ∈ Icc (-1:ℝ) 1) (f : ℝ → ℝ) (cf : Continuous f) :
    Integrable (fun x => f (X x)) μ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    cf.continuousOn
  exact (integrable_const C).mono' (cf.measurable.comp mx).aestronglyMeasurable
    (Eventually.of_forall fun x => hC _ (bx x))

theorem p4Q2PZ37BLU_moments {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (mx : Measurable X)
    (bx : ∀ x, X x ∈ Icc (-1:ℝ) 1)
    (stein : ∀ F D : ℝ → ℝ, Continuous F → Continuous D →
      (∀ x, HasDerivAt F (D x) x) → (∫ y, D (X y)*(1-X y^2)-3*F (X y)*X y ∂μ) = 0) :
    (∫ y, X y ∂μ) = 0 ∧ ∀ n : ℕ,
      ((n:ℝ)+4)*(∫ y, X y^(n+2) ∂μ) = ((n:ℝ)+1)*(∫ y, X y^n ∂μ) := by
  constructor
  · have h := stein (fun _ => 1) (fun _ => 0) continuous_const continuous_const
      (fun x => hasDerivAt_const x _)
    simp only [zero_mul,zero_sub,mul_one,integral_neg,integral_const_mul] at h
    linarith
  intro n
  have h := stein (fun x => x^(n+1)) (fun x => ((n:ℝ)+1)*x^n)
    (by fun_prop) (by fun_prop) (fun x => by
      simpa using (hasDerivAt_id' x).pow (n+1))
  have ip (m : ℕ) : Integrable (fun y => X y^m) μ :=
    p4Q2PZ37BLU_int μ X mx bx (fun x => x^m) (by fun_prop)
  have e (y : Ω) : ((n:ℝ)+1)*X y^n*(1-X y^2)-3*X y^(n+1)*X y =
      ((n:ℝ)+1)*X y^n-((n:ℝ)+4)*X y^(n+2) := by ring
  simp_rw [e] at h
  rw [integral_sub ((ip n).const_mul _) ((ip (n+2)).const_mul _),
    integral_const_mul,integral_const_mul] at h
  linarith

theorem p4Q2PZ37BLU_approx {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (mx : Measurable X)
    (bx : ∀ x, X x ∈ Icc (-1:ℝ) 1) (f : ℝ → ℝ) (cf : Continuous f)
    (p : Polynomial ℝ) (ε : ℝ) (hp : ∀ z ∈ Icc (-1:ℝ) 1, |p.eval z-f z| < ε) :
    |(∫ y, p.eval (X y) ∂μ) - ∫ y, f (X y) ∂μ| ≤ ε := by
  rw [← integral_sub (p4Q2PZ37BLU_int μ X mx bx _ p.continuous)
    (p4Q2PZ37BLU_int μ X mx bx f cf),← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => p.eval (X y)-f (X y)) (C := ε)
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact (hp _ (bx y)).le)
  simpa using h

theorem p4Q2PZ37BLU_tests (f : ℝ → ℝ) (cf : Continuous f) :
    (∫ y : LinkGroupB, f (chi y) ∂DH) =
    ∫ y, f (Real.cos y) ∂((volume.restrict (Ioc (0:ℝ) Real.pi)).withDensity
      (fun x => ENNReal.ofReal (2/Real.pi * Real.sin x^2))) := by
  let μ := (volume.restrict (Ioc (0:ℝ) Real.pi)).withDensity
    (fun x => ENNReal.ofReal (2/Real.pi * Real.sin x^2))
  letI : IsProbabilityMeasure μ := p4Q2PZ37BLU_mass
  have c := p4Q2PZ37AWJ_char_cont.measurable
  have h (y : LinkGroupB) : chi y ∈ Icc (-1:ℝ) 1 := by
    have a : 0 ≤ 1-chi y^2 := by
      rw [p4Q2PZ37BHA_frame]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor <;> nlinarith
  have b (y : ℝ) : Real.cos y ∈ Icc (-1:ℝ) 1 := ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have m := Real.continuous_cos.measurable
  obtain ⟨l,hl⟩ := p4Q2PZ37BLU_moments DH chi c h p4Q2PZ37BLT_stein
  obtain ⟨r,hr⟩ := p4Q2PZ37BLU_moments μ Real.cos m b p4Q2PZ37BLU_angular
  have eqn (n : ℕ) : (∫ y, chi y^n ∂DH) = ∫ y, Real.cos y^n ∂μ := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp
      | 1 => simpa only [pow_one] using l.trans r.symm
      | n+2 =>
        apply mul_left_cancel₀ (show (n:ℝ)+4 ≠ 0 by positivity)
        rw [hl,hr,ih n (by omega)]
  have poly (p : Polynomial ℝ) : (∫ y, p.eval (chi y) ∂DH) = ∫ y, p.eval (Real.cos y) ∂μ := by
    induction p using Polynomial.induction_on' with
    | add p q ip iq =>
      simp only [Polynomial.eval_add]
      rw [integral_add (p4Q2PZ37BLU_int DH chi c h _ p.continuous)
        (p4Q2PZ37BLU_int DH chi c h _ q.continuous),
        integral_add (p4Q2PZ37BLU_int μ Real.cos m b _ p.continuous)
        (p4Q2PZ37BLU_int μ Real.cos m b _ q.continuous),ip,iq]
    | monomial n a =>
      simp only [Polynomial.eval_monomial,integral_const_mul,eqn]
  let δ := (∫ y, f (chi y) ∂DH) - ∫ y, f (Real.cos y) ∂μ
  by_contra ne
  have pos : 0 < |δ|/3 := div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) (by norm_num)
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f cf.continuousOn _ pos
  have a := abs_le.mp (p4Q2PZ37BLU_approx DH chi c h f cf p _ hp)
  have d := abs_le.mp (p4Q2PZ37BLU_approx μ Real.cos m b f cf p _ hp)
  rw [poly] at a
  have z : |δ| ≤ 2*(|δ|/3) := by
    apply abs_le.mpr
    unfold δ
    constructor <;> linarith only [a.1,a.2,d.1,d.2]
  linarith only [pos,z]

theorem p4Q2PZ37BLU_Haar :
    Measure.map (fun y : LinkGroupB => Real.arccos (chi y)) DH =
      (volume.restrict (Ioc (0:ℝ) Real.pi)).withDensity
        (fun x => ENNReal.ofReal (2/Real.pi * Real.sin x^2)) := by
  let μ := (volume.restrict (Ioc (0:ℝ) Real.pi)).withDensity
    (fun x => ENNReal.ofReal (2/Real.pi * Real.sin x^2))
  letI : IsProbabilityMeasure μ := p4Q2PZ37BLU_mass
  let T := fun y : LinkGroupB => Real.arccos (chi y)
  have ct : Continuous T := Real.continuous_arccos.comp p4Q2PZ37AWJ_char_cont
  let ν : FiniteMeasure ℝ := ⟨Measure.map T DH,by infer_instance⟩
  let σ : FiniteMeasure ℝ := ⟨μ,by infer_instance⟩
  suffices ν = σ from congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ)) this
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  change (∫ x, f x ∂Measure.map T DH) = ∫ x, f x ∂μ
  rw [integral_map_of_stronglyMeasurable ct.measurable f.continuous.stronglyMeasurable]
  refine (p4Q2PZ37BLU_tests (fun x => f (Real.arccos x))
    (f.continuous.comp Real.continuous_arccos)).trans ?_
  unfold μ
  rw [p4Q2PZ37BLU_density,p4Q2PZ37BLU_density]
  apply congrArg (fun z : ℝ => 2/Real.pi*z)
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le Real.pi_pos.le] at hx
  simp only [Real.arccos_cos hx.1 hx.2]

theorem p4Q2PZ37BLU_weighted (t : ℝ) (f : ℝ → ℝ) (cf : Continuous f) :
    (∫ y : LinkGroupB, f (chi y)*Real.exp (t*chi y) ∂DH) =
      (2/Real.pi) * ∫ x in (0:ℝ)..Real.pi, Real.sin x^2 *
        (f (Real.cos x)*Real.exp (t*Real.cos x)) := by
  exact (p4Q2PZ37BLU_tests (fun x => f x*Real.exp (t*x)) (by fun_prop)).trans
    (p4Q2PZ37BLU_density _)

theorem p4Q2PZ37BLU_transport {G : Type} [Group G] (u g h a : ℕ → G) (n : ℕ)
    (fixed : ∀ j, n ≤ j → a j = 1) :
    (fun j => (g j*u j*(h j)⁻¹)⁻¹*(g j*a j*(g j)⁻¹)*(g j*u j*(h j)⁻¹)) =
      (fun j => h j*((u j)⁻¹*a j*u j)*(h j)⁻¹) ∧
    ∀ j, n ≤ j → (u j)⁻¹*a j*u j = 1 := by
  constructor
  · funext j
    group
  intro j hj
  rw [fixed j hj]
  simp

theorem p4Q2PZ37BLU_tent (n : ℕ) (hn : 0 < n) :
    2*(∑ j ∈ Finset.range n, ((1-(j:ℝ)/n)-(1-((j:ℝ)+1)/n))^2) = 2/(n:ℝ) := by
  have e (j : ℕ) : (1-(j:ℝ)/n)-(1-((j:ℝ)+1)/n) = 1/(n:ℝ) := by ring
  simp_rw [e]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp

theorem p4Q2PZ37BLU_acceleration {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d J D H W : Ω → ℝ)
    (ij : Integrable J μ) (ir : Integrable (fun x => D x-H x) μ)
    (parts : (∫ x, d x^2 ∂μ) = -(∫ x, J x+(H x+W x) ∂μ))
    (acc : (∫ x, D x+W x ∂μ) = 0) (ia : Integrable (fun x => D x+W x) μ) :
    (∫ x, d x^2 ∂μ) = ∫ x, D x-H x-J x ∂μ := by
  have e (x : Ω) : J x+(H x+W x) = (D x+W x)-(D x-H x-J x) := by ring
  have k : Integrable (fun x => D x-H x-J x) μ := ir.sub ij
  simp_rw [e] at parts
  rw [integral_sub ia k,acc,zero_sub,neg_neg] at parts
  exact parts

theorem p4Q2PZ37BLU_action (L E R S B n : ℝ) (hn : 0 < n)
    (project : 1+L ≤ E) (cancel : E ≤ R+S+2*B/n)
    (budget : 15*n*(R+S-1)+30*B ≤ n) : 15*L ≤ 1 := by
  have h : 2*B/n ≤ 1+1/15-(R+S) := by
    rw [div_le_iff₀ hn]
    linarith only [budget]
  linarith

theorem p4Q2PZ37BLU_join {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u f b : E) (unit : ‖f‖ = 1) (hu : ‖u‖ ≤ 1) (overlap : 1/2 ≤ ⟪u,f⟫_ℝ)
    (orth : ⟪f,b⟫_ℝ = 0) (energy R S B n : ℝ) (hn : 0 < n)
    (project : 1+‖b‖^2 ≤ energy) (cancel : energy ≤ R+S+2*B/n)
    (budget : 15*n*(R+S-1)+30*B ≤ n)
    (p A C v K : ℝ) (ibp : ⟪u,((15/16:ℝ) • (f+b))⟫_ℝ ≤ p)
    (ha : 0 ≤ A) (hc : 0 ≤ C) (parts : v^2 ≤ C*(A+5/4*v))
    (cost : K ≤ 16*A+9*(5/4*v)) :
    ‖f-((15/16:ℝ) • (f+b))‖ ≤ 1/4 ∧ 1/4 ≤ p ∧ K ≤ 16*A+9*(5/4*(2*C+A)) := by
  exact p4Q2PZ37BLT_same u f b unit hu overlap orth
    (p4Q2PZ37BLU_action _ _ _ _ _ _ hn project cancel budget) p A C v K ibp ha hc parts cost

theorem p4Q2PZ37BLU_ratio (l h ε x y m : ℝ) (he : 0 ≤ ε) (ha : ε ≤ 1)
    (hx : l ≤ x) (hy : y ≤ h) :
    (ε*m+(1-ε)*y)-(ε*m+(1-ε)*x) ≤ (1-ε)*(h-l) ∧ 0 ≤ 1-ε ∧ 1-ε ≤ 1 := by
  refine ⟨?_,by linarith,by linarith⟩
  linarith only [mul_le_mul_of_nonneg_left (sub_le_sub hy hx) (sub_nonneg.mpr ha)]

theorem p4Q2PZ37BLU_ground {X : Type} [MeasurableSpace X] (μ : Measure X)
    (k : X → X → ℝ) (pos : ∀ x y, 0 ≤ k x y) (symm : ∀ x y, k x y = k y x)
    (u : ℕ → X → ℝ) (a : ℕ → ℝ) (h : X → ℝ) (r δ : ℝ) (hd : 0 < δ)
    (lb : ∀ n x, δ ≤ u n x) (la : ∀ n, δ ≤ a n)
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (h x)))
    (ha : Tendsto a atTop (𝓝 r))
    (step : ∀ n x, (∫ y, k x y*u n y ∂μ) = a n*u (n+1) x)
    (dom : ∀ x, ∃ g : X → ℝ, Integrable g μ ∧
      ∀ n, AEStronglyMeasurable (fun y => k x y*u n y) μ ∧ ∀ y, ‖k x y*u n y‖ ≤ g y) :
    (∀ x, 0 < h x) ∧ (∀ x, (∫ y, k x y*h y ∂μ) = r*h x) ∧
    ∃ p : X → X → ℝ, (∀ x y, 0 ≤ p x y) ∧ (∀ x, (∫ y, p x y ∂μ) = 1) ∧
      (∀ x y, h x^2*p x y = h y^2*p y x) ∧ (∀ y, (∫ x, h x^2*p x y ∂μ) = h y^2) := by
  have hh (x : X) := lt_of_lt_of_le hd (ge_of_tendsto (hu x)
    (Eventually.of_forall fun n => lb n x))
  have hr := lt_of_lt_of_le hd (ge_of_tendsto ha (Eventually.of_forall la))
  have eqn (x : X) : (∫ y, k x y*h y ∂μ) = r*h x := by
    obtain ⟨g,ig,hg⟩ := dom x
    have t : Tendsto (fun n => ∫ y, k x y*u n y ∂μ) atTop (𝓝 (∫ y, k x y*h y ∂μ)) :=
      tendsto_integral_of_dominated_convergence g (fun n => (hg n).1) ig
        (fun n => Eventually.of_forall (hg n).2)
        (Eventually.of_forall fun y => (hu y).const_mul (k x y))
    simp_rw [step] at t
    exact tendsto_nhds_unique t (ha.mul ((hu x).comp (tendsto_add_atTop_nat 1)))
  exact ⟨hh,eqn,p4Q2PZ37BLT_transfer μ k h r hr hh pos symm eqn⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_angular
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_int
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_approx
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_tests
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_Haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_weighted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_tent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_acceleration
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_join
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLU_ground
