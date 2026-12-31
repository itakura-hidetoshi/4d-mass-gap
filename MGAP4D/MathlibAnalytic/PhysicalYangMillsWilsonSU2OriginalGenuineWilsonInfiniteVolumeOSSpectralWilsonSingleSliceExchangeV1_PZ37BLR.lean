import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonResolventGaugeExchangeV1_PZ37BLQ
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

theorem p4Q2PZ37BLR_series {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ht : ‖T‖ ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) (lt : r < 1) :
    (1 - r • T) * (∑' j : ℕ, (r • T)^j) = 1 ∧
    (∑' j : ℕ, (r • T)^j) * (1 - r • T) = 1 := by
  have small : ‖r • T‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg hr]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr ht) lt
  have s := summable_geometric_of_norm_lt_one small
  exact ⟨s.one_sub_mul_tsum_pow,s.tsum_pow_mul_one_sub⟩

theorem p4Q2PZ37BLR_resolvent {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ht : ‖T‖ ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) (lt : r < 1) (f : E) :
    ∃! u : E, u - r • T u = (1-r) • f := by
  let R := ∑' j : ℕ, (r • T)^j
  obtain ⟨a,b⟩ := p4Q2PZ37BLR_series T ht r hr lt
  refine ⟨R ((1-r) • f),?_,?_⟩
  · exact congrArg (fun L : E →L[ℝ] E => L ((1-r) • f)) a
  · intro v hv
    have e : R (v-r • T v) = v := congrArg (fun L : E →L[ℝ] E => L v) b
    rw [hv] at e
    exact e.symm

theorem p4Q2PZ37BLR_trial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (f : E) (unit : ‖f‖ = 1) (short : ⟪f,B f⟫_ℝ ≤ 1) :
    let t := (1/2 : ℝ) • f
    1/2 ≤ 2*⟪t,f⟫_ℝ-⟪t,t⟫_ℝ-⟪t,B t⟫_ℝ := by
  dsimp only
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq,unit]
  linarith only [short]

theorem p4Q2PZ37BLR_telescope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →ₗ[ℝ] E) (a : ℝ) (x : ℕ → E)
    (step : ∀ j, B (a • x j) = x j-x (j+1)) (n : ℕ) :
    x 0-B (∑ j ∈ Finset.range n, a • x j) = x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,map_add,step,← sub_sub,ih]
    abel

theorem p4Q2PZ37BLR_size {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : 0 ≤ a) (x : ℕ → E) (hx : ∀ j, ‖x j‖ ≤ 1) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, a • x j‖ ≤ (n:ℝ)*a := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, ‖a • x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, a := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul,Real.norm_of_nonneg ha]
      exact mul_le_of_le_one_right ha (hx j)
    _ = _ := by simp

theorem p4Q2PZ37BLR_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (f h : E) (unit : ‖f‖ = 1) (rem : ‖f-B h‖ ≤ 1/4)
    (k : ℝ) (hk : 0 < k) (budget : 5*k*‖h‖ ≤ 1) :
    k*⟪h,B h⟫_ℝ ≤ 1/4 := by
  have hi : ‖B h‖ ≤ 5/4 := by
    have e := norm_sub_norm_le (B h) f
    rw [norm_sub_rev] at e
    linarith
  have z := (real_inner_le_norm h (B h)).trans
    (mul_le_mul_of_nonneg_left hi (norm_nonneg h))
  linarith only [mul_le_mul_of_nonneg_left z hk.le,budget]

theorem p4Q2PZ37BLR_construct {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : E →ₗ[ℝ] E) (pos : ∀ x, 0 ≤ ⟪x,B x⟫_ℝ)
    (symm : ∀ x y, ⟪x,B y⟫_ℝ = ⟪y,B x⟫_ℝ)
    (u : E) (x : ℕ → E) (eqn : x 0 = u+B u) (unit : ‖x 0‖ = 1)
    (short : ⟪x 0,B (x 0)⟫_ℝ ≤ 1) (hx : ∀ j, ‖x j‖ ≤ 1)
    (n : ℕ) (tail : ‖x n‖ ≤ 1/4)
    (q a L k : ℝ) (step : ∀ j, B (a • x j) = x j-x (j+1))
    (hk : 0 < k) (budget : 5*k*((n:ℝ)*a) ≤ 1)
    (hq : 0 ≤ q) (ha : 0 < a) (low : L ≤ q*a) (high : 16*(q*a) ≤ k) :
    k*L/8 ≤ q*(a*⟪u,B u⟫_ℝ)-2*q^2*(a^2*‖B u‖^2) := by
  let h := ∑ j ∈ Finset.range n, a • x j
  have rem : ‖x 0-B h‖ ≤ 1/4 := by
    unfold h
    rw [p4Q2PZ37BLR_telescope B a x step n]
    exact tail
  have cost := p4Q2PZ37BLR_energy B (x 0) h unit rem k hk
    ((mul_le_mul_of_nonneg_left (p4Q2PZ37BLR_size a ha.le x hx n) (by positivity)).trans budget)
  exact p4Q2PZ37BLQ_filtered B pos symm u (x 0) ((1/2:ℝ) • x 0) h eqn unit
    (p4Q2PZ37BLR_trial B (x 0) unit short) rem k hk cost q a L hq ha low high

theorem p4Q2PZ37BLR_angles (t : ℝ) (j : ℕ) :
    (∫ x in (0:ℝ)..Real.pi, (((2*j+3:ℕ):ℝ)*Real.cos x-t*Real.sin x^2) *
       Real.sin x^(2*j+2) * Real.exp (t*Real.cos x)) = 0 := by
  let f := fun x : ℝ => Real.sin x^(2*j+3) * Real.exp (t*Real.cos x)
  let g := fun x : ℝ => (((2*j+3:ℕ):ℝ)*Real.cos x-t*Real.sin x^2) *
       Real.sin x^(2*j+2) * Real.exp (t*Real.cos x)
  have d (x : ℝ) : HasDerivAt f (g x) x := by
    have h := ((Real.hasDerivAt_sin x).pow (2*j+3)).mul
      (((Real.hasDerivAt_cos x).const_mul t).exp)
    unfold g
    convert h using 1
    simp only [Pi.pow_apply]
    rw [show 2*j+3-1 = 2*j+2 by omega,show Real.sin x^(2*j+3) =
      Real.sin x^(2*j+2)*Real.sin x by rw [← pow_succ]]
    ring
  have cg : Continuous g := by unfold g; fun_prop
  have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := Real.pi) (fun x _ => d x) (cg.intervalIntegrable _ _)
  simpa [f,g] using eqn

theorem p4Q2PZ37BLR_fourth (m : ℕ → ℝ) (base : m 0 = 1)
    (step : ∀ j : ℕ, m (j+1) ≤ (2*(j:ℝ)+3)*m j) (d : ℝ)
    (cap : d ≤ 8*(m 4+81)) : d ≤ 8208 := by
  have h0 := step 0
  have h1 := step 1
  have h2 := step 2
  have h3 := step 3
  norm_num at h0 h1 h2 h3
  linarith

theorem p4Q2PZ37BLR_minor (x : ℝ) :
    3*91^2*x^2 ≤ 2*91^3*|x|+x^4 := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-91)))
    (show 0 ≤ |x|+182 by positivity)
  have e : |x|^4 = x^4 := by rw [show (4:ℕ) = 2*2 by norm_num,pow_mul,sq_abs,pow_mul]
  linarith only [h,e,sq_abs x]

theorem p4Q2PZ37BLR_score (μ : Measure LinkGroupB) (D : LinkGroupB → ℝ)
    (i₁ : Integrable (fun y => |D y|) μ)
    (i₂ : Integrable (fun y => D y^2) μ) (i₄ : Integrable (fun y => D y^4) μ)
    (second : 1 ≤ ∫ y, D y^2 ∂μ) (fourth : (∫ y, D y^4 ∂μ) ≤ 8208) :
    1/91 ≤ ∫ y, |D y| ∂μ := by
  have e := integral_mono (i₂.const_mul (3*91^2))
    ((i₁.const_mul (2*91^3)).add i₄) (fun y => p4Q2PZ37BLR_minor (D y))
  simp only [Pi.add_apply] at e
  rw [integral_add (i₁.const_mul (2*91^3)) i₄,integral_const_mul,integral_const_mul] at e
  linarith only [e,second,fourth]

theorem p4Q2PZ37BLR_speed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u f d : E) (hu : ‖u‖ ≤ 1) (ov : 1/2 ≤ ⟪u,f⟫_ℝ)
    (err : ‖f+d‖ ≤ 1/4) (p : ℝ) (ibp : -⟪u,d⟫_ℝ ≤ p) : 1/4 ≤ p := by
  have h := real_inner_le_norm u (f+d)
  rw [inner_add_right] at h
  linarith only [h,ov,ibp,mul_le_mul hu err (norm_nonneg _) zero_le_one]

theorem p4Q2PZ37BLR_cost (A C v K : ℝ) (ha : 0 ≤ A) (hc : 0 ≤ C)
    (parts : v^2 ≤ C*(A+5/4*v)) (cost : K ≤ 16*A+9*(5/4*v)) :
    K ≤ 16*A+9*(5/4*(2*C+A)) := by
  have h : v ≤ 2*C+A := by
    by_contra! neg
    have e := mul_pos (sub_pos.mpr neg) (show 0 < v by linarith)
    linarith only [parts,e,mul_nonneg hc (show 0 ≤ v by linarith),
      mul_nonneg ha (show 0 ≤ v-C by linarith)]
  linarith

theorem p4Q2PZ37BLR_select (s t : ℝ) (joint : 1/4/91 ≤ s+t) :
    1/728 ≤ s ∨ 1/728 ≤ t := by
  by_cases e : 1/728 ≤ s
  · exact Or.inl e
  · exact Or.inr (by linarith)

theorem p4Q2PZ37BLR_ratio (s d K : ℝ) (speed : 1/728 ≤ s)
    (hd : 0 < d) (cost : d ≤ K) :
    1/(1059968*K) ≤ s^2/(2*d) := by
  have hk : 0 < K := hd.trans_le cost
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/728) speed 2
  linarith only [cost,mul_le_mul_of_nonneg_right h hk.le]

theorem p4Q2PZ37BLR_stationary {X : Type} [MeasurableSpace X]
    (μ : Measure X) (F : ℝ → X → X) (g : X → ℝ) (h : ℝ → X → ℝ)
    (diff : ∀ t, HasDerivAt (fun s => ∫ x, g (F s x) ∂μ) (∫ x, h t x ∂μ) t)
    (weak : ∀ t, (∫ x, h t x ∂μ) = 0) (t : ℝ) :
    (∫ x, g (F t x) ∂μ) = ∫ x, g (F 0 x) ∂μ := by
  have d (s : ℝ) : HasDerivAt (fun r => ∫ x, g (F r x) ∂μ) 0 s := by
    simpa only [weak] using diff s
  exact is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0

theorem p4Q2PZ37BLR_reflect {X : Type} [MeasurableSpace X] (μ : Measure X)
    (θ : X → X) (M : X → ℝ) (fixed : ∀ x, M (θ x) = M x) :
    0 ≤ ∫ x, M (θ x)*M x ∂μ := by
  apply integral_nonneg
  intro x
  change 0 ≤ M (θ x)*M x
  rw [fixed]
  exact mul_self_nonneg _

theorem p4Q2PZ37BLR_local {ι : Type} [Fintype ι]
    (C : (ι → Fin 4 → ℝ) → ι → Fin 4 → ℝ) (hc : ContDiff ℝ 1 C)
    (x : ι → Fin 4 → ℝ) :
    ∃ γ : ℝ → ι → Fin 4 → ℝ, γ 0 = x ∧ ∃ ε > (0:ℝ),
      ∀ t ∈ Ioo (0-ε) (0+ε), HasDerivAt γ
        (fun i k => C (γ t) i k -
          (∑ j : Fin 4, C (γ t) i j * γ t i j)*γ t i k) t := by
  let F := fun y : ι → Fin 4 → ℝ => fun i k =>
    C y i k - (∑ j : Fin 4, C y i j*y i j)*y i k
  have h : ContDiff ℝ 1 F := by
    unfold F
    fun_prop
  exact ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
    (h.contDiffAt (x := x)) 0

theorem p4Q2PZ37BLR_tangent (c y : Fin 4 → ℝ) (unit : ∑ i, y i^2 = 1) :
    (∑ i, y i*(c i-(∑ j, c j*y j)*y i)) = 0 := by
  have e (i : Fin 4) : y i*(c i-(∑ j, c j*y j)*y i) =
      c i*y i-(∑ j, c j*y j)*y i^2 := by ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,unit,mul_one,sub_self]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_resolvent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_trial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_telescope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_size
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_construct
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_angles
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_fourth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_minor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_score
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_speed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_select
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_stationary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLR_tangent
