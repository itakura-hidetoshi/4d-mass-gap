import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonBlockVarianceV1_PZ37BLM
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

theorem p4Q2PZ37BLN_difference (x : ℝ) (u : ℕ → ℝ)
    (base : u 0 = 1) (first : u 1 = 2*x)
    (step : ∀ m, u (m+2) = 2*x*u (m+1)-u m) (i j : ℕ) :
    u (i+1)*u (j+1)-u i*u j = u (i+j+2) := by
  induction i generalizing j with
  | zero =>
    rw [base,first,one_mul,Nat.zero_add,step]
  | succ i ih =>
    have h := ih (j+1)
    rw [show i.succ+j+2 = i+(j+1)+2 by omega,← h,step i,step j]
    change (2*x*u (i+1)-u i)*u (j+1) - u (i+1)*u j =
      u (i+1)*(2*x*u (j+1)-u j)-u i*u (j+1)
    ring

theorem p4Q2PZ37BLN_fusion (x : ℝ) (u : ℕ → ℝ)
    (base : u 0 = 1) (first : u 1 = 2*x)
    (step : ∀ m, u (m+2) = 2*x*u (m+1)-u m) (i d : ℕ) :
    u i*u (d+i) = ∑ j ∈ Finset.range (i+1), u (d+2*j) := by
  induction i with
  | zero => simp [base]
  | succ i ih =>
    rw [Finset.sum_range_succ,← ih]
    have h := p4Q2PZ37BLN_difference x u base first step i (d+i)
    rw [show i+(d+i)+2 = d+2*i.succ by omega] at h
    rw [show d+i.succ = d+i+1 by omega]
    linarith only [h]

theorem p4Q2PZ37BLN_center (x : ℝ) (u v : ℕ → ℝ)
    (a : v 0 = u 0) (b : v 1 = -u 1)
    (p : ∀ m, u (m+2) = 2*x*u (m+1)-u m)
    (q : ∀ m, v (m+2) = -2*x*v (m+1)-v m) (n : ℕ) :
    v n = (-1:ℝ)^n*u n := by
  have h (k : ℕ) : v k = (-1:ℝ)^k*u k ∧ v (k+1) = (-1:ℝ)^(k+1)*u (k+1) := by
    induction k with
    | zero => simp [a,b]
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      change v (k+2) = (-1:ℝ)^(k+2)*u (k+2)
      rw [q,p,ih.2,ih.1,pow_succ,pow_succ]
      ring
  exact (h n).1

theorem p4Q2PZ37BLN_adjoint (x : ℝ) :
    1-(4*x^2-1)/3 = (8/3)*(1-x)-(4/3)*(1-x)^2 := by
  ring

theorem p4Q2PZ37BLN_ratio (β t a b : ℝ)
    (hp : 0 ≤ β) (ht : 0 ≤ t) (cap : t ≤ 6*β)
    (ha : a ≤ 1) (var : 0 ≤ 1-2*a+b) (ibp : 3*a ≤ t*(1-b)) :
    a ≤ 4*β/(4*β+1) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*β+1)).mpr
  linarith only [ibp,mul_nonneg ht var,
    mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr ha)]

theorem p4Q2PZ37BLN_modes (a : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (base : a 0 = 1) (step : ∀ n, |a (n+1)| ≤ r*|a n|) (n : ℕ) :
    |a n| ≤ r^n := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    rw [pow_succ,mul_comm]
    exact (step n).trans (mul_le_mul_of_nonneg_left ih hr)

theorem p4Q2PZ37BLN_links {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (r : ℝ) (hr : 0 ≤ r) (n : ℕ) (cap : ∀ i ∈ s, |a i| ≤ r^n) :
    |∏ i ∈ s, a i| ≤ (r^s.card)^n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,abs_mul,Finset.card_insert_of_notMem hi,pow_succ,mul_pow,mul_comm ((r^s.card)^n)]
    exact mul_le_mul (cap i (Finset.mem_insert_self i s))
      (ih (fun j h => cap j (Finset.mem_insert_of_mem h))) (abs_nonneg _) (pow_nonneg hr n)

theorem p4Q2PZ37BLN_dimension (n : ℕ) : ((n:ℝ)+1)^2 ≤ (4:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ (4:ℝ) n]
    have a : 0 ≤ (n:ℝ) := by positivity
    linarith only [ih,a,sq_nonneg (n:ℝ)]

theorem p4Q2PZ37BLN_series (x : ℝ) (hx : 0 ≤ x) (small : 4*x < 1) (m : ℕ) :
    (∑ n ∈ Finset.range m, ((n:ℝ)+2)^2*x^(n+1)) ≤ 4*x/(1-4*x) := by
  have h (n : ℕ) : ((n:ℝ)+2)^2*x^(n+1) ≤ (4*x)^(n+1) := by
    rw [mul_pow]
    have a := p4Q2PZ37BLN_dimension (n+1)
    rw [Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num] at a
    exact mul_le_mul_of_nonneg_right a (pow_nonneg hx _)
  refine (Finset.sum_le_sum (s := Finset.range m) (fun n _ => h n)).trans ?_
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  have e (k : ℕ) : (∑ n ∈ Finset.range k, (4*x)^(n+1))*(1-4*x) =
      4*x-(4*x)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,add_mul,ih,pow_succ (4*x) (k+1)]
      ring
  rw [e]
  exact sub_le_self _ (by positivity)

theorem p4Q2PZ37BLN_density {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f p q : H) (δ : ℝ) (center : ⟪f,q⟫_ℝ = 0)
    (close : ‖p-q‖ ≤ 2*δ) (mass : (1-δ)*‖f‖^2 ≤ 1) (small : δ < 1) :
    ⟪f,p⟫_ℝ^2 ≤ 4*δ^2/(1-δ) := by
  have e := (abs_real_inner_le_norm f (p-q)).trans
    (mul_le_mul_of_nonneg_left close (norm_nonneg _))
  rw [inner_sub_right,center,sub_zero] at e
  have a := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at a
  apply (le_div_iff₀ (sub_pos.mpr small)).mpr
  linarith only [mul_le_mul_of_nonneg_right a (sub_nonneg.mpr small.le),
    mul_le_mul_of_nonneg_left mass (sq_nonneg δ)]

theorem p4Q2PZ37BLN_shared {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b p q : H) (c : ℝ)
    (x : ⟪a-p,q⟫_ℝ = 0) (y : ⟪p,b-q⟫_ℝ = 0)
    (sep : ⟪a-p,b-q⟫_ℝ = 0) (u : ‖p‖^2 ≤ c) (v : ‖q‖^2 ≤ c) :
    |⟪a,b⟫_ℝ| ≤ c := by
  rw [p4Q2PZ37BLM_cut a b p q x y sep]
  exact (abs_real_inner_le_norm p q).trans (by linarith [sq_nonneg (‖p‖-‖q‖)])

theorem p4Q2PZ37BLN_time {ι : Type} [Fintype ι] (C : ι → ι → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (diag : ∀ i, C i i ≤ 1)
    (off : ∀ i j, i ≠ j → |C i j| ≤ c) :
    (∑ i, ∑ j, C i j) ≤ (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)*c+1) := by
  classical
  have h := p4Q2PZ37BLM_band C (fun i => {i}) 1 c 1 (by norm_num)
    (fun i => by simp) (by
      intro i j
      by_cases e : i = j
      · subst j
        linarith [diag i]
      · linarith [(le_abs_self _).trans (off i j e)]) (by
      intro i j hj
      have ne : i ≠ j := by intro e; subst j; simp at hj
      exact (le_abs_self _).trans (off i j ne))
  simpa only [one_mul] using h

theorem p4Q2PZ37BLN_scale (n c v : ℝ) (hn : 0 < n)
    (bound : n^2*v ≤ n*(n*c+1)) : v ≤ 1/n+c := by
  rw [← sub_le_iff_le_add]
  apply (le_div_iff₀ hn).mpr
  apply le_of_mul_le_mul_left _ hn
  linarith only [bound]

theorem p4Q2PZ37BLN_chain {G : Type} [Group G]
    (x y u v : G) : (u*x*v⁻¹)*(v*y*u⁻¹) = u*(x*y)*u⁻¹ := by
  apply Classical.byContradiction
  intro h
  exact h (by simp only [mul_assoc,inv_mul_cancel_left])

theorem p4Q2PZ37BLN_pullback {Ω : Type}
    (I : (Ω → ℝ) →ₗ[ℝ] ℝ) (θ T : Ω → Ω)
    (P : (Ω → ℝ) → Prop) (rp : ∀ g, P g → 0 ≤ I (fun x => g (θ x)*g x))
    (keep : ∀ g, P g → P (g ∘ T)) (comm : ∀ x, T (θ x) = θ (T x))
    (f : Ω → ℝ) (hf : P f) :
    0 ≤ I (fun x => f (θ (T x))*f (T x)) := by
  have h := rp (f ∘ T) (keep f hf)
  simp only [Function.comp_apply,comm] at h
  exact h

theorem p4Q2PZ37BLN_band {ι : Type} [Fintype ι]
    (w x : ι → ℝ) (s : Finset ι) (a b : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (ha : 0 ≤ a) (window : ∀ i ∈ s, a ≤ x i ∧ x i ≤ b) :
    (∑ i ∈ s, w i)*a*(1-b) ≤ (∑ i, w i*x i)-(∑ i, w i*(x i)^2) := by
  rw [← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_mul]
  refine (Finset.sum_le_sum (s := s) (fun i hi => ?_)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => ?_))
  · have e := mul_le_mul_of_nonneg_right (window i hi).1 (sub_nonneg.mpr (hx i).2)
    have f := mul_le_mul_of_nonneg_left (window i hi).2 ha
    linarith only [mul_le_mul_of_nonneg_left e (hw i),mul_le_mul_of_nonneg_left f (hw i)]
  · linarith only [mul_nonneg (mul_nonneg (hw i) (hx i).1) (sub_nonneg.mpr (hx i).2)]

theorem p4Q2PZ37BLN_obstruction (ρ τ n c : ℝ)
    (hn : 0 < n) (hr : 0 ≤ ρ) (jump : ρ ≤ 4*τ)
    (variance : n^2*τ^2 ≤ n*(n*c+1)) :
    ρ^2 ≤ 16*(1/n+c) := by
  linarith only [pow_le_pow_left₀ hr jump 2,p4Q2PZ37BLN_scale n c (τ^2) hn variance]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_difference
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_fusion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_modes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_links
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_dimension
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_shared
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_pullback
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLN_obstruction
