import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonWalshBlockV1_PZ37BLK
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

theorem p4Q2PZ37BLL_mirror {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B Q : H) (left : ⟪A-Q,Q⟫_ℝ = 0) (right : ⟪Q,B-Q⟫_ℝ = 0)
    (split : ⟪A-Q,B-Q⟫_ℝ = 0) :
    ⟪A,B⟫_ℝ = ‖Q‖^2 := by
  have h := p4Q2PZ37BLK_project A B Q Q left right
  rw [split,real_inner_self_eq_norm_sq] at h
  linarith

theorem p4Q2PZ37BLL_tower {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P Q : H) (nested : ⟪P-Q,Q⟫_ℝ = 0) :
    ‖P‖^2 = ‖Q‖^2 + ‖P-Q‖^2 := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at nested
  rw [norm_sub_sq_real]
  linarith

theorem p4Q2PZ37BLL_endpoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B P Q : H) (g b : ℝ)
    (left : ⟪A-Q,Q⟫_ℝ = 0) (right : ⟪Q,B-Q⟫_ℝ = 0)
    (split : ⟪A-Q,B-Q⟫_ℝ = 0) (nested : ⟪P-Q,Q⟫_ℝ = 0)
    (lower : g ≤ ⟪A,B⟫_ℝ) (cap : ‖P‖^2 ≤ b^2) :
    g-b^2 ≤ -‖P-Q‖^2 := by
  linarith only [p4Q2PZ37BLL_mirror A B Q left right split,
    p4Q2PZ37BLL_tower P Q nested,lower,cap]

theorem p4Q2PZ37BLL_kernel {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B P R Q U : H) (x : ⟪A-P,R⟫_ℝ = 0) (y : ⟪P,B-R⟫_ℝ = 0)
    (u : ⟪P-Q,U⟫_ℝ = 0) (v : ⟪Q,R-U⟫_ℝ = 0) :
    ⟪A-P,B-R⟫_ℝ = (⟪A,B⟫_ℝ-⟪Q,U⟫_ℝ)-⟪P-Q,R-U⟫_ℝ := by
  rw [p4Q2PZ37BLK_project A B P R x y,p4Q2PZ37BLK_project P R Q U u v]
  ring

theorem p4Q2PZ37BLL_sum {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (A B : ι → H) (K : ι → ι → ℝ)
    (entry : ∀ i j, K i j = ⟪A i,A j⟫_ℝ + ⟪B i,B j⟫_ℝ) :
    (∑ i, ∑ j, K i j) = ‖∑ i, A i‖^2 + ‖∑ i, B i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  rw [sum_inner,sum_inner]
  simp only [entry,inner_sum,Finset.sum_add_distrib]

theorem p4Q2PZ37BLL_window {ι : Type} [Fintype ι]
    (K : ι → ι → ℝ) (s : Finset ι) (g : ℝ)
    (pos : ∀ i j, 0 ≤ K i j)
    (lower : ∀ i ∈ s, ∀ j ∈ s, g ≤ K i j) :
    (s.card : ℝ)^2*g ≤ ∑ i, ∑ j, K i j := by
  have row (i : ι) (hi : i ∈ s) : (s.card : ℝ)*g ≤ ∑ j, K i j := by
    have a := Finset.sum_le_sum (s := s) (fun j hj => lower i hi j hj)
    rw [Finset.sum_const,nsmul_eq_mul] at a
    exact a.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun j _ _ => pos i j))
  have b := Finset.sum_le_sum (s := s) row
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,← pow_two] at b
  exact b.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun i _ _ => Finset.sum_nonneg (fun j _ => pos i j)))

theorem p4Q2PZ37BLL_bulk (k loss boundary u L d : ℝ)
    (hl : 0 < L) (energy : k = loss + boundary + L^2*u^2)
    (margin : loss + boundary + L^2*d ≤ k) :
    d ≤ u^2 := by
  apply le_of_mul_le_mul_left _ (pow_pos hl 2)
  linarith

theorem p4Q2PZ37BLL_select {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v y : H) (s : ℝ) (speed : s^2 ≤ 2*‖v‖^2)
    (err : 2*‖v-y‖ < ‖v‖) :
    s^2 < 4*⟪v,y⟫_ℝ := by
  have e := (le_abs_self _).trans (abs_real_inner_le_norm v (v-y))
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at e
  have p : 0 < ‖v‖ := by linarith [norm_nonneg (v-y)]
  linarith only [speed,e,mul_lt_mul_of_pos_left err p]

theorem p4Q2PZ37BLL_amplify (t p a r b : ℝ) (hp : 0 < p)
    (tail : r ≤ p*a) (base : t^2*p*a ≤ b)
    (gain : 4 < t^2) (ha : 0 < a) :
    4*r < b := by
  linarith only [tail,base,mul_lt_mul_of_pos_right gain (mul_pos hp ha)]

theorem p4Q2PZ37BLL_force (S D τ b c r : ℝ)
    (hs : 0 < S) (hd : 0 < D)
    (speed : S^2 ≤ 2*b) (test : b ≤ c+2*τ*D)
    (cs : c^2 ≤ b*r) (jump : 4*τ < S^2/(2*D)) :
    S^2 < 8*r := by
  have hb : 0 < b := by linarith [pow_pos hs 2]
  have p : b < 2*c := by
    linarith only [test,speed,(lt_div_iff₀ (by positivity : 0 < 2*D)).mp jump]
  have a := mul_pos (sub_pos.mpr p) (show 0 < 2*c+b by linarith)
  by_contra! bad
  linarith only [a,cs,mul_le_mul_of_nonneg_left speed hb.le,
    mul_le_mul_of_nonneg_left bad hb.le]

theorem p4Q2PZ37BLL_affine {R : Type} [AddCommGroup R] [Module ℝ R]
    (X K : R →ₗ[ℝ] R) (M : R) (h : K M = 0) (t : ℝ) :
    (X+t • K) M = X M ∧
    (X+t • K) ((X+t • K) M) = X (X M) + t • K (X M) := by
  constructor <;> simp only [LinearMap.add_apply,LinearMap.smul_apply,h,smul_zero,add_zero]

theorem p4Q2PZ37BLL_pair {R : Type} [AddCommGroup R] [Module ℝ R]
    (X Y K L : R →ₗ[ℝ] R) (M : R) (hk : K M = 0) (hl : L M = 0)
    (t : ℝ) :
    (X+t • K) ((Y+t • L) M) + (Y+t • L) ((X+t • K) M) =
      X (Y M)+Y (X M)+t • (K (Y M)+L (X M)) := by
  rw [p4Q2PZ37BLI_passive X Y (t • K) (t • L) M
    (by rw [LinearMap.smul_apply,hk,smul_zero])
    (by rw [LinearMap.smul_apply,hl,smul_zero])]
  rw [LinearMap.smul_apply,LinearMap.smul_apply,smul_add]

theorem p4Q2PZ37BLL_drop {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z L : H) (h : ⟪Z,L⟫_ℝ = 0) (t : ℝ) :
    ‖Z+t • L‖^2 = ‖Z‖^2 + t^2*‖L‖^2 := by
  rw [norm_add_sq_real,inner_smul_right,h,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem p4Q2PZ37BLL_joint {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (Z L : H) (C B : G) (h : ⟪Z,L⟫_ℝ = 0) (k : ⟪C,B⟫_ℝ = 0)
    (hl : L ≠ 0) (hb : B ≠ 0) (s t : ℝ) (cut : s^2 < t^2) :
    ‖Z+s • L‖^2 < ‖Z+t • L‖^2 ∧ ‖C+s • B‖^2 < ‖C+t • B‖^2 := by
  rw [p4Q2PZ37BLL_drop Z L h,p4Q2PZ37BLL_drop Z L h,
    p4Q2PZ37BLL_drop C B k,p4Q2PZ37BLL_drop C B k]
  constructor
  · linarith only [mul_lt_mul_of_pos_right cut (pow_pos (norm_pos_iff.mpr hl) 2)]
  · linarith only [mul_lt_mul_of_pos_right cut (pow_pos (norm_pos_iff.mpr hb) 2)]

theorem p4Q2PZ37BLL_convex {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Z L : H) (t a : ℝ) (ha : 0 ≤ a) (hu : a ≤ 1) :
    ‖Z+(a*t) • L‖ ≤ (1-a)*‖Z‖ + a*‖Z+t • L‖ := by
  have e : Z+(a*t) • L = (1-a) • Z+a • (Z+t • L) := by
    rw [sub_smul,one_smul,smul_add,smul_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg (sub_nonneg.mpr hu)]

theorem p4Q2PZ37BLL_guard (S D τ b c y : ℝ)
    (hs : 0 < S) (hd : 0 < D) (speed : S^2 ≤ 2*b)
    (test : b ≤ c+2*τ*D) (cs : c^2 ≤ b*y)
    (slow : 8*y ≤ S^2) : S^2/(2*D) ≤ 4*τ := by
  exact le_of_not_gt fun jump =>
    (not_lt_of_ge slow) (p4Q2PZ37BLL_force S D τ b c y hs hd speed test cs jump)

theorem p4Q2PZ37BLL_bridge {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A B : Ω → ℝ) (S D d n a b : ℝ) (hs : 0 < S) (hd : 0 < D)
    (hb : ∀ w, 0 ≤ B w) (flat : ∀ w, B w = 0 → A w = 0)
    (speed : (Fintype.card Ω : ℝ)*S ≤ Real.sqrt 2*∑ w, A w)
    (cost : (∑ w, B w) ≤ (Fintype.card Ω : ℝ)*D)
    (hn : 0 < n) (hp : 0 < b) (lower : n*a ≤ S^2) (upper : D^2 ≤ n^2*b^2)
    (margin : 200*d*b ≤ a) :
    ∃ w, 0 < B w ∧ 100*d*B w ≤ (A w)^2 := by
  have h := p4Q2PZ37BLK_cost S D n a b hd hn hp lower upper
  have e : 100*d ≤ a/(2*b) := (le_div_iff₀ (by positivity : 0 < 2*b)).mpr
    (by linarith only [margin])
  exact p4Q2PZ37BLI_bridge A B S D d hs hd hb flat speed cost
    (by linarith only [(le_div_iff₀ (by positivity : 0 < 2*D)).mp (e.trans h)])

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_mirror
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_tower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_endpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_bulk
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_select
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_amplify
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_force
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_affine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_drop
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_convex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_guard
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLL_bridge
