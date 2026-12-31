import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonMovingProbeV1_PZ37BLI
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

theorem p4Q2PZ37BLJ_ward {R : Type} [CommRing R] [Algebra ℝ R]
    (I : R →ₗ[ℝ] ℝ) (P : R →ₗ[ℝ] R) (H G F : R)
    (law : LawA[P]) (ibp : IBPA[I,P,H]) (fixed : P F = 0) :
    I (P H * (F * G)) = I (F * P G) := by
  rw [← ibp,law,fixed,zero_mul,zero_add]

theorem p4Q2PZ37BLJ_miss {R : Type} [CommRing R] [Algebra ℝ R]
    (I : R →ₗ[ℝ] ℝ) (P Q : R →ₗ[ℝ] R) (H F : R)
    (law : LawA[P]) (ibp : IBPA[I,P,H]) (fixed : P F = 0)
    (apart : P (Q H) = 0) :
    I (P H * (F * Q H)) = 0 := by
  rw [p4Q2PZ37BLJ_ward I P H (Q H) F law ibp fixed,apart,mul_zero,map_zero]

theorem p4Q2PZ37BLJ_filter {ι : Type} [Fintype ι] (s : Finset ι)
    (c q : ι → ℝ) (miss : ∀ i, i ∉ s → q i = 0) :
    (∑ i, c i * q i)^2 ≤ (∑ i ∈ s, (c i)^2)*(∑ i ∈ s, (q i)^2) := by
  have e : (∑ i ∈ s, c i*q i) = ∑ i, c i*q i := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ h
    rw [miss i h,mul_zero]
  rw [← e]
  exact Finset.sum_mul_sq_le_sq_mul_sq s c q

theorem p4Q2PZ37BLJ_trace {R : Type} [AddCommGroup R] [Module ℝ R]
    {ι : Type} [Fintype ι] (X K : ι → R →ₗ[ℝ] R) (M : R)
    (passive : ∀ i, K i M = 0) :
    (∑ i, (X i+K i) ((X i+K i) M)) =
      (∑ i, X i (X i M)) + ∑ i, K i (X i M) := by
  simp only [LinearMap.add_apply,passive,add_zero,Finset.sum_add_distrib]

theorem p4Q2PZ37BLJ_cross {R : Type} [AddCommGroup R] [Module ℝ R]
    (X Y K L : R →ₗ[ℝ] R) (M : R) (hk : K M = 0) (hl : L M = 0)
    (cancel : K (Y M) = -L (X M)) :
    (X+K) ((Y+L) M) + (Y+L) ((X+K) M) = X (Y M) + Y (X M) := by
  rw [p4Q2PZ37BLI_passive X Y K L M hk hl,cancel,neg_add_cancel,add_zero]

theorem p4Q2PZ37BLJ_parts {R : Type} [CommRing R] [Algebra ℝ R]
    (I : R →ₗ[ℝ] ℝ) (X : R →ₗ[ℝ] R) (M Y F W : R)
    (law : LawA[X]) (inv : ∀ g, I (X g) = 0)
    (chain : X F = W*(X M-X Y)) :
    I (W*(X M)^2) = I (W*(X Y*X M)) - I (F*X (X M)) := by
  have h := inv (F*X M)
  rw [law,chain,show W*(X M-X Y)*X M = W*(X M)^2-W*(X Y*X M) by ring,
    map_add,map_sub] at h
  linarith only [h]

theorem p4Q2PZ37BLJ_young (s v r w : ℝ) (hw : 0 < w)
    (inv : w*(1+r^2) = 1) :
    2*s*v ≤ 2*w*v^2 + s^2/2*(1+r^2) := by
  apply le_of_mul_le_mul_left _ hw
  linarith only [sq_nonneg (2*w*v-s),congrArg (fun x : ℝ => s^2*x) inv]

theorem p4Q2PZ37BLJ_weight {Ω : Type} (I : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (mono : ∀ f g, (∀ x, f x ≤ g x) → I f ≤ I g)
    (v r w : Ω → ℝ) (hw : ∀ x, 0 < w x)
    (inv : ∀ x, w x*(1+(r x)^2) = 1)
    (small : I (fun x => 1+(r x)^2) ≤ 2) :
    (I v)^2 ≤ 2*I (fun x => w x*(v x)^2) := by
  let u : Ω → ℝ := fun x => w x*(v x)^2
  let z : Ω → ℝ := fun x => 1+(r x)^2
  have step (x : Ω) : ((2*I v) • v) x ≤ ((2:ℝ) • u + ((I v)^2/2) • z) x := by
    change 2*I v*v x ≤ 2*(w x*(v x)^2)+(I v)^2/2*(1+(r x)^2)
    rw [← mul_assoc (2:ℝ) (w x)]
    exact p4Q2PZ37BLJ_young (I v) (v x) (r x) (w x) (hw x) (inv x)
  have h := mono _ _ step
  simp only [map_add,map_smul,smul_eq_mul] at h
  change I z ≤ 2 at small
  change (I v)^2 ≤ 2*I u
  linarith only [h,mul_le_mul_of_nonneg_left small (sq_nonneg (I v))]

theorem p4Q2PZ37BLJ_floor (S D τ b c : ℝ) (hd : 0 < D)
    (weighted : S^2 ≤ 2*b) (test : b ≤ c+2*τ*D) (weak : 4*c ≤ S^2) :
    S^2/(2*D) ≤ 4*τ := by
  apply (div_le_iff₀ (by positivity : 0 < 2*D)).mpr
  linarith only [weighted,test,weak]

theorem p4Q2PZ37BLJ_match (S D τ b c k R : ℝ) (hd : 0 < D)
    (weighted : S^2 ≤ 2*b) (test : b ≤ c+2*τ*D)
    (budget : c^2 ≤ k*S^2*R) (escape : 4*τ < S^2/(2*D)) :
    S^2 < 16*k*R := by
  have h : S^2 < 4*c := lt_of_not_ge fun e =>
    (not_lt_of_ge (p4Q2PZ37BLJ_floor S D τ b c hd weighted test e)) escape
  have p := mul_pos (sub_pos.mpr h) (show 0 < 4*c+S^2 by linarith [sq_nonneg S])
  by_contra! bad
  linarith only [p,budget,mul_le_mul_of_nonneg_right bad (sq_nonneg S)]

theorem p4Q2PZ37BLJ_dual {H Ω ι : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype ι]
    (I : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (mono : ∀ f g, (∀ a, f a ≤ g a) → I f ≤ I g)
    (Z U : Ω → H) (L : Ω → ι → H) (x y : ι → ℝ)
    (cap : ∀ a, ‖U a‖ ≤ 1)
    (hit : ∀ a, ⟪U a,Z a+∑ j, x j • L a j⟫_ℝ = ‖Z a+∑ j, x j • L a j‖)
    (face : 0 ≤ I (fun a => ∑ j, (y j-x j)*⟪U a,L a j⟫_ℝ)) :
    I (fun a => ‖Z a+∑ j, x j • L a j‖) ≤ I (fun a => ‖Z a+∑ j, y j • L a j‖) := by
  have h := mono ((fun a => ‖Z a+∑ j, x j • L a j‖) +
    (fun a => ∑ j, (y j-x j)*⟪U a,L a j⟫_ℝ))
    (fun a => ‖Z a+∑ j, y j • L a j‖)
    (fun a => p4Q2PZ37BLI_dual (Z a) (U a) (L a) x y (cap a) (hit a))
  rw [map_add] at h
  exact (le_add_of_nonneg_right face).trans h

theorem p4Q2PZ37BLJ_gram {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (R : ι → H) (g : ℝ)
    (row : ∀ i, g ≤ ∑ j, ⟪R i,R j⟫_ℝ) :
    (Fintype.card ι : ℝ)*g ≤ ‖∑ i, R i‖^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum]
  exact h

theorem p4Q2PZ37BLJ_replica {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M M' Y : H) (same : ‖M-Y‖ = ‖M'-Y‖)
    (ind : ⟪M-Y,M'-Y⟫_ℝ = 0) :
    ‖M-M'‖^2 = 2*‖M-Y‖^2 := by
  rw [show M-M' = (M-Y)-(M'-Y) by abel,norm_sub_sq_real,ind,← same]
  ring

theorem p4Q2PZ37BLJ_witness {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M Y U : H) (g : ℝ) (cap : ‖U‖ ≤ 1) (off : ⟪Y,U⟫_ℝ = 0)
    (hit : g ≤ ⟪M,U⟫_ℝ) : g ≤ ‖M-Y‖ := by
  have h := (le_abs_self _).trans ((abs_real_inner_le_norm (M-Y) U).trans
    (mul_le_of_le_one_right (norm_nonneg _) cap))
  rw [inner_sub_left,off,sub_zero] at h
  exact hit.trans h

theorem p4Q2PZ37BLJ_gain (S D n a b : ℝ) (hd : 0 < D) (hn : 0 < n)
    (hb : 0 < b) (speed : n*a ≤ S^2) (cost : D ≤ n*b) :
    a/(2*b) ≤ S^2/(2*D) := by
  apply (div_le_div_iff₀ (by positivity : 0 < 2*b) (by positivity : 0 < 2*D)).mpr
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_right speed hd.le,
    mul_le_mul_of_nonneg_left cost (sq_nonneg S)]

theorem p4Q2PZ37BLJ_bridge {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A B : Ω → ℝ) (S D d n a b : ℝ) (hs : 0 < S) (hd : 0 < D)
    (hb : ∀ w, 0 ≤ B w) (flat : ∀ w, B w = 0 → A w = 0)
    (speed : (Fintype.card Ω : ℝ)*S ≤ Real.sqrt 2*∑ w, A w)
    (cost : (∑ w, B w) ≤ (Fintype.card Ω : ℝ)*D)
    (hn : 0 < n) (hp : 0 < b) (lower : n*a ≤ S^2) (upper : D ≤ n*b)
    (margin : 200*d*b ≤ a) :
    ∃ w, 0 < B w ∧ 100*d*B w ≤ (A w)^2 := by
  have h := p4Q2PZ37BLJ_gain S D n a b hd hn hp lower upper
  have e : 100*d ≤ a/(2*b) := (le_div_iff₀ (by positivity : 0 < 2*b)).mpr
    (by linarith only [margin])
  exact p4Q2PZ37BLI_bridge A B S D d hs hd hb flat speed cost
    (by linarith only [(le_div_iff₀ (by positivity : 0 < 2*D)).mp (e.trans h)])

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_ward
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_miss
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_filter
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_parts
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_young
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_match
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_replica
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_witness
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLJ_bridge
