import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonMatchedProbeV1_PZ37BLJ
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

theorem p4Q2PZ37BLK_config (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (v r w : Obs) (hw : ∀ x, 0 < w x)
    (inv : ∀ x, w x*(1+(r x)^2) = 1)
    (small : (∫ x, 1+(r x)^2 ∂μ) ≤ 2) :
    (∫ x, v x ∂μ)^2 ≤ 2*(∫ x, w x*(v x)^2 ∂μ) := by
  let s := ∫ x, v x ∂μ
  have i := p4Q2PZ37BHD_int μ (fun x => 2*s*v x) (by fun_prop)
  have j := p4Q2PZ37BHD_int μ (fun x => 2*(w x*(v x)^2)) (by fun_prop)
  have k := p4Q2PZ37BHD_int μ (fun x => s^2/2*(1+(r x)^2)) (by fun_prop)
  have h := integral_mono i (j.add k) (fun x => by
    change 2*s*v x ≤ 2*(w x*(v x)^2)+s^2/2*(1+(r x)^2)
    rw [← mul_assoc (2:ℝ) (w x)]
    exact p4Q2PZ37BLJ_young s (v x) (r x) (w x) (hw x) (inv x))
  change (∫ x, 2*s*v x ∂μ) ≤ ∫ x, 2*(w x*(v x)^2)+s^2/2*(1+(r x)^2) ∂μ at h
  rw [integral_add j k,integral_const_mul,integral_const_mul,integral_const_mul] at h
  unfold s at h
  linarith only [h,mul_le_mul_of_nonneg_left small (sq_nonneg (∫ x, v x ∂μ))]

theorem p4Q2PZ37BLK_sparse {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (T : ι → H) (B : ι → Finset ι) (b σ c : ℝ)
    (size : ∀ i, ((B i).card : ℝ) ≤ b)
    (orth : ∀ i j, j ∉ B i → ⟪T i,T j⟫_ℝ = 0)
    (cap : ∀ i, ‖T i‖ ≤ σ)
    (cross : ι → ℝ) (rows : ∀ i, cross i ≤ c) :
    ‖∑ i, T i‖^2 + ∑ i, cross i ≤ (Fintype.card ι : ℝ)*(b*σ^2+c) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rows i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [mul_add]
  exact add_le_add (p4Q2PZ37BLH_blocks T B b σ size orth cap) h

theorem p4Q2PZ37BLK_chain (M Y : ℝ → ℝ) (t a b τ : ℝ)
    (ht : 0 < τ) (hm : HasDerivAt M a t) (hy : HasDerivAt Y b t) :
    HasDerivAt (fun s => τ * Real.arctan ((M s-Y s)/τ))
      ((1/(1+((M t-Y t)/τ)^2))*(a-b)) t := by
  have d := (hm.sub hy).div_const τ
  have e := ((Real.hasDerivAt_arctan ((M t-Y t)/τ)).comp t d).const_mul τ
  convert e using 1
  simp only [one_div]
  field_simp

theorem p4Q2PZ37BLK_invariant {R : Type} [AddCommGroup R] [Module ℝ R]
    {ι : Type} [Fintype ι] (X : ι → R →ₗ[ℝ] R) (c : ι → ℝ) (H : R)
    (I : R →ₗ[ℝ] ℝ) (pres : ∀ i, X i H = 0)
    (inv : ∀ i f, I (X i f) = 0) :
    (∑ i, c i • X i) H = 0 ∧ ∀ f, I ((∑ i, c i • X i) f) = 0 := by
  constructor
  · simp only [LinearMap.sum_apply,LinearMap.smul_apply,pres,smul_zero,Finset.sum_const_zero]
  · intro f
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,inv,
      smul_zero,Finset.sum_const_zero]

theorem p4Q2PZ37BLK_trace {ι Ω : Type} [Fintype ι] [Fintype Ω]
    (e : ι → Ω → ℝ) (z : ι → ι → ℝ)
    (unit : ∀ i w, (e i w)^2 = 1)
    (sep : ∀ i j, i ≠ j → ∃ τ : Equiv.Perm Ω,
      ∀ w, e i (τ w)*e j (τ w) = -(e i w*e j w)) :
    (∑ w, ∑ i, ∑ j, e i w*e j w*z i j) =
      (Fintype.card Ω : ℝ)*∑ i, z i i := by
  classical
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_eq_single i]
  · simp only [← pow_two,unit,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · intro j _ hj
    obtain ⟨τ,h⟩ := sep i j (Ne.symm hj)
    rw [← Finset.sum_mul,p4Q2PZ37BLG_orthogonal _ _ τ h,zero_mul]
  · simp

theorem p4Q2PZ37BLK_frobenius {ι Ω : Type} [Fintype ι] [Fintype Ω]
    (e : ι → Ω → ℝ) (z : ι → ι → ℝ)
    (unit : ∀ i w, (e i w)^2 = 1)
    (sep : ∀ i j, i ≠ j → ∃ τ : Equiv.Perm Ω,
      ∀ w, e i (τ w)*e j (τ w) = -(e i w*e j w)) :
    (∑ a, ∑ b, (∑ i, e i a*(∑ j, e j b*z i j))^2) =
      (Fintype.card Ω : ℝ)^2*(∑ i, ∑ j, (z i j)^2) := by
  rw [Finset.sum_comm]
  have row (b : Ω) := p4Q2PZ37BLG_parseval e (fun i => ∑ j, e j b*z i j) unit sep
  simp_rw [row]
  rw [← Finset.mul_sum,Finset.sum_comm]
  have col (i : ι) := p4Q2PZ37BLG_parseval e (z i) unit sep
  simp_rw [col]
  rw [← Finset.mul_sum,pow_two,mul_assoc]

theorem p4Q2PZ37BLK_pinching (T F G H a b : ℝ)
    (old : a = T^2+2*(F-G)) (new : b = T^2+2*(F-H)) :
    b ≤ a ↔ G ≤ H := by
  constructor <;> intro h <;> linarith

theorem p4Q2PZ37BLK_pair (a b c : ℝ) :
    (a+b+c)+(a+b-c) = 2*(a+b) ∧
    (2*(a+b))^2+(2*(a-b))^2 = 4*((a+b)^2+(a-b)^2) ∧
    (4*((a+b)^2+(a-b)^2) ≤ 4*((a+b)^2+c^2) ↔ (a-b)^2 ≤ c^2) := by
  refine ⟨by ring, by ring, ?_⟩
  constructor <;> intro h <;> linarith

theorem p4Q2PZ37BLK_ratio (S D U V m : ℝ) (hd : 0 < D) (hv : 0 < V)
    (speed : U^2=m*S^2) (cost : m*D ≤ V) :
    U^2/(2*V) ≤ S^2/(2*D) := by
  apply (div_le_div_iff₀ (by positivity : 0 < 2*V) (by positivity : 0 < 2*D)).mpr
  rw [speed]
  linarith only [mul_le_mul_of_nonneg_left cost (sq_nonneg S)]

theorem p4Q2PZ37BLK_reflect (x y z : ℝ)
    (positive : ∀ a b : ℝ, 0 ≤ a^2*x+2*a*b*y+b^2*z) :
    2*y ≤ x+z := by
  linarith only [positive 1 (-1)]

theorem p4Q2PZ37BLK_slope (c : ℕ → ℝ) (N : ℕ) (δ : ℝ)
    (start : c 0 - δ ≤ c 1)
    (convex : ∀ k, k+2 ≤ N → 2*c (k+1) ≤ c k + c (k+2))
    (j : ℕ) (hj : j ≤ N) : c 0 - (j:ℝ)*δ ≤ c j := by
  have step (k : ℕ) (hk : k+1 ≤ N) : c k - δ ≤ c (k+1) := by
    induction k with
    | zero => exact start
    | succ k ih =>
      have e := ih (by omega)
      have f := convex k hk
      change c (k+1) - δ ≤ c (k+2)
      linarith only [e,f]
  induction j with
  | zero => simp
  | succ j ih =>
    have a := ih (by omega)
    have b := step j hj
    rw [Nat.cast_succ]
    linarith only [a,b]

theorem p4Q2PZ37BLK_project {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b x y : H) (hx : ⟪a-x,y⟫_ℝ = 0) (hy : ⟪x,b-y⟫_ℝ = 0) :
    ⟪a-x,b-y⟫_ℝ = ⟪a,b⟫_ℝ - ⟪x,y⟫_ℝ := by
  rw [inner_sub_right] at hy
  rw [inner_sub_right,hx,inner_sub_left]
  linarith

theorem p4Q2PZ37BLK_replica {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b u v : H) (same : ⟪u,v⟫_ℝ = ⟪a,b⟫_ℝ)
    (left : ⟪a,v⟫_ℝ = 0) (right : ⟪u,b⟫_ℝ = 0) :
    ⟪a-u,b-v⟫_ℝ = 2*⟪a,b⟫_ℝ := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,same,left,right]
  ring

theorem p4Q2PZ37BLK_leak {ι : Type} [Fintype ι] (A B R : ι → ℝ)
    (g l : ℝ) (scale : ∀ j, g ≤ A j)
    (leak : ∑ j, B j ≤ l) (rep : ∀ j, R j = 2*(A j-B j)) :
    2*((Fintype.card ι : ℝ)*g-l) ≤ ∑ j, R j := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => scale j)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  simp_rw [rep]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  linarith

theorem p4Q2PZ37BLK_offdiag {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → ℝ) (g k : ℝ) (rows : ∀ i, g ≤ ∑ j, R i j)
    (diag : ∀ i, R i i ≤ k) (i : ι) :
    g-k ≤ ∑ j ∈ Finset.univ.erase i, R i j := by
  have e := Finset.sum_erase_add (Finset.univ : Finset ι) (R i) (Finset.mem_univ i)
  linarith only [e,rows i,diag i]

theorem p4Q2PZ37BLK_bulk {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (R : ι → H) (g L u : ℝ)
    (row : ∀ i, 2*g ≤ ∑ j, ⟪R i,R j⟫_ℝ)
    (identify : ‖∑ i, R i‖^2 = 2*L^2*u^2) :
    (Fintype.card ι : ℝ)*g ≤ L^2*u^2 := by
  linarith only [p4Q2PZ37BLJ_gram R (2*g) row,identify]

theorem p4Q2PZ37BLK_cost (S D n a b : ℝ) (hd : 0 < D) (hn : 0 < n)
    (hb : 0 < b) (speed : n*a ≤ S^2)
    (bound : D^2 ≤ n^2*b^2) :
    a/(2*b) ≤ S^2/(2*D) := by
  apply p4Q2PZ37BLJ_gain S D n a b hd hn hb speed
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ n*b)
  rw [mul_pow]
  exact bound

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_config
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_sparse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_invariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_trace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_frobenius
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_pinching
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_slope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_replica
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_leak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_offdiag
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_bulk
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLK_cost
