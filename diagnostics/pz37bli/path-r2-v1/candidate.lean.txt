import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonActivePairV1_PZ37BLH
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

theorem p4Q2PZ37BLI_embed (N : ℕ) : Function.Injective (EdgeI N) := by
  intro x y h
  apply Subtype.ext
  have a := congrArg (fun e : IE => e.1 0) h
  have b := congrArg (fun e : IE => e.1 1) h
  have c := congrArg (fun e : IE => e.1 2) h
  have d := congrArg (fun e : IE => e.1 3) h
  have k := congrArg (fun e : IE => e.2.val) h
  change ((x.val.2.1 0).val : ℤ)-N = ((y.val.2.1 0).val : ℤ)-N at a
  change ((x.val.2.1 1).val : ℤ)-N = ((y.val.2.1 1).val : ℤ)-N at b
  change ((x.val.2.1 2).val : ℤ)-N = ((y.val.2.1 2).val : ℤ)-N at c
  change (x.val.2.2.val : ℤ) = (y.val.2.2.val : ℤ) at d
  change x.val.1.val = y.val.1.val at k
  refine Prod.ext (Fin.ext k) (Prod.ext ?_ (Fin.ext (by omega)))
  funext i
  have h0 : x.val.2.1 0 = y.val.2.1 0 := Fin.ext (by omega)
  have h1 : x.val.2.1 1 = y.val.2.1 1 := Fin.ext (by omega)
  have h2 : x.val.2.1 2 = y.val.2.1 2 := Fin.ext (by omega)
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem p4Q2PZ37BLI_layers (n p m : ℕ) (hp : 0 < p) (cap : m ≤ n+n*p+n*p*p)
    (j : ℕ) (hj : j < m) :
    j < n ∨ (n ≤ j ∧ (j-n)/p < j ∧ ((j-n)/p < n ∨
      (n ≤ (j-n)/p ∧ ((j-n)/p-n)/p < n ∧ ((j-n)/p-n)/p < (j-n)/p))) := by
  apply Classical.byContradiction
  intro no
  have hn : n ≤ j := le_of_not_gt (fun h => no (.inl h))
  have hu : (j-n)/p < n+n*p := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.add_mul]
    omega
  have ha : 0 < n := by
    by_contra! h
    have he : n = 0 := by omega
    simp [he] at cap
    omega
  have hd := Nat.div_le_self (j-n) p
  apply no
  refine Or.inr ⟨hn,by omega,?_⟩
  by_cases h : (j-n)/p < n
  · exact .inl h
  · have hk : ((j-n)/p-n)/p < n := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    exact .inr ⟨by omega,hk,by omega⟩

theorem p4Q2PZ37BLI_reach (N n p : ℕ) (hp : 0 < p)
    (e : Fin (Fintype.card (IndexI N)) ≃ IndexI N)
    (cap : Fintype.card (IndexI N) ≤ n+n*p+n*p*p)
    (R : IE → IE → Prop)
    (link : ∀ i j : Fin (Fintype.card (IndexI N)), n ≤ j.val → i.val = (j.val-n)/p →
      R (EdgeI N (e i)) (EdgeI N (e j))) (x : IndexI N) :
    ∃ i : Fin (Fintype.card (IndexI N)), i.val < n ∧ (EdgeI N (e i) = EdgeI N x ∨ R (EdgeI N (e i)) (EdgeI N x) ∨
      ∃ z, R (EdgeI N (e i)) z ∧ R z (EdgeI N x)) := by
  obtain ⟨j,rfl⟩ := e.surjective x
  rcases p4Q2PZ37BLI_layers n p _ hp cap j.val j.isLt with a|⟨hn,b,c⟩
  · exact ⟨j,a,.inl rfl⟩
  let k : Fin (Fintype.card (IndexI N)) := ⟨(j.val-n)/p,b.trans j.isLt⟩
  have edge := link k j hn rfl
  rcases c with c|⟨hk,d,h⟩
  · exact ⟨k,c,.inr (.inl edge)⟩
  · let i : Fin (Fintype.card (IndexI N)) := ⟨((j.val-n)/p-n)/p,h.trans k.isLt⟩
    exact ⟨i,d,.inr (.inr ⟨_,link i k hk rfl,edge⟩)⟩

theorem p4Q2PZ37BLI_upper (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V Z : Obs) (S : Cfg → Cfg) (cs : Continuous S) (mp : MeasurePreserving S μ μ) :
    PairX μ V Z S ≤ AbsX μ Z := by
  have i := p4Q2PZ37BHD_int μ (fun U => |Z (S U)|) (Z.continuous.comp cs).abs
  have h := integral_map_of_stronglyMeasurable (μ := μ) mp.measurable
    Z.continuous.abs.stronglyMeasurable
  rw [mp.map_eq] at h
  change _ ≤ ∫ U, |Z U| ∂μ
  rw [h]
  refine integral_mono (p4Q2PZ37BKX_int μ V Z _ cs) i (fun U => ?_)
  have a := le_abs_self (ArrowX V U*Z (S U))
  rw [abs_mul,(p4Q2PZ37BKX_test V).2.1,one_mul] at a
  exact a

theorem p4Q2PZ37BLI_split (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V M Y : Obs) (S : Cfg → Cfg) (cs : Continuous S) :
    PairX μ V M S - PairX μ V Y S = PairX μ V (M-Y) S := by
  rw [← integral_sub (p4Q2PZ37BKX_int μ V M S cs) (p4Q2PZ37BKX_int μ V Y S cs)]
  exact integral_congr_ae (Eventually.of_forall fun U => by
    simp only [ContinuousMap.sub_apply,mul_sub])

theorem p4Q2PZ37BLI_track (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (M V Z Y W : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (vel : ∀ U s, HasDerivAt (fun r => M (T r U)) (V (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => V (T r U)) (Z (T s U)) s)
    (pred : ∀ U s, HasDerivAt (fun r => Y (T r U)) (W (T s U)) s)
    (t : ℝ) (ht : 0 < t) :
    t*(AbsX μ V - AbsX μ W) ≤ 2*AbsX μ (M-Y) + AbsX μ Z*t^2/2 := by
  have a := p4Q2PZ37BKX_taylor (fun r => PairX μ V M (T r))
    (fun r => PairX μ V V (T r)) (fun r => PairX μ V Z (T r))
    (AbsX μ Z) t ht (p4Q2PZ37BKX_diff μ V M V T ct vel)
    (p4Q2PZ37BKX_diff μ V V Z T ct acc) (fun s => p4Q2PZ37BKX_lower μ V Z _ (ct s) (mp s))
  have h : PairX μ V V (T 0) = AbsX μ V := by
    rw [start]
    exact integral_congr_ae (Eventually.of_forall (fun U => (p4Q2PZ37BKX_test V).2.2 U))
  change t*(PairX μ V V (T 0))-(AbsX μ Z)*t^2/2 ≤
    PairX μ V M (T t)-PairX μ V M (T 0) at a
  rw [h] at a
  have f := p4Q2PZ37BKX_diff μ V Y W T ct pred
  obtain ⟨s,_,e⟩ := exists_hasDerivAt_eq_slope (fun r => PairX μ V Y (T r))
    (fun r => PairX μ V W (T r)) ht
    (fun r _ => (f r).continuousAt.continuousWithinAt) (fun r _ => f r)
  rw [sub_zero] at e
  have g := (eq_div_iff ht.ne').mp e
  change PairX μ V W (T s) * t = PairX μ V Y (T t) - PairX μ V Y (T 0) at g
  have b := mul_le_mul_of_nonneg_right (p4Q2PZ37BLI_upper μ V W _ (ct s) (mp s)) ht.le
  have p := p4Q2PZ37BLI_upper μ V (M-Y) _ (ct t) (mp t)
  have q := p4Q2PZ37BKX_lower μ V (M-Y) _ (ct 0) (mp 0)
  rw [← p4Q2PZ37BLI_split μ V M Y _ (ct t)] at p
  rw [← p4Q2PZ37BLI_split μ V M Y _ (ct 0)] at q
  linarith only [a,g,b,p,q]

theorem p4Q2PZ37BLI_gap (a w h b : ℝ) (hb : 0 < b) (hw : w < a)
    (track : ∀ t : ℝ, 0 < t → t*(a-w) ≤ 2*h+b*t^2/2) :
    (a-w)^2 ≤ 4*b*h := by
  have e := track ((a-w)/b) (div_pos (sub_pos.mpr hw) hb)
  have k := mul_le_mul_of_nonneg_right e hb.le
  field_simp at k
  linarith only [k]

theorem p4Q2PZ37BLI_half (a w h b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (slow : 2*w ≤ a)
    (track : ∀ t : ℝ, 0 < t → t*(a-w) ≤ 2*h+b*t^2/2) :
    a^2/b ≤ 16*h := by
  have k := p4Q2PZ37BLI_gap a w h b hb (by linarith) track
  apply (div_le_iff₀ hb).mpr
  linarith only [k,pow_le_pow_left₀ ha.le (show a ≤ 2*(a-w) by linarith) 2]

theorem p4Q2PZ37BLI_force (a w h b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (small : 16*h ≤ a^2/b)
    (track : ∀ t : ℝ, 0 < t → t*(a-w) ≤ 2*h+b*t^2/2) :
    a ≤ 2*w := by
  by_contra! bad
  have k := p4Q2PZ37BLI_gap a w h b hb (by linarith) track
  have u := mul_pos (show 0 < 2*(a-w)-a by linarith) (show 0 < 2*(a-w)+a by linarith)
  linarith only [k,(le_div_iff₀ hb).mp small,u]

theorem p4Q2PZ37BLI_budget {ι : Type} [Fintype ι]
    (S L K : ℝ) (hl : 0 ≤ L) (w c : ι → ℝ)
    (fast : ∀ i, S^2 ≤ 8*(w i)^2) (ward : ∀ i, L*(w i)^2 ≤ K*c i) :
    (Fintype.card ι : ℝ)*L*S^2 ≤ 8*K*∑ i, c i := by
  have step (i : ι) : L*S^2 ≤ 8*K*c i := by
    linarith only [mul_le_mul_of_nonneg_left (fast i) hl,ward i]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at h
  rwa [mul_assoc (Fintype.card ι : ℝ) L]

theorem p4Q2PZ37BLI_six (N r ρ c : ℝ) (hr : 0 ≤ r)
    (scale : N*ρ^2 ≤ 73728*(r+1)) (hn : 0 ≤ N)
    (budget : r^3-1 ≤ c) :
    N^3*ρ^6 ≤ 4*73728^3*(2+c) := by
  have u := pow_le_pow_left₀ (mul_nonneg hn (sq_nonneg ρ)) scale 3
  have v := mul_nonneg (sq_nonneg (r-1)) (show 0 ≤ r+1 by linarith)
  linarith only [u,v,budget]

theorem p4Q2PZ37BLI_passive {R : Type} [AddCommGroup R] [Module ℝ R]
    (X Y K L : R →ₗ[ℝ] R) (M : R) (hk : K M = 0) (hl : L M = 0) :
    (X+K) ((Y+L) M) + (Y+L) ((X+K) M) =
      X (Y M) + Y (X M) + (K (Y M) + L (X M)) := by
  simp only [LinearMap.add_apply,hk,hl,add_zero]
  abel

theorem p4Q2PZ37BLI_opt {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type} [Fintype ι] (Z : H) (L : ι → H) (x y : ι → ℝ)
    (normal : ∀ i, ⟪Z+∑ j, x j • L j,L i⟫_ℝ = 0) :
    ‖Z+∑ i, y i • L i‖^2 =
      ‖Z+∑ i, x i • L i‖^2+‖∑ i, (y i-x i) • L i‖^2 := by
  have h : ⟪Z+∑ j, x j • L j,∑ i, (y i-x i) • L i⟫_ℝ = 0 := by
    rw [inner_sum]
    simp only [inner_smul_right,normal,mul_zero,Finset.sum_const_zero]
  have e : Z+∑ i, y i • L i = (Z+∑ j, x j • L j)+∑ i, (y i-x i) • L i := by
    simp only [sub_smul,Finset.sum_sub_distrib]
    abel
  rw [e,norm_add_sq_real,h,mul_zero,add_zero]

theorem p4Q2PZ37BLI_dual {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type} [Fintype ι] (Z U : H) (L : ι → H) (x y : ι → ℝ)
    (cap : ‖U‖ ≤ 1) (hit : ⟪U,Z+∑ j, x j • L j⟫_ℝ = ‖Z+∑ j, x j • L j‖) :
    ‖Z+∑ j, x j • L j‖ + ∑ j, (y j-x j)*⟪U,L j⟫_ℝ ≤ ‖Z+∑ j, y j • L j‖ := by
  have h := (le_abs_self _).trans ((abs_real_inner_le_norm U (Z+∑ j, y j • L j)).trans
    (mul_le_of_le_one_left (norm_nonneg _) cap))
  rw [← hit]
  simp only [inner_add_right,inner_sum,inner_smul_right,sub_mul,Finset.sum_sub_distrib] at h ⊢
  linarith only [h]

theorem p4Q2PZ37BLI_moving (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (M V Z Y W : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (vel : ∀ U s, HasDerivAt (fun r => M (T r U)) (V (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => V (T r U)) (Z (T s U)) s)
    (pred : ∀ U s, HasDerivAt (fun r => Y (T r U)) (W (T s U)) s)
    (ha : 0 < AbsX μ V) (hb : 0 < AbsX μ Z) (slow : 2*AbsX μ W ≤ AbsX μ V) :
    (AbsX μ V)^2/AbsX μ Z ≤ 16*‖I2[μ] (M-Y)‖ := by
  have h := p4Q2PZ37BLI_half _ _ _ _ ha hb slow
    (p4Q2PZ37BLI_track μ M V Z Y W T ct mp start vel acc pred)
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_of_sq_le_sq (p4Q2PZ37BKT_mean μ (M-Y)) (norm_nonneg _)) (by norm_num))

theorem p4Q2PZ37BLI_block (a w h b N σ n s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (slow : 2*w ≤ a)
    (track : ∀ t : ℝ, 0 < t → t*(a-w) ≤ 2*h+b*t^2/2)
    (variance : (N*σ)^2*h^2 ≤ n*s^2) :
    (N*σ)^2*(a^2/b)^2 ≤ 256*n*s^2 := by
  have hq := p4Q2PZ37BLI_half a w h b ha hb slow track
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq 2) (sq_nonneg (N*σ))
  linarith only [variance,e]

theorem p4Q2PZ37BLI_bridge {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A B : Ω → ℝ) (S D d : ℝ) (hs : 0 < S) (hd : 0 < D)
    (hb : ∀ w, 0 ≤ B w) (flat : ∀ w, B w = 0 → A w = 0)
    (speed : (Fintype.card Ω : ℝ)*S ≤ Real.sqrt 2*∑ w, A w)
    (cost : (∑ w, B w) ≤ (Fintype.card Ω : ℝ)*D)
    (mass : 200*d*D ≤ S^2) :
    ∃ w, 0 < B w ∧ 100*d*B w ≤ (A w)^2 := by
  obtain ⟨w,h,q⟩ := p4Q2PZ37BLG_select A B S D hs hd hb flat speed cost
  exact ⟨w,h,p4Q2PZ37BLH_floor S D _ _ d hd h mass q⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_layers
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_reach
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_upper
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_track
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_half
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_force
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_passive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_opt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_moving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLI_bridge
