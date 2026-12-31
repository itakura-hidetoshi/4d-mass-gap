import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonMirrorResidualV1_PZ37BLL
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

theorem p4Q2PZ37BLM_step (C : ℕ → ℝ) (T : ℕ)
    (mirror : ∀ k, k ≤ 2*T → C (2*T-k) = C k)
    (rp : ∀ k, k+2 ≤ 2*T → ∀ a b : ℝ,
      0 ≤ a^2*C k + 2*a*b*C (k+1) + b^2*C (k+2))
    (i : ℕ) (hi : i < T) : C (i+1) ≤ C i := by
  let n := 2*T-i-i
  have hn : 0 < n := by unfold n; omega
  have h := p4Q2PZ37BLK_slope (fun k => C (i+k)) n (C i-C (i+1))
    (by change C i - (C i-C (i+1)) ≤ C (i+1); linarith) (by
      intro k hk
      have a := p4Q2PZ37BLK_reflect _ _ _ (rp (i+k) (by unfold n at hk; omega))
      simpa only [Nat.add_assoc] using a) n le_rfl
  change C i - (n:ℝ)*(C i-C (i+1)) ≤ C (i+n) at h
  rw [show i+n=2*T-i by unfold n; omega,mirror i (by omega)] at h
  by_contra! bad
  have p := mul_pos (show 0 < (n:ℝ) by exact_mod_cast hn) (sub_pos.mpr bad)
  linarith only [h,p]

theorem p4Q2PZ37BLM_mono (C : ℕ → ℝ) (T : ℕ)
    (step : ∀ i, i < T → C (i+1) ≤ C i)
    (i j : ℕ) (h : i ≤ j) (hj : j ≤ T) : C j ≤ C i := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    rw [e]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]
    · exact (step j (by omega)).trans (ih (by omega) (by omega))

theorem p4Q2PZ37BLM_kernel (C : ℕ → ℝ) (T : ℕ)
    (mirror : ∀ k, k ≤ 2*T → C (2*T-k) = C k)
    (rp : ∀ k, k+2 ≤ 2*T → ∀ a b : ℝ,
      0 ≤ a^2*C k + 2*a*b*C (k+1) + b^2*C (k+2))
    (i j : ℕ) (hi : i < T) (hj : j < T) :
    0 ≤ C ((i-j)+(j-i))-C (i+j+1) := by
  apply sub_nonneg.mpr
  have h := p4Q2PZ37BLM_mono C T (p4Q2PZ37BLM_step C T mirror rp)
  by_cases e : i+j+1 ≤ T
  · exact h _ _ (by omega) e
  · rw [← mirror (i+j+1) (by omega)]
    exact h _ _ (by omega) (by omega)

theorem p4Q2PZ37BLM_inside (C : ℕ → ℝ) (T q : ℕ)
    (step : ∀ i, i < T → C (i+1) ≤ C i)
    (size : 4*q ≤ T) (i j : ℕ)
    (hi : q ≤ i ∧ i < 2*q) (hj : q ≤ j ∧ j < 2*q) :
    C q-C (2*q) ≤ C ((i-j)+(j-i))-C (i+j+1) := by
  have h := p4Q2PZ37BLM_mono C T step
  exact sub_le_sub (h _ _ (by omega) (by omega)) (h _ _ (by omega) (by omega))

theorem p4Q2PZ37BLM_cut {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B Q U : H) (x : ⟪A-Q,U⟫_ℝ = 0) (y : ⟪Q,B-U⟫_ℝ = 0)
    (split : ⟪A-Q,B-U⟫_ℝ = 0) : ⟪A,B⟫_ℝ = ⟪Q,U⟫_ℝ := by
  have h := p4Q2PZ37BLK_project A B Q U x y
  linarith only [split,h]

theorem p4Q2PZ37BLM_halves {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P Q : H) (nested : ⟪P-Q,Q⟫_ℝ = 0)
    (inside : ⟪A-P,P-Q⟫_ℝ = 0) (outside : ⟪A-Q,P-Q⟫_ℝ = 0) :
    P = Q ∧ ‖P‖^2 = ‖Q‖^2 := by
  have h := p4Q2PZ37BLL_tower P Q nested
  have e : ‖P-Q‖^2 = 0 := by
    have a : ⟪(A-Q)-(A-P),P-Q⟫_ℝ = 0 := by
      rw [inner_sub_left,outside,inside,sub_zero]
    rw [show (A-Q)-(A-P) = P-Q by abel,real_inner_self_eq_norm_sq] at a
    exact a
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e)),by linarith only [h,e]⟩

theorem p4Q2PZ37BLM_defect {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A B Q : H) (equal : ‖A-Q‖ = ‖B-Q‖) (split : ⟪A-Q,B-Q⟫_ℝ = 0) :
    ‖A-Q‖^2 = ‖A-B‖^2/2 := by
  linarith only [p4Q2PZ37BLJ_replica A B Q equal split]

theorem p4Q2PZ37BLM_row {ι : Type} [Fintype ι] (P : ι → ι → ℝ)
    (sym : ∀ i j, P i j = P j i)
    (proj : ∀ i j, (∑ k, P i k*P k j) = P i j) (i : ι) :
    (∑ k, (P i k)^2) = P i i := by
  calc
    _ = ∑ k, P i k*P k i := Finset.sum_congr rfl fun k _ => by rw [pow_two,sym k i]
    _ = _ := proj i i

theorem p4Q2PZ37BLM_subset {ι : Type} [Fintype ι]
    (P : ι → ι → ℝ) (sym : ∀ i j, P i j = P j i)
    (proj : ∀ i j, (∑ k, P i k*P k j) = P i j)
    (i : ι) (s : Finset ι) : (∑ k ∈ s, (P i k)^2) ≤ P i i := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun j _ _ => sq_nonneg (P i j))).trans_eq (p4Q2PZ37BLM_row P sym proj i)

theorem p4Q2PZ37BLM_average (C : ℕ → ℝ) (T n : ℕ)
    (step : ∀ i, i < T → C (i+1) ≤ C i) (hn : n ≤ T) (B : ℝ)
    (mass : (∑ k ∈ Finset.range n, C (k+1)) ≤ B) :
    (n:ℝ)*C n ≤ B := by
  have a := Finset.sum_le_sum (s := Finset.range n) (fun k hk =>
    p4Q2PZ37BLM_mono C T step (k+1) n (Finset.mem_range.mp hk) hn)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at a
  exact a.trans mass

theorem p4Q2PZ37BLM_tail (C : ℕ → ℝ) (T q n : ℕ)
    (step : ∀ i, i < T → C (i+1) ≤ C i)
    (pos : ∀ i, i ≤ T → 0 ≤ C i) (hq : q ≤ n) (hn : 2*n ≤ T) :
    0 ≤ C n-C (2*n) ∧ C n-C (2*n) ≤ C q := by
  have h := p4Q2PZ37BLM_mono C T step
  exact ⟨sub_nonneg.mpr (h n _ (by omega) hn),
    (sub_le_self _ (pos _ hn)).trans (h q n hq (by omega))⟩

theorem p4Q2PZ37BLM_entropy (D L t r : ℝ) (ht : 0 < t)
    (mgf : t*r ≤ D + t^2*L) (entropy : D ≤ t^2*L) :
    r ≤ 2*t*L := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [mgf,entropy]

theorem p4Q2PZ37BLM_band {ι : Type} [Fintype ι]
    (C : ι → ι → ℝ) (near : ι → Finset ι) (v u k : ℝ)
    (hv : 0 ≤ v) (size : ∀ i, ((near i).card : ℝ) ≤ k)
    (bound : ∀ i j, C i j ≤ u+v)
    (far : ∀ i j, j ∉ near i → C i j ≤ u) :
    (∑ i, ∑ j, C i j) ≤ (Fintype.card ι : ℝ)*((Fintype.card ι : ℝ)*u+k*v) := by
  classical
  have row (i : ι) : (∑ j, C i j) ≤ (Fintype.card ι : ℝ)*u+k*v := by
    have a := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      show C i j ≤ u + (if j ∈ near i then v else 0) from by
        split
        · exact bound i j
        · rename_i h
          rw [add_zero]
          exact far i j h)
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.sum_filter] at a
    have e : Finset.univ.filter (fun j => j ∈ near i) = near i := by ext; simp
    rw [e,Finset.sum_const,nsmul_eq_mul] at a
    linarith only [a,mul_le_mul_of_nonneg_right (size i) hv]
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  exact a

theorem p4Q2PZ37BLM_leak {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A P Q : H) (first : ⟪A-P,P⟫_ℝ = 0) (second : ⟪P-Q,Q⟫_ℝ = 0) :
    ‖P-Q‖^2 ≤ ‖A‖^2 := by
  linarith only [p4Q2PZ37BLL_tower A P first,p4Q2PZ37BLL_tower P Q second,
    sq_nonneg ‖A-P‖,sq_nonneg ‖Q‖]

theorem p4Q2PZ37BLM_guard (S D τ b : ℝ) (hs : 0 < S) (hd : 0 < D)
    (speed : S^2 ≤ 2*b) (test : b ≤ 2*τ*D) :
    S^2/(2*D) ≤ 4*τ := by
  exact p4Q2PZ37BLL_guard S D τ b 0 0 hs hd speed (by simpa using test)
    (by simp) (by simpa using sq_nonneg S)

theorem p4Q2PZ37BLM_barrier (S D τ b ε : ℝ) (hs : 0 < S) (hd : 0 < D)
    (speed : S^2 ≤ 2*b) (test : b ≤ 2*τ*D)
    (he : 0 < ε) (small : 16*τ^2 < ε^2) :
    S^2/(2*D) < ε := by
  refine lt_of_le_of_lt (p4Q2PZ37BLM_guard S D τ b hs hd speed test) ?_
  by_contra! bad
  linarith only [small,mul_nonneg (sub_nonneg.mpr bad)
    (show 0 ≤ 4*τ+ε by linarith)]

theorem p4Q2PZ37BLM_swap (M : Obs) (T : Cfg → Cfg) (h : Function.Involutive T)
    (U : Cfg) : JumpM M T (T U) = -JumpM M T U := by
  change M (T (T U))-M (T U) = -(M (T U)-M U)
  rw [h U,neg_sub]

theorem p4Q2PZ37BLM_flow (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (M V Z : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (vel : ∀ U s, HasDerivAt (fun r => M (T r U)) (V (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => V (T r U)) (Z (T s U)) s)
    (ha : 0 < AbsX μ V) (hb : 0 < AbsX μ Z) :
    (AbsX μ V)^2/AbsX μ Z ≤ 4*‖I2[μ] M‖ := by
  have h := p4Q2PZ37BLH_jump μ M V Z 0 T ct mp start vel acc ha hb (fun _ _ => rfl)
  rw [sub_zero] at h
  exact h

theorem p4Q2PZ37BLM_all {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (A B : Ω → ℝ) (S D τ : ℝ) (hs : 0 < S) (hd : 0 < D)
    (hb : ∀ w, 0 ≤ B w) (flat : ∀ w, B w = 0 → A w = 0)
    (speed : (Fintype.card Ω : ℝ)*S ≤ Real.sqrt 2*∑ w, A w)
    (cost : (∑ w, B w) ≤ (Fintype.card Ω : ℝ)*D)
    (bound : ∀ w, 0 < B w → (A w)^2/B w ≤ 4*τ) :
    S^2/(2*D) ≤ 4*τ := by
  obtain ⟨w,h,q⟩ := p4Q2PZ37BLG_select A B S D hs hd hb flat speed cost
  exact q.trans (bound w h)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_mono
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_inside
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_halves
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_defect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_subset
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_band
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_leak
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_guard
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_barrier
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_swap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_flow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLM_all
