import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSpatialPackingV1_PZ37BKZ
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

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G
local notation "DH" => (normalizedCompactHaar G)
local notation "DP" => (Measure.prod DH DH)
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "QY" => (fun i : Fin 3 => p4Q2PZ35B_quaternionFamily (Fin.succ i))
local notation "PY" => (fun (u : Fin 5 → G) (x : G) => ∑ k, chi (x*u k))
local notation "LY" => (fun (u v : Fin 5 → G) (b : ℝ) (p : G × G) =>
  b*(chi (Prod.fst p*Prod.snd p) + PY u (Prod.fst p) + PY v (Prod.snd p)))
local notation "FY" => (fun (q : ℝ) (f g : G → ℝ) (p : G × G) =>
  q*chi (Prod.fst p*Prod.snd p) + f (Prod.fst p) + g (Prod.snd p))
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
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

local notation "RawK" => (fun (B D : G) (u v : Fin 5 → G) (b : ℝ) (p : G × G) =>
  b*(chi (Prod.fst p*B*(Prod.snd p)⁻¹*D⁻¹) + PY u (Prod.fst p) + PY v ((Prod.snd p)⁻¹)))
local notation "TestK" => (fun (B D : G) (q : ℝ) (f g : G → ℝ) (p : G × G) =>
  q*chi (Prod.fst p*B*(Prod.snd p)⁻¹*D⁻¹) + f (Prod.fst p) + g (Prod.snd p))

local notation "PosZ" => (Fin 3 → ℤ)
local notation "DistE" => (fun (i l : PosZ) =>
  (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))
local notation "Chord" => (fun (g h : G) => Real.sqrt (2 - 2 * chi (g⁻¹*h)))

local notation "IH" => p4Q2PZ37AYE_holonomy
local notation "HaarU" => p4Q2PZ37AYF_haar
local notation "GoodV" => (fun (D : Finset IE) (T : Cfg → Cfg) =>
  Continuous T ∧ ∀ A : Cfg, ∃ S : (↥D → G) → (↥D → G),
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
local notation "CoordZ" => (fun (x : G) (k : Fin 4) => chi (Quat k*x))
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
local notation "Pot" => (fun (v : Ix → G) (y : G) => ∑ i : Ix, chi (y * v i))

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Proj" => (fun (v : Ix → G) (g : G) => ∑ i : Ix, chi (g⁻¹ * v i))
local notation "Wt" => (fun (v : Ix → G) (b : ℝ) (y : G) => Real.exp (b * Pot v y))
local notation "Part" => (fun (v : Ix → G) (b : ℝ) => ∫ y : G, Wt v b y ∂DH)
local notation "Resp" => (fun (v : Ix → G) (g : G) (b : ℝ) =>
  (∫ y : G, chi (y*g) * Wt v b y ∂DH) / Part v b)
local notation "Put" => (fun (U : Cfg) (e : IE) (y : G) (f : IE) => ite (f = e) y (U f))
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
local notation "RflJ" => (fun (D : Finset IE) (b : Cfg → IE → G) (U : Cfg) (e : IE) =>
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
local notation "RadK" => (fun v : Ix → G => Real.sqrt (∑ i : Ix, ∑ j : Ix, chi ((v i)⁻¹*v j)))
local notation "ActK" => p4Q2PZ37AYE_action

local notation "ZL" => (fun (n r : ℕ) => Axis 3 n + Axis 2 r)
local notation "EL" => (fun (i : ℕ × ℕ) => ((ZL i.1 i.2,1) : IE))
local notation "StripL" => (fun N W : ℕ =>
  Finset.image EL ((Finset.range (2*N)) ×ˢ (Finset.range W)))
local notation "CutL" => (fun n r : ℕ => ((ZL n r,⟨(1,3),by decide⟩) : IP))
local notation "CrossL" => (fun n W : ℕ => Finset.image (CutL n) (Finset.range W))
local notation "RateL" => (fun t : ℝ => (Real.exp (2*t)-1)/(Real.exp (2*t)+1))
local notation "TurnL" => (fun (q : G) (x : G) => q*(q*x))
local notation "QL" => (fun (w q : G) (c s : ℝ) =>
  chi q = c ∧ ∀ z : G, chi (q*z) = c*chi z+s*chi (z*w))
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

theorem p4Q2PZ37BLA_flux {R : Type} [CommRing R] [Algebra ℝ R]
    (X Y Z : R →ₗ[ℝ] R) (I : R →ₗ[ℝ] ℝ) (h f v : R)
    (dx : LawA[X]) (dy : LawA[Y]) (dz : LawA[Z])
    (xy : ∀ u, X (Y u) = Y (X u)) (xz : ∀ u, X (Z u) = Z (X u))
    (yz : ∀ u, Y (Z u) = Z (Y u))
    (ix : IBPA[I,X,h]) (iy : IBPA[I,Y,h]) (iz : IBPA[I,Z,h]) :
    I AltA[X,Y,Z,h,f,v] = 0 := by
  have flux : AltA[X,Y,Z,h,f,v] =
      X (f*CofA[Y,Z,h,v])+Y (f*CofA[Z,X,h,v])+Z (f*CofA[X,Y,h,v]) := by
    simp only [dx,dy,dz,map_sub,xy,xz,yz]
    ring
  rw [flux,map_add,map_add,ix,iy,iz,← map_add,← map_add]
  rw [← I.map_zero]
  congr 1
  ring

theorem p4Q2PZ37BLA_square {R : Type} [CommRing R] [Algebra ℝ R]
    (X Y Z : R →ₗ[ℝ] R) (I : R →ₗ[ℝ] ℝ) (h w v u r p : R)
    (dx : LawA[X]) (dy : LawA[Y]) (dz : LawA[Z])
    (xy : ∀ b, X (Y b) = Y (X b)) (xz : ∀ b, X (Z b) = Z (X b))
    (yz : ∀ b, Y (Z b) = Z (Y b))
    (ix : IBPA[I,X,h]) (iy : IBPA[I,Y,h]) (iz : IBPA[I,Z,h])
    (det : p = AltA[X,Y,Z,h,w,v])
    (cx : X u = r*X w) (cy : Y u = r*Y w) (cz : Z u = r*Z w) :
    I (u*AltA[X,Y,Z,h,p,v]) = -I (r*p^2) := by
  have a := p4Q2PZ37BLA_flux X Y Z I h (u*p) v dx dy dz xy xz yz ix iy iz
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add,← a]
  congr 1
  rw [dx u p,dy u p,dz u p,cx,cy,cz,det]
  ring

theorem p4Q2PZ37BLA_contract {ι : Type} [Fintype ι] (c x p : ι → ℝ)
    (h : ∀ i, x i = -p i) (hc : ∀ i, 0 ≤ c i) (hp : ∀ i, 0 ≤ p i)
    (j : ι) (hj : 0 < c j) (pj : 0 < p j) :
    (∑ i, c i*x i) < 0 := by
  have b : 0 < ∑ i, c i*p i := Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (hp i))
    ⟨j,Finset.mem_univ _,mul_pos hj pj⟩
  simp only [h,mul_neg,Finset.sum_neg_distrib]
  exact neg_lt_zero.mpr b

theorem p4Q2PZ37BLA_clip (z l u e s d : ℝ) (hs : 0 ≤ s)
    (step : s*|l| ≤ e) (cap : |u| ≤ 1)
    (hi : e ≤ z → u = 1) (lo : z ≤ -e → u = -1)
    (hd : 0 ≤ d) (band : |z| < e → 1 ≤ d) :
    |z+s*l| ≤ |z|+s*(u*l+2*(|l| *d)) := by
  have b : |s*l| ≤ e := by rw [abs_mul,abs_of_nonneg hs]; exact step
  have a := mul_nonneg hs (mul_nonneg (abs_nonneg l) hd)
  by_cases h : e ≤ z
  · rw [hi h,abs_of_nonneg (show 0 ≤ z+s*l by linarith [(abs_le.mp b).1])]
    linarith only [a,le_abs_self z]
  by_cases k : z ≤ -e
  · rw [lo k,abs_of_nonpos (show z+s*l ≤ 0 by linarith [(abs_le.mp b).2])]
    linarith only [a,neg_le_abs z]
  have m := band (abs_lt.mpr ⟨lt_of_not_ge k,lt_of_not_ge h⟩)
  have t : |u*l| ≤ |l| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) cap
  have g : |l| ≤ u*l+2*(|l| *d) := by
    linarith only [(neg_le_abs (u*l)).trans t, mul_le_mul_of_nonneg_left m (abs_nonneg l)]
  refine (abs_add_le z (s*l)).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left g hs

theorem p4Q2PZ37BLA_strict (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (Z L S D : Obs) (e s P : ℝ) (hs : 0 < s)
    (step : ∀ U, s*|L U| ≤ e) (cap : ∀ U, |S U| ≤ 1)
    (hi : ∀ U, e ≤ Z U → S U = 1) (lo : ∀ U, Z U ≤ -e → S U = -1)
    (hd : ∀ U, 0 ≤ D U) (band : ∀ U, |Z U| < e → 1 ≤ D U)
    (ibp : (∫ U, S U*L U ∂μ) = -P)
    (small : 2*(∫ U, |L U| *D U ∂μ) < P) :
    AbsX μ (Z+s • L) < AbsX μ Z := by
  have i := p4Q2PZ37BHD_int μ (fun U => S U*L U) (S.continuous.mul L.continuous)
  have j := p4Q2PZ37BHD_int μ (fun U => |L U| *D U) (L.continuous.abs.mul D.continuous)
  have k := p4Q2PZ37BHD_int μ (fun U => |Z U|) Z.continuous.abs
  have a := p4Q2PZ37BHD_int μ (fun U => |(Z+s • L) U|) (Z+s • L).continuous.abs
  have b : Integrable (fun U => S U*L U+2*(|L U| *D U)) μ := i.add (j.const_mul 2)
  refine lt_of_le_of_lt (b := ∫ U, |Z U|+s*(S U*L U+2*(|L U| *D U)) ∂μ)
    (integral_mono a (k.add (b.const_mul s))
    (fun U => p4Q2PZ37BLA_clip (Z U) (L U) (S U) e s (D U) hs.le (step U) (cap U) (hi U) (lo U)
      (hd U) (band U))) ?_
  rw [integral_add k (b.const_mul s),integral_const_mul,
    integral_add i (j.const_mul 2),integral_const_mul,ibp]
  have hneg : -P+2*(∫ U, |L U| *D U ∂μ) < 0 := by linarith only [small]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hs hneg)

theorem p4Q2PZ37BLA_gain (A B C : ℝ) (ha : 0 < A) (hc : 0 < C) (h : C < B) :
    A^2/B < A^2/C := by
  exact div_lt_div_of_pos_left (pow_pos ha _) hc h

theorem p4Q2PZ37BLA_project {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type} [Fintype ι] (Z : H) (L : ι → H) (s t : ι → ℝ)
    (normal : ∀ i, ⟪Z+∑ j, s j • L j,L i⟫_ℝ = 0) :
    ‖Z+∑ i, t i • L i‖^2 = ‖Z+∑ i, s i • L i‖^2+‖∑ i, (t i-s i) • L i‖^2 := by
  have a : Z+∑ i, t i • L i = (Z+∑ i, s i • L i)+∑ i, (t i-s i) • L i := by
    simp only [sub_smul,Finset.sum_sub_distrib]
    abel
  rw [a,norm_add_sq_real,inner_sum]
  simp only [inner_smul_right,normal,mul_zero,Finset.sum_const_zero,add_zero]

theorem p4Q2PZ37BLA_mixed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) (a b c d : ℝ) (k : ‖z‖ ≤ ‖y‖)
    (u : ‖x‖^2 = a-b) (v : ‖y‖^2 = c-d) :
    |⟪x,z⟫_ℝ| ≤ (a+c)/2-(b+d)/2 := by
  have w := (abs_real_inner_le_norm x z).trans (mul_le_mul_of_nonneg_left k (norm_nonneg x))
  linarith only [u,v,w,sq_nonneg (‖x‖-‖y‖)]

theorem p4Q2PZ37BLA_start (m l e : ℕ) (hm : 0 < m) (hl : 0 < l) (he : e ≤ 1) :
    ((2*m*l-e:ℕ):ℝ) = 2*(m:ℝ)*(l-1)+(2*m-e) := by
  have a : 2*m*l-e = 2*m*(l-1)+(2*m-e) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]
    have b := Nat.mul_le_mul_left (2*m) hl
    omega
  rw [a,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hl,Nat.cast_sub (show e ≤ 2*m by omega)]
  push_cast
  ring

local notation "GridZ" => (fun (u : Fin 3 → ℕ) (i : ℕ) =>
  (![2*(u 0:ℤ),2*(u 1:ℤ),2*(u 2:ℤ),2*(i:ℤ)] : Site))
local notation "CellZ" => (fun (u : Fin 3 → ℕ) (i : ℕ) => BaseF (GridZ u i))
local notation "CubeA" => (fun r : ℕ =>
  Finset.univ.image (fun u : Fin 3 → Fin r => fun j => (u j).val))

theorem p4Q2PZ37BLA_quartic (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (E : Finset IE) (F : Obs) (q : ℝ) (hq : 0 ≤ q) (need : NeedY[μ] E F q)
    (N r : ℕ) (hn : 0 < N)
    (Y : (Fin 3 → ℕ) → ℕ → Obs) (m σ : ℝ)
    (val : ∀ u ∈ CubeA r, ∀ i U, Y u i U = (WilsonX (Face (CellZ u i)) U-m)/σ)
    (unit : ∀ u ∈ CubeA r, ∀ i < N, ‖I2[μ] (Y u i)‖ ≤ 1)
    (scale : 18432*(r:ℝ) ≤ (N:ℝ)*q^2) (width : (N:ℝ)*q^2 ≤ 36864*(r:ℝ))
    (err : ∀ u ∈ CubeA r, (N:ℝ)^2*‖I2[μ] (F-(N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, Y u i))‖^2 ≤
      288*(r:ℝ)*N) :
    (N:ℝ)^4*q^7 ≤ 8*36864^3*(E.card:ℝ) := by
  have a := p4Q2PZ37BKZ_volume μ E F q hq need N (18*r) hn (CubeA r) Y m σ val unit
    (by push_cast; linarith only [scale]) (by
      intro u hu
      push_cast
      linarith only [err u hu])
  rw [p4Q2PZ37BKZ_cube] at a
  push_cast at a
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) width 3)
    (show 0 ≤ (N:ℝ)*q by positivity)
  linarith only [a,b]

theorem p4Q2PZ37BLA_width (x : ℝ) (h : 36864 ≤ x) :
    ∃ r : ℕ, 18432*(r:ℝ) ≤ x ∧ x ≤ 36864*(r:ℝ) := by
  refine ⟨⌊x/18432⌋₊,?_,?_⟩
  · linarith only [Nat.floor_le (show 0 ≤ x/18432 by linarith)]
  · linarith only [h,Nat.lt_floor_add_one (x/18432)]

theorem p4Q2PZ37BLA_floor (μ : Measure Cfg) [IsProbabilityMeasure μ] (V Z : Obs)
    (t C a : ℝ) (ht : 0 < t) (hc : 0 < C) (ha : 0 < a)
    (hb : 0 < AbsX μ Z) (cost : ‖I2[μ] Z‖ ≤ C)
    (low : a ≤ ∫ U, (V U)^2 ∂μ) (high : (∫ U, (V U)^4 ∂μ) ≤ t^2*a) :
    a^2/(t^2*C) ≤ (AbsX μ V)^2/(AbsX μ Z) := by
  have m : 2*t^2*a ≤ 3*t^2*(∫ U, (V U)^2 ∂μ)-(∫ U, (V U)^4 ∂μ) := by
    linarith only [high,mul_le_mul_of_nonneg_left low (sq_nonneg t)]
  have p : 0 < 2*t^2*a := by positivity
  refine le_trans ?_ (p4Q2PZ37BKY_fourth μ V Z t C ht hc hb cost (p.trans_le m))
  rw [show a^2/(t^2*C) = (2*t^2*a)^2/((2*t^3)^2*C) by field_simp]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ p.le m 2) (by positivity)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_flux
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_clip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_strict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_start
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_quartic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_width
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLA_floor
