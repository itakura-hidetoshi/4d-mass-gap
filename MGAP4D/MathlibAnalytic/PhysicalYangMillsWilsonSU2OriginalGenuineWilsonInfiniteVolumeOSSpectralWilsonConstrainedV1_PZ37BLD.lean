import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSineV1_PZ37BLC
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

theorem p4Q2PZ37BLD_ibp {R : Type} [CommRing R] [Algebra ℝ R]
    (X Y Z : R →ₗ[ℝ] R) (I : R →ₗ[ℝ] ℝ) (h f v p : R)
    (dx : LawA[X]) (dy : LawA[Y]) (dz : LawA[Z])
    (xy : ∀ b, X (Y b) = Y (X b)) (xz : ∀ b, X (Z b) = Z (X b))
    (yz : ∀ b, Y (Z b) = Z (Y b))
    (ix : IBPA[I,X,h]) (iy : IBPA[I,Y,h]) (iz : IBPA[I,Z,h]) :
    I (f*AltA[X,Y,Z,h,p,v]) = -I (p*AltA[X,Y,Z,h,f,v]) := by
  have a := p4Q2PZ37BLA_flux X Y Z I h (f*p) v dx dy dz xy xz yz ix iy iz
  apply eq_neg_of_add_eq_zero_left
  rw [← map_add,← a]
  congr 1
  rw [dx f p,dy f p,dz f p]
  ring

theorem p4Q2PZ37BLD_quiet {R : Type} [CommRing R] [Algebra ℝ R]
    (X Y Z : R →ₗ[ℝ] R) (I : R →ₗ[ℝ] ℝ) (h f v p : R)
    (dx : LawA[X]) (dy : LawA[Y]) (dz : LawA[Z])
    (xy : ∀ b, X (Y b) = Y (X b)) (xz : ∀ b, X (Z b) = Z (X b))
    (yz : ∀ b, Y (Z b) = Z (Y b))
    (ix : IBPA[I,X,h]) (iy : IBPA[I,Y,h]) (iz : IBPA[I,Z,h])
    (fx : X f = 0) (fz : Z f = 0) (vx : X v = 0) (vz : Z v = 0) :
    I (f*AltA[X,Y,Z,h,p,v]) = 0 := by
  rw [p4Q2PZ37BLD_ibp X Y Z I h f v p dx dy dz xy xz yz ix iy iz]
  simp only [fx,fz,vx,vz,zero_mul,mul_zero,sub_self,add_zero,map_zero,neg_zero]

theorem p4Q2PZ37BLD_axes («λ₀» m c : ℝ) (hl : «λ₀» ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0)
    (i j : Fin 3) :
    let g := if i = j then -c else 0
    let p := g*(«λ₀»*(«λ₀»*m)-0*0)+0*(«λ₀»*0-«λ₀»*0)+0*(0*0-«λ₀»*(«λ₀»*m))
    0 < p^2 ↔ i = j := by
  dsimp only
  by_cases h : i = j
  · rw [if_pos h]
    simp only [zero_mul,mul_zero,sub_zero,add_zero]
    exact iff_of_true (sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc)
      (mul_ne_zero hl (mul_ne_zero hl hm)))) h
  · simp [h]

theorem p4Q2PZ37BLD_witness («λ₀» m c : ℝ) (hl : «λ₀» ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0)
    (x y : ℝ) (same : x = y) :
    m*«λ₀»^2*(x-y) = 0 ∧
    0 < ((m*«λ₀»^2*c)*(0*0-«λ₀»*(«λ₀»*m)))^2 := by
  constructor
  · rw [same,sub_self,mul_zero]
  · rw [zero_mul,zero_sub]
    apply sq_pos_of_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hm (pow_ne_zero 2 hl)) hc)
      (neg_ne_zero.mpr (mul_ne_zero hl (mul_ne_zero hl hm)))

theorem p4Q2PZ37BLD_noGain (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (Z L : Obs) (orth : ∀ S : Obs, (∀ x y, Z x = Z y → S x = S y) →
      (∫ x, S x*L x ∂μ) = 0) (s : ℝ) :
    AbsX μ Z ≤ AbsX μ (Z+s • L) := by
  by_contra! h
  let e := (AbsX μ Z-AbsX μ (Z+s • L))/2
  have he : 0 < e := by unfold e; linarith only [h]
  have pos (x : Cfg) : 0 < |Z x|+e := add_pos_of_nonneg_of_pos (abs_nonneg _) he
  let S : Obs := ⟨fun x => Z x/(|Z x|+e),
    Z.continuous.div (Z.continuous.abs.add continuous_const) (fun x => (pos x).ne')⟩
  have cap (x : Cfg) : |S x| ≤ 1 := by
    change |Z x/(|Z x|+e)| ≤ 1
    rw [abs_div,abs_of_pos (pos x)]
    exact (div_le_iff₀ (pos x)).mpr (by linarith only [he])
  have k := p4Q2PZ37BKZ_dual μ Z L S cap (orth S (by
    intro x y eq
    change Z x/(|Z x|+e) = Z y/(|Z y|+e)
    rw [eq])) s
  have i := p4Q2PZ37BHD_int μ (fun x => |Z x|) Z.continuous.abs
  have j := p4Q2PZ37BHD_int μ (fun x => S x*Z x) (S.continuous.mul Z.continuous)
  have a : (∫ x, |Z x|-e ∂μ) ≤ ∫ x, S x*Z x ∂μ := by
    refine integral_mono (i.sub (integrable_const e)) j (fun x => ?_)
    change |Z x|-e ≤ Z x/(|Z x|+e)*Z x
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pos x)).mpr
    linarith only [sq_abs (Z x),sq_nonneg e]
  rw [integral_sub i (integrable_const e),integral_const,probReal_univ,one_smul] at a
  change AbsX μ Z-e ≤ _ at a
  unfold e at a
  linarith only [a,k,h]

theorem p4Q2PZ37BLD_residual {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type} [Fintype ι] (Q P : H) (R : ι → H) (c : ι → ℝ)
    (decomp : Q = P+∑ i, c i • R i) (normal : ∀ i, ⟪P,R i⟫_ℝ = 0) :
    ⟪P,Q⟫_ℝ = ‖P‖^2 ∧ ‖Q‖^2 = ‖P‖^2+‖∑ i, c i • R i‖^2 := by
  have h : ⟪P,∑ i, c i • R i⟫_ℝ = 0 := by
    rw [inner_sum]
    simp only [inner_smul_right,normal,mul_zero,Finset.sum_const_zero]
  rw [decomp,inner_add_right,real_inner_self_eq_norm_sq,norm_add_sq_real,h,
    add_zero,mul_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem p4Q2PZ37BLD_pivot {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type} [Fintype ι] (D L : ι → H) (W : H)
    (diag : ∀ i, 0 < ⟪D i,L i⟫_ℝ)
    (sep : ∀ i j, i ≠ j → ⟪D i,L j⟫_ℝ = 0) (i : ι) :
    ⟪D i,W-∑ j, (⟪D j,W⟫_ℝ/⟪D j,L j⟫_ℝ) • L j⟫_ℝ = 0 := by
  rw [inner_sub_right,inner_sum]
  simp only [inner_smul_right]
  exact sub_eq_zero.mpr (p4Q2PZ37BLC_match (fun a b => ⟪D a,L b⟫_ℝ)
    (fun a => ⟪D a,W⟫_ℝ) diag sep i).symm

theorem p4Q2PZ37BLD_preserve {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type} (D : ι → H) (Z L : H)
    (matched : ∀ i, ⟪D i,Z⟫_ℝ = 0) (passive : ∀ i, ⟪D i,L⟫_ℝ = 0)
    (s : ℝ) (i : ι) : ⟪D i,Z+s • L⟫_ℝ = 0 := by
  rw [inner_add_right,inner_smul_right,matched,passive,mul_zero,add_zero]

theorem p4Q2PZ37BLD_split {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Z L : H) (hn : L ≠ 0) (s : ℝ) :
    ‖Z+s • L‖^2 = (‖Z‖^2-⟪Z,L⟫_ℝ^2/‖L‖^2)+
      (s*‖L‖^2+⟪Z,L⟫_ℝ)^2/‖L‖^2 := by
  rw [p4Q2PZ37BKZ_square]
  have n := norm_ne_zero_iff.mpr hn
  field_simp
  ring

theorem p4Q2PZ37BLD_descent {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    {ι : Type} [Fintype ι] (D : ι → H) (Z L : H) (Q P : J) (R : ι → J) (c : ι → ℝ)
    (decomp : Q = P+∑ i, c i • R i) (normal : ∀ i, ⟪P,R i⟫_ℝ = 0)
    (matched : ∀ i, ⟪D i,Z⟫_ℝ = 0)
    (response : ∀ i, ⟪D i,L⟫_ℝ = ⟪P,R i⟫_ℝ)
    (cross : ⟪Z,L⟫_ℝ = -⟪P,Q⟫_ℝ) (hp : P ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (∀ i, ⟪D i,Z+s • L⟫_ℝ = 0) ∧
      ‖Z+s • L‖^2 = ‖Z‖^2-‖P‖^4/‖L‖^2 ∧ ‖Z+s • L‖^2 < ‖Z‖^2 := by
  rw [(p4Q2PZ37BLD_residual Q P R c decomp normal).1] at cross
  have pos := norm_pos_iff.mpr hp
  have hn : L ≠ 0 := by
    intro e
    rw [e,inner_zero_right] at cross
    linarith only [cross,pow_pos pos 2]
  have hl := norm_pos_iff.mpr hn
  refine ⟨-⟪Z,L⟫_ℝ/‖L‖^2,div_pos (by rw [cross,neg_neg]; positivity) (by positivity),
    p4Q2PZ37BLD_preserve D Z L matched (fun i => (response i).trans (normal i)) _,?_⟩
  rw [p4Q2PZ37BKZ_cancel Z L hn,cross,neg_sq,← pow_mul]
  exact ⟨rfl,sub_lt_self _ (by positivity)⟩

theorem p4Q2PZ37BLD_gain (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V Z L S D : Obs) (ha : 0 < AbsX μ V) (e s P : ℝ) (hs : 0 < s)
    (step : ∀ U, s*|L U| ≤ e) (cap : ∀ U, |S U| ≤ 1)
    (hi : ∀ U, e ≤ Z U → S U = 1) (lo : ∀ U, Z U ≤ -e → S U = -1)
    (hd : ∀ U, 0 ≤ D U) (band : ∀ U, |Z U| < e → 1 ≤ D U)
    (ibp : (∫ U, S U*L U ∂μ) = -P)
    (small : 2*(∫ U, |L U| *D U ∂μ) < P)
    (hb : 0 < AbsX μ (Z+s • L)) {ι : Type} (F : ι → Obs)
    (matched : ∀ i, ⟪I2[μ] (F i),I2[μ] Z⟫_ℝ = 0)
    (passive : ∀ i, ⟪I2[μ] (F i),I2[μ] L⟫_ℝ = 0) :
    (∀ i, ⟪I2[μ] (F i),I2[μ] (Z+s • L)⟫_ℝ = 0) ∧
    (AbsX μ V)^2/AbsX μ Z < (AbsX μ V)^2/AbsX μ (Z+s • L) := by
  constructor
  · intro i
    rw [map_add,map_smul,inner_add_right,inner_smul_right,matched,passive,mul_zero,add_zero]
  exact p4Q2PZ37BLA_gain _ _ _ ha hb
    (p4Q2PZ37BLA_strict μ Z L S D e s P hs step cap hi lo hd band ibp small)

theorem p4Q2PZ37BLD_floor (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V Z L : Obs) (a t C s : ℝ) (ha : 0 < a) (ht : 0 < t) (hc : 0 < C)
    (hn : I2[μ] L ≠ 0) (hb : 0 < AbsX μ (Z+s • L))
    (low : a ≤ ∫ x, (V x)^2 ∂μ) (high : (∫ x, (V x)^4 ∂μ) ≤ t^2*a)
    (u v : ℝ)
    (res : ‖I2[μ] Z‖^2-⟪I2[μ] Z,I2[μ] L⟫_ℝ^2/‖I2[μ] L‖^2 ≤ u)
    (price : (s*‖I2[μ] L‖^2+⟪I2[μ] Z,I2[μ] L⟫_ℝ)^2 ≤ v*‖I2[μ] L‖^2)
    (budget : u+v ≤ C^2) :
    a^2/(t^2*C) ≤ (AbsX μ V)^2/AbsX μ (Z+s • L) := by
  refine p4Q2PZ37BLA_floor μ V _ t C a ht hc ha hb ?_ low high
  apply le_of_sq_le_sq _ hc.le
  rw [map_add,map_smul,p4Q2PZ37BLD_split _ _ hn]
  exact (add_le_add res ((div_le_iff₀ (pow_pos (norm_pos_iff.mpr hn) 2)).mpr price)).trans budget

theorem p4Q2PZ37BLD_barrier {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : Type} [Fintype ι] (Z M : H) (L : ι → H) (s : ι → ℝ) (a : ℝ)
    (energy : ⟪M,Z⟫_ℝ = -a) (fixed : ∀ i, ⟪M,L i⟫_ℝ = 0) :
    a ≤ ‖M‖*‖Z+∑ i, s i • L i‖ := by
  have k := abs_real_inner_le_norm M (Z+∑ i, s i • L i)
  rw [inner_add_right,inner_sum] at k
  simp only [energy,inner_smul_right,fixed,mul_zero,Finset.sum_const_zero,add_zero,abs_neg] at k
  exact (le_abs_self _).trans k

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_ibp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_quiet
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_axes
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_witness
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_noGain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_pivot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_preserve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_descent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_floor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLD_barrier
