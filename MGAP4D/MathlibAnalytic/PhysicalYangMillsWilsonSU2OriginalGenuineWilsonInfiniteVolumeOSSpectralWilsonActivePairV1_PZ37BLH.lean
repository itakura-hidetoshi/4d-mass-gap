import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSignedFieldV1_PZ37BLG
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

theorem p4Q2PZ37BLH_path {α : Type} (R : α → α → Prop) (x : ℕ → α)
    (N : ℕ) (edge : ∀ t < N, R (x t) (x (t+1))) (n : ℕ) (hn : n ≤ N) :
    Relation.ReflTransGen R (x 0) (x n) := by
  apply Classical.byContradiction
  intro bad
  have back : ∀ j : ℕ, j ≤ n → ¬ Relation.ReflTransGen R (x 0) (x (n-j)) := by
    intro j
    induction j with
    | zero => intro _; exact bad
    | succ j ih =>
      intro hj reach
      apply ih (by omega)
      have e := reach.tail (edge (n-(j+1)) (by omega))
      rw [show n-(j+1)+1 = n-j by omega] at e
      exact e
  have h := back n le_rfl
  rw [Nat.sub_self] at h
  exact h .refl

theorem p4Q2PZ37BLH_axis (N : ℕ) :
    ((Finset.range (2*N)).image EK).card = 2*N := by
  have inj : Function.Injective EK := by
    intro i j h
    have e := congrArg (fun x : IE => x.1 3) h
    simpa using e
  rw [Finset.card_image_of_injective _ inj,Finset.card_range]

theorem p4Q2PZ37BLH_pair {R : Type} [CommRing R] [Algebra ℝ R]
    (X Y : R →ₗ[ℝ] R) (I : R →ₗ[ℝ] ℝ) (H f : R)
    (dx : LawA[X]) (dy : LawA[Y]) (comm : X (Y H) = Y (X H))
    (ix : ∀ g, I (X g) = 0) (iy : ∀ g, I (Y g) = 0) :
    Y H * X H - X H * Y H = 0 ∧ I (Y H * X f - X H * Y f) = 0 := by
  constructor
  · ring
  have e : Y H * X f - X H * Y f = X (Y H*f) - Y (X H*f) := by
    rw [dx,dy,comm]
    ring
  rw [e,map_sub,ix,iy,sub_zero]

theorem p4Q2PZ37BLH_chain {R ι : Type} [CommRing R] [Algebra ℝ R]
    (s : Finset ι) (W : ι → R →ₗ[ℝ] R) (c : ι → ℝ)
    (I : R →ₗ[ℝ] ℝ) (H : R) (energy : ∀ i ∈ s, W i H = 0)
    (haar : ∀ i ∈ s, ∀ f, I (W i f) = 0) :
    (∑ i ∈ s, c i • W i) H = 0 ∧ ∀ f, I ((∑ i ∈ s, c i • W i) f) = 0 := by
  constructor
  · rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by simp [energy i hi]
  · intro f
    rw [LinearMap.sum_apply,map_sum]
    exact Finset.sum_eq_zero fun i hi => by simp [haar i hi f]

theorem p4Q2PZ37BLH_trim {R ι : Type} [AddCommGroup R] [Module ℝ R]
    (s t : Finset ι) (sub : t ⊆ s) (W : ι → R →ₗ[ℝ] R) (M : R)
    (quiet : ∀ i ∈ s, i ∉ t → W i M = 0)
    (quietV : ∀ i ∈ s, i ∉ t → W i ((∑ j ∈ s, W j) M) = 0) :
    (∑ j ∈ t, W j) M = (∑ j ∈ s, W j) M ∧
    (∑ j ∈ t, W j) ((∑ j ∈ t, W j) M) = (∑ j ∈ s, W j) ((∑ j ∈ s, W j) M) := by
  have h (f : R) (zero : ∀ i ∈ s, i ∉ t → W i f = 0) :
      (∑ j ∈ t, W j) f = (∑ j ∈ s, W j) f := by
    rw [LinearMap.sum_apply,LinearMap.sum_apply]
    exact Finset.sum_subset sub zero
  have a := h M quiet
  exact ⟨a,by rw [a]; exact h _ quietV⟩

theorem p4Q2PZ37BLH_cover {α β : Type} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (d : ℕ) (size : ∀ i ∈ s, (f i).card ≤ d) :
    (s.biUnion f).card ≤ s.card*d := by
  calc
    _ ≤ ∑ i ∈ s, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, d := Finset.sum_le_sum size
    _ = _ := by simp

theorem p4Q2PZ37BLH_two {α : Type} [DecidableEq α]
    (s : Finset α) (f g : α → Finset α) (d k : ℕ)
    (hf : ∀ i, (f i).card ≤ d) (hg : ∀ i, (g i).card ≤ k) :
    (((s.biUnion f).biUnion g).biUnion f).card ≤ s.card*d*k*d := by
  exact (p4Q2PZ37BLH_cover _ f d (fun i _ => hf i)).trans
    (Nat.mul_le_mul_right d ((p4Q2PZ37BLH_cover _ g k (fun i _ => hg i)).trans
      (Nat.mul_le_mul_right k (p4Q2PZ37BLH_cover _ f d (fun i _ => hf i)))))

theorem p4Q2PZ37BLH_blocks {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (R : ι → H) (B : ι → Finset ι) (b σ : ℝ)
    (size : ∀ i, ((B i).card : ℝ) ≤ b)
    (orth : ∀ i j, j ∉ B i → ⟪R i,R j⟫_ℝ = 0)
    (cap : ∀ i, ‖R i‖ ≤ σ) :
    ‖∑ i, R i‖^2 ≤ (Fintype.card ι : ℝ)*(b*σ^2) := by
  apply p4Q2PZ37BLE_gram
  intro i
  have bound (j : ι) : ⟪R i,R j⟫_ℝ ≤ σ^2 := by
    rw [pow_two]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (cap i) (cap j) (norm_nonneg _) ((norm_nonneg _).trans (cap i))))
  calc
    _ = ∑ j ∈ B i, ⟪R i,R j⟫_ℝ :=
      (Finset.sum_subset (Finset.subset_univ (B i)) (fun j _ hj => orth i j hj)).symm
    _ ≤ ∑ _j ∈ B i, σ^2 := Finset.sum_le_sum fun j _ => bound j
    _ = ((B i).card : ℝ)*σ^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (size i) (sq_nonneg _)

theorem p4Q2PZ37BLH_variance {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F M Y : H) (proj : ⟪F-M,M⟫_ℝ = 0) (cond : ⟪M-Y,Y⟫_ℝ = 0) :
    ‖M-Y‖^2 + ‖Y‖^2 + ‖F-M‖^2 = ‖F‖^2 := by
  have a := norm_add_sq_real (F-M) M
  have b := norm_add_sq_real (M-Y) Y
  rw [sub_add_cancel,proj] at a
  rw [sub_add_cancel,cond] at b
  linarith

theorem p4Q2PZ37BLH_jump (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (M V Z Y : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (vel : ∀ U s, HasDerivAt (fun r => M (T r U)) (V (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => V (T r U)) (Z (T s U)) s)
    (ha : 0 < AbsX μ V) (hb : 0 < AbsX μ Z) (fixed : ∀ t U, Y (T t U) = Y U) :
    (AbsX μ V)^2/AbsX μ Z ≤ 4*‖I2[μ] (M-Y)‖ := by
  have h := (p4Q2PZ37BKX_opt μ M V Z T ct mp start vel acc ha hb).trans
    (p4Q2PZ37BKY_move μ M Y _ (mp _) (fixed _))
  have e : (AbsX μ V)^2/(2*(AbsX μ Z)) = (AbsX μ V)^2/(AbsX μ Z)/2 := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [e] at h
  linarith only [h]

theorem p4Q2PZ37BLH_nogo {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (R : ι → H) (B : ι → Finset ι) (b σ L q : ℝ)
    (size : ∀ i, ((B i).card : ℝ) ≤ b)
    (orth : ∀ i j, j ∉ B i → ⟪R i,R j⟫_ℝ = 0)
    (cap : ∀ i, ‖R i‖ ≤ σ) (Y : H) (dec : L • Y = ∑ i, R i)
    (hq : 0 ≤ q) (bound : q ≤ 4*‖Y‖) :
    L^2*q^2 ≤ 16*(Fintype.card ι : ℝ)*b*σ^2 := by
  have h := p4Q2PZ37BLH_blocks R B b σ size orth cap
  rw [← dec,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq bound 2) (sq_nonneg L)
  linarith only [k,h]

theorem p4Q2PZ37BLH_diagonal {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (M : H) (V T : ι → H)
    (ibp : ∀ i, ⟪M,T i⟫_ℝ = -‖V i‖^2) :
    (∑ i, ‖V i‖^2) ≤ ‖M‖*‖∑ i, T i‖ := by
  have h := abs_real_inner_le_norm M (∑ i, T i)
  rw [inner_sum] at h
  simp only [ibp,Finset.sum_neg_distrib,abs_neg] at h
  exact (le_abs_self _).trans h

theorem p4Q2PZ37BLH_zero {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (M : H) (V T : ι → H)
    (ibp : ∀ i, ⟪M,T i⟫_ℝ = -‖V i‖^2) (zero : ∑ i, T i = 0) (i : ι) : V i = 0 := by
  have h := p4Q2PZ37BLH_diagonal M V T ibp
  rw [zero,norm_zero,mul_zero] at h
  by_contra ne
  exact (not_lt_of_ge h) (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.mpr ne) 2⟩)

theorem p4Q2PZ37BLH_residual {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M Y T : H) (S D K : ℝ) (hD : 0 < D) (hK : 0 < K)
    (energy : S^2 ≤ -⟪M,T⟫_ℝ) (fix : ⟪Y,T⟫_ℝ = 0) (cost : ‖T‖ ≤ K*D) :
    S^2/(K*D) ≤ ‖M-Y‖ := by
  apply (div_le_iff₀ (mul_pos hK hD)).mpr
  have h := abs_real_inner_le_norm (M-Y) T
  rw [inner_sub_left,fix,sub_zero] at h
  exact energy.trans ((neg_le_abs _).trans (h.trans (mul_le_mul_of_nonneg_left cost (norm_nonneg _))))

theorem p4Q2PZ37BLH_volume (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (E : Finset IE) (F : Obs) (q : ℝ) (hq : 0 ≤ q) (need : NeedY[μ] E F q)
    (N r : ℕ) (hn : 0 < N)
    (Y : (Fin 3 → ℕ) → ℕ → Obs) (m σ : ℝ)
    (val : ∀ u ∈ CubeA r, ∀ i U, Y u i U = (WilsonX (Face (CellZ u i)) U-m)/σ)
    (unit : ∀ u ∈ CubeA r, ∀ i < N, ‖I2[μ] (Y u i)‖ ≤ 1)
    (scale : 18432*(r:ℝ) ≤ (N:ℝ)*q^2) (width : (N:ℝ)*q^2 ≤ 36864*(r:ℝ))
    (err : ∀ u ∈ CubeA r, (N:ℝ)^2*‖I2[μ] (F-(N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, Y u i))‖^2 ≤
      288*(r:ℝ)*N)
    (s : Finset IE) (f g : IE → Finset IE) (d k : ℕ)
    (hf : ∀ i, (f i).card ≤ d) (hg : ∀ i, (g i).card ≤ k)
    (sub : E ⊆ ((s.biUnion f).biUnion g).biUnion f) :
    (N:ℝ)^4*q^7 ≤ 8*36864^3*((s.card:ℝ)*d*k*d) := by
  have a := p4Q2PZ37BLA_quartic μ E F q hq need N r hn Y m σ val unit scale width err
  have h := (Finset.card_le_card sub).trans (p4Q2PZ37BLH_two s f g d k hf hg)
  have e : (E.card:ℝ) ≤ (s.card:ℝ)*d*k*d := by exact_mod_cast h
  exact a.trans (mul_le_mul_of_nonneg_left e (by positivity))

theorem p4Q2PZ37BLH_floor (S D A B d : ℝ) (hd : 0 < D) (hb : 0 < B)
    (mass : 200*d*D ≤ S^2) (choice : S^2/(2*D) ≤ A^2/B) :
    100*d*B ≤ A^2 := by
  apply (le_div_iff₀ hb).mp
  refine le_trans ?_ choice
  apply (le_div_iff₀ (show 0 < 2*D by positivity)).mpr
  linarith only [mass]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_axis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_trim
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_cover
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_two
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_blocks
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_jump
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_nogo
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_diagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_volume
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLH_floor
