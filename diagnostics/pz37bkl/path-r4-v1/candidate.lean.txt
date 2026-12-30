import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConnectedBeltV1_PZ37BKK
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
theorem p4Q2PZ37BKL_move (n r : ℕ) :
    ZL n r + Un 3 = ZL (n+1) r ∧ ZL n r + Un 2 = ZL n (r+1) := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [integerHypercubicUnit]

theorem p4Q2PZ37BKL_grid : Function.Injective EL := by
  rintro ⟨n,r⟩ ⟨m,t⟩ h
  apply Classical.byContradiction
  intro collision
  have a := congrArg (fun e : IE => e.1 3) h
  have b := congrArg (fun e : IE => e.1 2) h
  change (n:ℤ)+0 = (m:ℤ)+0 at a
  change 0+(r:ℤ) = 0+(t:ℤ) at b
  exact collision (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem p4Q2PZ37BKL_mem (N W n r : ℕ) (hn : n < 2*N) (hr : r < W) :
    EL (n,r) ∈ StripL N W := by
  exact Finset.mem_image.mpr ⟨(n,r),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hn,Finset.mem_range.mpr hr⟩,rfl⟩

theorem p4Q2PZ37BKL_strip (N W : ℕ) (hw : 0 < W) :
    (StripL N W).card = 2*N*W ∧ (∀ i < N, IR (PJ i) 0 ∈ StripL N W) ∧
    ∀ e ∈ StripL N W, Relation.ReflTransGen (StepK (StripL N W)) (EL (0,0)) e := by
  have row (n : ℕ) (hn : n < 2*N) :
      Relation.ReflTransGen (StepK (StripL N W)) (EL (0,0)) (EL (n,0)) := by
    induction n with
    | zero => exact .refl
    | succ n ih =>
      refine (ih (by omega)).tail ⟨p4Q2PZ37BKL_mem N W n 0 (by omega) hw,
        p4Q2PZ37BKL_mem N W _ _ hn hw,CutL n 0,0,2,rfl,?_⟩
      exact congrArg (fun z : Site => ((z,1) : IE)) (p4Q2PZ37BKL_move n 0).1
  have all (n r : ℕ) (hn : n < 2*N) (hr : r < W) :
      Relation.ReflTransGen (StepK (StripL N W)) (EL (0,0)) (EL (n,r)) := by
    induction r with
    | zero => exact row n hn
    | succ r ih =>
      refine (ih (by omega)).tail ⟨p4Q2PZ37BKL_mem N W n r hn (by omega),
        p4Q2PZ37BKL_mem N W _ _ hn hr,BaseF (ZL n r),0,2,rfl,?_⟩
      exact congrArg (fun z : Site => ((z,1) : IE)) (p4Q2PZ37BKL_move n r).2
  refine ⟨?_,?_,?_⟩
  · rw [Finset.card_image_of_injective _ p4Q2PZ37BKL_grid,Finset.card_product,
      Finset.card_range,Finset.card_range]
  · intro i hi
    have z : Axis 2 0 = 0 := by funext j; simp
    have e : EL (2*i,0) = IR (PJ i) 0 := by
      change ((Axis 3 (2*i)+Axis 2 0,1) : IE) = (Axis 3 (2*i),1)
      rw [z,add_zero]
    exact e ▸ p4Q2PZ37BKL_mem N W (2*i) 0 (by omega) hw
  · intro e he
    obtain ⟨⟨n,r⟩,h,rfl⟩ := Finset.mem_image.mp he
    exact all n r (Finset.mem_range.mp (Finset.mem_product.mp h).1)
      (Finset.mem_range.mp (Finset.mem_product.mp h).2)

theorem p4Q2PZ37BKL_cut (n W : ℕ) :
    (CrossL n W).card = W ∧ ∀ r < W, IR (CutL n r) 0 = EL (n,r) ∧
      IR (CutL n r) 2 = EL (n+1,r) := by
  have inj : Function.Injective (CutL n) := by
    intro r t e
    have a : EL (n,r) = EL (n,t) := congrArg (fun p : IP => IR p 0) e
    exact congrArg Prod.snd (p4Q2PZ37BKL_grid a)
  rw [Finset.card_image_of_injective _ inj,Finset.card_range]
  exact ⟨rfl,fun r _ => ⟨rfl,congrArg (fun z : Site => ((z,1) : IE)) (p4Q2PZ37BKL_move n r).1⟩⟩

theorem p4Q2PZ37BKL_horizon (p : IP) (i j : Fin 4) :
    (IR p i).1 3 ≤ (IR p j).1 3 + 1 := by
  have a := p4Q2PZ37BKJ_height p i
  have h := p4Q2PZ37BKJ_height p j
  omega

theorem p4Q2PZ37BKL_weight (n W : ℕ) (U : Cfg) (β : ℝ) :
    Real.exp (-(W*|β|)) ≤ Real.exp (β*(∑ p ∈ CrossL n W, chi (IH U p))) ∧
    Real.exp (β*(∑ p ∈ CrossL n W, chi (IH U p))) ≤ Real.exp (W*|β|) := by
  have a : |∑ p ∈ CrossL n W, chi (IH U p)| ≤ (W:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _p ∈ CrossL n W, (1:ℝ) := Finset.sum_le_sum fun _ _ => p4Q2PZ37AWJ_char_abs _
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,(p4Q2PZ37BKL_cut n W).1,mul_one]
  rw [Real.exp_le_exp,Real.exp_le_exp,← abs_le,abs_mul,mul_comm (W:ℝ)]
  exact mul_le_mul_of_nonneg_left a (abs_nonneg _)


theorem p4Q2PZ37BKL_factor (b l r : ℝ) (n W : ℕ) (U : Cfg) :
    Real.exp (b*(l+r+∑ p ∈ CrossL n W, chi (IH U p))) =
      Real.exp (b*l)*Real.exp (b*r)*Real.exp (b*(∑ p ∈ CrossL n W, chi (IH U p))) := by
  rw [mul_add,mul_add,Real.exp_add,Real.exp_add]

theorem p4Q2PZ37BKL_compare {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : Ω → ℝ) (t : ℝ) (hw : ∀ x, Real.exp (-t) ≤ w x ∧ w x ≤ Real.exp t)
    (f : Ω → ℝ) (V A m z : ℝ)
    (hi : ∀ c : ℝ, Integrable (fun x => (f x-c)^2) μ ∧
      Integrable (fun x => w x*(f x-c)^2) μ)
    (lo : ∀ c : ℝ, V ≤ ∫ x, (f x-c)^2 ∂μ)
    (up : ∀ c : ℝ, A ≤ ∫ x, w x*(f x-c)^2 ∂μ)
    (hm : (∫ x, (f x-m)^2 ∂μ) = V)
    (hz : (∫ x, w x*(f x-z)^2 ∂μ) = A) :
    Real.exp (-t)*V ≤ A ∧ A ≤ Real.exp t*V := by
  constructor
  · refine (mul_le_mul_of_nonneg_left (lo z) (Real.exp_pos _).le).trans ?_
    rw [← integral_const_mul,← hz]
    exact integral_mono ((hi z).1.const_mul _) (hi z).2
      (fun x => mul_le_mul_of_nonneg_right (hw x).1 (sq_nonneg _))
  · refine (up m).trans ?_
    rw [← hm,← integral_const_mul]
    exact integral_mono (hi m).2 ((hi m).1.const_mul _)
      (fun x => mul_le_mul_of_nonneg_right (hw x).2 (sq_nonneg _))

theorem p4Q2PZ37BKL_rate (t : ℝ) (ht : 0 ≤ t) : 0 ≤ RateL t ∧ RateL t < 1 := by
  have p := Real.exp_pos (2*t)
  have h := Real.one_le_exp_iff.mpr (show 0 ≤ 2*t by linarith)
  exact ⟨div_nonneg (sub_nonneg.mpr h) (by linarith),
    (div_lt_one (by linarith : 0 < Real.exp (2*t)+1)).mpr (by linarith)⟩

theorem p4Q2PZ37BKL_correlation (t V R D : ℝ)
    (plus : Real.exp (-t)*V ≤ D+R ∧ D+R ≤ Real.exp t*V)
    (minus : Real.exp (-t)*V ≤ D-R ∧ D-R ≤ Real.exp t*V) :
    |R| ≤ RateL t * D := by
  have aux (x : ℝ) (l : Real.exp (-t)*V ≤ D-x) (u : D+x ≤ Real.exp t*V) :
      x ≤ RateL t * D := by
    have a := mul_le_mul_of_nonneg_left l (Real.exp_pos (2*t)).le
    rw [← mul_assoc,← Real.exp_add,show 2*t + -t = t by ring] at a
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < Real.exp (2*t)+1)).mpr
    linarith only [u,a]
  rw [abs_le]
  exact ⟨neg_le.mp (aux (-R) (by simpa using plus.1) (by simpa [sub_eq_add_neg] using minus.2)),
    aux R minus.1 plus.2⟩

theorem p4Q2PZ37BKL_chain {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (q : ℝ) (hq : 0 ≤ q) (X : ℕ → H)
    (proj : ∀ n, ⟪X n,X (n+1)⟫_ℝ = ‖X (n+1)‖^2)
    (cut : ∀ n, |⟪X n,X (n+1)⟫_ℝ| ≤ q*‖X n‖*‖X (n+1)‖) (n : ℕ) :
    ‖X n‖ ≤ q^n*‖X 0‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := cut n
    rw [proj,abs_of_nonneg (sq_nonneg _),sq] at a
    have h : ‖X (n+1)‖ ≤ q*‖X n‖ := by
      by_cases e : X (n+1) = 0
      · rw [e,norm_zero]; positivity
      exact le_of_mul_le_mul_right a (norm_pos_iff.mpr e)
    exact h.trans ((mul_le_mul_of_nonneg_left ih hq).trans_eq (by rw [pow_succ']; ring))

theorem p4Q2PZ37BKL_row (t : ℝ) (ht : 0 ≤ t) (N i : ℕ) :
    (∑ j ∈ Finset.range N, GramL (RateL t) i j) ≤
      (Real.exp (2*t)+(Real.exp (2*t))⁻¹)/2 := by
  let q := (RateL t)^2
  let w := fun i : ℤ => q ^ i.natAbs
  have r := p4Q2PZ37BKL_rate t ht
  have hq : q < 1 := by unfold q; nlinarith [r.1,r.2]
  have geo := hasSum_geometric_of_lt_one (sq_nonneg (RateL t)) hq
  have a : HasSum (fun n : ℕ => w n) ((1-q)⁻¹) := by simpa [w,q] using geo
  have b : HasSum (fun n : ℕ => w (- (n : ℤ))) ((1-q)⁻¹) := by simpa [w,q] using geo
  have hs : HasSum w ((1-q)⁻¹ + (1-q)⁻¹ - 1) := by
    have u := HasSum.of_nat_of_neg (f := w) a b
    simpa only [show w 0 = 1 by simp [w]] using u
  let f := fun j : ℕ => (j:ℤ)-(i:ℤ)
  have inj : Function.Injective f := by intro j k h; unfold f at h; omega
  have hp (k : ℤ) : 0 ≤ w k := pow_nonneg (sq_nonneg _) _
  have le := (hs.summable.sum_le_tsum ((Finset.range N).image f) (fun k _ => hp k)).trans_eq hs.tsum_eq
  rw [Finset.sum_image inj.injOn] at le
  refine le.trans_eq ?_
  have nz : 1-q ≠ 0 := sub_ne_zero.mpr hq.ne'
  have e := Real.exp_pos (2*t)
  field_simp
  unfold q
  field_simp
  ring

theorem p4Q2PZ37BKL_sum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (X : ℕ → H)
    (cov : ∀ i < N, ∀ j < N, ⟪X i,X j⟫_ℝ ≤ GramL (RateL t) i j) :
    ‖∑ i ∈ Finset.range N, X i‖^2 ≤ N*((Real.exp (2*t)+(Real.exp (2*t))⁻¹)/2) := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  calc
    _ ≤ ∑ _i ∈ Finset.range N, (Real.exp (2*t)+(Real.exp (2*t))⁻¹)/2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [inner_sum]
      exact (Finset.sum_le_sum fun j hj => cov i (Finset.mem_range.mp hi) j
        (Finset.mem_range.mp hj)).trans (p4Q2PZ37BKL_row t ht N i)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem p4Q2PZ37BKL_obstruction (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (N W : ℕ) (hn : 0 < N)
    (T : Cfg → Cfg) (ht : GoodV (StripL N W) T) (inv : Function.Involutive T)
    (F : Obs) (X : ℕ → Obs)
    (same : ∀ U, F (T U)-(∑ i ∈ Finset.range N, X i) (T U) = F U-(∑ i ∈ Finset.range N, X i) U)
    (cov : ∀ i < N, ∀ j < N, ⟪I2[μ] (X i),I2[μ] (X j)⟫_ℝ ≤ GramL (RateL (W*|b|)) i j)
    (K d : ℝ) (hk : 0 < K) (hd : 0 < d)
    (up : ∀ U, RatioX b (StripL N W) T U ≤ K)
    (gain : 4*d*K*N ≤ (∫ U, F (T U) ∂μ) - (∫ U, F U ∂μ)) :
    64*d^2*N ≤ (Real.exp (2*(W*|b|))+(Real.exp (2*(W*|b|)))⁻¹)/2 := by
  rw [p4Q2PZ37BKK_residual μ T ht.1 F _ same] at gain
  have a := (pow_le_pow_left₀ (by positivity) gain 2).trans
    (p4Q2PZ37BKK_drift b μ hi _ T ht inv _ K up)
  rw [map_sum] at a
  have h := a.trans ((mul_le_mul_of_nonneg_left (show K-1 ≤ K^2/4 by nlinarith only [sq_nonneg (K-2)])
    (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
      (p4Q2PZ37BKL_sum (W*|b|) (by positivity) N (fun i => I2[μ] (X i)) cov) (by positivity)))
  apply le_of_mul_le_mul_right _ (show 0 < K^2*(N:ℝ) by positivity)
  linarith only [h]

theorem p4Q2PZ37BKL_width (t x : ℝ) (ht : 0 ≤ t) (hx : 0 < x)
    (h : x ≤ (Real.exp (2*t)+(Real.exp (2*t))⁻¹)/2) : Real.log x ≤ 2*t := by
  apply (Real.log_le_iff_le_exp hx).mpr
  have e := Real.exp_le_exp.mpr (show -(2*t) ≤ 2*t by linarith)
  rw [Real.exp_neg] at e
  linarith

theorem p4Q2PZ37BKL_turn (w q x v : G) (c s : ℝ) (unit : c^2+s^2 = 1)
    (h : QL w q c s) :
    chi (TurnL q x*v) = (1-2*s^2)*chi (x*v)+2*c*s*chi (x*v*w) := by
  have a := p4Q2PZ37BKK_square q (x*v)
  have e : chi (x*v*q) = c*chi (x*v)+s*chi (x*v*w) := by
    rw [p4Q2PZ37BJY_cyc (x*v) q,h.2]
  rw [h.1,e] at a
  rw [mul_assoc q (q*x) v,mul_assoc q x v,p4Q2PZ37BJY_cyc q,
    mul_assoc q (x*v) q,p4Q2PZ37BJY_cyc q ((x*v)*q)]
  linear_combination a + 2*chi (x*v)*unit

theorem p4Q2PZ37BKL_local (v : Ix → G) (x : G) (c s : ℝ) (unit : c^2+s^2 = 1) :
    ∃ w q : G, QL w q c s ∧ Pot v (TurnL q x) = (1-2*s^2)*Pot v x := by
  obtain ⟨u,h⟩ := p4Q2PZ37BHA_axis v
  obtain ⟨w,hw,perp⟩ := p4Q2PZ37BKK_perp (x*u)
  obtain ⟨q,_,e⟩ := p4Q2PZ37BKI_axis w hw c s unit
  have cq : chi q = c := by simpa only [mul_one,one_mul,p4Q2PZ37BHA_one,hw,mul_zero,add_zero] using e 1
  refine ⟨w,q,⟨cq,e⟩,?_⟩
  rw [h,h,p4Q2PZ37BKL_turn w q x u c s unit ⟨cq,e⟩,perp]
  ring

theorem p4Q2PZ37BKL_simultaneous (D : Finset IE) (U : Cfg) (c s : ℝ) (unit : c^2+s^2 = 1) :
    ∃ T : Cfg → Cfg, GoodV D T ∧ Function.Involutive T ∧
      ∀ e ∈ D, ∃ (p : Ix → IP) (j : Ix → Fin 4) (w q : G),
        Chart e p j ∧ QL w q c s ∧ T U e = TurnL q (U e) ∧
        Pot (Six U p j) (T U e) = (1-2*s^2)*Pot (Six U p j) (U e) := by
  choose p j chart using p4Q2PZ37BGL_chart
  choose w q ok using fun e : IE => p4Q2PZ37BKL_local (Six U (p e) (j e)) (U e) c s unit
  let b := fun _ : Cfg => fun e : IE => q e * U e
  obtain ⟨ht,inv,_⟩ := p4Q2PZ37BKJ_block D b (fun _ => continuous_const) (fun _ _ _ => rfl)
  refine ⟨_,ht,inv,fun e he => ⟨p e,j e,w e,q e,chart e,(ok e).1,?_⟩⟩
  have eq : RflJ D b U e = TurnL (q e) (U e) := by
    change (if e ∈ D then b U e * (U e)⁻¹ * b U e else U e) = q e * (q e * U e)
    rw [if_pos he]
    unfold b
    group
  exact ⟨eq,by rw [eq]; exact (ok e).2⟩

theorem p4Q2PZ37BKL_reverse (r u x B y D : G) (c s : ℝ) (unit : c^2+s^2 = 1)
    (h : QL u r c s) :
    chi (x*B*(TurnL r y)⁻¹*D) =
      (1-2*s^2)*chi (x*B*y⁻¹*D)+2*c*s*chi (y*(B⁻¹*x⁻¹*D⁻¹)*u) := by
  have flip (z : G) : chi (x*B*z⁻¹*D) = chi (z*(B⁻¹*x⁻¹*D⁻¹)) := by
    rw [← p4Q2PZ37BGH_inv (x*B*z⁻¹*D),
      show (x*B*z⁻¹*D)⁻¹ = D⁻¹*(z*(B⁻¹*x⁻¹)) by group,
      p4Q2PZ37BJY_cyc D⁻¹,mul_assoc z]
  rw [flip,flip y,p4Q2PZ37BKL_turn u r y _ c s unit h]

theorem p4Q2PZ37BKL_cross (w q u r x B y D : G) (c s : ℝ) (unit : c^2+s^2 = 1)
    (h : QL w q c s) (k : QL u r c s) :
    |chi (TurnL q x*B*(TurnL r y)⁻¹*D)-chi (TurnL q x*B*y⁻¹*D)-
      chi (x*B*(TurnL r y)⁻¹*D)+chi (x*B*y⁻¹*D)| ≤ 8*s^2 := by
  have left (z : G) : chi (TurnL q x*B*z⁻¹*D) =
      (1-2*s^2)*chi (x*B*z⁻¹*D)+2*c*s*chi (x*B*z⁻¹*(D*w)) := by
    simpa only [mul_assoc] using p4Q2PZ37BKL_turn w q x (B*z⁻¹*D) c s unit h
  rw [left,left y,p4Q2PZ37BKL_reverse r u x B y D c s unit k,
    p4Q2PZ37BKL_reverse r u x B y (D*w) c s unit k]
  have aux (a b d e : G) :
      |s^2*chi a-s*c*(chi b+chi d)+c^2*chi e| ≤ 2 := by
    have est (t : ℝ) (z : G) : |t*chi z| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (p4Q2PZ37AWJ_char_abs z)
    have sc : 2*|s*c| ≤ 1 := by
      rw [abs_mul]
      nlinarith only [unit,sq_abs s,sq_abs c,sq_nonneg (|s|-|c|)]
    rw [mul_add,sub_add_eq_sub_sub]
    refine (abs_add_le _ _).trans ?_
    have a1 := est (s^2) a
    have a2 := est (c^2) e
    rw [abs_of_nonneg (sq_nonneg s)] at a1
    rw [abs_of_nonneg (sq_nonneg c)] at a2
    have tri (u v : ℝ) : |u-v| ≤ |u|+|v| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le u (-v)
    linarith only [a1,a2,est (s*c) b,est (s*c) d,sc,unit,
      tri (s^2*chi a) (s*c*chi b),tri (s^2*chi a-s*c*chi b) (s*c*chi d)]
  have bound (a b d e : G) :
      |4*s^2*(s^2*chi a-s*c*(chi b+chi d)+c^2*chi e)| ≤ 8*s^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*s^2)]
    exact (mul_le_mul_of_nonneg_left (aux a b d e) (by positivity : 0 ≤ 4*s^2)).trans_eq (by ring)
  refine le_trans (le_of_eq (congrArg (fun t : ℝ => |t|) ?_))
    (bound (x*B*y⁻¹*D) (x*B*y⁻¹*(D*w)) (y*(B⁻¹*x⁻¹*D⁻¹)*u) (y*(B⁻¹*x⁻¹*(D*w)⁻¹)*u))
  ring

theorem p4Q2PZ37BKL_alignment (a m B : ℝ) (ha : a ≤ B) (hb : 0 ≤ B)
    (sign : 0 ≤ a*m) : Real.exp (-B)*(a*m) ≤ (1-Real.exp (-a))*m := by
  have t := Real.add_one_le_exp a
  have u := Real.add_one_le_exp (-a)
  rcases lt_trichotomy a 0 with h|h|h
  · have hm : m ≤ 0 := by nlinarith
    have e := Real.exp_le_one_iff.mpr (show -B ≤ 0 by linarith)
    refine (mul_le_of_le_one_left sign e).trans ?_
    exact mul_le_mul_of_nonpos_right (by linarith) hm
  · simp [h]
  · have hm : 0 ≤ m := by nlinarith
    have e := Real.exp_le_exp.mpr (neg_le_neg ha)
    refine (mul_le_mul_of_nonneg_right e sign).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hm
    have j := mul_le_mul_of_nonneg_left t (Real.exp_pos (-a)).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at j
    linarith

theorem p4Q2PZ37BKL_gain {ι : Type} (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (F M : Obs) (X : ℕ → Obs) (N : ℕ) (hn : 0 < N) (m σ : ℝ)
    (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖^2 ≤ 1)
    (splitF : F-M = (N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, (X i-CJ b i (X i))))
    (K : ℝ) (up : ∀ U, RatioX b D T U ≤ K)
    (center : (∫ U, F U ∂μ) = 0) (s : Finset ι) (w cost : ι → ℝ) (H : ι → Obs)
    (B : Obs) (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1)
    (L J bad d err : ℝ) (hj : 0 < J) (he : 0 ≤ err)
    (budget : (∑ i ∈ s, w i*(cost i + Real.log (w i))) ≤ L)
    (piece : ∀ i ∈ s, Real.exp (-(cost i)) ≤ ∫ U, H i U ∂μ)
    (overlap : ∀ U, (∑ i ∈ s, H i U) ≤ J*((1-RatioX b D T U)*(M (T U)-M U))+B U)
    (loss : (∫ U, B U ∂μ) ≤ bad)
    (scale : (K-1)/N ≤ err^2) (margin : 2*J*(4*d*K+err)+bad ≤ Real.exp (-L)) :
    4*d*K ≤ ∫ U, F (T U) ∂μ := by
  have cr := (p4Q2PZ37BGX_ratio b D T ht.1).1
  let P : Obs := ⟨fun U => (1-RatioX b D T U)*(M (T U)-M U),
    (continuous_const.sub cr).mul ((M.continuous.comp ht.1).sub M.continuous)⟩
  have cover := p4Q2PZ37BKK_entropy μ s w cost H B P pos prob L J bad budget piece overlap loss
  have pair : (∫ U, P U ∂μ) = 2*((∫ U, M (T U) ∂μ) - (∫ U, M U ∂μ)) :=
    p4Q2PZ37BKK_pair b μ hi D T ht inv M
  rw [pair] at cover
  have noise := p4Q2PZ37BKK_response b μ hi D T ht inv F M X N hn m σ val unit splitF K up
  rw [center,sub_zero] at noise
  exact p4Q2PZ37BKK_gain _ _ K d L J bad err N hj he cover noise scale margin

theorem p4Q2PZ37BKL_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (width : ℕ) (b : ℝ) (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : Cfg → Cfg)
    (ht : GoodV (StripL N width) T) (inv : Function.Involutive T)
    (K d : ℝ) (hk0 : 0 < K) (hd : 0 < d)
    (up : ∀ U, RatioX b (StripL N width) T U ≤ K)
    (gain : 4*d*K ≤ ∫ U, F (T U) ∂μ)
    (k : ℕ) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v) (cap : v ≤ 16*d^2)
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd' : 0 < δ) (span : δ ≤ 4*a*k)
    (V : Submodule ℝ H) (dense : Dense (V : Set H)) (tiny : c*a ≤ 1)
    (localGap : ∀ x ∈ V, ‖x‖ = 1 → c*a ≤ 1-‖(A^2) x‖^2) :
    v/2*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2 ∧
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b (StripL N width) T ht.1
  have h := p4Q2PZ37BGX_change b μ hi (StripL N width) T ht.1 ht.2
    (⟨fun U => F (T U),F.continuous.comp ht.1⟩ : Obs)
  change (∫ U, F (T (T U))*RatioX b (StripL N width) T U ∂μ) = ∫ U, F (T U) ∂μ at h
  simp only [inv _] at h
  exact p4Q2PZ37BKJ_joint μ A hnorm y unit N hn m σ F f shape one gram
    ⟨_,cr⟩ K d hk0 hd (fun U => (pr U).le) up (gain.trans_eq h.symm)
    k hk v hv cap short W err tail small a c δ ha hc hd' span V dense tiny localGap

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_move
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_grid
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_strip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_horizon
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_compare
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_correlation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_chain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_sum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_obstruction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_width
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_turn
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_simultaneous
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_reverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_cross
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_alignment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKL_joint
