import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonStripV1_PZ37BKL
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
theorem p4Q2PZ37BKM_layer (N W : ℕ) (e : IE) (h : e ∈ StripL N W) :
    e.2 = 1 ∧ ∃ r < W, ∃ n : ℕ, e.1 3 = (n:ℤ) ∧ e.1 = ZL n r := by
  apply Classical.byContradiction
  intro no
  obtain ⟨⟨n,r⟩,a,rfl⟩ := Finset.mem_image.mp h
  apply no
  exact ⟨rfl,r,Finset.mem_range.mp (Finset.mem_product.mp a).2,n,by simp,rfl⟩

theorem p4Q2PZ37BKM_bridge (p : IP) (i j : Fin 4)
    (a : (IR p i).2 = 1) (b : (IR p j).2 = 1)
    (h : (IR p i).1 3 < (IR p j).1 3) :
    (IR p i).1 = p.1 ∧ p.2.1 = (1,3) := by
  have lt : p.2.1.1 < p.2.1.2 := p.2.2
  have lo := p4Q2PZ37BKJ_height p i
  have hi := p4Q2PZ37BKJ_height p j
  have step : (IR p j).1 3 = p.1 3 + 1 := by omega
  have axes : p.2.1 = (1,3) := by
    apply Classical.byContradiction
    intro no
    fin_cases j
    · change p.1 3 = p.1 3 + 1 at step
      omega
    · change p.2.1.2 = 1 at b
      change p.1 3 + (if (3 : Fin 4) = p.2.1.1 then 1 else 0) = p.1 3 + 1 at step
      split at step
      · rename_i h3
        rw [← h3,b] at lt
        exact (by decide : ¬(3 : Fin 4) < 1) lt
      · omega
    · change p.2.1.1 = 1 at b
      change p.1 3 + (if (3 : Fin 4) = p.2.1.2 then 1 else 0) = p.1 3 + 1 at step
      split at step
      · rename_i h3
        exact no (Prod.ext b h3.symm)
      · omega
    · change p.1 3 = p.1 3 + 1 at step
      omega
  refine ⟨?_,axes⟩
  have ax : p.2.1.2 = 3 := congrArg Prod.snd axes
  fin_cases i
  · rfl
  · change p.2.1.2 = 1 at a
    exact False.elim ((by decide : (3 : Fin 4) ≠ 1) (ax.symm.trans a))
  · change p.1 3 + (if (3 : Fin 4) = p.2.1.2 then 1 else 0) < (IR p j).1 3 at h
    rw [if_pos ax.symm] at h
    omega
  · rfl

theorem p4Q2PZ37BKM_cut (N W n : ℕ) (hn : n < 2*N) :
    CrossL n W ⊆ Inc (LeftM (StripL N W) n) ∧
    ∀ p ∈ Inc (LeftM (StripL N W) n) \ CrossL n W, ∀ j : Fin 4,
      IR p j ∈ StripL N W → IR p j ∈ LeftM (StripL N W) n := by
  constructor
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    refine (p4Q2PZ37AYE_incident_mem _ _).mpr ⟨EL (n,r),Finset.mem_filter.mpr
      ⟨p4Q2PZ37BKL_mem N W n r hn (Finset.mem_range.mp hr),?_⟩,0,rfl⟩
    simp
  · intro p hp j hj
    obtain ⟨inc,no⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨e,he,i,hit⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp inc
    subst e
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hj,?_⟩
    by_contra! gt
    obtain ⟨a,r,hr,m,hm,eq⟩ := p4Q2PZ37BKM_layer N W _ mem
    obtain ⟨base,ax⟩ := p4Q2PZ37BKM_bridge p i j a (p4Q2PZ37BKM_layer N W _ hj).1 (by omega)
    have h := p4Q2PZ37BKL_horizon p j i
    have mn : m = n := by omega
    subst m
    exact no (Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr hr,
      Prod.ext (eq.symm.trans base) (Subtype.ext ax.symm)⟩)

theorem p4Q2PZ37BKM_markov (b : ℝ) (D : Finset IE) (n : ℕ) (X : Obs)
    (own : OwnK D (LeftM D n) X) : OwnK D (LeftM D (n+1)) (CK b (LeftM D n) X) := by
  intro U V off onL
  let C := LeftM D n
  have eq (x : ↥C → G) (e : IE) (h : e ∉ D ∨ e ∈ LeftM D (n+1)) :
      Patch C U x e = Patch C V x e := by
    by_cases t : e ∈ C
    · simp only [p4Q2PZ37AYF_patch,dif_pos t]
    have a : U e = V e := h.elim (off e) (onL e)
    simp only [p4Q2PZ37AYF_patch,dif_neg t,a]
  have val (x : ↥C → G) : X (Patch C U x) = X (Patch C V x) := by
    refine own _ _ (fun e he => eq x e (Or.inl he)) (fun e he => eq x e (Or.inr ?_))
    obtain ⟨m,l⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨m,by omega⟩
  have wt (x : ↥C → G) : IW b C (Patch C U x) = IW b C (Patch C V x) := by
    have a : ActK (Inc C) (Patch C U x) = ActK (Inc C) (Patch C V x) := by
      unfold p4Q2PZ37AYE_action
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨e,he,i,hit⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
      subst e
      have l := (Finset.mem_filter.mp he).2
      have h (k : Fin 4) : Patch C U x (IR p k) = Patch C V x (IR p k) := by
        apply eq
        by_cases m : IR p k ∈ D
        · have z := p4Q2PZ37BKL_horizon p k i
          exact Or.inr (Finset.mem_filter.mpr ⟨m,by omega⟩)
        exact Or.inl m
      simp only [p4Q2PZ37AYE_holonomy,h]
    unfold p4Q2PZ37AYF_weight
    rw [a]
  change (∫ W, X W ∂Single b C U) = ∫ W, X W ∂Single b C V
  rw [p4Q2PZ37AYY_single_expectation b C U X X.continuous,
    p4Q2PZ37AYY_single_expectation b C V X X.continuous]
  unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYF_average
  simp only [val,wt]

theorem p4Q2PZ37BKM_action (S : Finset IP) (U : Cfg) :
    ActK S U = S.card - TraceM S U := by
  have he (x : G) : specialUnitaryWilsonPlaquetteEnergy 2 x = 1 - chi x := by
    rw [(p4Q2PZ37BCO_character x 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  unfold p4Q2PZ37AYE_action
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem p4Q2PZ37BKM_cancel (b : ℝ) (C : Finset IE) (S : Finset IP) (sub : S ⊆ Inc C)
    (U : Cfg) : WeightM b S U * IW b C U =
      Real.exp (-b*((S.card:ℝ)+ActK (Inc C \ S) U)) := by
  have a : ActK (Inc C \ S) U + ActK S U = ActK (Inc C) U := by
    unfold p4Q2PZ37AYE_action
    exact Finset.sum_sdiff sub
  rw [p4Q2PZ37BKM_action S U] at a
  unfold p4Q2PZ37AYF_weight
  rw [← Real.exp_add]
  congr 1
  linear_combination b*a

theorem p4Q2PZ37BKM_decouple (b : ℝ) (D C : Finset IE) (S : Finset IP)
    (sub : S ⊆ Inc C) (closed : ∀ p ∈ Inc C \ S, ∀ k : Fin 4, IR p k ∈ D → IR p k ∈ C)
    (X w : Obs) (own : OwnK D C X) (wt : ∀ U, w U = WeightM b S U)
    (pos : ∀ U, 0 < CK b C w U) :
    FixM D (⟨fun U => CK b C (X*w) U / CK b C w U,
      (CK b C (X*w)).continuous.div (CK b C w).continuous (fun U => (pos U).ne')⟩ : Obs) := by
  intro U V off
  have eq (x : ↥C → G) (e : IE) (h : e ∉ D ∨ e ∈ C) :
      Patch C U x e = Patch C V x e := by
    by_cases t : e ∈ C
    · simp only [p4Q2PZ37AYF_patch,dif_pos t]
    simp only [p4Q2PZ37AYF_patch,dif_neg t,off e (h.resolve_right t)]
  have val (x : ↥C → G) : X (Patch C U x) = X (Patch C V x) :=
    own _ _ (fun e h => eq x e (Or.inl h)) (fun e h => eq x e (Or.inr h))
  have red (x : ↥C → G) : w (Patch C U x)*IW b C (Patch C U x) =
      w (Patch C V x)*IW b C (Patch C V x) := by
    have a : ActK (Inc C \ S) (Patch C U x) = ActK (Inc C \ S) (Patch C V x) := by
      unfold p4Q2PZ37AYE_action
      apply Finset.sum_congr rfl
      intro p hp
      have h (k : Fin 4) := eq x (IR p k) (or_iff_not_imp_left.mpr fun t => closed p hp k (not_not.mp t))
      simp only [p4Q2PZ37AYE_holonomy,h]
    rw [wt,wt,p4Q2PZ37BKM_cancel b C S sub,p4Q2PZ37BKM_cancel b C S sub,a]
  have form (A : Cfg) (Y : Obs) :
      CK b C Y A = AvM C (fun Z => Y Z*IW b C Z) A / AvM C (IW b C) A :=
    p4Q2PZ37AYY_single_expectation b C A Y Y.continuous
  have nz (A : Cfg) : AvM C (IW b C) A ≠ 0 := by
    intro h
    have z := pos A
    rw [form,h,div_zero] at z
    exact lt_irrefl _ z
  change CK b C (X*w) U / CK b C w U = CK b C (X*w) V / CK b C w V
  simp only [form,div_div_div_cancel_right₀ (nz U),div_div_div_cancel_right₀ (nz V)]
  unfold p4Q2PZ37AYF_average
  simp only [ContinuousMap.mul_apply,mul_assoc,val,red]

theorem p4Q2PZ37BKM_test (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (C : Finset IE) (X w M : Obs)
    (fixM : FixM C M) (mean : ∀ U, CK b C (X*w) U = M U * CK b C w U)
    (Y : Obs) (fixY : FixM C Y) : ⟪I2[μ] Y,I2[μ] ((X-M)*w)⟫_ℝ = 0 := by
  have h (H F : Obs) (f : FixM C H) :
      ⟪I2[μ] H,I2[μ] F⟫_ℝ = ⟪I2[μ] H,I2[μ] (CK b C F)⟫_ℝ := by
    have z := p4Q2PZ37BKK_orth b μ hi C F H f
    rw [map_sub,inner_sub_right] at z
    exact sub_eq_zero.mp z
  have e (F : Obs) : ⟪I2[μ] Y,I2[μ] (M*F)⟫_ℝ = ⟪I2[μ] (Y*M),I2[μ] F⟫_ℝ := by
    rw [p4Q2PZ37BJR_inner,p4Q2PZ37BJR_inner]
    simp only [ContinuousMap.mul_apply,mul_assoc]
  have f : FixM C (Y*M) := by
    intro U V off
    simp only [ContinuousMap.mul_apply,fixY U V off,fixM U V off]
  have m : CK b C (X*w) = M * CK b C w := ContinuousMap.ext mean
  rw [sub_mul,map_sub,inner_sub_right,h Y _ fixY,m,e,e,h (Y*M) w f,sub_self]

theorem p4Q2PZ37BKM_scale (t : ℝ) :
    ∃ a : ℝ, ∀ z : ℝ, Real.exp (-t) ≤ z → z ≤ Real.exp t → |1-a*z| ≤ RateL t := by
  have p := Real.exp_pos t
  have e := Real.exp_pos (2*t)
  refine ⟨2*Real.exp t/(Real.exp (2*t)+1),fun z l u => ?_⟩
  have a := mul_le_mul_of_nonneg_left l p.le
  have d := mul_le_mul_of_nonneg_left u p.le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at a
  rw [← Real.exp_add,← two_mul] at d
  rw [abs_le,div_mul_eq_mul_div]
  constructor <;> field_simp <;> linarith

theorem p4Q2PZ37BKM_norm (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V w : Obs) (a q : ℝ) (bound : ∀ U, |1-a*w U| ≤ q) :
    ‖I2[μ] (V-a • (V*w))‖^2 ≤ q^2*‖I2[μ] V‖^2 := by
  let Y := V-a • (V*w)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner,
    p4Q2PZ37BJR_inner,← integral_const_mul]
  refine integral_mono (p4Q2PZ37BHD_int μ _ (Y.continuous.mul Y.continuous))
    (p4Q2PZ37BHD_int μ _ (continuous_const.mul (V.continuous.mul V.continuous))) (fun U => ?_)
  have e : Y U = (1-a*w U)*V U := by
    simp only [Y,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
    ring
  change Y U * Y U ≤ q^2*(V U*V U)
  rw [e,← sq,mul_pow,← sq_abs (1-a*w U),← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (bound U) 2) (sq_nonneg _)

theorem p4Q2PZ37BKM_contract (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (X Y M w : Obs) (a q : ℝ) (hq : 0 ≤ q) (one : q < 1)
    (bound : ∀ U, |1-a*w U| ≤ q) (center : ⟪I2[μ] M,I2[μ] X⟫_ℝ = 0)
    (proj : ⟪I2[μ] Y,I2[μ] X⟫_ℝ = ‖I2[μ] Y‖^2)
    (ym : ⟪I2[μ] Y,I2[μ] ((X-M)*w)⟫_ℝ = 0)
    (mm : ⟪I2[μ] M,I2[μ] ((X-M)*w)⟫_ℝ = 0) :
    ‖I2[μ] Y‖ ≤ q*‖I2[μ] X‖ := by
  let Z := X-a • ((X-M)*w)
  have mz : ⟪I2[μ] M,I2[μ] Z⟫_ℝ = 0 := by
    unfold Z
    rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right,center,mm,mul_zero,sub_zero]
  have yz : ⟪I2[μ] Y,I2[μ] Z⟫_ℝ = ‖I2[μ] Y‖^2 := by
    unfold Z
    rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right,proj,ym,mul_zero,sub_zero]
  have h := p4Q2PZ37BKM_norm μ (X-M) w a q bound
  rw [show X-M-a • ((X-M)*w) = Z-M by unfold Z; abel,
    map_sub (I2[μ]) Z M,map_sub (I2[μ]) X M,
    norm_sub_sq_real (I2[μ] Z) (I2[μ] M),norm_sub_sq_real (I2[μ] X) (I2[μ] M)] at h
  rw [real_inner_comm] at mz center
  rw [mz,center] at h
  have e := sq_nonneg ‖I2[μ] Y-I2[μ] Z‖
  rw [norm_sub_sq_real,yz] at e
  have l : q^2 ≤ 1 := by nlinarith
  have k := mul_le_mul_of_nonneg_right l (sq_nonneg ‖I2[μ] M‖)
  have r : ‖I2[μ] Y‖^2 ≤ (q*‖I2[μ] X‖)^2 := by
    rw [mul_pow]
    linarith only [h,k,e]
  nlinarith only [r,show 0 ≤ q*‖I2[μ] X‖ by positivity]

theorem p4Q2PZ37BKM_fix (b : ℝ) (C : Finset IE) (X : Obs) :
    FixM C (CK b C X) := by
  apply p4Q2PZ37BKK_frozen b C C (fun _ _ _ he => he) X
  intro U V off onC
  exact congrArg X (funext fun e => by by_cases h : e ∈ C; exact onC e h; exact off e h)

theorem p4Q2PZ37BKM_project (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (N W n : ℕ) (hn : n < 2*N)
    (X : Obs) (own : OwnK (StripL N W) (LeftM (StripL N W) n) X)
    (cx : CenterM[μ] (StripL N W) X) :
    ‖I2[μ] (CK b (LeftM (StripL N W) n) X)‖ ≤ RateL (W*|b|)*‖I2[μ] X‖ := by
  let D := StripL N W
  let C := LeftM D n
  let S := CrossL n W
  let t : ℝ := W*|b|
  have cw : Continuous (WeightM b S) :=
    (continuous_const.mul (continuous_finset_sum S fun p _ =>
      p4Q2PZ37AWJ_char_cont.comp (p4Q2PZ37AYF_holonomy_cont p))).rexp
  let w : Obs := ⟨_,cw⟩
  have bounds (U : Cfg) : Real.exp (-t) ≤ w U ∧ w U ≤ Real.exp t := by
    simpa only [abs_neg] using p4Q2PZ37BKL_weight n W U (-b)
  have pos (U : Cfg) : 0 < CK b C w U := by
    let ν := Single b C U
    letI : IsProbabilityMeasure ν := p4Q2PZ37AYY_single_probability b C U
    have h := integral_mono (integrable_const (μ := ν) (Real.exp (-t)))
      (p4Q2PZ37BHD_int ν w w.continuous) (fun V => (bounds V).1)
    rw [integral_const,probReal_univ,one_smul] at h
    exact (Real.exp_pos _).trans_le h
  let M : Obs := ⟨fun U => CK b C (X*w) U / CK b C w U,
    (CK b C (X*w)).continuous.div (CK b C w).continuous (fun U => (pos U).ne')⟩
  have cut := p4Q2PZ37BKM_cut N W n hn
  have fm : FixM D M := p4Q2PZ37BKM_decouple b D C S cut.1 cut.2 X w own (fun _ => rfl) pos
  have fc : FixM C M := fun U V h => fm U V (fun e he =>
    h e (fun k => he (Finset.mem_filter.mp k).1))
  have test := p4Q2PZ37BKM_test b μ hi C X w M fc
    (fun U => (div_mul_cancel₀ _ (pos U).ne').symm)
  have fy := p4Q2PZ37BKM_fix b C X
  have z := p4Q2PZ37BKK_orth b μ hi C X _ fy
  rw [map_sub,inner_sub_right,real_inner_self_eq_norm_sq] at z
  obtain ⟨a,ha⟩ := p4Q2PZ37BKM_scale t
  have r := p4Q2PZ37BKL_rate t (by unfold t; positivity)
  exact p4Q2PZ37BKM_contract μ X _ M w a _ r.1 r.2
    (fun U => ha _ (bounds U).1 (bounds U).2) (cx M fm) (sub_eq_zero.mp z)
    (test _ fy) (test _ fc)

theorem p4Q2PZ37BKM_iterate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (N W n k : ℕ) (hn : n+k < 2*N)
    (X Y : Obs) (own : OwnK (StripL N W) (LeftM (StripL N W) n) X)
    (cx : CenterM[μ] (StripL N W) X)
    (fy : ∀ j < n+k, FixM (LeftM (StripL N W) j) Y) :
    ⟪I2[μ] Y,I2[μ] X⟫_ℝ ≤ ‖I2[μ] Y‖*(RateL (W*|b|)^k*‖I2[μ] X‖) := by
  induction k generalizing n X with
  | zero =>
    rw [pow_zero,one_mul]
    exact real_inner_le_norm _ _
  | succ k ih =>
    let D := StripL N W
    let C := LeftM D n
    let Z := CK b C X
    have test (H : Obs) (h : FixM C H) : ⟪I2[μ] H,I2[μ] X⟫_ℝ = ⟪I2[μ] H,I2[μ] Z⟫_ℝ := by
      have e := p4Q2PZ37BKK_orth b μ hi C X H h
      rw [map_sub,inner_sub_right] at e
      exact sub_eq_zero.mp e
    have cz : CenterM[μ] D Z := by
      intro H h
      exact (test H (fun U V off => h U V (fun e he => off e (fun t =>
        he (Finset.mem_filter.mp t).1)))).symm.trans (cx H h)
    rw [test Y (fy n (by omega))]
    have r := p4Q2PZ37BKL_rate ((W:ℝ)*|b|) (by positivity)
    refine (ih (n+1) (by omega) Z (p4Q2PZ37BKM_markov b D n X own) cz
      (fun j hj => fy j (by omega))).trans ?_
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (p4Q2PZ37BKM_project b μ hi N W n (by omega) X own cx)
      (pow_nonneg r.1 _)) (norm_nonneg _)

theorem p4Q2PZ37BKM_residual (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (i : ℕ)
    (X : Obs) (loc : LocJ i X) (unit : ‖I2[μ] X‖ ≤ 1) :
    OwnK D (LeftM D (2*i)) (ResidM b D X) ∧ CenterM[μ] D (ResidM b D X) ∧
    (∀ n < 2*i, FixM (LeftM D n) (ResidM b D X)) ∧ ‖I2[μ] (ResidM b D X)‖ ≤ 1 := by
  have level (k : Fin 4) : (IR (PJ i) k).1 3 = ((2*i:ℕ):ℤ) := by
    fin_cases k
    · rfl
    · change ((2*i:ℕ):ℤ)+0 = _
      exact add_zero _
    · change ((2*i:ℕ):ℤ)+0 = _
      exact add_zero _
    · rfl
  have f := p4Q2PZ37BKM_fix b D X
  refine ⟨?_,fun H h => p4Q2PZ37BKK_orth b μ hi D X H h,?_,?_⟩
  · intro U V off onL
    have a : X U = X V := by
      refine loc U V fun k => ?_
      by_cases h : IR (PJ i) k ∈ D
      · exact onL _ (Finset.mem_filter.mpr ⟨h,(level k).le⟩)
      exact off _ h
    exact congrArg₂ (fun x y : ℝ => x-y) a (f U V off)
  · intro n hn U V off
    have a : X U = X V := by
      refine loc U V fun k => off _ (fun h => ?_)
      have l := (Finset.mem_filter.mp h).2
      rw [level] at l
      omega
    exact congrArg₂ (fun x y : ℝ => x-y) a (f U V (fun e he => off e
      (fun h => he (Finset.mem_filter.mp h).1)))
  · have z := p4Q2PZ37BKK_orth b μ hi D X _ f
    rw [map_sub,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm] at z
    change ‖I2[μ] (X-CK b D X)‖ ≤ 1
    rw [map_sub]
    have a := norm_sub_sq_real (I2[μ] X) (I2[μ] (CK b D X))
    nlinarith only [a,z,unit,norm_nonneg (I2[μ] X),sq_nonneg ‖I2[μ] (CK b D X)‖]

theorem p4Q2PZ37BKM_gram (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (N W : ℕ) (X : ℕ → Obs)
    (m σ : ℝ) (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖ ≤ 1) (i : ℕ) (hi' : i < N) (j : ℕ) (hj : j < N) :
    |⟪I2[μ] (ResidM b (StripL N W) (X i)),I2[μ] (ResidM b (StripL N W) (X j))⟫_ℝ| ≤
      GramL (RateL (W*|b|)) i j := by
  let D := StripL N W
  let q := RateL (W*|b|)
  let Y := fun i => ResidM b D (X i)
  have r := p4Q2PZ37BKL_rate ((W:ℝ)*|b|) (by positivity)
  have aux (l k : ℕ) (hl : l < N) (hk : k < N) (le : l ≤ k) :
      |⟪I2[μ] (Y k),I2[μ] (Y l)⟫_ℝ| ≤ (q^2)^(k-l) := by
    have res (z : ℕ) (hz : z < N) := p4Q2PZ37BKM_residual b μ hi D z (X z)
      (p4Q2PZ37BKJ_local z (X z) m σ (val z)) (unit z hz)
    obtain ⟨own,cx,_,nx⟩ := res l hl
    obtain ⟨_,_,fy,ny⟩ := res k hk
    have test (Z : Obs) (f : ∀ n < 2*k, FixM (LeftM D n) Z) (nz : ‖I2[μ] Z‖ ≤ 1) :
        ⟪I2[μ] Z,I2[μ] (Y l)⟫_ℝ ≤ (q^2)^(k-l) := by
      rw [← pow_mul]
      have p : 0 ≤ q^(2*(k-l)) := pow_nonneg r.1 _
      refine (p4Q2PZ37BKM_iterate b μ hi N W (2*l) (2*(k-l)) (by omega)
        (Y l) Z own cx (fun n hn => f n (by omega))).trans ?_
      exact (mul_le_of_le_one_left (mul_nonneg p (norm_nonneg _)) nz).trans
        (mul_le_of_le_one_right p nx)
    have neg := test (-(Y k)) (fun n hn U V off => congrArg Neg.neg (fy n hn U V off))
      (by rw [map_neg,norm_neg]; exact ny)
    rw [map_neg,inner_neg_left] at neg
    exact abs_le.mpr ⟨by linarith only [neg],test _ fy ny⟩
  change |⟪I2[μ] (Y i),I2[μ] (Y j)⟫_ℝ| ≤ (q^2)^(((j:ℤ)-(i:ℤ)).natAbs)
  rcases le_total i j with h|h
  · rw [real_inner_comm,show ((j:ℤ)-(i:ℤ)).natAbs = j-i by omega]
    exact aux i j hi' hj h
  · rw [show ((j:ℤ)-(i:ℤ)).natAbs = i-j by omega]
    exact aux j i hj hi' h

theorem p4Q2PZ37BKM_wilson (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (N W : ℕ) (hn : 0 < N)
    (T : Cfg → Cfg) (ht : GoodV (StripL N W) T) (inv : Function.Involutive T)
    (X : ℕ → Obs) (m σ : ℝ) (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖ ≤ 1)
    (K d : ℝ) (hk : 0 < K) (hd : 0 < d) (up : ∀ U, RatioX b (StripL N W) T U ≤ K)
    (gain : 4*d*K*N ≤ (∫ U, (∑ i ∈ Finset.range N, X i) (T U) ∂μ) -
      (∫ U, (∑ i ∈ Finset.range N, X i) U ∂μ)) :
    64*d^2*N ≤ (Real.exp (2*(W*|b|))+(Real.exp (2*(W*|b|)))⁻¹)/2 ∧
      Real.log (64*d^2*N) ≤ 2*(W*|b|) := by
  let D := StripL N W
  let Y := fun i => ResidM b D (X i)
  have same (U : Cfg) : (∑ i ∈ Finset.range N, X i) (T U)-(∑ i ∈ Finset.range N, Y i) (T U) =
      (∑ i ∈ Finset.range N, X i) U-(∑ i ∈ Finset.range N, Y i) U := by
    simp only [Y,Finset.sum_sub_distrib,ContinuousMap.sub_apply,sub_sub_cancel,ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => p4Q2PZ37BKM_fix b D (X i) _ _ (p4Q2PZ37BHE_out _ _ ht U)
  have a := p4Q2PZ37BKL_obstruction b μ hi N W hn T ht inv _ Y same
    (fun i h j k => (le_abs_self _).trans (p4Q2PZ37BKM_gram b μ hi N W X m σ val unit i h j k))
    K d hk hd up gain
  exact ⟨a,p4Q2PZ37BKL_width _ _ (by positivity) (by positivity) a⟩

theorem p4Q2PZ37BKM_switch {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (T : Ω → Ω) (ht : MeasurePreserving T ν ν) (inv : Function.Involutive T)
    (s : Set Ω) (ms : MeasurableSet s) (stable : ∀ x, T x ∈ s ↔ x ∈ s) :
    MeasurePreserving (s.piecewise T id) ν ν ∧ Function.Involutive (s.piecewise T id) := by
  have m : Measurable (s.piecewise T id) := ht.measurable.piecewise ms measurable_id
  constructor
  · refine ⟨m,?_⟩
    ext A hA
    rw [Measure.map_apply m hA]
    have e : (s.piecewise T id) ⁻¹' A = (T ⁻¹' (s ∩ A)) ∪ (sᶜ ∩ A) := by
      ext x
      by_cases h : x ∈ s <;> simp [Set.piecewise,h,stable x]
    have dis : Disjoint (T ⁻¹' (s ∩ A)) (sᶜ ∩ A) := Set.disjoint_left.mpr
      (fun x hx hy => hy.1 ((stable x).mp hx.1))
    rw [e,measure_union dis (ms.compl.inter hA),← Measure.map_apply ht.measurable (ms.inter hA),ht.map_eq]
    have u : s ∩ A ∪ sᶜ ∩ A = A := by ext x; by_cases h : x ∈ s <;> simp [h]
    have dis2 : Disjoint (s ∩ A) (sᶜ ∩ A) := Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx.1)
    exact (measure_union dis2
      (ms.compl.inter hA)).symm.trans (congrArg ν u)
  · intro x
    by_cases h : x ∈ s
    · simp only [Set.piecewise,if_pos h,if_pos ((stable x).mpr h),inv x]
    simp [Set.piecewise,h]

theorem p4Q2PZ37BKM_haar (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T)
    (inv : Function.Involutive T) (H : Obs) (t : ℝ) (A : Cfg) :
    ∃ L : (↥D → G) → (↥D → G), MeasurePreserving L (HaarU D) (HaarU D) ∧
      Function.Involutive L ∧ ∀ x, SwitchM T H t (Patch D A x) = Patch D A (L x) := by
  obtain ⟨S,hs,eq⟩ := ht.2 A
  have invol : Function.Involutive S := by
    intro x
    have e : Patch D A (S (S x)) = Patch D A x := by rw [← eq,← eq,inv (Patch D A x)]
    funext i
    have k := congrFun e i.val
    simpa only [p4Q2PZ37AYF_patch,dif_pos i.property] using k
  let s := {x : ↥D → G | t < H (Patch D A x)+H (T (Patch D A x))}
  have hp : Continuous (Patch D A) :=
    (p4Q2PZ37AYF_patch_cont D).comp (continuous_const.prodMk continuous_id)
  have ms : MeasurableSet s := (isOpen_lt continuous_const
    ((H.continuous.comp hp).add (H.continuous.comp (ht.1.comp hp)))).measurableSet
  have stable (x : ↥D → G) : S x ∈ s ↔ x ∈ s := by
    simp only [s,Set.mem_setOf_eq,← eq,inv (Patch D A x),add_comm (H (T (Patch D A x)))]
  obtain ⟨pres,ii⟩ := p4Q2PZ37BKM_switch _ S hs invol s ms stable
  refine ⟨_,pres,ii,fun x => ?_⟩
  by_cases h : t < H (Patch D A x)+H (T (Patch D A x))
  · simp only [if_pos h,Set.piecewise,s,Set.mem_setOf_eq]
    exact eq x
  simp [Set.piecewise,s,h]

theorem p4Q2PZ37BKM_cost (b : ℝ) (D : Finset IE) (T : Cfg → Cfg)
    (inv : Function.Involutive T) (H : Obs) (B t : ℝ) (hb : 0 ≤ B) (ht : 0 ≤ t)
    (cap : ∀ U, 0 < H U → |b*(ActK (Inc D) (T U)-ActK (Inc D) U)| ≤ B)
    (U : Cfg) : |b*(ActK (Inc D) (SwitchM T H t U)-ActK (Inc D) U)| ≤ B := by
  by_cases h : t < H U+H (T U)
  · simp only [if_pos h]
    by_cases p : 0 < H U
    · exact cap U p
    have z := cap (T U) (by linarith)
    rw [inv U,← neg_sub (ActK (Inc D) (T U)),mul_neg,abs_neg] at z
    exact z
  simp [h,hb]

theorem p4Q2PZ37BKM_ratio (b : ℝ) (D : Finset IE) (T : Cfg → Cfg)
    (inv : Function.Involutive T) (H : Obs) (α B : ℝ) (ha : 0 < α) (hb : 0 ≤ B)
    (rangeH : ∀ U, 0 ≤ H U ∧ H U ≤ 1)
    (cap : ∀ U, 0 < H U → α ≤ b*(ActK (Inc D) (T U)-ActK (Inc D) U) ∧
      b*(ActK (Inc D) (T U)-ActK (Inc D) U) ≤ B)
    (U : Cfg) : 0 ≤ 1+(H U+H (T U))*(RatioX b D T U-1) ∧
      1+(H U+H (T U))*(RatioX b D T U-1) ≤ Real.exp B := by
  let a := b*(ActK (Inc D) (T U)-ActK (Inc D) U)
  have e : RatioX b D T U = Real.exp (-a) := by
    simp only [p4Q2PZ37AYF_weight]
    rw [← Real.exp_sub]
    congr 1
    unfold a
    ring
  have r := rangeH U
  have s := rangeH (T U)
  have l : 0 < H U → α ≤ a ∧ a ≤ B := cap U
  have u : 0 < H (T U) → α ≤ -a ∧ -a ≤ B := by
    intro h
    have k := cap (T U) h
    rw [inv U,← neg_sub (ActK (Inc D) (T U)),mul_neg] at k
    exact k
  have one := Real.one_le_exp_iff.mpr hb
  rw [e]
  by_cases pos : 0 < H U+H (T U)
  · have f : H U+H (T U) ≤ 1 ∧ -a ≤ B := by
      by_cases h : 0 < H U
      · have k := l h
        have j : H (T U) ≤ 0 := by by_contra! p; linarith [(u p).1]
        constructor <;> linarith
      have k := u (by linarith)
      constructor <;> linarith
    constructor
    · linarith only [f.1,mul_nonneg pos.le (Real.exp_pos (-a)).le]
    · linarith only [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr f.2) pos.le,
        mul_nonneg (sub_nonneg.mpr f.1) (sub_nonneg.mpr one)]
  rw [show H U+H (T U) = 0 by linarith,zero_mul,add_zero]
  exact ⟨zero_le_one,one⟩

theorem p4Q2PZ37BKM_exchange (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H M : Obs) :
    (∫ U, M U*((H U+H (T U))*(RatioX b D T U-1)) ∂μ) =
      ∫ U, H U*((1-RatioX b D T U)*JumpM M T U) ∂μ := by
  let Z : Obs := ⟨fun U => H U*M (T U)+H (T U)*M U,
    (H.continuous.mul (M.continuous.comp ht.1)).add ((H.continuous.comp ht.1).mul M.continuous)⟩
  have e := p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 Z
  have cr := (p4Q2PZ37BGX_ratio b D T ht.1).1
  have c := (Z.continuous.comp ht.1).mul cr
  have k := H.continuous.mul (((continuous_const (y := (1:ℝ))).sub cr).mul ((M.continuous.comp ht.1).sub M.continuous))
  calc
    _ = ∫ U, H U*((1-RatioX b D T U)*JumpM M T U) +
        (Z (T U)*RatioX b D T U-Z U) ∂μ := by
      apply integral_congr_ae
      filter_upwards with U
      change _ = H U*((1-RatioX b D T U)*(M (T U)-M U)) +
        ((H (T U)*M (T (T U))+H (T (T U))*M (T U))*RatioX b D T U-
        (H U*M (T U)+H (T U)*M U))
      rw [inv U]
      ring
    _ = _ := by
      have j : Integrable (fun U => Z (T U)*RatioX b D T U) μ := p4Q2PZ37BHD_int μ _ c
      have z := p4Q2PZ37BHD_int μ Z Z.continuous
      have i : Integrable (fun U => H U*((1-RatioX b D T U)*JumpM M T U)) μ :=
        p4Q2PZ37BHD_int μ _ k
      have d : Integrable (fun U => Z (T U)*RatioX b D T U-Z U) μ := j.sub z
      rw [integral_add i d,integral_sub j z,e,sub_self,add_zero]

theorem p4Q2PZ37BKM_mass (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H M : Obs) (α B δ : ℝ) (ha : 0 < α) (hd : 0 < δ) (lo : ∀ U, 0 ≤ H U)
    (seed : ∀ U, 0 < H U → α ≤ b*(ActK (Inc D) (T U)-ActK (Inc D) U) ∧
      b*(ActK (Inc D) (T U)-ActK (Inc D) U) ≤ B ∧ δ ≤ JumpM M T U) :
    Real.exp (-B)*(∫ U, H U ∂μ) ≤ (∫ U, H (T U) ∂μ) ∧
    (1-Real.exp (-α))*δ*(∫ U, H U ∂μ) ≤
      ∫ U, M U*((H U+H (T U))*(RatioX b D T U-1)) ∂μ := by
  have e (U : Cfg) : RatioX b D T U =
      Real.exp (-(b*(ActK (Inc D) (T U)-ActK (Inc D) U))) := by
    change Real.exp (-b*ActK (Inc D) (T U)) / Real.exp (-b*ActK (Inc D) U) = _
    rw [← Real.exp_sub]
    congr 1
    ring
  let F : Obs := ⟨fun U => H (T U),H.continuous.comp ht.1⟩
  have p := p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 F
  change (∫ U, H (T (T U))*RatioX b D T U ∂μ) = ∫ U, H (T U) ∂μ at p
  simp only [inv _] at p
  have cr := (p4Q2PZ37BGX_ratio b D T ht.1).1
  have ih := p4Q2PZ37BHD_int μ H H.continuous
  constructor
  · rw [← p,← integral_const_mul]
    refine integral_mono (ih.const_mul _) (p4Q2PZ37BHD_int μ _ (H.continuous.mul cr)) (fun U => ?_)
    change Real.exp (-B)*H U ≤ H U*RatioX b D T U
    rw [mul_comm,e]
    rcases (lo U).eq_or_lt with z|z
    · rw [← z,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (seed U z).2.1)) z.le
  · rw [p4Q2PZ37BKM_exchange b μ hi D T ht inv H M,← integral_const_mul]
    refine integral_mono (ih.const_mul _) (p4Q2PZ37BHD_int μ _
      (H.continuous.mul ((continuous_const.sub cr).mul ((M.continuous.comp ht.1).sub M.continuous))))
      (fun U => ?_)
    change (1-Real.exp (-α))*δ*H U ≤ H U*((1-RatioX b D T U)*JumpM M T U)
    rw [mul_comm _ (H U),e]
    rcases (lo U).eq_or_lt with z|z
    · rw [← z,zero_mul,zero_mul]
    obtain ⟨l,_,d⟩ := seed U z
    have k := sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg l)) (1:ℝ)
    have h := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))
    exact mul_le_mul_of_nonneg_left (mul_le_mul k d hd.le (h.trans k)) z.le

theorem p4Q2PZ37BKM_density (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H : Obs) (α B : ℝ) (ha : 0 < α) (hb : 0 ≤ B)
    (rangeH : ∀ U, 0 ≤ H U ∧ H U ≤ 1)
    (cap : ∀ U, 0 < H U → α ≤ b*(ActK (Inc D) (T U)-ActK (Inc D) U) ∧
      b*(ActK (Inc D) (T U)-ActK (Inc D) U) ≤ B) :
    ∃ R : Obs, (∀ U, R U-1 = (H U+H (T U))*(RatioX b D T U-1)) ∧
      (∀ U, 0 ≤ R U ∧ R U ≤ Real.exp B) ∧ ‖I2[μ] (R-1)‖^2 ≤ Real.exp B-1 := by
  have cr := (p4Q2PZ37BGX_ratio b D T ht.1).1
  let R : Obs := ⟨fun U => 1+(H U+H (T U))*(RatioX b D T U-1),
    continuous_const.add ((H.continuous.add (H.continuous.comp ht.1)).mul (cr.sub continuous_const))⟩
  have r (U : Cfg) : 0 ≤ R U ∧ R U ≤ Real.exp B :=
    p4Q2PZ37BKM_ratio b D T inv H α B ha hb rangeH cap U
  have eq (U : Cfg) : R U-1 = (H U+H (T U))*(RatioX b D T U-1) := by
    change 1+(H U+H (T U))*(RatioX b D T U-1)-1 = _
    ring
  refine ⟨R,eq,r,p4Q2PZ37BKK_price μ R _ (fun U => (r U).1) (fun U => (r U).2) ?_⟩
  have z := p4Q2PZ37BKM_exchange b μ hi D T ht inv H 1
  simp only [ContinuousMap.one_apply,one_mul,sub_self,mul_zero,integral_zero,← eq] at z
  rw [integral_sub (p4Q2PZ37BHD_int μ R R.continuous) (integrable_const _),
    integral_const,probReal_univ,one_smul] at z
  exact sub_eq_zero.mp z

theorem p4Q2PZ37BKM_gain (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (X : ℕ → Obs)
    (m σ : ℝ) (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (N : ℕ) (hn : 0 < N) (unit : ∀ i < N, ‖I2[μ] (X i)‖^2 ≤ 1)
    (F M R : Obs) (splitF : F-M = (N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, (X i-CJ b i (X i))))
    (K P err : ℝ) (hk : 0 < K) (he : 0 ≤ err) (price : ‖I2[μ] (R-1)‖^2 ≤ K-1)
    (scale : (K-1)/N ≤ err^2)
    (pay : P ≤ ∫ U, M U*(R U-1) ∂μ) :
    (P-err)/K ≤ (∫ U, F U*(R U-1) ∂μ)/K := by
  have v : ‖I2[μ] (F-M)‖^2 ≤ 1/N := by
    rw [splitF]
    exact p4Q2PZ37BKJ_wilson b μ hi X m σ val N hn unit
  have c : ‖I2[μ] (F-M)‖*‖I2[μ] (R-1)‖ ≤ err := by
    have z := mul_le_mul v price (sq_nonneg _) (by positivity)
    rw [← mul_pow,div_mul_eq_mul_div,one_mul] at z
    nlinarith only [he,z.trans scale]
  have a := (real_inner_le_norm (I2[μ] (M-F)) (I2[μ] (R-1)))
  rw [map_sub,inner_sub_left,norm_sub_rev,← map_sub] at a
  have l := a.trans c
  rw [p4Q2PZ37BJR_inner,p4Q2PZ37BJR_inner] at l
  simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply] at l
  exact div_le_div_of_nonneg_right (by linarith only [pay,l]) hk.le

theorem p4Q2PZ37BKM_seed (A J : Obs) (α B δ ε : ℝ) (he : 0 < ε) :
    ∃ H : Obs, (∀ U, 0 ≤ H U ∧ H U ≤ 1) ∧
      (∀ U, 0 < H U → α ≤ A U ∧ A U ≤ B ∧ δ ≤ J U) ∧
      ∀ U, α+ε ≤ A U → A U+ε ≤ B → δ+ε ≤ J U → H U = 1 := by
  let V : Obs := ⟨fun U => min (A U-α) (min (B-A U) (J U-δ)),
    (A.continuous.sub continuous_const).min
      ((continuous_const.sub A.continuous).min (J.continuous.sub continuous_const))⟩
  let H : Obs := ⟨fun U => min 1 (max 0 (V U/ε)),
    continuous_const.min (continuous_const.max (V.continuous.div_const ε))⟩
  refine ⟨H,fun U => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩,?_,?_⟩
  · intro U h
    have l : 0 < V U/ε := (lt_max_iff.mp ((lt_min_iff.mp h).2)).resolve_left (lt_irrefl _)
    have a := (lt_div_iff₀ he).mp l
    rw [zero_mul] at a
    change 0 < min (A U-α) (min (B-A U) (J U-δ)) at a
    simp only [lt_min_iff] at a
    exact ⟨by linarith,by linarith,by linarith⟩
  · intro U a b c
    have v : ε ≤ V U := le_min (by linarith) (le_min (by linarith) (by linarith))
    exact min_eq_left (le_max_of_le_right ((one_le_div he).mpr v))

theorem p4Q2PZ37BKM_width (x b : ℝ) (hb : 0 < |b|) :
    ∃ W : ℕ, 0 < W ∧ Real.log x ≤ 2*((W:ℝ)*|b|) ∧
      (∀ k : ℕ, 0 < k → Real.log x ≤ 2*((k:ℝ)*|b|) → W ≤ k) := by
  let t := Real.log x/(2*|b|)
  have p : 0 < 2*|b| := by positivity
  refine ⟨max 1 ⌈t⌉₊,by omega,?_,?_⟩
  · have z : t ≤ ((max 1 ⌈t⌉₊ : ℕ):ℝ) := (Nat.le_ceil t).trans (by exact_mod_cast le_max_right 1 ⌈t⌉₊)
    linarith only [(div_le_iff₀ p).mp z]
  · intro k hk h
    exact max_le hk (Nat.ceil_le.mpr ((div_le_iff₀ p).mpr (by linarith only [h])))

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_layer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_bridge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_markov
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_cancel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_decouple
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_test
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_fix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_iterate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_switch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_exchange
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_density
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_seed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKM_width
