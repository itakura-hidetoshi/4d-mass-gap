import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConditionalLineV1_PZ37BKJ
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
theorem p4Q2PZ37BKK_step (N n : ℕ) (hn : n+1 < 2*N) :
    StepK (BeltK N) (EK n) (EK (n+1)) := by
  refine ⟨Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),rfl⟩,
    Finset.mem_image.mpr ⟨n+1,Finset.mem_range.mpr hn,rfl⟩,
    (Axis 3 n,⟨(1,3),by decide⟩),0,2,rfl,?_⟩
  have h : Axis 3 n + Un 3 = Axis 3 (n+1) := by
    funext j
    change (if j = 3 then (n:ℤ) else 0)+(if j = 3 then (1:ℤ) else 0) =
      if j = 3 then ((n+1:ℕ):ℤ) else 0
    split <;> simp
  exact congrArg (fun z : Site => ((z,1) : IE)) h

theorem p4Q2PZ37BKK_belt (N : ℕ) :
    (BeltK N).card = 2*N ∧ (∀ i < N, IR (PJ i) 0 ∈ BeltK N) ∧
    ∀ e ∈ BeltK N, Relation.ReflTransGen (StepK (BeltK N)) (EK 0) e := by
  have inj : Function.Injective EK := by
    intro i j h
    have e : (i : ℤ) = (j : ℤ) := congrArg (fun l : IE => l.1 3) h
    exact_mod_cast e
  refine ⟨?_,fun i hi => Finset.mem_image.mpr ⟨2*i,Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
  · rw [Finset.card_image_of_injective _ inj,Finset.card_range]
  · intro e he
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp he
    clear he
    rw [Finset.mem_range] at hn
    induction n with
    | zero => exact .refl
    | succ n ih => exact (ih (by omega)).tail (p4Q2PZ37BKK_step N n hn)

theorem p4Q2PZ37BKK_touch (D C : Finset IE) (closed : ClosedK D C)
    (i : ℕ) (touch : PJ i ∈ Inc C) (X : Obs) (loc : LocJ i X) : OwnK D C X := by
  intro U V off onC
  apply loc
  intro k
  by_cases h : IR (PJ i) k ∈ D
  · exact onC _ (closed _ touch k h)
  exact off _ h

theorem p4Q2PZ37BKK_cluster (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D C : Finset IE) (closed : ClosedK D C) (s : Finset ℕ) (X : ℕ → Obs)
    (touch : ∀ i ∈ s, PJ i ∈ Inc C) (loc : ∀ i ∈ s, LocJ i (X i))
    (unit : ∀ i ∈ s, ‖I2[μ] (X i)‖ ≤ 1) :
    OwnK D C (∑ i ∈ s, X i) ∧ ‖I2[μ] (∑ i ∈ s, X i)‖ ≤ (s.card:ℝ) := by
  constructor
  · intro U V off onC
    simp only [ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun i hi =>
      p4Q2PZ37BKK_touch D C closed i (touch i hi) (X i) (loc i hi) U V off onC
  · rw [map_sum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum unit).trans_eq (by simp))

theorem p4Q2PZ37BKK_frozen (b : ℝ) (D C : Finset IE) (closed : ClosedK D C)
    (X : Obs) (own : OwnK D C X) (U V : Cfg) (off : OffK D U V) :
    CK b C X U = CK b C X V := by
  have eq (x : ↥C → G) (e : IE) (h : e ∉ D ∨ e ∈ C) :
      Patch C U x e = Patch C V x e := by
    by_cases t : e ∈ C
    · simp only [p4Q2PZ37AYF_patch,dif_pos t]
    simp only [p4Q2PZ37AYF_patch,dif_neg t,off e (h.resolve_right t)]
  have val (x : ↥C → G) : X (Patch C U x) = X (Patch C V x) :=
    own _ _ (fun e h => eq x e (Or.inl h)) (fun e h => eq x e (Or.inr h))
  have wt (x : ↥C → G) : IW b C (Patch C U x) = IW b C (Patch C V x) := by
    have a : ActK (Inc C) (Patch C U x) = ActK (Inc C) (Patch C V x) := by
      unfold p4Q2PZ37AYE_action
      apply Finset.sum_congr rfl
      intro p hp
      have h (k : Fin 4) := eq x (IR p k) (or_iff_not_imp_left.mpr fun t => closed p hp k (not_not.mp t))
      simp only [p4Q2PZ37AYE_holonomy,h]
    unfold p4Q2PZ37AYF_weight
    rw [a]
  change (∫ W, X W ∂Single b C U) = ∫ W, X W ∂Single b C V
  rw [p4Q2PZ37AYY_single_expectation b C U X X.continuous,
    p4Q2PZ37AYY_single_expectation b C V X X.continuous]
  unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYF_average
  simp only [val,wt]

theorem p4Q2PZ37BKK_orth (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (C : Finset IE) (X H : Obs)
    (fixH : ∀ U V, OffK C U V → H U = H V) :
    ⟪I2[μ] H,I2[μ] (X-CK b C X)⟫_ℝ = 0 := by
  rw [map_sub,inner_sub_right,p4Q2PZ37BJR_inner,p4Q2PZ37BJR_inner]
  exact sub_eq_zero.mpr (p4Q2PZ37BJA_refresh b μ C (hi _) H H.continuous.measurable
    (p4Q2PZ37BHD_int μ H H.continuous) fixH X)

theorem p4Q2PZ37BKK_components {ι : Type} (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (s : Finset ι)
    (C : ι → Finset IE) (X : ι → Obs) (n : ι → ℝ)
    (sub : ∀ i ∈ s, C i ⊆ D) (closed : ∀ i ∈ s, ClosedK D (C i))
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j))
    (own : ∀ i ∈ s, OwnK D (C i) (X i)) (size : ∀ i ∈ s, ‖I2[μ] (X i)‖ ≤ n i) :
    ‖I2[μ] (∑ i ∈ s, (X i-CK b (C i) (X i)))‖^2 ≤ ∑ i ∈ s, (n i)^2 := by
  let Y := fun i => X i-CK b (C i) (X i)
  have extD (i : ι) (hi' : i ∈ s) (U V : Cfg) (off : OffK (C i) U V) : OffK D U V :=
    fun e he => off e (fun h => he (sub i hi' h))
  rw [map_sum,← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_le_sum
  intro i h
  rw [inner_sum,Finset.sum_eq_single_of_mem i h]
  · have z := p4Q2PZ37BKK_orth b μ hi (C i) (X i) (CK b (C i) (X i))
      (fun U V e => p4Q2PZ37BKK_frozen b D (C i) (closed i h) (X i) (own i h) U V (extD i h U V e))
    rw [map_sub,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm] at z
    rw [real_inner_self_eq_norm_sq,map_sub,norm_sub_sq_real]
    linarith only [z,sq_nonneg ‖I2[μ] (CK b (C i) (X i))‖,mul_self_le_mul_self (norm_nonneg _) (size i h)]
  · intro j hj ne
    apply p4Q2PZ37BKK_orth b μ hi (C j) (X j) (Y i)
    intro U V e
    have ex := extD j hj U V e
    have hx := own i h U V ex (fun l hl => e l (Finset.disjoint_left.mp (dis i h j hj ne.symm) hl))
    exact congrArg₂ (fun a c : ℝ => a-c) hx
      (p4Q2PZ37BKK_frozen b D (C i) (closed i h) (X i) (own i h) U V ex)

theorem p4Q2PZ37BKK_price (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (R : Obs) (K : ℝ) (lo : ∀ U, 0 ≤ R U) (up : ∀ U, R U ≤ K)
    (one : (∫ U, R U ∂μ) = 1) : ‖I2[μ] (R-1)‖^2 ≤ K-1 := by
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner]
  have h : Integrable (fun U => (R U-1)*(R U-1)) μ :=
    p4Q2PZ37BHD_int μ _ ((R.continuous.sub continuous_const).mul (R.continuous.sub continuous_const))
  have ir := p4Q2PZ37BHD_int μ R R.continuous
  have e := integral_mono h ((ir.const_mul (K-2)).add (integrable_const (1:ℝ)))
    (fun U => by
      change (R U-1)*(R U-1) ≤ (K-2)*R U+1
      linarith only [mul_le_mul_of_nonneg_right (up U) (lo U)])
  change (∫ U, (R U-1)*(R U-1) ∂μ) ≤ ∫ U, (K-2)*R U+1 ∂μ at e
  rw [integral_add (ir.const_mul _) (integrable_const _),integral_const_mul,one,
    integral_const,probReal_univ,one_smul] at e
  change (∫ U, (R U-1)*(R U-1) ∂μ) ≤ K-1
  linarith only [e]

theorem p4Q2PZ37BKK_drift (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (X : Obs) (K : ℝ) (up : ∀ U, RatioX b D T U ≤ K) :
    ((∫ U, X (T U) ∂μ) - (∫ U, X U ∂μ))^2 ≤ ‖I2[μ] X‖^2*(K-1) := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  let R : Obs := ⟨RatioX b D T,cr⟩
  have h := p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 (⟨fun U => X (T U),X.continuous.comp ht.1⟩ : Obs)
  change (∫ U, X (T (T U))*R U ∂μ) = ∫ U, X (T U) ∂μ at h
  simp only [inv _] at h
  have eq : ⟪I2[μ] X,I2[μ] (R-1)⟫_ℝ = (∫ U, X (T U) ∂μ) - (∫ U, X U ∂μ) := by
    rw [map_sub,inner_sub_right,p4Q2PZ37BJR_inner,p4Q2PZ37BJR_inner,h]
    simp
  have p := p4Q2PZ37BKK_price μ R K (fun U => (pr U).le) up (p4Q2PZ37BHD_first b μ hi D T ht)
  rw [← eq,← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (show |⟪I2[μ] X,I2[μ] (R-1)⟫_ℝ| ≤ ‖I2[μ] X‖*‖I2[μ] (R-1)‖ from by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (I2[μ] X) (I2[μ] (R-1))) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left p (sq_nonneg _)

theorem p4Q2PZ37BKK_residual (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (T : Cfg → Cfg) (ct : Continuous T) (X Y : Obs)
    (same : ∀ U, X (T U)-Y (T U) = X U-Y U) :
    (∫ U, X (T U) ∂μ) - (∫ U, X U ∂μ) =
    (∫ U, Y (T U) ∂μ) - (∫ U, Y U ∂μ) := by
  rw [← integral_sub (p4Q2PZ37BHD_int μ (fun U => X (T U)) (X.continuous.comp ct))
    (p4Q2PZ37BHD_int μ X X.continuous),
    ← integral_sub (p4Q2PZ37BHD_int μ (fun U => Y (T U)) (Y.continuous.comp ct))
    (p4Q2PZ37BHD_int μ Y Y.continuous)]
  apply integral_congr_ae
  filter_upwards with U
  linarith only [same U]

theorem p4Q2PZ37BKK_macro {ι : Type} (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (s : Finset ι)
    (C : ι → Finset IE) (X : ι → Obs) (n : ι → ℝ)
    (sub : ∀ i ∈ s, C i ⊆ D) (closed : ∀ i ∈ s, ClosedK D (C i))
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j))
    (own : ∀ i ∈ s, OwnK D (C i) (X i)) (size : ∀ i ∈ s, ‖I2[μ] (X i)‖ ≤ n i)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (K d N : ℝ) (hk : 0 < K) (hd : 0 < d) (hn : 0 < N)
    (up : ∀ U, RatioX b D T U ≤ K) (total : ∑ i ∈ s, n i ≤ N)
    (gain : 4*d*K*N ≤ (∫ U, (∑ i ∈ s, X i : Obs) (T U) ∂μ) -
      (∫ U, (∑ i ∈ s, X i : Obs) U ∂μ)) :
    ∃ i ∈ s, 64*d^2*N ≤ n i := by
  let Y : Obs := ∑ i ∈ s, (X i-CK b (C i) (X i))
  have same (U : Cfg) : (∑ i ∈ s, X i : Obs) (T U)-Y (T U) =
      (∑ i ∈ s, X i : Obs) U-Y U := by
    simp only [Y,Finset.sum_sub_distrib,ContinuousMap.sub_apply,sub_sub_cancel]
    simp only [ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun i h =>
      p4Q2PZ37BKK_frozen b D (C i) (closed i h) (X i) (own i h) _ _ (p4Q2PZ37BHE_out _ _ ht U)
  rw [p4Q2PZ37BKK_residual μ T ht.1 _ Y same] at gain
  have a := (pow_le_pow_left₀ (by positivity) gain 2).trans (p4Q2PZ37BKK_drift b μ hi D T ht inv Y K up)
  have h : (4*d*K*N)^2 ≤ (∑ i ∈ s, (n i)^2)*(K^2/4) := by
    exact a.trans ((mul_le_mul_of_nonneg_left (show K-1 ≤ K^2/4 by nlinarith only [sq_nonneg (K-2)])
      (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (p4Q2PZ37BKK_components b μ hi D s C X n sub closed dis own size) (by positivity)))
  have low : 64*d^2*N*N ≤ ∑ i ∈ s, (n i)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < K^2 by positivity)
    linarith only [h]
  by_contra! no
  have pos : 0 < 64*d^2*N*N := by positivity
  have non : s.Nonempty := by
    by_contra e
    rw [Finset.not_nonempty_iff_eq_empty.mp e,Finset.sum_empty] at low
    exact (not_lt_of_ge low) pos
  obtain ⟨j,hj,mx⟩ := s.exists_max_image n non
  have nn (i : ι) (hi' : i ∈ s) := (norm_nonneg _).trans (size i hi')
  have le : (∑ i ∈ s, (n i)^2) ≤ n j*N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left total (nn j hj))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi' => by rw [sq]; exact mul_le_mul_of_nonneg_right (mx i hi') (nn i hi')
  exact (not_lt_of_ge (low.trans le)) (mul_lt_mul_of_pos_right (no j hj) hn)

theorem p4Q2PZ37BKK_square (x y : G) :
    chi (y*x*x)+chi y = 2*chi x*chi (y*x) := by
  let X : Mat := x
  have det : X.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp x.property).2
  have poly : X * X + 1 = X.trace • X := by
    rw [Matrix.det_fin_two] at det
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination -det
  have eq := congrArg (fun t : Mat => Matrix.trace ((y : Mat)*t)) poly
  simp only [mul_add,mul_one,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,← mul_assoc] at eq
  change Matrix.trace ((y*x*x : G) : Mat) + Matrix.trace (y : Mat) =
    Matrix.trace (x : Mat) * Matrix.trace ((y*x : G) : Mat) at eq
  simp_rw [(p4Q2PZ37BDJ_char 0).2.2.2.2.1] at eq
  apply Complex.ofReal_injective
  push_cast
  linear_combination (norm := ring) eq / 2

theorem p4Q2PZ37BKK_perp (z : G) : ∃ u : G, chi u = 0 ∧ chi (z*u) = 0 := by
  let a := Quat (0 : Fin 3).succ
  let b := Quat (1 : Fin 3).succ
  have ha : chi a = 0 := p4Q2PZ37BHA_zero 0
  have hb : chi b = 0 := p4Q2PZ37BHA_zero 1
  have cross : chi (a⁻¹*b) = 0 := by
    have f := p4Q2PZ37BHA_frame a⁻¹
    rw [Fin.sum_univ_three,p4Q2PZ37BGH_inv,ha] at f
    change 1-(0:ℝ)^2 = chi (a⁻¹*a)^2 + chi (a⁻¹*b)^2 + chi (a⁻¹*Quat (2 : Fin 3).succ)^2 at f
    rw [inv_mul_cancel,p4Q2PZ37BHA_one] at f
    nlinarith only [f,sq_nonneg (chi (a⁻¹*Quat (2 : Fin 3).succ))]
  by_cases e : chi (z*a) = 0
  · exact ⟨a,ha,e⟩
  obtain ⟨r,u,_,h,t⟩ := p4Q2PZ37BHA_blend a b (chi (z*b)) (-chi (z*a))
  rw [cross,mul_zero,add_zero,neg_sq] at h
  have nr : r ≠ 0 := by nlinarith only [h,sq_pos_of_ne_zero e,sq_nonneg (chi (z*b))]
  have one := t 1
  rw [one_mul,one_mul,one_mul,ha,hb] at one
  refine ⟨u,(mul_eq_zero.mp (show r*chi u = 0 by linarith only [one])).resolve_left nr,?_⟩
  exact (mul_eq_zero.mp (show r*chi (z*u) = 0 by linarith only [t z])).resolve_left nr

theorem p4Q2PZ37BKK_exact (v : Ix → G) :
    ∃ a : G, MeasurePreserving (fun y : G => a*y⁻¹*a) DH DH ∧
      Function.Involutive (fun y : G => a*y⁻¹*a) ∧ ∀ y : G, Pot v (a*y⁻¹*a) = Pot v y := by
  obtain ⟨u,h⟩ := p4Q2PZ37BHA_axis v
  refine ⟨u⁻¹,(p4Q2PZ37BKI_reflect u⁻¹).1,(p4Q2PZ37BKI_reflect u⁻¹).2,fun y => ?_⟩
  rw [h,h,show u⁻¹*y⁻¹*u⁻¹*u = (y*u)⁻¹ by group,p4Q2PZ37BGH_inv]

theorem p4Q2PZ37BKK_tilt (v : Ix → G) (y : G) :
    ∃ u w : G, chi w = 0 ∧ ∀ c s : ℝ, c^2+s^2 = 1 →
      ∃ q : G, chi q = c ∧ (∀ z : G, chi (q*z) = c*chi z+s*chi (z*w)) ∧
        MeasurePreserving (fun t : G => (q*u⁻¹)*t⁻¹*(q*u⁻¹)) DH DH ∧
        Function.Involutive (fun t : G => (q*u⁻¹)*t⁻¹*(q*u⁻¹)) ∧
        Pot v y - Pot v ((q*u⁻¹)*y⁻¹*(q*u⁻¹)) = 2*s^2*Pot v y := by
  obtain ⟨u,h⟩ := p4Q2PZ37BHA_axis v
  let z := (y*u)⁻¹
  obtain ⟨w,hw,perp⟩ := p4Q2PZ37BKK_perp z
  refine ⟨u,w,hw,fun c s unit => ?_⟩
  obtain ⟨q,_,e⟩ := p4Q2PZ37BKI_axis w hw c s unit
  have cq : chi q = c := by simpa only [mul_one,one_mul,p4Q2PZ37BHA_one,hw,mul_zero,add_zero] using e 1
  refine ⟨q,cq,e,(p4Q2PZ37BKI_reflect (q*u⁻¹)).1,(p4Q2PZ37BKI_reflect (q*u⁻¹)).2,?_⟩
  have cz : chi z = chi (y*u) := p4Q2PZ37BGH_inv _
  have t := p4Q2PZ37BKK_square q z
  have ez : chi (z*q) = c*chi (y*u) := by
    rw [p4Q2PZ37BJY_cyc z q,e,perp,mul_zero,add_zero,cz]
  rw [cq,cz,ez] at t
  have eq : chi (q*z*q) = (1-2*s^2)*chi (y*u) := by
    rw [mul_assoc,p4Q2PZ37BJY_cyc q]
    linear_combination t + 2*chi (y*u)*unit
  rw [h,h,show q*u⁻¹*y⁻¹*(q*u⁻¹)*u = q*z*q by unfold z; group,eq]
  ring

theorem p4Q2PZ37BKK_null (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T)
    (preserve : ∀ U, ActK (Inc D) (T U) = ActK (Inc D) U) (F : Obs) :
    (∫ U, F (T U) ∂μ) = ∫ U, F U ∂μ := by
  have h := p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 F
  have eq (U : Cfg) : RatioX b D T U = 1 := by
    change Real.exp (-b * ActK (Inc D) (T U)) / Real.exp (-b * ActK (Inc D) U) = 1
    rw [preserve U,div_self (Real.exp_pos _).ne']
  simpa only [eq,mul_one] using h

theorem p4Q2PZ37BKK_pair (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T) (M : Obs) :
    (∫ U, (1-RatioX b D T U)*(M (T U)-M U) ∂μ) =
      2*((∫ U, M (T U) ∂μ) - (∫ U, M U ∂μ)) := by
  let G₀ : Obs := ⟨fun U => M (T U)-M U,(M.continuous.comp ht.1).sub M.continuous⟩
  have e := p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 G₀
  have c : Continuous (fun U => G₀ (T U)*RatioX b D T U) :=
    (G₀.continuous.comp ht.1).mul (p4Q2PZ37BGX_ratio b D T ht.1).1
  calc
    _ = ∫ U, G₀ U + G₀ (T U)*RatioX b D T U ∂μ := by
      apply integral_congr_ae
      filter_upwards with U
      change _ = M (T U)-M U+(M (T (T U))-M (T U))*RatioX b D T U
      rw [inv U]
      ring
    _ = 2*(∫ U, G₀ U ∂μ) := by
      rw [integral_add (p4Q2PZ37BHD_int μ G₀ G₀.continuous)
        (p4Q2PZ37BHD_int μ (fun U => G₀ (T U)*RatioX b D T U) c),e,two_mul]
    _ = _ := by
      rw [← integral_sub (p4Q2PZ37BHD_int μ (fun U => M (T U)) (M.continuous.comp ht.1))
        (p4Q2PZ37BHD_int μ M M.continuous)]
      rfl

theorem p4Q2PZ37BKK_response (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (F M : Obs) (X : ℕ → Obs) (N : ℕ) (hn : 0 < N) (m σ : ℝ)
    (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖^2 ≤ 1)
    (splitF : F-M = (N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, (X i-CJ b i (X i))))
    (K : ℝ) (up : ∀ U, RatioX b D T U ≤ K) :
    (((∫ U, F (T U) ∂μ) - (∫ U, F U ∂μ)) -
      ((∫ U, M (T U) ∂μ) - (∫ U, M U ∂μ)))^2 ≤ (K-1)/N := by
  have h := p4Q2PZ37BKK_drift b μ hi D T ht inv (F-M) K up
  have hK : 0 ≤ K-1 := by
    obtain ⟨c,p⟩ := p4Q2PZ37BGX_ratio b D T ht.1
    exact (sq_nonneg _).trans (p4Q2PZ37BKK_price μ ⟨_,c⟩ K (fun U => (p U).le) up
      (p4Q2PZ37BHD_first b μ hi D T ht))
  have v : ‖I2[μ] (F-M)‖^2 ≤ 1/N := by
    rw [splitF]
    exact p4Q2PZ37BKJ_wilson b μ hi X m σ val N hn unit
  simp only [ContinuousMap.sub_apply] at h
  rw [integral_sub (p4Q2PZ37BHD_int μ (fun U => F (T U)) (F.continuous.comp ht.1))
    (p4Q2PZ37BHD_int μ (fun U => M (T U)) (M.continuous.comp ht.1)),
    integral_sub (p4Q2PZ37BHD_int μ F F.continuous) (p4Q2PZ37BHD_int μ M M.continuous)] at h
  have t := h.trans (mul_le_mul_of_nonneg_right v hK)
  rw [div_mul_eq_mul_div,one_mul] at t
  linarith only [t]

theorem p4Q2PZ37BKK_entropy {ι : Type} (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset ι) (w cost : ι → ℝ) (H : ι → Obs) (B P : Obs)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1) (L J bad : ℝ)
    (budget : (∑ i ∈ s, w i*(cost i + Real.log (w i))) ≤ L)
    (piece : ∀ i ∈ s, Real.exp (-(cost i)) ≤ ∫ U, H i U ∂μ)
    (overlap : ∀ U, (∑ i ∈ s, H i U) ≤ J*P U+B U)
    (loss : (∫ U, B U ∂μ) ≤ bad) :
    Real.exp (-L) ≤ J*(∫ U, P U ∂μ)+bad := by
  have it (i : ι) (_ : i ∈ s) : Integrable (fun U => H i U) μ :=
    p4Q2PZ37BHD_int μ _ (H i).continuous
  have ip := p4Q2PZ37BHD_int μ P P.continuous
  have ib := p4Q2PZ37BHD_int μ B B.continuous
  have k := integral_mono (integrable_finset_sum s it) ((ip.const_mul J).add ib) overlap
  change (∫ U, ∑ i ∈ s, H i U ∂μ) ≤ ∫ U, J*P U+B U ∂μ at k
  rw [integral_finset_sum s it,integral_add (ip.const_mul J) ib,integral_const_mul] at k
  exact (p4Q2PZ37BKA_entropy s w cost pos prob L budget).trans
    ((Finset.sum_le_sum piece).trans (k.trans (add_le_add le_rfl loss)))

theorem p4Q2PZ37BKK_gain (g h K d L J bad err N : ℝ) (hj : 0 < J) (he : 0 ≤ err)
    (cover : Real.exp (-L) ≤ J*(2*h)+bad) (noise : (g-h)^2 ≤ (K-1)/N)
    (scale : (K-1)/N ≤ err^2) (margin : 2*J*(4*d*K+err)+bad ≤ Real.exp (-L)) :
    4*d*K ≤ g := by
  have a : h-err ≤ g := by nlinarith only [he,noise.trans scale]
  have c : 4*d*K+err ≤ h := by
    apply le_of_mul_le_mul_left _ hj
    linarith only [margin,cover]
  linarith only [a,c]

theorem p4Q2PZ37BKK_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (b : ℝ) (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (T : Cfg → Cfg)
    (ht : GoodV (BeltK N) T) (inv : Function.Involutive T)
    (K d : ℝ) (hk0 : 0 < K) (hd : 0 < d)
    (up : ∀ U, RatioX b (BeltK N) T U ≤ K)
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
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b (BeltK N) T ht.1
  have h := p4Q2PZ37BGX_change b μ hi (BeltK N) T ht.1 ht.2
    (⟨fun U => F (T U),F.continuous.comp ht.1⟩ : Obs)
  change (∫ U, F (T (T U))*RatioX b (BeltK N) T U ∂μ) = ∫ U, F (T U) ∂μ at h
  simp only [inv _] at h
  exact p4Q2PZ37BKJ_joint μ A hnorm y unit N hn m σ F f shape one gram
    ⟨_,cr⟩ K d hk0 hd (fun U => (pr U).le) up (gain.trans_eq h.symm)
    k hk v hv cap short W err tail small a c δ ha hc hd' span V dense tiny localGap

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_belt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_touch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_cluster
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_frozen
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_orth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_components
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_price
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_drift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_residual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_macro
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_perp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_exact
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_tilt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_null
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_entropy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKK_joint
