import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTransportObstructionV1_PZ37BKI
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

theorem p4Q2PZ37BKJ_height (p : IP) (k : Fin 4) :
    (IR p k).1 3 = p.1 3 ∨ (IR p k).1 3 = p.1 3 + 1 := by
  fin_cases k
  · exact Or.inl rfl
  · change p.1 3 + (if (3 : Fin 4) = p.2.1.1 then 1 else 0) = p.1 3 ∨
      p.1 3 + (if (3 : Fin 4) = p.2.1.1 then 1 else 0) = p.1 3 + 1
    split <;> simp
  · change p.1 3 + (if (3 : Fin 4) = p.2.1.2 then 1 else 0) = p.1 3 ∨
      p.1 3 + (if (3 : Fin 4) = p.2.1.2 then 1 else 0) = p.1 3 + 1
    split <;> simp
  · exact Or.inl rfl

theorem p4Q2PZ37BKJ_separate (i j : ℕ) (ne : i ≠ j) (p : IP)
    (k : Fin 4) (hit : IR p k = EJ i) (l : Fin 4) : IR p l ≠ EJ j := by
  intro e
  have a := p4Q2PZ37BKJ_height p k
  have b := p4Q2PZ37BKJ_height p l
  rw [hit] at a
  rw [e] at b
  change ((2*i : ℕ) : ℤ) = p.1 3 ∨ ((2*i : ℕ) : ℤ) = p.1 3 + 1 at a
  change ((2*j : ℕ) : ℤ) = p.1 3 ∨ ((2*j : ℕ) : ℤ) = p.1 3 + 1 at b
  omega

theorem p4Q2PZ37BKJ_local (i : ℕ) (X : Obs) (m σ : ℝ)
    (val : ∀ U, X U = (WilsonX (LoopG i) U-m)/σ) : LocJ i X := by
  intro U V h
  have eq : IH U (PJ i) = IH V (PJ i) := by
    unfold p4Q2PZ37AYE_holonomy
    rw [h 0,h 1,h 2,h 3]
  have e : WilsonX (LoopG i) U = WilsonX (LoopG i) V :=
    congrArg chi ((p4Q2PZ37BCO_face (PJ i) U).2.trans
      (eq.trans (p4Q2PZ37BCO_face (PJ i) V).2.symm))
  exact (val U).trans ((congrArg (fun x : ℝ => (x-m)/σ) e).trans (val V).symm)

theorem p4Q2PZ37BKJ_six (i : ℕ) :
    ∃ (p : Ix → IP) (j : Ix → Fin 4) (a : Ix), Chart (EJ i) p j ∧ p a = PJ i ∧
      ∀ (U : Cfg) (b : ℝ), (∫ V, WilsonX (LoopG i) V ∂(SK b {EJ i} U)) =
        Resp (Six U p j) (Six U p j a) b := by
  obtain ⟨p,j,h⟩ := p4Q2PZ37BGL_chart (EJ i)
  have mem : PJ i ∈ Inc {EJ i} :=
    (p4Q2PZ37AYE_incident_mem _ _).mpr ⟨EJ i,Finset.mem_singleton_self _,0,rfl⟩
  rw [← h.2.1] at mem
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp mem
  refine ⟨p,j,a,h,ha,fun U b => ?_⟩
  have eq := p4Q2PZ37BGL_observe (EJ i) p j h U b a
  rw [ha] at eq
  refine Eq.trans ?_ eq
  exact integral_congr_ae (Eventually.of_forall fun V =>
    congrArg chi (p4Q2PZ37BCO_face (PJ i) V).2)

theorem p4Q2PZ37BKJ_frozen (b : ℝ) (i j : ℕ) (X : Obs) (loc : LocJ i X)
    (U V : Cfg) (off : OffJ j U V) : CJ b i X U = CJ b i X V := by
  obtain ⟨p,k,h⟩ := p4Q2PZ37BGL_chart (EJ i)
  have same (q : IP) (t : Fin 4) (ht : IR q t = EJ i) (y : G) (l : Fin 4) :
      Put U (EJ i) y (IR q l) = Put V (EJ i) y (IR q l) := by
    by_cases e : IR q l = EJ i
    · simp only [if_pos e]
    · simp only [if_neg e]
      apply off
      by_cases ne : i = j
      · subst j; exact e
      exact p4Q2PZ37BKJ_separate i j ne q t ht l
  have pot (y : G) : Pot (Six U p k) y = Pot (Six V p k) y := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hit : IR (p a) (k a) = EJ i := congrFun h.2.2 a
    have l := p4Q2PZ37BGL_face U (p a) (k a) y
    have r := p4Q2PZ37BGL_face V (p a) (k a) y
    rw [hit] at l r
    refine l.symm.trans (Eq.trans ?_ r)
    have e := same (p a) (k a) hit y
    unfold p4Q2PZ37AYE_holonomy
    rw [e 0,e 1,e 2,e 3]
  have wt : Wt (Six U p k) b = Wt (Six V p k) b :=
    funext fun y => congrArg Real.exp (congrArg (fun x : ℝ => b*x) (pot y))
  have ex : (fun y => X (Put U (EJ i) y)) = fun y => X (Put V (EJ i) y) :=
    funext fun y => loc _ _ (same (PJ i) 0 rfl y)
  change (∫ W, X W ∂(SK b {EJ i} U)) = ∫ W, X W ∂(SK b {EJ i} V)
  rw [p4Q2PZ37BGL_kernel _ p k h U b X X.continuous,
    p4Q2PZ37BGL_kernel _ p k h V b X X.continuous]
  simp only [show ∀ y, X (Put U (EJ i) y) = X (Put V (EJ i) y) from congrFun ex,
    show ∀ y, Wt (Six U p k) b y = Wt (Six V p k) b y from congrFun wt]

theorem p4Q2PZ37BKJ_test (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i : ℕ) (X H : Obs)
    (fixH : ∀ U V, OffJ i U V → H U = H V) :
    (∫ U, H U*X U ∂μ) = ∫ U, H U*CJ b i X U ∂μ := by
  exact p4Q2PZ37BJA_refresh b μ {EJ i} (hi _) H H.continuous.measurable
    (p4Q2PZ37BHD_int μ H H.continuous)
    (fun U V e => fixH U V fun l hl => e l (by simpa using hl)) X

theorem p4Q2PZ37BKJ_product (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (X : ℕ → Obs)
    (loc : ∀ i, LocJ i (X i)) (s : Finset ℕ) (H : Obs)
    (extH : ∀ i ∈ s, ∀ U V, OffJ i U V → H U = H V) :
    (∫ U, H U*(∏ i ∈ s, X i U) ∂μ) =
      ∫ U, H U*(∏ i ∈ s, CJ b i (X i) U) ∂μ := by
  induction s using Finset.induction_on generalizing H with
  | empty => simp
  | @insert i s hs ih =>
    let P : Obs := ⟨fun U => ∏ j ∈ s, X j U,continuous_finset_prod s fun j _ => (X j).continuous⟩
    have test := p4Q2PZ37BKJ_test b μ hi i (X i) (H*P) (by
      intro U V e
      change H U*(∏ j ∈ s, X j U) = H V*(∏ j ∈ s, X j V)
      rw [extH i (Finset.mem_insert_self _ _) U V e]
      congr 1
      refine Finset.prod_congr rfl fun j hj => loc j U V fun k => e _ ?_
      exact p4Q2PZ37BKJ_separate j i (fun eq => hs (eq ▸ hj)) (PJ j) 0 rfl k)
    have rest := ih (H*CJ b i (X i)) (by
      intro j hj U V e
      exact congrArg₂ (fun x y : ℝ => x*y) (extH j (Finset.mem_insert_of_mem hj) U V e)
        (p4Q2PZ37BKJ_frozen b i j (X i) (loc i) U V e))
    simp only [Finset.prod_insert hs]
    calc
      _ = ∫ U, H U*(∏ j ∈ s, X j U)*X i U ∂μ := by
        apply integral_congr_ae
        filter_upwards with U
        ring
      _ = ∫ U, H U*(∏ j ∈ s, X j U)*CJ b i (X i) U ∂μ := test
      _ = ∫ U, H U*CJ b i (X i) U*(∏ j ∈ s, X j U) ∂μ := by
        apply integral_congr_ae
        filter_upwards with U
        ring
      _ = ∫ U, H U*CJ b i (X i) U*(∏ j ∈ s, CJ b j (X j) U) ∂μ := rest
      _ = _ := by simp only [mul_assoc]

theorem p4Q2PZ37BKJ_orth (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i : ℕ) (X H : Obs)
    (fixH : ∀ U V, OffJ i U V → H U = H V) :
    ⟪I2[μ] H,I2[μ] (X-CJ b i X)⟫_ℝ = 0 := by
  rw [map_sub,inner_sub_right,p4Q2PZ37BJR_inner,p4Q2PZ37BJR_inner]
  exact sub_eq_zero.mpr (p4Q2PZ37BKJ_test b μ hi i X H fixH)

theorem p4Q2PZ37BKJ_diagonal (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (i : ℕ) (X : Obs) (loc : LocJ i X) :
    ‖I2[μ] (X-CJ b i X)‖^2 + ‖I2[μ] (CJ b i X)‖^2 = ‖I2[μ] X‖^2 := by
  have h := p4Q2PZ37BKJ_orth b μ hi i X (CJ b i X) (p4Q2PZ37BKJ_frozen b i i X loc)
  rw [map_sub,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm] at h
  rw [map_sub,norm_sub_sq_real]
  linarith only [h]

theorem p4Q2PZ37BKJ_variance (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (X : ℕ → Obs)
    (loc : ∀ i, LocJ i (X i)) (N : ℕ) (hn : 0 < N)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖^2 ≤ 1) :
    ‖I2[μ] ((N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, (X i-CJ b i (X i))))‖^2 ≤ 1/N := by
  let Y := fun i => X i-CJ b i (X i)
  have h : ‖∑ i ∈ Finset.range N, I2[μ] (Y i)‖^2 ≤ (N:ℝ) := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    calc
      _ ≤ ∑ _i ∈ Finset.range N, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i hi'
        rw [inner_sum,Finset.sum_eq_single_of_mem i hi']
        · rw [real_inner_self_eq_norm_sq]
          exact (le_add_of_nonneg_right (sq_nonneg _)).trans
            ((p4Q2PZ37BKJ_diagonal b μ hi i (X i) (loc i)).le.trans (unit i (Finset.mem_range.mp hi')))
        · intro j _ ne
          apply p4Q2PZ37BKJ_orth b μ hi j (X j) (Y i)
          intro U V e
          have x : X i U = X i V := loc i U V fun k =>
            e _ (p4Q2PZ37BKJ_separate i j ne.symm (PJ i) 0 rfl k)
          exact congrArg₂ (fun a c : ℝ => a-c) x (p4Q2PZ37BKJ_frozen b i j (X i) (loc i) U V e)
      _ = _ := by simp
  rw [map_smul,map_sum,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  have pos : (N:ℝ) ≠ 0 := by positivity
  field_simp

theorem p4Q2PZ37BKJ_wilson (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (X : ℕ → Obs)
    (m σ : ℝ) (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (N : ℕ) (hn : 0 < N) (unit : ∀ i < N, ‖I2[μ] (X i)‖^2 ≤ 1) :
    ‖I2[μ] ((N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, (X i-CJ b i (X i))))‖^2 ≤ 1/N := by
  exact p4Q2PZ37BKJ_variance b μ hi X (fun i => p4Q2PZ37BKJ_local i (X i) m σ (val i)) N hn unit

theorem p4Q2PZ37BKJ_block (D : Finset IE) (b : Cfg → IE → G)
    (cb : ∀ e, Continuous (fun U => b U e))
    (dep : ∀ U V : Cfg, (∀ e ∉ D, U e = V e) → b U = b V) :
    GoodV D (RflJ D b) ∧ Function.Involutive (RflJ D b) ∧
    ∀ U : Cfg, ∀ e ∉ D, RflJ D b U e = U e := by
  have fixed (U : Cfg) (e : IE) (he : e ∉ D) : RflJ D b U e = U e := if_neg he
  refine ⟨⟨?_,?_⟩,?_,fixed⟩
  · apply continuous_pi
    intro e
    by_cases he : e ∈ D
    · simp only [if_pos he]
      exact ((cb e).mul (continuous_apply e).inv).mul (cb e)
    · simp only [if_neg he]
      exact continuous_apply e
  · intro A
    let f := fun (e : ↥D) (y : G) => b A e.val*y⁻¹*b A e.val
    have mp : MeasurePreserving (fun x : ↥D → G => fun e => f e (x e)) (HaarU D) (HaarU D) :=
      measurePreserving_pi (fun _ : ↥D => DH) (fun _ : ↥D => DH) (f := f)
        (fun e => (p4Q2PZ37BKI_reflect (b A e.val)).1)
    refine ⟨_,mp,?_⟩
    intro x
    have eq : b (Patch D A x) = b A := dep _ _ fun e he => by
      rw [p4Q2PZ37AYF_patch,dif_neg he]
    funext e
    by_cases he : e ∈ D
    · simp only [if_pos he,eq,p4Q2PZ37AYF_patch,dif_pos he,f]
    · simp only [if_neg he,p4Q2PZ37AYF_patch,dif_neg he]
  · intro U
    have eq := dep _ U (fixed U)
    funext e
    by_cases he : e ∈ D
    · simp only [if_pos he,eq]
      group
    · simp only [if_neg he]

theorem p4Q2PZ37BKJ_pivot (D : Finset IE) (p : IE → IE) (out : ∀ e, p e ∉ D) :
    GoodV D (RflJ D (fun U e => U (p e))) ∧
    Function.Involutive (RflJ D (fun U e => U (p e))) := by
  have h := p4Q2PZ37BKJ_block D (fun U e => U (p e)) (fun e => continuous_apply (p e))
    (fun _ _ ext => funext fun e => ext _ (out e))
  exact ⟨h.1,h.2.1⟩

theorem p4Q2PZ37BKJ_gate (t q d : ℝ) (hd : 0 < d) (lo : 0 ≤ q) (up : q ≤ 1) :
    4*d*(t*q) ≤ 8*d^2 + 4*d^2*(t*t) + GateH 1 d t := by
  have eg : 0 ≤ GateH 1 d t := le_min zero_le_one (le_max_left _ _)
  by_cases h : 2*d ≤ t
  · have e : GateH 1 d t = 1 :=
      min_eq_left (le_max_of_le_right ((le_div_iff₀ hd).mpr (by linarith only [h])))
    rw [e]
    have le := mul_le_mul_of_nonneg_left up (show 0 ≤ t by linarith only [h,hd])
    linarith only [mul_le_mul_of_nonneg_left le hd.le,sq_nonneg (2*d*t-1),sq_nonneg d]
  have le : t*q ≤ 2*d := by
    calc
      _ ≤ 2*d*q := mul_le_mul_of_nonneg_right (not_le.mp h).le lo
      _ ≤ _ := by nlinarith only [hd,up]
  linarith only [mul_le_mul_of_nonneg_left le hd.le,eg,sq_nonneg (d*t)]

theorem p4Q2PZ37BKJ_dual (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (F Q : Obs) (s d : ℝ) (hd : 0 < d) (sign : s = 1 ∨ s = -1)
    (lo : ∀ U, 0 ≤ Q U) (up : ∀ U, Q U ≤ 1) (cap : ‖I2[μ] F‖^2 ≤ 1)
    (gain : 4*d ≤ ∫ U, (s*F U)*Q U ∂μ) :
    4*d^2 ≤ ∫ U, GateH s d (F U) ∂μ := by
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner] at cap
  have ix := p4Q2PZ37BHD_int μ _ ((continuous_const.mul F.continuous).mul Q.continuous :
    Continuous (fun U => (s*F U)*Q U))
  have iy : Integrable (fun U => F U*F U) μ := p4Q2PZ37BHD_int μ _ (F.continuous.mul F.continuous)
  have iz : Integrable (fun U => GateH s d (F U)) μ :=
    p4Q2PZ37BHD_int μ _ (continuous_const.min (continuous_const.max
      (((continuous_const.mul F.continuous).sub continuous_const).div_const _)))
  have a : Integrable (fun U => 8*d^2+4*d^2*(F U*F U)) μ :=
    (integrable_const (μ := μ) (8*d^2)).add (iy.const_mul (4*d^2))
  have h := integral_mono (ix.const_mul (4*d)) (a.add iz)
    (fun U => by
      change 4*d*(s*F U*Q U) ≤ 8*d^2+4*d^2*(F U*F U)+GateH s d (F U)
      have g := p4Q2PZ37BKJ_gate (s*F U) (Q U) d hd (lo U) (up U)
      rcases sign with rfl|rfl <;> simpa only [one_mul,neg_mul,mul_neg,neg_neg] using g)
  change (∫ U, 4*d*(s*F U*Q U) ∂μ) ≤
    ∫ U, 8*d^2+4*d^2*(F U*F U)+GateH s d (F U) ∂μ at h
  rw [integral_add a iz,integral_add (integrable_const _) (iy.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at h
  linarith only [h,mul_le_mul_of_nonneg_left gain hd.le,mul_le_mul_of_nonneg_left cap (sq_nonneg d)]

theorem p4Q2PZ37BKJ_both (μ : Measure Cfg) [IsProbabilityMeasure μ] (F R : Obs)
    (K d : ℝ) (hk : 0 < K) (hd : 0 < d)
    (lo : ∀ U, 0 ≤ R U) (up : ∀ U, R U ≤ K)
    (zero : (∫ U, F U ∂μ) = 0) (cap : ‖I2[μ] F‖^2 ≤ 1)
    (gain : 4*d*K ≤ ∫ U, F U*R U ∂μ) :
    ∀ s : ℝ, s = 1 ∨ s = -1 → 4*d^2 ≤ ∫ U, GateH s d (F U) ∂μ := by
  let Q : Obs := ⟨fun U => R U/K,R.continuous.div_const _⟩
  have l (U : Cfg) : 0 ≤ Q U := div_nonneg (lo U) hk.le
  have u (U : Cfg) : Q U ≤ 1 := (div_le_iff₀ hk).mpr (by simpa using up U)
  have g : 4*d ≤ ∫ U, F U*Q U ∂μ := by
    change 4*d ≤ ∫ U, F U*(R U/K) ∂μ
    simp only [← mul_div_assoc,integral_div]
    exact (le_div_iff₀ hk).mpr gain
  intro s hs
  rcases hs with rfl|rfl
  · exact p4Q2PZ37BKJ_dual μ F Q 1 d hd (Or.inl rfl) l u cap (by simpa using g)
  · refine p4Q2PZ37BKJ_dual μ F (1-Q) (-1) d hd (Or.inr rfl)
      (fun U => sub_nonneg.mpr (u U)) (fun U => sub_le_self _ (l U)) cap ?_
    have e : (fun U => -1*F U*(1-Q : Obs) U) = fun U => F U*Q U-F U := by
      funext U
      change -1*F U*(1-Q U) = _
      ring
    rw [e,integral_sub (p4Q2PZ37BHD_int μ (fun U => F U*Q U) (F.continuous.mul Q.continuous))
      (p4Q2PZ37BHD_int μ _ F.continuous),zero,sub_zero]
    exact g

theorem p4Q2PZ37BKJ_transport (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ)
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (F : Obs) (K d : ℝ) (hk : 0 < K) (hd : 0 < d)
    (up : ∀ U, RatioX β D T U ≤ K) (zero : (∫ U, F U ∂μ) = 0)
    (cap : ‖I2[μ] F‖^2 ≤ 1) (gain : 4*d*K ≤ ∫ U, F (T U) ∂μ) :
    ∀ s : ℝ, s = 1 ∨ s = -1 → 4*d^2 ≤ ∫ U, GateH s d (F U) ∂μ := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  refine p4Q2PZ37BKJ_both μ F ⟨RatioX β D T,cr⟩ K d hk hd (fun U => (pr U).le) up zero cap ?_
  have h := p4Q2PZ37BGX_change β μ hi D T ht.1 ht.2 (⟨fun U => F (T U),F.continuous.comp ht.1⟩ : Obs)
  change (∫ U, F (T (T U))*RatioX β D T U ∂μ) = ∫ U, F (T U) ∂μ at h
  simp only [inv _] at h
  exact gain.trans_eq h.symm

theorem p4Q2PZ37BKJ_stationary (u : G) (hu : chi u = 0) (c s : ℝ)
    (unit : c^2+s^2 = 1) (hc : 0 ≤ c) :
    ∃ q : G, MeasurePreserving (fun x => q*x) DH DH ∧
    ∀ (v : Ix → G) (y : G), (∑ i : Ix, chi (y*v i*u)) = 0 →
      Pot v y - Pot v (q*y) ≤ 6*s^2 := by
  obtain ⟨q,hq,e⟩ := p4Q2PZ37BKI_axis u hu c s unit
  refine ⟨q,hq,fun v y flat => ?_⟩
  have eq : Pot v (q*y) = c*Pot v y := by
    calc
      _ = ∑ i : Ix, (c*chi (y*v i)+s*chi (y*v i*u)) :=
        Finset.sum_congr rfl fun i _ => by rw [mul_assoc q y,e]
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,flat,mul_zero,add_zero]
  have bound : Pot v y ≤ 6 := by
    calc
      _ ≤ ∑ _i : Ix, (1:ℝ) := Finset.sum_le_sum fun i _ => (abs_le.mp (p4Q2PZ37AWJ_char_abs _)).2
      _ = _ := by norm_num [Fintype.card_prod]
  have h : c ≤ 1 := by nlinarith only [unit,sq_nonneg s]
  rw [eq]
  linarith only [unit,mul_nonneg hc (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr h)]

theorem p4Q2PZ37BKJ_lower (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (F R : Obs) (K d : ℝ) (hk : 0 < K) (hd : 0 < d)
    (lo : ∀ U, 0 ≤ R U) (up : ∀ U, R U ≤ K)
    (gain : 4*d*K ≤ ∫ U, F U*R U ∂μ) :
    16*d^2 ≤ ‖I2[μ] F‖^2 := by
  have h : ‖I2[μ] R‖^2 ≤ K^2 := by
    rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner]
    have k := integral_mono (p4Q2PZ37BHD_int μ _ (R.continuous.mul R.continuous))
      (integrable_const (K*K)) (fun U => mul_self_le_mul_self (lo U) (up U))
    simpa only [integral_const,probReal_univ,one_smul,sq] using k
  have hr : ‖I2[μ] R‖ ≤ K := by nlinarith only [h,hk]
  rw [← p4Q2PZ37BJR_inner] at gain
  have a : 4*d ≤ ‖I2[μ] F‖ := by
    apply le_of_mul_le_mul_right _ hk
    exact gain.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))
  linarith only [mul_self_le_mul_self (show 0 ≤ 4*d by positivity) a]

theorem p4Q2PZ37BKJ_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (R : Obs) (K d : ℝ) (hk0 : 0 < K) (hd : 0 < d)
    (lo : ∀ U, 0 ≤ R U) (up : ∀ U, R U ≤ K)
    (gain : 4*d*K ≤ ∫ U, F U*R U ∂μ)
    (k : ℕ) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v) (cap : v ≤ 16*d^2)
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd' : 0 < δ) (span : δ ≤ 4*a*k)
    (V : Submodule ℝ H) (dense : Dense (V : Set H)) (tiny : c*a ≤ 1)
    (localGap : ∀ x ∈ V, ‖x‖ = 1 → c*a ≤ 1-‖(A^2) x‖^2) :
    v/2*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2 ∧
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  have var : v*N^2 ≤ ‖∑ i ∈ Finset.range N, I2[μ] (f i)‖^2 := by
    rw [p4Q2PZ37BKH_sum μ N hn m σ F f shape one,mul_comm v]
    exact mul_le_mul_of_nonneg_left
      (cap.trans (p4Q2PZ37BKJ_lower μ F R K d hk0 hd lo up gain)) (sq_nonneg _)
  exact ⟨(p4Q2PZ37BKG_prefix A hnorm y unit (fun i => I2[μ] (f i)) gram N (2*k) hn hk v short var).1,
    p4Q2PZ37BKH_joint A hnorm y unit (fun i => I2[μ] (f i)) gram N k hn hk v hv short var
      W err tail small a c δ ha hc hd' span V dense tiny localGap⟩

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_height
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_separate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_six
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_frozen
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_test
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_product
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_orth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_diagonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_variance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_wilson
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_pivot
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_gate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_both
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_stationary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKJ_joint
