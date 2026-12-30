import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonCollectiveV1_PZ37BKR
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

local notation "Zs" => (fun t : ℝ => ∫ y : G, Real.exp (t*chi y) ∂DH)
local notation "PickS" => (fun (ε : ℝ) (S : Obs) (U V : Cfg) => (1+ε*(S V-S U)/2)/2)

theorem p4Q2PZ37BKS_radial (f : ℝ → ℝ) (cf : Continuous f) (g h : G) (a b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ r^2 = a^2+b^2+2*a*b*chi (g⁻¹*h) ∧
      (∫ y : G, f (a*chi (y*g)+b*chi (y*h)) ∂DH) = ∫ y : G, f (r*chi y) ∂DH := by
  obtain ⟨r,u,hr,h2,e⟩ := p4Q2PZ37BHA_blend g h a b
  refine ⟨r,hr,h2,?_⟩
  simp_rw [e]
  have mp : MeasurePreserving (fun y => y*u) DH DH := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 u
  have c : Continuous (fun y : G => f (r*chi y)) :=
    cf.comp (continuous_const.mul p4Q2PZ37AWJ_char_cont)
  have z := integral_map_of_stronglyMeasurable (μ := DH) mp.measurable c.stronglyMeasurable
  rw [mp.map_eq] at z
  exact z.symm

theorem p4Q2PZ37BKS_midpoint (g h : G) (a b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ 4*r^2 = (a+b)^2-a*b*Chord g h^2 ∧
      (∫ y : G, Real.exp (a/2*chi (y*g))*Real.exp (b/2*chi (y*h)) ∂DH) = Zs r := by
  obtain ⟨r,hr,h2,e⟩ := p4Q2PZ37BKS_radial Real.exp Real.continuous_exp g h (a/2) (b/2)
  refine ⟨r,hr,?_,?_⟩
  · rw [p4Q2PZ37BGM_square]
    linear_combination 4*h2
  simp_rw [← Real.exp_add]
  exact e

theorem p4Q2PZ37BKS_qeight (x y : G) :
    (∑ k : Fin 4, chi (y*(Quat k*x)*(Quat k*x))) = -2*chi y := by
  have h := p4Q2PZ37BGZ_orbit x (x*y)
  rw [inv_mul_cancel_left] at h
  have e (k : Fin 4) : chi (y*(Quat k*x)*(Quat k*x)) =
      2*(CoordZ x k * CoordZ (x*y) k)-chi y := by
    have a := p4Q2PZ37BKK_square (Quat k*x) y
    have cyc : chi (y*(Quat k*x)) = chi (Quat k*(x*y)) := by
      rw [p4Q2PZ37BJY_cyc y (Quat k*x),mul_assoc]
    change chi (y*(Quat k*x)*(Quat k*x)) = 2*(chi (Quat k*x)*chi (Quat k*(x*y)))-chi y
    rw [← cyc]
    linarith only [a]
  simp_rw [e]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,h]
  norm_num
  ring

theorem p4Q2PZ37BKS_distance (x y : G) :
    4 ≤ ∑ k : Fin 4, Chord y ((Quat k*x)*(Quat k*x))^2 := by
  have e (k : Fin 4) : Chord y ((Quat k*x)*(Quat k*x))^2 =
      2-2*chi (y⁻¹*(Quat k*x)*(Quat k*x)) := by
    rw [p4Q2PZ37BGM_square,mul_assoc y⁻¹]
    ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,p4Q2PZ37BKS_qeight]
  have h := (abs_le.mp (p4Q2PZ37AWJ_char_abs y⁻¹)).1
  norm_num
  linarith

theorem p4Q2PZ37BKS_gauge (x y : G) (a : Fin 4 → ℝ) (k : ℝ) (hk : 0 < k)
    (cap : ∀ j, (a j)^2 ≤ 1/(1+k*Chord y ((Quat j*x)*(Quat j*x))^2)) :
    (∑ j : Fin 4, (a j)^2)/4 ≤ 1-k/(1+4*k) := by
  let d := fun j : Fin 4 => Chord y ((Quat j*x)*(Quat j*x))^2
  have hd (j : Fin 4) : d j ≤ 4 := by
    unfold d
    rw [p4Q2PZ37BGM_square]
    linarith [(abs_le.mp (p4Q2PZ37AWJ_char_abs (y⁻¹*((Quat j*x)*(Quat j*x))))).1]
  have h (j : Fin 4) : (a j)^2 ≤ 1-k/(1+4*k)*d j := by
    have hp : 0 ≤ d j := sq_nonneg _
    apply (cap j).trans
    change 1/(1+k*d j) ≤ _
    rw [div_le_iff₀ (by positivity : 0 < 1+k*d j)]
    have b : k/(1+4*k)*(1+k*d j) ≤ k := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1+4*k)]
      nlinarith only [mul_le_mul_of_nonneg_left (hd j) (sq_nonneg k)]
    linarith only [mul_le_mul_of_nonneg_right b hp]
  have s := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at s
  have m : 4 ≤ ∑ j, d j := p4Q2PZ37BKS_distance x y
  have z : (∑ _j : Fin 4, (1:ℝ)) = 4 := by norm_num
  rw [z] at s
  linarith only [s,mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ k/(1+4*k))]

theorem p4Q2PZ37BKS_transverse (b r s D V : ℝ)
    (hb : 1 ≤ b) (hr : 1/48 ≤ r) (hs : 1/96 ≤ s)
    (hd : 1/(64*(1+6*b)) ≤ D) (hu : D ≤ 1)
    (bound : b^4*r^2*s^2*D*(1-D/4) ≤ 4*(4+6*b)^3*V) :
    (1/48)^2*(1/96)^2*(1/448)*(3/4)/(4*10^3) ≤ V := by
  have bp : 0 < b := by linarith
  have rp : 0 < r := by linarith
  have sp : 0 < s := by linarith
  have dp : 0 < D := lt_of_lt_of_le (by positivity) hd
  have p : 1/448 ≤ b*D := by
    rw [div_le_iff₀ (by positivity : 0 < 64*(1+6*b))] at hd
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) dp.le]
  have vv : 0 ≤ V := by
    by_contra! hn
    have h₁ : 0 < 1-D/4 := by linarith
    exact (not_lt_of_ge bound) (lt_trans (mul_neg_of_pos_of_neg (by positivity) hn)
      (by positivity))
  have h : b^3*((1/48)^2*(1/96)^2*(1/448)*(3/4)) ≤ b^3*(r^2*s^2*(b*D)*(1-D/4)) := by
    have e : (3:ℝ)/4 ≤ 1-D/4 := by linarith
    gcongr
  have t := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity : 0 ≤ 4+6*b) (show 4+6*b ≤ 10*b by linarith) 3) vv
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4*10^3)]
  apply le_of_mul_le_mul_left _ (pow_pos bp 3)
  linarith only [h,bound,t]

theorem p4Q2PZ37BKS_fourth (x t : ℝ) (ht : 0 ≤ t) :
    3*t^2*x^2-x^4 ≤ 2*t^3*|x| := by
  have h := mul_nonneg (mul_nonneg (abs_nonneg x) (sq_nonneg (|x|-t)))
    (show 0 ≤ |x|+2*t by positivity)
  have e : |x|^4 = x^4 := by rw [show 4 = 2*2 from rfl,pow_mul,pow_mul,sq_abs]
  linarith only [h,e,congrArg (fun y : ℝ => t^2*y) (sq_abs x)]

theorem p4Q2PZ37BKS_sign {ι : Type} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (A t : ℝ) (ht : 0 < t) (scale : t^2 = 3*A)
    (second : (∑ i ∈ s, w i*(z i)^2) = A)
    (fourth : (∑ i ∈ s, w i*(z i)^4) ≤ 3*A^2) :
    A ≤ t * ∑ i ∈ s, w i*|z i| := by
  have h := Finset.sum_le_sum (s := s) (fun i hi =>
    mul_le_mul_of_nonneg_left (p4Q2PZ37BKS_fourth (z i) t ht.le) (hw i hi))
  have e (i : ι) : w i*(3*t^2*(z i)^2-(z i)^4) =
      3*t^2*(w i*(z i)^2)-w i*(z i)^4 := by ring
  have f (i : ι) : w i*(2*t^3*|z i|) = 2*t^3*(w i*|z i|) := by ring
  simp_rw [e,f] at h
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,second] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*t^2)
  linarith only [h,fourth,congrArg (fun u : ℝ => A*u) scale]

theorem p4Q2PZ37BKS_kernel (b : ℝ) (D : Finset IE) (W : Cfg) (S F : Obs)
    (ε : ℝ) (he : 0 ≤ ε) (hu : ε ≤ 1) (hs : ∀ U, |S U| ≤ 1) :
    let ν := Single b D W
    (∫ z : Cfg × Cfg, (1-PickS ε S z.1 z.2)*F z.1 +
      PickS ε S z.1 z.2*F z.2 ∂ν.prod ν) =
    ∫ U, (1+ε/2*(S U-CK b D S W))*F U ∂ν := by
  let ν := Single b D W
  letI : IsProbabilityMeasure ν := p4Q2PZ37AYY_single_probability b D W
  let f := fun z : Cfg × Cfg => PickS ε S z.1 z.2*F z.2
  let g := fun z : Cfg × Cfg => (1-PickS ε S z.1 z.2)*F z.1
  let k := fun z : Cfg × Cfg => (1+ε/2*(S z.1-S z.2))*F z.1
  have it (h : Cfg × Cfg → ℝ) (c : Continuous h) : Integrable h (ν.prod ν) :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cf : Continuous f := by unfold f; fun_prop
  have ig := it g (by unfold g; fun_prop)
  have ik := it k (by unfold k; fun_prop)
  have isw := it (fun z => f z.swap) (cf.comp continuous_swap)
  change (∫ z, g z+f z ∂ν.prod ν) = ∫ U, (1+ε/2*(S U-CK b D S W))*F U ∂ν
  rw [integral_add ig (it f cf),← integral_prod_swap f,← integral_add ig isw]
  have e (z : Cfg × Cfg) : g z+f z.swap = k z := by
    have a := (p4Q2PZ37BKR_swap ε (S z.1) (S z.2) he hu (hs _) (hs _)).2.2.2
    change (1-PickS ε S z.1 z.2)*F z.1+PickS ε S z.2 z.1*F z.1 = _
    rw [← add_mul]
    exact congrArg (fun u => u*F z.1) a
  simp_rw [e]
  rw [integral_prod k ik]
  apply integral_congr_ae
  filter_upwards with U
  change (∫ V, (1+ε/2*(S U-S V))*F U ∂ν) =
    (1+ε/2*(S U-∫ V, S V ∂ν))*F U
  have ic : Integrable (fun _ : Cfg => S U) ν := integrable_const _
  have iS := p4Q2PZ37BHD_int ν S S.continuous
  have idif : Integrable (fun V => S U-S V) ν := ic.sub iS
  have im : Integrable (fun V => ε/2*(S U-S V)) ν := idif.const_mul _
  rw [integral_mul_const,integral_add (integrable_const (1:ℝ)) im,
    integral_const_mul,integral_sub ic iS]
  simp

theorem p4Q2PZ37BKS_limit (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (F R : Obs) (K : ℝ) (hk : 1 ≤ K)
    (rng : ∀ U, 0 ≤ R U ∧ R U ≤ K)
    (pres : ∀ Y : Obs, FixM D Y → (∫ U, Y U*(R U-1) ∂μ) = 0) :
    |∫ U, F U*(R U-1) ∂μ| ≤ K*(∫ U, |F U-CK b D F U| ∂μ) := by
  let P : Obs := CK b D F
  let Z : Obs := F-P
  have h := pres P (p4Q2PZ37BKM_fix b D F)
  have i (Y : Obs) : Integrable (fun U => Y U*(R U-1)) μ :=
    p4Q2PZ37BHD_int μ _ (Y.continuous.mul (R.continuous.sub continuous_const))
  have eq : (∫ U, F U*(R U-1) ∂μ) = ∫ U, Z U*(R U-1) ∂μ := by
    change _ = ∫ U, (F U-P U)*(R U-1) ∂μ
    simp_rw [sub_mul]
    rw [integral_sub (i F) (i P),h,sub_zero]
  rw [eq,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (i Z).abs
    ((p4Q2PZ37BHD_int μ (fun U => |Z U|) Z.continuous.abs).const_mul K) (fun U => ?_))
  change |Z U*(R U-1)| ≤ K*|Z U|
  rw [abs_mul,mul_comm K]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [(rng U).1],by linarith [(rng U).2]⟩

theorem p4Q2PZ37BKS_nested (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ)
    (D E : Finset IE) (sub : D ⊆ E) (F : Obs) :
    (∫ U, |F U-CK b D F U| ∂μ) ≤ 2*(∫ U, |F U-CK b E F U| ∂μ) := by
  let X : Obs := F-CK b D F
  let Y : Obs := F-CK b E F
  have ix := p4Q2PZ37BHD_int μ (fun U => |X U|) X.continuous.abs
  have iy := p4Q2PZ37BHD_int μ (fun U => |Y U|) Y.continuous.abs
  change (∫ U, |X U| ∂μ) ≤ 2*(∫ U, |Y U| ∂μ)
  apply le_of_forall_pos_le_add
  intro t ht
  let S : Obs := ⟨fun U => X U/(t+|X U|),X.continuous.div
    (continuous_const.add X.continuous.abs) (fun U => (by positivity : 0 < t+|X U|).ne')⟩
  have hs (U : Cfg) : |S U| ≤ 1 := (p4Q2PZ37BKR_soft t (X U) ht).1
  let Z : Obs := S-CK b D S
  have hz (U : Cfg) : |Z U| ≤ 2 := by
    have a := abs_le.mp (hs U)
    have c := abs_le.mp (p4Q2PZ37BKR_bound b D S hs U)
    change |S U-CK b D S U| ≤ 2
    exact abs_le.mpr ⟨by linarith [a.1,c.2],by linarith [a.2,c.1]⟩
  have e := p4Q2PZ37BKR_exchange b μ hi D F S
  have h := p4Q2PZ37BKK_orth b μ hi D S (CK b E F)
    (fun U V off => p4Q2PZ37BKM_fix b E F U V (fun i hn => off i (fun q => hn (sub q))))
  rw [p4Q2PZ37BJR_inner] at h
  change (∫ U, CK b E F U*Z U ∂μ) = 0 at h
  change (∫ U, F U*Z U ∂μ) = ∫ U, X U*S U ∂μ at e
  have i (A B : Obs) : Integrable (fun U => A U*B U) μ :=
    p4Q2PZ37BHD_int μ _ (A.continuous.mul B.continuous)
  have eq : (∫ U, Y U*Z U ∂μ) = ∫ U, X U*S U ∂μ := by
    change (∫ U, (F U-CK b E F U)*Z U ∂μ) = _
    simp_rw [sub_mul]
    rw [integral_sub (i F Z) (i (CK b E F) Z),h,sub_zero,e]
  have it : Integrable (fun _ : Cfg => t) μ := integrable_const _
  have l := integral_mono (ix.sub it) (i X S) (fun U => (p4Q2PZ37BKR_soft t (X U) ht).2)
  change (∫ U, |X U|-t ∂μ) ≤ _ at l
  rw [integral_sub ix it,← eq] at l
  have u := integral_mono (i Y Z) (iy.const_mul 2) (fun U => by
    change Y U*Z U ≤ 2*|Y U|
    rw [mul_comm (2:ℝ)]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz U) (abs_nonneg _)))
  change (∫ U, Y U*Z U ∂μ) ≤ (∫ U, 2*|Y U| ∂μ) at u
  rw [integral_const_mul] at u
  have ic : (∫ _U : Cfg, t ∂μ) = t := by simp
  rw [ic] at l
  linarith

theorem p4Q2PZ37BKS_strip (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ)
    (N W : ℕ) (X : ℕ → Obs) (m σ : ℝ)
    (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖ ≤ 1) :
    ‖I2[μ] (∑ i ∈ Finset.range N, ResidM b (StripL N W) (X i))‖^2 ≤
      N*((Real.exp (2*(W*|b|))+(Real.exp (2*(W*|b|)))⁻¹)/2) := by
  rw [map_sum]
  exact p4Q2PZ37BKL_sum (W*|b|) (by positivity) N
    (fun i => I2[μ] (ResidM b (StripL N W) (X i)))
    (fun i h j k => (le_abs_self _).trans (p4Q2PZ37BKM_gram b μ hi N W X m σ val unit i h j k))

theorem p4Q2PZ37BKS_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (b : ℝ) (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE)
    (zero : (∫ U, F U ∂μ) = 0) (d : ℝ) (hd : 0 < d)
    (res : 25*d ≤ ∫ U, |F U-CK b D F U| ∂μ)
    (k : ℕ) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v) (cap : v ≤ 16*d^2)
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd' : 0 < δ) (span : δ ≤ 4*a*k)
    (V : Submodule ℝ H) (dense : Dense (V : Set H)) (tiny : c*a ≤ 1)
    (localGap : ∀ x ∈ V, ‖x‖ = 1 → c*a ≤ 1-‖(A^2) x‖^2) :
    v/2*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2 ∧
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  obtain ⟨_,R,_,_,capR,_,_,gain⟩ :=
    p4Q2PZ37BKR_collective b μ hi D F (1/2) d (by norm_num) (by norm_num) hd
  have e : (∫ U, F U*(R U-1) ∂μ) = ∫ U, F U*R U ∂μ := by
    simp_rw [mul_sub,mul_one]
    rw [integral_sub (p4Q2PZ37BHD_int μ (fun U => F U*R U) (F.continuous.mul R.continuous))
      (p4Q2PZ37BHD_int μ F F.continuous),zero,sub_zero]
  rw [e] at gain
  exact p4Q2PZ37BKJ_joint μ A hnorm y unit N hn m σ F f shape one gram R (3/2) d
    (by norm_num) hd (fun U => by linarith [(capR U).1]) (fun U => by linarith [(capR U).2])
    (by linarith only [gain,res]) k hk v hv cap short W err tail small a c δ ha hc hd' span
    V dense tiny localGap

theorem p4Q2PZ37BKS_diagonalStep (C : ℕ → ℕ → ℝ) (c : ℕ → ℝ)
    (axis : ∀ i j, |C i j-C (i+1) j| ≤ c i-c (i+1))
    (symm : ∀ i j, C i j = C j i) (n : ℕ) (p : ℝ)
    (mirror : 2*p ≤ (C (n+1) (n+1)-2*C (n+2) (n+1)+C (n+2) (n+2)) +
      (C (n+1) (n+1)-2*C (n+1) n+C n n)) :
    p ≤ (c n+c (n+1))-(c (n+1)+c (n+2)) := by
  have a := (abs_le.mp (axis (n+1) (n+1))).2
  have b := (abs_le.mp (axis (n+1) (n+2))).1
  have d := (abs_le.mp (axis n n)).2
  have e := (abs_le.mp (axis n (n+1))).1
  rw [symm (n+1) (n+2)] at b
  rw [symm n (n+1)] at e
  linarith only [a,b,d,e,mirror]

theorem p4Q2PZ37BKS_telescope {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (D : ℕ → ℝ) (base : D 0 ≤ 2) (pos : ∀ i, 0 ≤ D i)
    (diag : ∀ i, ‖X i‖^2 ≤ 4)
    (cov : ∀ i j, ⟪X i,X (i+(j+1))⟫_ℝ ≤ D j-D (j+1))
    (N : ℕ) : ∀ t : ℕ, ‖∑ i ∈ Finset.range N, X (t+i)‖^2 ≤ 8*(N:ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    intro t
    have eq : (∑ j ∈ Finset.range n, X (t+(j+1))) =
        ∑ j ∈ Finset.range n, X ((t+1)+j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact congrArg X (by omega)
    have cross : ⟪X t,∑ j ∈ Finset.range n, X ((t+1)+j)⟫_ℝ ≤ 2 := by
      rw [← eq,inner_sum]
      have h := Finset.sum_le_sum (s := Finset.range n) (fun j _ => cov t j)
      rw [Finset.sum_range_sub'] at h
      exact h.trans (by linarith [pos n])
    rw [Finset.sum_range_succ',eq]
    change ‖(∑ j ∈ Finset.range n, X ((t+1)+j))+X t‖^2 ≤ 8*((n+1 : ℕ):ℝ)
    rw [norm_add_sq_real]
    have a := ih (t+1)
    have b := diag t
    have c : ⟪∑ j ∈ Finset.range n, X ((t+1)+j),X t⟫_ℝ ≤ 2 :=
      (real_inner_comm _ _).trans_le cross
    have bound := add_le_add (add_le_add a (mul_le_mul_of_nonneg_left c (by norm_num : (0:ℝ) ≤ 2))) b
    exact bound.trans_eq (by push_cast; ring)

theorem p4Q2PZ37BKS_split {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (D : ℕ → ℝ) (base : D 0 ≤ 2) (pos : ∀ i, 0 ≤ D i)
    (diag : ∀ i, ‖X i‖^2 ≤ 4)
    (cov : ∀ i j, ⟪X i,X (i+2*(j+1))⟫_ℝ ≤ D j-D (j+1))
    (N : ℕ) : ‖∑ i ∈ Finset.range N, X i‖^2 ≤ 16*(N:ℝ) := by
  let Z := fun k i : ℕ => X (2*i+k)
  have bound (k n : ℕ) : ‖∑ i ∈ Finset.range n, Z k i‖^2 ≤ 8*(n:ℝ) := by
    have h (i j : ℕ) : ⟪Z k i,Z k (i+(j+1))⟫_ℝ ≤ D j-D (j+1) := by
      unfold Z
      rw [show 2*(i+(j+1))+k = 2*i+k+2*(j+1) by omega]
      exact cov _ _
    simpa only [zero_add] using p4Q2PZ37BKS_telescope (Z k) D base pos
      (fun i => diag _) h n 0
  have e (n : ℕ) : (∑ i ∈ Finset.range (2*n), X i) =
      (∑ i ∈ Finset.range n, Z 0 i)+(∑ i ∈ Finset.range n, Z 1 i) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1) = 2*m+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
        Finset.sum_range_succ,Finset.sum_range_succ]
      simp only [Z,Nat.add_zero]
      abel
  have two (u v : H) : ‖u+v‖^2 ≤ 2*‖u‖^2+2*‖v‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
    nlinarith [sq_nonneg (‖u‖-‖v‖)]
  let m := N/2
  rcases (show N = 2*m ∨ N = 2*m+1 by unfold m; omega) with h|h
  · rw [h,e]
    apply (two _ _).trans
    push_cast
    linarith [bound 0 m,bound 1 m]
  have odd : (∑ i ∈ Finset.range (2*m+1), X i) =
      (∑ i ∈ Finset.range (m+1), Z 0 i)+(∑ i ∈ Finset.range m, Z 1 i) := by
    rw [Finset.sum_range_succ,e,Finset.sum_range_succ]
    simp only [Z,Nat.add_zero]
    abel
  rw [h,odd]
  apply (two _ _).trans
  have a := bound 0 (m+1)
  push_cast at a ⊢
  linarith [bound 1 m]

theorem p4Q2PZ37BKS_prediction (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (F G₀ : Obs)
    (off : FixM D G₀) :
    ‖I2[μ] (ResidM b D F)‖^2 ≤ ‖I2[μ] (F-G₀)‖^2 := by
  let P : Obs := CK b D F
  have fix : FixM D (P-G₀) := by
    intro U V h
    simp only [ContinuousMap.sub_apply,off U V h,show P U = P V from p4Q2PZ37BKM_fix b D F U V h]
  have h := p4Q2PZ37BKK_orth b μ hi D F (P-G₀) fix
  change ‖I2[μ] (F-P)‖^2 ≤ ‖I2[μ] (F-G₀)‖^2
  rw [show F-G₀ = (P-G₀)+(F-P) by abel,map_add,norm_add_sq_real]
  change ⟪I2[μ] (P-G₀),I2[μ] (F-P)⟫_ℝ = 0 at h
  rw [h]
  linarith [sq_nonneg ‖I2[μ] (P-G₀)‖]

theorem p4Q2PZ37BKS_thin (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ)
    (D : Finset IE) (F G₀ : Obs) (off : FixM D G₀)
    (N : ℕ) (X : ℕ → Obs)
    (shape : (∑ i ∈ Finset.range N, X i) = (N:ℝ) • (F-G₀))
    (diag : ∀ i, ‖I2[μ] (X i)‖^2 ≤ 4)
    (C : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (unit : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (axis : ∀ i j, |C i j-C (i+1) j| ≤ c i-c (i+1))
    (symm : ∀ i j, C i j = C j i)
    (mirror : ∀ i n, 2*⟪I2[μ] (X i),I2[μ] (X (i+2*(n+1)))⟫_ℝ ≤
      (C (n+1) (n+1)-2*C (n+2) (n+1)+C (n+2) (n+2)) +
      (C (n+1) (n+1)-2*C (n+1) n+C n n)) :
    (N:ℝ)^2 * ‖I2[μ] (ResidM b D F)‖^2 ≤ 16*(N:ℝ) := by
  let d := fun i : ℕ => c i+c (i+1)
  have hb : d 0 ≤ 2 := by
    unfold d
    linarith only [(unit 0).2,(unit (0+1)).2]
  have hp (i : ℕ) : 0 ≤ d i := by
    unfold d
    linarith only [(unit i).1,(unit (i+1)).1]
  have h := p4Q2PZ37BKS_split (fun i => I2[μ] (X i)) d hb hp diag
    (fun i j => p4Q2PZ37BKS_diagonalStep C c axis symm j _ (mirror i j)) N
  rw [← map_sum,shape,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N),
    mul_pow] at h
  exact (mul_le_mul_of_nonneg_left (p4Q2PZ37BKS_prediction b μ hi D F G₀ off)
    (sq_nonneg (N:ℝ))).trans h

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_radial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_midpoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_qeight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_distance
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_gauge
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_transverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_fourth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_sign
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_kernel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_nested
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_strip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_diagonalStep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_telescope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_prediction
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKS_thin
