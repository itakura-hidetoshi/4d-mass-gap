import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonMomentsV1_PZ37BKP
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

local notation "BypassQ" => (fun (U : Cfg) (e : IE) =>
  U (e.1,0) * U (e.1 + Axis 0 1,0) * U (e.1 + Axis 0 2,1) *
    (U (e.1 + Axis 1 1 + Axis 0 1,0))⁻¹ * (U (e.1 + Axis 1 1,0))⁻¹)

theorem p4Q2PZ37BKQ_path {L : Type} [Group L] (a b c d e u v w x y z : L) :
    (u*a*v⁻¹)*(v*b*w⁻¹)*(w*c*x⁻¹)*(y*d*x⁻¹)⁻¹*(z*e*y⁻¹)⁻¹ =
      u*(a*b*c*d⁻¹*e⁻¹)*z⁻¹ := by
  group

theorem p4Q2PZ37BKQ_covariant {L : Type} [Group L] (a b u v : L) :
    (u*b*v⁻¹)*(u*a*v⁻¹)⁻¹*(u*b*v⁻¹) = u*(b*a⁻¹*b)*v⁻¹ := by
  group

theorem p4Q2PZ37BKQ_bypass (N W : ℕ) :
    ∃ b : Cfg → IE → G, (∀ U e, e ∈ StripL N W → b U e = BypassQ U e) ∧
      GoodV (StripL N W) (RflJ (StripL N W) b) ∧
      Function.Involutive (RflJ (StripL N W) b) ∧
      ∀ U : Cfg, ∀ e ∉ StripL N W, RflJ (StripL N W) b U e = U e := by
  let D := StripL N W
  let b : Cfg → IE → G := fun U e => if e ∈ D then BypassQ U e else 1
  refine ⟨b,fun U e he => if_pos he,p4Q2PZ37BKJ_block D b ?_ ?_⟩
  · intro e
    by_cases h : e ∈ D
    · simp only [b, if_pos h]
      fun_prop
    simp only [b, if_neg h]
    exact continuous_const
  intro U V h
  funext e
  by_cases he : e ∈ D
  · have out : ∀ z : Site, ((z,0) : IE) ∉ D := by
      intro z hz
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
      have bad : (1 : Fin 4) = 0 := congrArg Prod.snd hi
      exact one_ne_zero bad
    have mid : ((e.1 + Axis 0 2,1) : IE) ∉ D := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
      intro hm
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
      have bad := congrArg (fun k : IE => k.1 0) hj
      have h₃ : (0 : Fin 4) ≠ 3 := by decide
      have h₂ : (0 : Fin 4) ≠ 2 := by decide
      norm_num [Pi.add_apply,h₃,h₂] at bad
    simp only [b, if_pos he, h _ mid, h _ (out _)]
  simp only [b, if_neg he]

theorem p4Q2PZ37BKQ_radial (R m s t V I : ℝ) (hr : 0 ≤ R) (hm : m ≤ 1)
    (ht : -s ≤ t) (hu : t ≤ s) (hs : s ≤ 1)
    (first : R*s = 3*m) (second : 4*s = 3-R*t)
    (score : I = 3*s+2*R*t) (hv : 0 ≤ V) (cs : s^2 ≤ V*I) :
    3/(4+R) ≤ s ∧ 1/(4+R)^2 ≤ V := by
  have habs : |t| ≤ s := abs_le.mpr ⟨ht,hu⟩
  have h : 3 ≤ (4+R)*s := by linarith only [second,mul_le_mul_of_nonneg_left ((le_abs_self t).trans habs) hr]
  have hi : I ≤ 9 := by linarith only [score,hs,first,hm,mul_le_mul_of_nonneg_left hu hr]
  refine ⟨(div_le_iff₀ (by positivity : 0 < 4+R)).2 (by linarith), ?_⟩
  have k : 1 ≤ (4+R)^2 * (V*9)/9 := by
    have k₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) h 2
    rw [mul_pow] at k₁
    have k₂ := mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_left hi hv))
      (sq_nonneg (4+R))
    linarith
  exact (div_le_iff₀ (by positivity : 0 < (4+R)^2)).2 (by linarith)

theorem p4Q2PZ37BKQ_tensor {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f g : ℕ → X → ℝ) (N : ℕ) (a : ℕ → ℝ)
    (F : ℕ → X → ℝ) (init : F 0 = fun _ => 1)
    (step : ∀ i < N, ∀ x, F (i+1) x = F i x * (f i x * g i x))
    (fiber : ∀ i < N, (∫ x, F i x * (f i x * g i x) ∂μ) =
      (∫ x, F i x ∂μ) * a i) [IsProbabilityMeasure μ] :
    (∫ x, F N x ∂μ) = ∏ i ∈ Finset.range N, a i := by
  induction N with
  | zero => simp [init]
  | succ n ih =>
    rw [show F (n+1) = _ from funext (step n (by omega)), fiber n (by omega),
      ih (fun i hi => step i (by omega)) (fun i hi => fiber i (by omega)),
      Finset.prod_range_succ]

theorem p4Q2PZ37BKQ_overlap {X : Type} [MeasurableSpace X] (μ : Measure X)
    (r a : X → ℝ) (t : ℝ) (ht : 0 < t)
    (ir : Integrable (fun x => (r x)^2) μ) (ia : Integrable (fun x => (a x)^2) μ)
    (ip : Integrable (fun x => r x * a x) μ)
    (norm : (∫ x, (r x)^2 ∂μ) = 1) (bd : (∫ x, (a x)^2 ∂μ) ≤ t^2) :
    (∫ x, r x * a x ∂μ) ≤ t := by
  have h := integral_mono (ip.const_mul (2*t)) ((ir.const_mul (t^2)).add ia)
    (show ∀ x, 2*t*(r x*a x) ≤ t^2*(r x)^2+(a x)^2 from
      fun x => by nlinarith [sq_nonneg (t*r x-a x)])
  change (∫ x, 2*t*(r x*a x) ∂μ) ≤ ∫ x, t^2*(r x)^2+(a x)^2 ∂μ at h
  rw [integral_add (ir.const_mul _) ia, integral_const_mul, integral_const_mul, norm] at h
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem p4Q2PZ37BKQ_decay (N : ℕ) (k d : ℝ) (hk : 0 < k) (hd : 0 < d)
    (hd' : d ≤ 1) (M : ℕ → ℝ) (base : M 0 ≤ 1)
    (step : ∀ i < N, M (i+1) ≤ M i * (1-(1-Real.exp (-4*k))*d/4)) :
    let q := 1-(1-Real.exp (-4*k))*d/4
    0 < q ∧ q < 1 ∧ M N ≤ q^N := by
  let q := 1-(1-Real.exp (-4*k))*d/4
  have hp : 0 < q := by
    unfold q
    nlinarith [mul_pos (Real.exp_pos (-4*k)) hd]
  have hl : q < 1 := by
    unfold q
    have he : Real.exp (-4*k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith [mul_pos (sub_pos.mpr he) hd]
  refine ⟨hp,hl,?_⟩
  change M N ≤ q^N
  induction N with
  | zero => simpa using base
  | succ n ih =>
    rw [pow_succ]
    exact (step n (by omega)).trans
      (mul_le_mul_of_nonneg_right (ih (fun i hi => step i (by omega))) hp.le)

theorem p4Q2PZ37BKQ_cost (μ : Measure Cfg) [IsProbabilityMeasure μ] (A H : Obs)
    (B : ℝ) (rng : ∀ U, H U ≤ 1) (seed : ∀ U, 0 < H U → A U ≤ B) :
    (∫ U, H U ∂μ) ≤ Real.exp (B/2)*(∫ U, Real.exp (-(A U)/2) ∂μ) := by
  rw [← integral_const_mul]
  refine integral_mono (p4Q2PZ37BHD_int μ H H.continuous)
    (p4Q2PZ37BHD_int μ (fun U => Real.exp (B/2)*Real.exp (-(A U)/2)) (by fun_prop)) ?_
  intro U
  change H U ≤ Real.exp (B/2)*Real.exp (-(A U)/2)
  by_cases h : 0 < H U
  · rw [← Real.exp_add]
    exact (rng U).trans (Real.one_le_exp_iff.mpr (by linarith [seed U h]))
  exact (le_of_not_gt h).trans (by positivity)

theorem p4Q2PZ37BKQ_moment (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (S X Y : Obs) (c : ℝ) (dom : ∀ U, 1-(X U+Y U) ≤ S U)
    (budget : (∫ U, X U ∂μ) + (∫ U, Y U ∂μ) ≤ 1-c) :
    c ≤ ∫ U, CK b D S U ∂μ := by
  rw [p4Q2PZ37BKP_refresh b μ hi]
  have ix := p4Q2PZ37BHD_int μ X X.continuous
  have iy := p4Q2PZ37BHD_int μ Y Y.continuous
  have h := integral_mono ((integrable_const (μ := μ) (1:ℝ)).sub (ix.add iy))
    (p4Q2PZ37BHD_int μ S S.continuous) dom
  change (∫ U, 1-(X U+Y U) ∂μ) ≤ _ at h
  have iz : Integrable (fun U => X U + Y U) μ := ix.add iy
  have ic : Integrable (fun _ : Cfg => (1:ℝ)) μ := integrable_const _
  have hc : (∫ _U : Cfg, (1:ℝ) ∂μ) = 1 := by simp
  rw [integral_sub ic iz,integral_add ix iy,hc] at h
  linarith

theorem p4Q2PZ37BKQ_dense {X : Type} [TopologicalSpace X] (S : Set X) (hs : Dense S)
    (E V : X → ℝ) (he : Continuous E) (hv : Continuous V) (c : ℝ)
    (bd : ∀ x ∈ S, c * V x ≤ E x) : ∀ x, c * V x ≤ E x := by
  intro x
  exact closure_minimal (show S ⊆ {y | c * V y ≤ E y} from fun y hy => bd y hy)
    (isClosed_le (continuous_const.mul hv) he) (hs x)

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_path
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_covariant
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_bypass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_radial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_tensor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKQ_dense
