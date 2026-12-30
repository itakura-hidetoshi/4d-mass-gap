import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAlternatingV1_PZ37BLA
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

local notation "ActiveB" => (fun (E S : Finset IE) => E.filter (fun f =>
  ∃ e ∈ S, Relation.ReflTransGen (StepK E) e f))
local notation "PlaneB" => (fun (E : Finset IE) => E.filter (fun e => e.1 1 = 0))

theorem p4Q2PZ37BLB_reduce (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (E C : Finset IE)
    (closed : ClosedK E C) (F : Obs) (own : OwnK E C F)
    (q : ℝ) (need : NeedY[μ] E F q) : NeedY[μ] C F q := by
  intro Y fix
  have z := need (CK b C F) (p4Q2PZ37BKK_frozen b E C closed F own)
  have h := p4Q2PZ37BKK_orth b μ hi C F (CK b C F-Y) (by
    intro U V off
    simp only [ContinuousMap.sub_apply,p4Q2PZ37BKM_fix b C F U V off,fix U V off])
  change ⟪I2[μ] (CK b C F-Y),I2[μ] (F-CK b C F)⟫_ℝ = 0 at h
  refine z.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [show F-Y = (CK b C F-Y)+(F-CK b C F) by abel,map_add,norm_add_sq_real,h,
    mul_zero,add_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem p4Q2PZ37BLB_active (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (E S : Finset IE)
    (F : Obs) (own : OwnK E S F) (q : ℝ) (need : NeedY[μ] E F q) :
    NeedY[μ] (ActiveB E S) F q := by
  refine p4Q2PZ37BLB_reduce b μ hi E _ ?_ F ?_ q need
  · intro p hp k hk
    obtain ⟨e,he,l,h⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
    obtain ⟨mem,f,hf,path⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hk,f,hf,path.tail ⟨mem,hk,p,l,k,h,rfl⟩⟩
  · intro U V off eq
    apply own U V off
    intro e he
    by_cases h : e ∈ E
    · exact eq e (Finset.mem_filter.mpr ⟨h,e,he,.refl⟩)
    exact off e h

theorem p4Q2PZ37BLB_plane (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (E : Finset IE)
    (para : ∀ e ∈ E, e.2 = 1) (N : ℕ) (F : Obs) (m σ : ℝ)
    (shape : ∀ U, F U = NormH N m σ U) (q : ℝ) (need : NeedY[μ] E F q) :
    NeedY[μ] (PlaneB E) F q := by
  have base (p : IP) (k : Fin 4) (a : (IR p k).2 = 1) :
      (IR p k).1 1 = p.1 1 := by
    have lt : p.2.1.1 < p.2.1.2 := p.2.2
    fin_cases k
    · rfl
    · change p.2.1.2 = 1 at a
      change p.1 1 + (if (1 : Fin 4) = p.2.1.1 then (1:ℤ) else 0) = p.1 1
      rw [a] at lt
      rw [if_neg (ne_of_gt lt),add_zero]
    · change p.2.1.1 = 1 at a
      change p.1 1 + (if (1 : Fin 4) = p.2.1.2 then (1:ℤ) else 0) = p.1 1
      rw [a] at lt
      rw [if_neg (ne_of_lt lt),add_zero]
    · rfl
  refine p4Q2PZ37BLB_reduce b μ hi E _ ?_ F ?_ q need
  · intro p hp k hk
    obtain ⟨e,he,l,h⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
    have el : IR p l ∈ PlaneB E := by rw [h]; exact he
    obtain ⟨hl,hz⟩ := Finset.mem_filter.mp el
    exact Finset.mem_filter.mpr ⟨hk,(base p k (para _ hk)).trans
      ((base p l (para _ hl)).symm.trans hz)⟩
  · intro U V off eq
    have face (i : ℕ) : WilsonX (LoopG i) U = WilsonX (LoopG i) V := by
      have h (k : Fin 4) : U (IR (PJ i) k) = V (IR (PJ i) k) := by
        by_cases a : IR (PJ i) k ∈ E
        · exact eq _ (Finset.mem_filter.mpr ⟨a,(base _ _ (para _ a)).trans rfl⟩)
        exact off _ a
      have e : IH U (PJ i) = IH V (PJ i) := by
        unfold p4Q2PZ37AYE_holonomy
        rw [h 0,h 1,h 2,h 3]
      exact congrArg chi ((p4Q2PZ37BCO_face (PJ i) U).2.trans
        (e.trans (p4Q2PZ37BCO_face (PJ i) V).2.symm))
    rw [shape,shape]
    simp only [face]


local notation "GridZ" => (fun (u : Fin 3 → ℕ) (i : ℕ) =>
  (![2*(u 0:ℤ),2*(u 1:ℤ),2*(u 2:ℤ),2*(i:ℤ)] : Site))
local notation "CellZ" => (fun (u : Fin 3 → ℕ) (i : ℕ) => BaseF (GridZ u i))
local notation "CubeA" => (fun r : ℕ =>
  Finset.univ.image (fun u : Fin 3 → Fin r => fun j => (u j).val))

theorem p4Q2PZ37BLB_parallel (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (E : Finset IE)
    (para : ∀ e ∈ E, e.2 = 1) (N : ℕ) (hn : 0 < N) (F : Obs) (m σ : ℝ)
    (shape : ∀ U, F U = NormH N m σ U) (q : ℝ) (hq : 0 ≤ q) (need : NeedY[μ] E F q)
    (u : Fin 3 → ℕ) (hu : u 1 = 1) (Y : ℕ → Obs)
    (val : ∀ i U, Y i U = (WilsonX (Face (CellZ u i)) U-m)/σ)
    (cost : (N:ℝ)^2*‖I2[μ] (F-(N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, Y i))‖^2 ≤
      (N:ℝ)*32) : (N:ℝ)*q^2 ≤ 512 := by
  have h := p4Q2PZ37BLB_plane b μ hi E para N F m σ shape q need
  have f : FixM (PlaneB E) ((N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, Y i)) := by
    intro U V off
    have a (i : ℕ) (hi' : i ∈ Finset.range N) : Y i U = Y i V := by
      refine p4Q2PZ37BKZ_frozen (PlaneB E) N u Y m σ val i hi' ?_ U V off
      intro bad
      obtain ⟨e,he,_⟩ := Finset.mem_image.mp (Finset.mem_filter.mp bad).2
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp he
      have z : e.1 1 = 0 := (Finset.mem_filter.mp mem).2
      have l : (e.1 1).toNat / 2 = u 1 := congrFun eq 1
      omega
    simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,Finset.sum_congr rfl a]
  have k := p4Q2PZ37BKY_budget μ _ F _ q hq h f N hn 32 cost
  linarith only [k]

theorem p4Q2PZ37BLB_quartic (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (b : ℝ) (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ)
    (E S : Finset IE) (F : Obs) (own : OwnK E S F) (q : ℝ) (hq : 0 ≤ q) (need : NeedY[μ] E F q)
    (N r : ℕ) (hn : 0 < N)
    (Y : (Fin 3 → ℕ) → ℕ → Obs) (m σ : ℝ)
    (val : ∀ u ∈ CubeA r, ∀ i U, Y u i U = (WilsonX (Face (CellZ u i)) U-m)/σ)
    (unit : ∀ u ∈ CubeA r, ∀ i < N, ‖I2[μ] (Y u i)‖ ≤ 1)
    (scale : 18432*(r:ℝ) ≤ (N:ℝ)*q^2) (width : (N:ℝ)*q^2 ≤ 36864*(r:ℝ))
    (err : ∀ u ∈ CubeA r, (N:ℝ)^2*‖I2[μ] (F-(N:ℝ)⁻¹ • (∑ i ∈ Finset.range N, Y u i))‖^2 ≤
      288*(r:ℝ)*N) :
    (N:ℝ)^4*q^7 ≤ 8*36864^3*((ActiveB E S).card:ℝ) := by
  exact p4Q2PZ37BLA_quartic μ _ F q hq (p4Q2PZ37BLB_active b μ hi E S F own q need)
    N r hn Y m σ val unit scale width err

theorem p4Q2PZ37BLB_flip (v x : ℝ) :
    ((v+x)^2+(v-x)^2)/2 = v^2+x^2 ∧
    ((v+x)^4+(v-x)^4)/2 = v^4+6*v^2*x^2+x^4 := by
  constructor <;> ring

theorem p4Q2PZ37BLB_recur (s k x : ℝ) (h : k ≤ 3*s^2) :
    k+6*s*x^2+x^4 ≤ 3*(s+x^2)^2 := by
  linarith only [h,sq_nonneg (x^2)]

theorem p4Q2PZ37BLB_signs (l : List ℝ) :
    ∃ v : List ℝ, v ≠ [] ∧
    (v.map (fun x => x^2)).sum = (v.length:ℝ)*(l.map (fun x => x^2)).sum ∧
    (v.map (fun x => x^4)).sum ≤ (v.length:ℝ)*(3*(l.map (fun x => x^2)).sum^2) ∧
    ∀ y ∈ v, ∃ w : List ℝ, w.length = l.length ∧ w.sum = y ∧
      List.Forall₂ (fun a b => a = b ∨ a = -b) w l := by
  induction l with
  | nil =>
    refine ⟨[0],by simp,by simp,by simp,?_⟩
    intro y hy
    simp only [List.mem_singleton] at hy
    exact ⟨[],rfl,hy.symm,.nil⟩
  | cons x l ih =>
    obtain ⟨v,hv,h2,h4,hmem⟩ := ih
    have pair (u : List ℝ) :
        (u.map (fun y => (x+y)^2)).sum+(u.map (fun y => (-x+y)^2)).sum =
          2*((u.map (fun y => y^2)).sum+(u.length:ℝ)*x^2) ∧
        (u.map (fun y => (x+y)^4)).sum+(u.map (fun y => (-x+y)^4)).sum =
          2*((u.map (fun y => y^4)).sum+6*(u.map (fun y => y^2)).sum*x^2+
            (u.length:ℝ)*x^4) := by
      induction u with
      | nil => simp
      | cons y u ih' =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
        constructor <;> linarith only [ih'.1,ih'.2]
    refine ⟨v.map (fun y => x+y) ++ v.map (fun y => -x+y),by simp [hv],?_,?_,?_⟩
    · simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.length_append,List.length_map,List.map_cons,List.sum_cons,Nat.cast_add]
      rw [(pair v).1,h2]
      ring
    · simp only [List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.length_append,List.length_map,List.map_cons,List.sum_cons,Nat.cast_add]
      rw [(pair v).2,h2]
      linarith only [h4,mul_nonneg (Nat.cast_nonneg (α := ℝ) v.length) (sq_nonneg (x^2))]
    · intro y hy
      rcases List.mem_append.mp hy with hp|hn
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
        obtain ⟨w,hw,hs,he⟩ := hmem z hz
        exact ⟨x::w,by simp [hw],by simp [hs],.cons (Or.inl rfl) he⟩
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hn
        obtain ⟨w,hw,hs,he⟩ := hmem z hz
        exact ⟨(-x)::w,by simp [hw],by simp [hs],.cons (Or.inr rfl) he⟩

theorem p4Q2PZ37BLB_choose {ι : Type} [Fintype ι] [Nonempty ι]
    (A B : ι → ℝ) (a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    (low : (∑ _i : ι, a) ≤ ∑ i, A i) (high : (∑ i, B i) ≤ ∑ _i : ι, c)
    (pos : ∀ i, 0 < B i) : ∃ i, a^2/c ≤ (A i)^2/B i := by
  have ex : ∃ i, a*c ≤ 2*c*A i-a*B i := by
    by_contra! h
    have k := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
      (fun i _ => h i)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at k
    simp only [Finset.sum_const,nsmul_eq_mul] at low high k
    linarith only [k,mul_le_mul_of_nonneg_left low hc.le,mul_le_mul_of_nonneg_left high ha.le]
  obtain ⟨i,hi⟩ := ex
  refine ⟨i,(div_le_div_iff₀ hc (pos i)).mpr ?_⟩
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_right hi (mul_pos ha (pos i)).le,
    sq_nonneg (c*A i-a*B i)]

theorem p4Q2PZ37BLB_ensemble {ι : Type} [Fintype ι] [Nonempty ι]
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (V Z : ι → Obs) (t a c : ℝ)
    (ht : 0 < t) (ha : 0 < a) (hc : 0 < c)
    (low : (∑ _i : ι, a) ≤ ∑ i, ∫ U, (V i U)^2 ∂μ)
    (high : (∑ i, ∫ U, (V i U)^4 ∂μ) ≤ ∑ _i : ι, t^2*a)
    (cost : (∑ i, AbsX μ (Z i)) ≤ ∑ _i : ι, c)
    (pos : ∀ i, 0 < AbsX μ (Z i)) :
    ∃ i, a^2/(t^2*c) ≤ (AbsX μ (V i))^2/AbsX μ (Z i) := by
  have test (i : ι) :
      3*t^2*(∫ U, (V i U)^2 ∂μ)-(∫ U, (V i U)^4 ∂μ) ≤ 2*t^3*AbsX μ (V i) := by
    have j := p4Q2PZ37BHD_int μ (fun U => (V i U)^2) ((V i).continuous.pow 2)
    have k := p4Q2PZ37BHD_int μ (fun U => (V i U)^4) ((V i).continuous.pow 4)
    have z := p4Q2PZ37BHD_int μ (fun U => |V i U|) (V i).continuous.abs
    have h : (∫ U, 3*t^2*(V i U)^2-(V i U)^4 ∂μ) ≤ ∫ U, 2*t^3*|V i U| ∂μ :=
      integral_mono ((j.const_mul _).sub k) (z.const_mul _) (fun U => p4Q2PZ37BKS_fourth _ _ ht.le)
    rw [integral_sub (j.const_mul _) k,integral_const_mul,integral_const_mul] at h
    exact h
  have l : (∑ _i : ι, a/t) ≤ ∑ i, AbsX μ (V i) := by
    have u := Finset.sum_le_sum (s := Finset.univ) (fun i _ => test i)
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at u
    simp only [Finset.sum_const,nsmul_eq_mul] at low high ⊢
    rw [← mul_div_assoc,div_le_iff₀ ht]
    apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
    linarith only [u,high,mul_le_mul_of_nonneg_left low (sq_nonneg t)]
  rw [show a^2/(t^2*c) = (a/t)^2/c by field_simp]
  exact p4Q2PZ37BLB_choose (fun i => AbsX μ (V i)) (fun i => AbsX μ (Z i))
    (a/t) c (div_pos ha ht) hc l cost pos

theorem p4Q2PZ37BLB_transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M G Z : H) (a h : ℝ) (energy : ⟪M,Z⟫_ℝ = -a) (cross : ⟪G,Z⟫_ℝ = -h) :
    |a-h| ≤ ‖M-G‖*‖Z‖ := by
  have k := abs_real_inner_le_norm (M-G) Z
  rw [inner_sub_left,energy,cross,show -a - -h = -(a-h) by ring,abs_neg] at k
  exact k

theorem p4Q2PZ37BLB_cost (N a h d C : ℝ) (hn : 0 ≤ N) (ha : 0 ≤ a)
    (gap : 2*h ≤ a) (err : N*d^2 ≤ 32) (bound : |a-h| ≤ d*C) :
    N*a^2 ≤ 128*C^2 := by
  have k : a ≤ 2*(d*C) := by linarith only [gap,(le_abs_self _).trans bound]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha k 2) hn,
    mul_le_mul_of_nonneg_right err (sq_nonneg C)]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_active
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_plane
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_parallel
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_quartic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_recur
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_signs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_choose
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_ensemble
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLB_cost
