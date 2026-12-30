import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonConservationV1_PZ37BKW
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

local notation "ArrowX" => (fun (V : Obs) (U : Cfg) => if 0 ≤ V U then (1:ℝ) else -1)
local notation "PairX" => (fun (μ : Measure Cfg) (V M : Obs) (S : Cfg → Cfg) =>
  ∫ U, ArrowX V U * M (S U) ∂μ)
local notation "AbsX" => (fun (μ : Measure Cfg) (V : Obs) => ∫ U, |V U| ∂μ)

theorem p4Q2PZ37BKX_taylor (f v z : ℝ → ℝ) (B t : ℝ) (ht : 0 < t)
    (first : ∀ s, HasDerivAt f (v s) s) (second : ∀ s, HasDerivAt v (z s) s)
    (lower : ∀ s, -B ≤ z s) :
    t*v 0-B*t^2/2 ≤ f t-f 0 := by
  let g := fun s => f s+(t-s)*v s-B*(t-s)^2/2
  have dg (s : ℝ) : HasDerivAt g ((t-s)*(z s+B)) s := by
    have e := (hasDerivAt_id' s).const_sub t
    have h := ((first s).add (e.mul (second s))).sub (((e.pow 2).const_mul B).div_const 2)
    convert h using 1
    ring
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope g (fun s => (t-s)*(z s+B)) ht
    (fun s _ => (dg s).continuousAt.continuousWithinAt) (fun s _ => dg s)
  rw [sub_zero] at e
  have h := (eq_div_iff ht.ne').mp e
  have k : 0 ≤ g t-g 0 := by
    rw [← h]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2.le) (by linarith [lower s])) ht.le
  unfold g at k
  linarith only [k]

theorem p4Q2PZ37BKX_test (V : Obs) :
    Measurable (ArrowX V) ∧ (∀ U, |ArrowX V U| = 1) ∧
      ∀ U, ArrowX V U * V U = |V U| := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const V.continuous.measurable)
    measurable_const measurable_const,?_,?_⟩
  · intro U
    change |if 0 ≤ V U then (1:ℝ) else -1| = 1
    split <;> norm_num
  · intro U
    change (if 0 ≤ V U then (1:ℝ) else -1)*V U = |V U|
    split
    · next h => rw [one_mul,abs_of_nonneg h]
    · next h => rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

theorem p4Q2PZ37BKX_int (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V M : Obs) (S : Cfg → Cfg) (cs : Continuous S) :
    Integrable (fun U => ArrowX V U*M (S U)) μ := by
  have a := p4Q2PZ37BKX_test V
  have i := p4Q2PZ37BHD_int μ (fun U => M (S U)) (M.continuous.comp cs)
  refine i.abs.mono' (a.1.mul (M.continuous.comp cs).measurable).aestronglyMeasurable ?_
  filter_upwards with U
  change ‖ArrowX V U*M (S U)‖ ≤ |M (S U)|
  rw [Real.norm_eq_abs,abs_mul,a.2.1,one_mul]

theorem p4Q2PZ37BKX_diff (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V M Z : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (vel : ∀ U s, HasDerivAt (fun r => M (T r U)) (Z (T s U)) s) (s : ℝ) :
    HasDerivAt (fun r => PairX μ V M (T r)) (PairX μ V Z (T s)) s := by
  let f := fun (r : ℝ) (U : Cfg) => ArrowX V U*M (T r U)
  let g := fun (r : ℝ) (U : Cfg) => ArrowX V U*Z (T r U)
  have a : ∀ᶠ r in 𝓝 s, AEStronglyMeasurable (f r) μ :=
    Eventually.of_forall (fun r => (p4Q2PZ37BKX_int μ V M _ (ct r)).aestronglyMeasurable)
  have b : AEStronglyMeasurable (g s) μ :=
    (p4Q2PZ37BKX_int μ V Z _ (ct s)).aestronglyMeasurable
  have bound : ∀ᵐ U ∂μ, ∀ r ∈ (Set.univ : Set ℝ), ‖g r U‖ ≤ ‖Z‖ := by
    filter_upwards with U
    intro r _
    unfold g
    rw [norm_mul,Real.norm_eq_abs,(p4Q2PZ37BKX_test V).2.1,one_mul]
    exact Z.norm_coe_le_norm _
  have hd : ∀ᵐ U ∂μ, ∀ r ∈ (Set.univ : Set ℝ), HasDerivAt (f · U) (g r U) r := by
    filter_upwards with U
    intro r _
    exact (vel U r).const_mul (ArrowX V U)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (x₀ := s) (bound := fun _ => ‖Z‖) (μ := μ) (s := Set.univ)
    univ_mem a (p4Q2PZ37BKX_int μ V M _ (ct s)) b bound (integrable_const _) hd).2

theorem p4Q2PZ37BKX_lower (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V Z : Obs) (S : Cfg → Cfg) (cs : Continuous S) (mp : MeasurePreserving S μ μ) :
    -(AbsX μ Z) ≤ PairX μ V Z S := by
  have i := p4Q2PZ37BHD_int μ (fun U => |Z (S U)|) (Z.continuous.comp cs).abs
  have h := integral_map_of_stronglyMeasurable (μ := μ) mp.measurable
    Z.continuous.abs.stronglyMeasurable
  rw [mp.map_eq] at h
  change -(∫ U, |Z U| ∂μ) ≤ _
  rw [h,← integral_neg]
  refine integral_mono i.neg (p4Q2PZ37BKX_int μ V Z _ cs) (fun U => ?_)
  have a := neg_abs_le (ArrowX V U*Z (S U))
  rw [abs_mul,(p4Q2PZ37BKX_test V).2.1,one_mul] at a
  exact a

theorem p4Q2PZ37BKX_jump (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V M : Obs) (S : Cfg → Cfg) (cs : Continuous S) :
    PairX μ V M S-PairX μ V M id ≤ ∫ U, |JumpM M S U| ∂μ := by
  have i := p4Q2PZ37BKX_int μ V M S cs
  have j := p4Q2PZ37BKX_int μ V M id continuous_id
  have k := p4Q2PZ37BHD_int μ (fun U => |M (S U)-M U|) ((M.continuous.comp cs).sub M.continuous).abs
  have a := integral_sub i j
  refine le_trans (le_of_eq a.symm) (integral_mono (i.sub j) k (fun U => ?_))
  change ArrowX V U*M (S U)-ArrowX V U*M U ≤ |M (S U)-M U|
  rw [← mul_sub]
  have z := le_abs_self (ArrowX V U*(M (S U)-M U))
  rw [abs_mul,(p4Q2PZ37BKX_test V).2.1,one_mul] at z
  exact z

theorem p4Q2PZ37BKX_response (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (M V Z : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (vel : ∀ U s, HasDerivAt (fun r => M (T r U)) (V (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => V (T r U)) (Z (T s U)) s)
    (t : ℝ) (ht : 0 < t) :
    t*(AbsX μ V)-(AbsX μ Z)*t^2/2 ≤ ∫ U, |JumpM M (T t) U| ∂μ := by
  have a := p4Q2PZ37BKX_taylor (fun r => PairX μ V M (T r))
    (fun r => PairX μ V V (T r)) (fun r => PairX μ V Z (T r))
    (AbsX μ Z) t ht (p4Q2PZ37BKX_diff μ V M V T ct vel)
    (p4Q2PZ37BKX_diff μ V V Z T ct acc) (fun s => p4Q2PZ37BKX_lower μ V Z _ (ct s) (mp s))
  have h : PairX μ V V id = AbsX μ V := by
    exact integral_congr_ae (Eventually.of_forall (fun U => (p4Q2PZ37BKX_test V).2.2 U))
  change t*(PairX μ V V (T 0))-(AbsX μ Z)*t^2/2 ≤
    PairX μ V M (T t)-PairX μ V M (T 0) at a
  rw [start,h] at a
  exact a.trans (p4Q2PZ37BKX_jump μ V M _ (ct t))

theorem p4Q2PZ37BKX_opt (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (M V Z : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (vel : ∀ U s, HasDerivAt (fun r => M (T r U)) (V (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => V (T r U)) (Z (T s U)) s)
    (ha : 0 < AbsX μ V) (hb : 0 < AbsX μ Z) :
    (AbsX μ V)^2/(2*(AbsX μ Z)) ≤ ∫ U, |JumpM M (T ((AbsX μ V)/(AbsX μ Z))) U| ∂μ := by
  refine le_trans (le_of_eq ?_)
    (p4Q2PZ37BKX_response μ M V Z T ct mp start vel acc _ (div_pos ha hb))
  generalize AbsX μ V = a
  generalize AbsX μ Z = b at hb ⊢
  field_simp
  ring

theorem p4Q2PZ37BKX_projection (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (F : Obs) :
    (AbsX μ (CK b D F))^2 ≤ ‖I2[μ] F‖^2 := by
  let M := CK b D F
  have orth := p4Q2PZ37BKK_orth b μ hi D F M (p4Q2PZ37BKM_fix b D F)
  change ⟪I2[μ] M,I2[μ] (F-M)⟫_ℝ = 0 at orth
  have e : I2[μ] F = I2[μ] M + I2[μ] (F-M) := by
    rw [← map_add,add_comm,sub_add_cancel]
  rw [e,norm_add_sq_real,orth,mul_zero,add_zero]
  exact (p4Q2PZ37BKT_mean μ M).trans (le_add_of_nonneg_right (sq_nonneg _))

theorem p4Q2PZ37BKX_ceiling (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (F : Obs)
    (S : Cfg → Cfg) (mp : MeasurePreserving S μ μ) :
    (∫ U, |JumpM (CK b D F) S U| ∂μ) ≤ 2*‖I2[μ] F‖ := by
  let M := CK b D F
  have i := p4Q2PZ37BHD_int μ M M.continuous
  have j : Integrable (fun U => M (S U)) μ := mp.integrable_comp_of_integrable i
  have a := integral_map_of_stronglyMeasurable (μ := μ) mp.measurable
    M.continuous.abs.stronglyMeasurable
  rw [mp.map_eq] at a
  have k : AbsX μ M ≤ ‖I2[μ] F‖ :=
    le_of_sq_le_sq (p4Q2PZ37BKX_projection b μ hi D F) (norm_nonneg _)
  refine le_trans (b := ∫ U, |M (S U)|+|M U| ∂μ)
    (integral_mono (j.sub i).abs (j.abs.add i.abs) (fun U => abs_sub _ _)) ?_
  rw [integral_add j.abs i.abs,← a,← two_mul]
  exact mul_le_mul_of_nonneg_left k (by norm_num)

theorem p4Q2PZ37BKX_dilution (N : ℕ) (hn : 0 < N)
    (A B C L c : ℝ) (hb : 0 < B)
    (row : (N:ℝ)^2*A^2 ≤ (N:ℝ)*(L*C^2)) (floor : c ≤ A^2/B) :
    (N:ℝ)*c*B ≤ L*C^2 := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ n
  have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp floor) (sq_nonneg (N:ℝ))
  linarith only [h,row]

theorem p4Q2PZ37BKX_gain (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D E : Finset IE) (sub : D ⊆ E)
    (F V Z : Obs) (T : ℝ → Cfg → Cfg) (good : ∀ s, GoodV E (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (vel : ∀ U s, HasDerivAt (fun r => CK b D F (T r U)) (V (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => V (T r U)) (Z (T s U)) s)
    (ha : 0 < AbsX μ V) (hb : 0 < AbsX μ Z)
    (pos : ∀ U, 0 < IW b E U) (same : ∀ s U, IW b E (T s U) = IW b E U)
    (d : ℝ) (hd : 0 < d) (floor : 100*d*(AbsX μ Z) ≤ (AbsX μ V)^2) :
    ∃ R : Obs, FixM D R ∧ (∀ U, 1/2 ≤ R U ∧ R U ≤ 3/2) ∧
      (∀ Y : Obs, FixM E Y → (∫ U, Y U*(R U-1) ∂μ) = 0) ∧
      1/2 ≤ (∫ U, Real.sqrt (R U) ∂μ) ∧
      6*d ≤ (∫ U, F U*(R U-1) ∂μ) ∧
      4*d ≤ (∫ U, |F U-CK b E F U| ∂μ) := by
  have jump := p4Q2PZ37BKX_opt μ (CK b D F) V Z T (fun s => (good s).1) mp start vel acc ha hb
  refine p4Q2PZ37BKW_gain b μ hi D E sub F _ (good _) d hd pos (same _) (le_trans ?_ jump)
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hb)).mpr
  linarith only [floor]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_taylor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_test
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_int
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_diff
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_jump
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_opt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_ceiling
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_dilution
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKX_gain
