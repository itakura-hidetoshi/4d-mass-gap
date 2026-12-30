import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonThickV1_PZ37BKT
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

theorem p4Q2PZ37BKU_moment {X κ : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (s : Finset κ)
    (x : X → κ → ℝ) (cx : ∀ a, Continuous (fun z => x z a))
    (K : X × X → ℝ) (ck : Continuous K)
    (gram : ∀ z : X × X, K z = ∑ a ∈ s, x z.1 a*x z.2 a)
    (n : ℕ) (w : X → ℝ) (cw : Continuous w) :
    0 ≤ ∫ z, w z.1*w z.2*K z^n ∂ν.prod ν := by
  induction n generalizing w with
  | zero =>
    simp only [pow_zero,mul_one,integral_prod_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    let f := fun a y => w y*x y a
    have cf (a : κ) : Continuous (f a) := cw.mul (cx a)
    have h := Finset.sum_nonneg (s := s) (fun a _ => ih (f a) (cf a))
    have it (a : κ) (_ : a ∈ s) :
        Integrable (fun z : X × X => f a z.1*f a z.2*K z^n) (ν.prod ν) :=
      ((((cf a).comp continuous_fst).mul ((cf a).comp continuous_snd)).mul
        (ck.pow n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_finset_sum s it] at h
    refine h.trans_eq (integral_congr_ae ?_)
    filter_upwards with z
    rw [pow_succ,← mul_assoc (w z.1*w z.2),gram z,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold f
    ring

theorem p4Q2PZ37BKU_exponential {X κ : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (s : Finset κ)
    (x : X → κ → ℝ) (cx : ∀ a, Continuous (fun z => x z a))
    (K : X × X → ℝ) (ck : Continuous K)
    (gram : ∀ z : X × X, K z = ∑ a ∈ s, x z.1 a*x z.2 a)
    (w : X → ℝ) (cw : Continuous w) :
    0 ≤ ∫ z, w z.1*w z.2*Real.exp (K z) ∂ν.prod ν := by
  let W := fun z : X × X => w z.1*w z.2
  have cW : Continuous W := (cw.comp continuous_fst).mul (cw.comp continuous_snd)
  let f := fun (n : ℕ) (z : X × X) => W z*K z^n/(n.factorial:ℝ)
  have cf (n : ℕ) : Continuous (f n) := (cW.mul (ck.pow n)).div_const _
  let P := fun (N : ℕ) (z : X × X) => ∑ n ∈ Finset.range N, f n z
  have cp (N : ℕ) : Continuous (P N) := continuous_finset_sum _ (fun n _ => cf n)
  have pos (N : ℕ) : 0 ≤ ∫ z, P N z ∂ν.prod ν := by
    unfold P
    rw [integral_finset_sum _ (fun n _ => (cf n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    apply Finset.sum_nonneg
    intro n _
    unfold f
    rw [integral_div]
    exact div_nonneg (p4Q2PZ37BKU_moment ν s x cx K ck gram n w cw) (Nat.cast_nonneg _)
  let B := fun z => ‖W z‖*Real.exp ‖K z‖
  have cb : Continuous B := cW.norm.mul ck.norm.rexp
  have lim : Tendsto (fun N => ∫ z, P N z ∂ν.prod ν) atTop
      (𝓝 (∫ z, W z*Real.exp (K z) ∂ν.prod ν)) := by
    refine tendsto_integral_of_dominated_convergence B (fun n => (cp n).aestronglyMeasurable)
      (cb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) ?_ ?_
    · intro N
      filter_upwards with z
      refine (norm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (norm_nonneg (K z)) N) (norm_nonneg (W z)))
      rw [Finset.mul_sum]
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro n _
      simp only [f,norm_div,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ) ≤ (n.factorial:ℝ) from Nat.cast_nonneg _),mul_div_assoc]
    · filter_upwards with z
      have h : HasSum (fun n : ℕ => K z^n/(n.factorial:ℝ)) (Real.exp (K z)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (K z)
      simpa only [P,f,mul_div_assoc,Finset.mul_sum] using
        (tendsto_const_nhds (x := W z)).mul h.tendsto_sum_nat
  exact ge_of_tendsto lim (Eventually.of_forall pos)

theorem p4Q2PZ37BKU_haarCut {X κ : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (t : Finset κ)
    (u : X → κ → G) (cu : ∀ a, Continuous (fun z => u z a))
    (b : ℝ) (hb : 0 ≤ b) (w : X → ℝ) (cw : Continuous w) :
    0 ≤ ∫ z : X × X, w z.1*w z.2*Real.exp (b*∑ a ∈ t, chi ((u z.1 a)⁻¹*u z.2 a)) ∂ν.prod ν := by
  let K := fun z : X × X => b*∑ a ∈ t, chi ((u z.1 a)⁻¹*u z.2 a)
  let x := fun i (a : κ × Fin 4) => Real.sqrt b*CoordZ (u i a.1) a.2
  have cx (a : κ × Fin 4) : Continuous (fun i => x i a) :=
    continuous_const.mul (p4Q2PZ37AWJ_char_cont.comp (continuous_const.mul (cu a.1)))
  have ck : Continuous K :=
    continuous_const.mul (continuous_finset_sum _ (fun a _ => p4Q2PZ37AWJ_char_cont.comp
      (((cu a).comp continuous_fst).inv.mul ((cu a).comp continuous_snd))))
  refine p4Q2PZ37BKU_exponential ν (t ×ˢ Finset.univ) x cx K ck ?_ w cw
  intro z
  unfold K
  rw [Finset.sum_product,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← p4Q2PZ37BGZ_orbit,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold x
  dsimp only
  rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt hb]

local notation "HalfU" => (fun (L : ℕ) (κ δ : Type) => (Sum (Bool × Fin (L+1) × κ) δ → G))
local notation "ArcU" => (fun (L : ℕ) (κ δ : Type) (r : κ → κ) (x : HalfU L κ δ) (a : Bool × κ) =>
  if a.1 = true then
    (x (Sum.inl (true,Fin.last L,r a.2)))⁻¹*x (Sum.inl (false,Fin.last L,r a.2))
  else x (Sum.inl (false,0,a.2))*(x (Sum.inl (true,0,r a.2)))⁻¹)

theorem p4Q2PZ37BKU_tilted (L : ℕ) (κ δ : Type) [Fintype κ] [Fintype δ]
    (r : Equiv.Perm κ) {Y : Type} [MeasurableSpace Y] (η : Measure Y)
    (ν : Measure (HalfU L κ δ)) [IsFiniteMeasure ν]
    (b : ℝ) (hb : 0 ≤ b) (boundary : Y → ℝ)
    (bulk F : Y → HalfU L κ δ → ℝ)
    (cb : ∀ y, Continuous (bulk y)) (cf : ∀ y, Continuous (F y)) :
    0 ≤ ∫ y, Real.exp (b*boundary y) *
      (∫ z, (F y z.1*Real.exp (b*bulk y z.1))*(F y z.2*Real.exp (b*bulk y z.2))*
        Real.exp (b*∑ a : Bool × κ, chi
          ((ArcU L κ δ r z.1 a)⁻¹*ArcU L κ δ r z.2 a)) ∂ν.prod ν) ∂η := by
  apply integral_nonneg
  intro y
  apply mul_nonneg (Real.exp_pos _).le
  have h (a : Bool × κ) : Continuous (fun z => ArcU L κ δ r z a) := by
    by_cases e : a.1 = true
    · simp only [if_pos e]
      exact (continuous_apply _).inv.mul (continuous_apply _)
    · simp only [if_neg e]
      exact (continuous_apply _).mul (continuous_apply _).inv
  exact p4Q2PZ37BKU_haarCut ν Finset.univ (ArcU L κ δ r) h b hb
    (fun z => F y z*Real.exp (b*bulk y z)) ((cf y).mul (continuous_const.mul (cb y)).rexp)

theorem p4Q2PZ37BKU_mirror (L d : ℕ) (h : d < 2*L) :
    (2*L-d) % (2*L) = d ↔ d = 0 ∨ d = L := by
  by_cases hz : d = 0
  · simp [hz]
  rw [Nat.mod_eq_of_lt (show 2*L-d < 2*L by omega)]
  omega

theorem p4Q2PZ37BKU_faces (L d : ℕ) (h : d < 2*L) (hl : 2 ≤ L) :
    ((d+1 < L ∧ L < (d+2*L-1) % (2*L)) ∨
      (L < (d+1) % (2*L) ∧ (d+2*L-1) % (2*L) < L)) ↔ d = 0 ∨ d = L := by
  by_cases hz : d = 0
  · subst d
    rw [Nat.mod_eq_of_lt (show 0+2*L-1 < 2*L by omega)]
    omega
  rw [show d+2*L-1 = d-1+2*L by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (show d-1 < 2*L by omega)]
  by_cases he : d+1 = 2*L
  · rw [he,Nat.mod_self]
    omega
  rw [Nat.mod_eq_of_lt (show d+1 < 2*L by omega)]
  omega

theorem p4Q2PZ37BKU_common (p q r s : ℕ → ℝ) (P Q : ℝ)
    (axis : ∀ᶠ n in atTop, 0 ≤ p n) (mirror : ∀ᶠ n in atTop, 0 ≤ q n)
    (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q))
    (hr : Tendsto (fun n => r n-p n) atTop (𝓝 0))
    (hs : Tendsto (fun n => s n-q n) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 P) ∧ Tendsto s atTop (𝓝 Q) ∧ 0 ≤ P ∧ 0 ≤ Q := by
  refine ⟨?_,?_,ge_of_tendsto hp axis,ge_of_tendsto hq mirror⟩
  · simpa only [sub_add_cancel,zero_add] using hr.add hp
  · simpa only [sub_add_cancel,zero_add] using hs.add hq

theorem p4Q2PZ37BKU_orbit {H : Type} [Group H] [Fintype H] (W F : H → ℝ)
    (pos : ∀ x, 0 < W x) (x : H) :
    (∑ h : H, W (h*x)*F (h*x))/(∑ h : H, W (h*x)) =
      (∑ h : H, W h*F h)/(∑ h : H, W h) ∧
    (∑ h : H, W (h*x)/(∑ k : H, W (k*x))) = 1 := by
  have e : (∑ h : H, W (h*x)) = ∑ h : H, W h :=
    Equiv.sum_comp (Equiv.mulRight x) W
  have a : (∑ h : H, W (h*x)*F (h*x)) = ∑ h : H, W h*F h :=
    Equiv.sum_comp (Equiv.mulRight x) (fun h => W h*F h)
  rw [← Finset.sum_div,e,a]
  exact ⟨rfl,div_self (Finset.sum_pos (fun h _ => pos h) Finset.univ_nonempty).ne'⟩

theorem p4Q2PZ37BKU_preserve {H : Type} [Group H] [Fintype H] (W F : H → ℝ)
    (pos : ∀ x, 0 < W x) :
    (∑ x : H, W x*((∑ h : H, W (h*x)*F (h*x))/(∑ h : H, W (h*x)))) =
      ∑ x : H, W x*F x := by
  simp_rw [fun x => (p4Q2PZ37BKU_orbit W F pos x).1]
  rw [← Finset.sum_mul,mul_comm,div_mul_cancel₀ _ (Finset.sum_pos (fun h _ => pos h) Finset.univ_nonempty).ne']

theorem p4Q2PZ37BKU_orthogonal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (Z : ℕ → H) (diag : ∀ i < N, ‖Z i‖^2 ≤ 1)
    (ind : ∀ i < N, ∀ j < N, i ≠ j → ⟪Z i,Z j⟫_ℝ = 0) :
    ‖∑ i ∈ Finset.range N, Z i‖^2 ≤ (N:ℝ) := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  have e (i : ℕ) (hi : i ∈ Finset.range N) :
      ⟪Z i,∑ j ∈ Finset.range N, Z j⟫_ℝ = ‖Z i‖^2 := by
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi,real_inner_self_eq_norm_sq]
    exact fun j hj h => ind i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) (Ne.symm h)
  refine le_trans (Finset.sum_le_sum (fun i hi => (e i hi).trans_le (diag i (Finset.mem_range.mp hi)))) ?_
  simp

theorem p4Q2PZ37BKU_sync {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (N : ℕ) (Z : ℕ → H) (diag : ∀ i < N, ‖Z i‖^2 ≤ 1)
    (ind : ∀ i < N, ∀ j < N, i ≠ j → ⟪Z i,Z j⟫_ℝ = 0)
    (U V : H) (same : ‖V‖ = ‖∑ i ∈ Finset.range N, Z i‖)
    (σ : ℝ) (shape : ((N:ℝ)*σ) • U = V-∑ i ∈ Finset.range N, Z i) :
    ((N:ℝ)*σ)^2*‖U‖^2 ≤ 4*N := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le V (∑ i ∈ Finset.range N, Z i)) 2
  rw [← shape,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,same] at h
  linarith only [h,p4Q2PZ37BKU_orthogonal N Z diag ind]

theorem p4Q2PZ37BKU_witness (b : ℝ) (D E : Finset IE) (F : Obs) (U V : Cfg)
    (off : OffK E U V) (diff : CK b D F U ≠ CK b D F V) :
    ∃ e ∈ E, e ∉ D ∧ U e ≠ V e := by
  by_contra! h
  apply diff
  apply p4Q2PZ37BKM_fix
  intro e he
  by_cases a : e ∈ E
  · exact h e a he
  exact off e a

theorem p4Q2PZ37BKU_lift (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (F R : Obs)
    (fix : FixM D R) :
    (∫ U, F U*(R U-1) ∂μ) = ∫ U, CK b D F U*(R U-1) ∂μ := by
  have hy : FixM D (R-1) := by
    intro U V h
    simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,fix U V h]
  have h := p4Q2PZ37BKK_orth b μ hi D F (R-1) hy
  rw [p4Q2PZ37BJR_inner] at h
  change (∫ U, (R U-1)*(F U-CK b D F U) ∂μ) = 0 at h
  have i (Y : Obs) : Integrable (fun U => (R U-1)*Y U) μ :=
    p4Q2PZ37BHD_int μ _ ((R.continuous.sub continuous_const).mul Y.continuous)
  simp_rw [mul_sub] at h
  rw [integral_sub (i F) (i (CK b D F))] at h
  have e (Y : Obs) : (∫ U, Y U*(R U-1) ∂μ) = ∫ U, (R U-1)*Y U ∂μ := by
    apply integral_congr_ae
    filter_upwards with U
    exact mul_comm _ _
  rw [e F,e (CK b D F)]
  exact sub_eq_zero.mp h

theorem p4Q2PZ37BKU_fixed (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (C D : Finset IE) (sub : C ⊆ D) (F : Obs) (fixed : FixM C F)
    (ε τ : ℝ) (he : 0 ≤ ε) (hu : ε ≤ 1) (ht : 0 < τ) :
    ∃ S R : Obs, FixM C R ∧ (∀ U, |S U| ≤ 1) ∧
      (∀ U, R U = 1+ε/2*(S U-CK b D S U)) ∧
      (∀ U, 1-ε ≤ R U ∧ R U ≤ 1+ε) ∧
      (∀ Y : Obs, FixM D Y → (∫ U, Y U*(R U-1) ∂μ) = 0) ∧
      1-ε ≤ (∫ U, Real.sqrt (R U) ∂μ) ∧
      ε/2*((∫ U, |F U-CK b D F U| ∂μ)-τ) ≤ ∫ U, F U*(R U-1) ∂μ := by
  let Z : Obs := F-CK b D F
  let S : Obs := ⟨fun U => Z U/(τ+|Z U|), Z.continuous.div
    (continuous_const.add Z.continuous.abs) (fun U => (by positivity : 0 < τ+|Z U|).ne')⟩
  have hs (U : Cfg) : |S U| ≤ 1 := (p4Q2PZ37BKR_soft τ (Z U) ht).1
  let P : Obs := CK b D S
  let R : Obs := ⟨fun U => 1+ε/2*(S U-P U),
    continuous_const.add (continuous_const.mul (S.continuous.sub P.continuous))⟩
  have rangeR (U : Cfg) : 1-ε ≤ R U ∧ R U ≤ 1+ε := by
    obtain ⟨s₁,s₂⟩ := abs_le.mp (hs U)
    have p : |P U| ≤ 1 := p4Q2PZ37BKR_bound b D S hs U
    obtain ⟨p₁,p₂⟩ := abs_le.mp p
    change 1-ε ≤ 1+ε/2*(S U-P U) ∧ 1+ε/2*(S U-P U) ≤ 1+ε
    constructor
    · linarith [mul_le_mul_of_nonneg_left (show -2 ≤ S U-P U by linarith) he]
    · linarith [mul_le_mul_of_nonneg_left (show S U-P U ≤ 2 by linarith) he]
  have factor (Y : Obs) : (∫ U, Y U*(R U-1) ∂μ) =
      ε/2*(∫ U, Y U*(S U-P U) ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with U
    change Y U*(1+ε/2*(S U-P U)-1) = ε/2*(Y U*(S U-P U))
    ring
  have hz : FixM C Z := by
    intro U V h
    have a := p4Q2PZ37BKM_fix b D F U V (fun e ne => h e (fun t => ne (sub t)))
    change F U-CK b D F U = F V-CK b D F V
    rw [a,fixed U V h]
  have fix : FixM C R := by
    intro U V h
    have a : P U = P V := p4Q2PZ37BKM_fix b D S U V (fun e ne => h e (fun t => ne (sub t)))
    have v : S U = S V := congrArg (fun z : ℝ => z/(τ+|z|)) (hz U V h)
    change 1+ε/2*(S U-P U) = 1+ε/2*(S V-P V)
    rw [v,a]
  refine ⟨S,R,fix,hs,fun _ => rfl,rangeR,?_,?_,?_⟩
  · intro Y hY
    have h := p4Q2PZ37BKK_orth b μ hi D S Y hY
    rw [p4Q2PZ37BJR_inner] at h
    change (∫ U, Y U*(S U-P U) ∂μ) = 0 at h
    rw [factor,h,mul_zero]
  · have k : (∫ _U : Cfg, 1-ε ∂μ) = 1-ε := by simp
    rw [← k]
    refine integral_mono (integrable_const _)
      (p4Q2PZ37BHD_int μ (fun U => Real.sqrt (R U)) R.continuous.sqrt) (fun U => ?_)
    change 1-ε ≤ Real.sqrt (R U)
    have hε := mul_nonneg he (sub_nonneg.mpr hu)
    have k₁ : (1-ε)^2 ≤ R U := by linarith only [hε,(rangeR U).1]
    exact Real.le_sqrt_of_sq_le k₁
  rw [factor]
  change ε/2*((∫ U, |Z U| ∂μ)-τ) ≤ ε/2*(∫ U, F U*(S U-CK b D S U) ∂μ)
  rw [p4Q2PZ37BKR_exchange b μ hi D F S]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have iz := p4Q2PZ37BHD_int μ (fun U => |Z U|) Z.continuous.abs
  have ic : Integrable (fun _ : Cfg => τ) μ := integrable_const _
  have k : (∫ _U : Cfg, τ ∂μ) = τ := by simp
  rw [← k,← integral_sub iz ic]
  exact integral_mono (iz.sub ic)
    (p4Q2PZ37BHD_int μ (fun U => Z U*S U) (Z.continuous.mul S.continuous))
    (fun U => (p4Q2PZ37BKR_soft τ (Z U) ht).2)

theorem p4Q2PZ37BKU_exterior (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D E : Finset IE) (sub : D ⊆ E)
    (F : Obs) (T : Cfg → Cfg) (ht : GoodV E T) (d : ℝ) (hd : 0 < d)
    (test : 50*d ≤ ∫ U, |JumpM (CK b D F) T U| * min 1 (RatioX b E T U) ∂μ) :
    ∃ R : Obs, FixM D R ∧ (∀ U, 1/2 ≤ R U ∧ R U ≤ 3/2) ∧
      (∀ Y : Obs, FixM E Y → (∫ U, Y U*(R U-1) ∂μ) = 0) ∧
      1/2 ≤ (∫ U, Real.sqrt (R U) ∂μ) ∧
      6*d ≤ (∫ U, F U*(R U-1) ∂μ) ∧
      4*d ≤ (∫ U, |F U-CK b E F U| ∂μ) := by
  have h := test.trans (p4Q2PZ37BKT_overlap b μ hi E (CK b D F) T ht)
  obtain ⟨_,R,fix,_,_,bounds,pres,aff,g⟩ :=
    p4Q2PZ37BKU_fixed b μ hi D E sub (CK b D F) (p4Q2PZ37BKM_fix b D F)
      (1/2) d (by norm_num) (by norm_num) hd
  have cap (U : Cfg) : 1/2 ≤ R U ∧ R U ≤ 3/2 :=
    ⟨by linarith [(bounds U).1],by linarith [(bounds U).2]⟩
  have gain : 6*d ≤ ∫ U, F U*(R U-1) ∂μ := by
    rw [p4Q2PZ37BKU_lift b μ hi D F R fix]
    linarith only [h,g]
  refine ⟨R,fix,cap,pres,by linarith only [aff],gain,?_⟩
  have k := p4Q2PZ37BKS_limit b μ E F R (3/2) (by norm_num)
    (fun U => ⟨by linarith [(cap U).1],(cap U).2⟩) pres
  linarith only [gain,(le_abs_self _).trans k]

theorem p4Q2PZ37BKU_box (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (L : ℕ)
    (F : Obs) (q : Cfg → IE → G)
    (cq : ∀ e, Continuous (fun U => q U e))
    (dep : ∀ U V : Cfg, OffK (BoxT L) U V → q U = q V) (d : ℝ) (hd : 0 < d)
    (test : 50*d ≤ ∫ U, |JumpM (CK b D F) (RflJ (BoxT L) q) U| *
      min 1 (RatioX b (BoxT L) (RflJ (BoxT L) q) U) ∂μ) :
    ∃ U : Cfg, ∃ e ∈ BoxT L, e ∉ D ∧ RflJ (BoxT L) q U e ≠ U e := by
  have ht := (p4Q2PZ37BKJ_block (BoxT L) q cq dep).1
  by_contra! h
  have z (U : Cfg) : JumpM (CK b D F) (RflJ (BoxT L) q) U = 0 := by
    apply sub_eq_zero.mpr
    apply p4Q2PZ37BKM_fix
    intro e he
    by_cases a : e ∈ BoxT L
    · exact h U e a he
    exact p4Q2PZ37BHE_out _ _ ht U e a
  simp_rw [z,abs_zero,zero_mul,integral_zero] at test
  linarith

theorem p4Q2PZ37BKU_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (b : ℝ) (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE)
    (zero : (∫ U, F U ∂μ) = 0) (d : ℝ) (hd : 0 < d)
    (C : Finset IE) (sub : C ⊆ D) (T : Cfg → Cfg) (ht : GoodV D T)
    (test : 50*d ≤ ∫ U, |JumpM (CK b C F) T U| * min 1 (RatioX b D T U) ∂μ)
    (k : ℕ) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v) (cap : v ≤ 16*d^2)
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd' : 0 < δ) (span : δ ≤ 4*a*k)
    (V : Submodule ℝ H) (dense : Dense (V : Set H)) (tiny : c*a ≤ 1)
    (localGap : ∀ x ∈ V, ‖x‖ = 1 → c*a ≤ 1-‖(A^2) x‖^2) :
    v/2*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2 ∧
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  obtain ⟨R,_,capR,_,_,gain,_⟩ := p4Q2PZ37BKU_exterior b μ hi C D sub F T ht d hd test
  have e : (∫ U, F U*(R U-1) ∂μ) = ∫ U, F U*R U ∂μ := by
    simp_rw [mul_sub,mul_one]
    rw [integral_sub (p4Q2PZ37BHD_int μ (fun U => F U*R U) (F.continuous.mul R.continuous))
      (p4Q2PZ37BHD_int μ F F.continuous),zero,sub_zero]
  rw [e] at gain
  exact p4Q2PZ37BKJ_joint μ A hnorm y unit N hn m σ F f shape one gram R (3/2) d
    (by norm_num) hd (fun U => by linarith [(capR U).1]) (fun U => by linarith [(capR U).2])
    (by linarith only [gain]) k hk v hv cap short W err tail small a c δ ha hc hd' span
    V dense tiny localGap

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_exponential
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_haarCut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_tilted
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_mirror
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_faces
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_common
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_preserve
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_sync
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_witness
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_fixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_exterior
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKU_joint
