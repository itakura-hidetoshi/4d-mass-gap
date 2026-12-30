import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonActiveV1_PZ37BLB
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

local notation "CosC" => (fun (t : ℝ) (D : Obs) =>
  (⟨fun U => 1-Real.cos (t*D U), continuous_const.sub
    (Real.continuous_cos.comp (continuous_const.mul D.continuous))⟩ : Obs))
local notation "SinC" => (fun (t : ℝ) (D : Obs) =>
  (⟨fun U => Real.sin (t*D U),
    Real.continuous_sin.comp (continuous_const.mul D.continuous)⟩ : Obs))

theorem p4Q2PZ37BLC_stationary (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (F H : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (der : ∀ U s, HasDerivAt (fun r => F (T r U)) (H (T s U)) s) :
    (∫ U, H U ∂μ) = 0 := by
  have d := p4Q2PZ37BKX_diff μ 0 F H T ct der 0
  have eq : (fun r => ∫ U, F (T r U) ∂μ) = fun _ : ℝ => ∫ U, F U ∂μ := by
    funext r
    have h := integral_map_of_stronglyMeasurable (μ := μ) (mp r).measurable
      F.continuous.stronglyMeasurable
    rw [(mp r).map_eq] at h
    exact h.symm
  have h : HasDerivAt (fun r => ∫ U, F (T r U) ∂μ) (∫ U, H U ∂μ) 0 := by
    simpa [start] using d
  rw [eq] at h
  exact h.unique (hasDerivAt_const _ _)

theorem p4Q2PZ37BLC_cos (x : ℝ) : |1-Real.cos x| ≤ |x| := by
  have e : 1-Real.cos x = 2*Real.sin (x/2)^2 := by
    have h := Real.cos_add (x/2) (x/2)
    rw [show x/2+x/2 = x by ring] at h
    linarith only [h,Real.sin_sq_add_cos_sq (x/2)]
  rw [e,abs_of_nonneg (by positivity),← sq_abs]
  have u := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (x/2))
    (abs_nonneg (Real.sin (x/2)))
  have v : |Real.sin (x/2)| ≤ |x/2| := Real.abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at v
  linarith only [u,v]

theorem p4Q2PZ37BLC_defect (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Obs) (t : ℝ) (ht : 0 ≤ t) :
    ‖I2[μ] (CosC t D)‖ ≤ t*‖I2[μ] D‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    p4Q2PZ37BJR_inner,p4Q2PZ37BJR_inner,← integral_const_mul]
  let C := CosC t D
  refine integral_mono (p4Q2PZ37BHD_int μ _ (C.continuous.mul C.continuous))
    (p4Q2PZ37BHD_int μ _ (continuous_const.mul (D.continuous.mul D.continuous))) (fun U => ?_)
  change (1-Real.cos (t*D U))*(1-Real.cos (t*D U)) ≤ t^2*(D U*D U)
  have h := pow_le_pow_left₀ (abs_nonneg _) (p4Q2PZ37BLC_cos (t*D U)) 2
  rw [sq_abs,sq_abs,mul_pow] at h
  rw [← sq,← sq]
  exact h

theorem p4Q2PZ37BLC_sine (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D Y V Z : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (first : ∀ U s, HasDerivAt (fun r => D (T r U)) (Y (T s U)) s)
    (second : ∀ U s, HasDerivAt (fun r => V (T r U)) (Z (T s U)) s)
    (t : ℝ) (ht : 0 ≤ t) :
    t*|∫ U, Y U*V U ∂μ| ≤ AbsX μ Z+t^2*(‖I2[μ] D‖*‖I2[μ] (Y*V)‖) := by
  let C := CosC t D
  let S := SinC t D
  let W := Y*V
  have e := p4Q2PZ37BLC_stationary μ (S*V) (t • (W-C*W)+S*Z) T ct mp start (by
    intro U s
    have h := (((first U s).const_mul t).sin).mul (second U s)
    change HasDerivAt (fun r => Real.sin (t*D (T r U))*V (T r U))
      (t*(Y (T s U)*V (T s U)-(1-Real.cos (t*D (T s U)))*(Y (T s U)*V (T s U)))+
        Real.sin (t*D (T s U))*Z (T s U)) s
    convert h using 1
    ring)
  have i := p4Q2PZ37BHD_int μ W W.continuous
  have j := p4Q2PZ37BHD_int μ (fun U => C U*W U) (C.continuous.mul W.continuous)
  have k := p4Q2PZ37BHD_int μ (fun U => S U*Z U) (S.continuous.mul Z.continuous)
  change (∫ U, t*(W U-C U*W U)+S U*Z U ∂μ) = 0 at e
  have ij : Integrable (fun U => W U-C U*W U) μ := i.sub j
  rw [integral_add (ij.const_mul t) k,integral_const_mul,integral_sub i j] at e
  have b : |∫ U, S U*Z U ∂μ| ≤ AbsX μ Z := by
    have u := norm_integral_le_integral_norm (μ := μ) (fun U => S U*Z U)
    simp only [Real.norm_eq_abs] at u
    refine u.trans
      (integral_mono k.abs (p4Q2PZ37BHD_int μ _ Z.continuous.abs) (fun U => ?_))
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have c := (abs_real_inner_le_norm (I2[μ] C) (I2[μ] W)).trans
    (mul_le_mul_of_nonneg_right (p4Q2PZ37BLC_defect μ D t ht) (norm_nonneg _))
  rw [p4Q2PZ37BJR_inner] at c
  change t*|∫ U, W U ∂μ| ≤ AbsX μ Z+t^2*(‖I2[μ] D‖*‖I2[μ] W‖)
  rw [show t*|∫ U, W U ∂μ| = |t*(∫ U, W U ∂μ)| by rw [abs_mul,abs_of_nonneg ht]]
  apply abs_le.mpr
  constructor <;> linarith only [e,(abs_le.mp b).1,(abs_le.mp b).2,
    mul_le_mul_of_nonneg_left (abs_le.mp c).1 ht,mul_le_mul_of_nonneg_left (abs_le.mp c).2 ht]

theorem p4Q2PZ37BLC_opt (r B L : ℝ) (hb : 0 < B) (hl : 0 ≤ L)
    (test : ∀ t : ℝ, 0 ≤ t → t*|r| ≤ B+t^2*L) : r^2 ≤ 4*B*L := by
  by_cases h : r = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hr := abs_pos.mpr h
  have a := test (2*B/|r|) (by positivity)
  rw [div_mul_cancel₀ _ hr.ne',div_pow,sq_abs,div_mul_eq_mul_div] at a
  have u := (le_div_iff₀ (sq_pos_of_ne_zero h)).mp
    (show B ≤ (2*B)^2*L/r^2 by linarith only [a])
  apply le_of_mul_le_mul_left _ hb
  linarith only [u]

theorem p4Q2PZ37BLC_absolute (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (M G V U Z : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (v : ∀ x s, HasDerivAt (fun r => M (T r x)) (V (T s x)) s)
    (u : ∀ x s, HasDerivAt (fun r => G (T r x)) (U (T s x)) s)
    (z : ∀ x s, HasDerivAt (fun r => V (T r x)) (Z (T s x)) s)
    (hb : 0 < AbsX μ Z) :
    ((∫ x, V x*V x ∂μ)-(∫ x, U x*V x ∂μ))^2 ≤
      4*AbsX μ Z*(‖I2[μ] (M-G)‖*‖I2[μ] ((V-U)*V)‖) := by
  apply p4Q2PZ37BLC_opt _ _ _ hb (by positivity)
  intro t ht
  have a := p4Q2PZ37BLC_sine μ (M-G) (V-U) V Z T ct mp start
    (fun x s => (v x s).sub (u x s)) z t ht
  simp only [ContinuousMap.sub_apply,sub_mul] at a
  rw [integral_sub (p4Q2PZ37BHD_int μ (fun x => V x*V x) (V.continuous.mul V.continuous))
    (p4Q2PZ37BHD_int μ (fun x => U x*V x) (U.continuous.mul V.continuous))] at a
  rw [sub_mul V U V]
  exact a

theorem p4Q2PZ37BLC_ratio (a h A B d K : ℝ) (ha : 0 < a) (hb : 0 < B)
    (gap : 2*h ≤ a) (mean : A^2 ≤ a) (cost : (a-h)^2 ≤ 4*B*(d*K)) :
    A^2/B ≤ 16*d*K/a := by
  have k : a ≤ 2*(a-h) := by linarith only [gap]
  apply (div_le_div_iff₀ hb ha).mpr
  linarith only [mul_le_mul_of_nonneg_right mean ha.le,pow_le_pow_left₀ ha.le k 2,cost]

theorem p4Q2PZ37BLC_event (q a h d K η : ℝ) (ha : 0 < a) (he : η ≤ q)
    (gap : 2*h ≤ a → q ≤ 16*d*K/a) :
    a < 2*h ∨ η*a ≤ 16*d*K := by
  by_cases e : 2*h ≤ a
  · exact Or.inr ((le_div_iff₀ ha).mp (he.trans (gap e)))
  exact Or.inl (lt_of_not_ge e)

theorem p4Q2PZ37BLC_dual {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → H) (Z : H) (L : κ → H)
    (b w : ι → ℝ) (s : κ → ℝ)
    (rhs : ∀ i, b i = -⟪D i,Z⟫_ℝ)
    (kernel : ∀ j, ∑ i, w i*⟪D i,L j⟫_ℝ = 0) :
    |∑ i, w i*b i| ≤ ‖∑ i, w i • D i‖*‖Z+∑ j, s j • L j‖ := by
  have h := abs_real_inner_le_norm (∑ i, w i • D i) (Z+∑ j, s j • L j)
  rw [inner_add_right,inner_sum] at h
  have sm (r : ℝ) (x y : H) : ⟪r • x,y⟫_ℝ = r*⟪x,y⟫_ℝ := by
    simp [inner_smul_left]
  simp only [inner_smul_right,sum_inner,sm,kernel,mul_zero,
    Finset.sum_const_zero,add_zero] at h
  simp only [rhs,mul_neg,Finset.sum_neg_distrib,abs_neg]
  exact h

local notation "CofA[" Y "," Z "," h "," v "]" => ((Z h)*(Y v)-(Y h)*(Z v))
local notation "AltA[" X "," Y "," Z "," h "," f "," v "]" =>
  ((X f)*CofA[Y,Z,h,v]+(Y f)*CofA[Z,X,h,v]+(Z f)*CofA[X,Y,h,v])
local notation "LawA[" D "]" => (∀ f g, D (f*g) = D f*g+f*D g)
local notation "IBPA[" I "," D "," h "]" => (∀ f, I (D f) = I (D h*f))

theorem p4Q2PZ37BLC_response {R : Type} [CommRing R] [Algebra ℝ R]
    (X Y Z : R →ₗ[ℝ] R) (I : R →ₗ[ℝ] ℝ) (h g v p : R)
    (dx : LawA[X]) (dy : LawA[Y]) (dz : LawA[Z])
    (xy : ∀ b, X (Y b) = Y (X b)) (xz : ∀ b, X (Z b) = Z (X b))
    (yz : ∀ b, Y (Z b) = Z (Y b))
    (ix : IBPA[I,X,h]) (iy : IBPA[I,Y,h]) (iz : IBPA[I,Z,h])
    (det : p = AltA[X,Y,Z,h,g,v]) :
    I (v*AltA[X,Y,Z,h,p,g]) = I (p^2) := by
  have a := p4Q2PZ37BLA_flux X Y Z I h (v*p) g dx dy dz xy xz yz ix iy iz
  apply sub_eq_zero.mp
  rw [← map_sub,← a]
  congr 1
  rw [dx v p,dy v p,dz v p,det]
  ring

theorem p4Q2PZ37BLC_match {ι : Type} [Fintype ι] (R : ι → ι → ℝ)
    (b : ι → ℝ) (diag : ∀ i, 0 < R i i)
    (sep : ∀ i j, i ≠ j → R i j = 0) (i : ι) :
    (∑ j, (b j/R j j)*R i j) = b i := by
  rw [Finset.sum_eq_single i]
  · exact div_mul_cancel₀ _ (diag i).ne'
  · intro j _ ne
    rw [sep i j (Ne.symm ne),mul_zero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem p4Q2PZ37BLC_price {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D L : H) (p b : ℝ) (hp : 0 < p) (h : ⟪D,L⟫_ℝ = p) :
    |b| ≤ ‖D‖*‖(b/p) • L‖ := by
  have a := abs_real_inner_le_norm D ((b/p) • L)
  rw [inner_smul_right,h,div_mul_cancel₀ _ hp.ne'] at a
  exact a

theorem p4Q2PZ37BLC_tail {ι : Type} (s : Finset ι) (a h K q : ι → ℝ)
    (m η d : ℝ) (hm : 0 < m) (he : 0 < η) (hd : 0 ≤ d) (hk : ∀ i, 0 ≤ K i)
    (gap : ∀ i, 0 < a i → 2*h i ≤ a i → q i ≤ 16*d*K i/a i) :
    ((s.filter (fun i => η ≤ q i)).card:ℝ)*η*m^2 ≤
      ∑ i ∈ s, (4*η*(a i-m)^2+16*η*(h i)^2+32*m*d*K i) := by
  let f := fun i => 4*η*(a i-m)^2+16*η*(h i)^2+32*m*d*K i
  have z (i : ι) : 0 ≤ 32*m*d*K i := mul_nonneg (by positivity) (hk i)
  have non (i : ι) : 0 ≤ f i := add_nonneg (by positivity) (z i)
  have bound (i : ι) (hi : η ≤ q i) : η*m^2 ≤ f i := by
    unfold f
    have x : 0 ≤ η*(a i-m)^2 := by positivity
    have y : 0 ≤ η*(h i)^2 := by positivity
    by_cases l : 2*a i ≤ m
    · have p : m ≤ 2*(m-a i) := by linarith only [l]
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le p 2) he.le,y,z i]
    by_cases r : 2*h i ≤ a i
    · have p := (le_div_iff₀ (show 0 < a i by linarith only [hm,l])).mp
        (hi.trans (gap i (by linarith only [hm,l]) r))
      have k : η*m ≤ 32*d*K i := by
        linarith only [p,mul_le_mul_of_nonneg_left (le_of_not_ge l) he.le]
      linarith only [x,y,mul_le_mul_of_nonneg_left k hm.le]
    have p : m ≤ 4*h i := by linarith only [l,r]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le p 2) he.le,x,z i]
  let bad := s.filter (fun i => η ≤ q i)
  have u : (∑ _i ∈ bad, η*m^2) ≤ ∑ i ∈ bad, f i :=
    Finset.sum_le_sum fun i hi => bound i (Finset.mem_filter.mp hi).2
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at u
  exact u.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ => non i))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_stationary
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_cos
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_defect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_sine
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_opt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_absolute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_event
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_dual
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_match
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_price
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BLC_tail
