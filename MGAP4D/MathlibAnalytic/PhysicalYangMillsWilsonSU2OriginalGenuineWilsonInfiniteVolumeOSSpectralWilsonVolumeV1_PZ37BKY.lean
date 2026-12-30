import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonAccelerationV1_PZ37BKX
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

local notation "AbsX" => (fun (μ : Measure Cfg) (V : Obs) => ∫ U, |V U| ∂μ)
local notation "NeedY[" μ "]" => (fun (E : Finset IE) (F : Obs) (q : ℝ) =>
  ∀ Y : Obs, FixM E Y → q ≤ 4*‖I2[μ] (F-Y)‖)

theorem p4Q2PZ37BKY_sync (s : Finset ℕ) (d r : ℕ → ℝ)
    (same : ∀ i ∈ s, 0 ≤ d i*r i) (nz : ∀ i ∈ s, r i ≠ 0) :
    |∑ i ∈ s, d i*(∏ j ∈ s.erase i, r j)| =
    ∑ i ∈ s, |d i*(∏ j ∈ s.erase i, r j)| := by
  let P := ∏ i ∈ s, r i
  let v := fun i => d i*(∏ j ∈ s.erase i, r j)
  have ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr nz
  have sign (i : ℕ) (hi : i ∈ s) : 0 ≤ v i * P := by
    have e : P = r i*(∏ j ∈ s.erase i, r j) := (Finset.mul_prod_erase s r hi).symm
    rw [e]
    unfold v
    convert mul_nonneg (same i hi) (sq_nonneg (∏ j ∈ s.erase i, r j)) using 1
    ring
  change |∑ i ∈ s, v i| = ∑ i ∈ s, |v i|
  apply mul_right_cancel₀ (abs_ne_zero.mpr ne)
  rw [← abs_mul,Finset.sum_mul,Finset.sum_mul,abs_of_nonneg (Finset.sum_nonneg sign)]
  exact Finset.sum_congr rfl (fun i hi => by rw [← abs_mul,abs_of_nonneg (sign i hi)])

theorem p4Q2PZ37BKY_projection (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D E : Finset IE) (sub : D ⊆ E)
    (F Y : Obs) (fix : FixM E Y) :
    ‖I2[μ] (CK b D F-Y)‖ ≤ ‖I2[μ] (F-Y)‖ := by
  have hy : FixM D Y := fun U V off => fix U V
    (fun e he => off e (fun h => he (sub h)))
  have h := p4Q2PZ37BKK_orth b μ hi D F (CK b D F-Y) (by
    intro U V off
    simp only [ContinuousMap.sub_apply,p4Q2PZ37BKM_fix b D F U V off,hy U V off])
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [show F-Y = (CK b D F-Y)+(F-CK b D F) by abel,map_add,norm_add_sq_real]
  change ⟪I2[μ] (CK b D F-Y),I2[μ] (F-CK b D F)⟫_ℝ = 0 at h
  rw [h,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem p4Q2PZ37BKY_move (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (M Y : Obs) (S : Cfg → Cfg) (mp : MeasurePreserving S μ μ)
    (fix : ∀ U, Y (S U) = Y U) :
    (∫ U, |JumpM M S U| ∂μ) ≤ 2*‖I2[μ] (M-Y)‖ := by
  let L := M-Y
  have i := p4Q2PZ37BHD_int μ L L.continuous
  have j : Integrable (fun U => L (S U)) μ := mp.integrable_comp_of_integrable i
  have a := integral_map_of_stronglyMeasurable (μ := μ) mp.measurable
    L.continuous.abs.stronglyMeasurable
  rw [mp.map_eq] at a
  have k : AbsX μ L ≤ ‖I2[μ] L‖ :=
    le_of_sq_le_sq (p4Q2PZ37BKT_mean μ L) (norm_nonneg _)
  have eq : (fun U => |JumpM M S U|) = (fun U => |L (S U)-L U|) := by
    funext U
    change |M (S U)-M U| = |M (S U)-Y (S U)-(M U-Y U)|
    rw [fix,sub_sub_sub_cancel_right]
  rw [eq]
  refine le_trans (b := ∫ U, |L (S U)|+|L U| ∂μ)
    (integral_mono (j.sub i).abs (j.abs.add i.abs) (fun U => abs_sub _ _)) ?_
  rw [integral_add j.abs i.abs,← a,← two_mul]
  exact mul_le_mul_of_nonneg_left k (by norm_num)

theorem p4Q2PZ37BKY_need (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D E : Finset IE) (sub : D ⊆ E)
    (F V Z : Obs) (T : ℝ → Cfg → Cfg) (ct : ∀ s, Continuous (T s))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (off : ∀ s U, OffK E (T s U) U)
    (vel : ∀ U s, HasDerivAt (fun r => CK b D F (T r U)) (V (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => V (T r U)) (Z (T s U)) s)
    (ha : 0 < AbsX μ V) (hb : 0 < AbsX μ Z) :
    NeedY[μ] E F ((AbsX μ V)^2/(AbsX μ Z)) := by
  intro Y fix
  let t := (AbsX μ V)/(AbsX μ Z)
  have j := p4Q2PZ37BKX_opt μ (CK b D F) V Z T ct mp start vel acc ha hb
  have k := j.trans (p4Q2PZ37BKY_move μ (CK b D F) Y _ (mp t)
    (fun U => fix _ _ (off t U)))
  have e : (AbsX μ V)^2/(2*(AbsX μ Z)) = (AbsX μ V)^2/(AbsX μ Z)/2 := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [e] at k
  linarith only [k,p4Q2PZ37BKY_projection b μ hi D E sub F Y fix]

theorem p4Q2PZ37BKY_budget (μ : Measure Cfg) [IsProbabilityMeasure μ] (E : Finset IE) (F Y : Obs)
    (q : ℝ) (hq : 0 ≤ q) (need : NeedY[μ] E F q) (fix : FixM E Y)
    (N : ℕ) (hn : 0 < N) (K : ℝ)
    (cost : (N:ℝ)^2 * ‖I2[μ] (F-Y)‖^2 ≤ (N:ℝ)*K) :
    (N:ℝ)*q^2 ≤ 16*K := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (need Y fix) 2) (sq_nonneg (N:ℝ))
  apply le_of_mul_le_mul_left _ n
  linarith only [a,cost]

theorem p4Q2PZ37BKY_flat (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (E : Finset IE) (flat : FlatV E)
    (N : ℕ) (hn : 0 < N) (X : ℕ → Obs) (m σ : ℝ)
    (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖ ≤ 1) (F : Obs)
    (shape : (∑ i ∈ Finset.range N, X i) = (N:ℝ) • F)
    (q : ℝ) (hq : 0 ≤ q) (need : NeedY[μ] E F q) :
    (N:ℝ)*q^2 ≤ 16 := by
  have a := p4Q2PZ37BKV_slice b μ hi E flat N X m σ val unit F shape
  simpa only [mul_one] using p4Q2PZ37BKY_budget μ E F (CK b E F) q hq need
    (p4Q2PZ37BKM_fix b E F) N hn 1 (by rw [mul_one]; exact a)

theorem p4Q2PZ37BKY_strip (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (N W : ℕ) (hn : 0 < N)
    (X : ℕ → Obs) (m σ : ℝ)
    (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖ ≤ 1) (F : Obs)
    (shape : (∑ i ∈ Finset.range N, X i) = (N:ℝ) • F)
    (q : ℝ) (hq : 0 < q) (need : NeedY[μ] (StripL N W) F q) :
    Real.log ((N:ℝ)*q^2/16) ≤ 2*((W:ℝ)*|b|) := by
  let E := StripL N W
  let Z := ∑ i ∈ Finset.range N, CK b E (X i)
  let Y := (N:ℝ)⁻¹ • Z
  have fix : FixM E Y := by
    intro U V off
    have e : Z U = Z V := by
      simp only [Z,ContinuousMap.sum_apply]
      exact Finset.sum_congr rfl (fun i _ => p4Q2PZ37BKM_fix b E _ U V off)
    simp only [Y,ContinuousMap.smul_apply,e]
  have h := p4Q2PZ37BKS_strip b μ hi N W X m σ val unit
  have nz : (N:ℝ) ≠ 0 := by positivity
  have a : (∑ i ∈ Finset.range N, ResidM b E (X i)) = (N:ℝ) • (F-Y) := by
    change (∑ i ∈ Finset.range N, (X i-CK b E (X i))) = _
    rw [Finset.sum_sub_distrib,shape,smul_sub]
    unfold Y
    rw [smul_inv_smul₀ nz]
  rw [a,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N),mul_pow] at h
  have k := p4Q2PZ37BKY_budget μ E F Y q hq.le need fix N hn _ h
  apply p4Q2PZ37BKL_width _ _ (by positivity) (by positivity)
  linarith only [k]

theorem p4Q2PZ37BKY_axis (a b x y : ℝ)
    (pos : 0 ≤ a-b+(x-y)) (neg : 0 ≤ a-b-(x-y)) :
    |x-y| ≤ a-b := by
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem p4Q2PZ37BKY_error (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (F G₀ : Obs) (m : ℕ) (hm : 0 < m) (N : ℕ) (X : ℕ → Obs)
    (shape : (∑ i ∈ Finset.range N, X i) = (N:ℝ) • (F-G₀))
    (diag : ∀ i, ‖I2[μ] (X i)‖^2 ≤ 4)
    (C : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (unit : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (axis : ∀ i j, |C i j-C (i+1) j| ≤ c i-c (i+1))
    (symm : ∀ i j, C i j = C j i)
    (mirror : ∀ i n, 2*⟪I2[μ] (X i),I2[μ] (X (i+m*(2*(n+1))))⟫_ℝ ≤
      (C (n+1) (n+1)-2*C (n+2) (n+1)+C (n+2) (n+2)) +
      (C (n+1) (n+1)-2*C (n+1) n+C n n)) :
    (N:ℝ)^2 * ‖I2[μ] (F-G₀)‖^2 ≤ (m:ℝ)*(16*N) := by
  let d := fun i : ℕ => c i+c (i+1)
  have hb : d 0 ≤ 2 := by
    unfold d
    linarith only [(unit 0).2,(unit (0+1)).2]
  have hp (i : ℕ) : 0 ≤ d i := by
    unfold d
    linarith only [(unit i).1,(unit (i+1)).1]
  have h := p4Q2PZ37BKT_stride (fun i => I2[μ] (X i)) d hb hp diag m hm
    (fun i j => p4Q2PZ37BKS_diagonalStep C c axis symm j _ (mirror i j)) N
  rw [← map_sum,shape,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N),
    mul_pow] at h
  exact h

theorem p4Q2PZ37BKY_mask (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (E : Finset IE) (F G₀ : Obs) (q : ℝ) (need : NeedY[μ] E F q)
    (N : ℕ) (hn : 0 < N) (s : Finset ℕ) (Y : ℕ → Obs)
    (unit : ∀ i ∈ s, ‖I2[μ] (Y i)‖ ≤ 1)
    (fix : FixM E (G₀-(N:ℝ)⁻¹ • (∑ i ∈ s, Y i))) :
    (N:ℝ)*q ≤ 4*((N:ℝ)*‖I2[μ] (F-G₀)‖+s.card) := by
  let Z := ∑ i ∈ s, Y i
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have k : ‖I2[μ] Z‖ ≤ (s.card:ℝ) := by
    unfold Z
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using Finset.sum_le_sum unit
  have a := need _ fix
  change q ≤ 4*‖I2[μ] (F-(G₀-(N:ℝ)⁻¹ • Z))‖ at a
  rw [show F-(G₀-(N:ℝ)⁻¹ • Z) = F-G₀+(N:ℝ)⁻¹ • Z by abel,map_add,map_smul] at a
  have h := norm_add_le (I2[μ] (F-G₀)) ((N:ℝ)⁻¹ • I2[μ] Z)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr n)] at h
  have u := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ) ≤ 4))) n.le
  rw [mul_left_comm (N:ℝ) 4, mul_add,mul_inv_cancel_left₀ n.ne'] at u
  linarith only [u,k]

theorem p4Q2PZ37BKY_count (N m R : ℕ) (hn : 0 < N) (hm : m ≤ R)
    (q x z : ℝ) (hq : 0 ≤ q) (scale : 1024*(R:ℝ) ≤ (N:ℝ)*q^2)
    (err : (N:ℝ)^2*x^2 ≤ (m:ℝ)*(16*N))
    (mask : (N:ℝ)*q ≤ 4*((N:ℝ)*x+z)) :
    (N:ℝ)*q ≤ 8*z := by
  have n : (0:ℝ) < N := by exact_mod_cast hn
  have h : (m:ℝ) ≤ R := by exact_mod_cast hm
  have small : 8*((N:ℝ)*x) ≤ (N:ℝ)*q := by
    apply le_of_sq_le_sq _ (mul_nonneg n.le hq)
    linarith only [err,mul_le_mul_of_nonneg_left h n.le,mul_le_mul_of_nonneg_left scale n.le]
  linarith only [small,mask]

theorem p4Q2PZ37BKY_volume (E : Finset IE) (N R : ℕ) (q : ℝ)
    (hit : ℕ → Finset IE) (sub : ∀ i ∈ Finset.range R, hit i ⊆ E)
    (disj : ∀ i ∈ Finset.range R, ∀ j ∈ Finset.range R, i ≠ j → Disjoint (hit i) (hit j))
    (many : ∀ i ∈ Finset.range R, (N:ℝ)*q ≤ 8*((hit i).card:ℝ)) :
    (R:ℝ)*N*q ≤ 8*(E.card:ℝ) := by
  have u : (Finset.range R).biUnion hit ⊆ E := by
    intro e he
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp he
    exact sub i hi h
  have c := Finset.card_le_card u
  rw [Finset.card_biUnion (fun i hi j hj h => disj i hi j hj h)] at c
  have a : (∑ i ∈ Finset.range R, ((hit i).card:ℝ)) ≤ E.card := by exact_mod_cast c
  have k := Finset.sum_le_sum many
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at k
  linarith only [k,a]

theorem p4Q2PZ37BKY_moments (A B M S L : ℝ)
    (hb : 0 < B) (hs : 0 < S) (hl : 0 < L)
    (test : M ≤ S*A) (size : 0 < M) (cost : B ≤ L) :
    M^2/(S^2*L) ≤ A^2/B := by
  apply (div_le_div_iff₀ (by positivity : 0 < S^2*L) hb).mpr
  have h : M ≤ S*A := test
  have u := mul_le_mul (pow_le_pow_left₀ size.le h 2) cost hb.le (sq_nonneg _)
  linarith only [u]

theorem p4Q2PZ37BKY_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (b : ℝ) (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE)
    (zero : (∫ U, F U ∂μ) = 0) (d : ℝ) (hd : 0 < d)
    (C : Finset IE) (sub : C ⊆ D) (P Z : Obs) (T : ℝ → Cfg → Cfg)
    (good : ∀ s, GoodV D (T s)) (mp : ∀ s, MeasurePreserving (T s) μ μ) (start : T 0 = id)
    (vel : ∀ U s, HasDerivAt (fun r => CK b C F (T r U)) (P (T s U)) s)
    (acc : ∀ U s, HasDerivAt (fun r => P (T r U)) (Z (T s U)) s)
    (ha' : 0 < AbsX μ P) (hb : 0 < AbsX μ Z)
    (pos : ∀ U, 0 < IW b D U) (same : ∀ s U, IW b D (T s U) = IW b D U)
    (floor : 100*d*(AbsX μ Z) ≤ (AbsX μ P)^2)
    (k : ℕ) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v) (cap : v ≤ 16*d^2)
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd' : 0 < δ) (span : δ ≤ 4*a*k)
    (V : Submodule ℝ H) (dense : Dense (V : Set H)) (tiny : c*a ≤ 1)
    (localGap : ∀ x ∈ V, ‖x‖ = 1 → c*a ≤ 1-‖(A^2) x‖^2) :
    v/2*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2 ∧
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  have j := p4Q2PZ37BKX_opt μ (CK b C F) P Z T (fun s => (good s).1) mp start vel acc ha' hb
  let t := (AbsX μ P)/(AbsX μ Z)
  refine p4Q2PZ37BKU_joint μ A hnorm y unit N hn m σ F f shape one gram b hi D zero
    d hd C sub _ (good t) ?_ k hk v hv cap short W err tail small a c δ ha hc hd' span V dense tiny localGap
  have ratio (U : Cfg) : RatioX b D (T t) U = 1 := by
    change IW b D (T t U) / IW b D U = 1
    rw [same,div_self (pos U).ne']
  simp only [ratio,min_self,mul_one]
  refine le_trans ?_ j
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hb)).mpr
  linarith only [floor]

theorem p4Q2PZ37BKY_fourth (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (V Z : Obs) (t L : ℝ) (ht : 0 < t) (hl : 0 < L) (hb : 0 < AbsX μ Z)
    (cost : ‖I2[μ] Z‖ ≤ L)
    (pos : 0 < 3*t^2*(∫ U, (V U)^2 ∂μ)-(∫ U, (V U)^4 ∂μ)) :
    (3*t^2*(∫ U, (V U)^2 ∂μ)-(∫ U, (V U)^4 ∂μ))^2/((2*t^3)^2*L) ≤
      (AbsX μ V)^2/(AbsX μ Z) := by
  have i := p4Q2PZ37BHD_int μ (fun U => |V U|) V.continuous.abs
  have j := p4Q2PZ37BHD_int μ (fun U => (V U)^2) (V.continuous.pow 2)
  have k := p4Q2PZ37BHD_int μ (fun U => (V U)^4) (V.continuous.pow 4)
  have a : (∫ U, 3*t^2*(V U)^2-(V U)^4 ∂μ) ≤ ∫ U, 2*t^3*|V U| ∂μ :=
    integral_mono ((j.const_mul _).sub k) (i.const_mul _) (fun U => p4Q2PZ37BKS_fourth _ _ ht.le)
  rw [integral_sub (j.const_mul _) k,integral_const_mul,integral_const_mul] at a
  exact p4Q2PZ37BKY_moments _ _ _ _ _ hb (by positivity) hl a pos
    ((le_of_sq_le_sq (p4Q2PZ37BKT_mean μ Z) (norm_nonneg _)).trans cost)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_sync
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_projection
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_move
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_need
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_budget
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_flat
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_strip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_axis
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_error
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_mask
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_count
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_volume
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKY_fourth
