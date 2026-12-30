import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonWitnessV1_PZ37BKN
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
theorem p4Q2PZ37BKO_ratio (b : ℝ) (D : Finset IE) (T : Cfg → Cfg) (U : Cfg) :
    RatioX b D T U = Real.exp (-(b*(ActK (Inc D) (T U)-ActK (Inc D) U))) := by
  change Real.exp (-b*ActK (Inc D) (T U)) / Real.exp (-b*ActK (Inc D) U) = _
  rw [← Real.exp_sub]
  congr 1
  ring

theorem p4Q2PZ37BKO_flip (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H P : Obs) (lo : ∀ U, 0 ≤ H U) (sub : ∀ U, H U + H (T U) ≤ P U)
    (c : ℝ) (drop : ∀ U, 0 < H U → b*(ActK (Inc D) (T U)-ActK (Inc D) U) ≤ -c) :
    (1+Real.exp c)*(∫ U, H U ∂μ) ≤ ∫ U, P U ∂μ := by
  let Z : Obs := ⟨fun U => H (T U),H.continuous.comp ht.1⟩
  have p := p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 Z
  change (∫ U, H (T (T U))*RatioX b D T U ∂μ) = ∫ U, Z U ∂μ at p
  simp only [inv _] at p
  have ih := p4Q2PZ37BHD_int μ H H.continuous
  have iz := p4Q2PZ37BHD_int μ Z Z.continuous
  have z : Real.exp c*(∫ U, H U ∂μ) ≤ ∫ U, Z U ∂μ := by
    rw [← p,← integral_const_mul]
    refine integral_mono (ih.const_mul _) (p4Q2PZ37BHD_int μ _
      (H.continuous.mul (p4Q2PZ37BGX_ratio b D T ht.1).1)) (fun U => ?_)
    change Real.exp c*H U ≤ H U*RatioX b D T U
    rw [mul_comm,p4Q2PZ37BKO_ratio]
    rcases (lo U).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [drop U h])) h.le
  rw [add_mul,one_mul]
  refine (add_le_add le_rfl z).trans ?_
  rw [← integral_add ih iz]
  exact integral_mono (ih.add iz) (p4Q2PZ37BHD_int μ P P.continuous) sub

theorem p4Q2PZ37BKO_center (b κ : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (N : ℕ)
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg) (H : ℕ → Obs)
    (first : ∀ U, H 0 U ≤ 1) (lo : ∀ i U, 0 ≤ H i U)
    (good : ∀ i < N, GoodV (D i) (T i)) (inv : ∀ i < N, Function.Involutive (T i))
    (sub : ∀ i < N, ∀ U, H (i+1) U + H (i+1) (T i U) ≤ H i U)
    (drop : ∀ i < N, ∀ U, 0 < H (i+1) U →
      b*(ActK (Inc (D i)) (T i U)-ActK (Inc (D i)) U) ≤ -(12*b*κ)) :
    (1+Real.exp (12*b*κ))^N*(∫ U, H N U ∂μ) ≤ 1 := by
  have aux (n : ℕ) (hn : n ≤ N) :
      (1+Real.exp (12*b*κ))^n*(∫ U, H n U ∂μ) ≤ 1 := by
    induction n with
    | zero =>
      simpa using integral_mono (p4Q2PZ37BHD_int μ (H 0) (H 0).continuous)
        (integrable_const (μ := μ) (1:ℝ)) first
    | succ i ih =>
      have h : i < N := hn
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (p4Q2PZ37BKO_flip b μ hi (D i) (T i) (good i h)
        (inv i h) (H (i+1)) (H i) (lo _) (sub i h) _ (drop i h)) (by positivity)).trans (ih h.le)
  exact aux N le_rfl

theorem p4Q2PZ37BKO_square (x y r K d : ℝ) (hr : 1 ≤ K*r) (hk : 0 < K)
    (hd : 0 ≤ d) (jump : d ≤ y-x) :
    d^2 ≤ (1+K)*(x*x+y*y*r) := by
  have a := mul_le_mul_of_nonneg_right hr (sq_nonneg y)
  have h := pow_le_pow_left₀ hd jump 2
  apply le_of_mul_le_mul_left _ hk
  linarith only [sq_nonneg (K*x+y),mul_le_mul_of_nonneg_left a (show 0 ≤ 1+K by positivity),
    mul_le_mul_of_nonneg_left h hk.le]

theorem p4Q2PZ37BKO_mass (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ)
    (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H Y : Obs) (B d : ℝ) (hd : 0 ≤ d) (rng : ∀ U, 0 ≤ H U ∧ H U ≤ 1)
    (seed : ∀ U, 0 < H U → 0 < b*(ActK (Inc D) (T U)-ActK (Inc D) U) ∧
      b*(ActK (Inc D) (T U)-ActK (Inc D) U) ≤ B ∧ d ≤ Y (T U)-Y U) :
    d^2*(∫ U, H U ∂μ) ≤ (1+Real.exp B)*‖I2[μ] Y‖^2 := by
  let Z : Obs := ⟨fun U => H (T U)*(Y U*Y U),
    (H.continuous.comp ht.1).mul (Y.continuous.mul Y.continuous)⟩
  let L : Obs := H*(Y*Y)
  have iz := p4Q2PZ37BHD_int μ Z Z.continuous
  have il := p4Q2PZ37BHD_int μ L L.continuous
  have p := p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 Z
  have cr := (p4Q2PZ37BGX_ratio b D T ht.1).1
  have it : Integrable (fun U => Z (T U)*RatioX b D T U) μ :=
    p4Q2PZ37BHD_int μ _ ((Z.continuous.comp ht.1).mul cr)
  have upper : (∫ U, L U ∂μ)+(∫ U, Z U ∂μ) ≤ ‖I2[μ] Y‖^2 := by
    rw [← integral_add il iz,← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner]
    refine integral_mono (il.add iz) (p4Q2PZ37BHD_int μ _ (Y.continuous.mul Y.continuous)) (fun U => ?_)
    change H U*(Y U*Y U)+H (T U)*(Y U*Y U) ≤ Y U*Y U
    rw [← add_mul]
    apply mul_le_of_le_one_left (mul_self_nonneg _)
    rcases (rng U).1.eq_or_lt with a|a
    · rw [← a,zero_add]; exact (rng _).2
    have z : H (T U) ≤ 0 := by
      by_contra! h
      have k := (seed _ h).1
      rw [inv U] at k
      linarith only [k,(seed U a).1]
    linarith only [z,(rng U).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left upper (by positivity))
  rw [← p,← integral_add il it,← integral_const_mul,← integral_const_mul]
  refine integral_mono ((p4Q2PZ37BHD_int μ H H.continuous).const_mul _) ((il.add it).const_mul _) (fun U => ?_)
  change d^2*H U ≤ (1+Real.exp B)*(H U*(Y U*Y U)+H (T (T U))*(Y (T U)*Y (T U))*RatioX b D T U)
  rw [inv U]
  rcases (rng U).1.eq_or_lt with a|a
  · simp only [← a,mul_zero,zero_mul,add_zero,le_refl]
  have r : 1 ≤ Real.exp B*RatioX b D T U := by
    rw [p4Q2PZ37BKO_ratio,← Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith only [(seed U a).2.1])
  have w := p4Q2PZ37BKO_square _ _ _ _ _ r (Real.exp_pos _) hd (seed U a).2.2
  linarith only [mul_le_mul_of_nonneg_right w a.le]

theorem p4Q2PZ37BKO_discrete {ι : Type} (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (s : Finset ι)
    (C : ι → Finset IE) (X : ι → Obs) (n : ι → ℝ)
    (sub : ∀ i ∈ s, C i ⊆ D) (closed : ∀ i ∈ s, ClosedK D (C i))
    (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j))
    (own : ∀ i ∈ s, OwnK D (C i) (X i)) (size : ∀ i ∈ s, ‖I2[μ] (X i)‖ ≤ n i)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H : Obs) (B d : ℝ) (hd : 0 ≤ d) (rng : ∀ U, 0 ≤ H U ∧ H U ≤ 1)
    (seed : ∀ U, 0 < H U → 0 < b*(ActK (Inc D) (T U)-ActK (Inc D) U) ∧
      b*(ActK (Inc D) (T U)-ActK (Inc D) U) ≤ B ∧
      d ≤ (∑ i ∈ s, X i : Obs) (T U)-(∑ i ∈ s, X i : Obs) U) :
    d^2*(∫ U, H U ∂μ) ≤ (1+Real.exp B)*(∑ i ∈ s, (n i)^2) := by
  let Y : Obs := ∑ i ∈ s, (X i-CK b (C i) (X i))
  have same (U : Cfg) : (∑ i ∈ s, X i : Obs) (T U)-Y (T U) =
      (∑ i ∈ s, X i : Obs) U-Y U := by
    simp only [Y,Finset.sum_sub_distrib,ContinuousMap.sub_apply,sub_sub_cancel]
    simp only [ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun i h =>
      p4Q2PZ37BKK_frozen b D (C i) (closed i h) (X i) (own i h) _ _ (p4Q2PZ37BHE_out _ _ ht U)
  refine le_trans (p4Q2PZ37BKO_mass b μ hi D T ht inv H Y B d hd rng ?_)
    (mul_le_mul_of_nonneg_left (p4Q2PZ37BKK_components b μ hi D s C X n sub closed dis own size)
      (by positivity))
  intro U h
  exact ⟨(seed U h).1,(seed U h).2.1,by linarith only [same U,(seed U h).2.2]⟩

theorem p4Q2PZ37BKO_strip (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (N W : ℕ) (hn : 0 < N)
    (T : Cfg → Cfg) (ht : GoodV (StripL N W) T) (inv : Function.Involutive T)
    (X : ℕ → Obs) (m σ : ℝ) (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖ ≤ 1)
    (H : Obs) (B d : ℝ) (hd : 0 ≤ d) (rng : ∀ U, 0 ≤ H U ∧ H U ≤ 1)
    (seed : ∀ U, 0 < H U → 0 < b*(ActK (Inc (StripL N W)) (T U)-ActK (Inc (StripL N W)) U) ∧
      b*(ActK (Inc (StripL N W)) (T U)-ActK (Inc (StripL N W)) U) ≤ B ∧
      N*d ≤ (∑ i ∈ Finset.range N, X i : Obs) (T U)-(∑ i ∈ Finset.range N, X i : Obs) U) :
    N*d^2*(∫ U, H U ∂μ) ≤ (1+Real.exp B)*((Real.exp (2*(W*|b|))+(Real.exp (2*(W*|b|)))⁻¹)/2) := by
  let D := StripL N W
  let Y := fun i => ResidM b D (X i)
  have same (U : Cfg) : (∑ i ∈ Finset.range N, X i) (T U)-(∑ i ∈ Finset.range N, Y i) (T U) =
      (∑ i ∈ Finset.range N, X i) U-(∑ i ∈ Finset.range N, Y i) U := by
    simp only [Y,Finset.sum_sub_distrib,ContinuousMap.sub_apply,sub_sub_cancel,ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => p4Q2PZ37BKM_fix b D (X i) _ _ (p4Q2PZ37BHE_out _ _ ht U)
  have a := p4Q2PZ37BKO_mass b μ hi D T ht inv H (∑ i ∈ Finset.range N, Y i) B (N*d)
    (by positivity) rng (fun U h => ⟨(seed U h).1,(seed U h).2.1,by linarith only [same U,(seed U h).2.2]⟩)
  rw [map_sum] at a
  have z := a.trans (mul_le_mul_of_nonneg_left
    (p4Q2PZ37BKL_sum (W*|b|) (by positivity) N (fun i => I2[μ] (Y i))
      (fun i h j k => (le_abs_self _).trans (p4Q2PZ37BKM_gram b μ hi N W X m σ val unit i h j k)))
    (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  linarith only [z]

theorem p4Q2PZ37BKO_width (t B N d p : ℝ) (ht : 0 ≤ t) (hn : 0 < N) (hd : 0 < d) (hp : 0 < p)
    (h : N*d^2*p ≤ (1+Real.exp B)*((Real.exp (2*t)+(Real.exp (2*t))⁻¹)/2)) :
    Real.log (N*d^2*p/(1+Real.exp B)) ≤ 2*t := by
  apply p4Q2PZ37BKL_width t _ ht (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < 1+Real.exp B),mul_comm _ (1+Real.exp B)]
  exact h

theorem p4Q2PZ37BKO_connected (N W : ℕ) (hw : 0 < W) (x : IE → G) :
    ∃ T : Cfg → Cfg, GoodV (StripL N W) T ∧ Function.Involutive T ∧
      (StripL N W).card = 2*N*W ∧
      ∀ e ∈ StripL N W, Relation.ReflTransGen (StepK (StripL N W)) (EL (0,0)) e ∧
        T (fun _ => 1) e = x e*x e := by
  have h := p4Q2PZ37BKJ_block (StripL N W) (fun _ => x)
    (fun _ => continuous_const) (fun _ _ _ => rfl)
  have a := p4Q2PZ37BKL_strip N W hw
  refine ⟨_,h.1,h.2.1,a.1,fun e he => ⟨a.2.2 e he,?_⟩⟩
  simp only [if_pos he,inv_one,mul_one]

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKO_ratio
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKO_flip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKO_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKO_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKO_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKO_discrete
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKO_strip
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKO_width
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKO_connected
