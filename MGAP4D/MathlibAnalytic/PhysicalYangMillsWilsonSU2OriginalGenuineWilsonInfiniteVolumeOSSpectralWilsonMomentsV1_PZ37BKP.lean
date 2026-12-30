import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonMassBoundsV1_PZ37BKO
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

theorem p4Q2PZ37BKP_center (e : IE) :
    ∃ (p : Ix → IP) (j : Ix → Fin 4) (q : G), Chart e p j ∧ chi q = -1 ∧
      (∀ z : G, chi (q*z) = -chi z) ∧ ∀ (U : Cfg) (y : G),
      ActK (Inc {e}) (Put U e (q*y))-ActK (Inc {e}) (Put U e y) =
        2*Pot (Six U p j) y := by
  obtain ⟨p,j,h⟩ := p4Q2PZ37BGL_chart e
  obtain ⟨_,_,_,k⟩ := p4Q2PZ37BKK_tilt (fun _ => 1) 1
  obtain ⟨q,hq,eq,_⟩ := k (-1) 0 (by norm_num)
  have neg (z : G) : chi (q*z) = -chi z := by simpa using eq z
  refine ⟨p,j,q,h,hq,neg,fun U y => ?_⟩
  rw [p4Q2PZ37BGL_action e p j h,p4Q2PZ37BGL_action e p j h]
  have z : Pot (Six U p j) (q*y) = -Pot (Six U p j) y := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,neg]
  rw [z]
  ring

theorem p4Q2PZ37BKP_local (b γ : ℝ) (hb : 0 ≤ b)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (N : ℕ)
    (D : ℕ → Finset IE) (T : ℕ → Cfg → Cfg) (H : ℕ → Obs)
    (first : ∀ U, H 0 U ≤ 1) (lo : ∀ i U, 0 ≤ H i U)
    (good : ∀ i < N, GoodV (D i) (T i)) (inv : ∀ i < N, Function.Involutive (T i))
    (sub : ∀ i < N, ∀ U, H (i+1) U + H (i+1) (T i U) ≤ H i U)
    (drop : ∀ i < N, ∀ U, 0 < H (i+1) U →
      ActK (Inc (D i)) (T i U)+3*(1-Real.cos γ) ≤ ActK (Inc (D i)) U) :
    (1+Real.exp (3*b*(1-Real.cos γ)))^N*(∫ U, H N U ∂μ) ≤ 1 := by
  have h := p4Q2PZ37BKO_center b ((1-Real.cos γ)/4) μ hi N D T H first lo good inv sub
    (fun i k U a => by linarith only [mul_le_mul_of_nonneg_left (drop i k U a) hb])
  rw [show 12*b*((1-Real.cos γ)/4) = 3*b*(1-Real.cos γ) by ring] at h
  exact h

theorem p4Q2PZ37BKP_transport (N W : ℕ) (hw : 0 < W) (U V : Cfg) (x : IE → G)
    (inside : ∀ e ∈ StripL N W, x e*(U e)⁻¹*x e = V e)
    (outside : ∀ e ∉ StripL N W, U e = V e) :
    ∃ T : Cfg → Cfg, GoodV (StripL N W) T ∧ Function.Involutive T ∧ T U = V ∧
      ∀ e ∈ StripL N W, Relation.ReflTransGen (StepK (StripL N W)) (EL (0,0)) e := by
  have h := p4Q2PZ37BKJ_block (StripL N W) (fun _ => x)
    (fun _ => continuous_const) (fun _ _ _ => rfl)
  refine ⟨_,h.1,h.2.1,?_,(p4Q2PZ37BKL_strip N W hw).2.2⟩
  funext e
  by_cases he : e ∈ StripL N W
  · simpa only [if_pos he] using inside e he
  exact (h.2.2 U e he).trans (outside e he)

theorem p4Q2PZ37BKP_haar (D : Finset IE) (T : Cfg → Cfg) (ht : GoodV D T)
    (inv : Function.Involutive T) (H : Obs) (t : ℝ) (A : Cfg) :
    ∃ L : (↥D → G) → (↥D → G), MeasurePreserving L (HaarU D) (HaarU D) ∧
      Function.Involutive L ∧ (∀ x, SwitchM T H t (Patch D A x) = Patch D A (L x)) ∧
      ∀ f : (↥D → G) → ℝ, Measurable f →
        (∫ x, f (L x) ∂(HaarU D)) = ∫ x, f x ∂(HaarU D) := by
  obtain ⟨L,h,i,k⟩ := p4Q2PZ37BKM_haar D T ht inv H t A
  refine ⟨L,h,i,k,fun f hf => ?_⟩
  have a := integral_map h.measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := Measure.map L (HaarU D)))
  rw [h.map_eq] at a
  exact a.symm

theorem p4Q2PZ37BKP_window (x m r : ℝ) (hr : 0 < r)
    (h : ((x-m)/r)^2 < 1) : m-r < x ∧ x < m+r := by
  have a : -1 < (x-m)/r := by nlinarith only [h,sq_nonneg ((x-m)/r+1)]
  have c : (x-m)/r < 1 := by nlinarith only [h,sq_nonneg ((x-m)/r-1)]
  constructor
  · linarith only [(lt_div_iff₀ hr).mp a]
  · linarith only [(div_lt_iff₀ hr).mp c]

theorem p4Q2PZ37BKP_orient (a j m n r s l u k : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hl : 0 < l) (hu : 0 < u) (hk : 0 < k)
    (low : l^2 ≤ m-r) (high : m+r ≤ u^2) (sync : u*k ≤ n-s)
    (pos : 0 < ScoreP a j m n r s) :
    (l ≤ a ∧ a ≤ u ∧ k ≤ j) ∨ (l ≤ -a ∧ -a ≤ u ∧ k ≤ -j) := by
  have x := p4Q2PZ37BKP_window (a^2) m r hr (by linarith only [pos,sq_nonneg ((a*j-n)/s)])
  have y := p4Q2PZ37BKP_window (a*j) n s hs (by linarith only [pos,sq_nonneg ((a^2-m)/r)])
  have aux (v w : ℝ) (hv : 0 ≤ v) (h : v^2 = a^2) (e : v*w = a*j) :
      l ≤ v ∧ v ≤ u ∧ k ≤ w := by
    have vu : v ≤ u := by nlinarith only [hv,hu,h,x.2,high]
    refine ⟨by nlinarith only [hl,hv,h,x.1,low],vu,?_⟩
    by_contra! z
    linarith only [mul_le_mul_of_nonneg_left z.le hv,mul_le_mul_of_nonneg_right vu hk.le,e,sync,y.1]
  rcases le_total 0 a with h|h
  · exact Or.inl (aux a j h rfl rfl)
  exact Or.inr (aux (-a) (-j) (neg_nonneg.mpr h) (by ring) (by ring))

theorem p4Q2PZ37BKP_macro (A J : Obs) (T : Cfg → Cfg)
    (anti : ∀ U, A (T U) = -A U ∧ J (T U) = -J U)
    (m n r s α B δ ε : ℝ) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < α) (hb : ε < B) (hd : 0 < δ) (he : 0 < ε)
    (low : (α+ε)^2 ≤ m-r) (high : m+r ≤ (B-ε)^2)
    (sync : (B-ε)*(δ+ε) ≤ n-s) :
    ∃ H : Obs, (∀ U, 0 ≤ H U ∧ H U ≤ 1) ∧
      (∀ U, 0 < H U → α ≤ A U ∧ A U ≤ B ∧ δ ≤ J U) ∧
      ∀ U, ScoreP (A U) (J U) m n r s ≤ H U+H (T U) := by
  obtain ⟨H,rng,seed,full⟩ := p4Q2PZ37BKM_seed A J α B δ ε he
  refine ⟨H,rng,seed,fun U => ?_⟩
  rcases le_or_gt (ScoreP (A U) (J U) m n r s) 0 with h|h
  · exact h.trans (add_nonneg (rng _).1 (rng _).1)
  have cap : ScoreP (A U) (J U) m n r s ≤ 1 := by
    linarith only [sq_nonneg (((A U)^2-m)/r),sq_nonneg ((A U*J U-n)/s)]
  apply cap.trans
  rcases p4Q2PZ37BKP_orient _ _ m n r s (α+ε) (B-ε) (δ+ε) hr hs
      (by positivity) (sub_pos.mpr hb) (by positivity) low high sync h with a|a
  · rw [full U a.1 (by linarith only [a.2.1]) a.2.2]
    exact le_add_of_nonneg_right (rng _).1
  have z := full (T U) (by rw [(anti U).1]; exact a.1)
    (by rw [(anti U).1]; linarith only [a.2.1]) (by rw [(anti U).2]; exact a.2.2)
  rw [z]
  exact le_add_of_nonneg_left (rng _).1

theorem p4Q2PZ37BKP_refresh (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE) (S : Obs) :
    (∫ U, CK b D S U ∂μ) = ∫ U, S U ∂μ := by
  have h := p4Q2PZ37BKK_orth b μ hi D S 1 (fun _ _ _ => rfl)
  rw [map_sub,inner_sub_right,p4Q2PZ37BJR_inner,p4Q2PZ37BJR_inner] at h
  simp only [ContinuousMap.one_apply,one_mul] at h
  exact (sub_eq_zero.mp h).symm

theorem p4Q2PZ37BKP_mass (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H S : Obs) (α c : ℝ) (lo : ∀ U, 0 ≤ H U)
    (seed : ∀ U, 0 < H U → α ≤ b*(ActK (Inc D) (T U)-ActK (Inc D) U))
    (dom : ∀ U, S U ≤ H U+H (T U))
    (moment : c ≤ ∫ U, CK b D S U ∂μ) :
    c/(1+Real.exp (-α)) ≤ ∫ U, H U ∂μ := by
  rw [p4Q2PZ37BKP_refresh b μ hi D S] at moment
  let Z : Obs := ⟨fun U => H (T U),H.continuous.comp ht.1⟩
  have ih := p4Q2PZ37BHD_int μ H H.continuous
  have iz := p4Q2PZ37BHD_int μ Z Z.continuous
  have p := p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 Z
  change (∫ U, H (T (T U))*RatioX b D T U ∂μ) = ∫ U, Z U ∂μ at p
  simp only [inv _] at p
  have up : (∫ U, Z U ∂μ) ≤ Real.exp (-α)*(∫ U, H U ∂μ) := by
    rw [← p,← integral_const_mul]
    refine integral_mono (p4Q2PZ37BHD_int μ _
      (H.continuous.mul (p4Q2PZ37BGX_ratio b D T ht.1).1)) (ih.const_mul _) (fun U => ?_)
    change H U*RatioX b D T U ≤ Real.exp (-α)*H U
    rw [mul_comm (Real.exp (-α)),p4Q2PZ37BKO_ratio]
    rcases (lo U).eq_or_lt with z|z
    · rw [← z,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (seed U z))) z.le
  have a := moment.trans (integral_mono (p4Q2PZ37BHD_int μ S S.continuous) (ih.add iz) dom)
  change c ≤ ∫ U, H U + Z U ∂μ at a
  rw [integral_add ih iz] at a
  apply (div_le_iff₀ (by positivity : 0 < 1+Real.exp (-α))).mpr
  linarith only [a,up]

theorem p4Q2PZ37BKP_joint (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK b S ∘ₘ μ = μ) (D : Finset IE)
    (T : Cfg → Cfg) (ht : GoodV D T) (inv : Function.Involutive T)
    (H S F : Obs) (α B δ c : ℝ) (ha : 0 < α) (hb : 0 ≤ B) (hd : 0 < δ)
    (rng : ∀ U, 0 ≤ H U ∧ H U ≤ 1)
    (seed : ∀ U, 0 < H U → α ≤ b*(ActK (Inc D) (T U)-ActK (Inc D) U) ∧
      b*(ActK (Inc D) (T U)-ActK (Inc D) U) ≤ B ∧ δ ≤ JumpM F T U)
    (dom : ∀ U, S U ≤ H U+H (T U)) (moment : c ≤ ∫ U, CK b D S U ∂μ) :
    let p := c/(1+Real.exp (-α))
    p ≤ (∫ U, H U ∂μ) ∧ Real.exp (-B)*p ≤ (∫ U, H (T U) ∂μ) ∧
    ∃ R : Obs, (∀ U, 0 ≤ R U ∧ R U ≤ Real.exp B) ∧ ‖I2[μ] (R-1)‖^2 ≤ Real.exp B-1 ∧
      (1-Real.exp (-α))*δ*p/Real.exp B ≤ (∫ U, F U*(R U-1) ∂μ)/Real.exp B := by
  have a := p4Q2PZ37BKP_mass b μ hi D T ht inv H S α c (fun U => (rng U).1)
    (fun U h => (seed U h).1) dom moment
  have z := (p4Q2PZ37BKM_mass b μ hi D T ht inv H F α B δ ha hd (fun U => (rng U).1) seed).1
  exact ⟨a,(mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans z,
    p4Q2PZ37BKN_direct b μ hi D T ht inv H F α B δ _ ha hd hb rng a seed⟩

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_center
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_haar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_window
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_orient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_macro
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_refresh
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_mass
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKP_joint
