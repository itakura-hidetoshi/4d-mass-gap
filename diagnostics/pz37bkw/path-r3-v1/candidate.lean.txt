import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonSlicesV1_PZ37BKV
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

theorem p4Q2PZ37BKW_commute {ι : Type} (a b : ι → G) (f : (ι → G) → ℝ) :
    (fun u : ι → G => f (a * (u * b))) = fun u => f ((a * u) * b) := by
  funext u
  rw [mul_assoc]

theorem p4Q2PZ37BKW_generator {ι : Type} [Fintype ι]
    (x y v w xy yx : ι → ℝ) (mix : ∀ i, xy i = yx i) (c : ι → ℝ) :
    (∑ i, c i * (y i*x i-x i*y i)) = 0 ∧
    (∑ i, c i * (xy i-yx i)) = 0 ∧
    (∑ i, c i * (y i*v i-x i*w i)) =
      (∑ i, c i*y i*v i) - ∑ i, c i*x i*w i := by
  refine ⟨Finset.sum_eq_zero (fun i _ => by ring),
    Finset.sum_eq_zero (fun i _ => by rw [mix i,sub_self,mul_zero]),?_⟩
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem p4Q2PZ37BKW_span {ι : Type} [Fintype ι]
    (x v z : ι → ℝ) (a w : ℝ) (ha : a ≠ 0) (tangent : ∑ i, v i*x i = 0) :
    (∑ i, (v i/a)*(a*z i-x i*w)) = ∑ i, v i*z i := by
  calc
    _ = ∑ i, (v i*z i - v i*x i*(w/a)) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      field_simp
    _ = _ := by rw [Finset.sum_sub_distrib,← Finset.sum_mul,tangent,zero_mul,sub_zero]

theorem p4Q2PZ37BKW_flow (f x y : ℝ → ℝ)
    (h : ∀ t, HasDerivAt f (y t*x t-x t*y t) t) (t : ℝ) : f t = f 0 := by
  have z (s : ℝ) : HasDerivAt f 0 s := by
    simpa only [mul_comm (y s),sub_self] using h s
  exact is_const_of_deriv_eq_zero (fun s => (z s).differentiableAt)
    (fun s => (z s).deriv) t 0

theorem p4Q2PZ37BKW_word (E : Finset IE) (T S : Cfg → Cfg)
    (ht : GoodV E T) (hs : GoodV E S) (H : Cfg → ℝ)
    (a : ∀ U, H (T U) = H U) (b : ∀ U, H (S U) = H U) :
    GoodV E (T ∘ S) ∧ ∀ U, H ((T ∘ S) U) = H U := by
  refine ⟨⟨ht.1.comp hs.1,fun A => ?_⟩,fun U => (a (S U)).trans (b U)⟩
  obtain ⟨P,hp,p⟩ := ht.2 A
  obtain ⟨Q,hq,q⟩ := hs.2 A
  exact ⟨P ∘ Q,hp.comp hq,fun x => by simp only [Function.comp_apply,q,p]⟩

theorem p4Q2PZ37BKW_chord (f v : ℝ → ℝ) (t K : ℝ) (ht : 0 < t)
    (hd : ∀ s, HasDerivAt f (v s) s)
    (osc : ∀ s ∈ Set.Ioo 0 t, |v 0-v s| ≤ K*t) :
    t*|v 0|-K*t^2 ≤ |f t-f 0| := by
  obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope f v ht
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  rw [sub_zero] at e
  have eq := (eq_div_iff ht.ne').mp e
  rw [← eq,abs_mul,abs_of_pos ht]
  have h := abs_add_le (v 0-v s) (v s)
  rw [sub_add_cancel] at h
  have u : |v 0| ≤ K*t+|v s| := by linarith only [h,osc s hs]
  linarith only [mul_le_mul_of_nonneg_left u ht.le]

theorem p4Q2PZ37BKW_response (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (M V K : Obs) (T : ℝ → Cfg → Cfg) (t : ℝ) (ht : 0 < t)
    (ct : Continuous (T t)) (start : ∀ U, T 0 U = U)
    (hd : ∀ U s, HasDerivAt (fun r => M (T r U)) (V (T s U)) s)
    (osc : ∀ U s, s ∈ Set.Ioo 0 t → |V U-V (T s U)| ≤ K U*t) :
    t*(∫ U, |V U| ∂μ)-(∫ U, K U ∂μ)*t^2 ≤ ∫ U, |JumpM M (T t) U| ∂μ := by
  have i := p4Q2PZ37BHD_int μ (fun U => |V U|) V.continuous.abs
  have j := p4Q2PZ37BHD_int μ K K.continuous
  have k := p4Q2PZ37BHD_int μ (fun U => |M (T t U)-M U|)
    ((M.continuous.comp ct).sub M.continuous).abs
  rw [← integral_const_mul,← integral_mul_const,← integral_sub (i.const_mul t) (j.mul_const _)]
  refine integral_mono ((i.const_mul t).sub (j.mul_const _)) k (fun U => ?_)
  have a := p4Q2PZ37BKW_chord (fun r => M (T r U)) (fun s => V (T s U))
    t (K U) ht (hd U) (fun s hs => by change |V (T 0 U)-V (T s U)| ≤ K U*t; rw [start]; exact osc U s hs)
  change t*|V (T 0 U)|-K U*t^2 ≤ |M (T t U)-M (T 0 U)| at a
  rw [start] at a
  exact a

theorem p4Q2PZ37BKW_extract {ι : Type} (J : ι → ℝ) (r : ℝ) (hr : 0 < r)
    (dual : ∀ b : ℝ, (∀ i, J i ≤ b) → r ≤ b) : ∃ i, r/2 ≤ J i := by
  by_contra! h
  linarith [dual (r/2) (fun i => (h i).le)]

theorem p4Q2PZ37BKW_gain (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D E : Finset IE) (sub : D ⊆ E)
    (F : Obs) (T : Cfg → Cfg) (ht : GoodV E T) (d : ℝ) (hd : 0 < d)
    (pos : ∀ U, 0 < IW b E U) (same : ∀ U, IW b E (T U) = IW b E U)
    (jump : 50*d ≤ ∫ U, |JumpM (CK b D F) T U| ∂μ) :
    ∃ R : Obs, FixM D R ∧ (∀ U, 1/2 ≤ R U ∧ R U ≤ 3/2) ∧
      (∀ Y : Obs, FixM E Y → (∫ U, Y U*(R U-1) ∂μ) = 0) ∧
      1/2 ≤ (∫ U, Real.sqrt (R U) ∂μ) ∧
      6*d ≤ (∫ U, F U*(R U-1) ∂μ) ∧
      4*d ≤ (∫ U, |F U-CK b E F U| ∂μ) := by
  apply p4Q2PZ37BKU_exterior b μ hi D E sub F T ht d hd
  have ratio (U : Cfg) : RatioX b E T U = 1 := by
    change IW b E (T U) / IW b E U = 1
    rw [same,div_self (pos U).ne']
  simp only [ratio,min_self,mul_one]
  exact jump

theorem p4Q2PZ37BKW_barrier (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (E : Finset IE) (M : Obs) (T : Cfg → Cfg) (mp : MeasurePreserving T μ μ)
    (off : ∀ U, OffK E (T U) U) (r : ℝ)
    (jump : r ≤ ∫ U, |JumpM M T U| ∂μ) :
    r/2 ≤ ∫ U, |M U-CK b E M U| ∂μ := by
  linarith only [jump.trans (p4Q2PZ37BKV_move b μ E M T mp off)]

theorem p4Q2PZ37BKW_localSpeed (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (N : ℕ) (X : ℕ → Obs) (V : Obs)
    (shape : (∑ i ∈ Finset.range N, X i) = (N:ℝ) • V) (L C : ℝ)
    (row : ∀ i < N, (∑ j ∈ Finset.range N, ⟪I2[μ] (X i),I2[μ] (X j)⟫_ℝ) ≤ L*C^2) :
    (N:ℝ)^2 * (∫ U, |V U| ∂μ)^2 ≤ (N:ℝ)*(L*C^2) := by
  have h := Finset.sum_le_sum (s := Finset.range N) (fun i hi => row i (Finset.mem_range.mp hi))
  let Z := ∑ i ∈ Finset.range N, I2[μ] (X i)
  have e : Z = (N:ℝ) • I2[μ] V := by
    unfold Z
    rw [← map_sum,shape,map_smul]
  have g : ⟪Z,Z⟫_ℝ ≤ (N:ℝ)*(L*C^2) := by
    rw [Finset.sum_comm] at h
    simpa only [Z,sum_inner,inner_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] using h
  rw [real_inner_self_eq_norm_sq,e,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg N),mul_pow] at g
  exact (mul_le_mul_of_nonneg_left (p4Q2PZ37BKT_mean μ V) (sq_nonneg (N:ℝ))).trans g

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_commute
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_span
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_flow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_word
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_chord
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_response
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_extract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_gain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_barrier
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKW_localSpeed
