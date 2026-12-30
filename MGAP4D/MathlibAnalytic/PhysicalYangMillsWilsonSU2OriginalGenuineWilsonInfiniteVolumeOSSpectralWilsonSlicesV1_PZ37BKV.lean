import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonTiltedV1_PZ37BKU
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

theorem p4Q2PZ37BKV_eight (p : IP) (k l : Fin 4)
    (eq : TintV (IR p k) = TintV (IR p l)) : k = l := by
  let a := p.2.1.1
  let b := p.2.1.2
  let h := ∑ j : Fin 4, p.1 j
  have ne : a ≠ b := ne_of_lt p.2.2
  have inc (i : Fin 4) : (∑ j : Fin 4, (p.1+Un i) j) = h+1 := by
    change (∑ j : Fin 4, (p.1 j+(if j = i then (1:ℤ) else 0))) = h+1
    rw [Finset.sum_add_distrib]
    simp [h]
  let col := fun j => TintV (IR p j)
  change col k = col l at eq
  have e0 : col 0 = (a,h%2) := rfl
  have e3 : col 3 = (b,h%2) := rfl
  have e1 : col 1 = (b,(h+1)%2) := congrArg (fun x : ℤ => (b,x%2)) (inc a)
  have e2 : col 2 = (a,(h+1)%2) := congrArg (fun x : ℤ => (a,x%2)) (inc b)
  have par : h%2 ≠ (h+1)%2 := by omega
  fin_cases k <;> fin_cases l <;>
    simp [e0,e1,e2,e3,ne,Ne.symm ne,par,Ne.symm par] at eq ⊢

theorem p4Q2PZ37BKV_color (D : Finset IE) (c : Fin 4 × ℤ)
    (mono : ∀ e ∈ D, TintV e = c) : FlatV D := by
  intro p k l a b
  rw [p4Q2PZ37BKV_eight p k l ((mono _ a).trans (mono _ b).symm)]

theorem p4Q2PZ37BKV_even (D : Finset IE)
    (par : ∀ e ∈ D, e.1 3 % 2 = 0) : FlatV D := by
  intro p k l a b
  have h := p4Q2PZ37BKJ_height p k
  have g := p4Q2PZ37BKJ_height p l
  have i := par _ a
  have j := par _ b
  omega

theorem p4Q2PZ37BKV_row (D : Finset IE) (flat : FlatV D) (i : ℕ) :
    RowV D i ⊆ D ∧ ClosedK D (RowV D i) := by
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro p hp k hk
  obtain ⟨e,he,l,h⟩ := (p4Q2PZ37AYE_incident_mem _ _).mp hp
  have el : IR p l ∈ RowV D i := by rw [h]; exact he
  exact Finset.mem_filter.mpr ⟨hk,(flat p k l hk (Finset.mem_filter.mp el).1).trans
    (Finset.mem_filter.mp el).2⟩

theorem p4Q2PZ37BKV_disjoint (D : Finset IE) (i j : ℕ) (ne : i ≠ j) :
    Disjoint (RowV D i) (RowV D j) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  have a : e.1 3 = 2*(i:ℤ) := (Finset.mem_filter.mp he).2
  have b : e.1 3 = 2*(j:ℤ) := (Finset.mem_filter.mp hf).2
  omega

theorem p4Q2PZ37BKV_local (D : Finset IE) (i : ℕ) (X : Obs) (m σ : ℝ)
    (val : ∀ U, X U = (WilsonX (LoopG i) U-m)/σ) : OwnK D (RowV D i) X := by
  intro U V off onRow
  apply p4Q2PZ37BKJ_local i X m σ val
  intro k
  by_cases a : IR (PJ i) k ∈ D
  · apply onRow
    refine Finset.mem_filter.mpr ⟨a,?_⟩
    have h : (IR (PJ i) k).1 3 = ((2*i : ℕ):ℤ) := by fin_cases k <;> rfl
    exact h.trans (by simp)
  exact off _ a

theorem p4Q2PZ37BKV_orth (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (flat : FlatV D)
    (X : ℕ → Obs) (m σ : ℝ) (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (i j : ℕ) (ne : i ≠ j) :
    ⟪I2[μ] (ResidM b (RowV D i) (X i)),I2[μ] (ResidM b (RowV D j) (X j))⟫_ℝ = 0 := by
  apply p4Q2PZ37BKK_orth b μ hi (RowV D j) (X j)
  intro U V off
  have ex : OffK D U V := fun e he => off e (fun h => he ((p4Q2PZ37BKV_row D flat j).1 h))
  have own := p4Q2PZ37BKV_local D i (X i) m σ (val i)
  have hx := own U V ex (fun e he => off e
    (Finset.disjoint_left.mp (p4Q2PZ37BKV_disjoint D i j ne) he))
  exact congrArg₂ (fun a c : ℝ => a-c) hx
    (p4Q2PZ37BKK_frozen b D _ (p4Q2PZ37BKV_row D flat i).2 _ own U V ex)

theorem p4Q2PZ37BKV_slice (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (flat : FlatV D)
    (N : ℕ) (X : ℕ → Obs) (m σ : ℝ)
    (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖ ≤ 1) (F : Obs)
    (shape : (∑ i ∈ Finset.range N, X i) = (N:ℝ) • F) :
    (N:ℝ)^2 * ‖I2[μ] (ResidM b D F)‖^2 ≤ N := by
  let P := fun i => CK b (RowV D i) (X i)
  have own (i : ℕ) := p4Q2PZ37BKV_local D i (X i) m σ (val i)
  have h := p4Q2PZ37BKK_components b μ hi D (Finset.range N) (RowV D) X (fun _ => 1)
    (fun i _ => (p4Q2PZ37BKV_row D flat i).1) (fun i _ => (p4Q2PZ37BKV_row D flat i).2)
    (fun i _ j _ ne => p4Q2PZ37BKV_disjoint D i j ne)
    (fun i _ => own i) (fun i a => unit i (Finset.mem_range.mp a))
  let Y := ∑ i ∈ Finset.range N, P i
  have fix : FixM D Y := by
    intro U V off
    simp only [Y,ContinuousMap.sum_apply]
    exact Finset.sum_congr rfl (fun i _ =>
      p4Q2PZ37BKK_frozen b D _ (p4Q2PZ37BKV_row D flat i).2 _ (own i) U V off)
  have orth := p4Q2PZ37BKK_orth b μ hi D F ((N:ℝ) • CK b D F-Y) (by
    intro U V off
    simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,fix U V off,
      p4Q2PZ37BKM_fix b D F U V off])
  have a : ‖I2[μ] ((N:ℝ) • F-Y)‖^2 ≤ N := by
    simpa only [Finset.sum_sub_distrib,shape,Y,P,one_pow,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,mul_one] using h
  let Q := (N:ℝ) • CK b D F-Y
  change ⟪I2[μ] Q,I2[μ] (F-CK b D F)⟫_ℝ = 0 at orth
  rw [show (N:ℝ) • F-Y = Q+(N:ℝ) • (F-CK b D F) by unfold Q; rw [smul_sub]; abel,
    map_add,map_smul,norm_add_sq_real,inner_smul_right,orth,mul_zero,mul_zero,
    add_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N),mul_pow] at a
  exact (le_add_of_nonneg_left (sq_nonneg ‖I2[μ] Q‖)).trans a

theorem p4Q2PZ37BKV_pair (D : Finset IE) (sub : ∀ e ∈ D, ∃ i : ℕ, ∃ k : Fin 4, IR (PJ i) k = e) :
    FlatV D := by
  apply p4Q2PZ37BKV_even
  intro e he
  obtain ⟨i,k,rfl⟩ := sub e he
  have h : (IR (PJ i) k).1 3 = ((2*i : ℕ):ℤ) := by fin_cases k <;> rfl
  rw [h]
  omega

theorem p4Q2PZ37BKV_rate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (flat : FlatV D)
    (N : ℕ) (hn : 0 < N) (X : ℕ → Obs) (m σ : ℝ)
    (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖ ≤ 1) (F : Obs)
    (shape : (∑ i ∈ Finset.range N, X i) = (N:ℝ) • F) :
    Real.sqrt N*(∫ U, |F U-CK b D F U| ∂μ) ≤ 1 := by
  have h := p4Q2PZ37BKV_slice b μ hi D flat N X m σ val unit F shape
  have i := p4Q2PZ37BKT_mean μ (ResidM b D F)
  change (∫ U, |F U-CK b D F U| ∂μ)^2 ≤ _ at i
  have a := (mul_le_mul_of_nonneg_left i (sq_nonneg (N:ℝ))).trans h
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg N),one_pow]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N by exact_mod_cast hn)
  rw [← mul_assoc,← pow_two,mul_one]
  exact a

theorem p4Q2PZ37BKV_move (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Finset IE) (F : Obs) (T : Cfg → Cfg) (mp : MeasurePreserving T μ μ)
    (off : ∀ U, OffK D (T U) U) :
    (∫ U, |F (T U)-F U| ∂μ) ≤ 2*(∫ U, |F U-CK b D F U| ∂μ) := by
  let Z : Obs := F-CK b D F
  let Y : Obs := ⟨fun U => |Z U|,Z.continuous.abs⟩
  have iy := p4Q2PZ37BHD_int μ Y Y.continuous
  have it : Integrable (fun U => Y (T U)) μ := mp.integrable_comp_of_integrable iy
  have e : (∫ U, Y (T U) ∂μ) = ∫ U, Y U ∂μ := by
    have a := integral_map_of_stronglyMeasurable (μ := μ) mp.measurable Y.continuous.stronglyMeasurable
    rw [mp.map_eq] at a
    exact a.symm
  have h := p4Q2PZ37BHD_int μ F F.continuous
  have j : Integrable (fun U => |F (T U)-F U|) μ :=
    ((mp.integrable_comp_of_integrable h).sub h).abs
  refine le_trans (b := ∫ U, Y (T U)+Y U ∂μ) (integral_mono j (it.add iy) ?_) ?_
  · intro U
    change |F (T U)-F U| ≤ |F (T U)-CK b D F (T U)|+|F U-CK b D F U|
    rw [p4Q2PZ37BKM_fix b D F _ _ (off U)]
    exact p4Q2PZ37BKR_pair _ _ _
  · change _ ≤ 2*(∫ U, Y U ∂μ)
    rw [integral_add it iy,e,two_mul]

theorem p4Q2PZ37BKV_sweep (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (N : ℕ) (hn : 0 < N)
    (X : ℕ → Obs) (m σ : ℝ) (val : ∀ i U, X i U = (WilsonX (LoopG i) U-m)/σ)
    (unit : ∀ i < N, ‖I2[μ] (X i)‖ ≤ 1) (F : Obs)
    (shape : (∑ i ∈ Finset.range N, X i) = (N:ℝ) • F)
    (D : ℕ → Finset IE) (flat : ∀ i, FlatV (D i))
    (T : ℕ → Cfg → Cfg) (mp : ∀ i, MeasurePreserving (T i) μ μ)
    (off : ∀ i U, OffK (D i) (T i U) U)
    (V : ℕ → Cfg → Cfg) (init : ∀ U, V 0 U = U)
    (step : ∀ i U, V (i+1) U = T i (V i U)) (k : ℕ) :
    MeasurePreserving (V k) μ μ ∧
    Real.sqrt N*(∫ U, |F (V k U)-F U| ∂μ) ≤ 2*k := by
  induction k with
  | zero =>
    have e : V 0 = id := funext init
    rw [e]
    exact ⟨MeasurePreserving.id μ,by simp⟩
  | succ k ih =>
    have vk : V (k+1) = T k ∘ V k := funext (step k)
    have mv : MeasurePreserving (V (k+1)) μ μ := by rw [vk]; exact (mp k).comp ih.1
    refine ⟨mv,?_⟩
    have i := p4Q2PZ37BHD_int μ F F.continuous
    have a := ih.1.integrable_comp_of_integrable i
    have c := mv.integrable_comp_of_integrable i
    have j : Integrable (fun U => |F (V (k+1) U)-F (V k U)|) μ := (c.sub a).abs
    have l : Integrable (fun U => |F (V k U)-F U|) μ := (a.sub i).abs
    have h : (∫ U, |F (V (k+1) U)-F U| ∂μ) ≤
        ∫ U, |F (V (k+1) U)-F (V k U)|+|F (V k U)-F U| ∂μ := by
      refine integral_mono (c.sub i).abs (j.add l) (fun U => ?_)
      change |F (V (k+1) U)-F U| ≤ |F (V (k+1) U)-F (V k U)|+|F (V k U)-F U|
      rw [abs_sub_comm (F (V k U)) (F U)]
      exact p4Q2PZ37BKR_pair _ _ _
    let g := fun U => |F (T k U)-F U|
    have mg : Measurable g := ((F.continuous.measurable.comp (mp k).measurable).sub
      F.continuous.measurable).abs
    have tr := integral_map_of_stronglyMeasurable (μ := μ) ih.1.measurable mg.stronglyMeasurable
    rw [ih.1.map_eq] at tr
    rw [integral_add j l,vk] at h
    change _ ≤ (∫ U, g (V k U) ∂μ)+_ at h
    rw [← tr] at h
    have q := p4Q2PZ37BKV_move b μ (D k) F (T k) (mp k) (off k)
    have r := p4Q2PZ37BKV_rate b μ hi _ (flat k) N hn X m σ val unit F shape
    have u := mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg (N:ℝ))
    rw [vk]
    refine (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (N:ℝ))).trans ?_
    unfold g
    push_cast
    linarith only [ih.2,r,u]

theorem p4Q2PZ37BKV_layers (m : ℕ) :
    ∃ v s : (Bool × Fin m) ≃ Fin (2*m),
      (∀ i, (v (false,i)).val = i.val ∧ (v (true,i)).val =
        if i.val = 0 then m else 2*m-i.val) ∧
      (∀ i, (s (false,i)).val = i.val ∧ (s (true,i)).val = 2*m-1-i.val) := by
  let v := fun x : Bool × Fin m => (⟨if x.1 then
    (if x.2.val = 0 then m else 2*m-x.2.val) else x.2.val,by
      have h := x.2.isLt
      split_ifs <;> omega⟩ : Fin (2*m))
  let s := fun x : Bool × Fin m => (⟨if x.1 then 2*m-1-x.2.val else x.2.val,by
    have h := x.2.isLt
    split <;> omega⟩ : Fin (2*m))
  have card : Fintype.card (Bool × Fin m) = Fintype.card (Fin (2*m)) := by simp
  have iv : Function.Injective v := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    have h := congrArg Fin.val e
    cases a <;> cases b <;> by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
      simp [v,hi,hj] at h ⊢ <;> omega
  have injS : Function.Injective s := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    have h := congrArg Fin.val e
    cases a <;> cases b <;> simp [s] at h ⊢ <;> omega
  exact ⟨Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr ⟨iv,card⟩),
    Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card s).mpr ⟨injS,card⟩),
    fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩⟩

theorem p4Q2PZ37BKV_index {κ : Type} (m : ℕ) (v s : (Bool × Fin m) ≃ Fin (2*m))
    (π : Bool × Fin m → Equiv.Perm κ) :
    ∃ e : (Bool × (Bool × Fin m) × κ) ≃ (Bool × Fin (2*m) × κ),
      ∀ a i z, e (a,i,z) = (a,(if a then s else v) i,π i z) := by
  let f := fun t : Bool => if t then s else v
  let e : (Bool × (Bool × Fin m) × κ) ≃ (Bool × Fin (2*m) × κ) :=
    ⟨fun x => (x.1,f x.1 x.2.1,π x.2.1 x.2.2),
      fun y => (y.1,(f y.1).symm y.2.1,(π ((f y.1).symm y.2.1)).symm y.2.2),
      by rintro ⟨a,i,z⟩; simp,
      by rintro ⟨a,i,z⟩; simp⟩
  exact ⟨Equiv.ofBijective e e.bijective,fun _ _ _ => rfl⟩

theorem p4Q2PZ37BKV_action {κ : Type} [Fintype κ] (m : ℕ)
    (e : (Bool × (Bool × Fin m) × κ) ≃ (Bool × Fin (2*m) × κ))
    (A : Bool × Fin (2*m) × κ → ℝ) :
    (∑ x, A x) = ∑ a : Bool, ∑ i : Bool × Fin m, ∑ z : κ, A (e (a,i,z)) := by
  rw [← Equiv.sum_comp e A,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun a _ => Fintype.sum_prod_type _)

theorem p4Q2PZ37BKV_glue (p q r s : G) :
    chi ((p*q⁻¹)⁻¹*(r*s⁻¹)) = chi (p⁻¹*r*s⁻¹*q) ∧
    chi ((q⁻¹*p)⁻¹*(s⁻¹*r)) = chi (p⁻¹*q*s⁻¹*r) := by
  constructor
  · rw [show (p*q⁻¹)⁻¹*(r*s⁻¹) = q*(p⁻¹*r*s⁻¹*q)*q⁻¹ by group]
    simpa only [inv_inv] using (p4Q2PZ37BDJ_char 0).2.2.2.1 q⁻¹ (p⁻¹*r*s⁻¹*q)
  · exact congrArg chi (by group)

theorem p4Q2PZ37BKV_state (b : ℝ) (hb : |b| ≤ 1/6912) (axis mirror : Set Obs)
    (finite : ∀ f ∈ axis ∪ mirror, ∃ (S : ℕ → Finset IE) (A : ℕ → Cfg),
      (∀ C : Finset IE, ∀ᶠ n in atTop, C ⊆ S n) ∧
      ∀ᶠ n in atTop, 0 ≤ ∫ U, f U ∂Single b (S n) (A n)) :
    ∃ μ : Measure Cfg, μ.Regular ∧ IsProbabilityMeasure μ ∧
      (∀ D : Finset IE, SK b D ∘ₘ μ = μ) ∧
      (∀ f ∈ axis, 0 ≤ ∫ U, f U ∂μ) ∧ (∀ f ∈ mirror, 0 ≤ ∫ U, f U ∂μ) := by
  obtain ⟨μ,reg,prob,hi,lim⟩ := p4Q2PZ37BBZ_limit b hb
  have h (f : Obs) (hf : f ∈ axis ∪ mirror) : 0 ≤ ∫ U, f U ∂μ := by
    obtain ⟨S,A,cover,pos⟩ := finite f hf
    exact ge_of_tendsto (lim f S A cover) pos
  exact ⟨μ,reg,prob,hi,fun f hf => h f (Or.inl hf),fun f hf => h f (Or.inr hf)⟩

local notation "RailV" => (fun n : ℕ => ((Axis 3 n + Un 2,1) : IE))
local notation "LadderV" => (fun N : ℕ => BeltK N ∪ Finset.image RailV (Finset.range (2*N)))

theorem p4Q2PZ37BKV_connected (N : ℕ) :
    BeltK N ⊆ LadderV N ∧
    (∀ i < N, IR (PJ i) 2 ∈ LadderV N) ∧
    ∀ e ∈ LadderV N, Relation.ReflTransGen (StepK (LadderV N)) (EK 0) e := by
  have sub : BeltK N ⊆ LadderV N := Finset.subset_union_left
  have path (e : IE) (h : e ∈ BeltK N) :
      Relation.ReflTransGen (StepK (LadderV N)) (EK 0) e :=
    ((p4Q2PZ37BKK_belt N).2.2 e h).mono (fun _ _ t => ⟨sub t.1,sub t.2.1,t.2.2⟩)
  refine ⟨sub,fun i hi => Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨2*i,Finset.mem_range.mpr (by omega),rfl⟩),?_⟩
  intro e he
  rcases Finset.mem_union.mp he with h|h
  · exact path e h
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp h
  have a : EK n ∈ BeltK N := Finset.mem_image.mpr ⟨n,hn,rfl⟩
  exact (path _ a).tail ⟨sub a,he,(Axis 3 n,⟨(1,2),by decide⟩),0,2,rfl,rfl⟩

theorem p4Q2PZ37BKV_opposite {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Z : Ω → ℝ) (N : ℕ) (hn : 0 < N)
    (t c : ℝ) (ht : 0 < t)
    (i : Integrable (fun u => |Z u|) ν)
    (j : Integrable (fun u => (Real.sqrt N*Z u)^2) ν)
    (k : Integrable (fun u => (Real.sqrt N*Z u)^4) ν)
    (low : 2*t^3*c+(∫ u, (Real.sqrt N*Z u)^4 ∂ν) ≤
      3*t^2*(∫ u, (Real.sqrt N*Z u)^2 ∂ν))
    (up : (∫ u, (Real.sqrt N*Z u)^2 ∂ν) ≤ 2) :
    c/Real.sqrt N ≤ (∫ u, |Z u| ∂ν) ∧ (∫ u, |Z u| ∂ν) ≤ Real.sqrt 2/Real.sqrt N := by
  let a := Real.sqrt N
  have ha : 0 < a := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have ii : Integrable (fun u => |a*Z u|) ν := by
    simp_rw [abs_mul,abs_of_pos ha]
    exact i.const_mul _
  have eq : (∫ u, |a*Z u| ∂ν) = (∫ u, |Z u| ∂ν)*a := by
    simp_rw [abs_mul,abs_of_pos ha,integral_const_mul]
    exact mul_comm _ _
  have l : (∫ u, 3*t^2*(a*Z u)^2-(a*Z u)^4 ∂ν) ≤ ∫ u, 2*t^3*|a*Z u| ∂ν :=
    integral_mono ((j.const_mul _).sub k) (ii.const_mul _) (fun u => p4Q2PZ37BKS_fourth _ _ ht.le)
  rw [integral_sub (j.const_mul _) k,integral_const_mul,integral_const_mul,eq] at l
  constructor
  · apply (div_le_iff₀ ha).mpr
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*t^3)
    unfold a at l
    linarith only [l,low]
  · apply (le_div_iff₀ ha).mpr
    rw [← eq]
    let r := Real.sqrt 2
    have hr : 0 < r := by unfold r; positivity
    have rr : r^2 = 2 := Real.sq_sqrt (by norm_num)
    have ir : Integrable (fun _ : Ω => r^2) ν := integrable_const _
    have g : (∫ u, 2*r*|a*Z u| ∂ν) ≤ ∫ u, (a*Z u)^2+r^2 ∂ν := by
      refine integral_mono (ii.const_mul _) (j.add ir) (fun u => ?_)
      change 2*r*|a*Z u| ≤ (a*Z u)^2+r^2
      nlinarith [sq_nonneg (|a*Z u|-r),sq_abs (a*Z u)]
    rw [integral_const_mul,integral_add j ir,integral_const,probReal_univ,one_smul] at g
    change _ ≤ r
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*r)
    change (∫ u, (a*Z u)^2 ∂ν) ≤ 2 at up
    linarith only [rr,g,up]

theorem p4Q2PZ37BKV_cost (x A B : ℝ) (hx : 0 ≤ x) (hb : 0 < B) :
    min 1 x ≤ Real.exp B*(x*min 1 (Real.exp (-A)))+(A+Real.exp (-A))/B := by
  have h : 0 ≤ A+Real.exp (-A) := by linarith [Real.add_one_le_exp (-A)]
  have q := Real.exp_pos (-A)
  by_cases m : A ≤ B
  · have p : 1 ≤ Real.exp B*min 1 (Real.exp (-A)) := by
      rw [mul_min_of_nonneg _ _ (Real.exp_pos B).le,mul_one,← Real.exp_add]
      exact le_min (Real.one_le_exp_iff.mpr hb.le) (Real.one_le_exp_iff.mpr (by linarith))
    refine (min_le_right _ _).trans (le_add_of_le_of_nonneg ?_ (div_nonneg h hb.le))
    calc
      x = x*1 := (mul_one _).symm
      _ ≤ x*(Real.exp B*min 1 (Real.exp (-A))) := mul_le_mul_of_nonneg_left p hx
      _ = _ := by ring
  · refine (min_le_left _ _).trans (le_add_of_nonneg_of_le ?_ ?_)
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hx (le_min zero_le_one q.le))
    exact (le_div_iff₀ hb).mpr (by linarith)

theorem p4Q2PZ37BKV_J (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D E : Finset IE) (F : Obs)
    (T : Cfg → Cfg) (ht : GoodV E T) (A : Obs)
    (ratio : ∀ U, RatioX b E T U = Real.exp (-A U))
    (B C d : ℝ) (hb : 0 < B) (avg : (∫ U, A U ∂μ) ≤ C)
    (jump : Real.exp B*(50*d)+(C+1)/B ≤ ∫ U, min 1 |JumpM (CK b D F) T U| ∂μ) :
    50*d ≤ ∫ U, |JumpM (CK b D F) T U| * min 1 (RatioX b E T U) ∂μ := by
  let M := CK b D F
  let x := fun U => |JumpM M T U|
  have cx : Continuous x := ((M.continuous.comp ht.1).sub M.continuous).abs
  have cr := (p4Q2PZ37BGX_ratio b E T ht.1).1
  have i := p4Q2PZ37BHD_int μ (fun U => min 1 (x U)) (continuous_const.min cx)
  have j := p4Q2PZ37BHD_int μ (fun U => x U*min 1 (RatioX b E T U))
    (cx.mul (continuous_const.min cr))
  have k := p4Q2PZ37BHD_int μ A A.continuous
  have r := p4Q2PZ37BHD_int μ _ cr
  have h : (∫ U, min 1 (x U) ∂μ) ≤ ∫ U, Real.exp B*(x U*min 1 (RatioX b E T U))+
      (A U+RatioX b E T U)/B ∂μ := by
    refine integral_mono i ((j.const_mul _).add ((k.add r).div_const _)) (fun U => ?_)
    change min 1 (x U) ≤ Real.exp B*(x U*min 1 (RatioX b E T U))+(A U+RatioX b E T U)/B
    rw [ratio]
    exact p4Q2PZ37BKV_cost _ _ _ (abs_nonneg _) hb
  have ir : Integrable (fun U => (A U+RatioX b E T U)/B) μ := (k.add r).div_const B
  rw [integral_add (j.const_mul (Real.exp B)) ir,integral_const_mul,
    integral_div,integral_add k r,p4Q2PZ37BHD_first b μ hi E T ht] at h
  have t := div_le_div_of_nonneg_right (add_le_add avg (le_refl (1:ℝ))) hb.le
  apply le_of_mul_le_mul_left _ (Real.exp_pos B)
  have z := jump.trans h
  exact le_of_add_le_add_right (z.trans (add_le_add le_rfl t))

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_eight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_color
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_row
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_disjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_orth
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_slice
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_rate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_move
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_sweep
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_layers
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_index
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_action
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_glue
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_state
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_connected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_opposite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKV_J
