import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonDiagonalV1_PZ37BKS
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

theorem p4Q2PZ37BKT_power {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (x : ι → κ → ℝ) (K : ι → ι → ℝ)
    (gram : ∀ i j, K i j = ∑ a ∈ t, x i a*x j a)
    (n : ℕ) (w : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i*w j*K i j^n := by
  induction n generalizing w with
  | zero =>
    simpa only [pow_zero,mul_one,← Finset.mul_sum,← Finset.sum_mul,← pow_two] using
      (show 0 ≤ (∑ i ∈ s, w i)*(∑ i ∈ s, w i) from mul_self_nonneg _)
  | succ n ih =>
    have h := Finset.sum_nonneg (s := t) (fun a _ => ih (fun i => w i*x i a))
    rw [Finset.sum_comm] at h
    refine h.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ,← mul_assoc (w i*w j),gram i j]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun a _ => by ring)

theorem p4Q2PZ37BKT_cut {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (u : ι → κ → G) (b : ℝ) (hb : 0 ≤ b) (w : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i*w j*Real.exp (b*∑ a ∈ t, chi ((u i a)⁻¹*u j a)) := by
  let K := fun i j => b*∑ a ∈ t, chi ((u i a)⁻¹*u j a)
  let x := fun i (a : κ × Fin 4) => Real.sqrt b*CoordZ (u i a.1) a.2
  have gram (i j : ι) : K i j = ∑ a ∈ t ×ˢ Finset.univ, x i a*x j a := by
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
  have pos (n : ℕ) : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i*w j*(K i j^n/(n.factorial:ℝ)) := by
    simp_rw [← mul_div_assoc,← Finset.sum_div]
    exact div_nonneg (p4Q2PZ37BKT_power s _ x K gram n w) (Nat.cast_nonneg _)
  have hs (i j : ι) : HasSum (fun n : ℕ => K i j^n/(n.factorial:ℝ)) (Real.exp (K i j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (K i j)
  have lim : Tendsto (fun N : ℕ => ∑ i ∈ s, ∑ j ∈ s,
      w i*w j*(∑ n ∈ Finset.range N, K i j^n/(n.factorial:ℝ))) atTop
      (𝓝 (∑ i ∈ s, ∑ j ∈ s, w i*w j*Real.exp (K i j))) := by
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro j _
    exact tendsto_const_nhds.mul (hs i j).tendsto_sum_nat
  refine ge_of_tendsto lim (Eventually.of_forall (fun N => ?_))
  have h := Finset.sum_nonneg (s := Finset.range N) (fun n _ => pos n)
  rw [Finset.sum_comm] at h
  refine h.trans_eq (Finset.sum_congr rfl (fun i _ => ?_))
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => (Finset.mul_sum _ _ _).symm)

theorem p4Q2PZ37BKT_transfer (p q r : ℕ → ℝ) (P Q R : ℝ)
    (mirror : ∀ᶠ n in atTop, 0 ≤ q n+r n-2*p n)
    (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q))
    (hr : Tendsto r atTop (𝓝 R)) : 2*P ≤ Q+R := by
  exact sub_nonneg.mp (ge_of_tendsto ((hq.add hr).sub (tendsto_const_nhds.mul hp)) mirror)

theorem p4Q2PZ37BKT_partition {H : Type} [AddCommMonoid H] (X : ℕ → H)
    (m : ℕ) (hm : 0 < m) (N : ℕ) :
    ∃ f : ℕ → ℕ, (∑ r ∈ Finset.range m, f r) = N ∧
      ∀ t : ℕ, (∑ i ∈ Finset.range N, X (t+i)) =
        ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range (f r), X (t+r+m*j) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < m
    · refine ⟨fun r => if r < N then 1 else 0,?_,?_⟩
      · rw [← Finset.sum_subset (Finset.range_mono h.le)
          (show ∀ i ∈ Finset.range m, i ∉ Finset.range N → (if i < N then 1 else 0 : ℕ) = 0
            from fun i _ a => if_neg (fun u => a (Finset.mem_range.mpr u)))]
        calc
          _ = ∑ _i ∈ Finset.range N, (1:ℕ) :=
            Finset.sum_congr rfl (fun i a => if_pos (Finset.mem_range.mp a))
          _ = N := by simp
      · intro t
        refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono h.le) ?_)
        · apply Finset.sum_congr rfl
          intro i a
          simp [Finset.mem_range.mp a]
        · intro i _ a
          simp [show ¬ i < N from fun u => a (Finset.mem_range.mpr u)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    obtain ⟨f,hf,eq⟩ := ih k (by omega)
    refine ⟨fun r => f r+1,by simp [Finset.sum_add_distrib,hf,add_comm],?_⟩
    intro t
    have shift : (∑ i ∈ Finset.range k, X (t+(m+i))) = ∑ i ∈ Finset.range k, X (t+m+i) := by
      simp only [add_assoc]
    rw [Finset.sum_range_add,shift,eq,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_range_succ',Nat.mul_zero,add_zero,add_comm (X (t+r))]
    exact congrArg (fun z => z+X (t+r)) (Finset.sum_congr rfl (fun j _ => congrArg X (by ring)))

theorem p4Q2PZ37BKT_stride {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (X : ℕ → H) (D : ℕ → ℝ) (base : D 0 ≤ 2) (pos : ∀ i, 0 ≤ D i)
    (diag : ∀ i, ‖X i‖^2 ≤ 4) (m : ℕ) (hm : 0 < m)
    (cov : ∀ i j, ⟪X i,X (i+m*(2*(j+1)))⟫_ℝ ≤ D j-D (j+1))
    (N : ℕ) : ‖∑ i ∈ Finset.range N, X i‖^2 ≤ (m:ℝ)*(16*N) := by
  obtain ⟨f,hf,e⟩ := p4Q2PZ37BKT_partition X m hm N
  let Z := fun r => ∑ j ∈ Finset.range (f r), X (r+m*j)
  have h (r : ℕ) : ‖Z r‖^2 ≤ 16*(f r:ℝ) := by
    apply p4Q2PZ37BKS_split (fun j => X (r+m*j)) D base pos (fun i => diag _)
    intro i j
    rw [show r+m*(i+2*(j+1)) = r+m*i+m*(2*(j+1)) by ring]
    exact cov _ _
  have eq : (∑ i ∈ Finset.range N, X i) = ∑ r ∈ Finset.range m, Z r := by
    simpa only [zero_add,Z] using e 0
  rw [eq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have c := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ => (1:ℝ)) (fun i => ‖Z i‖)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at c
  refine c.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have a := Finset.sum_le_sum (s := Finset.range m) (fun r _ => h r)
  rw [← Finset.mul_sum,← Nat.cast_sum,hf] at a
  exact a

theorem p4Q2PZ37BKT_thick (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ)
    (D : Finset IE) (F G₀ : Obs) (off : FixM D G₀)
    (m : ℕ) (hm : 0 < m) (N : ℕ) (X : ℕ → Obs)
    (shape : (∑ i ∈ Finset.range N, X i) = (N:ℝ) • (F-G₀))
    (diag : ∀ i, ‖I2[μ] (X i)‖^2 ≤ 4)
    (C : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (unit : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (axis : ∀ i j, |C i j-C (i+1) j| ≤ c i-c (i+1))
    (symm : ∀ i j, C i j = C j i)
    (mirror : ∀ i n, 2*⟪I2[μ] (X i),I2[μ] (X (i+m*(2*(n+1))))⟫_ℝ ≤
      (C (n+1) (n+1)-2*C (n+2) (n+1)+C (n+2) (n+2)) +
      (C (n+1) (n+1)-2*C (n+1) n+C n n)) :
    (N:ℝ)^2 * ‖I2[μ] (ResidM b D F)‖^2 ≤ (m:ℝ)*(16*N) := by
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
  exact (mul_le_mul_of_nonneg_left (p4Q2PZ37BKS_prediction b μ hi D F G₀ off)
    (sq_nonneg (N:ℝ))).trans h

theorem p4Q2PZ37BKT_mean (μ : Measure Cfg) [IsProbabilityMeasure μ] (Z : Obs) :
    (∫ U, |Z U| ∂μ)^2 ≤ ‖I2[μ] Z‖^2 := by
  let d := ∫ U, |Z U| ∂μ
  have i := p4Q2PZ37BHD_int μ (fun U => |Z U|) Z.continuous.abs
  have j := p4Q2PZ37BHD_int μ (fun U => Z U*Z U) (Z.continuous.mul Z.continuous)
  have a : Integrable (fun _ : Cfg => d^2) μ := integrable_const _
  have h : (∫ U, 2*d*|Z U| ∂μ) ≤ ∫ U, Z U*Z U+d^2 ∂μ := by
    refine integral_mono (i.const_mul _) (j.add a) (fun U => ?_)
    change 2*d*|Z U| ≤ Z U*Z U+d^2
    nlinarith [sq_nonneg (|Z U|-d),sq_abs (Z U)]
  rw [integral_const_mul,integral_add j a,integral_const,probReal_univ,one_smul] at h
  rw [← real_inner_self_eq_norm_sq,p4Q2PZ37BJR_inner]
  unfold d at h
  linarith only [h]

theorem p4Q2PZ37BKT_sqrt (μ : Measure Cfg) [IsProbabilityMeasure μ] (Z : Obs)
    (N m : ℕ) (hn : 0 < N)
    (h : (N:ℝ)^2 * ‖I2[μ] Z‖^2 ≤ (m:ℝ)*(16*N)) :
    (∫ U, |Z U| ∂μ) ≤ 4*Real.sqrt ((m:ℝ)/N) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hq : 0 ≤ (m:ℝ)/N := by positivity
  have a := (mul_le_mul_of_nonneg_left (p4Q2PZ37BKT_mean μ Z) (sq_nonneg (N:ℝ))).trans h
  have z : (∫ U, |Z U| ∂μ)^2 ≤ (4*Real.sqrt ((m:ℝ)/N))^2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    rw [mul_pow,Real.sq_sqrt hq]
    exact a.trans_eq (by field_simp; ring)
  exact le_of_sq_le_sq z (by positivity)

theorem p4Q2PZ37BKT_box (L : ℕ) (e : IE) :
    e ∈ BoxT L ↔ ∀ i, -(L:ℤ) ≤ e.1 i ∧ e.1 i ≤ (L:ℤ) := by
  constructor
  · intro h
    obtain ⟨⟨a,k⟩,_,rfl⟩ := Finset.mem_image.mp h
    intro i
    change -(L:ℤ) ≤ ((a i).val:ℤ)-L ∧ ((a i).val:ℤ)-L ≤ L
    have := (a i).isLt
    omega
  · intro h
    let a := fun i : Fin 4 => (⟨(e.1 i+L).toNat,by have := h i; omega⟩ : Fin (2*L+1))
    refine Finset.mem_image.mpr ⟨(a,e.2),Finset.mem_univ _,?_⟩
    refine Prod.ext ?_ rfl
    funext i
    change ((e.1 i+L).toNat:ℤ)-L = e.1 i
    have := h i
    omega

theorem p4Q2PZ37BKT_overlap (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (F : Obs)
    (T : Cfg → Cfg) (ht : GoodV D T) :
    (∫ U, |JumpM F T U| * min 1 (RatioX b D T U) ∂μ) ≤
      2*(∫ U, |F U-CK b D F U| ∂μ) := by
  let Z : Obs := F-CK b D F
  let Y : Obs := ⟨fun U => |Z U|,Z.continuous.abs⟩
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  have i := p4Q2PZ37BHD_int μ (fun U => Y (T U)*RatioX b D T U)
    ((Y.continuous.comp ht.1).mul cr)
  have j := p4Q2PZ37BHD_int μ Y Y.continuous
  have c : Continuous (fun U => |JumpM F T U| * min 1 (RatioX b D T U)) :=
    ((F.continuous.comp ht.1).sub F.continuous).abs.mul (continuous_const.min cr)
  refine le_trans (b := ∫ U, Y (T U)*RatioX b D T U+Y U ∂μ) ?_ ?_
  · refine integral_mono (p4Q2PZ37BHD_int μ _ c) (i.add j) (fun U => ?_)
    have e : JumpM F T U = Z (T U)-Z U := by
      change F (T U)-F U = (F (T U)-CK b D F (T U))-(F U-CK b D F U)
      rw [p4Q2PZ37BKM_fix b D F (T U) U (p4Q2PZ37BHE_out D T ht U)]
      ring
    change |JumpM F T U| * min 1 (RatioX b D T U) ≤ |Z (T U)| *RatioX b D T U+|Z U|
    rw [e]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (le_min zero_le_one (pr U).le)).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)).trans_eq (mul_one _))
  · change _ ≤ 2*(∫ U, Y U ∂μ)
    rw [integral_add i j,p4Q2PZ37BGX_change b μ hi D T ht.1 ht.2 Y,two_mul]

theorem p4Q2PZ37BKT_separate (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE) (F : Obs)
    (T : Cfg → Cfg) (ht : GoodV D T) (a d : ℝ)
    (gain : 50*d+a ≤ ∫ U, min 1 |JumpM F T U| ∂μ)
    (loss : (∫ U, 1-min 1 (RatioX b D T U) ∂μ) ≤ a) :
    25*d ≤ ∫ U, |F U-CK b D F U| ∂μ := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio b D T ht.1
  have c := ((F.continuous.comp ht.1).sub F.continuous).abs
  have i := p4Q2PZ37BHD_int μ (fun U => min 1 |JumpM F T U|) (continuous_const.min c)
  have j := p4Q2PZ37BHD_int μ (fun U => 1-min 1 (RatioX b D T U)) (continuous_const.sub (continuous_const.min cr))
  have k := p4Q2PZ37BHD_int μ (fun U => |JumpM F T U| *min 1 (RatioX b D T U))
    (c.mul (continuous_const.min cr))
  have h : (∫ U, min 1 |JumpM F T U|-(1-min 1 (RatioX b D T U)) ∂μ) ≤
      ∫ U, |JumpM F T U| *min 1 (RatioX b D T U) ∂μ := by
    refine integral_mono (i.sub j) k (fun U => ?_)
    let x := |JumpM F T U|
    let y := min 1 (RatioX b D T U)
    change min 1 x-(1-y) ≤ x*y
    have lo : 0 ≤ y := le_min zero_le_one (pr U).le
    have up : y ≤ 1 := min_le_left _ _
    nlinarith only [mul_le_mul_of_nonneg_right (min_le_right 1 x) lo,
      mul_nonneg (sub_nonneg.mpr (min_le_left 1 x)) (sub_nonneg.mpr up)]
  rw [integral_sub i j] at h
  linarith only [gain,loss,h,p4Q2PZ37BKT_overlap b μ hi D F T ht]

theorem p4Q2PZ37BKT_collective (b : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (L : ℕ) (F : Obs)
    (q : Cfg → IE → G) (cq : ∀ e, Continuous (fun U => q U e))
    (dep : ∀ U V : Cfg, OffK (BoxT L) U V → q U = q V)
    (a d : ℝ) (hd : 0 < d)
    (gain : 50*d+a ≤ ∫ U, min 1 |JumpM F (RflJ (BoxT L) q) U| ∂μ)
    (loss : (∫ U, 1-min 1 (RatioX b (BoxT L) (RflJ (BoxT L) q) U) ∂μ) ≤ a) :
    ∃ R : Obs, (∀ U, 1/2 ≤ R U ∧ R U ≤ 3/2) ∧
      (∀ Y : Obs, FixM (BoxT L) Y → (∫ U, Y U*(R U-1) ∂μ) = 0) ∧
      1/2 ≤ (∫ U, Real.sqrt (R U) ∂μ) ∧
      6*d ≤ ∫ U, F U*(R U-1) ∂μ := by
  have h := p4Q2PZ37BKT_separate b μ hi (BoxT L) F _ (p4Q2PZ37BKJ_block _ q cq dep).1 a d gain loss
  obtain ⟨_,R,_,_,bounds,pres,aff,g⟩ := p4Q2PZ37BKR_collective b μ hi (BoxT L) F
    (1/2) d (by norm_num) (by norm_num) hd
  exact ⟨R,fun U => ⟨by linarith [(bounds U).1],by linarith [(bounds U).2]⟩,
    pres,by linarith only [aff],by linarith only [h,g]⟩

theorem p4Q2PZ37BKT_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (A : H →L[ℝ] H) (hnorm : ‖A‖ ≤ 1) (y : H) (unit : ‖y‖ = 1)
    (N : ℕ) (hn : 0 < N) (m σ : ℝ) (F : Obs) (f : ℕ → Obs)
    (shape : ∀ U, F U = NormH N m σ U)
    (one : ∀ i U, f i U = (WilsonX (LoopG i) U-m)/σ)
    (gram : ∀ i j, i ≤ j → ⟪I2[μ] (f i),I2[μ] (f j)⟫_ℝ = ‖(A^(j-i)) y‖^2)
    (b : ℝ) (hi : ∀ C : Finset IE, SK b C ∘ₘ μ = μ) (D : Finset IE)
    (zero : (∫ U, F U ∂μ) = 0) (d : ℝ) (hd : 0 < d)
    (T : Cfg → Cfg) (ht : GoodV D T) (r : ℝ)
    (gain : 50*d+r ≤ ∫ U, min 1 |JumpM F T U| ∂μ)
    (loss : (∫ U, 1-min 1 (RatioX b D T U) ∂μ) ≤ r)
    (k : ℕ) (hk : 2*k ≤ N) (v : ℝ) (hv : 0 < v) (cap : v ≤ 16*d^2)
    (short : ((2*k:ℕ):ℝ) ≤ v*N/4)
    (W err : ℝ) (tail : ‖(A^(2*k)) y‖^2 ≤ W + err) (small : err ≤ v/8)
    (a c δ : ℝ) (ha : 0 < a) (hc : 0 < c) (hd' : 0 < δ) (span : δ ≤ 4*a*k)
    (V : Submodule ℝ H) (dense : Dense (V : Set H)) (tiny : c*a ≤ 1)
    (localGap : ∀ x ∈ V, ‖x‖ = 1 → c*a ≤ 1-‖(A^2) x‖^2) :
    v/2*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) y‖^2 ∧
    v/8 ≤ W ∧ 0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧
      -Real.log ‖A^2‖/(2*a) ≤ Real.log (1/(v/4))/δ := by
  exact p4Q2PZ37BKS_joint μ A hnorm y unit N hn m σ F f shape one gram b hi D zero d hd
    (p4Q2PZ37BKT_separate b μ hi D F T ht r d gain loss)
    k hk v hv cap short W err tail small a c δ ha hc hd' span V dense tiny localGap

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_partition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_stride
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_thick
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_sqrt
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_overlap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_separate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_collective
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKT_joint
