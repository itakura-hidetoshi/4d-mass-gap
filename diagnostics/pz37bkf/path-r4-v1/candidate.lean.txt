import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralWilsonLocalPredictionV1_PZ37BKE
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

theorem p4Q2PZ37BKF_prism (x y u v a b c d p q r s : G) :
    (chi (x*y*u⁻¹*v⁻¹) - chi (a*b*c⁻¹*d⁻¹))^2 ≤
    8*((1-chi (p*a*q⁻¹*x⁻¹))+(1-chi (q*b*r⁻¹*y⁻¹))+
       (1-chi (s*c*r⁻¹*u⁻¹))+(1-chi (p*d*s⁻¹*v⁻¹))) := by
  have e := p4Q2PZ37BKE_square x y u⁻¹ v⁻¹ (p*a*q⁻¹) (q*b*r⁻¹)
    (s*c*r⁻¹)⁻¹ (p*d*s⁻¹)⁻¹
  have top : p*a*q⁻¹*(q*b*r⁻¹)*(s*c*r⁻¹)⁻¹*(p*d*s⁻¹)⁻¹ =
      p*(a*b*c⁻¹*d⁻¹)*p⁻¹ := by group
  have back (g h : G) : chi ((g⁻¹)⁻¹*h⁻¹) = chi (h*g⁻¹) := by
    rw [← p4Q2PZ37BGH_inv ((g⁻¹)⁻¹*h⁻¹),mul_inv_rev,inv_inv,inv_inv]
  rw [top,(p4Q2PZ37BCO_character _ p).2,p4Q2PZ37BJY_cyc x⁻¹ (p*a*q⁻¹),
    p4Q2PZ37BJY_cyc y⁻¹ (q*b*r⁻¹),back u,back v] at e
  exact e

theorem p4Q2PZ37BKF_slab (U : Cfg) (z : Site) :
    (EnF U (BaseF z) - EnF U (BaseF (z+Un 0)))^2 ≤
      8*(EnF U (SideF z)+EnF U (WallF (z+Un 1))+
        EnF U (SideF (z+Un 2))+EnF U (WallF z)) := by
  have e := p4Q2PZ37BKF_prism (U (z,1)) (U (z+Un 1,2)) (U (z+Un 2,1)) (U (z,2))
    (U (z+Un 0,1)) (U (z+Un 0+Un 1,2)) (U (z+Un 0+Un 2,1)) (U (z+Un 0,2))
    (U (z,0)) (U (z+Un 1,0)) (U (z+Un 1+Un 2,0)) (U (z+Un 2,0))
  rw [add_right_comm z (Un 0) (Un 1),add_right_comm z (Un 0) (Un 2)] at e
  have corner : z+Un 2+Un 1 = z+Un 1+Un 2 := add_right_comm _ _ _
  have wall : IH U (SideF (z+Un 2)) =
      U (z+Un 2,0) * U (z+Un 2+Un 0,1) * (U (z+Un 1+Un 2,0))⁻¹ * (U (z+Un 2,1))⁻¹ := by
    rw [← corner]
    rfl
  have upper : IH U (BaseF (z+Un 0)) =
      U (z+Un 0,1) * U (z+Un 1+Un 0,2) * (U (z+Un 2+Un 0,1))⁻¹ * (U (z+Un 0,2))⁻¹ := by
    rw [add_right_comm z (Un 1) (Un 0),add_right_comm z (Un 2) (Un 0)]
    rfl
  have alg (a b : ℝ) : (1-a-(1-b))^2 = (a-b)^2 := by ring
  change (1-chi (IH U (BaseF z))-(1-chi (IH U (BaseF (z+Un 0)))))^2 ≤
    8*((1-chi (IH U (SideF z)))+(1-chi (IH U (WallF (z+Un 1))))+
      (1-chi (IH U (SideF (z+Un 2))))+(1-chi (IH U (WallF z))))
  rw [wall,upper,alg]
  exact e

theorem p4Q2PZ37BKF_box (N : ℕ) (a : ℝ) (ha : 0 < a) (span : a*N ≤ 2) :
    (GridR N).card = N^3 ∧ ∀ z ∈ GridR N, z 0 = 0 ∧
      ∀ i : Fin 4, 0 ≤ a*(z i : ℝ) ∧ a*(z i : ℝ) ≤ 4 := by
  refine ⟨(p4Q2PZ37BJR_grid N).1,?_⟩
  intro z hz
  obtain ⟨x,y,w,rfl⟩ := ((p4Q2PZ37BJR_grid N).2 z).mp hz
  refine ⟨rfl,?_⟩
  have h (i : Fin N) : 0 ≤ a*((2*(i:ℤ):ℤ):ℝ) ∧ a*((2*(i:ℤ):ℤ):ℝ) ≤ 4 := by
    have u : (i.val:ℝ) ≤ N := by exact_mod_cast i.isLt.le
    push_cast
    exact ⟨by positivity,by linarith only [span,mul_le_mul_of_nonneg_left u ha.le]⟩
  intro i
  fin_cases i
  · change 0 ≤ a*((0:ℤ):ℝ) ∧ a*((0:ℤ):ℝ) ≤ 4
    norm_num
  · exact h x
  · exact h y
  · exact h w

theorem p4Q2PZ37BKF_observations (N : ℕ) (b m : ℝ) :
    ∃ F P : Obs, ∀ U : Cfg,
      F U = b*((∑ z ∈ GridR N, EnF U (BaseF z))/(N:ℝ)^3-m) ∧
      P U = b*((∑ z ∈ GridR N, EnF U (BaseF (z+Un 0)))/(N:ℝ)^3-m) ∧
      (F U-P U)^2 ≤ b^2/((N:ℝ)^3)^2*((GridR N).card:ℝ)*
        (∑ z ∈ GridR N, 8*(EnF U (SideF z)+EnF U (WallF (z+Un 1))+
          EnF U (SideF (z+Un 2))+EnF U (WallF z))) := by
  let X := fun (w : Site → Site) (U : Cfg) =>
    b*((∑ z ∈ GridR N, EnF U (BaseF (w z)))/(N:ℝ)^3-m)
  have cx (w : Site → Site) : Continuous (X w) := by
    have c : Continuous (fun U : Cfg => ∑ z ∈ GridR N, EnF U (BaseF (w z))) :=
      continuous_finset_sum _ (fun z _ => p4Q2PZ37BHI_cont (BaseF (w z)))
    exact continuous_const.mul ((c.div_const _).sub continuous_const)
  refine ⟨⟨X id,cx id⟩,⟨X (fun z => z+Un 0),cx _⟩,?_⟩
  intro U
  refine ⟨rfl,rfl,?_⟩
  let R := fun z : Site => EnF U (BaseF z) - EnF U (BaseF (z+Un 0))
  have alg : X id U-X (fun z => z+Un 0) U = b/(N:ℝ)^3*(∑ z ∈ GridR N, R z) := by
    have split : (∑ z ∈ GridR N, R z) =
        (∑ z ∈ GridR N, EnF U (BaseF z)) -
        ∑ z ∈ GridR N, EnF U (BaseF (z+Un 0)) := by
      unfold R
      rw [← Finset.sum_sub_distrib]
    rw [split]
    have linear (a c t : ℝ) : b*(a/t-m) - b*(c/t-m) = b/t*(a-c) := by ring
    exact linear (∑ z ∈ GridR N, EnF U (BaseF z))
      (∑ z ∈ GridR N, EnF U (BaseF (z+Un 0))) ((N:ℝ)^3)
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (GridR N) (fun _ => (1:ℝ)) R
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at cs
  have h := cs.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun z (_ : z ∈ GridR N) => p4Q2PZ37BKF_slab U z)) (Nat.cast_nonneg _))
  change (X id U-X (fun z => z+Un 0) U)^2 ≤ _
  rw [alg,mul_pow,div_pow,mul_assoc (b^2 / ((N:ℝ)^3)^2)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem p4Q2PZ37BKF_transport (β : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, SK β S ∘ₘ μ = μ) (D : Finset IE) (T : Cfg → Cfg)
    (ht : GoodV D T) (inv : Function.Involutive T)
    (F h : Cfg → ℝ) (cf : Continuous F) (ih : Integrable h μ)
    (k p : ℝ) (mass : p ≤ ∫ U, h U ∂μ) (pos : ∀ U, 0 ≤ h U)
    (cost : ∀ U, 0 < h U → Real.exp (-k) ≤ RatioX β D T U)
    (hit : ∀ U, h U ≤ F (T U)) :
    Real.exp (-k)*p ≤ ∫ U, F U ∂μ := by
  obtain ⟨cr,pr⟩ := p4Q2PZ37BGX_ratio β D T ht.1
  rw [← p4Q2PZ37BHE_change β μ hi D T ht inv F cf.measurable]
  refine (mul_le_mul_of_nonneg_left mass (Real.exp_pos _).le).trans ?_
  rw [← integral_const_mul]
  apply integral_mono (ih.const_mul _) (((cf.comp ht.1).mul cr).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))
  intro U
  change Real.exp (-k)*h U ≤ F (T U)*RatioX β D T U
  rw [mul_comm (Real.exp _)]
  rcases (pos U).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    exact mul_nonneg (hz.trans_le (hit U)) (pr U).le
  · exact mul_le_mul (hit U) (cost U hp) (Real.exp_pos _).le ((pos U).trans (hit U))

theorem p4Q2PZ37BKF_channels {ι : Type} (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (s : Finset ι) (w cost : ι → ℝ) (L J : ℝ)
    (pos : ∀ i ∈ s, 0 < w i) (prob : ∑ i ∈ s, w i = 1)
    (budget : (∑ i ∈ s, w i*(cost i + Real.log (w i))) ≤ L)
    (g : ι → Cfg → ℝ) (ig : ∀ i ∈ s, Integrable (g i) μ)
    (lower : ∀ i ∈ s, Real.exp (-(cost i)) ≤ ∫ U, g i U ∂μ)
    (F : Cfg → ℝ) (hf : Integrable F μ)
    (cover : ∀ U, (∑ i ∈ s, g i U) ≤ J*F U) :
    Real.exp (-L) ≤ J*(∫ U, F U ∂μ) := by
  refine (p4Q2PZ37BKA_entropy s w cost pos prob L budget).trans
    ((Finset.sum_le_sum lower).trans ?_)
  have it : Integrable (fun U => ∑ i ∈ s, g i U) μ := integrable_finset_sum _ ig
  have e := integral_mono it (hf.const_mul J) cover
  rw [integral_finset_sum s ig,integral_const_mul] at e
  exact e

theorem p4Q2PZ37BKF_events (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (F : Obs) (g h : Cfg → ℝ) (ig : Integrable g μ) (ih : Integrable h μ)
    (u v p : ℝ) (hu : u ≤ v)
    (lo : p ≤ ∫ U, g U ∂μ) (hi : p ≤ ∫ U, h U ∂μ)
    (left : ∀ U, g U ≤ 1 ∧ (0 < g U → F U ≤ u))
    (right : ∀ U, h U ≤ 1 ∧ (0 < h U → v ≤ F U)) (m : ℝ) :
    ((v-u)/2)^2*p ≤ ∫ U, (F U-m)^2 ∂μ := by
  have it : Integrable (fun U => (F U-m)^2) μ :=
    ((F.continuous.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rcases le_total (u+v) (2*m) with e|e
  · refine (mul_le_mul_of_nonneg_left lo (sq_nonneg _)).trans ?_
    rw [← integral_const_mul]
    apply integral_mono (ig.const_mul _) it
    intro U
    by_cases a : 0 < g U
    · have t : (v-u)/2 ≤ m-F U := by linarith only [e,(left U).2 a]
      exact (mul_le_of_le_one_right (sq_nonneg _) (left U).1).trans
        ((pow_le_pow_left₀ (by linarith only [hu]) t 2).trans_eq (by ring))
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt a)).trans (sq_nonneg _)
  · refine (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_
    rw [← integral_const_mul]
    apply integral_mono (ih.const_mul _) it
    intro U
    by_cases a : 0 < h U
    · have t : (v-u)/2 ≤ F U-m := by linarith only [e,(right U).2 a]
      exact (mul_le_of_le_one_right (sq_nonneg _) (right U).1).trans
        (pow_le_pow_left₀ (by linarith only [hu]) t 2)
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt a)).trans (sq_nonneg _)

theorem p4Q2PZ37BKF_increment {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y u v : E) (c b : ℝ)
    (stat : ⟪x,u⟫_ℝ = c) (shift : ⟪y,v⟫_ℝ = c)
    (cross : 2*b ≤ ⟪x,v⟫_ℝ + ⟪y,u⟫_ℝ) :
    ⟪x-y,u-v⟫_ℝ ≤ 2*(c-b) := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  linarith only [stat,shift,cross]

theorem p4Q2PZ37BKF_line {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℕ → E) (C : ℕ → ℝ) (B d : ℝ) (N : ℕ)
    (cap : C 1 ≤ B) (pos : ∀ i, 0 ≤ C i) (diag : ∀ i < N, ‖r i‖^2 ≤ d)
    (step : ∀ j < N, ∀ i < j, ⟪r i,r j⟫_ℝ ≤ 2*(C (j-i)-C (j-i+1))) :
    ‖∑ i ∈ Finset.range N, r i‖^2 ≤ N*(d+4*B) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i hi => diag i (by omega)) (fun j hj => step j (by omega))
    have e : ⟪∑ i ∈ Finset.range n, r i,r n⟫_ℝ ≤ 2*B := by
      rw [sum_inner]
      let f := fun i : ℕ => C (n+1-i)
      calc
        _ ≤ ∑ i ∈ Finset.range n, 2*(f (i+1)-f i) := by
          apply Finset.sum_le_sum
          intro i hi
          have t := Finset.mem_range.mp hi
          unfold f
          rw [show n+1-(i+1) = n-i by omega,show n+1-i = n-i+1 by omega]
          exact step n (by omega) i t
        _ = 2*(f n-f 0) := by rw [← Finset.mul_sum,Finset.sum_range_sub]
        _ ≤ _ := by
          unfold f
          rw [show n+1-n = 1 by omega,Nat.sub_zero]
          linarith only [cap,pos (n+1)]
    rw [Finset.sum_range_succ,norm_add_sq_real,Nat.cast_succ]
    linarith only [diag n (by omega),h,e]

theorem p4Q2PZ37BKF_block {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (v : ι → E) (D : ℝ) (hd : 0 ≤ D)
    (row : ∀ i ∈ s, ‖v i‖^2 ≤ D) :
    ‖∑ i ∈ s, v i‖^2 ≤ (s.card:ℝ)^2*D := by
  have e : ‖∑ i ∈ s, v i‖ ≤ (s.card:ℝ)*Real.sqrt D := by
    apply (norm_sum_le s v).trans
    calc
      _ ≤ ∑ _i ∈ s, Real.sqrt D := Finset.sum_le_sum fun i hi => by
        simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (row i hi)
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  have h := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [mul_pow,Real.sq_sqrt hd] at h
  exact h

theorem p4Q2PZ37BKF_envelope (a m D : ℝ) (hm : 0 < m) (hd : 0 ≤ D)
    (C : ℕ → ℝ) (k : ℕ) (x : ℝ)
    (step : x ≤ 2*(C k-C (k+1)) + 2*a*D*Real.exp (-(m*a)*(k+1:ℝ))) :
    let F := fun n : ℕ => C n + D/m*Real.exp (-(m*a)*n)
    x ≤ 2*(F k-F (k+1)) := by
  intro F
  have e : (m*a+1)*Real.exp (-(m*a)*(k+1:ℝ)) ≤ Real.exp (-(m*a)*k) := by
    have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m*a))
      (Real.exp_pos (-(m*a)*(k+1:ℝ))).le
    rw [← Real.exp_add,show m*a + -(m*a)*(k+1:ℝ) = -(m*a)*k by ring] at t
    exact t
  have b := mul_le_mul_of_nonneg_left e (div_nonneg hd hm.le)
  unfold F
  rw [Nat.cast_succ]
  have eq : D/m*m = D := div_mul_cancel₀ _ hm.ne'
  linarith only [step,b,congrArg (fun z : ℝ => z*a*Real.exp (-(m*a)*(k+1:ℝ))) eq]

theorem p4Q2PZ37BKF_cube {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) (N : ℕ) (size : s.card = N^2) (r : ι → ℕ → E)
    (C : ι → ℕ → ℝ) (B d a : ℝ) (hb : 0 ≤ B) (hd : 0 ≤ d)
    (span : 1 ≤ a*N)
    (cap : ∀ l ∈ s, C l 1 ≤ B) (pos : ∀ l ∈ s, ∀ i, 0 ≤ C l i)
    (diag : ∀ l ∈ s, ∀ i < N, ‖r l i‖^2 ≤ d)
    (step : ∀ l ∈ s, ∀ j < N, ∀ i < j, ⟪r l i,r l j⟫_ℝ ≤
      2*(C l (j-i)-C l (j-i+1))) :
    ‖∑ l ∈ s, ∑ i ∈ Finset.range N, r l i‖^2 ≤ a*(d+4*B)*(N:ℝ)^6 := by
  have e := p4Q2PZ37BKF_block s (fun l => ∑ i ∈ Finset.range N, r l i)
    ((N:ℝ)*(d+4*B)) (by positivity) (fun l hl =>
      p4Q2PZ37BKF_line (r l) (C l) B d N (cap l hl) (pos l hl) (diag l hl) (step l hl))
  rw [size,Nat.cast_pow] at e
  refine e.trans ?_
  have t := mul_le_mul_of_nonneg_right span
    (show 0 ≤ (d+4*B)*(N:ℝ)^5 by positivity)
  linarith only [t]

theorem p4Q2PZ37BKF_normalize {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E) (N : ℕ) (hn : 0 < N) (a D : ℝ)
    (cap : ‖R‖^2 ≤ a*D*(N:ℝ)^6) :
    ‖((N:ℝ)^3)⁻¹ • R‖^2 ≤ a*D := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,inv_mul_le_iff₀ (by positivity)]
  exact cap.trans_eq (by ring)

theorem p4Q2PZ37BKF_joint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (f p : H)
    (a L b δ τ M err : ℝ) (ha : 0 < a) (hl : 0 ≤ L) (hb : 0 < b)
    (small : 2*a*L ≤ 1) (lo : b ≤ ‖f‖^2)
    (identity : err = ‖f‖^2 - ‖A f‖^2 + ‖A f-p‖^2) (bound : err ≤ a*L*b)
    (N k : ℕ) (win : a*N ≤ τ) (span : a*k ≤ τ)
    (W : ℝ) (tail : ‖(A^k) f‖^2 ≤ W + Real.exp (-δ*M))
    (cut : Real.exp (-δ*M) ≤ Real.exp (-L*(2*τ))*b/2) :
    (Real.exp (-L*(2*τ))*b)*N ≤ ∑ i ∈ Finset.range N, ‖(A^i) f‖^2 ∧
      Real.exp (-L*(2*τ))*b/2 ≤ W := by
  have loss : ‖f‖^2 - ‖A f‖^2 ≤ a*L*b := by
    linarith only [identity,bound,sq_nonneg ‖A f-p‖]
  exact ⟨p4Q2PZ37BKE_window A ad f a L b τ ha hl hb small lo loss N win,
    p4Q2PZ37BKE_band A ad f a L b δ τ M ha hl hb small lo loss k span W tail cut⟩

theorem p4Q2PZ37BKF_dense {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (f : H) (unit : ‖f‖ = 1)
    (V : Submodule ℝ H) (dense : Dense (V : Set H))
    (a c L : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (small : 2*a*L ≤ 1)
    (tiny : c*a ≤ 1) (loss : 1 - ‖A f‖^2 ≤ a*L)
    (localGap : ∀ v ∈ V, ‖v‖ = 1 → c*a ≤ 1-‖(A^2) v‖^2) :
    0 < ‖A^2‖ ∧ c/2/2 ≤ -Real.log ‖A^2‖/(2*a) ∧ -Real.log ‖A^2‖/(2*a) ≤ L := by
  apply p4Q2PZ37BKE_mass A ad f unit a (c/2) L ha (by positivity) small loss
  by_contra! h
  obtain ⟨v,hv,hu,e⟩ := p4Q2PZ37BJZ_dense (A^2) V dense (1-c/2*a)
    (by linarith only [tiny]) (by linarith only [h])
  linarith only [localGap v hv hu,e,sq_nonneg (1-‖(A^2) v‖)]

end
end MGAP4D.MathlibAnalytic
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_prism
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_slab
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_box
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_observations
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_channels
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_events
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_increment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_line
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_block
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_envelope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_cube
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_normalize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BKF_dense
