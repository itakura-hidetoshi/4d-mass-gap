import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeWilsonFibreHaarDensityV5_PZ37BCV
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
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bcwProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local notation "Local" => p4Q2PZ37AZE_local
local notation "Ball" => p4Q2PZ37AZG_ball


local notation "Obs" => C(Cfg, ℝ)

local notation "T1" => p4Q2PZ37BAY_semigroupL1
local notation "T2" => p4Q2PZ37BAA_semigroup
local notation "Embed" => p4Q2PZ37BAY_inclusion
local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "Pair" => (fun (b : ℝ) (t : NNReal) (S : Finset IE) (A : Cfg) (f g : Obs) =>
  ⟪I2[Single b S A] g, T2 b S A (t : ℝ) (I2[Single b S A] f)⟫_ℝ)

local notation "Hil[" μ "]" => (Lp ℝ (2 : ℝ≥0∞) μ)

local notation "NN" => p4Q2PZ37BAA_nonnegative

local notation "L" => (fun μ : Measure Cfg => Lp ℝ (1 : ℝ≥0∞) μ)
local notation "Ent" => p4Q2PZ37AZY_entropy
local notation "Psi" => (fun x : ℝ => x * Real.log x - x + 1)
local notation "Tilt" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) (a : ℝ) (X : Cfg) =>
  1 + (f X - (∫ Y, f Y ∂μ))/(2*a))
local notation "Cost" => (fun (μ : Measure Cfg) (f : Cfg → ℝ) (a : ℝ) =>
  ∫ X, Psi (Tilt μ f a X) ∂μ)
local notation "Amp" => (fun (J F : Finset IE) (a b h : ℝ) =>
  2*a*b*((1 + 4*(Finset.card F : ℝ))*Real.sqrt (2*h) + (Finset.card J : ℝ)/9))


local notation "RG(" T "," x "," y ")" =>
  (Tendsto (fun h : ℝ => h⁻¹ • (T (Real.toNNReal h) x - x)) (𝓝[>] (0 : ℝ)) (𝓝 y))

local notation "DT(" n ")" => ((1/2 : ℝ) ^ (n : ℕ))
local notation "Q(" T "," x "," n ")" =>
  (DT(n)⁻¹ * ⟪x,x - T (Real.toNNReal DT(n)) x⟫_ℝ)
local notation "En(" T "," x ")" => (⨆ n : ℕ, Q(T,x,n))

local notation "Phi" => (fun x : ℝ => x * Real.log x)
local notation "Rate(" t ")" => (Real.exp (-(7/20 : ℝ)*(t : ℝ)))
local notation "Hx(" μ "," x "," y ")" =>
  (⟪y,x⟫_ℝ - Phi ⟪I2[μ] 1,x⟫_ℝ)

local notation "Abs" => p4Q2PZ37BAX_absL2
local notation "R" => p4Q2PZ37AZF_refresh
local notation "qβ" => p4Q2PZ37AYV_rate


local notation "Site" => IntegerHypercubicVertex
local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Tip" => (fun e : IE => integerHypercubicShift (Prod.fst e) (Prod.snd e))
local notation "Src" => (fun s : Link => ite (Prod.snd s = true) (Prod.fst (Prod.fst s)) (Tip (Prod.fst s)))
local notation "Dst" => (fun s : Link => ite (Prod.snd s = true) (Tip (Prod.fst s)) (Prod.fst (Prod.fst s)))
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Gauge" => (fun (h : Site → G) (U : Cfg) (e : IE) => h (Prod.fst e) * U e * (h (Tip e))⁻¹)
local notation "Joins" => (fun (p : Walk) (a b : Site) =>
  List.foldr (fun (s : Link) (k : Site → Prop) (v : Site) => v = Src s ∧ k (Dst s))
    (fun v => v = b) p a)
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "W" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "Supp" => (fun p : Walk => List.toFinset (List.map Prod.fst p))
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))


local notation "DH" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "Wt" => p4Q2PZ37AYF_weight
local notation "CondD" => p4Q2PZ37AYF_conditional
local notation "ActD" => (fun (D : Finset IE) (h : Site → G) (x : D → G) (e : D) =>
  h (Prod.fst (Subtype.val e)) * x e * (h (Tip (Subtype.val e)))⁻¹)
local instance : IsProbabilityMeasure (normalizedCompactHaar G) :=
  normalizedCompactHaar_isProbabilityMeasure G

local notation "PB" => (fun (h : Site → G) (f : Obs) =>
  (ContinuousMap.mk (fun U => f (Gauge h U)) (Continuous.comp (ContinuousMap.continuous f) (p4Q2PZ37BCP_cont h)) : Obs))
local notation "Pull" => (fun (h : Site → G) {μ ν : Measure Cfg}
    (m : MeasurePreserving (Gauge h) μ ν) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Gauge h) m : Hil[ν] →ₗᵢ[ℝ] Hil[μ]))
local notation "RefL" => p4Q2PZ37AZS_refreshL2
local notation "RefC" => p4Q2PZ37AZS_refreshMap
local notation "Gen" => p4Q2PZ37AZU_generator

local notation "Pone" => (fun (h : Site → G) {μ : Measure Cfg}
    (m : MeasurePreserving (Gauge h) μ μ) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Gauge h) m : L μ →ₗᵢ[ℝ] L μ))

local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopF" => W (Face SqFace)

local notation "Cent(" μ ")" => (fun U : Cfg => LoopF U - (∫ X, LoopF X ∂μ))

local notation "ClosedW" => {p : Walk // ∃ a : Site, Joins p a a}
local notation "Coord" => (fun p : ClosedW => (ContinuousMap.mk (W (Subtype.val p))
  (And.left (p4Q2PZ37BCO_observable (Subtype.val p))) : Obs))
local notation "WA" => (Algebra.adjoin ℝ (Set.range Coord) : Subalgebra ℝ Obs)
set_option quotPrecheck false
local notation "SameW" => (fun U V : Cfg => ∀ p : ClosedW, Coord p U = Coord p V)
local notation "Separ" => (∀ U V : Cfg, SameW U V → ∃ h : Site → G, Gauge h U = V)
local notation "InvObs" => {f : Obs | ∀ (h : Site → G) (U : Cfg), f (Gauge h U) = f U}
set_option quotPrecheck true
local notation "SG" => (Site → G)
local notation "HaarS" => (normalizedCompactHaar SG)
local instance : IsProbabilityMeasure HaarS := normalizedCompactHaar_isProbabilityMeasure SG
local notation "AvgS" => (fun f : Obs => ∫ h : SG, PB h f ∂HaarS)

local notation "Result(" μ "," K ")" =>
  (closure (I2[μ] '' InvObs) = (K : Set Hil[μ]) ∧
    closure (I2[μ] '' (WA : Set Obs)) ⊆ (K : Set Hil[μ]) ∧
    (Separ → closure (I2[μ] '' (WA : Set Obs)) = (K : Set Hil[μ])))

open scoped ComplexConjugate
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Quat" => p4Q2PZ35B_quaternionFamily
local notation "Mtx" => (fun u : G => (u : Mat))

theorem p4Q2PZ37BCW_twirl (B : Mat) :
    (∑ j : Fin 4, Mtx ((Quat j)⁻¹) * B * Mtx (Quat j)) =
      (2 * Matrix.trace B) • (1 : Mat) := by
  simp only [p4Q2PZ35D3_quaternionInverse_coe,p4Q2PZ35B_quaternionFamily_coe]
  ext i k
  simp only [Fin.sum_univ_four,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;>
    simp [p4Q2PZ35D3_pauliInverse,
      p4Q2PZ35A_pauliQ0,p4Q2PZ35A_pauliQ1,p4Q2PZ35A_pauliQ2,p4Q2PZ35A_pauliQ3,
      Matrix.trace_fin_two] <;>
    ring_nf <;> (try simp [Complex.I_sq]) <;> ring

theorem p4Q2PZ37BCW_normalize (X : Mat) (hx : X ≠ 0)
    (hs : star X = X.adjugate) :
    ∃ q : G, ∀ a b : G, Mtx b * X * Mtx (a⁻¹) = X → b = q * a * q⁻¹ := by
  have h1 := congrArg (fun m : Mat => m 0 0) hs
  have h2 := congrArg (fun m : Mat => m 0 1) hs
  simp [Matrix.adjugate_fin_two] at h1 h2
  have h3 : X 1 0 = -conj (X 0 1) := by
    simpa using congrArg (fun z : ℂ => conj z) h2
  let d := Complex.normSq (X 0 0) + Complex.normSq (X 0 1)
  have hd : 0 < d := by
    by_contra! h
    unfold d at h
    have a := Complex.normSq_nonneg (X 0 0)
    have b := Complex.normSq_nonneg (X 0 1)
    have e : X 0 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have f : X 0 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    apply hx
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← h1,h3,e,f]
  have det : X.det = (d : ℂ) := by
    rw [Matrix.det_fin_two,← h1,h3,mul_neg,sub_neg_eq_add,Complex.mul_conj,Complex.mul_conj]
    exact (Complex.ofReal_add _ _).symm
  let r : ℂ := ↑(Real.sqrt d)⁻¹
  have rr : r^2 * X.det = 1 := by
    rw [det]
    change ((↑((Real.sqrt d)⁻¹) : ℂ)^2 * (d : ℂ)) = 1
    norm_cast
    rw [inv_pow,Real.sq_sqrt hd.le,inv_mul_cancel₀ hd.ne']
  have mem : r • X ∈ G := by
    rw [Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff]
    constructor
    · have hr : star r = r := by simp [r]
      rw [star_smul,hr,hs,smul_mul_assoc,mul_smul_comm,Matrix.mul_adjugate,
        smul_smul,smul_smul,← pow_two,rr,one_smul]
    · rw [Matrix.det_smul,Fintype.card_fin]
      exact rr
  let q : G := ⟨r • X,mem⟩
  refine ⟨q,?_⟩
  intro a b h
  have eq : b * q * a⁻¹ = q := by
    apply Subtype.ext
    change Mtx b * (r • X) * Mtx (a⁻¹) = r • X
    rw [mul_smul_comm,smul_mul_assoc,h]
  calc
    b = (b * q * a⁻¹) * a * q⁻¹ := by group
    _ = _ := by rw [eq]

local notation "Mean(" ν "," F ")" =>
  (Matrix.of (fun i j : Fin 2 => ∫ x, Mtx (F x) i j ∂ν) : Mat)

theorem p4Q2PZ37BCW_mean {α : Type} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (F : α → G) (hc : Continuous F) :
    star (Mean(ν,F)) = (Mean(ν,F)).adjugate ∧
    ∀ (A B : Mat) (i j : Fin 2),
      (A * Mean(ν,F) * B) i j = ∫ x, (A * Mtx (F x) * B) i j ∂ν := by
  have hs (x : α) : star (Mtx (F x)) = (Mtx (F x)).adjugate := by
    have hd := (Matrix.mem_specialUnitaryGroup_iff.mp (F x).property).2
    have h : Mtx ((F x)⁻¹) = star (Mtx (F x)) := by
      rw [← Matrix.star_eq_inv]
      exact Matrix.specialUnitaryGroup.coe_star _
    rw [← h]
    change (((F x)⁻¹ : G) : Mat) = ((F x : Mat)).adjugate
    rw [p4Q2PZ35D_groupInverse_coe (F x), Matrix.inv_def,hd]
    simp
  constructor
  · ext i j
    have he := integral_congr_ae (μ := ν) (Eventually.of_forall
      (fun x => congrArg (fun m : Mat => m i j) (hs x)))
    have c (a b : Fin 2) :
        (∫ x, conj ((F x : Mat) a b) ∂ν) = conj (∫ x, (F x : Mat) a b ∂ν) :=
      integral_conj (f := fun x => (F x : Mat) a b)
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.adjugate_fin_two,c,integral_neg] using he
  · intro A B i j
    have cf : Continuous (fun x => Mtx (F x)) := hc.subtype_val
    have ca : Continuous (fun x => A * Mtx (F x)) := continuous_const.mul cf
    have int (f : α → ℂ) (h : Continuous f) : Integrable f ν :=
      h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ha (k : Fin 2) : (A * Mean(ν,F)) i k = ∫ x, (A * Mtx (F x)) i k ∂ν := by
      simp only [Matrix.mul_apply,Matrix.of_apply]
      rw [integral_finset_sum _ (fun l _ => int (fun x => A i l * Mtx (F x) l k)
        (continuous_const.mul ((continuous_apply k).comp ((continuous_apply l).comp cf))))]
      exact Finset.sum_congr rfl fun l _ =>
        (integral_const_mul (μ := ν) (A i l) (fun x => Mtx (F x) l k)).symm
    have outer (M : Mat) : (M * B) i j = ∑ k, M i k * B k j := Matrix.mul_apply
    simp only [outer]
    rw [integral_finset_sum _ (fun k _ => int (fun x => (A * Mtx (F x)) i k * B k j)
      ((((continuous_apply k).comp ((continuous_apply i).comp ca))).mul continuous_const))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha k]
    exact (integral_mul_const (μ := ν) (B k j) (fun x => (A * Mtx (F x)) i k)).symm

theorem p4Q2PZ37BCW_conjugate (H : Subgroup (G × G)) [CompactSpace H]
    (ht : ∀ z : H, chi z.val.1 = chi z.val.2) :
    ∃ q : G, ∀ z : H, z.val.2 = q * z.val.1 * q⁻¹ := by
  let ν := normalizedCompactHaar H
  letI : IsProbabilityMeasure ν := normalizedCompactHaar_isProbabilityMeasure H
  letI : Measure.IsMulLeftInvariant ν := by
    constructor
    intro a
    simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right H a 1 |>.map_eq
  letI : Measure.IsOpenPosMeasure ν :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
  let F := fun (j : Fin 4) (z : H) => z.val.2 * Quat j * z.val.1⁻¹
  have cf (j : Fin 4) : Continuous (F j) :=
    (continuous_subtype_val.snd.mul continuous_const).mul continuous_subtype_val.fst.inv
  let X := fun j : Fin 4 => Mean(ν,F j)
  have hm := fun j => p4Q2PZ37BCW_mean ν (F j) (cf j)
  let Z := fun (j : Fin 4) (z : H) => Mtx ((Quat j)⁻¹) * Mtx (F j z)
  have cz (j : Fin 4) : Continuous (Z j) := continuous_const.mul (cf j).subtype_val
  have ct (j : Fin 4) (i : Fin 2) : Continuous (fun z => Z j z i i) :=
    (continuous_apply i).comp ((continuous_apply i).comp (cz j))
  have sum (z : H) : (∑ j : Fin 4, Matrix.trace (Z j z)) =
      ((8 * (chi z.val.1)^2 : ℝ) : ℂ) := by
    have ez (j : Fin 4) : Z j z =
        Mtx ((Quat j)⁻¹) * Mtx z.val.2 * Mtx (Quat j) * Mtx (z.val.1⁻¹) := by
      change Mtx ((Quat j)⁻¹) * (Mtx z.val.2 * Mtx (Quat j) * Mtx (z.val.1⁻¹)) = _
      simp only [mul_assoc]
    simp_rw [ez]
    rw [← Matrix.trace_sum,← Finset.sum_mul,p4Q2PZ37BCW_twirl,smul_mul_assoc,one_mul,
      Matrix.trace_smul,p4Q2PZ35D_trace_inverse_eq]
    have tr (a : G) : Matrix.trace (Mtx a) = 2 * (chi a : ℂ) := by
      rw [p4Q2PZ35D2_originalCharacter_complex_coe]
      ring
    rw [tr,tr,← ht z]
    simp only [smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring
  have nz : ∃ j, X j ≠ 0 := by
    by_contra! hz
    have zt (j : Fin 4) : (∫ z, Matrix.trace (Z j z) ∂ν) = 0 := by
      have d (i : Fin 2) : (∫ z, Z j z i i ∂ν) = 0 := by
        have h := (hm j).2 (Mtx ((Quat j)⁻¹)) 1 i i
        change (Mtx ((Quat j)⁻¹) * X j * (1 : Mat) : Mat) i i = _ at h
        simpa only [hz j,mul_zero,mul_one,Matrix.zero_apply] using h.symm
      simp only [Matrix.trace_fin_two]
      rw [integral_add ((ct j 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((ct j 1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),d,d,add_zero]
    have hi (j : Fin 4) : Integrable (fun z => Matrix.trace (Z j z)) ν := by
      simp only [Matrix.trace_fin_two]
      exact ((ct j 0).add (ct j 1)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have zero : (∫ z : H, ((8 * (chi z.val.1)^2 : ℝ) : ℂ) ∂ν) = 0 := by
      simp_rw [← sum]
      rw [integral_finset_sum _ (fun j _ => hi j)]
      simp only [zt,Finset.sum_const_zero]
    rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at zero
    have cc : Continuous (fun z : H => 8 * (chi z.val.1)^2) :=
      continuous_const.mul ((p4Q2PZ37AWJ_char_cont.comp continuous_subtype_val.fst).pow 2)
    have e : chi (1 : G) = 1 := by
      rw [(p4Q2PZ37BCO_character 1 1).1]
      change (Matrix.trace (1 : Mat)).re / 2 = 1
      norm_num
    have hp := integral_pos_of_integrable_nonneg_nonzero (μ := ν) (x := (1 : H)) cc
      (cc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun z => mul_nonneg (by norm_num) (sq_nonneg _))
      (by change 8 * (chi (1 : G))^2 ≠ 0; norm_num [e])
    exact hp.ne' zero
  obtain ⟨j,hj⟩ := nz
  obtain ⟨q,hq⟩ := p4Q2PZ37BCW_normalize (X j) hj (hm j).1
  refine ⟨q,fun t => hq _ _ ?_⟩
  have mp : MeasurePreserving (fun u : H => t*u) ν ν := by
    simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right H t 1
  ext i k
  refine ((hm j).2 _ _ i k).trans ?_
  have ce : Continuous (fun z => Mtx (F j z) i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp (cf j).subtype_val)
  calc
    _ = ∫ z, Mtx (F j (t*z)) i k ∂ν := by
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      have eq : t.val.2 * F j z * t.val.1⁻¹ = F j (t*z) := by
        change _ = (t.val.2 * z.val.2) * Quat j * (t.val.1 * z.val.1)⁻¹
        unfold F
        group
      exact congrArg (fun g : G => Mtx g i k) eq
    _ = ∫ z, Mtx (F j z) i k ∂(Measure.map (fun u : H => t*u) ν) :=
      (integral_map_of_stronglyMeasurable mp.measurable ce.stronglyMeasurable).symm
    _ = _ := by rw [mp.map_eq]; rfl

theorem p4Q2PZ37BCW_paths :
    (∀ (p q : Walk) (a b c : Site), Joins p a b → Joins q b c →
      Joins (p ++ q) a c ∧ ∀ U : Cfg, Hol U (p ++ q) = Hol U p * Hol U q) ∧
    (∀ (p : Walk) (a b : Site), Joins p a b →
      ∃ q : Walk, Joins q b a ∧ ∀ U : Cfg, Hol U q = (Hol U p)⁻¹) := by
  have cat (p q : Walk) (a b c : Site) (hp : Joins p a b) (hq : Joins q b c) :
      Joins (p ++ q) a c ∧ ∀ U : Cfg, Hol U (p ++ q) = Hol U p * Hol U q := by
    refine ⟨?_,fun U => by simp only [List.map_append,List.prod_append]⟩
    induction p generalizing a with
    | nil =>
      change a = b at hp
      subst a
      exact hq
    | cons s p ih =>
      change a = Src s ∧ Joins p (Dst s) b at hp
      exact ⟨hp.1,ih (Dst s) hp.2⟩
  refine ⟨cat,?_⟩
  intro p a b hp
  induction p generalizing a with
  | nil =>
    change a = b at hp
    exact ⟨[],hp.symm,fun U => by simp⟩
  | cons s p ih =>
    change a = Src s ∧ Joins p (Dst s) b at hp
    obtain ⟨q,hq,eq⟩ := ih (Dst s) hp.2
    let t : Link := (s.1,!s.2)
    have ht : Joins [t] (Dst s) a := by
      rw [hp.1]
      change Dst s = Src t ∧ Dst t = Src s
      cases h : s.2 <;> simp [t,h]
    have e (U : Cfg) : Val U t = (Val U s)⁻¹ := by
      cases h : s.2 <;> simp [t,h]
    obtain ⟨h,k⟩ := cat q [t] b (Dst s) a hq ht
    refine ⟨_,h,fun U => ?_⟩
    rw [k U,eq U]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,e U,mul_inv_rev]

theorem p4Q2PZ37BCW_separate : Separ := by
  intro U V hw
  obtain ⟨cat,rev⟩ := p4Q2PZ37BCW_paths
  have based (o : Site) : ∃ q : G, ∀ p : Walk, Joins p o o →
      Hol V p = q * Hol U p * q⁻¹ := by
    let S : Subgroup (G × G) :=
      { carrier := {z | ∃ p : Walk, Joins p o o ∧ z = (Hol U p, Hol V p)}
        one_mem' := ⟨[],rfl,rfl⟩
        mul_mem' := by
          rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
          obtain ⟨h,e⟩ := cat p q o o o hp hq
          exact ⟨_,h,Prod.ext (e U).symm (e V).symm⟩
        inv_mem' := by
          rintro _ ⟨p,hp,rfl⟩
          obtain ⟨q,h,e⟩ := rev p o o hp
          exact ⟨q,h,Prod.ext (e U).symm (e V).symm⟩ }
    let H := S.topologicalClosure
    letI : CompactSpace H := isCompact_iff_compactSpace.mp S.isClosed_topologicalClosure.isCompact
    have hs : (S : Set (G × G)) ⊆ {z | chi z.1 = chi z.2} := by
      rintro _ ⟨p,hp,rfl⟩
      exact hw ⟨p,o,hp⟩
    have hh : (H : Set (G × G)) ⊆ {z | chi z.1 = chi z.2} :=
      closure_minimal hs (isClosed_eq (p4Q2PZ37AWJ_char_cont.comp continuous_fst)
        (p4Q2PZ37AWJ_char_cont.comp continuous_snd))
    obtain ⟨q,hq⟩ := p4Q2PZ37BCW_conjugate H (fun z => hh z.property)
    exact ⟨q,fun p hp => hq ⟨(Hol U p,Hol V p),S.le_topologicalClosure ⟨p,hp,rfl⟩⟩⟩
  choose q hq using based
  let s : Setoid Site :=
    { r := fun a b => ∃ p : Walk, Joins p a b
      iseqv := by
        constructor
        · exact fun _ => ⟨[],rfl⟩
        · rintro a b ⟨p,hp⟩
          obtain ⟨t,h,_⟩ := rev p a b hp
          exact ⟨t,h⟩
        · rintro a b c ⟨p,hp⟩ ⟨t,ht⟩
          exact ⟨_,(cat p t a b c hp ht).1⟩ }
  let root := fun a => (Quotient.mk s a).out
  have paths (a : Site) : ∃ p : Walk, Joins p (root a) a :=
    Quotient.exact (Quotient.out_eq (Quotient.mk s a))
  choose r hr using paths
  refine ⟨fun a => (Hol V (r a))⁻¹ * q (root a) * Hol U (r a),?_⟩
  funext e
  have edge : Joins [(e,true)] e.1 (Tip e) := ⟨rfl,rfl⟩
  have er : root e.1 = root (Tip e) :=
    congrArg Quotient.out (Quotient.sound (s := s) ⟨_,edge⟩)
  obtain ⟨t,ht,et⟩ := rev (r (Tip e)) (root (Tip e)) (Tip e) (hr _)
  obtain ⟨ha,ea⟩ := cat (r e.1) [(e,true)] (root e.1) e.1 (Tip e) (hr _) edge
  rw [← er] at ht
  obtain ⟨hb,eb⟩ := cat _ t (root e.1) (Tip e) (root e.1) ha ht
  have he := hq _ _ hb
  rw [eb V,eb U,ea V,ea U,et V,et U] at he
  have step (X : Cfg) : Hol X [(e,true)] = X e := by simp
  rw [step,step] at he
  change ((Hol V (r e.1))⁻¹ * q (root e.1) * Hol U (r e.1)) * U e *
      ((Hol V (r (Tip e)))⁻¹ * q (root (Tip e)) * Hol U (r (Tip e)))⁻¹ = V e
  rw [← er]
  calc
    _ = (Hol V (r e.1))⁻¹ * (q (root e.1) *
        (Hol U (r e.1) * U e * (Hol U (r (Tip e)))⁻¹) * (q (root e.1))⁻¹) *
        Hol V (r (Tip e)) := by group
    _ = V e := by rw [← he]; group


theorem p4Q2PZ37BCW_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
      ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Subalgebra ℝ Obs) (T : NNReal → Hil[μ] →L[ℝ] Hil[μ]), (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧ ∃ hg : ∀ h : Site → G, MeasurePreserving (Gauge h) μ μ, (∃ C : Submodule ℝ Hil[μ], (Nontrivial C ∧ 0 < (∫ X, (Cent(μ) X)^2 ∂μ) ∧ ∃ x : Hil[μ], x ∈ C ∧ x ≠ 0 ∧ ∀ᵐ X ∂μ, x X = Cent(μ) X) ∧ IsClosed (C : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ C ↔ (∀ h : Site → G, Pull h (hg h) x = x) ∧ (∫ X, x X ∂μ) = 0) ∧ (∀ t x, x ∈ C → T t x ∈ C) ∧ ∃ B : NNReal → C →L[ℝ] C, (∀ t (x : C), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧
      (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : C, Continuous (fun t => B t x)) ∧ (∀ t (x y : C), ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) ∧ (∀ t (x : C), ‖B t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖B t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖) ∧ ∃ A : Submodule ℝ (C × C), IsClosed (A : Set (C × C)) ∧ (∀ x y : C, (x,y) ∈ A ↔ RG(B,x,y)) ∧
      (∀ x y : C, (x,y) ∈ A → RG(T,x.val,y.val)) ∧ (∀ x y z : C, (x,y) ∈ A → (x,z) ∈ A → y = z) ∧ Dense {x : C | ∃ y : C, (x,y) ∈ A} ∧ (∀ x y : C, (x,y) ∈ A ↔ ∀ u v : C, (u,v) ∈ A → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ) ∧ (∀ x y : C, (x,y) ∈ A → (1-72*|beta|)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ ∧ (95/96)*‖x‖^2 ≤ ⟪x,-y⟫_ℝ) ∧ (∀ a : ℝ, a < 1-72*|beta| → ∃ Rv : C →L[ℝ] C, ‖Rv‖ ≤ (1-72*|beta|-a)⁻¹ ∧
      ∀ f x : C, Rv f = x ↔ (x,-f - a • x) ∈ A) ∧ {a : ℝ | ¬ ∃ Rv : C →L[ℝ] C, ∀ f x : C, Rv f = x ↔ (x,-f - a • x) ∈ A} ⊆ Set.Ici (1-72*|beta|)) ∧ (∃ K : Submodule ℝ Hil[μ], Result(μ,K) ∧ closure (I2[μ] '' (WA : Set Obs)) = (K : Set Hil[μ]) ∧ IsClosed (K : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x) ∧ (∀ t x, x ∈ K → T t x ∈ K) ∧ (∀ (p : Walk) (a : Site), Joins p a a → ∀ t : NNReal, T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs)) ∈ K) ∧ ∃ B : NNReal → K →L[ℝ] K, (∀ t (x : K), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧ (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : K, Continuous (fun t => B t x)) ∧ (∀ t (x y : K), ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) ∧ (∀ t (x : K), (∫ X, (B t x).val X ∂μ) = ∫ X, x.val X ∂μ) ∧ (∀ t (x : K), NN μ x.val → NN μ (B t x).val) ∧
      (∀ t (x : K), (∫ X, x.val X ∂μ) = 0 → ‖B t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖B t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖)) ∧ (∀ (h : Site → G) (t : NNReal) (x : Hil[μ]), T t (Pull h (hg h) x) = Pull h (hg h) (T t x)) ∧ (∀ (p : Walk) (a : Site), Joins p a a → ∀ (h : Site → G) (t : NNReal), Pull h (hg h) (T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) = T t (I2[μ] (⟨W p,(p4Q2PZ37BCO_observable p).1⟩ : Obs))) ∧ (∀ f : Obs, f ∈ D ↔ ∃ F : Finset IE, Local F f) ∧ DenseRange (fun f : D => I2[μ] f.val) ∧ (∀ t, ‖T t‖ ≤ 1) ∧ T 0 = 1 ∧ (∀ s t, T (s+t) = T s * T t) ∧ (∀ (J : Finset IE) (f : D), Local J f.val → ∀ s t : NNReal, ‖T s (I2[μ] f.val) - T t (I2[μ] f.val)‖ ≤ (J.card : ℝ) * (2 * ‖I2[μ] f.val‖) * ‖(s : ℝ) - (t : ℝ)‖) ∧ (∀ x : Hil[μ], Continuous (fun t => T t x)) ∧ (∀ (t : NNReal) (f g : D) (S : ℕ → Finset IE) (A : ℕ → Cfg), (∀ U : Finset IE, ∀ᶠ n in atTop, U ⊆ S n) → Tendsto (fun n => Pair beta t (S n) (A n) f.val g.val) atTop (𝓝 ⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ)) ∧ (∀ t, T t (I2[μ] 1) = I2[μ] 1) ∧ (∀ t, (T t).adjoint = T t) ∧ (∀ (t : NNReal) (x : Hil[μ]), NN μ x → NN μ (T t x)) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, T t x X ∂μ) = ∫ X, x X ∂μ) ∧
      (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → (∫ X, T t x X ∂μ) = 0) ∧ (∀ f g : Obs, Continuous (fun t => ⟪I2[μ] g,T t (I2[μ] f)⟫_ℝ - (∫ X, f X ∂μ) * (∫ X, g X ∂μ))) ∧ (∀ (t : NNReal) (x : Hil[μ]), (∫ X, x X ∂μ) = 0 → ‖T t x‖ ≤ Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖x‖ ∧ ‖T t x‖ ≤ Real.exp (-95*(t : ℝ)/96) * ‖x‖ ∧ (1-Real.exp (-(1-72*|beta|)*(t : ℝ)))*‖x‖^2 ≤ ⟪x,x-T t x⟫_ℝ) ∧ (∀ (J F : Finset IE) (f g : D), Local J f.val → Local F g.val → ∀ a b : ℝ, 0 < a → 0 ≤ b → (∀ U, |f.val U| ≤ a) → (∀ U, |g.val U| ≤ b) → ∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball F (k-1)) J → Cost μ f.val a ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp J F a b (Cost μ f.val a) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∃ V : Submodule ℝ Hil[μ], Dense (V : Set Hil[μ]) ∧ (∀ x, x ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(T,x,n))) ∧ (∀ x ∈ V, 0 ≤ En(T,x) ∧ Tendsto (fun n : ℕ => Q(T,x,n)) atTop (𝓝 En(T,x))) ∧ (∀ x ∈ V, ∀ a : ℝ, En(T,a • x) = a^2 * En(T,x)) ∧ (∀ x ∈ V, ∀ y ∈ V, En(T,x+y) + En(T,x-y) = 2*En(T,x) + 2*En(T,y)) ∧ (∀ b : ℝ, IsClosed {x : Hil[μ] | x ∈ V ∧ En(T,x) ≤ b}) ∧ (∀ x y : Hil[μ], RG(T,x,y) → x ∈ V ∧ En(T,x) = ⟪x,-y⟫_ℝ) ∧ (∀ x ∈ V, I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x) ∈ V ∧ En(T,I2[μ] 1 - Lp.posPart (I2[μ] 1 - Lp.posPart x)) ≤ En(T,x)) ∧ (∀ x ∈ V, (1-72*|beta|)*‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ En(T,x) ∧ ‖x - (∫ X, x X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(T,x)) ∧ (∀ x y : Hil[μ], (∀ᵐ X ∂μ, x X = Real.exp (y X)) → (∀ t : NNReal, (1-Rate(t))*Ent μ (fun X => x X) ≤ ⟪y,x - T t x⟫_ℝ) ∧ (x ∈ V → y ∈ V → (7/20)*Ent μ (fun X => x X) ≤ (En(T,x+y) - En(T,x-y))/4)) ∧ (∀ (x : Hil[μ]), NN μ x → ∀ t : NNReal, Ent μ (fun X => T t x X) ≤ Rate(t)*Ent μ (fun X => x X)) ∧ ∃ S : NNReal → L μ →L[ℝ] L μ,
      (∀ h t u, S t (Pone h (hg h) u) = Pone h (hg h) (S t u)) ∧ (∃ K : Submodule ℝ Hil[μ], IsClosed (K : Set Hil[μ]) ∧ (∀ x : Hil[μ], x ∈ K ↔ ∀ h : Site → G, Pull h (hg h) x = x) ∧
      ∃ B : NNReal → K →L[ℝ] K, (∀ t (x : K), (B t x).val = T t x.val) ∧ B 0 = 1 ∧ (∀ s t, B (s+t) = B s * B t) ∧ (∀ t, ‖B t‖ ≤ 1) ∧ (∀ x : K, Continuous (fun t => B t x)) ∧ Dense {x : K | x.val ∈ V} ∧
      (∀ x : K, (x.val ∈ V ↔ BddAbove (Set.range fun n : ℕ => Q(B,x,n))) ∧ En(B,x) = En(T,x.val)) ∧ (∀ x : K, x.val ∈ V → (1-72*|beta|)*‖x.val - (∫ X, x.val X ∂μ) • I2[μ] 1‖^2 ≤ En(B,x) ∧ ‖x.val - (∫ X, x.val X ∂μ) • I2[μ] 1‖^2 ≤ (96/95)*En(B,x)) ∧
      (∀ x y : K, (∀ᵐ X ∂μ, x.val X = Real.exp (y.val X)) → x.val ∈ V → y.val ∈ V → (7/20)*Ent μ (fun X => x.val X) ≤ (En(B,x+y) - En(B,x-y))/4) ∧ (∀ x : K, NN μ x.val → ∀ t : NNReal, Ent μ (fun X => (B t x).val X) ≤ Rate(t)*Ent μ (fun X => x.val X)) ∧
      ∃ F : Submodule ℝ (L μ), IsClosed (F : Set (L μ)) ∧ (∀ u : L μ, u ∈ F ↔ ∀ h : Site → G, Pone h (hg h) u = u) ∧ (∀ x : K, Embed μ x.val ∈ F) ∧
      ∃ U : NNReal → F →L[ℝ] F, (∀ t (u : F), (U t u).val = S t u.val) ∧ U 0 = 1 ∧ (∀ s t, U (s+t) = U s * U t) ∧ (∀ t u, ‖U t u‖ ≤ ‖u‖) ∧ (∀ t (u : F), 0 ≤ u.val → 0 ≤ (U t u).val) ∧
      (∀ t (u : F), (∫ X, (U t u).val X ∂μ) = ∫ X, u.val X ∂μ) ∧ (∀ u : F, 0 ≤ u.val → Integrable (fun X => Psi (u.val X)) μ → ∀ t : NNReal, Integrable (fun X => Psi ((U t u).val X)) μ ∧ Ent μ (fun X => (U t u).val X) ≤ Rate(t)*Ent μ (fun X => u.val X) ∧
      ((∫ X, u.val X ∂μ) = 1 → (∫ X, |(U t u).val X - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun X => u.val X))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧ ∀ (p : Walk) (a : Site), Joins p a a → ∀ d : ℕ,
      (∀ h : Site → G, ∀ X, R beta (Ball (Supp p) d) (W p) (Gauge h X) = R beta (Ball (Supp p) d) (W p) X) ∧ |(∫ X, (U t u).val X * R beta (Ball (Supp p) d) (W p) X ∂μ) - (∫ X, W p X ∂μ)| ≤ ((2*1*((Supp p).card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) *
      (Real.sqrt (2*Ent μ (fun X => u.val X))*Real.exp (-(7/40 : ℝ)*(t : ℝ)))))) ∧ (∀ t v, S t (Embed μ v) = Embed μ (T t v)) ∧ (∀ t (F : L μ →L[ℝ] L μ), (∀ v, F (Embed μ v) = Embed μ (T t v)) → S t = F) ∧ S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧ (∀ t u, ‖S t u‖ ≤ ‖u‖) ∧ (∀ t u, (∫ U, S t u U ∂μ) = ∫ U, u U ∂μ) ∧ (∀ t u, 0 ≤ u → 0 ≤ S t u) ∧ (∀ t, S t (Embed μ (I2[μ] 1)) = Embed μ (I2[μ] 1)) ∧ (∀ u : L μ, 0 ≤ u → Integrable (fun X => Psi (u X)) μ → ∀ t : NNReal, Integrable (fun X => Psi (S t u X)) μ ∧ Ent μ (fun X => S t u X) ≤ Rate(t)*Ent μ (fun X => u X) ∧ ((∫ U, u U ∂μ) = 1 → (∫ U, |S t u U - 1| ∂μ) ≤ Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ)) ∧ ∀ (F : Finset IE) (d : ℕ) (O : Obs) (M : ℝ), 0 ≤ M → (∀ U, |O U| ≤ M) → Local F O →
      |(∫ U, S t u U * R beta (Ball F d) O U ∂μ) - (∫ U, O U ∂μ)| ≤ ((2*M*(F.card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))))) ∧ ∀ (p q : Walk) (a b : Site), Joins p a a → Joins q b b → ∃ f g : D, (∀ U, f.val U = W p U) ∧ (∀ U, g.val U = W q U) ∧ (∀ h : Site → G, ∀ U, f.val (Gauge h U) = f.val U ∧ g.val (Gauge h U) = g.val U) ∧ (∀ (t : NNReal) (k : ℕ), 0 < k → Disjoint (Ball (Supp q) (k-1)) (Supp p) → Cost μ f.val 1 ≤ Real.log 2 ∧ |⟪I2[μ] g.val,T t (I2[μ] f.val)⟫_ℝ - (∫ X, f.val X ∂μ) * (∫ X, g.val X ∂μ)| ≤ min (‖I2[μ] g.val‖ * (Real.exp (-(1-72*|beta|)*(t : ℝ)) * ‖I2[μ] f.val‖)) (Amp (Supp p) (Supp q) 1 1 (Cost μ f.val 1) * Real.exp (-(7/80 : ℝ)*(t : ℝ) - (7/23040 : ℝ)*(k : ℝ)))) ∧ ∀ (u : L μ), 0 ≤ u → Integrable (fun X => Psi (u X)) μ → (∫ U, u U ∂μ) = 1 → ∀ (t : NNReal) (d : ℕ), |(∫ U, S t u U * R beta (Ball (Supp q) d) g.val U ∂μ) - (∫ U, g.val U ∂μ)| ≤
      ((2*1*((Supp q).card : ℝ)) * ((qβ beta)^d * qβ beta / (1-qβ beta))) * (Real.sqrt (2*Ent μ (fun U => u U))*Real.exp (-(7/40 : ℝ)*(t : ℝ))) := by
  obtain ⟨μ,hp,D,T,hi,hg,center,sector,rest⟩ := p4Q2PZ37BCV_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨K,res,tail⟩ := sector
  exact ⟨μ,hp,D,T,hi,hg,center,⟨K,res,res.2.2 p4Q2PZ37BCW_separate,tail⟩,rest⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCW_twirl
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCW_normalize
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCW_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCW_conjugate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCW_paths
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCW_separate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BCW_joint
