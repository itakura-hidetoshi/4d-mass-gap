import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpatialPlaquetteCorrelationV5_PZ37BDI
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
local instance bdjProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/- Signed permutations act on the stored positive links by pullback.
A reversed axis changes both the initial point and the group letter. -/
local notation "Site" => IntegerHypercubicVertex
local notation "AP" => PeriodicHypercubicAxisPair
local notation "IP" => IntegerHypercubicPlaquette
local notation "Perm4" => Equiv.Perm (Fin 4)
local notation "Bits" => (Fin 4 → Bool)
local notation "Un" => integerHypercubicUnit
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "IH" => p4Q2PZ37AYE_holonomy
local notation "Energy" => specialUnitaryWilsonPlaquetteEnergy 2
local notation "DH" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "Wt" => p4Q2PZ37AYF_weight
local notation "Haar" => normalizedCompactHaar G
local notation "Obs" => C(Cfg, ℝ)
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G

local notation "Position" => (fun (σ : Perm4) (b : Bits) (x : Site) =>
  (fun j => ite (b (Equiv.symm σ j) = true) (-x (Equiv.symm σ j)) (x (Equiv.symm σ j)) : Site))
local notation "Offset" => (fun (σ : Perm4) (b : Bits) (i : Fin 4) =>
  ite (b i = true) (-Un (σ i)) (0 : Site))
local notation "Move" => (fun (σ : Perm4) (b : Bits) (e : IE) =>
  ((Position σ b (Prod.fst e) + Offset σ b (Prod.snd e), σ (Prod.snd e)) : IE))
local notation "Field" => (fun (σ : Perm4) (b : Bits) (U : Cfg) (e : IE) =>
  ite (b (Prod.snd e) = true) ((U (Move σ b e))⁻¹) (U (Move σ b e)))
local notation "Local" => p4Q2PZ37AXY_local
local notation "IdAxes" => (Equiv.refl (Fin 4))
local notation "TimeBit" => (fun i : Fin 4 => decide (i = 0))
local notation "FlipE" => (Move IdAxes TimeBit)
local notation "Theta" => (Field IdAxes TimeBit)
local notation "Pos" => (fun e : IE =>
  0 < Prod.fst e 0 ∨ (Prod.fst e 0 = 0 ∧ Prod.snd e = 0))
local notation "Front" => (fun e : IE => 0 ≤ Prod.fst e 0)
local notation "Mirror" => (fun S : Finset IE => Finset.image FlipE S)


local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "W" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "Supp" => (fun p : Walk => List.toFinset (List.map Prod.fst p))
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))
local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopF" => W (Face SqFace)
local notation "Cent(" μ ")" => (fun U : Cfg => LoopF U - (∫ X, LoopF X ∂μ))

local notation "Spatial" => (Field (Equiv.swap (0 : Fin 4) 2) (fun _ => false))
local notation "OS" => (fun (μ : Measure Cfg) (f g : Obs) =>
  ∫ U, f (Theta U) * g U ∂μ)

local notation "ShiftE" => (fun (a : Site) (e : IE) =>
  ((Prod.fst e + a, Prod.snd e) : IE))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
local notation "Up" => (Tr (-(Un 0)))

local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "Hil[" μ "]" => (Lp ℝ (2 : ℝ≥0∞) μ)
local notation "Tpb" => (fun (h : Site) (f : Obs) =>
  (ContinuousMap.mk (fun U => f (Tr h U)) (Continuous.comp (ContinuousMap.continuous f) (And.left (p4Q2PZ37BCX_shift h))) : Obs))
local notation "Vtr" => (fun (h : Site) {μ ν : Measure Cfg}
    (m : MeasurePreserving (Tr h) μ ν) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Tr h) m : Hil[ν] →ₗᵢ[ℝ] Hil[μ]))

set_option quotPrecheck false
local notation "Axis" => (fun (i : Fin 4) (n : ℕ) =>
  (fun j : Fin 4 => if j = i then (n : ℤ) else 0 : Site))
set_option quotPrecheck true

/- The domain is defined by convergence in the Hilbert space of the logarithmic
series, before multiplication by 1/2. No logarithm is assigned to zero. -/
set_option quotPrecheck false
local notation "LogDomain(" P ")" =>
  (let T := P; {x | Summable (fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • (((1-T)^(n+1)) x))})
set_option quotPrecheck true

local notation "Cond" => p4Q2PZ37AYF_conditional
set_option quotPrecheck false
local notation "Law" => (fun (b : ℝ) (μ : Measure Cfg) =>
  ∀ E : Finset IE, p4Q2PZ37AYY_singleKernel b E ∘ₘ μ = μ)
local notation "Ctwo" => (fun (μ : Measure Cfg) (f : Obs) =>
  ∫ U, f U * f (Tr (-Axis 0 2) U) ∂μ)
local notation "NextSlice" => (Tr (-Axis 0 1))
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Quat" => p4Q2PZ35B_quaternionFamily
local notation "Mtx" => (fun u : G => (u : Mat))
local notation "Tilt" => (fun (b : ℝ) (h : G) => Real.exp (-b * (1 - chi h)))
local notation "Mass" => (fun b : ℝ => ∫ h : G, Tilt b h ∂Haar)
local notation "Mom" => (fun b : ℝ => ∫ h : G, Tilt b h * chi h ∂Haar)
local notation "Qcon" => (fun (k : Fin 4) (h : G) => (Quat k)⁻¹ * h * Quat k)
local notation "Letter" => (fun (s : Bool) (u : G) => if s = true then u⁻¹ else u)
local notation "Four" => (fun u : Fin 4 → G => chi (u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹))
local notation "Block" => (fun (b : ℝ) (v u : Fin 4 → G) =>
  Tilt b (v 0 * (u 0)⁻¹) * (Tilt b (v 1 * (u 1)⁻¹) *
    (Tilt b (v 2 * (u 2)⁻¹) * Tilt b (v 3 * (u 3)⁻¹))))
local notation "Edge" => (fun k : Fin 4 => Move (Equiv.swap (0 : Fin 4) 2)
  (fun _ => false) (IR SqFace k))
local notation "BoxE" => (Finset.univ.image Edge)
local notation "StepE" => (fun k : Fin 4 => ShiftE (-(-Axis 0 1)) (Edge k))
local notation "Walls" => (fun k : Fin 4 => ((Prod.fst (Edge k),
  if Prod.snd (Edge k) = 2 then ⟨(0,2),by decide⟩ else ⟨(0,1),by decide⟩) : IP))
local notation "Rest" => (Inc BoxE \ Finset.univ.image Walls)
local notation "Back" => (fun (b : ℝ) (U : Cfg) =>
  Real.exp (-b * ∑ p ∈ Rest, (1 - chi (IH U p))))
local notation "Trans" => (fun (U : Cfg) (k : Fin 4) =>
  U (Prod.fst (Edge k),0) * U (StepE k) *
    (U (Prod.fst (Edge k) + Un (Prod.snd (Edge k)),0))⁻¹)
local notation "IndexE" => (fun k : Fin 4 => (⟨Edge k,Finset.mem_image_of_mem Edge
  (Finset.mem_univ k)⟩ : ↥BoxE))
set_option quotPrecheck true

theorem p4Q2PZ37BDJ_char (b : ℝ) :
    Continuous (Tilt b) ∧ (∀ h : G, Tilt b h = Real.exp (-b * Energy h)) ∧
    (∀ h : G, Tilt b h⁻¹ = Tilt b h) ∧ (∀ a h : G, chi (a⁻¹*h*a) = chi h) ∧
    (∀ h : G, Matrix.trace (Mtx h) = 2 * (chi h : ℂ)) ∧ 0 < Mass b := by
  have ht : Continuous (Tilt b) :=
    (continuous_const.mul (continuous_const.sub p4Q2PZ37AWJ_char_cont)).rexp
  have he (h : G) : Energy h = 1 - chi h := by
    rw [(p4Q2PZ37BCO_character h 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  have ht' (h : G) : Tilt b h = Real.exp (-b * Energy h) := by rw [he]
  refine ⟨ht,ht',fun h => ?_,fun a h => ?_,fun h => ?_,?_⟩
  · rw [ht',ht',specialUnitaryWilsonPlaquetteEnergy_inv]
  · have hc := specialUnitaryWilsonPlaquetteEnergy_conjInvariant a⁻¹ h
    rw [inv_inv,he,he] at hc
    linarith
  · rw [p4Q2PZ35D2_originalCharacter_complex_coe]
    ring
  · letI : Measure.IsMulLeftInvariant Haar := by
      constructor
      intro a
      simpa using (normalizedCompactHaar_measurePreserving_mul_left_right G a 1).map_eq
    letI : Measure.IsOpenPosMeasure Haar :=
      isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
    exact integral_pos_of_integrable_nonneg_nonzero (μ := Haar) (x := (1 : G)) ht
      (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos _).ne'

theorem p4Q2PZ37BDJ_sign (b : ℝ) (hb : b ≠ 0) :
    0 < b * Mom b ∧ Mom b ≠ 0 := by
  letI : Measure.IsMulLeftInvariant Haar := by
    constructor
    intro a
    simpa using (normalizedCompactHaar_measurePreserving_mul_left_right G a 1).map_eq
  letI : Measure.IsOpenPosMeasure Haar :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
  obtain ⟨z,hz,_,_⟩ := p4Q2PZ37BCU_face
  have hneg (u : G) : chi (z*u) = -chi u := by
    rw [(p4Q2PZ37BCO_character (z*u) 1).1,(p4Q2PZ37BCO_character u 1).1]
    change (Matrix.trace ((z : Mat) * (u : Mat))).re / 2 = -((Matrix.trace (Mtx u)).re / 2)
    rw [hz,neg_mul,one_mul,Matrix.trace_neg,Complex.neg_re,neg_div]
  have hc : Continuous chi := p4Q2PZ37AWJ_char_cont
  have hm : MeasurePreserving (fun u : G => z*u) Haar Haar := by
    simpa only [mul_one] using normalizedCompactHaar_measurePreserving_mul_left_right G z 1
  have h0 := integral_map_of_stronglyMeasurable (μ := Haar) hm.measurable hc.stronglyMeasurable
  rw [hm.map_eq] at h0
  simp_rw [hneg,integral_neg] at h0
  have zero : (∫ u, chi u ∂Haar) = 0 := by linarith
  let F := fun u : G => b * (Tilt b u * chi u - Real.exp (-b) * chi u)
  have sign (u : G) (hn : b * chi u ≠ 0) : 0 < F u := by
    have e : F u = b * chi u * (Tilt b u - Real.exp (-b)) := by unfold F; ring
    rw [e]
    rcases lt_or_gt_of_ne hn with h|h
    · exact mul_pos_of_neg_of_neg h (sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
    · exact mul_pos h (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
  have h1 : chi (1 : G) = 1 := by
    rw [(p4Q2PZ37BCO_character 1 1).1]
    change (Matrix.trace (1 : Mat)).re / 2 = 1
    norm_num
  have ht := (p4Q2PZ37BDJ_char b).1
  have hf : Continuous F := continuous_const.mul ((ht.mul hc).sub (continuous_const.mul hc))
  have hp := integral_pos_of_integrable_nonneg_nonzero (μ := Haar) (x := (1 : G)) hf
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun u => by
      by_cases hu : chi u = 0
      · simp [F,hu]
      exact (sign u (mul_ne_zero hb hu)).le) (sign 1 (by rwa [h1,mul_one])).ne'
  unfold F at hp
  have hi : Integrable (fun u : G => Tilt b u * chi u) Haar :=
    (ht.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun u : G => Real.exp (-b) * chi u) Haar :=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  rw [integral_const_mul,integral_sub hi hj,
    integral_const_mul,zero,mul_zero,sub_zero] at hp
  exact ⟨hp,right_ne_zero_of_mul hp.ne'⟩

theorem p4Q2PZ37BDJ_twirl (a h d : G) :
    (∑ k : Fin 4, chi (a * Qcon k h * d)) = 4 * (chi h * chi (a*d)) := by
  have tr := (p4Q2PZ37BDJ_char 0).2.2.2.2.1
  have he : (∑ k : Fin 4, Matrix.trace (Mtx (a * Qcon k h * d))) =
      (2 * Matrix.trace (Mtx h)) * Matrix.trace (Mtx (a*d)) := by
    change (∑ k : Fin 4, Matrix.trace (Mtx a * (Mtx ((Quat k)⁻¹) * Mtx h * Mtx (Quat k)) * Mtx d)) =
      _ * Matrix.trace (Mtx a * Mtx d)
    rw [← Matrix.trace_sum,← Finset.sum_mul,← Finset.mul_sum,p4Q2PZ37BCW_twirl,
      mul_smul_comm,mul_one,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]
  simp_rw [tr] at he
  rw [← Finset.mul_sum,← Complex.ofReal_sum] at he
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination (norm := ring) he / 2

theorem p4Q2PZ37BDJ_average (b : ℝ) (a d : G) :
    (∫ h, Tilt b h * chi (a*h*d) ∂Haar) = Mom b * chi (a*d) := by
  obtain ⟨ht,_,_,hc,_,_⟩ := p4Q2PZ37BDJ_char b
  let F := fun h : G => Tilt b h * chi (a*h*d)
  have hf : Continuous F := ht.mul (p4Q2PZ37AWJ_char_cont.comp
    ((continuous_const.mul continuous_id).mul continuous_const))
  have hq (k : Fin 4) : MeasurePreserving (Qcon k) Haar Haar :=
    normalizedCompactHaar_measurePreserving_mul_left_right G (Quat k)⁻¹ (Quat k)
  have he (k : Fin 4) : (∫ h, F (Qcon k h) ∂Haar) = ∫ h, F h ∂Haar := by
    have hh := integral_map_of_stronglyMeasurable (μ := Haar) (hq k).measurable hf.stronglyMeasurable
    rw [(hq k).map_eq] at hh
    exact hh.symm
  have hi (k : Fin 4) : Integrable (fun h => F (Qcon k h)) Haar :=
    (hf.comp ((continuous_const.mul continuous_id).mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have eq (h : G) : (∑ k : Fin 4, F (Qcon k h)) = 4 * (Tilt b h * chi h) * chi (a*d) := by
    unfold F
    simp only [hc]
    rw [← Finset.mul_sum,p4Q2PZ37BDJ_twirl]
    ring
  have q := integral_finset_sum (μ := Haar) (Finset.univ : Finset (Fin 4))
    (f := fun k h => F (Qcon k h)) (fun k _ => hi k)
  simp_rw [eq,he] at q
  rw [integral_mul_const,integral_const_mul,Fin.sum_univ_four] at q
  change (∫ h, F h ∂Haar) = _
  linarith

theorem p4Q2PZ37BDJ_link (b : ℝ) (a v d : G) (s : Bool) (q m : ℝ) :
    (∫ u : G, Tilt b (v * u⁻¹) * (q * chi (a * Letter s u * d) - m) ∂Haar) =
    q * Mom b * chi (a * Letter s v * d) - Mass b * m := by
  obtain ⟨ht,_,inv,_,_,_⟩ := p4Q2PZ37BDJ_char b
  have eval' (l r : G) :
      (∫ h, Tilt b h * (q * chi (l*h*r) - m) ∂Haar) =
      q * Mom b * chi (l*r) - Mass b * m := by
    have eq (h : G) : Tilt b h * (q * chi (l*h*r) - m) =
        q * (Tilt b h * chi (l*h*r)) - Tilt b h * m := by ring
    have hc : Continuous (fun h : G => Tilt b h * chi (l*h*r)) :=
      ht.mul (p4Q2PZ37AWJ_char_cont.comp ((continuous_const.mul continuous_id).mul continuous_const))
    simp_rw [eq]
    rw [integral_sub ((hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
      ((ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _),
      integral_const_mul,integral_mul_const,p4Q2PZ37BDJ_average,mul_assoc q]
  let F := fun u : G => Tilt b (v * u⁻¹) * (q * chi (a * Letter s u * d) - m)
  have hl : Continuous (Letter s) := by
    cases s
    · exact continuous_id
    · exact continuous_id.inv
  have hf : Continuous F := (ht.comp (continuous_const.mul continuous_id.inv)).mul
    ((continuous_const.mul (p4Q2PZ37AWJ_char_cont.comp
      ((continuous_const.mul hl).mul continuous_const))).sub continuous_const)
  have hm : MeasurePreserving (fun h : G => h*v) Haar Haar := by
    simpa only [one_mul] using normalizedCompactHaar_measurePreserving_mul_left_right G 1 v
  have sub (t : G → G) (h : MeasurePreserving t Haar Haar) :
      (∫ u, F u ∂Haar) = ∫ u, F (t u) ∂Haar := by
    have he := integral_map_of_stronglyMeasurable (μ := Haar) h.measurable hf.stronglyMeasurable
    rw [h.map_eq] at he
    exact he
  change (∫ u, F u ∂Haar) = _
  cases s
  · rw [sub _ hm]
    simp only [F,Bool.false_eq_true,if_false,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul,inv]
    simpa only [mul_assoc] using eval' a (v*d)
  · rw [sub _ (hm.comp (normalizedCompactHaar_measurePreserving_inv G))]
    simp only [F,Function.comp_apply,if_true,mul_inv_rev,inv_inv,← mul_assoc,mul_inv_cancel,one_mul]
    exact eval' (a*v⁻¹) d

theorem p4Q2PZ37BDJ_fubini (n : ℕ) (F : (Fin (n+1) → G) → ℝ) (hf : Continuous F) :
    (∫ u, F u ∂Measure.pi (fun _ : Fin (n+1) => Haar)) =
    ∫ a, ∫ x : Fin n → G, F (Fin.cons a x) ∂Measure.pi (fun _ : Fin n => Haar) ∂Haar := by
  let t : G × (Fin n → G) → (Fin (n+1) → G) := fun z => Fin.cons z.1 z.2
  have ht : Continuous t := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact continuous_fst
    · simpa only [t,Fin.cons_succ] using
        (show Continuous (fun z : G × (Fin n → G) => z.2 k) from (continuous_apply k).comp continuous_snd)
  rw [← ((measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => G)
    (fun _ => Haar) 0).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero,
    Equiv.coe_fn_mk]
  exact integral_prod (fun z => F (t z))
    ((hf.comp ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem p4Q2PZ37BDJ_four (b : ℝ) (v : Fin 4 → G) (m : ℝ) :
    (∫ u, Block b v u * (Four u - (Mom b / Mass b)^4 * m)
      ∂Measure.pi (fun _ : Fin 4 => Haar)) = (Mom b)^4 * (Four v - m) := by
  have ht := (p4Q2PZ37BDJ_char b).1
  have hc := p4Q2PZ37AWJ_char_cont
  let L := fun (k : Fin 4) (u : G) => Tilt b (v k * u⁻¹)
  have hl (k : Fin 4) : Continuous (L k) := ht.comp (continuous_const.mul continuous_id.inv)
  let p := (Mom b / Mass b)^4 * m
  let F := fun a c d e : G => L 0 a * (L 1 c * (L 2 d * (L 3 e *
    (chi (a*c*d⁻¹*e⁻¹) - p))))
  have split : (∫ u : Fin 4 → G, F (u 0) (u 1) (u 2) (u 3) ∂Measure.pi (fun _ : Fin 4 => Haar)) =
      ∫ a, ∫ c, ∫ d, ∫ e, F a c d e ∂Haar ∂Haar ∂Haar ∂Haar := by
    rw [p4Q2PZ37BDJ_fubini 3 _ (by unfold F; fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    change (∫ u : Fin 3 → G, F a (u 0) (u 1) (u 2) ∂Measure.pi (fun _ : Fin 3 => Haar)) = _
    rw [p4Q2PZ37BDJ_fubini 2 _ (by unfold F; fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    change (∫ u : Fin 2 → G, F a c (u 0) (u 1) ∂Measure.pi (fun _ : Fin 2 => Haar)) = _
    rw [p4Q2PZ37BDJ_fubini 1 _ (by unfold F; fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun d => ?_)
    change (∫ u : Fin 1 → G, F a c d (u 0) ∂Measure.pi (fun _ : Fin 1 => Haar)) = _
    rw [p4Q2PZ37BDJ_fubini 0 _ (by unfold F; fun_prop)]
    simp
  have last (a c d : G) : (∫ e, F a c d e ∂Haar) =
      L 0 a * (L 1 c * (L 2 d * (Mom b * chi (a*c*d⁻¹*(v 3)⁻¹) - Mass b * p))) := by
    unfold F
    rw [integral_const_mul,integral_const_mul,integral_const_mul]
    simpa only [L,if_true,mul_one,one_mul] using congrArg
      (fun t : ℝ => L 0 a * (L 1 c * (L 2 d * t))) (p4Q2PZ37BDJ_link b (a*c*d⁻¹) (v 3) 1 true 1 p)
  have third (a c : G) : (∫ d, ∫ e, F a c d e ∂Haar ∂Haar) =
      L 0 a * (L 1 c * (Mom b * Mom b * chi (a*c*(v 2)⁻¹*(v 3)⁻¹) - Mass b * (Mass b * p))) := by
    simp_rw [last]
    rw [integral_const_mul,integral_const_mul]
    exact congrArg (fun t : ℝ => L 0 a * (L 1 c * t))
      (p4Q2PZ37BDJ_link b (a*c) (v 2) (v 3)⁻¹ true (Mom b) (Mass b * p))
  have second (a : G) : (∫ c, ∫ d, ∫ e, F a c d e ∂Haar ∂Haar ∂Haar) =
      L 0 a * (Mom b * Mom b * Mom b * chi (a*v 1*((v 2)⁻¹*(v 3)⁻¹)) -
        Mass b * (Mass b * (Mass b * p))) := by
    simp_rw [third]
    rw [integral_const_mul]
    simp only [mul_assoc (a * _) (v 2)⁻¹ (v 3)⁻¹]
    exact congrArg (fun t : ℝ => L 0 a * t) (p4Q2PZ37BDJ_link b a (v 1) ((v 2)⁻¹*(v 3)⁻¹)
      false (Mom b * Mom b) (Mass b * (Mass b * p)))
  calc
    _ = ∫ u : Fin 4 → G, F (u 0) (u 1) (u 2) (u 3) ∂Measure.pi (fun _ : Fin 4 => Haar) := by
      simp only [F,L,p,mul_assoc]
    _ = _ := by
      rw [split]
      simp_rw [second]
      have h := p4Q2PZ37BDJ_link b 1 (v 0) (v 1*((v 2)⁻¹*(v 3)⁻¹)) false
        (Mom b * Mom b * Mom b) (Mass b * (Mass b * (Mass b * p)))
      simp only [Bool.false_eq_true,if_false,one_mul,← mul_assoc] at h
      have hz := (p4Q2PZ37BDJ_char b).2.2.2.2.2.ne'
      simp only [L,← mul_assoc]
      rw [h]
      have alg (r z w : ℝ) (hn : z ≠ 0) :
          r*r*r*r*w - z*z*z*z*((r/z)^4*m) = r^4*(w-m) := by
        field_simp
      exact alg (Mom b) (Mass b) (Four v) hz

theorem p4Q2PZ37BDJ_geometry :
    Function.Injective Edge ∧ Function.Injective Walls ∧
    (Finset.univ.image Walls ⊆ Inc BoxE) ∧
    (∀ k : Fin 4, (Edge k).1 0 = 0 ∧ (Edge k).2 ≠ 0 ∧ IR (Walls k) 3 = Edge k) ∧
    (∀ U : Cfg, LoopF (Spatial U) = Four (fun k => U (Edge k))) ∧
    (∀ U : Cfg, ∀ k, IH U (Walls k) = Trans U k * (U (Edge k))⁻¹) := by
  have fix (k : Fin 4) : (Edge k).1 0 = 0 ∧ (Edge k).2 ≠ 0 ∧ IR (Walls k) 3 = Edge k := by
    fin_cases k <;> exact ⟨by decide,by decide,rfl⟩
  have inj : Function.Injective Edge := by
    intro i j h
    have he := congrArg (fun e : IE => (e.1 1,e.1 2,e.2)) h
    have sep : ∀ k l : Fin 4, ((Edge k).1 1,(Edge k).1 2,(Edge k).2) =
        ((Edge l).1 1,(Edge l).1 2,(Edge l).2) → k = l := by decide
    exact sep i j he
  refine ⟨inj,fun i j h => inj ((fix i).2.2.symm.trans
    ((congrArg (fun p => IR p 3) h).trans (fix j).2.2)),?_,fix,?_,?_⟩
  · intro p hp
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hp
    exact (p4Q2PZ37AYE_incident_mem BoxE _).mpr
      ⟨Edge k,Finset.mem_image_of_mem Edge (Finset.mem_univ k),3,(fix k).2.2⟩
  · intro U
    exact congrArg chi (p4Q2PZ37BCO_face SqFace (Spatial U)).2
  · intro U k
    have step : -(-Axis 0 1) = Un 0 := by
      funext j
      simp [integerHypercubicUnit]
    rw [step]
    fin_cases k <;> rfl

theorem p4Q2PZ37BDJ_past (p : IP) (hp : p ∈ Rest) (l : Fin 4) :
    ¬ Pos (IR p l) := by
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨e,he,k,hk⟩ := (p4Q2PZ37AYE_incident_mem BoxE p).mp hi
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨ht,hd,hw⟩ := p4Q2PZ37BDJ_geometry.2.2.2.1 i
  have hb := (p4Q2PZ37AZG_boundary_coordinate p k 0).1
  rw [hk,ht] at hb
  have hlt : p.2.1.1 < p.2.1.2 := p.2.2
  have hj : (0 : Fin 4) ≠ p.2.1.2 :=
    ne_of_lt (lt_of_le_of_lt (show (0 : Fin 4) ≤ p.2.1.1 from Nat.zero_le _) hlt)
  have eq : p.1 0 = 0 → p.2.1.1 ≠ 0 := by
    intro hz ha
    have h3 : IR p 3 = Edge i := by
      fin_cases k
      · exact False.elim (hd ((congrArg Prod.snd hk).symm.trans ha))
      · have h := congrArg (fun v : IE => v.1 0) hk
        change p.1 0 + (if (0 : Fin 4) = p.2.1.1 then 1 else 0) = (Edge i).1 0 at h
        rw [hz,if_pos ha.symm,ht] at h
        norm_num at h
      · exact False.elim (hd ((congrArg Prod.snd hk).symm.trans ha))
      · exact hk
    have hpw : p = Walls i := by
      rw [← hw] at h3
      have hfst : p.1 = (Walls i).1 := congrArg (fun e : IE => e.1) h3
      have hsnd : p.2.1.2 = (Walls i).2.1.2 := congrArg (fun e : IE => e.2) h3
      refine Prod.ext hfst (Subtype.ext (Prod.ext ?_ hsnd))
      exact ha.trans (by fin_cases i <;> rfl)
    exact hn (hpw.symm ▸ Finset.mem_image_of_mem Walls (Finset.mem_univ i))
  by_cases ha : p.2.1.1 = 0
  · have hneg : p.1 0 < 0 := lt_of_le_of_ne hb (fun h => eq h ha)
    fin_cases l
    · change ¬(0 < p.1 0 ∨ (p.1 0 = 0 ∧ _))
      omega
    · change ¬(0 < p.1 0 + (if (0 : Fin 4) = p.2.1.1 then 1 else 0) ∨
        (_ ∧ p.2.1.2 = 0))
      rw [if_pos ha.symm]
      rintro (h|h)
      · omega
      · exact hj h.2.symm
    · change ¬(0 < p.1 0 + (if (0 : Fin 4) = p.2.1.2 then 1 else 0) ∨
        (p.1 0 + (if (0 : Fin 4) = p.2.1.2 then 1 else 0) = 0 ∧ _))
      rw [if_neg hj]
      omega
    · change ¬(0 < p.1 0 ∨ (p.1 0 = 0 ∧ _))
      omega
  · have htime : (IR p l).1 0 = p.1 0 := by
      fin_cases l
      · rfl
      · change p.1 0 + (if (0 : Fin 4) = p.2.1.1 then 1 else 0) = _
        rw [if_neg (Ne.symm ha),add_zero]
      · change p.1 0 + (if (0 : Fin 4) = p.2.1.2 then 1 else 0) = _
        rw [if_neg hj,add_zero]
      · rfl
    have haxis : (IR p l).2 ≠ 0 := by fin_cases l <;> first | exact ha | exact hj.symm
    intro h
    exact h.elim (fun hh => (not_lt_of_ge hb) (htime ▸ hh)) (fun hh => haxis hh.2)

theorem p4Q2PZ37BDJ_weight (b : ℝ) (U : Cfg) :
    Wt b BoxE U = Back b U * Block b (Trans U) (fun k => U (Edge k)) := by
  obtain ⟨_,inj,sub,_,_,wall⟩ := p4Q2PZ37BDJ_geometry
  have he (p : IP) : Energy (IH U p) = 1 - chi (IH U p) := by
    rw [(p4Q2PZ37BCO_character (IH U p) 1).1]
    unfold specialUnitaryWilsonPlaquetteEnergy
    norm_num
  unfold p4Q2PZ37AYF_weight p4Q2PZ37AYE_action
  simp_rw [he]
  rw [← Finset.sum_sdiff sub,Finset.sum_image inj.injOn,Fin.sum_univ_four]
  simp only [wall,mul_add,Real.exp_add,mul_assoc]

theorem p4Q2PZ37BDJ_transport (U : Cfg) (x : ↥BoxE → G) :
    Four (Trans U) = LoopF (Spatial (NextSlice U)) ∧
    Trans (Patch BoxE U x) = Trans U ∧
    LoopF (Spatial (NextSlice (Patch BoxE U x))) = LoopF (Spatial (NextSlice U)) ∧
    (∀ k, Patch BoxE U x (Edge k) = x (IndexE k)) := by
  obtain ⟨_,_,_,fix,face,_⟩ := p4Q2PZ37BDJ_geometry
  have temp (s : Site) : Patch BoxE U x (s,0) = U (s,0) := by
    have hn : (s,0) ∉ BoxE := by
      intro h
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
      exact (fix k).2.1 (congrArg Prod.snd hk)
    simp only [p4Q2PZ37AYF_patch,dif_neg hn]
  have step (i : Fin 4) : Patch BoxE U x (StepE i) = U (StepE i) := by
    have hn : StepE i ∉ BoxE := by
      intro h
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
      have ht : (StepE i).1 0 = 0 := (congrArg (fun e : IE => e.1 0) hk).symm.trans (fix k).1
      change (Edge i).1 0 + (-(-Axis 0 1)) 0 = 0 at ht
      rw [(fix i).1] at ht
      norm_num at ht
    simp only [p4Q2PZ37AYF_patch,dif_neg hn]
  refine ⟨?_,?_,?_,?_⟩
  · refine Eq.trans ?_ (face (NextSlice U)).symm
    let a := fun i : Fin 4 => U ((Edge i).1,0)
    let d := fun i : Fin 4 => U ((Edge i).1 + Un (Edge i).2,0)
    have h01 : d 0 = a 1 := by
      refine congrArg U (Prod.ext ?_ rfl)
      funext j
      fin_cases j <;> rfl
    have h12 : d 1 = d 2 := by
      refine congrArg U (Prod.ext ?_ rfl)
      funext j
      fin_cases j <;> rfl
    have h23 : d 3 = a 2 := by
      refine congrArg U (Prod.ext ?_ rfl)
      funext j
      fin_cases j <;> rfl
    have h30 : a 3 = a 0 := rfl
    let w := fun k : Fin 4 => U (StepE k)
    change chi (a 0 * w 0 * (d 0)⁻¹ * (a 1 * w 1 * (d 1)⁻¹) *
      (a 2 * w 2 * (d 2)⁻¹)⁻¹ * (a 3 * w 3 * (d 3)⁻¹)⁻¹) = Four w
    rw [h01,h12,h23,h30]
    have con := (p4Q2PZ37BDJ_char 0).2.2.2.1 (a 0)⁻¹ (w 0 * w 1 * (w 2)⁻¹ * (w 3)⁻¹)
    rw [inv_inv] at con
    refine Eq.trans (congrArg chi ?_) con
    group
  · funext k
    exact congrArg₂ (fun a d : G => a * d⁻¹)
      (congrArg₂ (fun a c : G => a*c) (temp (Edge k).1) (step k))
      (temp ((Edge k).1 + Un (Edge k).2))
  · exact (face (NextSlice (Patch BoxE U x))).trans ((congrArg Four
      (show (fun k => NextSlice (Patch BoxE U x) (Edge k)) = (fun k => NextSlice U (Edge k))
        from funext step)).trans (face (NextSlice U)).symm)
  · intro k
    simp only [p4Q2PZ37AYF_patch,dif_pos (Finset.mem_image_of_mem Edge (Finset.mem_univ k))]

theorem p4Q2PZ37BDJ_test (b m : ℝ) (D : Submodule ℝ Obs)
    (hd : ∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) :
    ∃ g : D, ∀ U, g.val (Theta U) =
      (LoopF (Spatial U) - (Mom b / Mass b)^4 * m) / Back b U := by
  have reflect (S : Finset IE) (neg : ∀ e ∈ S, ¬Pos e)
      (F : Cfg → ℝ) (hc : Continuous F) (loc : Local S F) :
      ∃ g : D, ∀ U, g.val (Theta U) = F U := by
    let g : Obs := ⟨fun U => F (Theta U),hc.comp p4Q2PZ37BDC_reflect.2.2⟩
    have hg : g ∈ D := by
      refine (hd g).mpr ⟨Mirror S,?_,?_⟩
      · intro v hv
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hv
        have hn : ¬Pos e := neg e he
        change ¬(0 < e.1 0 ∨ (e.1 0 = 0 ∧ e.2 = 0)) at hn
        have ht : (FlipE e).1 0 = -e.1 0 + (if e.2 = 0 then -1 else 0) := by
          by_cases h : e.2 = 0 <;> simp [h,integerHypercubicUnit]
        change 0 ≤ (FlipE e).1 0
        rw [ht]
        split <;> omega
      · intro U V h
        refine loc (Theta U) (Theta V) ?_
        intro e he
        have hh := h _ (Finset.mem_image_of_mem FlipE he)
        change (if TimeBit e.2 = true then (U (FlipE e))⁻¹ else U (FlipE e)) =
          (if TimeBit e.2 = true then (V (FlipE e))⁻¹ else V (FlipE e))
        rw [hh]
    exact ⟨⟨g,hg⟩,fun U => congrArg F (p4Q2PZ37BDC_reflect.2.1 U)⟩
  have build (E : Fin 4 → IE) (front : ∀ k, ¬Pos (E k))
      (face : ∀ U : Cfg, LoopF (Spatial U) = Four (fun k => U (E k)))
      (T : Finset IP) (past : ∀ p ∈ T, ∀ k : Fin 4, ¬ Pos (IR p k)) :
      ∃ g : D, ∀ U, g.val (Theta U) =
        (LoopF (Spatial U) - (Mom b / Mass b)^4 * m) / Real.exp (-b * ∑ p ∈ T, (1 - chi (IH U p))) := by
    let S : Finset IE := Finset.univ.image E ∪ T.biUnion (fun p => Finset.univ.image (IR p))
    let F := fun U : Cfg => (LoopF (Spatial U) - (Mom b / Mass b)^4 * m) / Real.exp (-b * ∑ p ∈ T, (1 - chi (IH U p)))
    have hc : Continuous F := by
      have cw := (p4Q2PZ37BCO_observable (Face SqFace)).1.comp
        (p4Q2PZ37BDB_geometry (Equiv.swap 0 2) (fun _ => false)).1
      have cs : Continuous (fun U : Cfg => ∑ p ∈ T, (1 - chi (IH U p))) := by
        have hh (p : IP) : Continuous (fun U : Cfg => 1 - chi (IH U p)) := by
          refine continuous_const.sub (p4Q2PZ37AWJ_char_cont.comp ?_)
          unfold p4Q2PZ37AYE_holonomy
          fun_prop
        have allS (s : Finset IP) : Continuous (fun U : Cfg => ∑ p ∈ s, (1 - chi (IH U p))) := by
          induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact continuous_const
          | @insert p s hp ih =>
            simp only [Finset.sum_insert hp]
            exact (hh p).add ih
        exact allS T
      exact (cw.sub continuous_const).div (continuous_const.mul cs).rexp (fun _ => (Real.exp_pos _).ne')
    have loc : Local S F := by
      intro U V h
      have eq : LoopF (Spatial U) = LoopF (Spatial V) := by
        have e (k : Fin 4) : U (E k) = V (E k) :=
          h (E k) (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem E (Finset.mem_univ k))))
        have eq' : (fun k => U (E k)) = (fun k => V (E k)) := funext e
        exact (face U).trans ((congrArg Four eq').trans (face V).symm)
      have he (p : IP) (hp : p ∈ T) : IH U p = IH V p := by
        have hk (k : Fin 4) : U (IR p k) = V (IR p k) := h (IR p k) (Finset.mem_union.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image_of_mem (IR p) (Finset.mem_univ k)⟩)))
        unfold p4Q2PZ37AYE_holonomy
        simp only [hk]
      have hs : (∑ p ∈ T, (1 - chi (IH U p))) = ∑ p ∈ T, (1 - chi (IH V p)) :=
        Finset.sum_congr rfl (fun p hp => by rw [he p hp])
      unfold F
      exact congrArg₂ (fun w t : ℝ => (w - (Mom b / Mass b)^4 * m) / Real.exp (-b*t)) eq hs
    have neg (e : IE) (he : e ∈ S) : ¬Pos e := by
      rcases Finset.mem_union.mp he with he|he
      · obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp he
        exact front k
      · obtain ⟨p,hp,hk⟩ := Finset.mem_biUnion.mp he
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hk
        exact past p hp k
    exact reflect S neg F hc loc
  obtain ⟨_,_,_,fix,face,_⟩ := p4Q2PZ37BDJ_geometry
  have neg (k : Fin 4) : ¬Pos (Edge k) :=
    fun h => h.elim (not_lt_of_ge (fix k).1.le) (fun q => (fix k).2.1 q.2)
  exact build Edge neg face Rest p4Q2PZ37BDJ_past

theorem p4Q2PZ37BDJ_moment (b m : ℝ) (g : Obs)
    (hg : ∀ U, g (Theta U) = (LoopF (Spatial U) - (Mom b / Mass b)^4 * m) / Back b U) :
    ∃ (z : Cfg → ℝ) (M : ℝ), 0 < M ∧ (∀ U, 0 < z U ∧ z U ≤ M) ∧
    ∀ U, Cond b BoxE (fun V => g (Theta V)) U =
      (Mom b)^4 * (LoopF (Spatial (NextSlice U)) - m) / z U := by
  letI := p4Q2PZ37AYF_haar_probability BoxE
  let w : Obs := ⟨Wt b BoxE,p4Q2PZ37AYF_weight_cont b BoxE⟩
  let z := fun U : Cfg => ∫ x, w (Patch BoxE U x) ∂DH BoxE
  refine ⟨z,‖w‖+1,by positivity,fun U => ⟨p4Q2PZ37AYF_normalizer_pos b BoxE U,?_⟩,?_⟩
  · have h : Continuous (fun x => w (Patch BoxE U x)) :=
      w.continuous.comp ((p4Q2PZ37AYF_patch_cont BoxE).comp (continuous_const.prodMk continuous_id))
    have hh := integral_mono (μ := DH BoxE)
      (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (‖w‖+1)) (fun x => (le_abs_self _).trans
        (by rw [← Real.norm_eq_abs]; exact (w.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)))
    simpa only [integral_const,probReal_univ,one_smul] using hh
  intro U
  have hm : MeasurePreserving (fun x : ↥BoxE → G => fun i => x (IndexE i))
      (DH BoxE) (Measure.pi (fun _ : Fin 4 => Haar)) := by
    have hin : Function.Injective IndexE :=
      fun _ _ h => p4Q2PZ37BDJ_geometry.1 (congrArg Subtype.val h)
    have hind : iIndepFun (fun q : ↥BoxE => fun V : ↥BoxE → G => V q) (DH BoxE) := by
      unfold p4Q2PZ37AYF_haar
      exact iIndepFun_pi (μ := fun _ : ↥BoxE => Haar)
        (X := fun _ : ↥BoxE => (id : G → G)) (fun _ => measurable_id.aemeasurable)
    have hsub := iIndepFun.precomp hin hind
    have meas (i : Fin 4) : Measurable (fun x : ↥BoxE → G => x (IndexE i)) :=
      measurable_pi_apply (IndexE i)
    refine ⟨measurable_pi_lambda _ meas,?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin 4 => (meas i).aemeasurable)).mp hsub]
    unfold p4Q2PZ37AYF_haar
    congr 1
    funext i
    change (Measure.pi (fun _ : ↥BoxE => Haar)).map (Function.eval (IndexE i)) = Haar
    rw [Measure.pi_map_eval]
    simp
  let F := fun u : Fin 4 → G => Block b (Trans U) u * (Four u - (Mom b / Mass b)^4 * m)
  have hc : Continuous F := by
    have ht := (p4Q2PZ37BDJ_char b).1
    have hchi := p4Q2PZ37AWJ_char_cont
    unfold F
    fun_prop
  have hh := integral_map_of_stronglyMeasurable (μ := DH BoxE) hm.measurable hc.stronglyMeasurable
  rw [hm.map_eq] at hh
  unfold p4Q2PZ37AYF_conditional
  refine congrArg (fun t : ℝ => t / z U) ?_
  unfold p4Q2PZ37AYF_average
  have finalEq : (∫ u, F u ∂Measure.pi (fun _ : Fin 4 => Haar)) =
      (Mom b)^4 * (LoopF (Spatial (NextSlice U)) - m) :=
    (p4Q2PZ37BDJ_four b (Trans U) m).trans (congrArg (fun t : ℝ => (Mom b)^4 * (t-m))
      (p4Q2PZ37BDJ_transport U (fun _ => 1)).1)
  refine Eq.trans ?_ (hh.symm.trans finalEq)
  apply integral_congr_ae
  filter_upwards [] with x
  have cancel (a w c f : ℝ) (v t u y : Fin 4 → G)
      (hc : c ≠ 0) (ha : a = (f - (Mom b / Mass b)^4 * m) / c)
      (hw : w = c * Block b v t) (hf : f = Four t) (hv : v = u) (ht : t = y) :
      a * w = Block b u y * (Four y - (Mom b / Mass b)^4 * m) := by
    subst v
    subst t
    rw [ha,hw,hf,← mul_assoc,div_mul_cancel₀ _ hc,mul_comm]
  have transport := p4Q2PZ37BDJ_transport U x
  exact cancel (g (Theta (Patch BoxE U x))) (Wt b BoxE (Patch BoxE U x))
    (Back b (Patch BoxE U x)) (LoopF (Spatial (Patch BoxE U x)))
    (Trans (Patch BoxE U x)) (fun k => Patch BoxE U x (Edge k))
    (Trans U) (fun k => x (IndexE k))
    (Real.exp_pos _).ne' (hg (Patch BoxE U x)) (p4Q2PZ37BDJ_weight b (Patch BoxE U x))
    (p4Q2PZ37BDJ_geometry.2.2.2.2.1 (Patch BoxE U x)) transport.2.1
    (funext transport.2.2.2)

theorem p4Q2PZ37BDJ_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      Law beta μ ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
      DenseRange j ∧ A.adjoint = A ∧ a.val = 1 ∧ A (j a) = j a ∧
      (∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) ∧ (∀ z : K, (B z).val = A z.val) ∧
      B.adjoint = B ∧ ‖B‖ ≤ Real.exp (-(7/23040 : ℝ)) ∧ (B^2).IsPositive ∧
      (B^2).ker = B.ker ∧ closure LogDomain(B^2) = ((B^2).kerᗮ : Set K) ∧
      ((∃ x : K, x ≠ 0 ∧ x ∈ LogDomain(B^2)) ↔ B ≠ 0) ∧
      (∀ U, f.val U = Cent(μ) (Spatial U)) ∧ (∀ U, f.val (Theta U) = f.val U) ∧
      (∫ U, f.val U ∂μ) = 0 ∧ (0 < ∫ U, (f.val (NextSlice U))^2 ∂μ) ∧
      0 ≤ Ctwo μ f.val ∧ (beta = 0 → Ctwo μ f.val = 0 ∧ B = 0) ∧
      (0 < Ctwo μ f.val ↔ beta ≠ 0) ∧ (B ≠ 0 ↔ beta ≠ 0) ∧
      ((∃ x : K, x ≠ 0 ∧ x ∈ LogDomain(B^2)) ↔ beta ≠ 0) := by
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,hk,cl,
    ex,hu,hr,hz,hv,nn,_,zero,lift⟩ := p4Q2PZ37BDI_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : CompleteSpace K := ck
  have strict (hn : beta ≠ 0) : 0 < Ctwo μ f.val := by
    let m : ℝ := ∫ U, LoopF U ∂μ
    obtain ⟨u,hg⟩ := p4Q2PZ37BDJ_test beta m D hd
    obtain ⟨z,M,hm,hh,eq⟩ := p4Q2PZ37BDJ_moment beta m u.val hg
    refine p4Q2PZ37BDI_strict beta hb μ hi D hd f hr hv BoxE u (Mom beta) M z
      (p4Q2PZ37BDJ_sign beta hn).2 hm hh ?_ ?_
    · intro U x
      rw [hu,hu]
      exact congrArg (fun t : ℝ => t - m) (p4Q2PZ37BDJ_transport U x).2.2.1
    · intro U
      rw [hu]
      exact eq U
  have iffB : B ≠ 0 ↔ beta ≠ 0 :=
    ⟨fun h he => h (zero he).2.1,fun h => (lift (strict h)).2.1⟩
  exact ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,hk,cl,
    ex,hu,hr,hz,hv,nn,fun h => ⟨(zero h).1,(zero h).2.1⟩,
    ⟨fun h => (lift h).1,strict⟩,iffB,ex.trans iffB⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_char
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_sign
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_twirl
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_link
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_fubini
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_geometry
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_past
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_transport
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_test
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_moment
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDJ_joint
