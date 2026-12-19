import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSTransferKernelLogDomainV5_PZ37BDH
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
local instance bdiProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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
set_option quotPrecheck true

theorem p4Q2PZ37BDI_dlr (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : Law beta μ) (E : Finset IE) (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ U, f U ∂μ) = ∫ U, Cond beta E f U ∂μ := by
  have h := (p4Q2PZ37BBZ_integrate beta E μ f (by
    rw [hi E]
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2
  rw [hi E] at h
  refine h.trans (integral_congr_ae (Eventually.of_forall fun U => ?_))
  exact p4Q2PZ37AYY_single_expectation beta E U f hf

theorem p4Q2PZ37BDI_zero (E : Finset IE) (f : Cfg → ℝ) (hf : Local E f) (U : Cfg) :
    Cond 0 E f U = Cond 0 E f 1 := by
  have h (x : E → G) : f (Patch E U x) = f (Patch E 1 x) := by
    refine hf (Patch E U x) (Patch E 1 x) ?_
    intro e he
    simp only [p4Q2PZ37AYF_patch,dif_pos he]
  unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYF_average p4Q2PZ37AYF_weight
  simp only [neg_zero,zero_mul,Real.exp_zero,mul_one,h]

theorem p4Q2PZ37BDI_independent (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : Law 0 μ) (E : Finset IE) (f g : Cfg → ℝ) (hf : Continuous f)
    (hg : Continuous g) (hl : Local E f)
    (out : ∀ U : Cfg, ∀ x : E → G, g (Patch E U x) = g U) :
    (∫ U, f U * g U ∂μ) = (∫ U, f U ∂μ) * ∫ U, g U ∂μ := by
  rw [p4Q2PZ37BDI_dlr 0 μ hi E (fun U => f U * g U) (hf.mul hg),p4Q2PZ37BDI_dlr 0 μ hi E f hf]
  simp_rw [fun U => p4Q2PZ37BDC_factor 0 E f g U out,p4Q2PZ37BDI_zero E f hl]
  rw [integral_const_mul,integral_const,probReal_univ,one_smul]

theorem p4Q2PZ37BDI_separated (E : Finset IE) (front : ∀ e ∈ E, Front e)
    (f : Obs) (hf : Local E f) :
    Local (Mirror E) (fun U => f (Theta U)) ∧
    ∀ U : Cfg, ∀ x : Mirror E → G,
      f (Tr (-Axis 0 2) (Patch (Mirror E) U x)) = f (Tr (-Axis 0 2) U) := by
  constructor
  · intro U V h
    refine hf (Theta U) (Theta V) ?_
    intro e he
    have hh := h _ (Finset.mem_image_of_mem FlipE he)
    change (if TimeBit e.2 = true then (U (FlipE e))⁻¹ else U (FlipE e)) =
      (if TimeBit e.2 = true then (V (FlipE e))⁻¹ else V (FlipE e))
    rw [hh]
  · intro U x
    refine hf (Tr (-Axis 0 2) (Patch (Mirror E) U x)) (Tr (-Axis 0 2) U) ?_
    intro e he
    let v := ShiftE (-(-Axis 0 2)) e
    have hp : Pos v := by
      left
      have ht := front e he
      change 0 ≤ e.1 0 at ht
      simp [v]
      omega
    have hn : v ∉ Mirror E := by
      intro hv
      obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp hv
      have ha := (p4Q2PZ37BDC_half v).1 hp
      rw [← eq,p4Q2PZ37BDC_reflect.1 w] at ha
      exact ha (front w hw)
    change Patch (Mirror E) U x v = U v
    simp only [p4Q2PZ37AYF_patch,dif_neg hn]

theorem p4Q2PZ37BDI_translate (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : Law beta μ)
    (a : Site) (f : Cfg → ℝ) (hf : Continuous f) :
    (∫ U, f (Tr a U) ∂μ) = ∫ U, f U ∂μ := by
  have hm := p4Q2PZ37BCX_invariant beta hb μ hi a
  have h := integral_map_of_stronglyMeasurable (μ := μ) hm.measurable hf.stronglyMeasurable
  rw [hm.map_eq] at h
  exact h.symm

theorem p4Q2PZ37BDI_vanish (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : Law 0 μ) (E : Finset IE) (front : ∀ e ∈ E, Front e)
    (f : Obs) (hf : Local E f) (hz : (∫ U, f U ∂μ) = 0) :
    (∫ U, f (Theta U) * f (Tr (-Axis 0 2) U) ∂μ) = 0 := by
  obtain ⟨hl,ho⟩ := p4Q2PZ37BDI_separated E front f hf
  rw [p4Q2PZ37BDI_independent μ hi (Mirror E) (fun U => f (Theta U))
    (fun U => f (Tr (-Axis 0 2) U)) (f.continuous.comp p4Q2PZ37BDC_reflect.2.2)
    (f.continuous.comp (p4Q2PZ37BCX_shift _).1) hl ho,
    p4Q2PZ37BDI_translate 0 (by norm_num) μ hi (-Axis 0 2) f f.continuous,hz,mul_zero]

theorem p4Q2PZ37BDI_spatial (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : Law beta μ) :
    ∃ f : Obs, (∀ U, f U = Cent(μ) (Spatial U)) ∧
      (∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f) ∧
      (∀ U, f (Theta U) = f U) ∧ (∫ U, f U ∂μ) = 0 ∧
      0 < ∫ U, (f (NextSlice U))^2 ∂μ := by
  obtain ⟨ν,hp,_,_,hj,_,_,_,_,_,_,_,_,center,_⟩ := p4Q2PZ37BDA_joint beta hb
  letI : IsProbabilityMeasure ν := hp
  have he := p4Q2PZ37BDG_measure beta hb μ ν hi hj
  subst ν
  obtain ⟨_,⟨_,hv,_⟩,_⟩ := center
  obtain ⟨f,hf,hl,hr,h0,hp'⟩ := p4Q2PZ37BDD_spatial beta hb μ hi hv
  refine ⟨f,hf,hl,hr,by simpa using h0,?_⟩
  rw [p4Q2PZ37BDI_translate beta hb μ hi (-Axis 0 1) (fun U => (f U)^2) (f.continuous.pow 2)]
  simpa only [hr,← pow_two] using hp'

theorem p4Q2PZ37BDI_detect {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H) (dj : DenseRange j)
    (A : H →L[ℝ] H) (adj : A.adjoint = A) (x : D) :
    0 ≤ ⟪j x,(A^2) (j x)⟫_ℝ ∧
    (0 < ⟪j x,(A^2) (j x)⟫_ℝ ↔ ∃ g : D, ⟪j g,A (j x)⟫_ℝ ≠ 0) := by
  rw [(p4Q2PZ37BDH_square A adj).2.2]
  refine ⟨sq_nonneg _,?_⟩
  constructor
  · intro hp
    by_contra! h
    have hz : A (j x) = 0 := by
      refine p4Q2PZ37BCB_separate j dj _ _ ?_
      intro g
      rw [real_inner_comm,h g,inner_zero_left]
    simp [hz] at hp
  · rintro ⟨g,hg⟩
    have hn : A (j x) ≠ 0 := by
      intro h
      exact hg (by rw [h,inner_zero_right])
    exact pow_pos (norm_pos_iff.mpr hn) 2

theorem p4Q2PZ37BDI_mixed (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : Law beta μ)
    (D : Submodule ℝ Obs) (hd : ∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f)
    (f : D) (hr : ∀ U, f.val (Theta U) = f.val U) :
    0 ≤ Ctwo μ f.val ∧ (0 < Ctwo μ f.val ↔
      ∃ g : D, (∫ U, g.val (Theta U) * f.val (NextSlice U) ∂μ) ≠ 0) := by
  obtain ⟨ν,hp,L,H,hg,ii,cc,j,A,_,_,_,hj,hl,dj,_,adj,_,_,_,_,_,_,_,_,_,_,mat,_⟩ :=
    p4Q2PZ37BDG_joint beta hb
  letI : IsProbabilityMeasure ν := hp
  letI : NormedAddCommGroup H := hg
  letI : InnerProductSpace ℝ H := ii
  letI : CompleteSpace H := cc
  have he := p4Q2PZ37BDG_measure beta hb μ ν hi hj
  subst ν
  have eq : L = D := SetLike.ext fun u => (hl u).trans (hd u).symm
  subst L
  have h := p4Q2PZ37BDI_detect D j dj A adj f
  have step (g : D) := mat g f 1
  simp only [pow_one] at step
  simp only [mat f f 2,hr,step] at h
  exact h

theorem p4Q2PZ37BDI_lower (beta : ℝ) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : Law beta μ) (E : Finset IE) (g y : Cfg → ℝ) (hg : Continuous g) (hy : Continuous y)
    (out : ∀ U : Cfg, ∀ x : E → G, y (Patch E U x) = y U)
    (c : ℝ) (bound : ∀ U, c * (y U)^2 ≤ Cond beta E g U * y U) :
    c * (∫ U, (y U)^2 ∂μ) ≤ ∫ U, g U * y U ∂μ := by
  rw [p4Q2PZ37BDI_dlr beta μ hi E (fun U => g U * y U) (hg.mul hy),← integral_const_mul]
  simp_rw [fun U => p4Q2PZ37BDC_factor beta E g y U out]
  have hc := p4Q2PZ37AYF_conditional_cont beta E g hg
  exact integral_mono ((continuous_const.mul (hy.pow 2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((hc.mul hy).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) bound

theorem p4Q2PZ37BDI_four (r : ℝ) (hr : r ≠ 0) (M : ℝ) (hm : 0 < M)
    (z y : ℝ) (hz : 0 < z) (hu : z ≤ M) :
    (r^4 / M) * y^2 ≤ (r^4 * y / z) * y ∧ 0 < r^4 / M := by
  have hp : 0 < r^4 := by positivity
  refine ⟨?_,div_pos hp hm⟩
  calc
    _ ≤ (r^4 / z) * y^2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hp.le hz hu) (sq_nonneg _)
    _ = _ := by ring

theorem p4Q2PZ37BDI_strict (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : Law beta μ)
    (D : Submodule ℝ Obs) (hd : ∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f)
    (f : D) (hr : ∀ U, f.val (Theta U) = f.val U)
    (hv : 0 < ∫ U, (f.val (NextSlice U))^2 ∂μ)
    (E : Finset IE) (g : D) (r M : ℝ) (z : Cfg → ℝ)
    (hn : r ≠ 0) (hm : 0 < M) (hz : ∀ U, 0 < z U ∧ z U ≤ M)
    (out : ∀ U : Cfg, ∀ x : E → G, f.val (NextSlice (Patch E U x)) = f.val (NextSlice U))
    (moment : ∀ U, Cond beta E (fun V => g.val (Theta V)) U = r^4 * f.val (NextSlice U) / z U) :
    0 < Ctwo μ f.val := by
  refine (p4Q2PZ37BDI_mixed beta hb μ hi D hd f hr).2.mpr ⟨g,ne_of_gt ?_⟩
  have hp : 0 < r^4 / M := by positivity
  refine lt_of_lt_of_le (mul_pos hp hv) (p4Q2PZ37BDI_lower beta μ hi E
    (fun U => g.val (Theta U)) (fun U => f.val (NextSlice U))
    (g.val.continuous.comp p4Q2PZ37BDC_reflect.2.2)
    (f.val.continuous.comp (p4Q2PZ37BCX_shift _).1) out _ ?_)
  intro U
  rw [moment U]
  exact (p4Q2PZ37BDI_four r hn M hm _ _ (hz U).1 (hz U).2).1

theorem p4Q2PZ37BDI_collapse (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : Law 0 μ)
    (D : Submodule ℝ Obs) (hd : ∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H) (ad : B.adjoint = B) (hn : ‖B‖ ≤ 1)
    (test : B ≠ 0 ↔ ∃ f : D, (∫ U, f.val U ∂μ) = 0 ∧
      0 < ∫ U, f.val (Theta U) * f.val (Tr (-Axis 0 2) U) ∂μ) :
    B = 0 ∧ ¬ ∃ x : H, x ≠ 0 ∧ x ∈ LogDomain(B^2) := by
  have h : B = 0 := by
    by_contra he
    obtain ⟨f,hz,hp⟩ := test.mp he
    obtain ⟨E,front,hl⟩ := (hd f.val).mp f.property
    exact (ne_of_gt hp) (p4Q2PZ37BDI_vanish μ hi E front f.val hl hz)
  exact ⟨h,fun hx => (p4Q2PZ37BDH_exists B ad hn).mp hx h⟩

theorem p4Q2PZ37BDI_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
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
      0 ≤ Ctwo μ f.val ∧ (0 < Ctwo μ f.val ↔
        ∃ g : D, (∫ U, g.val (Theta U) * f.val (NextSlice U) ∂μ) ≠ 0) ∧
      (beta = 0 → Ctwo μ f.val = 0 ∧ B = 0 ∧ ¬ ∃ x : K, x ≠ 0 ∧ x ∈ LogDomain(B^2)) ∧
      (0 < Ctwo μ f.val → beta ≠ 0 ∧ B ≠ 0 ∧ ∃ x : K, x ≠ 0 ∧ x ∈ LogDomain(B^2)) := by
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,_,hk,
    _,_,_,cl,_,ex,test⟩ := p4Q2PZ37BDH_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : CompleteSpace K := ck
  obtain ⟨u,hu,hl,hr,hz,hv⟩ := p4Q2PZ37BDI_spatial beta hb μ hi
  let f : D := ⟨u,(hd u).mpr hl⟩
  have refl : ∀ U, f.val (Theta U) = f.val U := hr
  have eq : (∫ U, f.val (Theta U) * f.val (Tr (-Axis 0 2) U) ∂μ) = Ctwo μ f.val := by
    simp only [refl]
  have zero (h : beta = 0) : Ctwo μ f.val = 0 := by
    obtain ⟨E,front,loc⟩ := hl
    have hi0 : Law 0 μ := h ▸ hi
    exact eq.symm.trans (p4Q2PZ37BDI_vanish μ hi0 E front f.val loc hz)
  obtain ⟨nn,mix⟩ := p4Q2PZ37BDI_mixed beta hb μ hi D hd f refl
  refine ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,hk,cl,
    ex,hu,hr,hz,hv,nn,mix,fun h => ⟨zero h,?_⟩,fun h => ?_⟩
  · have hi0 : Law 0 μ := h ▸ hi
    exact p4Q2PZ37BDI_collapse μ hi0 D hd B ad
      (b.trans (Real.exp_le_one_iff.mpr (by norm_num))) test
  · have hne := test.mpr ⟨f,hz,eq.symm ▸ h⟩
    exact ⟨fun he => (ne_of_gt h) (zero he),hne,ex.mpr hne⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_dlr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_independent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_separated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_translate
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_vanish
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_spatial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_four
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_strict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_collapse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDI_joint
