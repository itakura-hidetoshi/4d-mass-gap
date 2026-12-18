import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSGibbsCorrelationV5_PZ37BDG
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
local instance bdhProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BDH_square {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (B : E →L[ℝ] E) (ad : B.adjoint = B) :
    (B^2).adjoint = B^2 ∧ (B^2).ker = B.ker ∧
      ∀ x, ⟪x,(B^2) x⟫_ℝ = ‖B x‖ ^ 2 := by
  have hk := B.ker_adjoint_comp_self
  rw [ad] at hk
  rw [pow_two]
  refine ⟨?_,hk,fun x => (p4Q2PZ37BDF_square B ad x).1⟩
  change (B.comp B).adjoint = B.comp B
  rw [ContinuousLinearMap.adjoint_comp,ad]

theorem p4Q2PZ37BDH_split {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (P : E →L[ℝ] E) (ad : P.adjoint = P) :
    IsCompl P.ker P.kerᗮ ∧ P.kerᗮ = P.range.topologicalClosure ∧
      ∀ x, P x ∈ P.kerᗮ := by
  have cl : IsClosed (P.ker : Set E) := isClosed_eq P.continuous continuous_const
  letI : CompleteSpace P.ker := cl.completeSpace_coe
  have h := P.orthogonal_ker
  rw [ad] at h
  refine ⟨Submodule.isCompl_orthogonal_of_hasOrthogonalProjection,h,?_⟩
  intro x
  rw [h]
  exact P.range.le_topologicalClosure ⟨x,rfl⟩

theorem p4Q2PZ37BDH_faithful {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (P : E →L[ℝ] E) (ad : P.adjoint = P) :
    ∃ T : P.kerᗮ →L[ℝ] P.kerᗮ, (∀ x : P.kerᗮ, (T x).val = P x.val) ∧
      Function.Injective T := by
  have hr := (p4Q2PZ37BDH_split P ad).2.2
  let T := (P.comp P.kerᗮ.subtypeL).codRestrict P.kerᗮ (fun x => hr x.val)
  refine ⟨T,fun _ => rfl,?_⟩
  intro x y h
  have he : P x.val = P y.val := congrArg Subtype.val h
  have hz : x.val - y.val ∈ P.ker := by
    change P (x.val - y.val) = 0
    rw [map_sub,he,sub_self]
  have hm : x.val - y.val ∈ P.ker ⊓ P.kerᗮ := ⟨hz,P.kerᗮ.sub_mem x.property y.property⟩
  rw [Submodule.inf_orthogonal_eq_bot,Submodule.mem_bot] at hm
  exact Subtype.ext (sub_eq_zero.mp hm)

theorem p4Q2PZ37BDH_step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (B : E →L[ℝ] E) (ad : B.adjoint = B) (hn : ‖B‖ ≤ 1) (x : E) :
    ‖(B^2) x‖ ^ 2 + ‖x - (B^2) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h : ‖(B^2) x‖ ≤ ‖B x‖ := by
    rw [pow_two,ContinuousLinearMap.mul_apply]
    exact (B.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (one_mul _))
  rw [norm_sub_sq_real,(p4Q2PZ37BDH_square B ad).2.2]
  linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem p4Q2PZ37BDH_dissipation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (step : ∀ x, ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 ≤ ‖x‖ ^ 2) (y : E) :
    Summable (fun n : ℕ => ‖P (((1-P)^n) y)‖ ^ 2) := by
  let R : E →L[ℝ] E := 1-P
  have h (m : ℕ) : (∑ n ∈ Finset.range m, ‖P ((R^n) y)‖ ^ 2) + ‖(R^m) y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,pow_succ' R m,ContinuousLinearMap.mul_apply,add_assoc]
      exact (add_le_add le_rfl (step ((R^m) y))).trans ih
  refine summable_of_sum_range_le (c := ‖y‖ ^ 2) (fun _ => sq_nonneg _) ?_
  intro m
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h m)

theorem p4Q2PZ37BDH_orbit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (y : E) (n : ℕ) :
    ((1-P)^n) (P y) = P (((1-P)^n) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,ih]
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,map_sub]

theorem p4Q2PZ37BDH_weight {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (z : ℕ → E) (hz : Summable (fun n => ‖z n‖ ^ 2)) :
    Summable (fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • z (n+1)) := by
  have hi := Real.summable_nat_pow_inv (p := 2) |>.mpr (by decide)
  refine (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)⁻¹ • z n) 1).mpr ?_
  refine Summable.of_norm_bounded (hi.add hz) ?_
  intro n
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change (n : ℝ)⁻¹ * ‖z n‖ ≤ ((n : ℝ)^2)⁻¹ + ‖z n‖ ^ 2
  rw [← inv_pow]
  nlinarith [sq_nonneg ((n : ℝ)⁻¹ - ‖z n‖)]

theorem p4Q2PZ37BDH_series {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (B : E →L[ℝ] E) (ad : B.adjoint = B) (hn : ‖B‖ ≤ 1) (y : E) :
    (B^2) y ∈ LogDomain(B^2) := by
  let P : E →L[ℝ] E := B^2
  refine p4Q2PZ37BDH_weight (fun n : ℕ => ((1-P)^n) (P y)) ?_
  simp only [p4Q2PZ37BDH_orbit]
  exact p4Q2PZ37BDH_dissipation (B^2) (p4Q2PZ37BDH_step B ad hn) y

theorem p4Q2PZ37BDH_orthogonal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (P : E →L[ℝ] E) (ad : P.adjoint = P) :
    LogDomain(P) ⊆ (P.kerᗮ : Set E) := by
  intro x hx
  change ∀ u ∈ P.ker, ⟪u,x⟫_ℝ = 0
  intro u hu
  change P u = 0 at hu
  have hz (z : E) : ⟪u,P z⟫_ℝ = 0 := by
    have h := ContinuousLinearMap.adjoint_inner_left P z u
    rw [ad,hu,inner_zero_left] at h
    exact h.symm
  have h (n : ℕ) : ⟪u,((1-P)^n) x⟫_ℝ = ⟪u,x⟫_ℝ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply,inner_sub_right,hz,sub_zero,ih]
  by_contra hn
  change Summable (fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • (((1-P)^(n+1)) x)) at hx
  have hm := (innerSL ℝ u).summable hx
  apply Real.not_summable_natCast_inv
  refine (summable_nat_add_iff 1).mp ?_
  refine (hm.mul_right (⟪u,x⟫_ℝ)⁻¹).congr ?_
  intro n
  change ⟪u,(((n+1 : ℕ) : ℝ)⁻¹) • (((1-P)^(n+1)) x)⟫_ℝ * (⟪u,x⟫_ℝ)⁻¹ = _
  rw [real_inner_smul_right,h,mul_assoc,mul_inv_cancel₀ hn,mul_one]

theorem p4Q2PZ37BDH_closure {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (B : E →L[ℝ] E) (ad : B.adjoint = B) (hn : ‖B‖ ≤ 1) :
    closure LogDomain(B^2) = ((B^2).kerᗮ : Set E) := by
  have a := (p4Q2PZ37BDH_square B ad).1
  refine Set.Subset.antisymm (closure_minimal (p4Q2PZ37BDH_orthogonal _ a)
    (B^2).ker.isClosed_orthogonal) ?_
  rw [(p4Q2PZ37BDH_split _ a).2.1]
  change closure (Set.range (fun z : E => (B^2) z)) ⊆ _
  apply closure_mono
  rintro _ ⟨y,rfl⟩
  exact p4Q2PZ37BDH_series B ad hn y

theorem p4Q2PZ37BDH_exists {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (B : E →L[ℝ] E) (ad : B.adjoint = B) (hn : ‖B‖ ≤ 1) :
    (∃ x : E, x ≠ 0 ∧ x ∈ LogDomain(B^2)) ↔ B ≠ 0 := by
  constructor
  · rintro ⟨x,hx,h⟩ hb
    have hm : x ∈ (B^2).kerᗮ := p4Q2PZ37BDH_orthogonal _ (p4Q2PZ37BDH_square B ad).1 h
    have hk : x ∈ (B^2).ker := by rw [hb]; simp
    exact hx ((inner_self_eq_zero (𝕜 := ℝ)).mp (hm x hk))
  · intro hb
    by_contra h
    apply hb
    apply ContinuousLinearMap.ext
    intro y
    have he : (B^2) y = 0 := by
      by_contra hy
      exact h ⟨_,hy,p4Q2PZ37BDH_series B ad hn y⟩
    have hk : y ∈ (B^2).ker := he
    rw [(p4Q2PZ37BDH_square B ad).2.1] at hk
    exact hk

theorem p4Q2PZ37BDH_detect {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (B : E →L[ℝ] E) (ad : B.adjoint = B) (s : Set E) (hd : Dense s) :
    B ≠ 0 ↔ ∃ z ∈ s, 0 < ⟪z,(B^2) z⟫_ℝ := by
  have h := (p4Q2PZ37BDH_square B ad).2.2
  constructor
  · intro hb
    by_contra he
    apply hb
    apply ContinuousLinearMap.ext
    intro y
    have hc : IsClosed {z : E | B z = 0} := isClosed_eq B.continuous continuous_const
    refine closure_minimal ?_ hc (hd y)
    intro z hz
    change B z = 0
    by_contra hn
    exact he ⟨z,hz,by rw [h]; exact pow_pos (norm_pos_iff.mpr hn) 2⟩
  · rintro ⟨z,_,hz⟩ hb
    rw [h,hb] at hz
    simp at hz

theorem p4Q2PZ37BDH_local {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [CompleteSpace K] (A : E →L[ℝ] E) (B : K →L[ℝ] K)
    (ad : B.adjoint = B) (act : ∀ z : K, (B z).val = A z.val)
    {X : Type} (j : X → E) (v : E) (mem : ∀ y, y ∈ K ↔ ⟪v,y⟫_ℝ = 0)
    (hd : Dense {z : K | ∃ f, j f = z.val ∧ ⟪v,j f⟫_ℝ = 0}) :
    B ≠ 0 ↔ ∃ f, ⟪v,j f⟫_ℝ = 0 ∧ 0 < ⟪j f,(A^2) (j f)⟫_ℝ := by
  have pair (z : K) : ⟪z,(B^2) z⟫_ℝ = ⟪z.val,(A^2) z.val⟫_ℝ := by
    rw [pow_two,pow_two,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
    change ⟪z.val,(B (B z)).val⟫_ℝ = _
    rw [act,act]
  rw [p4Q2PZ37BDH_detect B ad _ hd]
  constructor
  · rintro ⟨z,⟨f,hf,h0⟩,hp⟩
    exact ⟨f,h0,by rw [hf,← pair]; exact hp⟩
  · rintro ⟨f,h0,hp⟩
    exact ⟨⟨j f,(mem _).mpr h0⟩,⟨f,rfl,h0⟩,by rw [pair]; exact hp⟩

theorem p4Q2PZ37BDH_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K),
      (∀ F : Finset IE, p4Q2PZ37AYY_singleKernel beta F ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f) ∧
      DenseRange j ∧ A.adjoint = A ∧ a.val = 1 ∧ A (j a) = j a ∧
      (∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) ∧ (∀ z : K, (B z).val = A z.val) ∧
      B.adjoint = B ∧ ‖B‖ ≤ Real.exp (-(7/23040 : ℝ)) ∧ (B^2).IsPositive ∧
      ‖B^2‖ ≤ Real.exp (-2*(7/23040 : ℝ)) ∧ (B^2).ker = B.ker ∧
      IsCompl (B^2).ker (B^2).kerᗮ ∧ (B^2).kerᗮ = (B^2).range.topologicalClosure ∧
      (∃ T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ, (∀ x : (B^2).kerᗮ, (T x).val = (B^2) x.val) ∧
        Function.Injective T) ∧
      closure LogDomain(B^2) = ((B^2).kerᗮ : Set K) ∧
      (∀ y : K, (B^2) y ∈ LogDomain(B^2)) ∧
      ((∃ x : K, x ≠ 0 ∧ x ∈ LogDomain(B^2)) ↔ B ≠ 0) ∧
      (B ≠ 0 ↔ ∃ f : D, (∫ U, f.val U ∂μ) = 0 ∧
        0 < ∫ U, f.val (Theta U) * f.val (Tr (-Axis 0 2) U) ∂μ) := by
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,x,K,hi,hd,dj,_,adj,ha,fix,hv,_,_,mem,closed,stable,
    nt,avg,mat,est⟩ := p4Q2PZ37BDG_joint beta hb
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : CompleteSpace K := closed.completeSpace_coe
  letI : Nontrivial K := nt
  obtain ⟨B,act,ad,b⟩ := p4Q2PZ37BDG_restrict j dj a hv K mem A adj stable (7/23040) (by
    intro f hf
    rw [avg] at hf
    obtain ⟨C,h⟩ := est f f
    exact ⟨C,fun n => by simpa only [hf,zero_mul,sub_zero] using h n⟩)
  have hn : ‖B‖ ≤ 1 := b.trans (Real.exp_le_one_iff.mpr (by norm_num))
  obtain ⟨pos,b2,_⟩ := p4Q2PZ37BDG_transfer B ad _ b
  obtain ⟨ap,hk,_⟩ := p4Q2PZ37BDH_square B ad
  obtain ⟨split,hr,_⟩ := p4Q2PZ37BDH_split _ ap
  refine ⟨μ,hp,D,H,g,i,c,j,A,a,K,inferInstance,nt,B,hi,hd,dj,adj,ha,fix,mem,act,ad,b,pos,b2,
    hk,split,hr,p4Q2PZ37BDH_faithful _ ap,p4Q2PZ37BDH_closure B ad hn,
    p4Q2PZ37BDH_series B ad hn,p4Q2PZ37BDH_exists B ad hn,?_⟩
  rw [p4Q2PZ37BDH_local K A B ad act j (j a) mem (p4Q2PZ37BDG_dense j dj a hv K mem)]
  simp only [avg,mat]

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_split
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_faithful
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_dissipation
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_weight
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_orthogonal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_closure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_exists
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDH_joint
