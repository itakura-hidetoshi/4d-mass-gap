import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralLogTransferRecoveryV5_PZ37BDN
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

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

open scoped Polynomial
open Polynomial
local notation "UnitSeg" => Set.Icc (0 : ℝ) 1
set_option quotPrecheck false
local notation "LogDomain(" P ")" =>
  (let T := P; {x | Summable (fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • (((1-T)^(n+1)) x))})
set_option quotPrecheck true
set_option quotPrecheck false
local notation "Terms(" T "," x ")" =>
  (let R := 1-T; fun n : ℕ => (((n+1 : ℕ) : ℝ)⁻¹) • ((R^(n+1)) x))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "IdSeg" => (⟨fun t => t.val,continuous_subtype_val⟩ : C(UnitSeg,ℝ))
local notation "ResFn" => (fun t : ℝ => if t = 0 then (0:ℝ) else 2/(2-Real.log t))
local notation "ExpFn" => (fun s : ℝ => if s = 0 then (0:ℝ) else Real.exp (2-2/s))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "Wlog" => (⟨fun t : UnitSeg => Real.negMulLog t.val / 2,
  (Real.continuous_negMulLog.comp continuous_subtype_val).div_const 2⟩ : C(UnitSeg,ℝ))
set_option quotPrecheck true
set_option quotPrecheck false
local notation "PairOS" => (fun x y => Prod.fst x * Prod.fst y + ⟪Prod.snd x,Prod.snd y⟫_ℝ)
local notation "Full(" V "," L ")" =>
  (fun x y => Prod.fst y = (0:ℝ) ∧ ∃ u : V, u.val = Prod.snd x ∧ L u = Prod.snd y)
local notation "Resol(" V "," L "," E "," t ")" =>
  (∃ R : (ℝ × E) →L[ℝ] (ℝ × E), ∀ z x, R z = x ↔ Full(V,L) x (z + t • x))
set_option quotPrecheck true

theorem p4Q2PZ37BDO_domain {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (dv : Dense (V : Set E)) :
    ∃ J F : (ℝ × V) →ₗ[ℝ] (ℝ × E), DenseRange J ∧ Function.Injective J ∧
      (∀ u, J u = (u.1,u.2.val)) ∧ (∀ u, F u = (0,L u.2)) ∧
      ∀ x y : ℝ × E, Full(V,L) x y ↔ ∃ u, J u = x ∧ F u = y := by
  let J := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap V.subtype
  let F := (0 : ℝ →ₗ[ℝ] ℝ).prodMap L
  refine ⟨J,F,?_,?_,fun _ => rfl,fun _ => rfl,?_⟩
  · intro x
    have h : Continuous (fun z : E => (x.1,z)) := by fun_prop
    have sub : (V : Set E) ⊆ (fun z : E => (x.1,z)) ⁻¹' closure (Set.range J) := by
      intro z hz
      exact subset_closure (show (x.1,z) ∈ Set.range J from ⟨(x.1,⟨z,hz⟩),rfl⟩)
    exact closure_minimal sub (isClosed_closure.preimage h) (dv x.2)
  · intro u v h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (Subtype.ext h2)
  · intro x y
    constructor
    · rintro ⟨h,u,hu,lu⟩
      exact ⟨(x.1,u),Prod.ext rfl hu,Prod.ext h.symm lu⟩
    · rintro ⟨u,rfl,rfl⟩
      exact ⟨rfl,u.2,rfl,rfl⟩

theorem p4Q2PZ37BDO_adjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (sa : ∀ x y : E, (∃ u : V, u.val = x ∧ L u = y) ↔
      ∀ v : V, ⟪L v,x⟫_ℝ = ⟪v.val,y⟫_ℝ) :
    ∀ x y : ℝ × E, Full(V,L) x y ↔ ∀ u v : ℝ × E, Full(V,L) u v →
      PairOS v x = PairOS u y := by
  intro x y
  change (y.1 = 0 ∧ ∃ u : V, u.val = x.2 ∧ L u = y.2) ↔ _
  rw [sa]
  constructor
  · rintro ⟨hy,h⟩ u v ⟨hv,w,hw,lw⟩
    simp only [hv,hy,zero_mul,mul_zero,← hw,← lw,h w]
  · intro h
    constructor
    · have e := h (1,0) (0,0) ⟨rfl,0,rfl,map_zero L⟩
      simpa using e.symm
    · intro w
      simpa using h (0,w.val) (0,L w) ⟨rfl,w,rfl,rfl⟩

theorem p4Q2PZ37BDO_closed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (cl : IsClosed {p : E × E | ∃ u : V, u.val = p.1 ∧ L u = p.2}) :
    IsClosed {p : (ℝ × E) × (ℝ × E) | Full(V,L) p.1 p.2} := by
  exact (isClosed_eq (show Continuous (fun p : (ℝ × E) × (ℝ × E) => p.2.1) by fun_prop)
    (continuous_const (y := (0:ℝ)))).inter
    (cl.preimage (show Continuous (fun p : (ℝ × E) × (ℝ × E) => (p.1.2,p.2.2)) by fun_prop))

theorem p4Q2PZ37BDO_vacuum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (c : ℝ) (hc : 0 < c) (co : ∀ u : V, c * ‖u.val‖^2 ≤ ⟪u.val,L u⟫_ℝ) :
    (∀ x y : ℝ × E, Full(V,L) x y → c * ‖x.2‖^2 ≤ PairOS x y) ∧
    (∀ x : ℝ × E, Full(V,L) x (0 : ℝ × E) ↔ ∃ r : ℝ, x = r • ((1,0) : ℝ × E)) := by
  constructor
  · rintro x y ⟨hy,u,hu,lu⟩
    simp only [hy,mul_zero,zero_add,← hu,← lu]
    exact co u
  intro x
  constructor
  · rintro ⟨_,u,hu,lu⟩
    change L u = 0 at lu
    have h := co u
    rw [lu,inner_zero_right] at h
    have e : u.val = 0 := by
      by_contra hn
      exact (not_lt.mpr h) (mul_pos hc (pow_pos (norm_pos_iff.mpr hn) 2))
    exact ⟨x.1,Prod.ext (by simp) (by simp [← hu,e])⟩
  · rintro ⟨r,rfl⟩
    exact ⟨rfl,0,by simp,map_zero L⟩

theorem p4Q2PZ37BDO_inverse {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (t : ℝ) (ht : t ≠ 0) (R : E →L[ℝ] E)
    (hr : ∀ z x, R z = x ↔ ∃ u : V, u.val = x ∧ L u = z + t • x) :
    Resol(V,L,E,t) := by
  let S : ℝ →L[ℝ] ℝ := (-t⁻¹) • ContinuousLinearMap.id ℝ ℝ
  refine ⟨S.prodMap R,fun z x => ?_⟩
  change ((-t⁻¹ * z.1,R z.2) = x) ↔ (z.1 + t*x.1 = 0 ∧ ∃ u : V, u.val = x.2 ∧ L u = z.2 + t • x.2)
  rw [Prod.ext_iff]
  change (-t⁻¹ * z.1 = x.1 ∧ R z.2 = x.2) ↔ _
  rw [hr]
  refine and_congr ?_ Iff.rfl
  rw [← mul_right_inj' ht,← mul_assoc,mul_neg,mul_inv_cancel₀ ht]
  constructor <;> intro h <;> linarith

theorem p4Q2PZ37BDO_spectrum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (c : ℝ) (res : ∀ t : ℝ, t < c → ∃ R : E →L[ℝ] E, ‖R‖ ≤ (c-t)⁻¹ ∧
      ∀ z x, R z = x ↔ ∃ u : V, u.val = x ∧ L u = z + t • x) :
    (0:ℝ) ∈ {t : ℝ | ¬ Resol(V,L,E,t)} ∧
    {t : ℝ | ¬ Resol(V,L,E,t)} ⊆ ({0} : Set ℝ) ∪ Set.Ici c := by
  constructor
  · rintro ⟨R,h⟩
    have e := ((h (1,0) (R (1,0))).mp rfl).1
    norm_num at e
  intro t h
  by_cases ht : t = 0
  · exact Or.inl ht
  right
  by_contra hc
  obtain ⟨R,_,hr⟩ := res t (lt_of_not_ge hc)
  exact h (p4Q2PZ37BDO_inverse V L t ht R hr)

set_option quotPrecheck false
local notation "GapOS(" E "," V "," L ")" =>
  ((∃ J F : (ℝ × V) →ₗ[ℝ] (ℝ × E), DenseRange J ∧ Function.Injective J ∧
      (∀ u, J u = (u.1,u.2.val)) ∧ (∀ u, F u = (0,L u.2)) ∧
      ∀ x y : ℝ × E, Full(V,L) x y ↔ ∃ u, J u = x ∧ F u = y) ∧
   IsClosed {p : (ℝ × E) × (ℝ × E) | Full(V,L) p.1 p.2} ∧
   (∀ x y : ℝ × E, Full(V,L) x y ↔ ∀ u v : ℝ × E, Full(V,L) u v → PairOS v x = PairOS u y) ∧
   (∀ x y : ℝ × E, Full(V,L) x y → (7/23040:ℝ) * ‖x.2‖^2 ≤ PairOS x y) ∧
   (∀ x : ℝ × E, Full(V,L) x (0 : ℝ × E) ↔ ∃ r : ℝ, x = r • ((1,0) : ℝ × E)) ∧
   (0:ℝ) ∈ {t : ℝ | ¬ Resol(V,L,E,t)} ∧
   {t : ℝ | ¬ Resol(V,L,E,t)} ⊆ ({0} : Set ℝ) ∪ Set.Ici (7/23040))
set_option quotPrecheck true

theorem p4Q2PZ37BDO_gap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (dv : Dense (V : Set E))
    (sa : ∀ x y : E, (∃ u : V, u.val = x ∧ L u = y) ↔
      ∀ v : V, ⟪L v,x⟫_ℝ = ⟪v.val,y⟫_ℝ)
    (co : ∀ u : V, (7/23040:ℝ) * ‖u.val‖^2 ≤ ⟪u.val,L u⟫_ℝ) :
    GapOS(E,V,L) := by
  obtain ⟨cl,res⟩ := p4Q2PZ37BDL_graph V L sa _ co
  obtain ⟨low,ker⟩ := p4Q2PZ37BDO_vacuum V L _ (by norm_num : (0:ℝ) < 7/23040) co
  exact ⟨p4Q2PZ37BDO_domain V L dv,p4Q2PZ37BDO_closed V L cl,
    p4Q2PZ37BDO_adjoint V L sa,low,ker,p4Q2PZ37BDO_spectrum V L _ res⟩

theorem p4Q2PZ37BDO_embedding {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : E) (hv : ⟪v,v⟫_ℝ = 1)
    (K : Submodule ℝ E) (mem : ∀ y, y ∈ K ↔ ⟪v,y⟫_ℝ = 0)
    (A : E →L[ℝ] E) (fix : A v = v) (B : K →L[ℝ] K) (act : ∀ z : K, (B z).val = A z.val)
    (T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ) (atT : ∀ x : (B^2).kerᗮ, (T x).val = (B^2) x.val) :
    ∃ I : (ℝ × (B^2).kerᗮ) →ₗ[ℝ] E, I (1,0) = v ∧ Function.Injective I ∧
    (∀ x, I x = x.1 • v + x.2.val.val) ∧ (∀ x y, ⟪I x,I y⟫_ℝ = PairOS x y) ∧
    ∀ x, (A^2) (I x) = I (x.1,T x.2) := by
  let I : (ℝ × (B^2).kerᗮ) →ₗ[ℝ] E :=
    { toFun := fun x => x.1 • v + x.2.val.val
      map_add' := by intros; simp [add_smul]; abel
      map_smul' := by intros; simp [smul_add,smul_smul] }
  have ip (x y : ℝ × (B^2).kerᗮ) : ⟪I x,I y⟫_ℝ = PairOS x y := by
    have hz (z : (B^2).kerᗮ) := (mem z.val.val).mp z.val.property
    have he : ⟪x.2.val.val,v⟫_ℝ = 0 := (real_inner_comm _ _).trans (hz _)
    change ⟪x.1 • v + x.2.val.val,y.1 • v + y.2.val.val⟫_ℝ = x.1*y.1 + ⟪x.2.val.val,y.2.val.val⟫_ℝ
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hv,hz,he,
      mul_one,mul_zero,zero_add,add_zero,mul_comm]
  refine ⟨I,by simp [I],?_,fun _ => rfl,ip,?_⟩
  · intro x y h
    have e := congrArg (fun z => ⟪z,I (1,0)⟫_ℝ) h
    change ⟪I x,I (1,0)⟫_ℝ = ⟪I y,I (1,0)⟫_ℝ at e
    rw [ip,ip] at e
    have h1 : x.1 = y.1 := by simpa using e
    change x.1 • v + x.2.val.val = y.1 • v + y.2.val.val at h
    rw [h1] at h
    exact Prod.ext h1 (Subtype.ext (Subtype.ext (add_left_cancel h)))
  · intro x
    change (A^2) (x.1 • v + x.2.val.val) = x.1 • v + (T x.2).val.val
    have sq (z : K) : (B^2) z = B (B z) := by rw [pow_two,ContinuousLinearMap.mul_apply]
    rw [atT,sq,pow_two,ContinuousLinearMap.mul_apply,
      map_add,map_add,map_smul,fix,map_smul,fix,act,act]

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Site" => IntegerHypercubicVertex
local notation "Obs" => C(Cfg, ℝ)
local notation "Local" => p4Q2PZ37AXY_local
local notation "Front" => (fun e : IE => 0 ≤ Prod.fst e 0)
local notation "ShiftE" => (fun (a : Site) (e : IE) =>
  ((Prod.fst e + a, Prod.snd e) : IE))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
set_option quotPrecheck false
local notation "Axis" => (fun (i : Fin 4) (n : ℕ) =>
  (fun j : Fin 4 => if j = i then (n : ℤ) else 0 : Site))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "Law" => (fun (b : ℝ) (μ : Measure Cfg) =>
  ∀ E : Finset IE, p4Q2PZ37AYY_singleKernel b E ∘ₘ μ = μ)
local notation "Ctwo" => (fun (μ : Measure Cfg) (f : Obs) =>
  ∫ U, f U * f (Tr (-Axis 0 2) U) ∂μ)
set_option quotPrecheck true

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2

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
local notation "FlipE" => (Move IdAxes TimeBit)
local notation "Theta" => (Field IdAxes TimeBit)
theorem p4Q2PZ37BDO_witness (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : Law beta μ)
    (D : Submodule ℝ Obs) (hd : ∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) :
    ∃ f : D, (∫ U, f.val U ∂μ) = 0 ∧ 0 < Ctwo μ f.val ∧
      0 < ∫ U, f.val (Theta U) * f.val (Tr (-Axis 0 2) U) ∂μ := by
  obtain ⟨ν,hp,D',H,g,i,c,j,A,a,K,ck,nt,B,f,hj,hd',_,_,_,_,_,_,_,_,_,_,_,_,
    _,hr,hz,_,_,_,strict,_,_⟩ := p4Q2PZ37BDJ_joint beta hb
  letI : IsProbabilityMeasure ν := hp
  have em := p4Q2PZ37BDG_measure beta hb μ ν hi hj
  rw [em]
  refine ⟨⟨f.val,(hd _).mpr ((hd' _).mp f.property)⟩,hz,strict.mpr hn,?_⟩
  change 0 < ∫ U, f.val (Theta U) * f.val (Tr (-Axis 0 2) U) ∂ν
  simp only [hr]
  exact strict.mpr hn

theorem p4Q2PZ37BDO_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      Law beta μ ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
      DenseRange j ∧ A.adjoint = A ∧ a.val = 1 ∧ ⟪j a,j a⟫_ℝ = 1 ∧ A (j a) = j a ∧
      (∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) ∧ (∀ z : K, (B z).val = A z.val) ∧
      B.adjoint = B ∧ ‖B‖ ≤ Real.exp (-(7/23040 : ℝ)) ∧ (B^2).IsPositive ∧
      (B^2).ker = B.ker ∧ 0 < Ctwo μ f.val ∧ Nontrivial (B^2).kerᗮ ∧
      ∃ T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ, (∀ x : (B^2).kerᗮ, (T x).val = (B^2) x.val) ∧
      T.adjoint = T ∧ T.IsPositive ∧ T.ker = ⊥ ∧ Function.Injective T ∧ DenseRange T ∧
      0 < ‖T‖ ∧ ‖T‖ ≤ Real.exp (-(7/11520 : ℝ)) ∧
      ∃ (V : Submodule ℝ (B^2).kerᗮ) (L : V →ₗ[ℝ] (B^2).kerᗮ), (V : Set (B^2).kerᗮ) = LogDomain(T) ∧
      Dense (V : Set (B^2).kerᗮ) ∧ (∀ x : V, L x = (1/2 : ℝ) • ∑' n, Terms(T,x.val) n) ∧
      (∃ u : V, u.val ≠ 0) ∧ GapOS((B^2).kerᗮ,V,L) ∧
      (∃ I : (ℝ × (B^2).kerᗮ) →ₗ[ℝ] H, I (1,0) = j a ∧ Function.Injective I ∧
        (∀ x, I x = x.1 • j a + x.2.val.val) ∧ (∀ x y, ⟪I x,I y⟫_ℝ = PairOS x y) ∧
        ∀ x, (A^2) (I x) = I (x.1,T x.2)) ∧
      ∃ (Φ Ψ : C(UnitSeg,ℝ) →L[ℝ] ((B^2).kerᗮ →L[ℝ] (B^2).kerᗮ)) (g e : C(UnitSeg,ℝ)),
      (∀ t, g t = ResFn t.val) ∧ (∀ t, e t = ExpFn t.val) ∧
      (∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p) ∧
      (∀ p : ℝ[X], Ψ (p.toContinuousMapOn UnitSeg) = aeval (Φ g) p) ∧
      (∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ Φ g (x+y) = x) ∧
      (∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ T y = Φ Wlog x) ∧ Ψ e = T := by
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,x,K,hi,hd,dj,_,adj,ha,fix,hv,_,_,mem,closed,stable,
    nt,avg,mat,est⟩ := p4Q2PZ37BDG_joint beta hb
  letI : IsProbabilityMeasure μ := hp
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
  obtain ⟨f,hz,strict,hit⟩ := p4Q2PZ37BDO_witness beta hn hb μ hi D hd
  have bn : B ≠ 0 := by
    rw [p4Q2PZ37BDH_local K A B ad act j (j a) mem (p4Q2PZ37BDG_dense j dj a hv K mem)]
    simp only [avg,mat]
    exact ⟨f,hz,hit⟩
  have h1 := b.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have pos := (p4Q2PZ37BDG_transfer B ad _ b).1
  have hk := (p4Q2PZ37BDH_square B ad).2.1
  letI ns := p4Q2PZ37BDK_space (B^2) (p4Q2PZ37BDH_closure B ad h1) ((p4Q2PZ37BDH_exists B ad h1).mpr bn)
  obtain ⟨T,atT,sa,pt,kt,inj,dr,nz,ub,lt,sp,step⟩ := p4Q2PZ37BDK_transfer B ad b
  obtain ⟨V,L,hdv,dv,hl⟩ := p4Q2PZ37BDK_linear T step dr
  have eq := p4Q2PZ37BDL_adjoint T sa (ub.trans lt.le) dr step V hdv dv L hl
  have co (u : V) : (7/23040 : ℝ) * ‖u.val‖^2 ≤ ⟪u.val,L u⟫_ℝ := by
    rw [hl]
    have h : u.val ∈ (V : Set (B^2).kerᗮ) := u.property
    rw [hdv] at h
    exact p4Q2PZ37BDL_lower T sa _ (by norm_num : (0:ℝ) < 7/23040)
      (ub.trans_eq (congrArg Real.exp (by norm_num))) _ h
  obtain ⟨closed,res⟩ := p4Q2PZ37BDL_graph V L eq _ co
  obtain ⟨x,hx⟩ := exists_ne (0 : (B^2).kerᗮ)
  have hm : T x ∈ (V : Set (B^2).kerᗮ) := by rw [hdv]; exact p4Q2PZ37BDK_series T step x
  have onto (z : (B^2).kerᗮ) : ∃ u : V, u.val + L u = z := by
    obtain ⟨R,_,hR⟩ := res (-1) (by norm_num)
    obtain ⟨u,hu,lu⟩ := (hR z (R z)).mp rfl
    refine ⟨u,?_⟩
    rw [lu,hu,neg_one_smul]
    abel
  exact ⟨μ,hp,D,H,g,i,c,j,A,a,K,inferInstance,nt,B,f,hi,hd,dj,adj,ha,hv,fix,mem,act,ad,b,pos,hk,
    strict,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,V,L,hdv,dv,hl,⟨⟨T x,hm⟩,fun e => hx (inj (e.trans (map_zero T).symm))⟩,
    p4Q2PZ37BDO_gap V L dv eq co,p4Q2PZ37BDO_embedding (j a) hv K mem A fix B act T atT,
    p4Q2PZ37BDN_identify T sa step inj V hdv L hl onto⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_domain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_closed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_vacuum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_spectrum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_embedding
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_witness
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDO_joint
