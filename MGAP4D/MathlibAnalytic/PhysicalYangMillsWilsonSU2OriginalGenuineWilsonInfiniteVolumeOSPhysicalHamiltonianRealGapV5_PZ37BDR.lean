import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalGeneratorDomainV5_PZ37BDQ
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
open scoped NNReal
local notation "RG(" T "," x "," y ")" =>
  (Tendsto (fun h : ℝ => h⁻¹ • (T (Real.toNNReal h) x - x)) (𝓝[>] (0 : ℝ)) (𝓝 y))
local notation "Av(" T "," x "," t ")" =>
  (∫ s in (0 : ℝ)..t, T (Real.toNNReal s) x)

set_option quotPrecheck false
local notation "HamiltonOS(" H "," J "," S "," V "," L ")" =>
  (∃ W : Submodule ℝ (H × H), IsClosed (W : Set (H × H)) ∧
    (∀ x y : H, (x,y) ∈ W ↔ RG(S,x,y)) ∧
    (∀ x y z : H, (x,y) ∈ W → (x,z) ∈ W → y = z) ∧
    Dense {x : H | ∃ y : H, (x,y) ∈ W} ∧
    (∀ x y : H, (x,y) ∈ W ↔ ∀ u v : H, (u,v) ∈ W → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ) ∧
    (∀ x y, (J x,J y) ∈ W ↔ Full(V,L) x (-y)) ∧
    ∀ x y, RG(S,J x,-J y) ↔ Full(V,L) x y)
set_option quotPrecheck true
set_option quotPrecheck false
local notation "InvOS(" H "," P "," t ")" =>
  (∃ R : H →L[ℝ] H, ∀ z x, R z = x ↔ (x,z + t • x) ∈ P)
local notation "RealGap(" H "," J "," S "," V "," L "," E ")" =>
  (∃ P : Submodule ℝ (H × H), IsClosed (P : Set (H × H)) ∧
    (∀ x y : H, (x,y) ∈ P ↔ RG(S,x,-y)) ∧
    (∀ x y z : H, (x,y) ∈ P → (x,z) ∈ P → y = z) ∧
    Dense {x : H | ∃ y : H, (x,y) ∈ P} ∧
    (∀ x y, (J x,J y) ∈ P ↔ Full(V,L) x y) ∧
    (∀ x y : H, (x,y) ∈ P ↔ ∀ u v : H, (u,v) ∈ P → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ) ∧
    (∀ x y : H, (x,y) ∈ P → (7/23040:ℝ) * ‖x - ⟪J (1,0),x⟫_ℝ • J (1,0)‖^2 ≤ ⟪x,y⟫_ℝ) ∧
    (∀ x : H, (x,0) ∈ P ↔ ∃ r : ℝ, x = r • J (1,0)) ∧
    (∀ t : ℝ, InvOS(H,P,t) ↔ Resol(V,L,E,t)) ∧
    {t : ℝ | ¬ InvOS(H,P,t)} = {t : ℝ | ¬ Resol(V,L,E,t)} ∧
    (0:ℝ) ∈ {t : ℝ | ¬ InvOS(H,P,t)} ∧
    {t : ℝ | ¬ InvOS(H,P,t)} ⊆ ({0} : Set ℝ) ∪ Set.Ici (7/23040))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "PhysicalOS(" E "," I "," A "," v "," T "," Φ "," V "," L ")" =>
  (IsClosed (Set.range I) ∧
   ∃ (_cp : CompleteSpace (LinearMap.range I)) (J : (ℝ × E) ≃L[ℝ] LinearMap.range I),
    (∀ x, (J x).val = I x) ∧ (∀ x y, ⟪J x,J y⟫_ℝ = PairOS x y) ∧ (J (1,0)).val = v ∧
    (∀ x, ‖I x‖^2 = x.1^2 + ‖x.2‖^2 ∧ ‖x‖ ≤ ‖I x‖ ∧ ‖I x‖ ≤ Real.sqrt 2 * ‖x‖) ∧
    ∃ U : ℝ≥0 → (E →L[ℝ] E), (∃ f : ℝ≥0 → C(UnitSeg,ℝ),
      (∀ t x, f t x = x.val ^ ((t:ℝ)/2)) ∧ ∀ t, U t = Φ (f t)) ∧
      U 0 = 1 ∧ U 2 = T ∧ (∀ s t, U (s+t) = U s * U t) ∧
      (∀ t, (U t).adjoint = U t) ∧ (∀ t, (U t).IsPositive) ∧ (∀ t, ‖U t‖ ≤ 1) ∧
      (∀ x, Continuous (fun t => U t x)) ∧ (∀ t, ‖U t‖ ≤ Real.exp (-(7/23040 : ℝ) * t)) ∧
    ∃ S : ℝ≥0 → (LinearMap.range I →L[ℝ] LinearMap.range I),
      (∀ t x, S t (J x) = J (x.1,U t x.2)) ∧
      S 0 = 1 ∧ (∀ s t, S (s+t) = S s * S t) ∧ (∀ t, (S t).adjoint = S t) ∧
      (∀ t, (S t).IsPositive) ∧ (∀ t, ‖S t‖ ≤ 1) ∧ (∀ x, Continuous (fun t => S t x)) ∧
      (∀ t, S t (J (1,0)) = J (1,0)) ∧ (∀ t x, ⟪J (1,0),x⟫_ℝ = 0 →
        ‖S t x‖ ≤ Real.exp (-(7/23040 : ℝ) * t) * ‖x‖) ∧
      (∀ x, (S 2 x).val = (A^2) x.val) ∧
      (∀ x y, RG(U,x,y) ↔ ∃ u : V, u.val = x ∧ L u = -y) ∧
      (∀ u : V, RG(U,u.val,-L u)) ∧ {x : E | ∃ y : E, RG(U,x,y)} = (V : Set E) ∧
      HamiltonOS(LinearMap.range I,J,S,V,L) ∧ RealGap(LinearMap.range I,J,S,V,L,E))
set_option quotPrecheck true


theorem p4Q2PZ37BDR_graph {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : (ℝ × E) ≃L[ℝ] H) (S : ℝ≥0 → (H →L[ℝ] H))
    (V : Submodule ℝ E) (L : V →ₗ[ℝ] E) (gr : HamiltonOS(H,J,S,V,L)) :
    ∃ P : Submodule ℝ (H × H), IsClosed (P : Set (H × H)) ∧
    (∀ x y : H, (x,y) ∈ P ↔ RG(S,x,-y)) ∧
    (∀ x y z : H, (x,y) ∈ P → (x,z) ∈ P → y = z) ∧
    Dense {x : H | ∃ y : H, (x,y) ∈ P} ∧
    ∀ x y, (J x,J y) ∈ P ↔ Full(V,L) x y := by
  obtain ⟨W,cl,eq,un,dn,_,_,full⟩ := gr
  let F : (H × H) →ₗ[ℝ] (H × H) :=
    (LinearMap.id : H →ₗ[ℝ] H).prodMap (-(LinearMap.id : H →ₗ[ℝ] H))
  let P := W.comap F
  have ct : Continuous F := by
    change Continuous (fun p : H × H => (p.1,-p.2))
    fun_prop
  have rel (x y : H) : (x,y) ∈ P ↔ RG(S,x,-y) := eq x (-y)
  refine ⟨P,cl.preimage ct,rel,?_,?_,?_⟩
  · intro x y z hy hz
    exact neg_injective (un x (-y) (-z) hy hz)
  · apply dn.mono
    rintro x ⟨y,hy⟩
    refine ⟨-y,?_⟩
    change (x,- -y) ∈ W
    rwa [neg_neg]
  · intro x y
    rw [rel,full]

theorem p4Q2PZ37BDR_adjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : (ℝ × E) ≃L[ℝ] H) (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (P : Submodule ℝ (H × H)) (rel : ∀ x y, (J x,J y) ∈ P ↔ Full(V,L) x y)
    (ad : ∀ x y : ℝ × E, Full(V,L) x y ↔ ∀ u v : ℝ × E, Full(V,L) u v → PairOS v x = PairOS u y)
    (ip : ∀ x y, ⟪J x,J y⟫_ℝ = PairOS x y) (x y : H) :
    (x,y) ∈ P ↔ ∀ u v : H, (u,v) ∈ P → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ := by
  obtain ⟨a,rfl⟩ := J.surjective x
  obtain ⟨b,rfl⟩ := J.surjective y
  rw [rel,ad]
  constructor
  · intro h u v huv
    obtain ⟨c,rfl⟩ := J.surjective u
    obtain ⟨d,rfl⟩ := J.surjective v
    rw [ip,ip]
    exact h c d ((rel c d).mp huv)
  · intro h c d hcd
    have he := h (J c) (J d) ((rel c d).mpr hcd)
    rwa [ip,ip] at he

theorem p4Q2PZ37BDR_energy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : (ℝ × E) ≃L[ℝ] H) (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (P : Submodule ℝ (H × H)) (rel : ∀ x y, (J x,J y) ∈ P ↔ Full(V,L) x y)
    (lo : ∀ x y : ℝ × E, Full(V,L) x y → (7/23040:ℝ)*‖x.2‖^2 ≤ PairOS x y)
    (ip : ∀ x y, ⟪J x,J y⟫_ℝ = PairOS x y) (x y : H) (h : (x,y) ∈ P) :
    (7/23040:ℝ) * ‖x - ⟪J (1,0),x⟫_ℝ • J (1,0)‖^2 ≤ ⟪x,y⟫_ℝ := by
  obtain ⟨a,rfl⟩ := J.surjective x
  obtain ⟨b,rfl⟩ := J.surjective y
  have hv : ⟪J (1,0),J a⟫_ℝ = a.1 := by
    rw [ip]
    change 1*a.1 + ⟪(0:E),a.2⟫_ℝ = a.1
    simp
  have hn : ‖J (0,a.2)‖^2 = ‖a.2‖^2 := by
    rw [← real_inner_self_eq_norm_sq,ip]
    change (0:ℝ)*0 + ⟪a.2,a.2⟫_ℝ = ‖a.2‖^2
    rw [zero_mul,zero_add,real_inner_self_eq_norm_sq]
  have sub : a - a.1 • ((1,0) : ℝ × E) = (0,a.2) := by
    apply Prod.ext <;> simp
  rw [hv,← map_smul,← map_sub,sub,hn,ip]
  exact lo a b ((rel a b).mp h)

theorem p4Q2PZ37BDR_vacuum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : (ℝ × E) ≃L[ℝ] H) (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (P : Submodule ℝ (H × H)) (rel : ∀ x y, (J x,J y) ∈ P ↔ Full(V,L) x y)
    (ker : ∀ x : ℝ × E, Full(V,L) x (0 : ℝ × E) ↔ ∃ r : ℝ, x = r • ((1,0) : ℝ × E))
    (x : H) : (x,0) ∈ P ↔ ∃ r : ℝ, x = r • J (1,0) := by
  obtain ⟨a,rfl⟩ := J.surjective x
  have h := rel a 0
  rw [map_zero,ker] at h
  rw [h]
  exact exists_congr fun r => by rw [← map_smul,J.injective.eq_iff]

theorem p4Q2PZ37BDR_push {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : (ℝ × E) ≃L[ℝ] H) (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (P : Submodule ℝ (H × H)) (rel : ∀ x y, (J x,J y) ∈ P ↔ Full(V,L) x y)
    (t : ℝ) (R : (ℝ × E) →L[ℝ] (ℝ × E))
    (hr : ∀ z x, R z = x ↔ Full(V,L) x (z + t • x)) :
    ∀ z x, J (R (J.symm z)) = x ↔ (x,z + t • x) ∈ P := by
  intro z x
  obtain ⟨a,rfl⟩ := J.surjective z
  obtain ⟨b,rfl⟩ := J.surjective x
  rw [J.symm_apply_apply,J.injective.eq_iff,hr,← map_smul,← map_add,rel]

theorem p4Q2PZ37BDR_pull {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : (ℝ × E) ≃L[ℝ] H) (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (P : Submodule ℝ (H × H)) (rel : ∀ x y, (J x,J y) ∈ P ↔ Full(V,L) x y)
    (t : ℝ) (R : H →L[ℝ] H)
    (hr : ∀ z x, R z = x ↔ (x,z + t • x) ∈ P) :
    ∀ z x, J.symm (R (J z)) = x ↔ Full(V,L) x (z + t • x) := by
  intro z x
  rw [← J.injective.eq_iff,J.apply_symm_apply,hr,← map_smul,← map_add,rel]

theorem p4Q2PZ37BDR_inverse {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : (ℝ × E) ≃L[ℝ] H) (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (P : Submodule ℝ (H × H)) (rel : ∀ x y, (J x,J y) ∈ P ↔ Full(V,L) x y)
    (t : ℝ) : InvOS(H,P,t) ↔ Resol(V,L,E,t) := by
  constructor
  · rintro ⟨R,h⟩
    exact ⟨J.symm.toContinuousLinearMap.comp (R.comp J.toContinuousLinearMap),
      p4Q2PZ37BDR_pull J V L P rel t R h⟩
  · rintro ⟨R,h⟩
    exact ⟨J.toContinuousLinearMap.comp (R.comp J.symm.toContinuousLinearMap),
      p4Q2PZ37BDR_push J V L P rel t R h⟩

theorem p4Q2PZ37BDR_spectrum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : (ℝ × E) ≃L[ℝ] H) (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (P : Submodule ℝ (H × H)) (rel : ∀ x y, (J x,J y) ∈ P ↔ Full(V,L) x y) :
    {t : ℝ | ¬ InvOS(H,P,t)} = {t : ℝ | ¬ Resol(V,L,E,t)} := by
  apply Set.ext
  intro t
  exact not_congr (p4Q2PZ37BDR_inverse J V L P rel t)

theorem p4Q2PZ37BDR_gap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : (ℝ × E) ≃L[ℝ] H) (S : ℝ≥0 → (H →L[ℝ] H))
    (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (ip : ∀ x y, ⟪J x,J y⟫_ℝ = PairOS x y)
    (gap : GapOS(E,V,L)) (gr : HamiltonOS(H,J,S,V,L)) :
    RealGap(H,J,S,V,L,E) := by
  obtain ⟨_,_,ad,lo,ker,zero,sub⟩ := gap
  obtain ⟨P,cl,eq,un,dn,rel⟩ := p4Q2PZ37BDR_graph J S V L gr
  have sp := p4Q2PZ37BDR_spectrum J V L P rel
  refine ⟨P,cl,eq,un,dn,rel,p4Q2PZ37BDR_adjoint J V L P rel ad ip,
    p4Q2PZ37BDR_energy J V L P rel lo ip,p4Q2PZ37BDR_vacuum J V L P rel ker,
    p4Q2PZ37BDR_inverse J V L P rel,sp,?_,?_⟩
  · rw [sp]
    exact zero
  · rw [sp]
    exact sub

theorem p4Q2PZ37BDR_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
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
      ∃ (Φ : C(UnitSeg,ℝ) →L[ℝ] ((B^2).kerᗮ →L[ℝ] (B^2).kerᗮ)) (g : C(UnitSeg,ℝ)),
      (∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p) ∧ (∀ t, g t = ResFn t.val) ∧
      (∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ Φ g (x+y) = x) ∧
      ∃ I : (ℝ × (B^2).kerᗮ) →ₗ[ℝ] H, (∀ x, I x = x.1 • j a + x.2.val.val) ∧
      PhysicalOS((B^2).kerᗮ,I,A,j a,T,Φ,V,L) := by
  refine Exists.elim (p4Q2PZ37BDQ_joint beta hn hb) (fun μ tail1 => ⟨μ,?_⟩)
  refine Exists.elim tail1 (fun hp tail2 => ⟨hp,?_⟩)
  letI := hp
  refine Exists.elim tail2 (fun D tail3 => ⟨D,?_⟩)
  refine Exists.elim tail3 (fun H tail4 => ⟨H,?_⟩)
  refine Exists.elim tail4 (fun g tail5 => ⟨g,?_⟩)
  letI := g
  refine Exists.elim tail5 (fun i tail6 => ⟨i,?_⟩)
  letI := i
  refine Exists.elim tail6 (fun c tail7 => ⟨c,?_⟩)
  letI := c
  refine Exists.elim tail7 (fun j tail8 => ⟨j,?_⟩)
  refine Exists.elim tail8 (fun A tail9 => ⟨A,?_⟩)
  refine Exists.elim tail9 (fun a tail10 => ⟨a,?_⟩)
  refine Exists.elim tail10 (fun K tail11 => ⟨K,?_⟩)
  refine Exists.elim tail11 (fun ck tail12 => ⟨ck,?_⟩)
  letI := ck
  refine Exists.elim tail12 (fun nt tail13 => ⟨nt,?_⟩)
  letI := nt
  refine Exists.elim tail13 (fun B tail14 => ⟨B,?_⟩)
  refine Exists.elim tail14 (fun f tail15 => ⟨f,?_⟩)
  refine ⟨tail15.1,?_⟩
  have tail16 := tail15.2
  refine ⟨tail16.1,?_⟩
  have tail17 := tail16.2
  refine ⟨tail17.1,?_⟩
  have tail18 := tail17.2
  refine ⟨tail18.1,?_⟩
  have tail19 := tail18.2
  refine ⟨tail19.1,?_⟩
  have tail20 := tail19.2
  refine ⟨tail20.1,?_⟩
  have tail21 := tail20.2
  refine ⟨tail21.1,?_⟩
  have tail22 := tail21.2
  refine ⟨tail22.1,?_⟩
  have tail23 := tail22.2
  refine ⟨tail23.1,?_⟩
  have tail24 := tail23.2
  refine ⟨tail24.1,?_⟩
  have tail25 := tail24.2
  refine ⟨tail25.1,?_⟩
  have tail26 := tail25.2
  refine ⟨tail26.1,?_⟩
  have tail27 := tail26.2
  refine ⟨tail27.1,?_⟩
  have tail28 := tail27.2
  refine ⟨tail28.1,?_⟩
  have tail29 := tail28.2
  refine ⟨tail29.1,?_⟩
  have tail30 := tail29.2
  refine Exists.elim tail30 (fun T tail31 => ⟨T,?_⟩)
  refine ⟨tail31.1,?_⟩
  have tail32 := tail31.2
  refine ⟨tail32.1,?_⟩
  have tail33 := tail32.2
  refine ⟨tail33.1,?_⟩
  have tail34 := tail33.2
  refine ⟨tail34.1,?_⟩
  have tail35 := tail34.2
  refine ⟨tail35.1,?_⟩
  have tail36 := tail35.2
  refine ⟨tail36.1,?_⟩
  have tail37 := tail36.2
  refine ⟨tail37.1,?_⟩
  have tail38 := tail37.2
  refine ⟨tail38.1,?_⟩
  have tail39 := tail38.2
  refine Exists.elim tail39 (fun V tail40 => ⟨V,?_⟩)
  refine Exists.elim tail40 (fun L tail41 => ⟨L,?_⟩)
  refine ⟨tail41.1,?_⟩
  have tail42 := tail41.2
  refine ⟨tail42.1,?_⟩
  have tail43 := tail42.2
  refine ⟨tail43.1,?_⟩
  have tail44 := tail43.2
  refine ⟨tail44.1,?_⟩
  have tail45 := tail44.2
  have gap := tail45.1
  refine ⟨tail45.1,?_⟩
  have tail46 := tail45.2
  refine Exists.elim tail46 (fun Φ tail47 => ⟨Φ,?_⟩)
  refine Exists.elim tail47 (fun gf tail48 => ⟨gf,?_⟩)
  refine ⟨tail48.1,?_⟩
  have tail49 := tail48.2
  refine ⟨tail49.1,?_⟩
  have tail50 := tail49.2
  refine ⟨tail50.1,?_⟩
  have tail51 := tail50.2
  refine Exists.elim tail51 (fun I tail52 => ⟨I,?_⟩)
  refine ⟨tail52.1,?_⟩
  have tail53 := tail52.2
  refine ⟨tail53.1,?_⟩
  have tail54 := tail53.2
  refine Exists.elim tail54 (fun cp tail55 => ⟨cp,?_⟩)
  letI := cp
  refine Exists.elim tail55 (fun J tail56 => ⟨J,?_⟩)
  refine ⟨tail56.1,?_⟩
  have tail57 := tail56.2
  have jip := tail57.1
  refine ⟨tail57.1,?_⟩
  have tail58 := tail57.2
  refine ⟨tail58.1,?_⟩
  have tail59 := tail58.2
  refine ⟨tail59.1,?_⟩
  have tail60 := tail59.2
  refine Exists.elim tail60 (fun U tail61 => ⟨U,?_⟩)
  refine ⟨tail61.1,?_⟩
  have tail62 := tail61.2
  refine ⟨tail62.1,?_⟩
  have tail63 := tail62.2
  refine ⟨tail63.1,?_⟩
  have tail64 := tail63.2
  refine ⟨tail64.1,?_⟩
  have tail65 := tail64.2
  refine ⟨tail65.1,?_⟩
  have tail66 := tail65.2
  refine ⟨tail66.1,?_⟩
  have tail67 := tail66.2
  refine ⟨tail67.1,?_⟩
  have tail68 := tail67.2
  refine ⟨tail68.1,?_⟩
  have tail69 := tail68.2
  refine ⟨tail69.1,?_⟩
  have tail70 := tail69.2
  refine Exists.elim tail70 (fun S tail71 => ⟨S,?_⟩)
  refine ⟨tail71.1,?_⟩
  have tail72 := tail71.2
  refine ⟨tail72.1,?_⟩
  have tail73 := tail72.2
  refine ⟨tail73.1,?_⟩
  have tail74 := tail73.2
  refine ⟨tail74.1,?_⟩
  have tail75 := tail74.2
  refine ⟨tail75.1,?_⟩
  have tail76 := tail75.2
  refine ⟨tail76.1,?_⟩
  have tail77 := tail76.2
  refine ⟨tail77.1,?_⟩
  have tail78 := tail77.2
  refine ⟨tail78.1,?_⟩
  have tail79 := tail78.2
  refine ⟨tail79.1,?_⟩
  have tail80 := tail79.2
  refine ⟨tail80.1,?_⟩
  have tail81 := tail80.2
  refine ⟨tail81.1,?_⟩
  have tail82 := tail81.2
  refine ⟨tail82.1,?_⟩
  have tail83 := tail82.2
  refine ⟨tail83.1,?_⟩
  have tail84 := tail83.2
  exact ⟨tail84,p4Q2PZ37BDR_gap J S V L jip gap tail84⟩

end
end MGAP4D.MathlibAnalytic


#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_vacuum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_push
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_pull
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_inverse
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_spectrum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDR_joint
