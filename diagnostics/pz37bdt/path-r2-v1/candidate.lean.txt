import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalComplexificationV5_PZ37BDS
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


open WithLp ComplexConjugate

set_option quotPrecheck false
local notation "CX(" H ")" => WithLp 2 (H × H)
local notation "MulOS(" a "," x ")" =>
  toLp 2 ((Complex.re a) • (WithLp.fst x) - (Complex.im a) • (WithLp.snd x),
    (Complex.im a) • (WithLp.fst x) + (Complex.re a) • (WithLp.snd x))
local notation "IPOS(" x "," y ")" =>
  (⟨⟪WithLp.fst x,WithLp.fst y⟫_ℝ + ⟪WithLp.snd x,WithLp.snd y⟫_ℝ,
    ⟪WithLp.fst x,WithLp.snd y⟫_ℝ - ⟪WithLp.snd x,WithLp.fst y⟫_ℝ⟩ : ℂ)
local notation "ModelOS(" H ")" =>
  ((∀ (a : ℂ) (x : CX(H)), a • x = MulOS(a,x)) ∧
   (∀ x y : CX(H), ⟪x,y⟫_ℂ = IPOS(x,y)))
local notation "ComplexOS(" H ")" =>
  (∃ _ip : InnerProductSpace ℂ CX(H), ModelOS(H) ∧ CompleteSpace CX(H) ∧
    (∀ x : CX(H), ‖x‖^2 = ‖x.fst‖^2 + ‖x.snd‖^2) ∧
    ∃ (j : H →ₗᵢ[ℝ] CX(H)) (k : CX(H) → CX(H)),
      (∀ x, j x = toLp 2 (x,0)) ∧
      (∀ x y, ⟪j x,j y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ)) ∧
      (∀ x, k x = toLp 2 (x.fst,-x.snd)) ∧ Function.Involutive k ∧
      (∀ a : ℂ, ∀ x, k (a • x) = conj a • k x) ∧
      (∀ x y, ⟪k x,k y⟫_ℂ = conj ⟪x,y⟫_ℂ) ∧
      (∀ x : CX(H), x = j x.fst + Complex.I • j x.snd))

set_option quotPrecheck true

theorem p4Q2PZ37BDT_graph {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H)) (P : Submodule ℝ (H × H)) :
    ∃ Q : Submodule ℂ (CX(H) × CX(H)), ∀ x y : CX(H),
      (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P := by
  let Q : Submodule ℂ (CX(H) × CX(H)) :=
    { carrier := {w | (w.1.fst,w.2.fst) ∈ P ∧ (w.1.snd,w.2.snd) ∈ P}
      zero_mem' := ⟨P.zero_mem,P.zero_mem⟩
      add_mem' := by
        rintro ⟨x,y⟩ ⟨u,v⟩ ⟨hx,hy⟩ ⟨hu,hv⟩
        exact ⟨P.add_mem hx hu,P.add_mem hy hv⟩
      smul_mem' := by
        rintro a ⟨x,y⟩ ⟨h₁,h₂⟩
        change ((a • x).fst,(a • y).fst) ∈ P ∧ ((a • x).snd,(a • y).snd) ∈ P
        rw [hm.1,hm.1]
        exact ⟨P.sub_mem (P.smul_mem a.re h₁) (P.smul_mem a.im h₂),
          P.add_mem (P.smul_mem a.im h₁) (P.smul_mem a.re h₂)⟩ }
  exact ⟨Q,fun _ _ => Iff.rfl⟩

theorem p4Q2PZ37BDT_adjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H)) (P : Submodule ℝ (H × H))
    (Q : Submodule ℂ (CX(H) × CX(H)))
    (hq : ∀ x y : CX(H), (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P)
    (ha : ∀ x y : H, (x,y) ∈ P ↔ ∀ u v : H, (u,v) ∈ P → ⟪v,x⟫_ℝ = ⟪u,y⟫_ℝ) :
    Q.adjoint = Q := by
  ext ⟨x,y⟩ : 1
  rw [Submodule.mem_adjoint_iff,hq]
  constructor
  · intro h
    have t (u v : H) (hu : (u,v) ∈ P) :=
      sub_eq_zero.mp (h (toLp 2 (u,0)) (toLp 2 (v,0)) ((hq _ _).2 ⟨hu,P.zero_mem⟩))
    constructor
    · apply (ha _ _).2
      intro u v hu
      simpa [hm.2] using congrArg Complex.re (t u v hu)
    · apply (ha _ _).2
      intro u v hu
      simpa [hm.2] using congrArg Complex.im (t u v hu)
  · rintro ⟨h₁,h₂⟩ u v huv
    obtain ⟨hu,hv⟩ := (hq u v).1 huv
    apply sub_eq_zero.mpr
    rw [hm.2,hm.2,(ha _ _).1 h₁ _ _ hu,(ha _ _).1 h₂ _ _ hv,
      (ha _ _).1 h₂ _ _ hu,(ha _ _).1 h₁ _ _ hv]

theorem p4Q2PZ37BDT_domain {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (P : Submodule ℝ (H × H))
    (Q : Submodule ℂ (CX(H) × CX(H)))
    (hq : ∀ x y : CX(H), (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P)
    (hc : IsClosed (P : Set (H × H)))
    (hu : ∀ x y z : H, (x,y) ∈ P → (x,z) ∈ P → y = z)
    (hd : Dense {x : H | ∃ y : H, (x,y) ∈ P}) :
    IsClosed (Q : Set (CX(H) × CX(H))) ∧
    (∀ x y z : CX(H), (x,y) ∈ Q → (x,z) ∈ Q → y = z) ∧
    Dense {x : CX(H) | ∃ y : CX(H), (x,y) ∈ Q} := by
  have hf : Continuous (fun x : CX(H) => x.fst) := WithLp.continuous_fst ..
  have hs : Continuous (fun x : CX(H) => x.snd) := WithLp.continuous_snd ..
  refine ⟨?_,?_,?_⟩
  · have e : (Q : Set (CX(H) × CX(H))) =
        (fun t : CX(H) × CX(H) => (t.1.fst,t.2.fst)) ⁻¹' (P : Set (H × H)) ∩
        (fun t : CX(H) × CX(H) => (t.1.snd,t.2.snd)) ⁻¹' (P : Set (H × H)) := by
      ext t
      exact hq t.1 t.2
    rw [e]
    exact (hc.preimage ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))).inter
      (hc.preimage ((hs.comp continuous_fst).prodMk (hs.comp continuous_snd)))
  · intro x y z hy hz
    obtain ⟨h₁,h₂⟩ := (hq x y).1 hy
    obtain ⟨h₃,h₄⟩ := (hq x z).1 hz
    exact (WithLp.equiv 2 (H × H)).injective (Prod.ext (hu _ _ _ h₁ h₃) (hu _ _ _ h₂ h₄))
  · let e := (WithLp.homeomorphProd 2 H H).symm
    have d := e.surjective.denseRange.dense_image e.continuous (hd.prod hd)
    apply d.mono
    rintro _ ⟨⟨x,y⟩,⟨⟨u,hu'⟩,⟨v,hv'⟩⟩,rfl⟩
    exact ⟨toLp 2 (u,v),(hq _ _).2 ⟨hu',hv'⟩⟩

theorem p4Q2PZ37BDT_vacuum {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H)) (P : Submodule ℝ (H × H))
    (Q : Submodule ℂ (CX(H) × CX(H)))
    (hq : ∀ x y : CX(H), (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P)
    (v : H) (hv : ∀ x : H, (x,0) ∈ P ↔ ∃ r : ℝ, x = r • v) :
    ∀ x : CX(H), (x,0) ∈ Q ↔ ∃ a : ℂ, x = a • toLp 2 (v,(0:H)) := by
  intro x
  rw [hq]
  change (x.fst,(0:H)) ∈ P ∧ (x.snd,(0:H)) ∈ P ↔ _
  rw [hv,hv]
  constructor
  · rintro ⟨⟨a,h⟩,⟨b,g⟩⟩
    refine ⟨⟨a,b⟩,?_⟩
    rw [hm.1]
    apply (WithLp.equiv 2 (H × H)).injective
    apply Prod.ext <;> simp [h,g]
  · rintro ⟨a,rfl⟩
    rw [hm.1]
    exact ⟨⟨a.re,by simp⟩,⟨a.im,by simp⟩⟩

theorem p4Q2PZ37BDT_energy {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H)) (P : Submodule ℝ (H × H))
    (Q : Submodule ℂ (CX(H) × CX(H)))
    (hq : ∀ x y : CX(H), (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P)
    (ha : ∀ x y : H, (x,y) ∈ P ↔ ∀ u w : H, (u,w) ∈ P → ⟪w,x⟫_ℝ = ⟪u,y⟫_ℝ)
    (v : H) (he : ∀ x y : H, (x,y) ∈ P → (7/23040:ℝ) * ‖x - ⟪v,x⟫_ℝ • v‖^2 ≤ ⟪x,y⟫_ℝ)
    (x y : CX(H)) (h : (x,y) ∈ Q) :
    (⟪x,y⟫_ℂ).im = 0 ∧ (7/23040:ℝ) *
      ‖x - ⟪toLp 2 (v,(0:H)),x⟫_ℂ • toLp 2 (v,(0:H))‖^2 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨h₁,h₂⟩ := (hq _ _).mp h
  rw [hm.2,hm.2,hm.1,prod_norm_sq_eq_of_L2]
  constructor
  · exact sub_eq_zero.mpr ((real_inner_comm _ _).trans ((ha _ _).mp h₁ _ _ h₂))
  · simpa [mul_add] using add_le_add (he _ _ h₁) (he _ _ h₂)

set_option quotPrecheck false
local notation "InvC(" H "," Q "," z ")" =>
  (∃ R : H →L[ℂ] H, ∀ f x : H, R f = x ↔ (x,f + (z : ℂ) • x) ∈ Q)

set_option quotPrecheck true

theorem p4Q2PZ37BDT_lower {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : Submodule ℂ (H × H)) (ha : Q.adjoint = Q)
    (z : ℂ) {x y : H} (h : (x,y) ∈ Q) :
    |z.im| * ‖x‖ ≤ ‖y - z • x‖ := by
  have h' : (x,y) ∈ Q.adjoint := by rw [ha]; exact h
  have he : ⟪y,x⟫_ℂ = ⟪x,y⟫_ℂ :=
    sub_eq_zero.mp ((Submodule.mem_adjoint_iff Q (x,y)).mp h' x y h)
  have hi : (⟪x,y⟫_ℂ).im = 0 := by
    have t : conj ⟪x,y⟫_ℂ = ⟪x,y⟫_ℂ := (inner_conj_symm _ _).trans he
    have u := congrArg Complex.im t
    rw [Complex.conj_im] at u
    linarith
  by_cases hx : x = 0
  · simp [hx]
  have hp := norm_pos_iff.mpr hx
  apply le_of_mul_le_mul_left _ hp
  calc
    ‖x‖ * (|z.im| * ‖x‖) = |(⟪x,y - z • x⟫_ℂ).im| := by
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
      simp [hi,pow_two,abs_mul,abs_of_nonneg (norm_nonneg x)]
      ring
    _ ≤ ‖⟪x,y - z • x⟫_ℂ‖ := Complex.abs_im_le_norm _
    _ ≤ _ := norm_inner_le_norm _ _

theorem p4Q2PZ37BDT_nonreal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Q : Submodule ℂ (H × H)) (ha : Q.adjoint = Q)
    (hc : IsClosed (Q : Set (H × H))) (z : ℂ) (hz : z.im ≠ 0) :
    ∃ R : H →L[ℂ] H, ‖R‖ ≤ |z.im|⁻¹ ∧
      ∀ f x : H, R f = x ↔ (x,f + z • x) ∈ Q := by
  letI : CompleteSpace Q := hc.completeSpace_coe
  let X := (ContinuousLinearMap.fst ℂ H H).comp Q.subtypeL
  let Y := (ContinuousLinearMap.snd ℂ H H).comp Q.subtypeL
  let F : Q →L[ℂ] H := Y - z • X
  have hp := abs_pos.mpr hz
  have low (w : Q) : ‖X w‖ ≤ |z.im|⁻¹ * ‖F w‖ :=
    (le_inv_mul_iff₀ hp).mpr (p4Q2PZ37BDT_lower Q ha z w.property)
  let K : ℝ≥0 := ⟨1 + (1 + ‖z‖) * |z.im|⁻¹,by positivity⟩
  have hl : AntilipschitzWith K F := by
    apply F.antilipschitz_of_bound
    intro w
    change max ‖X w‖ ‖Y w‖ ≤ (1 + (1 + ‖z‖) * |z.im|⁻¹) * ‖F w‖
    have hy : Y w = F w + z • X w := (sub_add_cancel (Y w) (z • X w)).symm
    have hx := low w
    have h0 := mul_nonneg (norm_nonneg z) (norm_nonneg (X w))
    have h1 := mul_le_mul_of_nonneg_left hx (norm_nonneg z)
    apply max_le
    · nlinarith [norm_nonneg (F w)]
    · rw [hy]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul]
      nlinarith [norm_nonneg (X w)]
  have cr : IsClosed (F.range : Set H) := hl.isClosed_range F.uniformContinuous
  letI : CompleteSpace F.range := cr.completeSpace_coe
  have sur : F.range = ⊤ := by
    apply (Submodule.orthogonal_eq_bot_iff).mp
    apply eq_bot_iff.mpr
    intro x hx
    have h : (x,conj z • x) ∈ Q.adjoint := by
      apply (Submodule.mem_adjoint_iff Q _).mpr
      intro u v huv
      have he : ⟪v - z • u,x⟫_ℂ = 0 := hx (F ⟨(u,v),huv⟩) ⟨_,rfl⟩
      rw [inner_sub_left,inner_smul_left] at he
      rw [inner_smul_right]
      exact he
    rw [ha] at h
    have t := p4Q2PZ37BDT_lower Q ha (conj z) h
    rw [sub_self,norm_zero,Complex.conj_im,abs_neg] at t
    exact norm_le_zero_iff.mp (le_of_mul_le_mul_left (by simpa using t : |z.im| * ‖x‖ ≤ |z.im| * 0) hp)
  let e := ContinuousLinearEquiv.ofBijective F (LinearMap.ker_eq_bot.mpr hl.injective) sur
  let R := X.comp e.symm.toContinuousLinearMap
  have eq (f : H) : F (e.symm f) = f := e.apply_symm_apply f
  refine ⟨R,R.opNorm_le_bound (by positivity) (fun f => ?_),?_⟩
  · simpa only [eq] using low (e.symm f)
  · intro f x
    constructor
    · rintro rfl
      have t : Y (e.symm f) - z • R f = f := eq f
      rw [← sub_eq_iff_eq_add.mp t]
      exact (e.symm f).property
    · intro h
      let w : Q := ⟨(x,f + z • x),h⟩
      have he : e.symm f = w := hl.injective ((eq f).trans (add_sub_cancel_right f (z • x)).symm)
      exact congrArg X he

theorem p4Q2PZ37BDT_real {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H)) (P : Submodule ℝ (H × H))
    (Q : Submodule ℂ (CX(H) × CX(H)))
    (hq : ∀ x y : CX(H), (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P)
    (t : ℝ) : InvC(CX(H),Q,(t : ℂ)) ↔ InvOS(H,P,t) := by
  have shift (f x : CX(H)) :
      (x,f + (t : ℂ) • x) ∈ Q ↔
      (x.fst,f.fst + t • x.fst) ∈ P ∧ (x.snd,f.snd + t • x.snd) ∈ P := by
    rw [hq,hm.1]
    simp
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  constructor
  · rintro ⟨R,hr⟩
    let i : H → CX(H) := fun x => toLp 2 (x,0)
    have ci : Continuous i := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
    let A : H →L[ℝ] H :=
      { toFun := fun x => (R (i x)).fst
        map_add' := by
          intro x y
          have eq : i (x+y) = i x + i y := by simp [i,← WithLp.toLp_add]
          rw [eq,map_add,add_fst]
        map_smul' := by
          intro a x
          have eq : i (a • x) = (a : ℂ) • i x := by rw [hm.1]; simp [i]
          rw [eq,map_smul,hm.1]
          simp
        cont := (WithLp.continuous_fst ..).comp (R.continuous.comp ci) }
    refine ⟨A,?_⟩
    intro f x
    constructor
    · rintro rfl
      exact ((shift _ _).1 ((hr (i f) _).mp rfl)).1
    · intro h
      have h0 : ((i x).snd,(i f).snd + t • (i x).snd) ∈ P := by
        simp [i]
        exact P.zero_mem
      exact congrArg WithLp.fst ((hr (i f) (i x)).mpr ((shift _ _).mpr ⟨h,h0⟩))
  · rintro ⟨R,hr⟩
    let A : CX(H) →L[ℂ] CX(H) :=
      { toFun := fun x => toLp 2 (R x.fst,R x.snd)
        map_add' := by intro x y; simp [← WithLp.toLp_add]
        map_smul' := by
          intro a x
          rw [RingHom.id_apply,hm.1,hm.1]
          simp [map_sub]
        cont := e.symm.continuous.comp ((R.continuous.comp (WithLp.continuous_fst ..)).prodMk
          (R.continuous.comp (WithLp.continuous_snd ..))) }
    refine ⟨A,?_⟩
    intro f x
    rw [shift,← hr,← hr]
    exact ⟨fun h => ⟨congrArg WithLp.fst h,congrArg WithLp.snd h⟩,
      fun h => e.injective (Prod.ext h.1 h.2)⟩

set_option quotPrecheck false
local notation "ComplexGap(" H "," P "," v ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)),
    (∀ x y : CX(H), (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P) ∧
    IsClosed (Q : Set (CX(H) × CX(H))) ∧
    (∀ x y z : CX(H), (x,y) ∈ Q → (x,z) ∈ Q → y = z) ∧
    Dense {x : CX(H) | ∃ y : CX(H), (x,y) ∈ Q} ∧ Q.adjoint = Q ∧
    (∀ x : CX(H), (x,0) ∈ Q ↔ ∃ a : ℂ, x = a • toLp 2 (v,(0:H))) ∧
    (∀ x y : CX(H), (x,y) ∈ Q → (⟪x,y⟫_ℂ).im = 0 ∧ (7/23040:ℝ) *
      ‖x - ⟪toLp 2 (v,(0:H)),x⟫_ℂ • toLp 2 (v,(0:H))‖^2 ≤ (⟪x,y⟫_ℂ).re) ∧
    (∀ t : ℝ, InvC(CX(H),Q,(t:ℂ)) ↔ InvOS(H,P,t)) ∧
    (∀ z : ℂ, z.im ≠ 0 → ∃ R : CX(H) →L[ℂ] CX(H), ‖R‖ ≤ |z.im|⁻¹ ∧
      ∀ f x : CX(H), R f = x ↔ (x,f + z • x) ∈ Q) ∧
    {z : ℂ | ¬ InvC(CX(H),Q,z)} = Complex.ofReal '' {t : ℝ | ¬ InvOS(H,P,t)} ∧
    (0:ℂ) ∈ {z : ℂ | ¬ InvC(CX(H),Q,z)} ∧
    {z : ℂ | ¬ InvC(CX(H),Q,z)} ⊆ ({0} : Set ℂ) ∪ Complex.ofReal '' Set.Ici (7/23040))

set_option quotPrecheck true

theorem p4Q2PZ37BDT_gap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H))
    (P : Submodule ℝ (H × H)) (v : H) (hc : IsClosed (P : Set (H × H)))
    (hu : ∀ x y z : H, (x,y) ∈ P → (x,z) ∈ P → y = z)
    (hd : Dense {x : H | ∃ y : H, (x,y) ∈ P})
    (ha : ∀ x y : H, (x,y) ∈ P ↔ ∀ u w : H, (u,w) ∈ P → ⟪w,x⟫_ℝ = ⟪u,y⟫_ℝ)
    (he : ∀ x y : H, (x,y) ∈ P → (7/23040:ℝ) * ‖x - ⟪v,x⟫_ℝ • v‖^2 ≤ ⟪x,y⟫_ℝ)
    (hv : ∀ x : H, (x,0) ∈ P ↔ ∃ r : ℝ, x = r • v)
    (h0 : ¬ InvOS(H,P,0))
    (hg : {t : ℝ | ¬ InvOS(H,P,t)} ⊆ ({0} : Set ℝ) ∪ Set.Ici (7/23040)) :
    ComplexGap(H,P,v) := by
  obtain ⟨Q,hq⟩ := p4Q2PZ37BDT_graph hm P
  obtain ⟨cl,un,de⟩ := p4Q2PZ37BDT_domain P Q hq hc hu hd
  have adj := p4Q2PZ37BDT_adjoint hm P Q hq ha
  have real := p4Q2PZ37BDT_real hm P Q hq
  have nr := p4Q2PZ37BDT_nonreal Q adj cl
  have eq : {z : ℂ | ¬ InvC(CX(H),Q,z)} = Complex.ofReal '' {t : ℝ | ¬ InvOS(H,P,t)} := by
    ext z
    constructor
    · intro hz
      by_cases h : z.im = 0
      · have e : (z.re : ℂ) = z := Complex.ext rfl (by simp [h])
        exact ⟨z.re,fun ht => hz (e ▸ (real z.re).mpr ht),e⟩
      · obtain ⟨R,_,hr⟩ := nr z h
        exact False.elim (hz ⟨R,hr⟩)
    · rintro ⟨t,ht,rfl⟩ hi
      exact ht ((real t).mp hi)
  refine ⟨Q,hq,cl,un,de,adj,p4Q2PZ37BDT_vacuum hm P Q hq v hv,
    p4Q2PZ37BDT_energy hm P Q hq ha v he,real,nr,eq,?_,?_⟩
  · rw [eq]
    exact ⟨0,by simpa only [Set.mem_setOf_eq,zero_smul] using h0,Complex.ofReal_zero⟩
  · rw [eq]
    rintro _ ⟨t,ht,rfl⟩
    rcases hg ht with h|h
    · exact Or.inl (show (t:ℂ) = 0 by rw [show t = 0 from h,Complex.ofReal_zero])
    · exact Or.inr ⟨t,h,rfl⟩

theorem p4Q2PZ37BDT_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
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
      PhysicalOS((B^2).kerᗮ,I,A,j a,T,Φ,V,L) ∧ ComplexOS(LinearMap.range I) ∧
      ∃ (_ip : InnerProductSpace ℂ CX(LinearMap.range I)) (P : Submodule ℝ (LinearMap.range I × LinearMap.range I))
        (v : LinearMap.range I) (S : ℝ≥0 → (LinearMap.range I →L[ℝ] LinearMap.range I)),
        ModelOS(LinearMap.range I) ∧ v.val = j a ∧ (∀ x y, (x,y) ∈ P ↔ RG(S,x,-y)) ∧
        (∀ x, (S 2 x).val = (A^2) x.val) ∧ ComplexGap(LinearMap.range I,P,v) := by
  refine Exists.elim (p4Q2PZ37BDS_joint beta hn hb) (fun μ tail1 => ⟨μ,?_⟩)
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
  refine ⟨tail53.1,tail53.2,?_⟩
  obtain ⟨ip,hm,_⟩ := tail53.2
  letI := ip
  obtain ⟨cp,J,t56⟩ := tail53.1.2
  letI := cp
  have hv := t56.2.2.1
  obtain ⟨U,t61⟩ := t56.2.2.2.2
  obtain ⟨S,t71⟩ := t61.2.2.2.2.2.2.2.2.2
  have h2 := t71.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P,hc,hr,hu,hd,_,ha,he,hk,_,_,h0,hg⟩ := t71.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact ⟨ip,P,J (1,0),S,hm,hv,hr,h2,p4Q2PZ37BDT_gap hm P (J (1,0)) hc hu hd ha he hk (by simpa only [Set.mem_setOf_eq,zero_smul] using h0) hg⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_domain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_vacuum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_energy
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_nonreal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_real
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_gap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDT_joint
