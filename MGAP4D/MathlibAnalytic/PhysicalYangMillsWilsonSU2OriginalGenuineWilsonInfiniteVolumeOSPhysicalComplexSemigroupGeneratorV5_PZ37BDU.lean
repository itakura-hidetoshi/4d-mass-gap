import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalComplexHamiltonianGapV5_PZ37BDT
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

set_option quotPrecheck false
local notation "InvC(" H "," Q "," z ")" =>
  (∃ R : H →L[ℂ] H, ∀ f x : H, R f = x ↔ (x,f + (z : ℂ) • x) ∈ Q)



local notation "LiftOS(" S "," W ")" =>
  (∀ (t : ℝ≥0) x, W t x = toLp 2 (S t (WithLp.fst x),S t (WithLp.snd x)))
local notation "FlowOS(" H "," S "," Q "," v ")" =>
  (∃ W : ℝ≥0 → (CX(H) →L[ℂ] CX(H)), LiftOS(S,W) ∧
    W 0 = 1 ∧ (∀ s t, W (s+t) = W s * W t) ∧
    (∀ t, (W t).adjoint = W t) ∧ (∀ t, (W t).IsPositive) ∧
    (∀ t, ‖W t‖ ≤ 1) ∧ (∀ x, Continuous (fun t => W t x)) ∧
    (∀ t, W t (toLp 2 (v,(0:H))) = toLp 2 (v,(0:H))) ∧
    (∀ t x, ⟪toLp 2 (v,(0:H)),x⟫_ℂ = 0 →
      ‖W t x‖ ≤ Real.exp (-(7/23040 : ℝ) * t) * ‖x‖) ∧
    (∀ x y : CX(H), (x,y) ∈ Q ↔ RG(W,x,-y)) ∧
    {x : CX(H) | ∃ y, RG(W,x,y)} = {x : CX(H) | ∃ y, (x,y) ∈ Q} ∧
    (∀ t (x : H), W t (toLp 2 (x,(0:H))) = toLp 2 (S t x,(0:H))))

set_option quotPrecheck true

set_option quotPrecheck false
local notation "EvolveOS(" H "," P "," v "," S ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)),
    FlowOS(H,S,Q,v) ∧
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

theorem p4Q2PZ37BDU_lift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H)) (S : ℝ≥0 → (H →L[ℝ] H)) :
    ∃ W : ℝ≥0 → (CX(H) →L[ℂ] CX(H)), LiftOS(S,W) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  let W (t : ℝ≥0) : CX(H) →L[ℂ] CX(H) :=
    { toFun := fun x => toLp 2 (S t x.fst,S t x.snd)
      map_add' := by intro x y; simp [← WithLp.toLp_add]
      map_smul' := by
        intro a x
        rw [RingHom.id_apply,hm.1,hm.1]
        simp [map_sub]
      cont := e.symm.continuous.comp (((S t).continuous.comp (WithLp.continuous_fst ..)).prodMk
        ((S t).continuous.comp (WithLp.continuous_snd ..))) }
  exact ⟨W,fun _ _ => rfl⟩

theorem p4Q2PZ37BDU_laws {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (S : ℝ≥0 → (H →L[ℝ] H))
    (W : ℝ≥0 → (CX(H) →L[ℂ] CX(H))) (hw : LiftOS(S,W))
    (h0 : S 0 = 1) (ha : ∀ s t, S (s+t) = S s * S t) :
    W 0 = 1 ∧ ∀ s t, W (s+t) = W s * W t := by
  constructor
  · apply ContinuousLinearMap.ext
    intro x
    rw [hw,h0]
    rfl
  · intro s t
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.mul_apply,hw,hw,hw,ha]
    rfl

theorem p4Q2PZ37BDU_adjoint {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H))
    (S : ℝ≥0 → (H →L[ℝ] H)) (W : ℝ≥0 → (CX(H) →L[ℂ] CX(H))) (hw : LiftOS(S,W))
    (hs : ∀ t, (S t).adjoint = S t) : ∀ t, (W t).adjoint = W t := by
  intro t
  have h := (ContinuousLinearMap.eq_adjoint_iff (S t) (S t)).mp (hs t).symm
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  rw [hm.2,hm.2,hw,hw]
  simp only [toLp_fst,toLp_snd,h]

theorem p4Q2PZ37BDU_positive {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] (W : ℝ≥0 → (X →L[ℂ] X)) (ha : ∀ s t, W (s+t) = W s * W t)
    (hs : ∀ t, (W t).adjoint = W t) : ∀ t, (W t).IsPositive := by
  intro t
  have h := ContinuousLinearMap.isPositive_adjoint_comp_self (W (t/2))
  rw [hs] at h
  have e : W t = W (t/2) * W (t/2) := by rw [← ha,add_halves]
  rw [e]
  exact h

theorem p4Q2PZ37BDU_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (S : ℝ≥0 → (H →L[ℝ] H))
    (W : ℝ≥0 → (CX(H) →L[ℂ] CX(H))) (hw : LiftOS(S,W))
    (t : ℝ≥0) (x : CX(H)) (a : ℝ) (ha : 0 ≤ a)
    (hf : ‖S t x.fst‖ ≤ a * ‖x.fst‖) (hs : ‖S t x.snd‖ ≤ a * ‖x.snd‖) :
    ‖W t x‖ ≤ a * ‖x‖ := by
  have h : ‖W t x‖^2 ≤ (a * ‖x‖)^2 := by
    rw [hw,prod_norm_sq_eq_of_L2,mul_pow,prod_norm_sq_eq_of_L2,mul_add,← mul_pow,← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf 2) (pow_le_pow_left₀ (norm_nonneg _) hs 2)
  nlinarith [norm_nonneg (W t x),mul_nonneg ha (norm_nonneg x)]

theorem p4Q2PZ37BDU_decay {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H))
    (S : ℝ≥0 → (H →L[ℝ] H)) (W : ℝ≥0 → (CX(H) →L[ℂ] CX(H))) (hw : LiftOS(S,W))
    (v : H) (hd : ∀ t x, ⟪v,x⟫_ℝ = 0 → ‖S t x‖ ≤ Real.exp (-(7/23040 : ℝ) * t) * ‖x‖) :
    ∀ t x, ⟪toLp 2 (v,(0:H)),x⟫_ℂ = 0 →
      ‖W t x‖ ≤ Real.exp (-(7/23040 : ℝ) * t) * ‖x‖ := by
  intro t x hx
  apply p4Q2PZ37BDU_bound S W hw t x _ (Real.exp_pos _).le
  · apply hd
    simpa [hm.2] using congrArg Complex.re hx
  · apply hd
    simpa [hm.2] using congrArg Complex.im hx

theorem p4Q2PZ37BDU_limit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (S : ℝ≥0 → (H →L[ℝ] H))
    (W : ℝ≥0 → (CX(H) →L[ℂ] CX(H))) (hw : LiftOS(S,W)) (x y : CX(H)) :
    RG(W,x,y) ↔ RG(S,x.fst,y.fst) ∧ RG(S,x.snd,y.snd) := by
  let F := fun h : ℝ => h⁻¹ • (W (Real.toNNReal h) x - x)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  have eq (h : ℝ) : e (F h) =
      (h⁻¹ • (S (Real.toNNReal h) x.fst - x.fst),
       h⁻¹ • (S (Real.toNNReal h) x.snd - x.snd)) := by
    unfold F
    rw [hw]
    rfl
  change Tendsto F _ (𝓝 y) ↔ _
  constructor
  · intro h
    have t := (e.continuous.tendsto y).comp h
    simp only [Function.comp_def,eq] at t
    exact ⟨t.fst_nhds,t.snd_nhds⟩
  · rintro ⟨h₁,h₂⟩
    have t : Tendsto (e ∘ F) (𝓝[>] (0 : ℝ)) (𝓝 (e y)) := by
      simp only [Function.comp_def,eq]
      exact h₁.prodMk_nhds h₂
    simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using
      (e.symm.continuous.tendsto (e y)).comp t

theorem p4Q2PZ37BDU_generator {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (S : ℝ≥0 → (H →L[ℝ] H))
    (W : ℝ≥0 → (CX(H) →L[ℂ] CX(H))) (hw : LiftOS(S,W))
    (P : Submodule ℝ (H × H)) (Q : Submodule ℂ (CX(H) × CX(H)))
    (hr : ∀ x y : H, (x,y) ∈ P ↔ RG(S,x,-y))
    (hq : ∀ x y : CX(H), (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P) :
    (∀ x y : CX(H), (x,y) ∈ Q ↔ RG(W,x,-y)) ∧
    {x : CX(H) | ∃ y, RG(W,x,y)} = {x : CX(H) | ∃ y, (x,y) ∈ Q} := by
  have h (x y : CX(H)) : (x,y) ∈ Q ↔ RG(W,x,-y) := by
    rw [hq,hr,hr,p4Q2PZ37BDU_limit S W hw]
    rfl
  refine ⟨h,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨-y,(h _ _).mpr (by simpa only [neg_neg] using hy)⟩
  · rintro ⟨y,hy⟩
    exact ⟨-y,(h _ _).mp hy⟩

theorem p4Q2PZ37BDU_flow {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H))
    (P : Submodule ℝ (H × H)) (Q : Submodule ℂ (CX(H) × CX(H)))
    (S : ℝ≥0 → (H →L[ℝ] H)) (v : H)
    (hr : ∀ x y : H, (x,y) ∈ P ↔ RG(S,x,-y))
    (hq : ∀ x y : CX(H), (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P)
    (h0 : S 0 = 1) (ha : ∀ s t, S (s+t) = S s * S t)
    (hs : ∀ t, (S t).adjoint = S t) (hn : ∀ t, ‖S t‖ ≤ 1)
    (hc : ∀ x, Continuous (fun t => S t x)) (hv : ∀ t, S t v = v)
    (hd : ∀ t x, ⟪v,x⟫_ℝ = 0 → ‖S t x‖ ≤ Real.exp (-(7/23040 : ℝ) * t) * ‖x‖) :
    FlowOS(H,S,Q,v) := by
  obtain ⟨W,hw⟩ := p4Q2PZ37BDU_lift hm S
  obtain ⟨w0,wa⟩ := p4Q2PZ37BDU_laws S W hw h0 ha
  have ws := p4Q2PZ37BDU_adjoint hm S W hw hs
  obtain ⟨gen,dom⟩ := p4Q2PZ37BDU_generator S W hw P Q hr hq
  refine ⟨W,hw,w0,wa,ws,p4Q2PZ37BDU_positive W wa ws,?_,?_,?_,
    p4Q2PZ37BDU_decay hm S W hw v hd,gen,dom,?_⟩
  · intro t
    have b (x : H) : ‖S t x‖ ≤ 1 * ‖x‖ :=
      ((S t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hn t) (norm_nonneg x))
    exact (W t).opNorm_le_bound zero_le_one (fun x =>
      p4Q2PZ37BDU_bound S W hw t x 1 zero_le_one (b _) (b _))
  · intro x
    simp only [hw]
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp
      ((hc x.fst).prodMk (hc x.snd))
  · intro t
    simp [hw,hv]
  · intro t x
    simp [hw]

theorem p4Q2PZ37BDU_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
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
      ∃ (_cp : CompleteSpace (LinearMap.range I)) (_ip : InnerProductSpace ℂ CX(LinearMap.range I)) (P : Submodule ℝ (LinearMap.range I × LinearMap.range I))
        (v : LinearMap.range I) (S : ℝ≥0 → (LinearMap.range I →L[ℝ] LinearMap.range I)),
        ModelOS(LinearMap.range I) ∧ v.val = j a ∧ (∀ x y, (x,y) ∈ P ↔ RG(S,x,-y)) ∧
        (∀ x, (S 2 x).val = (A^2) x.val) ∧ EvolveOS(LinearMap.range I,P,v,S) := by
  refine Exists.elim (p4Q2PZ37BDT_joint beta hn hb) (fun μ tail1 => ⟨μ,?_⟩)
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
  refine ⟨tail53.1,tail53.2.1,?_⟩
  obtain ⟨ip,hm,_⟩ := tail53.2.1
  letI := ip
  obtain ⟨cp,J,t56⟩ := tail53.1.2
  letI := cp
  have hv := t56.2.2.1
  obtain ⟨U,t61⟩ := t56.2.2.2.2
  obtain ⟨S,t71⟩ := t61.2.2.2.2.2.2.2.2.2
  have h2 := t71.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P,hc,hr,hu,hd,_,ha,he,hk,_,_,h0,hg⟩ := t71.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Q,hq⟩ := p4Q2PZ37BDT_gap hm P (J (1,0)) hc hu hd ha he hk
    (by simpa only [Set.mem_setOf_eq,zero_smul] using h0) hg
  refine ⟨cp,ip,P,J (1,0),S,hm,hv,hr,h2,Q,?_,hq⟩
  exact p4Q2PZ37BDU_flow hm P Q S (J (1,0)) hr hq.1 t71.2.1 t71.2.2.1
    t71.2.2.2.1 t71.2.2.2.2.2.1 t71.2.2.2.2.2.2.1 t71.2.2.2.2.2.2.2.1 t71.2.2.2.2.2.2.2.2.1

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_laws
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_limit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_flow
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDU_joint
