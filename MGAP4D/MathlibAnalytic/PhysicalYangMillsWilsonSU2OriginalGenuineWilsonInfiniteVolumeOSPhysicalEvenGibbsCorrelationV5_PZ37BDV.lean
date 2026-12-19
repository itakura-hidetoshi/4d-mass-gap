import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalComplexSemigroupGeneratorV5_PZ37BDU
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
local notation "PathOS(" μ "," f "," g "," n ")" =>
  (∫ U, f (Theta U) * g (Tr (-Axis 0 n) U) ∂μ)
local notation "Stamp(" n ")" => ((2 : ℝ≥0) * (n : ℝ≥0))
local notation "EmbedOS(" H "," x ")" => toLp 2 (x,(0:H))
local notation "Samples(" M "," A "," W "," μ "," j "," D ")" =>
  ((∀ (n : ℕ) (x y : CX(M)), ⟪x,W (Stamp(n)) y⟫_ℂ =
    (⟨⟪x.fst.val,(A^(2*n)) y.fst.val⟫_ℝ + ⟪x.snd.val,(A^(2*n)) y.snd.val⟫_ℝ,
      ⟪x.fst.val,(A^(2*n)) y.snd.val⟫_ℝ - ⟪x.snd.val,(A^(2*n)) y.fst.val⟫_ℝ⟩ : ℂ)) ∧
   (∀ (f g : D) (n : ℕ),
     (PathOS(μ,f.val,g.val,(2*n)) : ℂ) =
       ⟪EmbedOS(M,Submodule.orthogonalProjection M (j f)),
         W (Stamp(n)) (EmbedOS(M,Submodule.orthogonalProjection M (j g)))⟫_ℂ +
       (if n = 0 then (⟪j f - Submodule.starProjection M (j f),j g - Submodule.starProjection M (j g)⟫_ℝ : ℂ) else 0)))
local notation "FlowOS(" H "," S "," Q "," v "," A "," μ "," j "," D ")" =>
  (∃ W : ℝ≥0 → (CX(H) →L[ℂ] CX(H)), Samples(H,A,W,μ,j,D) ∧ LiftOS(S,W) ∧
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
local notation "EvolveOS(" H "," P "," v "," S "," A "," μ "," j "," D ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)),
    FlowOS(H,S,Q,v,A,μ,j,D) ∧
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

theorem p4Q2PZ37BDV_range {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : H) (hv : ⟪v,v⟫_ℝ = 1) (K : Submodule ℝ H) [CompleteSpace K]
    (mem : ∀ y, y ∈ K ↔ ⟪v,y⟫_ℝ = 0) (A : H →L[ℝ] H) (fix : A v = v)
    (B : K →L[ℝ] K) (act : ∀ z : K, (B z).val = A z.val) (ad : B.adjoint = B)
    (I : (ℝ × (B^2).kerᗮ) →ₗ[ℝ] H) (form : ∀ x, I x = x.1 • v + x.2.val.val) :
    ∀ x : H, (A^2) x ∈ LinearMap.range I := by
  intro x
  let r := ⟪v,x⟫_ℝ
  have hx : x - r • v ∈ K := by
    rw [mem,inner_sub_right,real_inner_smul_right,hv,mul_one]
    exact sub_self _
  let z : K := ⟨x - r • v,hx⟩
  have h := (p4Q2PZ37BDH_split (B^2) (p4Q2PZ37BDH_square B ad).1).2.2 z
  refine ⟨(r,⟨(B^2) z,h⟩),?_⟩
  rw [form]
  change r • v + ((B^2) z).val = (A^2) x
  have sq : (B^2) z = B (B z) := by rw [pow_two,ContinuousLinearMap.mul_apply]
  rw [sq,act,act,pow_two,ContinuousLinearMap.mul_apply]
  change r • v + A (A (x - r • v)) = _
  rw [map_sub,map_smul,fix,map_sub,map_smul,fix]
  abel

theorem p4Q2PZ37BDV_null {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : Submodule ℝ H) [CompleteSpace M]
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (ran : ∀ x, (A^2) x ∈ M) :
    ∀ y, A (y - M.starProjection y) = 0 := by
  intro y
  let r := y - M.starProjection y
  have h : r ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have u : ⟪(A^2) r,r⟫_ℝ = 0 := h _ (ran r)
  rw [real_inner_comm,(p4Q2PZ37BDH_square A ad).2.2] at u
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp u)

theorem p4Q2PZ37BDV_zero {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Submodule ℝ H) [CompleteSpace M] (x y : H) :
    ⟪x,y⟫_ℝ = ⟪M.starProjection x,M.starProjection y⟫_ℝ +
      ⟪x - M.starProjection x,y - M.starProjection y⟫_ℝ := by
  have a : x - M.starProjection x ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have b : y - M.starProjection y ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have u : ⟪M.starProjection y,x - M.starProjection x⟫_ℝ = 0 :=
    a _ (M.orthogonalProjection y).property
  have w : ⟪M.starProjection x,y - M.starProjection y⟫_ℝ = 0 :=
    b _ (M.orthogonalProjection x).property
  rw [real_inner_comm,inner_sub_left] at u
  rw [inner_sub_right] at w
  rw [inner_sub_left,inner_sub_right,inner_sub_right]
  linarith

theorem p4Q2PZ37BDV_power {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Submodule ℝ H) [CompleteSpace M] (A : H →L[ℝ] H)
    (h : ∀ y, A (y - M.starProjection y) = 0) (n : ℕ) (y : H) :
    (A^(n+1)) y = (A^(n+1)) (M.starProjection y) := by
  have e := h y
  rw [map_sub,sub_eq_zero] at e
  rw [pow_succ,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,e]

theorem p4Q2PZ37BDV_even {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Submodule ℝ H) (A : H →L[ℝ] H) (S : ℝ≥0 → (M →L[ℝ] M))
    (z : S 0 = 1) (law : ∀ s t, S (s+t) = S s * S t)
    (two : ∀ x, (S 2 x).val = (A^2) x.val) (n : ℕ) (x : M) :
    (S (Stamp(n)) x).val = (A^(2*n)) x.val := by
  induction n with
  | zero => simp [z]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,add_comm,law,ContinuousLinearMap.mul_apply,two,ih,
      Nat.mul_succ,add_comm (2*n),pow_add,ContinuousLinearMap.mul_apply]

theorem p4Q2PZ37BDV_project {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : Submodule ℝ H) [CompleteSpace M] (A : H →L[ℝ] H)
    (ad : A.adjoint = A) (ran : ∀ x, (A^2) x ∈ M)
    (S : ℝ≥0 → (M →L[ℝ] M)) (z : S 0 = 1) (law : ∀ s t, S (s+t) = S s * S t)
    (two : ∀ x, (S 2 x).val = (A^2) x.val) (n : ℕ) (x y : H) :
    ⟪x,(A^(2*n)) y⟫_ℝ = ⟪M.orthogonalProjection x,S (Stamp(n)) (M.orthogonalProjection y)⟫_ℝ +
      (if n = 0 then ⟪x - M.starProjection x,y - M.starProjection y⟫_ℝ else 0) := by
  cases n with
  | zero =>
    rw [Nat.cast_zero,mul_zero,mul_zero,pow_zero,z,if_pos rfl]
    exact p4Q2PZ37BDV_zero M x y
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n),add_zero]
    let u := S (Stamp(Nat.succ n)) (M.orthogonalProjection y)
    have h : (A^(2*(n+1))) y = u.val := by
      unfold u
      rw [p4Q2PZ37BDV_even M A S z law two,Nat.mul_succ]
      exact p4Q2PZ37BDV_power M A (p4Q2PZ37BDV_null M A ad ran) (2*n+1) y
    rw [h]
    have a : x - M.starProjection x ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have e : ⟪u.val,x - M.starProjection x⟫_ℝ = 0 := a _ u.property
    rw [real_inner_comm,inner_sub_left,sub_eq_zero] at e
    exact e

theorem p4Q2PZ37BDV_complex {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Submodule ℝ H) [InnerProductSpace ℂ CX(M)] (hm : ModelOS(M))
    (A : H →L[ℝ] H) (S : ℝ≥0 → (M →L[ℝ] M))
    (W : ℝ≥0 → (CX(M) →L[ℂ] CX(M))) (hw : LiftOS(S,W))
    (z : S 0 = 1) (law : ∀ s t, S (s+t) = S s * S t)
    (two : ∀ x, (S 2 x).val = (A^2) x.val) (n : ℕ) (x y : CX(M)) :
    ⟪x,W (Stamp(n)) y⟫_ℂ =
    (⟨⟪x.fst.val,(A^(2*n)) y.fst.val⟫_ℝ + ⟪x.snd.val,(A^(2*n)) y.snd.val⟫_ℝ,
      ⟪x.fst.val,(A^(2*n)) y.snd.val⟫_ℝ - ⟪x.snd.val,(A^(2*n)) y.fst.val⟫_ℝ⟩ : ℂ) := by
  rw [hm.2,hw,← p4Q2PZ37BDV_even M A S z law two n y.fst,
    ← p4Q2PZ37BDV_even M A S z law two n y.snd]
  rfl

theorem p4Q2PZ37BDV_embed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [InnerProductSpace ℂ CX(H)] (hm : ModelOS(H)) (S : ℝ≥0 → (H →L[ℝ] H))
    (W : ℝ≥0 → (CX(H) →L[ℂ] CX(H))) (hw : LiftOS(S,W)) (t : ℝ≥0) (x y : H) :
    ⟪EmbedOS(H,x),W t (EmbedOS(H,y))⟫_ℂ = (⟪x,S t y⟫_ℝ : ℂ) := by
  rw [hm.2,hw]
  apply Complex.ext <;> simp

theorem p4Q2PZ37BDV_samples {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : Submodule ℝ H) [CompleteSpace M] [InnerProductSpace ℂ CX(M)]
    (hm : ModelOS(M)) (A : H →L[ℝ] H) (ad : A.adjoint = A) (ran : ∀ x, (A^2) x ∈ M)
    (S : ℝ≥0 → (M →L[ℝ] M)) (W : ℝ≥0 → (CX(M) →L[ℂ] CX(M))) (hw : LiftOS(S,W))
    (z : S 0 = 1) (law : ∀ s t, S (s+t) = S s * S t)
    (two : ∀ x, (S 2 x).val = (A^2) x.val)
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n)) :
    Samples(M,A,W,μ,j,D) := by
  refine ⟨p4Q2PZ37BDV_complex M hm A S W hw z law two,?_⟩
  intro f g n
  simp only [← Complex.ofReal_mul,integral_complex_ofReal]
  rw [← mat f g (2*n),p4Q2PZ37BDV_project M A ad ran S z law two,p4Q2PZ37BDV_embed hm S W hw]
  simp only [Complex.ofReal_add,apply_ite Complex.ofReal,Complex.ofReal_zero]

theorem p4Q2PZ37BDV_seed (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      Law beta μ ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
      (∀ f g : D, ∀ n : ℕ, ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n)) ∧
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
  obtain ⟨_,res⟩ := p4Q2PZ37BDL_graph V L eq _ co
  obtain ⟨x,hx⟩ := exists_ne (0 : (B^2).kerᗮ)
  have hm : T x ∈ (V : Set (B^2).kerᗮ) := by rw [hdv]; exact p4Q2PZ37BDK_series T step x
  have onto (z : (B^2).kerᗮ) : ∃ u : V, u.val + L u = z := by
    obtain ⟨R,_,hR⟩ := res (-1) (by norm_num)
    obtain ⟨u,hu,lu⟩ := (hR z (R z)).mp rfl
    refine ⟨u,?_⟩
    rw [lu,hu,neg_one_smul]
    abel
  have gap := p4Q2PZ37BDO_gap V L dv eq co
  have embedding := p4Q2PZ37BDO_embedding (j a) hv K mem A fix B act T atT
  obtain ⟨Φ,_,gf,_,hg,_,poly,_,graphG,_,_⟩ := p4Q2PZ37BDN_identify T sa step inj V hdv L hl onto
  obtain ⟨I,vac,ii,form,ip,sqI⟩ := embedding
  obtain ⟨cl,cp,J,jval⟩ := p4Q2PZ37BDP_space I ii ip
  letI : CompleteSpace (LinearMap.range I) := cp
  obtain ⟨U,hf,z,two,law,ua,up,bd,ct,dec⟩ := p4Q2PZ37BDP_evolution T sa step dr ub Φ poly
  have jip (x y) : ⟪J x,J y⟫_ℝ = PairOS x y := by
    change ⟪(J x).val,(J y).val⟫_ℝ = _
    rw [jval,jval,ip]
  obtain ⟨S,move,sz,sl,ss,sp,sb,sc,sv,sd⟩ := p4Q2PZ37BDP_lift J jip U z law
    (fun t x y => by
      have h := ContinuousLinearMap.adjoint_inner_left (U t) y x
      rwa [ua] at h) ct dec
  have recov (x : LinearMap.range I) : (S 2 x).val = (A^2) x.val := by
    obtain ⟨y,rfl⟩ := J.surjective x
    rw [move,two,jval,jval,sqI]
  obtain ⟨o,ti,m,adΦ⟩ := p4Q2PZ37BDQ_calculus T sa step Φ poly
  obtain ⟨F,hF,hU⟩ := hf
  have orbit := p4Q2PZ37BDQ_orbit T inj Φ o ti m gf hg U ct F hF hU
  have res := p4Q2PZ37BDQ_resolvent U z ct (Φ gf) orbit
  have gen := p4Q2PZ37BDQ_generator U z law ct ua (Φ gf) (adΦ gf) res
  obtain ⟨eq,diff,dom⟩ := p4Q2PZ37BDQ_domain U (Φ gf) V L graphG gen
  have full := p4Q2PZ37BDQ_graph J U S move sz sl sc ss V L eq
  have gapR := p4Q2PZ37BDR_gap J S V L jip gap full
  have vj : (J (1,0)).val = j a := by rw [jval,vac]
  have phys : PhysicalOS((B^2).kerᗮ,I,A,j a,T,Φ,V,L) :=
    ⟨cl,cp,J,jval,jip,vj,p4Q2PZ37BDP_norm I ip,U,⟨F,hF,hU⟩,z,two,law,ua,up,bd,
     ct,dec,S,move,sz,sl,ss,sp,sb,sc,sv,sd,recov,eq,diff,dom,full,gapR⟩
  exact ⟨μ,hp,D,H,g,i,c,j,A,a,K,inferInstance,nt,B,f,hi,hd,mat,dj,adj,ha,hv,fix,mem,act,ad,b,pos,hk,
    strict,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,V,L,hdv,dv,hl,⟨⟨T x,hm⟩,fun e => hx (inj (e.trans (map_zero T).symm))⟩,
    gap,Φ,gf,poly,hg,graphG,I,form,phys⟩

theorem p4Q2PZ37BDV_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      Law beta μ ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
      (∀ f g : D, ∀ n : ℕ, ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n)) ∧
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
        (∀ y : H, A (y - (LinearMap.range I).starProjection y) = 0) ∧
        ModelOS(LinearMap.range I) ∧ v.val = j a ∧ (∀ x y, (x,y) ∈ P ↔ RG(S,x,-y)) ∧
        (∀ x, (S 2 x).val = (A^2) x.val) ∧ EvolveOS(LinearMap.range I,P,v,S,A,μ,j,D) := by
  refine Exists.elim (p4Q2PZ37BDV_seed beta hn hb) (fun μ tail1 => ⟨μ,?_⟩)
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
  have extra := tail16.2
  refine ⟨extra.1,?_⟩
  have mat := extra.1
  have tail17 := extra.2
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
  obtain ⟨cp,J,t56⟩ := tail53.2
  letI := cp
  refine ⟨tail53,p4Q2PZ37BDS_complex _,?_⟩
  obtain ⟨ipC,model,_⟩ := p4Q2PZ37BDS_complex (LinearMap.range I)
  letI := ipC
  obtain ⟨U,t61⟩ := t56.2.2.2.2
  obtain ⟨S,t71⟩ := t61.2.2.2.2.2.2.2.2.2
  have recov := t71.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P,hc,hr,hu,hdP,_,haP,heP,hkP,_,_,h0,hgP⟩ := t71.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨Q,hq⟩ := p4Q2PZ37BDT_gap model P (J (1,0)) hc hu hdP haP heP hkP
    (by simpa only [Set.mem_setOf_eq,zero_smul] using h0) hgP
  obtain ⟨W,hw⟩ := p4Q2PZ37BDU_flow model P Q S (J (1,0)) hr hq.1 t71.2.1 t71.2.2.1
    t71.2.2.2.1 t71.2.2.2.2.2.1 t71.2.2.2.2.2.2.1 t71.2.2.2.2.2.2.2.1 t71.2.2.2.2.2.2.2.2.1
  have ran := p4Q2PZ37BDV_range (j a) tail20.1 K tail22.1 A tail21.1 B tail23.1 tail24.1 I tail52.1
  have samples := p4Q2PZ37BDV_samples (LinearMap.range I) model A tail18.1 ran S W hw.1
    t71.2.1 t71.2.2.1 recov μ D j mat
  exact ⟨cp,ipC,P,J (1,0),S,p4Q2PZ37BDV_null _ A tail18.1 ran,model,t56.2.2.1,
    hr,recov,Q,⟨W,samples,hw⟩,hq⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_range
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_null
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_zero
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_power
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_project
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_complex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_embed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_samples
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_seed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDV_joint
