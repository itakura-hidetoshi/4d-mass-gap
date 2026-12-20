import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalGibbsVarianceWilsonLoopDecayV5_PZ37BDX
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
set_option quotPrecheck true
local notation "Ctr(" v "," x ")" => (x - ⟪v,x⟫_ℂ • v)
local notation "Rate(" t ")" => Real.exp (-(7/23040 : ℝ) * (t : ℝ))
local notation "Corr(" v "," W "," t "," x "," y ")" =>
  (⟪x,W t y⟫_ℂ - ⟪x,v⟫_ℂ * ⟪v,y⟫_ℂ)
set_option quotPrecheck false
local notation "BoundOS(" v "," W ")" =>
  (∀ t x, ⟪v,x⟫_ℂ = 0 → ‖W t x‖ ≤ Rate(t) * ‖x‖)
local notation "DecayOS(" v "," W ")" =>
  (∀ t x y, Corr(v,W,t,x,y) = ⟪Ctr(v,x),W t (Ctr(v,y))⟫_ℂ ∧
    ‖Corr(v,W,t,x,y)‖ ≤ Rate(t) * ‖Ctr(v,x)‖ * ‖Ctr(v,y)‖ ∧
    ‖Corr(v,W,t,x,y)‖ ≤ Rate(t) * ‖x‖ * ‖y‖)
local notation "LimitOS(" E "," v "," W ")" =>
  (∃ R : E →L[ℂ] E, (∀ x, R x = ⟪v,x⟫_ℂ • v) ∧
    (∀ t, W t * R = R ∧ R * W t = R ∧ ‖W t - R‖ ≤ Rate(t)) ∧
    Tendsto W atTop (𝓝 R))
set_option quotPrecheck true

local notation "VarOS(" C "," m "," f ")" => (C f f (0:ℕ) - (m f)^2)
local notation "DiffOS(" C "," m "," f "," g "," n ")" => (C f g n - m f * m g)
local notation "EvenRate(" n ")" => Real.exp (-(7/11520 : ℝ) * (n : ℝ))
set_option quotPrecheck false
local notation "GridOS(" C "," m "," F "," r "," v "," W ")" =>
  ((∀ f, ⟪v,F f⟫_ℂ = (m f : ℂ) ∧ ⟪F f,v⟫_ℂ = (m f : ℂ)) ∧
   (∀ f g (n : ℕ), Complex.ofReal (DiffOS(C,m,f,g,n)) =
      ⟪Ctr(v,F f),W (Stamp(n)) (Ctr(v,F g))⟫_ℂ +
      (if n = 0 then (⟪r f,r g⟫_ℝ : ℂ) else 0)) ∧
   (∀ f g (n : ℕ), 0 < n → |DiffOS(C,m,f,g,n)| ≤
      EvenRate(n) * ‖Ctr(v,F f)‖ * ‖Ctr(v,F g)‖) ∧
   (∀ f, VarOS(C,m,f) = ‖Ctr(v,F f)‖^2 + ‖r f‖^2) ∧
   (∀ f g (n : ℕ), |DiffOS(C,m,f,g,n)| ≤
      EvenRate(n) * Real.sqrt (VarOS(C,m,f)) * Real.sqrt (VarOS(C,m,g))))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "ResultOS(" M "," v "," W "," μ "," j "," D ")" =>
  (DecayOS(EmbedOS(M,v),W) ∧ LimitOS(CX(M),EmbedOS(M,v),W) ∧
    GridOS((fun (f g : D) (n : ℕ) => (PathOS(μ,f.val,g.val,(2*n)) : ℝ)),
      (fun f : D => (∫ U, f.val U ∂μ : ℝ)),
      (fun f : D => EmbedOS(M,Submodule.orthogonalProjection M (j f))),
      (fun f : D => j f - Submodule.starProjection M (j f)),EmbedOS(M,v),W))
set_option quotPrecheck true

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
local notation "WilsonX" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "Supp" => (fun p : Walk => List.toFinset (List.map Prod.fst p))
local notation "ClosedW" => {p : Walk // ∃ a : Site, Joins p a a}
local notation "Coord" => (fun p : ClosedW => (ContinuousMap.mk (WilsonX (Subtype.val p))
  (And.left (p4Q2PZ37BCO_observable (Subtype.val p))) : Obs))
local notation "AvgX(" μ "," f ")" => (∫ U, f U ∂μ)
local notation "GVar(" μ "," f ")" => ((∫ U, (f U)^2 ∂μ) - AvgX(μ,f)^2)
local notation "OVar(" μ "," f ")" => ((∫ U, f (Theta U) * f U ∂μ) - AvgX(μ,f)^2)
local notation "DX(" μ "," f "," g "," n ")" =>
  (PathOS(μ,f,g,(2*n)) - AvgX(μ,f) * AvgX(μ,g))
local notation "GX(" μ "," f "," g "," n ")" =>
  (EvenRate(n) * Real.sqrt (GVar(μ,f)) * Real.sqrt (GVar(μ,g)))
set_option quotPrecheck false
local notation "PosX(" p ")" => (∀ e ∈ Supp (Subtype.val p), Front e)
local notation "SliceX(" p ")" =>
  (∀ e ∈ Supp (Subtype.val p), Prod.fst e 0 = 0 ∧ Prod.snd e ≠ 0)
local notation "CompareX(" μ "," f ")" =>
  (0 ≤ OVar(μ,f) ∧ OVar(μ,f) ≤ GVar(μ,f) ∧
   GVar(μ,f) - OVar(μ,f) = (∫ U, (f (Theta U) - f U)^2 ∂μ) / 2)
local notation "LoopsX(" μ ")" =>
  ((∀ p q : ClosedW, PosX(p) → PosX(q) → ∀ n : ℕ,
      |DX(μ,Coord p,Coord q,n)| ≤ GX(μ,Coord p,Coord q,n) ∧
      GX(μ,Coord p,Coord q,n) ≤ EvenRate(n)) ∧
   (∀ p q : ClosedW, SliceX(p) → SliceX(q) →
     OVar(μ,Coord p) = GVar(μ,Coord p) ∧ ∀ n : ℕ,
     |(∫ U, Coord p U * Coord q (Tr (-Axis 0 (2*n)) U) ∂μ) -
       AvgX(μ,Coord p) * AvgX(μ,Coord q)| ≤ EvenRate(n)))
local notation "NewX(" μ "," D ")" =>
  (MeasurePreserving Theta μ μ ∧ (∀ f : D, CompareX(μ,f.val)) ∧
    (∀ f g : D, ∀ n : ℕ, |DX(μ,f.val,g.val,n)| ≤ GX(μ,f.val,g.val,n)) ∧ LoopsX(μ))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "FlowOS(" H "," S "," Q "," v "," A "," μ "," j "," D ")" =>
  (∃ W : ℝ≥0 → (CX(H) →L[ℂ] CX(H)), NewX(μ,D) ∧ ResultOS(H,v,W,μ,j,D) ∧ Samples(H,A,W,μ,j,D) ∧ LiftOS(S,W) ∧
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

local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))
local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopY" => WilsonX (Face SqFace)
local notation "Spatial" => (Field (Equiv.swap (0 : Fin 4) 2) (fun _ => false))
local notation "RatioY(" C ")" => (fun n : ℕ => C (n+1) / C n)
local notation "CapY" => Real.exp (-(7/11520 : ℝ))
local notation "MassY(" t ")" => (-(Real.log t)/2)
set_option quotPrecheck false
local notation "CurveY(" μ "," f ")" =>
  (fun n : ℕ => (∫ U, f U * f (Tr (-Axis 0 (2*n)) U) ∂μ : ℝ))
local notation "SeedY(" μ "," f ")" =>
  ((∀ U, f U = LoopY (Spatial U) - (∫ X, LoopY X ∂μ)) ∧
   (∀ U, f (Theta U) = f U) ∧ AvgX(μ,f) = 0 ∧ 0 < Ctwo μ f)
local notation "ShapeY(" C ")" =>
  ((∀ n : ℕ, 0 < C n) ∧ (∀ n : ℕ, C (n+1)^2 ≤ C n * C (n+2)) ∧
   Monotone (RatioY(C)) ∧ ∃ r : ℝ, 0 < r ∧ r ≤ CapY ∧
   Tendsto (RatioY(C)) atTop (𝓝 r) ∧
   (∀ n : ℕ, C 0 * (C 1 / C 0)^n ≤ C n ∧ C n ≤ C 0 * r^n) ∧
   (7/23040 : ℝ) ≤ MassY(r) ∧
   Antitone (fun n : ℕ => MassY(RatioY(C) n)) ∧
   Tendsto (fun n : ℕ => MassY(RatioY(C) n)) atTop (𝓝 (MassY(r))) ∧
   (∀ q : ℝ, 0 < q → ((∃ L : ℝ, ∀ n : ℕ, C n ≤ L * q^n) ↔ r ≤ q)))
local notation "SignalY(" μ "," D "," j "," K "," B ")" =>
  (∃ (u : D) (z : K), SeedY(μ,u.val) ∧ z.val = j u ∧
    (∀ n : ℕ, CurveY(μ,u.val) n = ‖(B^n) z‖^2) ∧ ShapeY(CurveY(μ,u.val)))
set_option quotPrecheck true

theorem p4Q2PZ37BDY_moments {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E) (ad : B.adjoint = B)
    (b : ‖B‖ ≤ Real.exp (-(7/23040 : ℝ))) (x : E) (C : ℕ → ℝ)
    (h : ∀ n : ℕ, C n = ‖(B^n) x‖^2) (n : ℕ) :
    0 ≤ C n ∧ C (n+1) ≤ CapY * C n ∧ C (n+1)^2 ≤ C n * C (n+2) := by
  let y := (B^n) x
  have e : C (n+1) = ‖B y‖^2 := by rw [h,pow_succ' B n,ContinuousLinearMap.mul_apply]
  have f : C (n+2) = ‖(B^2) y‖^2 := by
    rw [h,Nat.add_comm n 2,pow_add,ContinuousLinearMap.mul_apply]
  have a : C n = ‖y‖^2 := h n
  rw [a,e,f]
  refine ⟨sq_nonneg _,?_,?_⟩
  · have k := (B.le_opNorm y).trans (mul_le_mul_of_nonneg_right b (norm_nonneg y))
    have l := pow_le_pow_left₀ (norm_nonneg _) k 2
    rw [mul_pow,← Real.exp_nat_mul,show (↑(2:ℕ) : ℝ) * -(7/23040) = -(7/11520) by norm_num] at l
    exact l
  · have k := norm_inner_le_norm (𝕜 := ℝ) y ((B^2) y)
    rw [(p4Q2PZ37BDH_square B ad).2.2,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at k
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) k 2

theorem p4Q2PZ37BDY_positive (C : ℕ → ℝ) (hp : 0 < C 1)
    (h : ∀ n : ℕ, 0 ≤ C n ∧ C (n+1) ≤ CapY * C n ∧ C (n+1)^2 ≤ C n * C (n+2)) :
    (∀ n, 0 < C n) ∧ Monotone (RatioY(C)) ∧ (∀ n, RatioY(C) n ≤ CapY) := by
  have p : ∀ n, 0 < C n := by
    have step (n : ℕ) : 0 < C n ∧ 0 < C (n+1) := by
      induction n with
      | zero =>
        refine ⟨?_,hp⟩
        exact pos_of_mul_pos_right (hp.trans_le (h 0).2.1) (Real.exp_pos _).le
      | succ n ih =>
        exact ⟨ih.2,pos_of_mul_pos_right ((sq_pos_of_pos ih.2).trans_le (h n).2.2) ih.1.le⟩
    exact fun n => (step n).1
  refine ⟨p,monotone_nat_of_le_succ ?_,fun n => (div_le_iff₀ (p n)).2 (h n).2.1⟩
  intro n
  apply (div_le_div_iff₀ (p n) (p (n+1))).2
  rw [← sq,mul_comm (C (n+1+1))]
  exact (h n).2.2

theorem p4Q2PZ37BDY_lower (C : ℕ → ℝ) (p : ∀ n, 0 < C n)
    (m : Monotone (RatioY(C))) (k n : ℕ) :
    C k * (C (k+1) / C k)^n ≤ C (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← Nat.add_assoc]
    refine (mul_le_mul_of_nonneg_right ih (div_pos (p _) (p _)).le).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ (p (k+n))).mp (m (Nat.le_add_right k n))

theorem p4Q2PZ37BDY_sharp (C : ℕ → ℝ) (p : ∀ n, 0 < C n)
    (m : Monotone (RatioY(C))) (q : ℝ) (hq : 0 < q) (L : ℝ)
    (bd : ∀ n, C n ≤ L * q^n) (k : ℕ) : C (k+1) / C k ≤ q := by
  by_contra! bad
  have gt : 1 < (C (k+1) / C k) / q := (one_lt_div hq).2 bad
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (L * q^k / C k) gt
  have a := (div_lt_iff₀ (p k)).mp hn
  rw [div_pow,div_mul_eq_mul_div] at a
  have b := (lt_div_iff₀ (pow_pos hq n)).mp a
  rw [mul_comm _ (C k),mul_assoc L,← pow_add] at b
  exact (not_lt_of_ge ((p4Q2PZ37BDY_lower C p m k n).trans (bd _))) b

theorem p4Q2PZ37BDY_shape (C : ℕ → ℝ) (hp : 0 < C 1)
    (h : ∀ n : ℕ, 0 ≤ C n ∧ C (n+1) ≤ CapY * C n ∧ C (n+1)^2 ≤ C n * C (n+2)) :
    ShapeY(C) := by
  obtain ⟨p,m,b⟩ := p4Q2PZ37BDY_positive C hp h
  let r := ⨆ n : ℕ, RatioY(C) n
  have bd : BddAbove (Set.range (RatioY(C))) := ⟨CapY,by rintro _ ⟨n,rfl⟩; exact b n⟩
  have top (n : ℕ) : RatioY(C) n ≤ r := le_ciSup bd n
  have pos (n : ℕ) : 0 < RatioY(C) n := div_pos (p _) (p _)
  have hr := (pos 0).trans_le (top 0)
  have cap : r ≤ CapY := ciSup_le b
  have lim : Tendsto (RatioY(C)) atTop (𝓝 r) := tendsto_atTop_ciSup m bd
  have upper (n : ℕ) : C n ≤ C 0 * r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc]
      exact ((div_le_iff₀ (p n)).mp (top n)).trans (by
        rw [mul_comm r]; exact mul_le_mul_of_nonneg_right ih hr.le)
  refine ⟨p,fun n => (h n).2.2,m,r,hr,cap,lim,fun n => ⟨?_,upper n⟩,?_,?_,?_,?_⟩
  · simpa only [zero_add] using p4Q2PZ37BDY_lower C p m 0 n
  · have l := Real.log_le_log hr cap
    rw [Real.log_exp] at l
    linarith
  · intro i j hij
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (pos i) (m hij))) (by norm_num)
  · exact (lim.log hr.ne').neg.div_const 2
  · intro q hq
    constructor
    · rintro ⟨L,hL⟩
      exact ciSup_le (p4Q2PZ37BDY_sharp C p m q hq L hL)
    · intro hq'
      exact ⟨C 0,fun n => (upper n).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hq' n) (p 0).le)⟩

theorem p4Q2PZ37BDY_seed (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hi : Law beta μ)
    (D : Submodule ℝ Obs)
    (hd : ∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) :
    ∃ u : D, SeedY(μ,u.val) := by
  obtain ⟨ν,hp,D',_,_,_,_,_,_,_,_,_,_,_,f,hj,hd',_,_,_,_,_,_,_,_,_,_,_,_,
    hu,hr,hz,_,_,_,strict,_⟩ := p4Q2PZ37BDJ_joint beta hb
  letI := hp
  have he := p4Q2PZ37BDG_measure beta hb μ ν hi hj
  have mem := (hd f.val).2 ((hd' f.val).1 f.property)
  refine ⟨⟨f.val,mem⟩,?_⟩
  rw [he]
  exact ⟨hu,hr,hz,strict.mpr hn⟩

theorem p4Q2PZ37BDY_signal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H)
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (a : D) (one : a.val = 1)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (K : Submodule ℝ H) [CompleteSpace K] (mem : ∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0)
    (B : K →L[ℝ] K) (act : ∀ z : K, (B z).val = A z.val) (ab : B.adjoint = B)
    (b : ‖B‖ ≤ Real.exp (-(7/23040 : ℝ))) (seed : ∃ u : D, SeedY(μ,u.val)) :
    SignalY(μ,D,j,K,B) := by
  obtain ⟨u,hu⟩ := seed
  let z : K := ⟨j u,(mem _).2 ((p4Q2PZ37BDW_mean μ D j A a one mat u).trans hu.2.2.1)⟩
  have sym (v w : H) : ⟪A v,w⟫_ℝ = ⟪v,A w⟫_ℝ := by
    have h := A.adjoint_inner_left w v
    rw [ad] at h
    exact h
  have lift (n : ℕ) : ((B^n) z).val = (A^n) (j u) := by
    induction n with
    | zero => simp [z]
    | succ n ih => rw [pow_succ' B n,pow_succ' A n,ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.mul_apply,act,ih]
  have eq (n : ℕ) : CurveY(μ,u.val) n = ‖(B^n) z‖^2 := by
    change (∫ U, u.val U * u.val (Tr (-Axis 0 (2*n)) U) ∂μ) = ‖((B^n) z).val‖^2
    rw [lift,p4Q2PZ37BDG_even A sym,mat,← two_mul]
    simp only [hu.2.1]
  refine ⟨u,z,hu,rfl,eq,p4Q2PZ37BDY_shape _ ?_ (p4Q2PZ37BDY_moments B ab b z _ eq)⟩
  simpa only [mul_one] using hu.2.2.2

theorem p4Q2PZ37BDY_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      SignalY(μ,D,j,K,B) ∧ Law beta μ ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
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
  refine Exists.elim (p4Q2PZ37BDX_joint beta hn hb) (fun μ tail1 => ⟨μ,?_⟩)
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
  have hd := tail15.2.1
  have mat := tail15.2.2.1
  have t := tail15.2.2.2
  have u := t.2.2.2.2.2
  refine ⟨?_,tail15⟩
  exact p4Q2PZ37BDY_signal μ D j A t.2.1 a t.2.2.1 mat K u.1 B u.2.1 u.2.2.1 u.2.2.2.1
    (p4Q2PZ37BDY_seed beta hn hb μ tail15.1 D hd)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDY_moments
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDY_positive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDY_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDY_sharp
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDY_shape
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDY_seed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDY_signal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDY_joint
