import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalSpatialPlaquetteTransferSpectrumV5_PZ37BDZ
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

local notation "VecZ(" B "," z "," n ")" => ((B^n) z)
local notation "UnitZ(" x ")" => (‖x‖⁻¹ • x)
set_option quotPrecheck false
local notation "ResZ(" P "," r "," x ")" => (P x - r • x)
local notation "ApproxZ(" T "," r "," w ")" =>
  ((∀ n : ℕ, ‖w n‖ = 1) ∧ Tendsto (fun n : ℕ => ‖ResZ(T,r,w n)‖) atTop (𝓝 0))
local notation "LinkZ(" B "," T "," z "," C "," r ")" =>
  (Tendsto (fun n : ℕ => ‖ResZ((B^2),r,VecZ(B,z,n))‖^2 / C n) atTop (𝓝 0) ∧
   ApproxZ((B^2),r,(fun n : ℕ => UnitZ(VecZ(B,z,n)))) ∧
   r ∈ spectrum ℝ (B^2) ∧ r ∈ spectrum ℝ T ∧ r ≤ ‖T‖ ∧
   ∃ w : ℕ → (B^2).kerᗮ, (∀ n, (w n).val = UnitZ(VecZ(B,z,n+2))) ∧ ApproxZ(T,r,w))
local notation "SignalZ(" μ "," D "," j "," K "," B "," T ")" =>
  (∃ (u : D) (z : K), SeedY(μ,u.val) ∧ z.val = j u ∧
    (∀ n : ℕ, CurveY(μ,u.val) n = ‖(B^n) z‖^2) ∧ ShapeY(CurveY(μ,u.val)) ∧
    ∃ r : ℝ, 0 < r ∧ r ≤ CapY ∧ Tendsto (RatioY(CurveY(μ,u.val))) atTop (𝓝 r) ∧
      (7/23040 : ℝ) ≤ MassY(r) ∧ LinkZ(B,T,z,CurveY(μ,u.val),r))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "MapEA(" T "," H "," Q ")" =>
  (∀ r : ℝ, 0 < r → r ∈ spectrum ℝ T →
    (7/23040 : ℝ) ≤ MassY(r) ∧ ¬ InvC(H,Q,(MassY(r) : ℂ)))
local notation "ObsEA(" μ "," D "," j "," K "," B "," T "," H "," Q ")" =>
  (∃ (u : D) (z : K), SeedY(μ,u.val) ∧ z.val = j u ∧
   (∀ n : ℕ, CurveY(μ,u.val) n = ‖(B^n) z‖^2) ∧ ShapeY(CurveY(μ,u.val)) ∧
   ∃ r : ℝ, 0 < r ∧ r ≤ CapY ∧ Tendsto (RatioY(CurveY(μ,u.val))) atTop (𝓝 r) ∧
     (7/23040 : ℝ) ≤ MassY(r) ∧ LinkZ(B,T,z,CurveY(μ,u.val),r) ∧
     ¬ InvC(H,Q,(MassY(r) : ℂ)))
set_option quotPrecheck true

theorem p4Q2PZ37BEA_calculus {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E))
    (poly : ∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p)
    (r : UnitSeg) (hr : r.val ∈ spectrum ℝ T) (g : C(UnitSeg,ℝ)) :
    g r ∈ spectrum ℝ (Φ g) := by
  let F : C(UnitSeg,ℝ) → (E →L[ℝ] E) :=
    fun f => algebraMap ℝ (E →L[ℝ] E) (f r) - Φ f
  have cf : Continuous F := by
    simp only [F,Algebra.algebraMap_eq_smul_one]
    fun_prop
  have cl : IsClosed {f : C(UnitSeg,ℝ) | ¬ IsUnit (F f)} :=
    (Units.isOpen.preimage cf).isClosed_compl
  have hd : g ∈ closure (Set.range (fun p : ℝ[X] => p.toContinuousMapOn UnitSeg)) := by
    rw [Metric.mem_closure_iff]
    intro ε he
    obtain ⟨p,hp⟩ := exists_polynomial_near_continuousMap 0 1 g ε he
    refine ⟨_,⟨p,rfl⟩,?_⟩
    rw [dist_comm,dist_eq_norm]
    exact hp
  rw [spectrum.mem_iff]
  refine closure_minimal ?_ cl hd
  rintro _ ⟨p,rfl⟩
  change ¬ IsUnit (algebraMap ℝ (E →L[ℝ] E) (p.eval r.val) - Φ (p.toContinuousMapOn UnitSeg))
  rw [poly,← spectrum.mem_iff]
  exact spectrum.subset_polynomial_aeval T p ⟨r.val,hr,rfl⟩

theorem p4Q2PZ37BEA_compress {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) (L : V →ₗ[ℝ] E) («G» : E →L[ℝ] E)
    (gr : ∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ «G» (x+y) = x)
    (t : ℝ) (h : Resol(V,L,E,t)) :
    ∃ D : E →L[ℝ] E, (∀ x, «G» (x + (1+t) • D x) = D x) ∧
      ∀ x, D (x - (1+t) • «G» x) = «G» x := by
  obtain ⟨R,hr⟩ := h
  let D := (ContinuousLinearMap.snd ℝ ℝ E).comp (R.comp (ContinuousLinearMap.inr ℝ ℝ E))
  refine ⟨D,?_,?_⟩
  · intro x
    have a := ((hr (0,x) (R (0,x))).mp rfl).2
    have b : «G» (D x + (x + t • D x)) = D x := (gr _ _).mp a
    rw [show x + (1+t) • D x = D x + (x + t • D x) by module]
    exact b
  · intro x
    let y := x - (1+t) • «G» x
    have a : «G» («G» x + (y + t • «G» x)) = «G» x := by
      rw [show «G» x + (y + t • «G» x) = x by dsimp [y]; module]
    have b : R (0,y) = (0,«G» x) := (hr _ _).mpr ⟨by simp,(gr _ _).mpr a⟩
    exact congrArg Prod.snd b

theorem p4Q2PZ37BEA_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    («G» D : E →L[ℝ] E) (c : ℝ) (hc : c ≠ 0)
    (a : ∀ x, «G» (x + c • D x) = D x) (b : ∀ x, D (x - c • «G» x) = «G» x) :
    IsUnit (algebraMap ℝ (E →L[ℝ] E) c⁻¹ - «G») := by
  let A : E →L[ℝ] E := 1 - c • «G»
  let B : E →L[ℝ] E := 1 + c • D
  have ab : A * B = 1 := by
    ext x
    change (x + c • D x) - c • «G» (x + c • D x) = x
    rw [a,add_sub_cancel_right]
  have ba : B * A = 1 := by
    ext x
    change (x - c • «G» x) + c • D (x - c • «G» x) = x
    rw [b,sub_add_cancel]
  have e : algebraMap ℝ (E →L[ℝ] E) c⁻¹ - «G» = c⁻¹ • A := by
    dsimp [A]
    rw [Algebra.algebraMap_eq_smul_one,smul_sub,inv_smul_smul₀ hc]
  rw [e]
  refine ⟨⟨c⁻¹ • A,c • B,?_,?_⟩,rfl⟩
  · rw [smul_mul_assoc,mul_smul_comm,inv_smul_smul₀ hc,ab]
  · rw [smul_mul_assoc,mul_smul_comm,smul_inv_smul₀ hc,ba]

theorem p4Q2PZ37BEA_pole {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) (L : V →ₗ[ℝ] E) («G» : E →L[ℝ] E)
    (gr : ∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ «G» (x+y) = x)
    (t : ℝ) (ht : 0 ≤ t) (hs : (1+t)⁻¹ ∈ spectrum ℝ «G») :
    ¬ Resol(V,L,E,t) := by
  intro h
  obtain ⟨D,a,b⟩ := p4Q2PZ37BEA_compress V L «G» gr t h
  rw [spectrum.mem_iff] at hs
  exact hs (p4Q2PZ37BEA_unit «G» D (1+t) (by positivity) a b)

theorem p4Q2PZ37BEA_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (bd : ‖T‖ ≤ CapY)
    (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) (g : C(UnitSeg,ℝ))
    (poly : ∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p)
    (hg : ∀ t, g t = ResFn t.val)
    (gr : ∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ Φ g (x+y) = x)
    (r : ℝ) (hr : 0 < r) (hs : r ∈ spectrum ℝ T) :
    (7/23040 : ℝ) ≤ MassY(r) ∧ ¬ Resol(V,L,E,MassY(r)) := by
  haveI : Nontrivial E := by
    rcases subsingleton_or_nontrivial E with h | h
    · have e : algebraMap ℝ (E →L[ℝ] E) r - T = 1 := by
        ext x
        exact Subsingleton.elim _ _
      rw [spectrum.mem_iff,e] at hs
      exact (hs isUnit_one).elim
    · exact h
  have cap : r ≤ CapY := (le_abs_self r).trans ((spectrum.norm_le_norm_of_mem hs).trans bd)
  have l := Real.log_le_log hr cap
  rw [Real.log_exp] at l
  have m : (7/23040 : ℝ) ≤ MassY(r) := by linarith
  let u : UnitSeg := ⟨r,hr.le,cap.trans (Real.exp_le_one_iff.mpr (by norm_num))⟩
  have e : g u = (1+MassY(r))⁻¹ := by
    rw [hg]
    change (if r = 0 then (0:ℝ) else 2/(2-Real.log r)) = _
    rw [if_neg hr.ne',show 1+MassY(r) = (2-Real.log r)/2 by ring,inv_div]
  refine ⟨m,p4Q2PZ37BEA_pole V L (Φ g) gr _ (by linarith) ?_⟩
  rw [← e]
  exact p4Q2PZ37BEA_calculus T Φ poly u hs g

theorem p4Q2PZ37BEA_graph {E H X : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : E →L[ℝ] E) (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (P : Submodule ℝ (H × H)) (Q : Submodule ℂ (X × X))
    (a : ∀ r : ℝ, 0 < r → r ∈ spectrum ℝ T →
      (7/23040 : ℝ) ≤ MassY(r) ∧ ¬ Resol(V,L,E,MassY(r)))
    (b : ∀ t : ℝ, InvOS(H,P,t) ↔ Resol(V,L,E,t))
    (d : ∀ t : ℝ, InvC(X,Q,(t:ℂ)) ↔ InvOS(H,P,t)) :
    MapEA(T,X,Q) := by
  intro r hr hs
  obtain ⟨bound,fail⟩ := a r hr hs
  refine ⟨bound,fun h => fail ((b _).mp ((d _).mp ?_))⟩
  simpa only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat] using h

theorem p4Q2PZ37BEA_signal {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (μ : Measure Cfg) (D : Submodule ℝ Obs)
    (j : D →ₗ[ℝ] H) (K : Submodule ℝ H) (B : K →L[ℝ] K)
    (T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ) (Q : Submodule ℂ (X × X))
    (sig : SignalZ(μ,D,j,K,B,T)) (a : MapEA(T,X,Q)) : ObsEA(μ,D,j,K,B,T,X,Q) := by
  obtain ⟨u,z,seed,hz,h,sh,r,hr,cap,l,m,link⟩ := sig
  exact ⟨u,z,seed,hz,h,sh,r,hr,cap,l,m,link,(a r hr link.2.2.2.1).2⟩

set_option quotPrecheck false
local notation "EvolveEA(" H "," P "," v "," S "," A "," μ "," j "," D "," K "," B "," T ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)),
    MapEA(T,CX(H),Q) ∧ ObsEA(μ,D,j,K,B,T,CX(H),Q) ∧ FlowOS(H,S,Q,v,A,μ,j,D) ∧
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
theorem p4Q2PZ37BEA_lift {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (beta : ℝ) (hb : |beta| ≤ 1/6912) (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (law : Law beta μ) (D : Submodule ℝ Obs)
    (hd : ∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u)
    (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (ad : A.adjoint = A) (a : D) (one : a.val = 1)
    (unit : ⟪j a,j a⟫_ℝ = 1)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (K : Submodule ℝ H) [CompleteSpace K] (B : K →L[ℝ] K)
    (T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ) (V : Submodule ℝ (B^2).kerᗮ) (L : V →ₗ[ℝ] (B^2).kerᗮ)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] ((B^2).kerᗮ →L[ℝ] (B^2).kerᗮ))
    (I : (ℝ × (B^2).kerᗮ) →ₗ[ℝ] H) (ran : ∀ x : H, (A^2) x ∈ LinearMap.range I)
    (signal : SignalZ(μ,D,j,K,B,T)) (phys : PhysicalOS((B^2).kerᗮ,I,A,j a,T,Φ,V,L))
    (transfer : ∀ r : ℝ, 0 < r → r ∈ spectrum ℝ T →
      (7/23040 : ℝ) ≤ MassY(r) ∧ ¬ Resol(V,L,(B^2).kerᗮ,MassY(r))) :
      ∃ (_cp : CompleteSpace (LinearMap.range I)) (_ip : InnerProductSpace ℂ CX(LinearMap.range I)) (P : Submodule ℝ (LinearMap.range I × LinearMap.range I))
        (v : LinearMap.range I) (S : ℝ≥0 → (LinearMap.range I →L[ℝ] LinearMap.range I)),
        (∀ y : H, A (y - (LinearMap.range I).starProjection y) = 0) ∧
        ModelOS(LinearMap.range I) ∧ v.val = j a ∧ (∀ x y, (x,y) ∈ P ↔ RG(S,x,-y)) ∧
        (∀ x, (S 2 x).val = (A^2) x.val) ∧ EvolveEA(LinearMap.range I,P,v,S,A,μ,j,D,K,B,T) := by
  refine Exists.elim phys.2 (fun cp data => ⟨cp,?_⟩)
  letI := cp
  refine Exists.elim (p4Q2PZ37BDS_complex (LinearMap.range I)) (fun ipC props => ⟨ipC,?_⟩)
  letI := ipC
  have model := props.1
  refine Exists.elim data (fun J t56 => ?_)
  refine Exists.elim t56.2.2.2.2 (fun U t61 => ?_)
  refine Exists.elim t61.2.2.2.2.2.2.2.2.2 (fun S t71 => ?_)
  have recov := t71.2.2.2.2.2.2.2.2.2.1
  refine Exists.elim t71.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (fun P pp => ⟨P,J (1,0),S,?_,model,t56.2.2.1,pp.2.1,recov,?_⟩)
  · exact p4Q2PZ37BDV_null _ A ad ran
  have hr := pp.2.1
  have pa := pp.2.2.2.2.2
  have inv := pa.2.2.2.1
  have h0 := pa.2.2.2.2.2.1
  have gap := p4Q2PZ37BDT_gap model P (J (1,0)) pp.1 pp.2.2.1 pp.2.2.2.1 pa.1 pa.2.1 pa.2.2.1
    (by simpa only [Set.mem_setOf_eq,zero_smul] using h0) pa.2.2.2.2.2.2
  refine Exists.elim gap (fun Q hq => ⟨Q,?_,?_,?_,hq⟩)
  · exact p4Q2PZ37BEA_graph T V L P Q transfer inv hq.2.2.2.2.2.2.2.1
  · exact p4Q2PZ37BEA_signal μ D j K B T Q signal
      (p4Q2PZ37BEA_graph T V L P Q transfer inv hq.2.2.2.2.2.2.2.1)
  have flow := p4Q2PZ37BDU_flow model P Q S (J (1,0)) hr hq.1 t71.2.1 t71.2.2.1
    t71.2.2.2.1 t71.2.2.2.2.2.1 t71.2.2.2.2.2.2.1 t71.2.2.2.2.2.2.2.1 t71.2.2.2.2.2.2.2.2.1
  refine Exists.elim flow (fun W hw => ?_)
  have samples := p4Q2PZ37BDV_samples (LinearMap.range I) model A ad ran S W hw.1
    t71.2.1 t71.2.2.1 recov μ D j mat
  have res := p4Q2PZ37BDW_apply (LinearMap.range I) model μ D j A a one unit (J (1,0)) t56.2.2.1 mat W
    samples hw.2.1 hw.2.2.2.1 hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.1
  exact ⟨W,p4Q2PZ37BDX_grid (LinearMap.range I) beta hb μ law D hd j (J (1,0)) W res,res,samples,hw⟩

theorem p4Q2PZ37BEA_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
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
      ∃ T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ, SignalZ(μ,D,j,K,B,T) ∧ (∀ x : (B^2).kerᗮ, (T x).val = (B^2) x.val) ∧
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
        (∀ x, (S 2 x).val = (A^2) x.val) ∧ EvolveEA(LinearMap.range I,P,v,S,A,μ,j,D,K,B,T) := by
  refine Exists.elim (p4Q2PZ37BDZ_joint beta hn hb) (fun μ tail1 => ⟨μ,?_⟩)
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
  refine ⟨tail30.1,?_⟩
  have tail31 := tail30.2
  refine ⟨tail31.1,?_⟩
  have tail32 := tail31.2
  refine Exists.elim tail32 (fun T tail33 => ⟨T,?_⟩)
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
  refine ⟨tail39.1,?_⟩
  have tail40 := tail39.2
  refine ⟨tail40.1,?_⟩
  have tail41 := tail40.2
  refine ⟨tail41.1,?_⟩
  have tail42 := tail41.2
  refine Exists.elim tail42 (fun V tail43 => ⟨V,?_⟩)
  refine Exists.elim tail43 (fun L tail44 => ⟨L,?_⟩)
  refine ⟨tail44.1,?_⟩
  have tail45 := tail44.2
  refine ⟨tail45.1,?_⟩
  have tail46 := tail45.2
  refine ⟨tail46.1,?_⟩
  have tail47 := tail46.2
  refine ⟨tail47.1,?_⟩
  have tail48 := tail47.2
  refine ⟨tail48.1,?_⟩
  have tail49 := tail48.2
  refine Exists.elim tail49 (fun Φ tail50 => ⟨Φ,?_⟩)
  refine Exists.elim tail50 (fun gf tail51 => ⟨gf,?_⟩)
  refine ⟨tail51.1,?_⟩
  have tail52 := tail51.2
  refine ⟨tail52.1,?_⟩
  have tail53 := tail52.2
  refine ⟨tail53.1,?_⟩
  have tail54 := tail53.2
  refine Exists.elim tail54 (fun I tail55 => ⟨I,?_⟩)
  refine ⟨tail55.1,?_⟩
  have tail56 := tail55.2
  have phys := tail56.1
  refine ⟨phys,tail56.2.1,?_⟩
  have ran := p4Q2PZ37BDV_range (j a) tail22.1 K tail24.1 A tail23.1 B tail25.1 tail26.1 I tail55.1
  exact p4Q2PZ37BEA_lift beta hb μ tail16.1 D tail17.1 j A tail20.1 a tail21.1 tail22.1
    tail18.1 K B T V L Φ I ran tail33.1 phys
    (p4Q2PZ37BEA_map T tail41.1 V L Φ gf tail51.1 tail52.1 tail53.1)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEA_calculus
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEA_compress
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEA_unit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEA_pole
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEA_map
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEA_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEA_signal
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEA_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEA_joint
