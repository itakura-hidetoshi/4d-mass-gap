import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeEnergyEntropyYoshidaOSPhysicalMassGapV5_PZ37BEE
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

set_option quotPrecheck false
local notation "EnergyEC(" X "," Q ")" =>
  {t : ℝ | 0 < t ∧ ¬ InvC(X,Q,Complex.ofReal t)}
local notation "DistanceEC(" X "," Q ")" =>
  {d : ℝ | ∃ z : ℂ, z ≠ 0 ∧ ¬ InvC(X,Q,z) ∧ ‖z‖ = d}
local notation "EdgeEC(" T "," X "," Q ")" =>
  (IsGreatest (spectrum ℝ T) ‖T‖ ∧
    ‖T‖ = (⨆ x, ContinuousLinearMap.rayleighQuotient T x) ∧
    (7/23040 : ℝ) ≤ MassY(‖T‖) ∧
    IsLeast EnergyEC(X,Q) MassY(‖T‖) ∧
    IsLeast DistanceEC(X,Q) MassY(‖T‖) ∧
    (∀ b : ℝ, (∀ t : ℝ, 0 < t → t < b → InvC(X,Q,Complex.ofReal t)) ↔ b ≤ MassY(‖T‖)) ∧
    Real.exp (-2 * MassY(‖T‖)) = ‖T‖)
set_option quotPrecheck true

set_option quotPrecheck false
local notation "CurveED(" μ "," D ")" =>
  (fun (u : D) (n : ℕ) => DX(μ,u.val,u.val,n))
local notation "RatesED(" C "," r "," s ")" =>
  ((MassY(r) = MassY(s) ↔ r = s) ∧
   (MassY(r) = MassY(s) ↔ Tendsto (RatioY(C)) atTop (𝓝 s)) ∧
   (∀ n : ℕ, C (n+1) ≤ r * C n ∧ MassY(r) ≤ MassY(RatioY(C) n)) ∧
   (∀ b : ℝ, (∃ L : ℝ, ∀ n : ℕ, C n ≤ L * (Real.exp (-2*b))^n) ↔ b ≤ MassY(r)))
local notation "ResultED(" C "," T "," X "," Q "," r ")" =>
  (0 < r ∧ Tendsto (RatioY(C)) atTop (𝓝 r) ∧
   r ∈ spectrum ℝ T ∧ r ≤ ‖T‖ ∧ MassY(r) ∈ EnergyEC(X,Q) ∧
   MassY(‖T‖) ≤ MassY(r) ∧ RatesED(C,r,‖T‖))
local notation "ObserveED(" C "," T "," X "," Q ")" =>
  (0 ≤ C 1 ∧ (C 1 = 0 ↔ ∀ n : ℕ, C (n+1) = 0) ∧
   (0 < C 1 → ShapeY(C) ∧ ∃ r : ℝ, ResultED(C,T,X,Q,r)))
local notation "ValuesED(" D "," C ")" =>
  {m : ℝ | ∃ u : D, 0 < C u 1 ∧ ∃ r : ℝ,
    Tendsto (RatioY(C u)) atTop (𝓝 r) ∧ MassY(r) = m}
local notation "FamilyED(" μ "," D "," T "," X "," Q ")" =>
  ((∀ u : D, ObserveED(CurveED(μ,D) u,T,X,Q)) ∧
   IsGLB (ValuesED(D,CurveED(μ,D))) MassY(‖T‖) ∧
   ∃ u : D, SeedY(μ,u.val) ∧ ShapeY(CurveY(μ,u.val)) ∧
     ∃ r : ℝ, ResultED(CurveY(μ,u.val),T,X,Q,r))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "EvolveEB(" H "," P "," v "," S "," A "," μ "," j "," D "," K "," B "," T ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)),
    (∀ t : ℝ, 0 < t → (¬ InvC(CX(H),Q,(t:ℂ)) ↔ Real.exp (-2*t) ∈ spectrum ℝ T)) ∧
    {z : ℂ | ¬ InvC(CX(H),Q,z)} = ({0} : Set ℂ) ∪
      (fun r : ℝ => Complex.ofReal (MassY(r))) '' {r : ℝ | 0 < r ∧ r ∈ spectrum ℝ T} ∧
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
set_option quotPrecheck false
local notation "EvolveEC(" H "," P "," v "," S "," A "," μ "," j "," D "," K "," B "," T ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)), EdgeEC(T,CX(H),Q) ∧
    (∀ t : ℝ, 0 < t → (¬ InvC(CX(H),Q,(t:ℂ)) ↔ Real.exp (-2*t) ∈ spectrum ℝ T)) ∧
    {z : ℂ | ¬ InvC(CX(H),Q,z)} = ({0} : Set ℂ) ∪
      (fun r : ℝ => Complex.ofReal (MassY(r))) '' {r : ℝ | 0 < r ∧ r ∈ spectrum ℝ T} ∧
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
set_option quotPrecheck false
local notation "EvolveED(" H "," P "," v "," S "," A "," μ "," j "," D "," K "," B "," T ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)), FamilyED(μ,D,T,CX(H),Q) ∧ EdgeEC(T,CX(H),Q) ∧
    (∀ t : ℝ, 0 < t → (¬ InvC(CX(H),Q,(t:ℂ)) ↔ Real.exp (-2*t) ∈ spectrum ℝ T)) ∧
    {z : ℂ | ¬ InvC(CX(H),Q,z)} = ({0} : Set ℂ) ∪
      (fun r : ℝ => Complex.ofReal (MassY(r))) '' {r : ℝ | 0 < r ∧ r ∈ spectrum ℝ T} ∧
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
local notation "ThermalEE" => p4Q2PZ37BEE_thermal

set_option quotPrecheck false
local notation "SiteEE" => (fun μ : Measure Cfg =>
    MeasurePreserving Theta μ μ ∧
    ∀ (E : Finset IE), (∀ e ∈ E, Front e) → ∀ f : Cfg → ℝ, Continuous f → Local E f →
      0 ≤ ∫ U, f U * f (Theta U) ∂μ)

set_option quotPrecheck true
local notation "PB" => (fun (h : Site → G) (f : Obs) =>
  (ContinuousMap.mk (fun U => f (Gauge h U)) (Continuous.comp (ContinuousMap.continuous f) (p4Q2PZ37BCP_cont h)) : Obs))
local notation "SG" => (Site → G)
local notation "HaarS" => (normalizedCompactHaar SG)
local instance : IsProbabilityMeasure HaarS := normalizedCompactHaar_isProbabilityMeasure SG
local notation "AvgS" => (fun f : Obs => ∫ h : SG, PB h f ∂HaarS)
local notation "StepEF" => Axis 0 1
local notation "NextEF" => (Tr (-StepEF))
set_option quotPrecheck false
local notation "CutEF" => (fun (h : SG) (x : Site) => if 0 < x 0 then h (x - StepEF) else 1)
local notation "DomainEF(" D ")" =>
  (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u)
local notation "FixedEF(" u ")" => (∀ h : SG, ∀ U : Cfg, u (Gauge h U) = u U)
local notation "GValuesEF(" D "," C ")" =>
  {m : ℝ | ∃ u : D, FixedEF(u.val) ∧ 0 < C u 1 ∧ ∃ r : ℝ,
    Tendsto (RatioY(C u)) atTop (𝓝 r) ∧ MassY(r) = m}
local notation "ReductionEF(" μ "," D "," j "," A ")" =>
  (∀ u : D, ∃ v : D, v.val = AvgS u.val ∧ FixedEF(v.val) ∧ A (j v) = A (j u) ∧
    AvgX(μ,v.val) = AvgX(μ,u.val) ∧
    ∀ n : ℕ, 0 < n → CurveED(μ,D) v n = CurveED(μ,D) u n)
set_option quotPrecheck true

theorem p4Q2PZ37BEF_cut (h : SG) (U : Cfg) (e : IE) (he : Front e) :
    Theta (Gauge (CutEF h) U) e = Theta U e ∧
    NextEF (Gauge (CutEF h) U) e = Gauge h (NextEF U) e := by
  change 0 ≤ e.1 0 at he
  have left : (FlipE e).1 0 ≤ 0 := by
    by_cases hi : e.2 = 0 <;> simp [hi,integerHypercubicUnit] <;> omega
  have right : Tip (FlipE e) 0 ≤ 0 := by
    by_cases hi : e.2 = 0 <;>
      simp [hi,integerHypercubicShift,integerHypercubicUnit] <;> omega
  have past (x : Site) (hx : x 0 ≤ 0) : CutEF h x = 1 := if_neg (not_lt.mpr hx)
  have stay : Gauge (CutEF h) U (FlipE e) = U (FlipE e) := by
    change CutEF h (FlipE e).1 * U (FlipE e) * (CutEF h (Tip (FlipE e)))⁻¹ = U (FlipE e)
    rw [past _ left,past _ right,inv_one,one_mul,mul_one]
  have future (x : Site) (hx : 0 ≤ x 0) : CutEF h (x + StepEF) = h x := by
    have ht : 0 < (x + StepEF) 0 := by simp; omega
    change (if 0 < (x + StepEF) 0 then h (x + StepEF - StepEF) else 1) = h x
    rw [if_pos ht,add_sub_cancel_right]
  have ht : 0 ≤ Tip e 0 := by
    by_cases hi : e.2 = 0 <;> simp [hi,integerHypercubicShift,integerHypercubicUnit] <;> omega
  have ht' : Tip (ShiftE StepEF e) = Tip e + StepEF := by
    simp [integerHypercubicShift,add_right_comm]
  constructor
  · exact congrArg (fun t : G => if TimeBit e.2 = true then t⁻¹ else t) stay
  · change Gauge (CutEF h) U (ShiftE (- -StepEF) e) = h e.1 * U (ShiftE (- -StepEF) e) * (h (Tip e))⁻¹
    rw [neg_neg]
    change CutEF h (e.1 + StepEF) * U (ShiftE StepEF e) * (CutEF h (Tip (ShiftE StepEF e)))⁻¹ =
      h e.1 * U (ShiftE StepEF e) * (h (Tip e))⁻¹
    rw [ht',future _ he,future _ ht]

theorem p4Q2PZ37BEF_average (f : Obs) :
    FixedEF(AvgS f) ∧ (∀ X : Cfg, AvgS f X = ∫ h : SG, f (Gauge h X) ∂HaarS) ∧
    ∀ E : Finset IE, Local E f → Local E (AvgS f) := by
  have ev (X : Cfg) : AvgS f X = ∫ h : SG, f (Gauge h X) ∂HaarS := by
    let Lx : Obs →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ X
    exact (Lx.integral_comp_comm (μ := HaarS)
      ((p4Q2PZ37BCV_orbit f).1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  refine ⟨p4Q2PZ37BCV_average f,ev,?_⟩
  intro E hf U V huv
  rw [ev,ev]
  apply integral_congr_ae
  refine Eventually.of_forall fun h => hf (Gauge h U) (Gauge h V) ?_
  intro e he
  exact congrArg (fun t : G => h e.1 * t * (h (Tip e))⁻¹) (huv e he)

theorem p4Q2PZ37BEF_shift (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hg : ∀ h : SG, MeasurePreserving (Gauge h) μ μ)
    (f g : Obs) (E F : Finset IE) (he : ∀ e ∈ E, Front e) (hf : Local E f)
    (hd : ∀ e ∈ F, Front e) (hl : Local F g) (h : SG) :
    (∫ U, f (Theta U) * g (Gauge h (NextEF U)) ∂μ) = PathOS(μ,f,g,1) := by
  let w : Cfg → ℝ := fun U => f (Theta U) * g (NextEF U)
  have hc : Continuous w := (f.continuous.comp p4Q2PZ37BDC_reflect.2.2).mul
    (g.continuous.comp (p4Q2PZ37BCX_shift (-StepEF)).1)
  have eq (U : Cfg) : f (Theta U) * g (Gauge h (NextEF U)) = w (Gauge (CutEF h) U) := by
    have a := hf (Theta (Gauge (CutEF h) U)) (Theta U)
      (fun e hx => (p4Q2PZ37BEF_cut h U e (he e hx)).1)
    have b := hl (NextEF (Gauge (CutEF h) U)) (Gauge h (NextEF U))
      (fun e hx => (p4Q2PZ37BEF_cut h U e (hd e hx)).2)
    exact (congrArg₂ (· * ·) a b).symm
  have changeVar (k : Cfg → Cfg) (hk : MeasurePreserving k μ μ) (φ : Cfg → ℝ)
      (hφ : Continuous φ) : (∫ U, φ (k U) ∂μ) = ∫ U, φ U ∂μ := by
    have hh : (∫ U, φ U ∂(Measure.map k μ)) = ∫ U, φ (k U) ∂μ :=
      integral_map_of_stronglyMeasurable hk.measurable hφ.stronglyMeasurable
    rw [hk.map_eq] at hh
    exact hh.symm
  exact (integral_congr_ae (μ := μ) (Eventually.of_forall eq)).trans
    (changeVar (Gauge (CutEF h)) (hg (CutEF h)) w hc)

theorem p4Q2PZ37BEF_pair (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hg : ∀ h : SG, MeasurePreserving (Gauge h) μ μ)
    (f g : Obs) (E F : Finset IE) (he : ∀ e ∈ E, Front e) (hf : Local E f)
    (hd : ∀ e ∈ F, Front e) (hl : Local F g) :
    PathOS(μ,f,AvgS g,1) = PathOS(μ,f,g,1) := by
  let w : Cfg → SG → ℝ := fun U h => f (Theta U) * g (Gauge h (NextEF U))
  have act : Continuous (fun z : Cfg × SG => Gauge z.2 (NextEF z.1)) := by
    apply continuous_pi
    intro e
    exact (((continuous_apply e.1).comp continuous_snd).mul
      ((continuous_apply e).comp ((p4Q2PZ37BCX_shift (-StepEF)).1.comp continuous_fst))).mul
      ((continuous_apply (Tip e)).comp continuous_snd).inv
  have hw : Continuous (Function.uncurry w) :=
    (f.continuous.comp (p4Q2PZ37BDC_reflect.2.2.comp continuous_fst)).mul (g.continuous.comp act)
  have hw' : Integrable (Function.uncurry w) (μ.prod HaarS) :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ U, ∫ h, w U h ∂HaarS ∂μ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun U => ?_
      change f (Theta U) * AvgS g (NextEF U) = ∫ h, f (Theta U) * g (Gauge h (NextEF U)) ∂HaarS
      rw [(p4Q2PZ37BEF_average g).2.1,integral_const_mul]
    _ = ∫ h, ∫ U, w U h ∂μ ∂HaarS := integral_integral_swap hw'
    _ = ∫ _h : SG, PathOS(μ,f,g,1) ∂HaarS :=
      integral_congr_ae (Eventually.of_forall fun h => p4Q2PZ37BEF_shift μ hg f g E F he hf hd hl h)
    _ = _ := by rw [integral_const,probReal_univ,one_smul]

theorem p4Q2PZ37BEF_step {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Cfg) [IsProbabilityMeasure μ] (hg : ∀ h : SG, MeasurePreserving (Gauge h) μ μ)
    (D : Submodule ℝ Obs) (dom : DomainEF(D)) (j : D →ₗ[ℝ] H) (dj : DenseRange j)
    (A : H →L[ℝ] H) (mat : ∀ f g : D, ∀ n : ℕ, ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (u : D) : ∃ v : D, v.val = AvgS u.val ∧ FixedEF(v.val) ∧ A (j v) = A (j u) := by
  obtain ⟨F,hd,hl⟩ := (dom _).mp u.property
  have hav := p4Q2PZ37BEF_average u.val
  let v : D := ⟨AvgS u.val,(dom _).mpr ⟨F,hd,hav.2.2 F hl⟩⟩
  refine ⟨v,rfl,hav.1,?_⟩
  let z := A (j v) - A (j u)
  have orth : Set.range j ⊆ {x : H | ⟪x,z⟫_ℝ = 0} := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨E,he,hf⟩ := (dom _).mp f.property
    have q := (mat f v 1).trans ((p4Q2PZ37BEF_pair μ hg f.val u.val E F he hf hd hl).trans
      (mat f u 1).symm)
    rw [pow_one] at q
    change ⟪j f,A (j v) - A (j u)⟫_ℝ = 0
    rw [inner_sub_right,q,sub_self]
  have cl : IsClosed {x : H | ⟪x,z⟫_ℝ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hz : ⟪z,z⟫_ℝ = 0 := closure_minimal orth cl (dj z)
  rw [real_inner_self_eq_norm_sq] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem p4Q2PZ37BEF_reduce {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hg : ∀ h : SG, MeasurePreserving (Gauge h) μ μ)
    (D : Submodule ℝ Obs) (dom : DomainEF(D)) (j : D →ₗ[ℝ] H) (dj : DenseRange j)
    (A : H →L[ℝ] H) (ad : A.adjoint = A) (a : D) (one : a.val = 1) (fixA : A (j a) = j a)
    (mat : ∀ f g : D, ∀ n : ℕ, ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n)) :
    ReductionEF(μ,D,j,A) := by
  intro u
  obtain ⟨v,eq,inv,step⟩ := p4Q2PZ37BEF_step μ hg D dom j dj A mat u
  have sym (x y : H) : ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ := by
    have h := A.adjoint_inner_left y x
    rwa [ad] at h
  have m : AvgX(μ,v.val) = AvgX(μ,u.val) := by
    rw [← p4Q2PZ37BDW_mean μ D j A a one mat v,← p4Q2PZ37BDW_mean μ D j A a one mat u]
    calc
      _ = ⟪A (j a),j v⟫_ℝ := by rw [fixA]
      _ = ⟪A (j a),j u⟫_ℝ := by rw [sym,sym,step]
      _ = _ := by rw [fixA]
  refine ⟨v,eq,inv,step,m,?_⟩
  intro n hn
  change DX(μ,v.val,v.val,n) = DX(μ,u.val,u.val,n)
  rw [m,← mat,← mat]
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 2*n = k+1 := ⟨2*n-1,by omega⟩
  rw [hk]
  have r : (A^(k+1)) (j v) = (A^(k+1)) (j u) := by
    rw [pow_succ,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,step]
  rw [r,pow_succ',ContinuousLinearMap.mul_apply,← sym,← sym,step]

theorem p4Q2PZ37BEF_values (μ : Measure Cfg) (D : Submodule ℝ Obs)
    (h : ∀ u : D, ∃ v : D, FixedEF(v.val) ∧
      ∀ n : ℕ, 0 < n → CurveED(μ,D) v n = CurveED(μ,D) u n) :
    ValuesED(D,CurveED(μ,D)) = GValuesEF(D,CurveED(μ,D)) := by
  apply Set.Subset.antisymm
  · rintro m ⟨u,hu,r,hr,hm⟩
    obtain ⟨v,hv,eq⟩ := h u
    refine ⟨v,hv,(eq 1 Nat.one_pos).symm ▸ hu,r,?_,hm⟩
    apply hr.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change CurveED(μ,D) u (n+1) / CurveED(μ,D) u n = CurveED(μ,D) v (n+1) / CurveED(μ,D) v n
    rw [eq (n+1) (Nat.succ_pos _),eq n hn]
  · rintro m ⟨v,_,hv,r,hr,hm⟩
    exact ⟨v,hv,r,hr,hm⟩

set_option quotPrecheck false
local notation "EvolveEF(" H "," P "," v "," S "," A "," μ "," j "," D "," K "," B "," T ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)), FamilyED(μ,D,T,CX(H),Q) ∧
    IsGLB (GValuesEF(D,CurveED(μ,D))) MassY(‖T‖) ∧ EdgeEC(T,CX(H),Q) ∧
    (∀ t : ℝ, 0 < t → (¬ InvC(CX(H),Q,(t:ℂ)) ↔ Real.exp (-2*t) ∈ spectrum ℝ T)) ∧
    {z : ℂ | ¬ InvC(CX(H),Q,z)} = ({0} : Set ℂ) ∪
      (fun r : ℝ => Complex.ofReal (MassY(r))) '' {r : ℝ | 0 < r ∧ r ∈ spectrum ℝ T} ∧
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
theorem p4Q2PZ37BEF_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      ReductionEF(μ,D,j,A) ∧ ValuesED(D,CurveED(μ,D)) = GValuesEF(D,CurveED(μ,D)) ∧ SignalY(μ,D,j,K,B) ∧ Law beta μ ∧ ((95/96 : ℝ) ≤ 1-72*|beta| ∧ SiteEE μ ∧ ThermalEE beta μ) ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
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
        (∀ x, (S 2 x).val = (A^2) x.val) ∧
        (∀ t : ℝ, InvOS(LinearMap.range I,P,t) ↔ Resol(V,L,(B^2).kerᗮ,t)) ∧
        EvolveEF(LinearMap.range I,P,v,S,A,μ,j,D,K,B,T) := by
  refine Exists.elim (p4Q2PZ37BEE_joint beta hn hb) (fun μ tail1 => ⟨μ,?_⟩)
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
  have red := p4Q2PZ37BEF_reduce μ (p4Q2PZ37BCP_invariant beta hb μ tail15.2.1)
    D tail15.2.2.2.1 j tail15.2.2.2.2.2.1 A tail15.2.2.2.2.2.2.1 a
    tail15.2.2.2.2.2.2.2.1 tail15.2.2.2.2.2.2.2.2.2.1 tail15.2.2.2.2.1
  have eq : ValuesED(D,CurveED(μ,D)) = GValuesEF(D,CurveED(μ,D)) := by
    apply p4Q2PZ37BEF_values
    intro u
    obtain ⟨v,_,hv,_,_,hc⟩ := red u
    exact ⟨v,hv,hc⟩
  refine ⟨red,eq,tail15.1,tail15.2.1,tail15.2.2.1,?_⟩
  have tail17 := tail15.2.2.2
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
  refine ⟨tail56.1,tail56.2.1,?_⟩
  refine Exists.elim tail56.2.2 (fun cp tail57 => ⟨cp,?_⟩)
  letI := cp
  refine Exists.elim tail57 (fun ip tail58 => ⟨ip,?_⟩)
  letI := ip
  refine Exists.elim tail58 (fun P tail59 => ⟨P,?_⟩)
  refine Exists.elim tail59 (fun v tail60 => ⟨v,?_⟩)
  refine Exists.elim tail60 (fun S tail61 => ⟨S,?_⟩)
  refine ⟨tail61.1,tail61.2.1,tail61.2.2.1,tail61.2.2.2.1,tail61.2.2.2.2.1,tail61.2.2.2.2.2.1,?_⟩
  refine Exists.elim tail61.2.2.2.2.2.2 (fun q hq => ⟨q,hq.1,?_,hq.2⟩)
  rw [← eq]
  exact hq.1.2.1

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEF_cut
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEF_average
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEF_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEF_pair
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEF_step
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEF_reduce
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEF_values
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEF_joint
