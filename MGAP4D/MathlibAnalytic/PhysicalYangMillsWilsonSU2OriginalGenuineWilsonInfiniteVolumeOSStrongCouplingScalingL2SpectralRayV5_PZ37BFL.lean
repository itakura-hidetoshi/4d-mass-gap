import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSRenyiEntropyL2SpectralRayV5_PZ37BFK
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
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
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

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

set_option quotPrecheck false
local notation "RestoreEG(" M "," D "," j "," A ")" =>
  ((A).ker = Mᗮ ∧
   (∀ u : D, ∃ v : D, v.val = AvgS u.val ∧ FixedEF(v.val) ∧
     Submodule.orthogonalProjection M (j v) = Submodule.orthogonalProjection M (j u)) ∧
   Set.range (fun u : D => Submodule.orthogonalProjection M (j u)) =
     Set.range (fun u : {v : D // FixedEF(v.val)} => Submodule.orthogonalProjection M (j u.val)) ∧
   DenseRange (fun u : {v : D // FixedEF(v.val)} => Submodule.orthogonalProjection M (j u.val)))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "CenteredEH(" μ "," M "," D "," j "," w ")" =>
  (fun u : {v : D // FixedEF(v.val)} =>
    Submodule.starProjection M (j u.val) - AvgX(μ,u.val.val) • w)
local notation "ExciteEH(" μ "," M "," K "," D "," j "," w ")" =>
  ((∀ u : D, ⟪w,Submodule.starProjection M (j u)⟫_ℝ = AvgX(μ,u.val)) ∧
   closure (Set.range CenteredEH(μ,M,D,j,w)) = ((M ⊓ K : Submodule ℝ _) : Set _) ∧
   ∀ x ∈ (M ⊓ K : Submodule ℝ _), x ≠ 0 → ∃ u, ⟪x,CenteredEH(μ,M,D,j,w) u⟫_ℝ ≠ 0)
set_option quotPrecheck true

set_option quotPrecheck false
local notation "ProbeEI(" μ "," M "," D "," j "," v ")" =>
  (fun u : {b : D // FixedEF(b.val)} =>
    EmbedOS(M,Submodule.orthogonalProjection M (j u.val)) -
      Complex.ofReal AvgX(μ,u.val.val) • EmbedOS(M,v))
local notation "SeesEI(" E "," g ")" => (∃ u, E (g u) ≠ 0 ∧ 0 < ‖E (g u)‖^2)
local notation "OnEI(" X "," Q "," E "," Δ ")" =>
  ((∀ x : X, E (E x) = E x) ∧
   (∀ x y : X, (x,y) ∈ Q → (E x,E y) ∈ Q) ∧
   (∀ (t : ℝ) (x : X), E x = x → x ≠ 0 → (x,(t : ℂ) • x) ∈ Q → t ∈ Δ))
local notation "OffEI(" X "," Q "," E "," t ")" =>
  (∃ R : X →L[ℂ] X, ∀ f x : X, E f = 0 → E x = 0 →
    (R f = x ↔ (x,f + (t : ℂ) • x) ∈ Q))
local notation "BandsEI(" X "," Q "," w "," g ")" =>
  ((∀ E : X →L[ℂ] X, E w = 0 → (E ≠ 0 ↔ SeesEI(E,g))) ∧
   ∀ (Δ : Set ℝ) (E : X →L[ℂ] X), (0 : ℝ) ∉ Δ → OnEI(X,Q,E,Δ) →
     E w = 0 ∧ (E ≠ 0 ↔ SeesEI(E,g)) ∧
     ∀ t : ℝ, t ∈ Δ → ¬ InvC(X,Q,(t : ℂ)) → OffEI(X,Q,E,t) → SeesEI(E,g))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "TipEJ" => (⟨1,zero_le_one,le_rfl⟩ : UnitSeg)
local notation "BaseEJ" => (⟨0,le_rfl,zero_le_one⟩ : UnitSeg)
local notation "WindowEJ(" U "," t "," f "," h ")" =>
  (f t = 1 ∧ tsupport f ⊆ U ∧ HasCompactSupport f ∧
   (∀ s : ℝ, 0 ≤ f s ∧ f s ≤ 1) ∧ h BaseEJ = 0 ∧ h TipEJ = 0 ∧
   (∀ r : UnitSeg, 0 < r.val → h r = f MassY(r.val)))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "OpenEJ(" M "," S "," Q "," v "," g ")" =>
  (∃ Ψ : C(UnitSeg,ℝ) →L[ℝ] (M →L[ℝ] M),
    (∀ p : ℝ[X], Ψ (p.toContinuousMapOn UnitSeg) = aeval (S 2) p) ∧
    (∀ h k, Ψ (h*k) = Ψ h * Ψ k) ∧ (∀ h, (Ψ h).adjoint = Ψ h) ∧
    ∀ (U : Set ℝ) (t : ℝ), IsOpen U → (0:ℝ) ∉ U → t ∈ U →
      ¬ InvC(CX(M),Q,(t:ℂ)) →
      ∃ (f : C(ℝ,ℝ)) (h : C(UnitSeg,ℝ)) (F : CX(M) →L[ℂ] CX(M)),
        WindowEJ(U,t,f,h) ∧
        (∀ z : CX(M), F z = toLp 2 (Ψ h z.fst,Ψ h z.snd)) ∧
        F EmbedOS(M,v) = 0 ∧ F ≠ 0 ∧ SeesEI(F,g))
set_option quotPrecheck true

open scoped BoundedContinuousFunction
open CompactlySupported CompactlySupportedContinuousMap
set_option quotPrecheck false
local notation "CoordEK" => (⟨fun t => t.val,continuous_subtype_val⟩ : C(UnitSeg,ℝ))
local notation "PosEK" => {r : UnitSeg | 0 < r.val}
local notation "EnergyEK" => (fun r : UnitSeg => MassY(r.val))
local notation "PushEK(" ν ")" => (((ν).restrict PosEK).map EnergyEK)
local notation "ExcEK(" T ")" => {t : ℝ | 0 < t ∧ Real.exp (-2*t) ∈ spectrum ℝ T}
local notation "MomentEK(" ν "," Φ "," x ")" =>
  ((∀ h : C(UnitSeg,ℝ), (∫ r, h r ∂ν) = ⟪x,Φ h x⟫_ℝ) ∧
   (∀ h : C(UnitSeg,ℝ), (∫ r, (h r)^2 ∂ν) = ‖Φ h x‖^2))
set_option quotPrecheck true
set_option quotPrecheck false
local notation "HeatEL(" n "," t ")" => (Real.exp (-2*t))^(n : ℕ)
local notation "RepEL(" C "," μ ")" =>
  (∀ n : ℕ, n ≠ 0 → C n = ∫ t, HeatEL(n,t) ∂μ)

set_option quotPrecheck true
set_option quotPrecheck false
local notation "AmpEM(" C "," b ")" => (fun n : ℕ => Real.exp (2*(n:ℝ)*b) * C n)
local notation "AtomEM(" μ "," b ")" => ((μ).real {b})
local notation "TestEM(" C "," μ "," b ")" =>
  (Tendsto AmpEM(C,b) atTop (𝓝 AtomEM(μ,b)) ∧
    ((∃ a : ℝ, 0 < a ∧ Tendsto AmpEM(C,b) atTop (𝓝 a)) ↔ 0 < μ {b}) ∧
    (Tendsto AmpEM(C,b) atTop (𝓝 0) ↔ μ {b} = 0))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "RootEN(" m ")" => Real.exp (-2*m)
local notation "KerEN(" T "," m ")" => ((T - RootEN(m) • 1).ker)
local notation "EigEN(" T "," m ")" => (∃ z, z ≠ 0 ∧ T z = RootEN(m) • z)
local notation "PhysEN(" H "," Q "," m ")" =>
  (∃ z : CX(H), z ≠ 0 ∧ (z,(m : ℂ) • z) ∈ Q)
set_option quotPrecheck true

set_option quotPrecheck false
local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "Hil[" μ "]" => (Lp ℝ (2 : ℝ≥0∞) μ)
local notation "Tpb" => (fun (h : Site) (f : Obs) =>
  (ContinuousMap.mk (fun U => f (Tr h U)) (Continuous.comp (ContinuousMap.continuous f) (And.left (p4Q2PZ37BCX_shift h))) : Obs))
local notation "Vtr" => (fun (h : Site) {μ ν : Measure Cfg}
    (m : MeasurePreserving (Tr h) μ ν) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Tr h) m : Hil[ν] →ₗᵢ[ℝ] Hil[μ]))

local notation "SpEO" => {b : Site // b 0 = 0}
local notation "RayEO" => (fun n : ℕ => (⟨-Axis 1 n,by simp⟩ : SpEO))
local notation "NegEO" => (fun b : SpEO => (⟨-b.val,by simp [b.property]⟩ : SpEO))
local notation "SumEO" => (fun b c : SpEO => (⟨b.val+c.val,by simp [b.property,c.property]⟩ : SpEO))
set_option quotPrecheck true
set_option quotPrecheck false
local notation "ActionEO(" M "," Q "," U ")" =>
  (∃ V : SpEO → (CX(M) →L[ℂ] CX(M)),
    (∀ b z, (V b z).fst.val = U b z.fst.val ∧ (V b z).snd.val = U b z.snd.val) ∧
    (∀ b z, ‖V b z‖ = ‖z‖) ∧ (∀ b z, V (NegEO b) (V b z) = z) ∧
    (∀ b c z, V b (V c z) = V (SumEO b c) z) ∧
    ∀ m : ℝ, 0 < m → ∃ E : Submodule ℂ CX(M),
      (∀ z, z ∈ E ↔ (z,(m:ℂ) • z) ∈ Q) ∧
      (∀ b z, V b z ∈ E ↔ z ∈ E) ∧
      (∀ z ∈ E, ∀ y, Tendsto (fun n => (⟪V (RayEO n) z,y⟫_ℂ).re) atTop (𝓝 0)) ∧
      (PhysEN(M,Q,m) → ¬ FiniteDimensional ℂ E))
local notation "SpaceEO(" M "," Q "," _S "," v "," j "," R "," D "," A ")" =>
  (∃ F : SpEO → (D →ₗ[ℝ] D), ∃ U : SpEO → (R →ₗᵢ[ℝ] R),
    (∀ b x X, (F b x).val X = x.val (Tr b.val X)) ∧ (∀ b x, U b (j x) = j (F b x)) ∧
    (∀ b x, U b (A x) = A (U b x)) ∧ (∀ b x, U (NegEO b) (U b x) = x) ∧
    (∀ b c x, U b (U c x) = U (SumEO b c) x) ∧
    (∀ x y : R, Tendsto (fun n => ⟪U (RayEO n) y,x⟫_ℝ) atTop
      (𝓝 (⟪(v).val,x⟫_ℝ * ⟪(v).val,y⟫_ℝ))) ∧ ActionEO(M,Q,U))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "SpecEP(" X "," Q ")" => {z : ℂ | ¬ InvC(X,Q,z)}
local notation "IsoEP(" s "," z ")" =>
  (∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ s, dist w z < ε → w = z)
local notation "EigEP(" X "," Q "," z ")" =>
  ((Q).comap ((LinearMap.id : X →ₗ[ℂ] X).prod ((z : ℂ) • (LinearMap.id : X →ₗ[ℂ] X))))
local notation "DiscEP(" X "," Q ")" =>
  {z : ℂ | z ∈ SpecEP(X,Q) ∧ IsoEP(SpecEP(X,Q),z) ∧
    (∃ x : X, x ≠ 0 ∧ (x,z • x) ∈ Q) ∧ FiniteDimensional ℂ EigEP(X,Q,z)}
local notation "EssEP(" X "," Q ")" => (SpecEP(X,Q) \ DiscEP(X,Q))
local notation "MultEP(" X "," Q ")" =>
  (∀ t : ℝ, 0 < t → (∃ x : X, x ≠ 0 ∧ (x,(t:ℂ) • x) ∈ Q) →
    ¬ FiniteDimensional ℂ EigEP(X,Q,(t:ℂ)))
local notation "BoundEP(" X "," Q ")" =>
  (SpecEP(X,Q) ⊆ ({0} : Set ℂ) ∪ Complex.ofReal '' Set.Ici (7/23040))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "ShiftEQ(" X "," Q "," t ")" =>
  (((ContinuousLinearMap.snd ℂ X X).comp (Q).subtypeL) -
    (t : ℂ) • ((ContinuousLinearMap.fst ℂ X X).comp (Q).subtypeL))
local notation "FreeEQ(" X "," Q "," t ")" =>
  (∀ x : X, (x,(t : ℂ) • x) ∈ Q → x = 0)
local notation "WeakEQ(" X "," u ")" =>
  (∀ y : X, Tendsto (fun n : ℕ => ⟪(u) n,y⟫_ℂ) atTop (𝓝 0))
local notation "WeylEQ(" X "," Q "," z ")" =>
  (∃ u w : ℕ → X, (∀ n, (u n,w n) ∈ Q) ∧ (∀ n, ‖u n‖ = 1) ∧
    Tendsto (fun n => w n - (z : ℂ) • u n) atTop (𝓝 0) ∧ WeakEQ(X,u))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "RanER(" X "," Q "," z ")" => (ShiftEQ(X,Q,z)).range
local notation "ClosedER(" X "," Q "," z ")" => IsClosed (RanER(X,Q,z) : Set X)
local notation "FredER(" X "," Q "," z ")" =>
  (ClosedER(X,Q,z) ∧ FiniteDimensional ℂ EigEP(X,Q,z) ∧
    FiniteDimensional ℂ (X ⧸ RanER(X,Q,z)))
local notation "VacER(" X "," Q ")" =>
  (FredER(X,Q,0) ∧ Module.finrank ℂ EigEP(X,Q,0) = 1 ∧
    Module.finrank ℂ (X ⧸ RanER(X,Q,0)) = 1)
local notation "ClassER(" X "," Q ")" =>
  ((∀ z : ℂ, (z ∈ EssEP(X,Q) ↔ WeylEQ(X,Q,z)) ∧
    (WeylEQ(X,Q,z) ↔ ¬ FredER(X,Q,z))) ∧ VacER(X,Q) ∧
    (∀ z : ℂ, InvC(X,Q,z) → FredER(X,Q,z) ∧ EigEP(X,Q,z) = ⊥ ∧ RanER(X,Q,z) = ⊤) ∧
    MultEP(X,Q) ∧ (∀ t : ℝ, 0 < t → ¬ InvC(X,Q,(t:ℂ)) → FreeEQ(X,Q,t) →
    DenseRange ShiftEQ(X,Q,t) ∧ ¬ ClosedER(X,Q,t)))
local notation "PointES(" X "," Q "," t ")" =>
  (∃ x : X, x ≠ 0 ∧ (x,(t:ℂ) • x) ∈ Q)
local notation "ContES(" X "," Q "," t ")" =>
  (FreeEQ(X,Q,t) ∧ DenseRange ShiftEQ(X,Q,t) ∧ RanER(X,Q,t) ≠ ⊤)
local notation "ClassES(" X "," Q "," ν "," Y "," C "," b ")" =>
  ((∀ t : ℝ, 0 < t →
    (PointES(X,Q,t) ↔ ∃ u : Y, 0 < PushEK((ν u)) {t}) ∧
    (ContES(X,Q,t) ↔ (t:ℂ) ∈ EssEP(X,Q) ∧ ∀ u : Y, PushEK((ν u)) {t} = 0) ∧
    (ContES(X,Q,t) ↔ FreeEQ(X,Q,t) ∧ ¬ ClosedER(X,Q,t)) ∧
    (FreeEQ(X,Q,t) → DenseRange ShiftEQ(X,Q,t)) ∧
    ((t:ℂ) ∈ EssEP(X,Q) ↔ PointES(X,Q,t) ∨ ContES(X,Q,t)) ∧
    ¬ (PointES(X,Q,t) ∧ ContES(X,Q,t))) ∧
    (ContES(X,Q,b) ↔ ∀ u : Y, 0 < C u 1 → Tendsto AmpEM((C u),b) atTop (𝓝 0)) ∧
    (PointES(X,Q,b) ∨ ContES(X,Q,b)))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "RemET(" C "," μ "," b "," n ")" =>
  (AmpEM(C,b) n - AtomEM(μ,b))
local notation "RateET(" C "," μ "," b "," d ")" =>
  (∀ k : ℕ, RemET(C,μ,b,(k+1)) ≤ Real.exp (-2*(k:ℝ)*d) * RemET(C,μ,b,1))
local notation "HoleET(" s "," b "," d ")" =>
  (∀ t ∈ s, b < t → b+d ≤ t)
local notation "KerET(" b "," n ")" => (fun t : ℝ => Real.exp (2*(b-t)) ^ (n : ℕ))
local notation "ClassET(" X "," Q "," μ "," Y "," C "," b ")" =>
  ((∀ u : Y, ∀ n : ℕ, n ≠ 0 →
    RemET((C u),(μ u),b,n) = ∫ t in Ioi b, KerET(b,n) t ∂(μ u)) ∧
   (∀ u : Y, ∀ n : ℕ, n ≠ 0 → 0 ≤ RemET((C u),(μ u),b,n)) ∧
   (∀ d : ℝ, 0 < d → (HoleET(EnergyEC(X,Q),b,d) ↔ ∀ u : Y, RateET((C u),(μ u),b,d))) ∧
   (IsoEP(EnergyEC(X,Q),b) ↔ ∃ d : ℝ, 0 < d ∧ ∀ u : Y, RateET((C u),(μ u),b,d)) ∧
   (IsoEP(EnergyEC(X,Q),b) →
     (∃ u : Y, 0 < C u 1 ∧ 0 < μ u {b}) ∧ PointES(X,Q,b) ∧
     ¬ FiniteDimensional ℂ EigEP(X,Q,(b:ℂ))))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "TailEU(" μ "," b ")" => ((μ).support ∩ Ioi b)
local notation "MassEU(" μ "," b ")" => (sInf TailEU(μ,b))
local notation "ValuesEU(" μ "," C "," Y "," b ")" =>
  {m : ℝ | ∃ u : Y, 0 < RemET((C u),(μ u),b,1) ∧ MassEU((μ u),b) = m}
local notation "BreakEU(" C "," μ "," b "," d ")" =>
  (∃ k : ℕ, Real.exp (-2*(k:ℝ)*d) * RemET(C,μ,b,1) < RemET(C,μ,b,(k+1)))
local notation "ClassEU(" s "," μ "," Y "," C "," b ")" =>
  ((∀ u : Y, (0 < RemET((C u),(μ u),b,1) ↔ TailEU((μ u),b).Nonempty) ∧
    (0 < RemET((C u),(μ u),b,1) →
      IsGLB TailEU((μ u),b) MassEU((μ u),b) ∧
      IsGreatest {m : ℝ | RateET((C u),(μ u),b,(m-b))} MassEU((μ u),b))) ∧
   (∀ u : Y, ∀ d : ℝ,
     (0 < μ u (Ioo b (b+d)) ↔ BreakEU((C u),(μ u),b,d)) ∧
     (0 < μ u (Ioo b (b+d)) ↔ 0 < RemET((C u),(μ u),b,1) ∧ MassEU((μ u),b) < b+d)) ∧
   (¬ IsoEP(s,b) ↔ ∀ d : ℝ, 0 < d → ∃ u : Y, BreakEU((C u),(μ u),b,d)) ∧
   (¬ IsoEP(s,b) ↔ ∀ d : ℝ, 0 < d → ∃ u : Y, 0 < μ u (Ioo b (b+d))) ∧
   (¬ IsoEP(s,b) ↔ IsGLB ValuesEU(μ,C,Y,b) b))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "MomEV(" ν ")" => (fun n : ℕ => ∫ t : ℝ, HeatEL(n,t) ∂ν)
local notation "SeqEV(" C "," μ "," b ")" => (fun k : ℕ => RemET(C,μ,b,(k+1)))
local notation "OptEV(" D "," b "," m ")" =>
  (IsGreatest {a : ℝ | ∀ k : ℕ, D k ≤ Real.exp (-2*(k:ℝ)*(a-b)) * D 0} m)
local notation "LimitEV(" D "," b "," m ")" =>
  ((∀ k : ℕ, 0 < D k) ∧ Monotone (RatioY(D)) ∧
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ Tendsto (RatioY(D)) atTop (𝓝 q) ∧
      m = b - Real.log q / 2 ∧ q = Real.exp (-2*(m-b)) ∧
      Antitone (fun k : ℕ => b - Real.log (RatioY(D) k) / 2) ∧
      Tendsto (fun k : ℕ => b - Real.log (RatioY(D) k) / 2) atTop (𝓝 m))
local notation "ClassEV(" μ "," Y "," C "," b ")" =>
  (∀ u : Y, 0 < RemET((C u),(μ u),b,1) →
    LimitEV(SeqEV((C u),(μ u),b),b,MassEU((μ u),b)))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "LimitsEW(" D "," Y ")" =>
  {q : ℝ | ∃ u : Y, 0 < D u 0 ∧ Tendsto (RatioY((D u))) atTop (𝓝 q)}
local notation "SamplesEW(" D "," Y ")" =>
  {q : ℝ | ∃ u : Y, 0 < D u 0 ∧ ∃ k : ℕ, RatioY((D u)) k = q}
local notation "TestEW(" s "," Q "," P "," b ")" =>
  ((∀ q ∈ Q, 0 < q ∧ q ≤ (1:ℝ)) ∧
   upperBounds P = upperBounds Q ∧
   (¬ IsoEP(s,b) ↔ IsLUB Q (1:ℝ)) ∧
   (¬ IsoEP(s,b) ↔ IsLUB P (1:ℝ)) ∧
   (Q = ∅ → IsoEP(s,b) ∧ P = ∅) ∧
   ((Q).Nonempty → sSup P = sSup Q ∧
     (¬ IsoEP(s,b) ↔ sSup Q = (1:ℝ)) ∧ (IsoEP(s,b) ↔ sSup Q < (1:ℝ))))
local notation "ClassEW(" s "," μ "," Y "," C "," b ")" =>
  (let D := fun u : Y => SeqEV((C u),(μ u),b)
   TestEW(s,LimitsEW(D,Y),SamplesEW(D,Y),b) ∧
   (∀ u : Y, ∀ d : ℝ, 0 < μ u (Ioo b (b+d)) ↔
     0 < D u 0 ∧ ∃ k : ℕ, Real.exp (-2*d) < RatioY((D u)) k))
set_option quotPrecheck true

set_option quotPrecheck false
local notation "StepsEX(" s "," b ")" => {x : ℝ | ∃ t ∈ s, b < t ∧ x = t-b}
local notation "CutsEX(" A "," Q ")" =>
  (∀ d : ℝ, d ∈ lowerBounds A ↔ Real.exp (-2*d) ∈ upperBounds Q)
local notation "ResultEX(" A "," Q "," P ")" =>
  (CutsEX(A,Q) ∧ CutsEX(A,P) ∧ ((A).Nonempty ↔ (Q).Nonempty) ∧
    ((A).Nonempty →
      0 < sSup Q ∧ sSup Q ≤ (1:ℝ) ∧ sSup P = sSup Q ∧
      IsGLB A MassY((sSup Q)) ∧ sInf A = MassY((sSup Q)) ∧ sInf A = MassY((sSup P)) ∧
      sSup Q = Real.exp (-2*sInf A)))
local notation "ClassEX(" s "," μ "," Y "," C "," b ")" =>
  (let D := fun u : Y => SeqEV((C u),(μ u),b)
   ResultEX(StepsEX(s,b),LimitsEW(D,Y),SamplesEW(D,Y)))
local notation "AcFE(" ρ ")" =>
  ((volume : Measure ℝ).withDensity ((ρ).rnDeriv (volume : Measure ℝ)))
local notation "SplitFE(" ρ ")" =>
  ((ρ).singularPart (volume : Measure ℝ) + AcFE(ρ) = ρ ∧
    Measure.MutuallySingular ((ρ).singularPart (volume : Measure ℝ)) volume ∧
    (AcFE(ρ) = 0 ↔ Measure.MutuallySingular ρ volume) ∧
    (AcFE(ρ) = 0 ↔ (ρ).rnDeriv (volume : Measure ℝ) =ᵐ[volume] 0))
local notation "CorrFF(" ρ ")" =>
  (fun t : ℝ => ∫ x : ℝ, Complex.exp (((-t*x : ℝ) : ℂ) * Complex.I) ∂ρ)

local notation "BandFH(" n ")" =>
  (Set.Ico ((2 : ℝ) ^ (n : ℕ)) ((2 : ℝ) ^ ((n : ℕ)+1)))
local notation "TotalFH(" ρ ")" =>
  (Summable (fun n : ℕ => ∫ t : ℝ in BandFH(n), ‖CorrFF(ρ) t‖ ^ 2))
local notation "PowerFH(" ρ ")" =>
  (∃ δ C T : ℝ, 0 < δ ∧ ∀ R : ℝ, T ≤ R →
    (∫ t : ℝ in Set.Ico R (2*R), ‖CorrFF(ρ) t‖ ^ 2) ≤ C * R ^ (-δ))
local notation "LocalFH(" E "," S "," W "," F "," ρ "," Y ")" =>
  ((∀ u : Y, (TotalFH((ρ u)) ↔ MemLp CorrFF((ρ u)) 2 volume) ∧
      (PowerFH((ρ u)) → TotalFH((ρ u))) ∧
      ((TotalFH((ρ u)) ∨ PowerFH((ρ u))) → MemLp CorrFF((ρ u)) 2 volume ∧ (ρ u) ≪ volume ∧
        ((ρ u) ≠ 0 → AcFE((ρ u)) ≠ 0))) ∧
   ((∃ u : Y, (ρ u) ≠ 0 ∧ (TotalFH((ρ u)) ∨ PowerFH((ρ u)))) → volume E = ∞ ∧
      ∃ a c : ℝ, 0 < a ∧ a < c ∧ Set.Icc a c ⊆ E ∧
      let M := (⌈a / (c-a)⌉₊ : ℝ) * a
      0 < M ∧ Set.Ici M ⊆ E ∧ Complex.ofReal '' Set.Ici M ⊆ S ∧
      ∀ t : ℝ, M ≤ t →
        W (t:ℂ) ∧ ¬ F (t:ℂ) ∧ ¬ IsoEP(E,t) ∧ ¬ IsoEP(S,(t:ℂ)) ∧
        ∀ z ∈ S, (t:ℂ)+z ∈ S ∧ W ((t:ℂ)+z) ∧ ¬ F ((t:ℂ)+z) ∧ ¬ IsoEP(S,((t:ℂ)+z))))
local notation "DecayFG(" ρ ")" =>
  (∃ α C T : ℝ, 1/2 < α ∧ ∀ t : ℝ, T ≤ t → ‖CorrFF(ρ) t‖ ≤ C * (1 + t) ^ (-α))
local notation "LocalFG(" E "," S "," W "," F "," ρ "," Y ")" =>
  ((∀ u : Y, DecayFG((ρ u)) → MemLp CorrFF((ρ u)) 2 volume ∧ (ρ u) ≪ volume ∧
        ((ρ u) ≠ 0 → AcFE((ρ u)) ≠ 0)) ∧
   ((∃ u : Y, (ρ u) ≠ 0 ∧ DecayFG((ρ u))) → volume E = ∞ ∧
      ∃ a c : ℝ, 0 < a ∧ a < c ∧ Set.Icc a c ⊆ E ∧
      let M := (⌈a / (c-a)⌉₊ : ℝ) * a
      0 < M ∧ Set.Ici M ⊆ E ∧ Complex.ofReal '' Set.Ici M ⊆ S ∧
      ∀ t : ℝ, M ≤ t →
        W (t:ℂ) ∧ ¬ F (t:ℂ) ∧ ¬ IsoEP(E,t) ∧ ¬ IsoEP(S,(t:ℂ)) ∧
        ∀ z ∈ S, (t:ℂ)+z ∈ S ∧ W ((t:ℂ)+z) ∧ ¬ F ((t:ℂ)+z) ∧ ¬ IsoEP(S,((t:ℂ)+z))))
local notation "LocalFF(" E "," S "," W "," F "," ρ "," Y ")" =>
  ((∀ u : Y, MemLp CorrFF((ρ u)) 2 volume → (ρ u) ≪ volume ∧
        ((ρ u) ≠ 0 → AcFE((ρ u)) ≠ 0)) ∧
   ((∃ u : Y, (ρ u) ≠ 0 ∧ MemLp CorrFF((ρ u)) 2 volume) → volume E = ∞ ∧
      ∃ a c : ℝ, 0 < a ∧ a < c ∧ Set.Icc a c ⊆ E ∧
      let M := (⌈a / (c-a)⌉₊ : ℝ) * a
      0 < M ∧ Set.Ici M ⊆ E ∧ Complex.ofReal '' Set.Ici M ⊆ S ∧
      ∀ t : ℝ, M ≤ t →
        W (t:ℂ) ∧ ¬ F (t:ℂ) ∧ ¬ IsoEP(E,t) ∧ ¬ IsoEP(S,(t:ℂ)) ∧
        ∀ z ∈ S, (t:ℂ)+z ∈ S ∧ W ((t:ℂ)+z) ∧ ¬ F ((t:ℂ)+z) ∧ ¬ IsoEP(S,((t:ℂ)+z))))
local notation "LocalFE(" E "," S "," W "," F "," ρ "," Y ")" =>
  ((∀ u : Y, SplitFE((ρ u)) ∧ (ρ u).support ⊆ E ∧
      (AcFE((ρ u)) ≠ 0 → 0 < volume (ρ u).support ∧ 0 < volume E)) ∧
   ((¬ ∃ M : ℝ, 0 < M ∧ Set.Ici M ⊆ E) →
      ∀ u : Y, Measure.MutuallySingular (ρ u) volume ∧ AcFE((ρ u)) = 0) ∧
   ((∃ u : Y, AcFE((ρ u)) ≠ 0) → volume E = ∞ ∧
      ∃ a c : ℝ, 0 < a ∧ a < c ∧ Set.Icc a c ⊆ E ∧
      let M := (⌈a / (c-a)⌉₊ : ℝ) * a
      0 < M ∧ Set.Ici M ⊆ E ∧ Complex.ofReal '' Set.Ici M ⊆ S ∧
      ∀ t : ℝ, M ≤ t →
        W (t:ℂ) ∧ ¬ F (t:ℂ) ∧ ¬ IsoEP(E,t) ∧ ¬ IsoEP(S,(t:ℂ)) ∧
        ∀ z ∈ S, (t:ℂ)+z ∈ S ∧ W ((t:ℂ)+z) ∧ ¬ F ((t:ℂ)+z) ∧ ¬ IsoEP(S,((t:ℂ)+z))))
local notation "MassFD(" E "," S "," W "," F ")" =>
  (IsClosed E ∧
   (volume E = 0 ∨ volume E = ∞) ∧
   (0 < volume E ↔ ∃ M : ℝ, 0 < M ∧ Set.Ici M ⊆ E) ∧
   (0 < volume E → ∃ a c : ℝ, 0 < a ∧ a < c ∧ Set.Icc a c ⊆ E ∧
    let M := (⌈a / (c-a)⌉₊ : ℝ) * a
    0 < M ∧ Set.Ici M ⊆ E ∧ Complex.ofReal '' Set.Ici M ⊆ S ∧
    ∀ t : ℝ, M ≤ t →
      W (t:ℂ) ∧ ¬ F (t:ℂ) ∧ ¬ IsoEP(E,t) ∧ ¬ IsoEP(S,(t:ℂ)) ∧
      ∀ z ∈ S, (t:ℂ)+z ∈ S ∧ W ((t:ℂ)+z) ∧ ¬ F ((t:ℂ)+z) ∧ ¬ IsoEP(S,((t:ℂ)+z))))
local notation "RayFC(" E "," S "," W "," F ")" =>
  (∀ a c : ℝ, 0 < a → a < c → Set.Icc a c ⊆ E →
    let M := (⌈a / (c-a)⌉₊ : ℝ) * a
    0 < M ∧ Set.Ici M ⊆ E ∧ Complex.ofReal '' Set.Ici M ⊆ S ∧
    ∀ t : ℝ, M ≤ t →
      W (t:ℂ) ∧ ¬ F (t:ℂ) ∧ ¬ IsoEP(E,t) ∧ ¬ IsoEP(S,(t:ℂ)) ∧
      ∀ z ∈ S, (t:ℂ)+z ∈ S ∧ W ((t:ℂ)+z) ∧ ¬ F ((t:ℂ)+z) ∧ ¬ IsoEP(S,((t:ℂ)+z)))
local notation "SumsFB(" E "," S "," W "," F ")" =>
  ((∀ x y : ℝ, x ∈ E → y ∈ E →
    Complex.ofReal (x+y) ∈ S ∧ W (Complex.ofReal (x+y)) ∧ ¬ F (Complex.ofReal (x+y))) ∧
   (∀ z w : ℂ, z ∈ S → w ∈ S →
    z+w ∈ S ∧ W (z+w) ∧ ¬ F (z+w) ∧
    ((¬ IsoEP(S,z) ∨ ¬ IsoEP(S,w)) → ¬ IsoEP(S,z+w))) ∧
   (∀ m : ℝ, ∃ t : ℝ, m < t ∧ (t:ℂ) ∈ S ∧ W (t:ℂ) ∧ ¬ F (t:ℂ)))
local notation "FinalEY(" s "," μ "," Y "," C "," b ")" =>
  (let D := fun u : Y => SeqEV((C u),(μ u),b)
   let A := StepsEX(s,b)
   let Q := LimitsEW(D,Y)
   let P := SamplesEW(D,Y)
   (∃ t ∈ s, b < t) ∧ A.Nonempty ∧ Q.Nonempty ∧
   0 < sSup Q ∧ sSup Q ≤ (1:ℝ) ∧ sSup P = sSup Q ∧
   IsGLB A MassY((sSup Q)) ∧ sInf A = MassY((sSup Q)) ∧ sInf A = MassY((sSup P)) ∧
   sSup Q = Real.exp (-2*sInf A))
set_option quotPrecheck true



open FourierTransform SchwartzMap
set_option quotPrecheck false
local notation "NearFI(" h ")" => {p : ℝ × ℝ | |p.1 - p.2| ≤ (h : ℝ)}
local notation "QFI(" ρ "," h ")" => ((ρ).prod (ρ)).real NearFI(h)
local notation "LinearFI(" ρ ")" =>
  (∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ h : ℝ, 0 < h → h ≤ r → QFI(ρ,h) ≤ C*h)
local notation "PhFI(" t "," z ")" =>
  (Complex.exp (((-(2*Real.pi*(t))*(z) : ℝ) : ℂ) * Complex.I))
local notation "AmpFI(" ρ "," t ")" => (‖CorrFF(ρ) (2*Real.pi*(t))‖ ^ 2)

local notation "LocalFI(" E "," S "," W "," F "," ρ "," Y ")" =>
  ((∀ u : Y, LinearFI((ρ u)) → MemLp CorrFF((ρ u)) 2 volume ∧ (ρ u) ≪ volume ∧
        ((ρ u) ≠ 0 → AcFE((ρ u)) ≠ 0)) ∧
   ((∃ u : Y, (ρ u) ≠ 0 ∧ LinearFI((ρ u))) → volume E = ∞ ∧
      ∃ a c : ℝ, 0 < a ∧ a < c ∧ Set.Icc a c ⊆ E ∧
      let M := (⌈a / (c-a)⌉₊ : ℝ) * a
      0 < M ∧ Set.Ici M ⊆ E ∧ Complex.ofReal '' Set.Ici M ⊆ S ∧
      ∀ t : ℝ, M ≤ t →
        W (t:ℂ) ∧ ¬ F (t:ℂ) ∧ ¬ IsoEP(E,t) ∧ ¬ IsoEP(S,(t:ℂ)) ∧
        ∀ z ∈ S, (t:ℂ)+z ∈ S ∧ W ((t:ℂ)+z) ∧ ¬ F ((t:ℂ)+z) ∧ ¬ IsoEP(S,((t:ℂ)+z))))
local notation "BinFJ(" h "," k ")" =>
  (Set.Ico (((k : ℤ) : ℝ) * (h : ℝ)) ((((k : ℤ) : ℝ)+1) * (h : ℝ)))
local notation "StripFJ(" h "," j ")" =>
  (⋃ k : ℤ, BinFJ(h,k) ×ˢ BinFJ(h,(k+(j:ℤ))))
local notation "SumFJ(" ρ "," h ")" =>
  (∑' k : ℤ, ((ρ).real BinFJ(h,k))^2)
local notation "BoundFJ(" ρ ")" =>
  (∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ h : ℝ, 0 < h → h ≤ r → SumFJ(ρ,h) ≤ C*h)

local notation "LocalFJ(" E "," S "," W "," F "," ρ "," Y ")" =>
  ((∀ u : Y, BoundFJ((ρ u)) → MemLp CorrFF((ρ u)) 2 volume ∧ (ρ u) ≪ volume ∧
        ((ρ u) ≠ 0 → AcFE((ρ u)) ≠ 0)) ∧
   ((∃ u : Y, (ρ u) ≠ 0 ∧ BoundFJ((ρ u))) → volume E = ∞ ∧
      ∃ a c : ℝ, 0 < a ∧ a < c ∧ Set.Icc a c ⊆ E ∧
      let M := (⌈a / (c-a)⌉₊ : ℝ) * a
      0 < M ∧ Set.Ici M ⊆ E ∧ Complex.ofReal '' Set.Ici M ⊆ S ∧
      ∀ t : ℝ, M ≤ t →
        W (t:ℂ) ∧ ¬ F (t:ℂ) ∧ ¬ IsoEP(E,t) ∧ ¬ IsoEP(S,(t:ℂ)) ∧
        ∀ z ∈ S, (t:ℂ)+z ∈ S ∧ W ((t:ℂ)+z) ∧ ¬ F ((t:ℂ)+z) ∧ ¬ IsoEP(S,((t:ℂ)+z))))
local notation "ProbFK(" ρ "," h "," k ")" =>
  ((ρ).real BinFJ(h,k) / (ρ).real Set.univ)
local notation "CollFK(" ρ "," h ")" =>
  (∑' k : ℤ, ProbFK(ρ,h,k)^2)
local notation "EntropyFK(" ρ "," h ")" => (-Real.log CollFK(ρ,h))
local notation "LowerFK(" ρ ")" =>
  ((ρ) ≠ 0 ∧ ∃ D r : ℝ, 0 < r ∧ ∀ h : ℝ, 0 < h → h ≤ r →
    Real.log (1/h) - D ≤ EntropyFK(ρ,h))
local notation "LocalFK(" E "," S "," W "," F "," ρ "," Y ")" =>
  ((∀ u : Y, LowerFK((ρ u)) → MemLp CorrFF((ρ u)) 2 volume ∧ (ρ u) ≪ volume ∧
        ((ρ u) ≠ 0 → AcFE((ρ u)) ≠ 0)) ∧
   ((∃ u : Y, (ρ u) ≠ 0 ∧ LowerFK((ρ u))) → volume E = ∞ ∧
      ∃ a c : ℝ, 0 < a ∧ a < c ∧ Set.Icc a c ⊆ E ∧
      let M := (⌈a / (c-a)⌉₊ : ℝ) * a
      0 < M ∧ Set.Ici M ⊆ E ∧ Complex.ofReal '' Set.Ici M ⊆ S ∧
      ∀ t : ℝ, M ≤ t →
        W (t:ℂ) ∧ ¬ F (t:ℂ) ∧ ¬ IsoEP(E,t) ∧ ¬ IsoEP(S,(t:ℂ)) ∧
        ∀ z ∈ S, (t:ℂ)+z ∈ S ∧ W ((t:ℂ)+z) ∧ ¬ F ((t:ℂ)+z) ∧ ¬ IsoEP(S,((t:ℂ)+z))))
set_option quotPrecheck true
set_option quotPrecheck false
local notation "FamilyFK(" T "," Φ "," x "," Y "," Q "," M "," C ")" =>
  (∃ ν : Y → Measure UnitSeg,
    LocalFK(EnergyEC(CX(M),Q),EssEP(CX(M),Q),(fun z : ℂ => WeylEQ(CX(M),Q,z)),
      (fun z : ℂ => FredER(CX(M),Q,z)),(fun u : Y => PushEK((ν u))),Y) ∧
    LocalFJ(EnergyEC(CX(M),Q),EssEP(CX(M),Q),(fun z : ℂ => WeylEQ(CX(M),Q,z)),
      (fun z : ℂ => FredER(CX(M),Q,z)),(fun u : Y => PushEK((ν u))),Y) ∧
    LocalFI(EnergyEC(CX(M),Q),EssEP(CX(M),Q),(fun z : ℂ => WeylEQ(CX(M),Q,z)),
      (fun z : ℂ => FredER(CX(M),Q,z)),(fun u : Y => PushEK((ν u))),Y) ∧
    LocalFH(EnergyEC(CX(M),Q),EssEP(CX(M),Q),(fun z : ℂ => WeylEQ(CX(M),Q,z)),
      (fun z : ℂ => FredER(CX(M),Q,z)),(fun u : Y => PushEK((ν u))),Y) ∧
    LocalFG(EnergyEC(CX(M),Q),EssEP(CX(M),Q),(fun z : ℂ => WeylEQ(CX(M),Q,z)),
      (fun z : ℂ => FredER(CX(M),Q,z)),(fun u : Y => PushEK((ν u))),Y) ∧
    LocalFF(EnergyEC(CX(M),Q),EssEP(CX(M),Q),(fun z : ℂ => WeylEQ(CX(M),Q,z)),
      (fun z : ℂ => FredER(CX(M),Q,z)),(fun u : Y => PushEK((ν u))),Y) ∧
    LocalFE(EnergyEC(CX(M),Q),EssEP(CX(M),Q),(fun z : ℂ => WeylEQ(CX(M),Q,z)),
      (fun z : ℂ => FredER(CX(M),Q,z)),(fun u : Y => PushEK((ν u))),Y) ∧
    FinalEY(EnergyEC(CX(M),Q),(fun u : Y => PushEK((ν u))),Y,C,MassY(‖T‖)) ∧ ClassEX(EnergyEC(CX(M),Q),(fun u : Y => PushEK((ν u))),Y,C,MassY(‖T‖)) ∧ ClassEW(EnergyEC(CX(M),Q),(fun u : Y => PushEK((ν u))),Y,C,MassY(‖T‖)) ∧ ClassEV((fun u : Y => PushEK((ν u))),Y,C,MassY(‖T‖)) ∧ ClassEU(EnergyEC(CX(M),Q),(fun u : Y => PushEK((ν u))),Y,C,MassY(‖T‖)) ∧ ClassET(CX(M),Q,(fun u : Y => PushEK((ν u))),Y,C,MassY(‖T‖)) ∧ ClassES(CX(M),Q,ν,Y,C,MassY(‖T‖)) ∧
    (EssEP(CX(M),Q) = Complex.ofReal '' closure (⋃ u, PushEK((ν u)).support) ∧
      ∀ t ∈ EnergyEC(CX(M),Q), IsoEP(EnergyEC(CX(M),Q),t) →
        (∃ u, 0 < PushEK((ν u)) {t}) ∧ ¬ FiniteDimensional ℂ EigEP(CX(M),Q,(t:ℂ))) ∧
    ((∀ m : ℝ, 0 < m → ∃ _ck : CompleteSpace KerEN(T,m),
      (∀ u : Y, AtomEM(PushEK((ν u)),m) = ‖(KerEN(T,m)).starProjection (x u)‖^2 ∧
        (0 < PushEK((ν u)) {m} ↔ (KerEN(T,m)).starProjection (x u) ≠ 0)) ∧
      (PhysEN(M,Q,m) ↔ EigEN(T,m)) ∧
      (PhysEN(M,Q,m) ↔ ∃ u : Y, 0 < C u 1 ∧ 0 < PushEK((ν u)) {m})) ∧
     (PhysEN(M,Q,MassY(‖T‖)) ↔ ∃ u : Y, 0 < C u 1 ∧
       ∃ a : ℝ, 0 < a ∧ Tendsto AmpEM((C u),MassY(‖T‖)) atTop (𝓝 a))) ∧
    (∀ u : Y, 0 < C u 1 → ∃ r : ℝ, Tendsto (RatioY(C u)) atTop (𝓝 r) ∧
      IsLeast PushEK((ν u)).support MassY(r) ∧
      TestEM((C u),PushEK((ν u)),MassY(r)) ∧ TestEM((C u),PushEK((ν u)),MassY(‖T‖)) ∧
      ((∃ a : ℝ, 0 < a ∧ Tendsto AmpEM((C u),MassY(‖T‖)) atTop (𝓝 a)) ↔
        MassY(‖T‖) = MassY(r) ∧ 0 < PushEK((ν u)) {MassY(r)})) ∧
    ((∀ u : Y, (∀ n : ℕ, n ≠ 0 →
      C u n = ⟪x u,(T^n) (x u)⟫_ℝ ∧
      C u n = ∫ r, r.val^n ∂(ν u)) ∧ RepEL((C u),PushEK((ν u))) ∧
      (∀ n : ℕ, n ≠ 0 → C u n = ∫ t in Ici MassY(‖T‖), Real.exp (-2*(n:ℝ)*t) ∂PushEK((ν u))) ∧
      (0 < C u 1 → ∃ r : ℝ, Tendsto (RatioY(C u)) atTop (𝓝 r) ∧
        IsLeast PushEK((ν u)).support MassY(r) ∧ sInf PushEK((ν u)).support = MassY(r))) ∧
    IsGLB {m : ℝ | ∃ u : Y, 0 < C u 1 ∧ sInf PushEK((ν u)).support = m} MassY(‖T‖) ) ∧
    (∀ u, IsFiniteMeasure (ν u) ∧ MomentEK((ν u),Φ,(x u)) ∧
      (∀ r ∈ (ν u).support, r.val ∈ spectrum ℝ T) ∧
      IsFiniteMeasure PushEK((ν u)) ∧ PushEK((ν u)).support ⊆ ExcEK(T)) ∧
    (∀ U : Set ℝ, IsOpen U → ∀ t : ℝ, 0 < t → t ∈ U → ¬ InvC(CX(M),Q,(t:ℂ)) →
      ∃ u, 0 < PushEK((ν u)) U) ∧
    closure (⋃ u, PushEK((ν u)).support) = {t : ℝ | 0 < t ∧ ¬ InvC(CX(M),Q,(t:ℂ))})
set_option quotPrecheck true
set_option quotPrecheck false
local notation "EvolveFH(" R "," H "," P "," v "," S "," A "," μ "," j "," D "," K "," B "," T "," I "," Φ ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)),
    MassFD(EnergyEC(CX(H),Q),EssEP(CX(H),Q),(fun z : ℂ => WeylEQ(CX(H),Q,z)),(fun z : ℂ => FredER(CX(H),Q,z))) ∧
    RayFC(EnergyEC(CX(H),Q),EssEP(CX(H),Q),(fun z : ℂ => WeylEQ(CX(H),Q,z)),(fun z : ℂ => FredER(CX(H),Q,z))) ∧
    SumsFB(EnergyEC(CX(H),Q),EssEP(CX(H),Q),(fun z : ℂ => WeylEQ(CX(H),Q,z)),(fun z : ℂ => FredER(CX(H),Q,z))) ∧
    ((∀ u t : D, ∃ v : ℕ → D, ∀ n : ℕ,
       Tendsto (fun k => CurveED(μ,D) (v k) n) atTop (𝓝 (CurveED(μ,D) u n * CurveED(μ,D) t n))) ∧
     (∀ r t : ℝ, 0 < r → 0 < t → r ∈ spectrum ℝ T → t ∈ spectrum ℝ T → r*t ∈ spectrum ℝ T) ∧
     (∀ x y : ℝ, x ∈ EnergyEC(CX(H),Q) → y ∈ EnergyEC(CX(H),Q) → x+y ∈ EnergyEC(CX(H),Q)) ∧
     (∀ x ∈ EnergyEC(CX(H),Q), ∀ n : ℕ, 0 < n → (n:ℝ)*x ∈ EnergyEC(CX(H),Q)) ∧
     (∀ m : ℝ, ∃ x ∈ EnergyEC(CX(H),Q), m < x)) ∧
    ((∀ u : D, 0 < CurveED(μ,D) u 1 → ∀ r : ℝ,
      Tendsto (RatioY((CurveED(μ,D) u))) atTop (𝓝 r) → r^2 ∈ spectrum ℝ T) ∧
     2*MassY(‖T‖) ∈ EnergyEC(CX(H),Q) ∧
     MassY(‖T‖) ∈ StepsEX(EnergyEC(CX(H),Q),MassY(‖T‖)) ∧
     0 ≤ sInf StepsEX(EnergyEC(CX(H),Q),MassY(‖T‖)) ∧
     sInf StepsEX(EnergyEC(CX(H),Q),MassY(‖T‖)) ≤ MassY(‖T‖)) ∧ ClassER(CX(H),Q) ∧ ¬ FredER(CX(H),Q,Complex.ofReal MassY(‖T‖)) ∧ ((∀ z : ℂ, z ∈ EssEP(CX(H),Q) ↔ WeylEQ(CX(H),Q,z)) ∧
    WeylEQ(CX(H),Q,Complex.ofReal MassY(‖T‖))) ∧ SpaceEO(H,Q,S,v,j,R,D,A) ∧
    (DiscEP(CX(H),Q) = ({0} : Set ℂ) ∧
      EssEP(CX(H),Q) = SpecEP(CX(H),Q) \ ({0} : Set ℂ) ∧
      EssEP(CX(H),Q) = Complex.ofReal '' EnergyEC(CX(H),Q) ∧
      IsLeast {t : ℝ | (t:ℂ) ∈ EssEP(CX(H),Q)} MassY(‖T‖) ∧
      Complex.ofReal MassY(‖T‖) ∈ EssEP(CX(H),Q) ∧
      IsLeast ((fun z : ℂ => ‖z‖) '' EssEP(CX(H),Q)) MassY(‖T‖)) ∧ (∃ J : (ℝ × (B^2).kerᗮ) ≃L[ℝ] H,
    (∀ x, (J x).val = I x) ∧ (∀ a x, S 2 (J (a,x)) = J (a,T x)) ∧
    FamilyFK(T,Φ,(fun u : {b : D // FixedEF(b.val)} => (J.symm (ProbeEI(μ,H,D,j,v) u).fst).2),
      {b : D // FixedEF(b.val)},Q,H,(fun u : {b : D // FixedEF(b.val)} => CurveED(μ,D) u.val))) ∧ OpenEJ(H,S,Q,v,ProbeEI(μ,H,D,j,v)) ∧
    (∀ u, ⟪EmbedOS(H,v),ProbeEI(μ,H,D,j,v) u⟫_ℂ = 0) ∧
    BandsEI(CX(H),Q,EmbedOS(H,v),ProbeEI(μ,H,D,j,v)) ∧ FamilyED(μ,D,T,CX(H),Q) ∧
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

local notation "DeltaFL(" r "," a ")" => (-(Real.log (r : ℝ))/(2*(a:ℝ)))
local notation "LimitsFL(" k "," R ")" =>
  (∀ (q c : ℕ → ℝ) (B : ℝ), (∀ n, (R n) (q n) (c n)) → (∀ n, q n ≤ B) →
    (∀ n, 0 ≤ c n ∧ c n ≤ B * EvenRate((k n))) ∧
    Tendsto c atTop (𝓝 0) ∧ ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ c n)
local notation "ModelFL(" beta "," kk "," rr "," rel ")" =>
  (∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K) (f : D),
      ReductionEF(μ,D,j,A) ∧ ValuesED(D,CurveED(μ,D)) = GValuesEF(D,CurveED(μ,D)) ∧ SignalY(μ,D,j,K,B) ∧ Law beta μ ∧ ((95/96 : ℝ) ≤ 1-72*|beta| ∧ SiteEE μ ∧ ThermalEE beta μ) ∧ (∀ u : Obs, u ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E u) ∧
      (∀ f g : D, ∀ n : ℕ, ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n)) ∧
      DenseRange j ∧ A.adjoint = A ∧ a.val = 1 ∧ ⟪j a,j a⟫_ℝ = 1 ∧ A (j a) = j a ∧
      (∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) ∧ (∀ z : K, (B z).val = A z.val) ∧
      B.adjoint = B ∧ ‖B‖ ≤ Real.exp (-(7/23040 : ℝ)) ∧ (B^2).IsPositive ∧
      (B^2).ker = B.ker ∧ 0 < Ctwo μ f.val ∧ Nontrivial (B^2).kerᗮ ∧
      ∃ T : (B^2).kerᗮ →L[ℝ] (B^2).kerᗮ, rr = ‖T‖ ∧
      (∀ u v : ℝ, rel u v ↔ ∃ x : (B^2).kerᗮ, u = ‖x‖^2 ∧ v = ⟪x,(T^kk) x⟫_ℝ) ∧
      SignalZ(μ,D,j,K,B,T) ∧ (∀ x : (B^2).kerᗮ, (T x).val = (B^2) x.val) ∧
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
        RestoreEG(LinearMap.range I,D,j,A) ∧ ExciteEH(μ,LinearMap.range I,K,D,j,j a) ∧ ModelOS(LinearMap.range I) ∧ v.val = j a ∧ (∀ x y, (x,y) ∈ P ↔ RG(S,x,-y)) ∧
        (∀ x, (S 2 x).val = (A^2) x.val) ∧
        (∀ t : ℝ, InvOS(LinearMap.range I,P,t) ↔ Resol(V,L,(B^2).kerᗮ,t)) ∧
        EvolveFH(H,LinearMap.range I,P,v,S,A,μ,j,D,K,B,T,I,Φ))
set_option quotPrecheck true

theorem p4Q2PZ37BFL_scale (r a m : ℝ) (hr : 0 < r) (ha : 0 < a) :
    DeltaFL(r,a) = MassY(r)/a ∧
    (m ≤ DeltaFL(r,a) ↔ r ≤ Real.exp (-2*a*m)) ∧
    (r ≤ CapY → (7/23040 : ℝ)/a ≤ DeltaFL(r,a)) := by
  refine ⟨by simp only [div_eq_mul_inv,mul_inv_rev]; ring,?_,?_⟩
  · rw [le_div_iff₀ (by positivity : 0 < 2*a),← Real.log_le_iff_le_exp hr]
    constructor <;> intro e <;> linarith
  · intro h
    have l := (Real.log_le_iff_le_exp hr).mpr h
    rw [div_le_div_iff₀ ha (by positivity : 0 < 2*a)]
    nlinarith [mul_le_mul_of_nonneg_right l ha.le]

theorem p4Q2PZ37BFL_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (pt : T.IsPositive) (cap : ‖T‖ ≤ CapY) (k : ℕ) (x : E) :
    0 ≤ ⟪x,(T^k) x⟫_ℝ ∧ ⟪x,(T^k) x⟫_ℝ ≤ ‖x‖^2 * EvenRate(k) := by
  constructor
  · induction k using Nat.twoStepInduction generalizing x with
    | zero => rw [pow_zero,ContinuousLinearMap.one_apply]; exact real_inner_self_nonneg
    | one => simpa only [pow_one] using pt.inner_nonneg_right x
    | more n ih _ =>
      rw [pow_succ',pow_succ,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
      have e : ⟪T x,(T^n) (T x)⟫_ℝ = ⟪x,T ((T^n) (T x))⟫_ℝ :=
        pt.isSymmetric x ((T^n) (T x))
      exact (ih (T x)).trans e.le
  · have e : CapY^k = EvenRate(k) := by
      rw [← Real.exp_nat_mul,mul_comm (k:ℝ)]
    have vec (n : ℕ) : ‖(T^n) x‖ ≤ CapY^n * ‖x‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',ContinuousLinearMap.mul_apply,pow_succ',mul_assoc]
        exact (T.le_opNorm _).trans (mul_le_mul cap ih (norm_nonneg _) (Real.exp_pos _).le)
    have p : ‖(T^k) x‖ ≤ EvenRate(k) * ‖x‖ := by rw [← e]; exact vec k
    calc
      _ ≤ ‖x‖ * ‖(T^k) x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (EvenRate(k) * ‖x‖) := mul_le_mul_of_nonneg_left
        p (norm_nonneg _)
      _ = _ := by ring

theorem p4Q2PZ37BFL_clock (a : ℕ → ℝ) (k : ℕ → ℕ) (t : ℝ)
    (ha : ∀ n, 0 < a n) (az : Tendsto a atTop (𝓝 0)) (ht : 0 < t)
    (tk : Tendsto (fun n => 2*a n*(k n:ℝ)) atTop (𝓝 t)) :
    Tendsto k atTop atTop ∧ Tendsto (fun n => EvenRate((k n))) atTop (𝓝 0) := by
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    have z : Tendsto (fun n => 2*a n*(N:ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using (az.const_mul 2).mul_const (N:ℝ)
    filter_upwards [z.eventually_lt_const (show 0 < t/2 by linarith),
      tk.eventually_const_lt (show t/2 < t by linarith)] with n l u
    have hn : (N:ℝ) < (k n:ℝ) := lt_of_mul_lt_mul_left (l.trans u) (by have := ha n; positivity)
    exact_mod_cast hn.le
  refine ⟨hk,?_⟩
  have p : Tendsto (fun n => CapY ^ k n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num : -(7/11520:ℝ) < 0))).comp hk
  simpa only [← Real.exp_nat_mul,mul_comm _ (-(7/11520:ℝ))] using p

theorem p4Q2PZ37BFL_vanish (k : ℕ → ℕ) (R : ℕ → ℝ → ℝ → Prop)
    (rate : Tendsto (fun n => EvenRate((k n))) atTop (𝓝 0))
    (bound : ∀ n q c, R n q c → 0 ≤ c ∧ c ≤ q * EvenRate((k n))) :
    LimitsFL(k,R) := by
  intro q c B h hb
  have lim : Tendsto (fun n => B * EvenRate((k n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using rate.const_mul B
  have le (n : ℕ) : 0 ≤ c n ∧ c n ≤ B * EvenRate((k n)) := by
    obtain ⟨lo,hi⟩ := bound n _ _ (h n)
    exact ⟨lo,hi.trans (mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le)⟩
  have tc : Tendsto c atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds lim (fun n => (le n).1) (fun n => (le n).2)
  refine ⟨le,tc,?_⟩
  rintro ⟨ε,he,hl⟩
  obtain ⟨n,l,u⟩ := (hl.and (tc.eventually_lt_const he)).exists
  exact (not_lt_of_ge l) u

set_option maxHeartbeats 48000000 in
theorem p4Q2PZ37BFL_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) (k : ℕ) :
    ∃ (r : ℝ) (R : ℝ → ℝ → Prop), ModelFL(beta,k,r,R) ∧
      0 < r ∧ r ≤ CapY ∧ (∀ q c, R q c → 0 ≤ c ∧ c ≤ q * EvenRate(k)) := by
  refine Exists.elim (p4Q2PZ37BFK_joint beta hn hb) (fun μ tail1 => ?_)
  refine Exists.elim tail1 (fun hp tail2 => ?_)
  letI := hp
  refine Exists.elim tail2 (fun D tail3 => ?_)
  refine Exists.elim tail3 (fun H tail4 => ?_)
  refine Exists.elim tail4 (fun g tail5 => ?_)
  letI := g
  refine Exists.elim tail5 (fun i tail6 => ?_)
  letI := i
  refine Exists.elim tail6 (fun c tail7 => ?_)
  letI := c
  refine Exists.elim tail7 (fun j tail8 => ?_)
  refine Exists.elim tail8 (fun A tail9 => ?_)
  refine Exists.elim tail9 (fun a tail10 => ?_)
  refine Exists.elim tail10 (fun K tail11 => ?_)
  refine Exists.elim tail11 (fun ck tail12 => ?_)
  letI := ck
  refine Exists.elim tail12 (fun nt tail13 => ?_)
  letI := nt
  refine Exists.elim tail13 (fun B tail14 => ?_)
  refine Exists.elim tail14 (fun f whole => ?_)
  have red := whole.1
  have tail15 := whole.2.2
  have tail17 := tail15.2.2.2
  have tail18 := tail17.2
  have tail19 := tail18.2
  have tail20 := tail19.2
  have tail21 := tail20.2
  have tail22 := tail21.2
  have tail23 := tail22.2
  have tail24 := tail23.2
  have tail25 := tail24.2
  have tail26 := tail25.2
  have tail27 := tail26.2
  have tail28 := tail27.2
  have tail29 := tail28.2
  have tail30 := tail29.2
  have tail31 := tail30.2
  have tail32 := tail31.2
  refine Exists.elim tail32 (fun T tail33 => ?_)
  let R := fun q c : ℝ => ∃ x : (B^2).kerᗮ, q = ‖x‖^2 ∧ c = ⟪x,(T^k) x⟫_ℝ
  have pt := tail33.2.2.2.1
  have pr := tail33.2.2.2.2.2.2.2.1
  have cap := tail33.2.2.2.2.2.2.2.2.1
  refine ⟨‖T‖,R,?_,pr,cap,?_⟩
  · refine ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,?_⟩
    refine ⟨red,whole.2.1,tail15.1,tail15.2.1,tail15.2.2.1,?_⟩
    refine ⟨tail17.1,?_⟩
    refine ⟨tail18.1,?_⟩
    refine ⟨tail19.1,?_⟩
    refine ⟨tail20.1,?_⟩
    refine ⟨tail21.1,?_⟩
    refine ⟨tail22.1,?_⟩
    refine ⟨tail23.1,?_⟩
    refine ⟨tail24.1,?_⟩
    refine ⟨tail25.1,?_⟩
    refine ⟨tail26.1,?_⟩
    refine ⟨tail27.1,?_⟩
    refine ⟨tail28.1,?_⟩
    refine ⟨tail29.1,?_⟩
    refine ⟨tail30.1,?_⟩
    refine ⟨tail31.1,?_⟩
    exact ⟨T,rfl,fun _ _ => Iff.rfl,tail33⟩
  · rintro q y ⟨x,rfl,rfl⟩
    exact p4Q2PZ37BFL_bound T pt cap k x

set_option maxHeartbeats 48000000 in
theorem p4Q2PZ37BFL_sequence (beta a : ℕ → ℝ) (k : ℕ → ℕ) (t : ℝ)
    (hn : ∀ n, beta n ≠ 0) (hb : ∀ n, |beta n| ≤ 1/6912)
    (ha : ∀ n, 0 < a n) (az : Tendsto a atTop (𝓝 0)) (ht : 0 < t)
    (tk : Tendsto (fun n => 2*a n*(k n:ℝ)) atTop (𝓝 t)) :
    ∃ (r : ℕ → ℝ) (R : ℕ → ℝ → ℝ → Prop),
      (∀ n, ModelFL((beta n),(k n),(r n),(R n))) ∧
      (∀ n, (7/23040:ℝ)/a n ≤ DeltaFL((r n),(a n))) ∧
      Tendsto (fun n => DeltaFL((r n),(a n))) atTop atTop ∧
      LimitsFL(k,R) := by
  choose r R h using fun n => p4Q2PZ37BFL_joint (beta n) (hn n) (hb n) (k n)
  have lb (n : ℕ) : (7/23040:ℝ)/a n ≤ DeltaFL((r n),(a n)) :=
    (p4Q2PZ37BFL_scale (r n) (a n) 0 (h n).2.1 (ha n)).2.2 (h n).2.2.1
  refine ⟨r,R,fun n => (h n).1,lb,?_,p4Q2PZ37BFL_vanish k R
    (p4Q2PZ37BFL_clock a k t ha az ht tk).2 (fun n => (h n).2.2.2)⟩
  refine tendsto_atTop.2 fun M => ?_
  have z : Tendsto (fun n => M * a n) atTop (𝓝 0) := by simpa using az.const_mul M
  filter_upwards [z.eventually_lt_const (by norm_num : (0:ℝ) < 7/23040)] with n e
  exact ((le_div_iff₀ (ha n)).mpr e.le).trans (lb n)

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFL_scale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFL_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFL_clock
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFL_vanish
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFL_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BFL_sequence
