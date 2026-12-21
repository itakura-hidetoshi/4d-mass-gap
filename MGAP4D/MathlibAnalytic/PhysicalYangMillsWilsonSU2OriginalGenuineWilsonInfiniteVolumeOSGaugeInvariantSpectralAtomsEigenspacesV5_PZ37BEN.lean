import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSGaugeInvariantSpectralAmplitudeAtomsV5_PZ37BEM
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

theorem p4Q2PZ37BEN_powers {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (sa : A.adjoint = A)
    (K : Submodule ℝ E) [CompleteSpace K] (fix : ∀ y, y ∈ K ↔ A y = y)
    (x : E) (a : ℝ) (lim : Tendsto (fun n : ℕ => ⟪x,(A^n) x⟫_ℝ) atTop (𝓝 a)) :
    ‖K.starProjection x‖^2 = a := by
  let v := fun n : ℕ => (A^n) x
  have step (n : ℕ) : v (n+1) = A (v n) := by
    simp only [v,pow_succ',ContinuousLinearMap.mul_apply]
  have sym (z w : E) : ⟪A z,w⟫_ℝ = ⟪z,A w⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,sa]
  have pair (n k : ℕ) : ⟪v n,v k⟫_ℝ = ⟪x,v (n+k)⟫_ℝ := by
    induction n generalizing k with
    | zero => simp [v]
    | succ n ih =>
      rw [step,sym,← step,ih,show n+1+k = n+(k+1) by omega]
  have norm (n : ℕ) : ‖v n‖^2 = ⟪x,v (n+n)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,pair]
  have cy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (lim.eventually
      (Metric.ball_mem_nhds a (show 0 < ε^2/4 by positivity)))
    have b (i : ℕ) (hi : N ≤ i) : |⟪x,v i⟫_ℝ - a| < ε^2/4 := by
      simpa only [Metric.mem_ball,Real.dist_eq] using hN i hi
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    have bd : ‖v i - v j‖^2 < ε^2 := by
      rw [norm_sub_sq_real,norm,norm,pair]
      linarith [(abs_lt.mp (b (i+i) (by omega))).2,(abs_lt.mp (b (j+j) (by omega))).2,
        (abs_lt.mp (b (i+j) (by omega))).1]
    nlinarith [norm_nonneg (v i - v j)]
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete cy
  have ay : A y = y := by
    apply tendsto_nhds_unique ((A.continuous.tendsto y).comp hy)
    exact (hy.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall step)
  have pr : K.starProjection x = y := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((fix y).2 ay)
    intro w hw
    have e (n : ℕ) : ⟪v n,w⟫_ℝ = ⟪x,w⟫_ℝ := by
      induction n with
      | zero => simp [v]
      | succ n ih => rw [step,sym,(fix w).1 hw,ih]
    rw [inner_sub_left,sub_eq_zero]
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall
      (fun n => (e n).symm))) (hy.inner tendsto_const_nhds)
  rw [pr,← real_inner_self_eq_norm_sq]
  have dn : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  exact tendsto_nhds_unique (hy.inner hy) ((lim.comp dn).congr'
    (Eventually.of_forall (fun n => (pair n n).symm)))

theorem p4Q2PZ37BEN_atom {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (ad : T.adjoint = T)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E))
    (pol : ∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p)
    (x : E) (ν : Measure UnitSeg) [IsFiniteMeasure ν] (mom : MomentEK(ν,Φ,x))
    (s : ℝ) (hs : s ∈ UnitSeg) [CompleteSpace (T - s • 1).ker] :
    ‖(T - s • 1).ker.starProjection x‖^2 = ν.real {t | t.val = s} := by
  let B := T - s • (1 : E →L[ℝ] E)
  let A := 1 - B^2
  have one : (1 : E →L[ℝ] E).adjoint = 1 := by
    symm
    exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun _ _ => rfl)
  have ba : B.adjoint = B := by simp [B,ad,one]
  obtain ⟨sqad,ker,_⟩ := p4Q2PZ37BDH_square B ba
  have aa : A.adjoint = A := by simp [A,sqad,one]
  have fix (z : E) : z ∈ B.ker ↔ A z = z := by
    rw [← ker,LinearMap.mem_ker]
    change (B^2) z = 0 ↔ z - (B^2) z = z
    constructor
    · intro hz
      rw [hz,sub_zero]
    · intro hz
      have he := congrArg (fun w : E => z - w) hz
      simpa only [sub_sub_cancel,sub_self] using he
  let p : ℝ[X] := 1 - (X - Polynomial.C s)^2
  have pe : aeval T p = A := by
    simp only [p,map_sub,map_one,map_pow,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
    rfl
  let f := fun t : UnitSeg => 1 - (t.val-s)^2
  have val (n : ℕ) : ⟪x,(A^n) x⟫_ℝ = ∫ t, (f t)^n ∂ν := by
    have e := mom.1 ((p^n).toContinuousMapOn UnitSeg)
    rw [pol,map_pow,pe] at e
    rw [← e]
    apply integral_congr_ae
    filter_upwards with t
    change eval t.val (p^n) = _
    simp [p,f]
  have bound (t : UnitSeg) : 0 ≤ f t ∧ f t ≤ 1 := by
    dsimp [f]
    constructor
    · nlinarith [t.property.1,t.property.2,hs.1,hs.2,
        mul_nonneg (show 0 ≤ 1-(t.val-s) by linarith [t.property.2,hs.1])
          (show 0 ≤ 1+(t.val-s) by linarith [t.property.1,hs.2])]
    · linarith [sq_nonneg (t.val-s)]
  let F := {t : UnitSeg | t.val = s}
  have ms : MeasurableSet F := (isClosed_eq continuous_subtype_val continuous_const).measurableSet
  have mass : (∫ t, F.indicator (fun _ => (1:ℝ)) t ∂ν) = ν.real F := by
    rw [integral_indicator ms,setIntegral_const,smul_eq_mul,mul_one]
  apply p4Q2PZ37BEN_powers A aa B.ker fix x
  simp_rw [val]
  rw [← mass]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => by unfold f; fun_prop) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with t
    rw [Real.norm_of_nonneg (pow_nonneg (bound t).1 n)]
    exact pow_le_one₀ (bound t).1 (bound t).2
  · filter_upwards with t
    by_cases h : t.val = s
    · rw [Set.indicator_of_mem (show t ∈ F from h)]
      simp [f,h]
    · rw [Set.indicator_of_notMem (show t ∉ F from h)]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (bound t).1
        (sub_lt_self _ (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

theorem p4Q2PZ37BEN_push (ν : Measure UnitSeg) (m : ℝ) :
    AtomEM(PushEK(ν),m) = ν.real {t | t.val = RootEN(m)} := by
  have e : EnergyEK ⁻¹' {m} ∩ PosEK = {t : UnitSeg | t.val = RootEN(m)} := by
    ext t
    change (-(Real.log t.val)/2 = m ∧ 0 < t.val) ↔ t.val = Real.exp (-2*m)
    constructor
    · rintro ⟨h,p⟩
      rw [show -2*m = Real.log t.val by linarith, Real.exp_log p]
    · intro h
      rw [h,Real.log_exp]
      exact ⟨by ring,Real.exp_pos _⟩
  simp only [Measure.real]
  rw [Measure.map_apply (by fun_prop : Measurable EnergyEK) (measurableSet_singleton m),
    Measure.restrict_apply ((by fun_prop : Measurable EnergyEK) (measurableSet_singleton m)),e]

theorem p4Q2PZ37BEN_orbit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : ℝ≥0 → (E →L[ℝ] E)) (o : S 0 = 1) (add : ∀ s t, S (s+t) = S s * S t)
    (ct : ∀ x, Continuous (fun t => S t x)) (m : ℝ) (x : E)
    (h : RG(S,x,-(m • x))) : S 2 x = RootEN(m) • x := by
  let f := fun t : ℝ => S t.toNNReal x
  have cf : Continuous f := (ct x).comp continuous_real_toNNReal
  have d (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt f (-(m • f t)) (Ici t) t := by
    rw [hasDerivWithinAt_iff_tendsto_slope,show Ici t \ {t} = Ioi t by
      ext z; simp only [mem_Ioi]; exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),fun h => ⟨h.le,h.ne'⟩⟩] 
    have tr : Tendsto (fun z : ℝ => z-t) (𝓝[>] t) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (show ContinuousWithinAt (fun z : ℝ => z-t) (Ioi t) t by fun_prop).tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_pos.mpr (show t < z from hz)
    have l := ((S t.toNNReal).continuous.tendsto _).comp (h.comp tr)
    rw [map_neg,map_smul] at l
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : t < z := hz
    simp only [Function.comp_apply,map_smul,map_sub,slope_def_module,f]
    rw [← ContinuousLinearMap.mul_apply,← add,← Real.toNNReal_add ht (sub_nonneg.mpr hz'.le),
      show t+(z-t) = z by ring]
  let F := fun t : ℝ => Real.exp (m*t) • f t
  have der (t : ℝ) (ht : t ∈ Ico (0:ℝ) 2) : HasDerivWithinAt F 0 (Ici t) t := by
    have a := (((hasDerivAt_id' t).const_mul m).exp.hasDerivWithinAt
      (s := Ici t)).smul (d t ht.1)
    convert a using 1
    module
  have e := constant_of_has_deriv_right_zero
    (show ContinuousOn F (Icc 0 2) from (show Continuous F by unfold F; fun_prop).continuousOn)
    der 2 (by norm_num)
  have k : Real.exp (m*2) • S 2 x = x := by
    simpa [F,f,o] using e
  calc
    S 2 x = (Real.exp (-2*m) * Real.exp (m*2)) • S 2 x := by
      rw [← Real.exp_add,show -2*m + m*2 = 0 by ring,Real.exp_zero,one_smul]
    _ = _ := by rw [mul_smul,k]

theorem p4Q2PZ37BEN_roots {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (S : ℝ≥0 → (E →L[ℝ] E)) (o : S 0 = 1)
    (add : ∀ s t, S (s+t) = S s * S t) (ct : ∀ x, Continuous (fun t => S t x))
    (ad : ∀ t, (S t).adjoint = S t) (m : ℝ) (x : E)
    (h : S 2 x = RootEN(m) • x) : RG(S,x,-(m • x)) := by
  let d := fun n : ℕ => 2 * ((1/2 : ℝ)^n)
  have dp (n : ℕ) : 0 < d n := by unfold d; positivity
  have dl : Tendsto d atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [d] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).const_mul (2:ℝ),Eventually.of_forall dp⟩
  have roots (n : ℕ) : S (d n).toNNReal x = Real.exp (-m*d n) • x := by
    induction n with
    | zero =>
      simpa [d,mul_comm] using h
    | succ n ih =>
      let t := (d (n+1)).toNNReal
      let a := Real.exp (-m*d (n+1))
      have pa : 0 < a := Real.exp_pos _
      have eq : d (n+1) + d (n+1) = d n := by unfold d; rw [pow_succ]; ring
      have e : S t (S t x) = (a*a) • x := by
        unfold t a
        rw [← ContinuousLinearMap.mul_apply,← add,← Real.toNNReal_add (dp _).le (dp _).le,
          eq,ih,← Real.exp_add,← mul_add,eq]
      let y := S t x - a • x
      have sy : S t y = -(a • y) := by
        unfold y
        rw [map_sub,map_smul,e,mul_smul,smul_sub,neg_sub]
      have pos : 0 ≤ ⟪y,S t y⟫_ℝ := by
        have k := (p4Q2PZ37BDH_square (S (t/2)) (ad _)).2.2 y
        rw [pow_two,← add,add_halves] at k
        rw [k]
        positivity
      rw [sy,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at pos
      have z : y = 0 := by
        by_contra ne
        exact (not_lt_of_ge pos) (neg_neg_of_pos (mul_pos pa (pow_pos (norm_pos_iff.mpr ne) 2)))
      exact sub_eq_zero.mp z
  have de : HasDerivAt (fun s : ℝ => Real.exp (-m*s)) (-m) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (-m)).exp
  have dx : HasDerivAt (fun s : ℝ => Real.exp (-m*s) • x) (-(m • x)) 0 := by
    simpa using de.smul_const x
  apply (p4Q2PZ37BCI_adjoint S o add ct ad x _).2
  intro u v huv
  have l : Tendsto (fun n => ⟪(d n)⁻¹ • (S (d n).toNNReal u - u),x⟫_ℝ)
      atTop (𝓝 ⟪v,x⟫_ℝ) := (huv.comp dl).inner tendsto_const_nhds
  have r : Tendsto (fun n => ⟪u,(d n)⁻¹ • (Real.exp (-m*(0+d n)) • x -
      Real.exp (-m*0) • x)⟫_ℝ) atTop (𝓝 ⟪u,-(m • x)⟫_ℝ) :=
    tendsto_const_nhds.inner (dx.tendsto_slope_zero_right.comp dl)
  apply tendsto_nhds_unique l
  apply r.congr'
  filter_upwards with n
  simp only [zero_add,mul_zero,Real.exp_zero,one_smul,
    real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right]
  rw [← ContinuousLinearMap.adjoint_inner_right,ad,roots,real_inner_smul_right]

theorem p4Q2PZ37BEN_graph {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [InnerProductSpace ℂ CX(H)] (model : ModelOS(H))
    (T : E →L[ℝ] E) (J : (ℝ × E) ≃L[ℝ] H)
    (S : ℝ≥0 → (H →L[ℝ] H)) (step : ∀ a x, S 2 (J (a,x)) = J (a,T x))
    (W : ℝ≥0 → (CX(H) →L[ℂ] CX(H))) (lift : LiftOS(S,W))
    (o : W 0 = 1) (add : ∀ s t, W (s+t) = W s * W t)
    (ad : ∀ t, (W t).adjoint = W t) (ct : ∀ x, Continuous (fun t => W t x))
    (P : Submodule ℝ (H × H)) (Q : Submodule ℂ (CX(H) × CX(H)))
    (hp : ∀ x y : H, (x,y) ∈ P ↔ RG(S,x,-y))
    (hq : ∀ x y : CX(H), (x,y) ∈ Q ↔ (x.fst,y.fst) ∈ P ∧ (x.snd,y.snd) ∈ P)
    (m : ℝ) (hm : 0 < m) : PhysEN(H,Q,m) ↔ EigEN(T,m) := by
  have so : S 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    have e := lift 0 EmbedOS(H,x)
    rw [o,ContinuousLinearMap.one_apply] at e
    exact (congrArg (fun z : CX(H) => z.fst) e).symm
  have sa (s t : ℝ≥0) : S (s+t) = S s * S t := by
    apply ContinuousLinearMap.ext
    intro x
    have e := congrArg (fun F : CX(H) →L[ℂ] CX(H) => F EmbedOS(H,x)) (add s t)
    change W (s+t) _ = W s (W t _) at e
    rw [lift,lift,lift] at e
    exact congrArg (fun z : CX(H) => z.fst) e
  have sc (x : H) : Continuous (fun t => S t x) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ H H
    have c := (e.continuous.comp (ct EmbedOS(H,x))).fst
    simp only [Function.comp_def,lift] at c
    exact c
  have sd (t : ℝ≥0) : (S t).adjoint = S t := by
    symm
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    have h := (ContinuousLinearMap.eq_adjoint_iff _ _).mp (ad t).symm
      EmbedOS(H,x) EmbedOS(H,y)
    simpa [model.2,lift] using congrArg Complex.re h
  have real (x : H) : (x,m • x) ∈ P ↔ S 2 x = RootEN(m) • x := by
    rw [hp]
    exact ⟨p4Q2PZ37BEN_orbit S so sa sc m x,p4Q2PZ37BEN_roots S so sa sc sd m x⟩
  have parts (z : CX(H)) : (z,(m:ℂ) • z) ∈ Q ↔
      S 2 z.fst = RootEN(m) • z.fst ∧ S 2 z.snd = RootEN(m) • z.snd := by
    rw [hq,model.1,← real,← real]
    simp
  constructor
  · rintro ⟨z,nz,hz⟩
    obtain ⟨l,r⟩ := (parts z).1 hz
    have ex : ∃ x : H, x ≠ 0 ∧ S 2 x = RootEN(m) • x := by
      by_cases h : z.fst = 0
      · refine ⟨z.snd,fun k => nz ?_,r⟩
        apply (WithLp.equiv 2 (H × H)).injective
        exact Prod.ext h k
      · exact ⟨_,h,l⟩
    obtain ⟨x,nx,hx⟩ := ex
    obtain ⟨⟨a,y⟩,rfl⟩ := J.surjective x
    rw [step,← map_smul] at hx
    have e := J.injective hx
    have ea : a = RootEN(m) * a := congrArg Prod.fst e
    have az : a = 0 := by
      have lt : RootEN(m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact (mul_eq_zero.mp (show (1-RootEN(m))*a = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr lt.ne')
    exact ⟨y,fun hy => nx (by rw [hy,az]; exact J.map_zero),congrArg Prod.snd e⟩
  · rintro ⟨x,nx,hx⟩
    refine ⟨EmbedOS(H,J (0,x)),?_,(parts _).2 ?_⟩
    · intro e
      have z : J (0,x) = 0 := congrArg (fun z : CX(H) => z.fst) e
      exact nx (congrArg Prod.snd (J.injective (z.trans J.map_zero.symm)))
    · change S 2 (J (0,x)) = _ • J (0,x) ∧ S 2 (0:H) = RootEN(m) • (0:H)
      rw [step,hx,← map_smul,map_zero,smul_zero]
      simp

theorem p4Q2PZ37BEN_detect {E H Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [InnerProductSpace ℂ CX(H)]
    (model : ModelOS(H)) (J : (ℝ × E) ≃L[ℝ] H) (v : H) (vac : J (1,0) = v)
    (g : Y → CX(H)) (real : ∀ u, (g u).snd = 0)
    (det : ∀ F : CX(H) →L[ℂ] CX(H), F EmbedOS(H,v) = 0 → (F ≠ 0 ↔ SeesEI(F,g)))
    (B : E →L[ℝ] E) : B ≠ 0 ↔ ∃ u, B (J.symm (g u).fst).2 ≠ 0 := by
  constructor
  · intro nb
    let D : H →L[ℝ] H := {
      toFun := fun z => J (0,B (J.symm z).2)
      map_add' := by
        intro x y
        rw [map_add,Prod.snd_add,map_add,← J.map_add]
        exact congrArg J (Prod.ext (by simp) rfl)
      map_smul' := by
        intro a x
        change J (0,B (J.symm (a • x)).2) = a • J (0,B (J.symm x).2)
        rw [J.symm.map_smul,← J.map_smul]
        exact congrArg J (Prod.ext (by simp) (B.map_smul a _))
      cont := by fun_prop }
    have eq (a : ℝ) (x : E) : D (J (a,x)) = J (0,B x) := by
      change J (0,B (J.symm (J (a,x))).2) = _
      rw [J.symm_apply_apply]
    obtain ⟨F,lf,fv,fn⟩ := p4Q2PZ37BEJ_lift model J v vac D B eq nb
    obtain ⟨u,hu,_⟩ := (det F fv).mp fn
    refine ⟨u,fun e => hu ?_⟩
    rw [lf,real,map_zero]
    have z : D (g u).fst = 0 := by
      change J (0,B (J.symm (g u).fst).2) = 0
      rw [e]
      exact J.map_zero
    rw [z]
    rfl
  · rintro ⟨u,h⟩ e
    exact h (by rw [e]; rfl)
set_option quotPrecheck false
local notation "FamilyEN(" T "," Φ "," x "," Y "," Q "," M "," C ")" =>
  (∃ ν : Y → Measure UnitSeg,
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
local notation "EvolveEN(" H "," P "," v "," S "," A "," μ "," j "," D "," K "," B "," T "," I "," Φ ")" =>
  (∃ Q : Submodule ℂ (CX(H) × CX(H)), (∃ J : (ℝ × (B^2).kerᗮ) ≃L[ℝ] H,
    (∀ x, (J x).val = I x) ∧ (∀ a x, S 2 (J (a,x)) = J (a,T x)) ∧
    FamilyEN(T,Φ,(fun u : {b : D // FixedEF(b.val)} => (J.symm (ProbeEI(μ,H,D,j,v) u).fst).2),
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

set_option quotPrecheck true
theorem p4Q2PZ37BEN_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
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
        RestoreEG(LinearMap.range I,D,j,A) ∧ ExciteEH(μ,LinearMap.range I,K,D,j,j a) ∧ ModelOS(LinearMap.range I) ∧ v.val = j a ∧ (∀ x y, (x,y) ∈ P ↔ RG(S,x,-y)) ∧
        (∀ x, (S 2 x).val = (A^2) x.val) ∧
        (∀ t : ℝ, InvOS(LinearMap.range I,P,t) ↔ Resol(V,L,(B^2).kerᗮ,t)) ∧
        EvolveEN(LinearMap.range I,P,v,S,A,μ,j,D,K,B,T,I,Φ) := by
  refine Exists.elim (p4Q2PZ37BEM_joint beta hn hb) (fun μ tail1 => ⟨μ,?_⟩)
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
  refine Exists.elim tail14 (fun f whole => ⟨f,?_⟩)
  have red := whole.1
  have tail15 := whole.2.2
  refine ⟨red,whole.2.1,tail15.1,tail15.2.1,tail15.2.2.1,?_⟩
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

  have restore := tail61.2.1
  have excite := tail61.2.2.1
  have model := tail61.2.2.2.1
  have vac := tail61.2.2.2.2.1
  have last := tail61.2.2.2.2.2
  refine ⟨tail61.1,restore,excite,model,vac,last.1,last.2.1,last.2.2.1,?_⟩
  refine Exists.elim last.2.2.2 (fun Q hq => ⟨Q,?_,hq.2⟩)
  obtain ⟨J,hj,step,ν,bem,bel,meas,hit,cl⟩ := hq.1
  refine ⟨J,hj,step,ν,?_,bem,bel,meas,hit,cl⟩
  let Y := {b : D // FixedEF(b.val)}
  let g := ProbeEI(μ,LinearMap.range I,D,j,v)
  let X₀ := fun u : Y => (J.symm (g u).fst).2
  let C := fun u : Y => CurveED(μ,D) u.val
  have vj : J (1,0) = v := by
    apply Subtype.ext
    rw [hj,tail55.1,vac]
    simp
  have real (u : Y) : (g u).snd = 0 := by
    have unit : ⟪v,v⟫_ℝ = 1 := by
      change ⟪v.val,v.val⟫_ℝ = 1
      rw [vac]
      exact tail22.1
    have coeff : ⟪v,(LinearMap.range I).orthogonalProjection (j u.val)⟫_ℝ = AvgX(μ,u.val.val) := by
      change ⟪v.val,(LinearMap.range I).starProjection (j u.val)⟫_ℝ = _
      rw [vac]
      exact excite.1 u.val
    exact congrArg (fun z : CX(LinearMap.range I) => z.snd)
      (p4Q2PZ37BEI_center model v _ _ coeff unit).1
  have ed := hq.2.2.2.2.1
  have edge := hq.2.2.2.2.2.2.1
  have flow := hq.2.2.2.2.2.2.2.2.2.2.2.1
  have split := hq.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨W,_,_,_,lift,o,add,ad,_,_,ct,_⟩ := flow
  have main (m : ℝ) (hm : 0 < m) : ∃ _ck : CompleteSpace KerEN(T,m),
      (∀ u : Y, AtomEM(PushEK((ν u)),m) = ‖(KerEN(T,m)).starProjection (X₀ u)‖^2 ∧
        (0 < PushEK((ν u)) {m} ↔ (KerEN(T,m)).starProjection (X₀ u) ≠ 0)) ∧
      (PhysEN(LinearMap.range I,Q,m) ↔ EigEN(T,m)) ∧
      (PhysEN(LinearMap.range I,Q,m) ↔ ∃ u : Y, 0 < C u 1 ∧ 0 < PushEK((ν u)) {m}) := by
    have closed : IsClosed (KerEN(T,m) : Set (B^2).kerᗮ) :=
      isClosed_eq (T - RootEN(m) • 1).continuous continuous_const
    letI := closed.completeSpace_coe
    let R := (KerEN(T,m)).starProjection
    have val (u : Y) : AtomEM(PushEK((ν u)),m) = ‖R (X₀ u)‖^2 ∧
        (0 < PushEK((ν u)) {m} ↔ R (X₀ u) ≠ 0) := by
      letI := (meas u).1
      letI := (meas u).2.2.2.1
      have hs : RootEN(m) ∈ UnitSeg :=
        ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
      have eq : AtomEM(PushEK((ν u)),m) = ‖R (X₀ u)‖^2 :=
        (p4Q2PZ37BEN_push (ν u) m).trans
          (p4Q2PZ37BEN_atom T tail35.1 Φ tail51.1 (X₀ u) (ν u) (meas u).2.1 _ hs).symm
      refine ⟨eq,?_,?_⟩
      · intro pos z
        have h : 0 < AtomEM(PushEK((ν u)),m) :=
          ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
        rw [eq,z,norm_zero] at h
        norm_num at h
      · intro nz
        by_contra! h
        have z := nonpos_iff_eq_zero.mp h
        rw [Measure.real,z,ENNReal.toReal_zero] at eq
        exact (pow_pos (norm_pos_iff.mpr nz) 2).ne eq
    have eig := p4Q2PZ37BEN_graph model T J S step W lift o add ad ct P Q last.1 split m hm
    refine ⟨inferInstance,val,eig,eig.trans ?_⟩
    constructor
    · rintro ⟨z,nz,ez⟩
      have rz : R z = z := Submodule.starProjection_eq_self_iff.mpr
        (show z ∈ KerEN(T,m) from sub_eq_zero.mpr ez)
      have nr : R ≠ 0 := fun e => nz (rz.symm.trans (by rw [e]; rfl))
      obtain ⟨u,nu⟩ := (p4Q2PZ37BEN_detect model J v vj g real hq.2.2.2.1.1 R).mp nr
      refine ⟨u,?_,(val u).2.mpr nu⟩
      have obs := ed.1 u.val
      apply lt_of_le_of_ne obs.1
      intro he
      have zero : C u 2 = 0 := (obs.2.1.mp he.symm) 1
      have e : ⟪X₀ u,(T^2) (X₀ u)⟫_ℝ = 0 :=
        ((bel.1 u).1 2 (by decide)).1.symm.trans zero
      rw [(p4Q2PZ37BDH_square T tail35.1).2.2] at e
      have tx : T (X₀ u) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp e)
      have xx := tail38.1 (tx.trans T.map_zero.symm)
      exact nu ((congrArg R xx).trans R.map_zero)
    · rintro ⟨u,_,pos⟩
      refine ⟨R (X₀ u),(val u).2.mp pos,?_⟩
      have k := (KerEN(T,m)).starProjection_apply_mem (X₀ u)
      exact sub_eq_zero.mp k
  refine ⟨main,?_⟩
  have gp : 0 < MassY(‖T‖) := lt_of_lt_of_le (by norm_num) edge.2.2.1
  obtain ⟨_,_,_,eq⟩ := main _ gp
  simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat] at eq
  constructor
  · intro ev
    obtain ⟨u,pos,atom⟩ := eq.mp ev
    obtain ⟨_,_,_,_,gap,_⟩ := bem u pos
    exact ⟨u,pos,gap.2.1.mpr atom⟩
  · rintro ⟨u,pos,amp⟩
    obtain ⟨_,_,_,_,gap,_⟩ := bem u pos
    exact eq.mpr ⟨u,pos,gap.2.1.mp amp⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEN_powers
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEN_atom
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEN_push
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEN_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEN_roots
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEN_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEN_detect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BEN_joint
