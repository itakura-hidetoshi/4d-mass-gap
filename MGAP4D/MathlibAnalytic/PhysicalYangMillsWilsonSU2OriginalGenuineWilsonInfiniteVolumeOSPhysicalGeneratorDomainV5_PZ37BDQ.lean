import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPhysicalHilbertSemigroupV5_PZ37BDP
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
      HamiltonOS(LinearMap.range I,J,S,V,L))
set_option quotPrecheck true


theorem p4Q2PZ37BDQ_scalar (x : UnitSeg) (g : ℝ) (hg : g = ResFn x.val)
    (h : ℝ) (hh : 0 ≤ h) :
    (∫ s in (0:ℝ)..h, x.val ^ ((s.toNNReal:ℝ)/2) * x.val * (g-1)) =
      (x.val ^ ((h.toNNReal:ℝ)/2) - 1) * x.val * g := by
  rcases p4Q2PZ37BDN_scalar x.val x.property with ⟨_,_,rel⟩ | hz
  · have pos : 0 < x.val := by
      apply lt_of_le_of_ne x.property.1
      intro eq
      rw [← eq] at rel
      norm_num at rel
    rw [← hg] at rel
    let F := fun s : ℝ => Real.exp (Real.log x.val * (s/2)) * x.val * g
    let D := fun s : ℝ => Real.exp (Real.log x.val * (s/2)) * x.val * (g-1)
    have diff (s : ℝ) : HasDerivAt F (D s) s := by
      have a := ((((hasDerivAt_id' s).div_const 2).const_mul (Real.log x.val)).exp.mul_const x.val).mul_const g
      unfold F D
      convert a using 1
      linear_combination (Real.exp (Real.log x.val * (s/2)) * x.val / 2) * rel
    have ct : Continuous D := by unfold D; fun_prop
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => diff s)
      (ct.intervalIntegrable 0 h)
    have eq : (∫ s in (0:ℝ)..h, x.val ^ ((s.toNNReal:ℝ)/2) * x.val * (g-1)) =
        ∫ s in (0:ℝ)..h, D s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le hh] at hs
      change x.val ^ ((s.toNNReal:ℝ)/2) * x.val * (g-1) = D s
      rw [Real.coe_toNNReal _ hs.1,Real.rpow_def_of_pos pos]
    rw [eq,ft,Real.coe_toNNReal _ hh,Real.rpow_def_of_pos pos]
    simp only [F,zero_div,mul_zero,Real.exp_zero]
    ring
  · simp [hz]

theorem p4Q2PZ37BDQ_integral (f : ℝ≥0 → C(UnitSeg,ℝ))
    (hf : ∀ t x, f t x = x.val ^ ((t:ℝ)/2)) (g : C(UnitSeg,ℝ))
    (hg : ∀ x, g x = ResFn x.val) :
    Continuous (fun s : ℝ => f s.toNNReal * IdSeg * (g-1)) ∧
    ∀ h : ℝ, 0 ≤ h → (∫ s in (0:ℝ)..h, f s.toNNReal * IdSeg * (g-1)) =
      (f h.toNNReal - 1) * IdSeg * g := by
  obtain ⟨f₀,h₀,_,_,_,_,c⟩ := p4Q2PZ37BDP_scalar
  have eq : f = f₀ := by funext t; ext x; rw [hf,h₀]
  subst f₀
  have ct : Continuous (fun s : ℝ => f s.toNNReal * IdSeg * (g-1)) :=
    (c.comp continuous_real_toNNReal).mul continuous_const
  refine ⟨ct,?_⟩
  intro h hh
  ext x
  let ev : C(UnitSeg,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  change ev (∫ s in (0:ℝ)..h, f s.toNNReal * IdSeg * (g-1)) = _
  rw [← ev.intervalIntegral_comp_comm (ct.intervalIntegrable 0 h)]
  change (∫ s in (0:ℝ)..h, f s.toNNReal x * x.val * (g x-1)) =
    (f h.toNNReal x - 1) * x.val * g x
  simp only [hf]
  exact p4Q2PZ37BDQ_scalar x (g x) (hg x) h hh

theorem p4Q2PZ37BDQ_calculus {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (sa : T.adjoint = T)
    (step : ∀ x, ‖T x‖^2 + ‖x-T x‖^2 ≤ ‖x‖^2)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E))
    (poly : ∀ p : ℝ[X], Φ (p.toContinuousMapOn UnitSeg) = aeval T p) :
    Φ 1 = 1 ∧ Φ IdSeg = T ∧ (∀ a b, Φ (a*b) = Φ a * Φ b) ∧
    ∀ a, (Φ a).adjoint = Φ a := by
  obtain ⟨Ψ,_,hp,o,i,m,a⟩ := p4Q2PZ37BDM_calculus T sa step
  rw [p4Q2PZ37BDN_canonical T Φ Ψ poly hp]
  exact ⟨o,i,m,a⟩

theorem p4Q2PZ37BDQ_orbit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] E) (inj : Function.Injective T)
    (Φ : C(UnitSeg,ℝ) →L[ℝ] (E →L[ℝ] E)) (o : Φ 1 = 1)
    (i : Φ IdSeg = T) (m : ∀ a b, Φ (a*b) = Φ a * Φ b)
    (g : C(UnitSeg,ℝ)) (hg : ∀ x, g x = ResFn x.val)
    (U : ℝ≥0 → (E →L[ℝ] E)) (ct : ∀ x, Continuous (fun t => U t x))
    (f : ℝ≥0 → C(UnitSeg,ℝ)) (hf : ∀ t x, f t x = x.val ^ ((t:ℝ)/2))
    (hu : ∀ t, U t = Φ (f t)) (z : E) (h : ℝ) (hh : 0 ≤ h) :
    Av(U,Φ g z - z,h) = U h.toNNReal (Φ g z) - Φ g z := by
  obtain ⟨ck,eq⟩ := p4Q2PZ37BDQ_integral f hf g hg
  let B : C(UnitSeg,ℝ) →L[ℝ] E := (ContinuousLinearMap.apply ℝ E z).comp Φ
  have app (a) : B a = Φ a z := rfl
  have factor (a b : C(UnitSeg,ℝ)) : B (a * IdSeg * b) = T (Φ a (Φ b z)) := by
    rw [app,m,mul_comm a IdSeg,m,i,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  have cy : Continuous (fun s : ℝ => U s.toNNReal (Φ g z - z)) :=
    (ct _).comp continuous_real_toNNReal
  apply inj
  rw [← T.intervalIntegral_comp_comm (cy.intervalIntegrable 0 h)]
  have ik : IntervalIntegrable (fun s : ℝ => f s.toNNReal * IdSeg * (g-1)) volume 0 h :=
    ck.intervalIntegrable 0 h
  have key := B.intervalIntegral_comp_comm ik
  rw [eq h hh,factor,map_sub,o,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply] at key
  rw [hu,← key]
  apply intervalIntegral.integral_congr
  intro s _
  change T (U s.toNNReal (Φ g z - z)) = B (f s.toNNReal * IdSeg * (g-1))
  rw [factor,hu,map_sub Φ g 1,o,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply]

theorem p4Q2PZ37BDQ_resolvent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : ℝ≥0 → (E →L[ℝ] E)) (o : U 0 = 1)
    (ct : ∀ x, Continuous (fun t => U t x)) (R : E →L[ℝ] E)
    (eq : ∀ z : E, ∀ h : ℝ, 0 ≤ h → Av(U,R z - z,h) = U h.toNNReal (R z) - R z)
    (z : E) : RG(U,R z,R z - z) := by
  apply (p4Q2PZ37BCI_average U o ct (R z - z)).congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [eq z h (le_of_lt (show 0 < h from hh))]

theorem p4Q2PZ37BDQ_generator {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : ℝ≥0 → (E →L[ℝ] E)) (o : U 0 = 1)
    (m : ∀ s t, U (s+t) = U s * U t) (ct : ∀ x, Continuous (fun t => U t x))
    (ad : ∀ t, (U t).adjoint = U t) (R : E →L[ℝ] E) (sa : R.adjoint = R)
    (res : ∀ z : E, RG(U,R z,R z - z)) (x y : E) :
    RG(U,x,y) ↔ R (x-y) = x := by
  constructor
  · intro h
    apply ext_inner_left ℝ
    intro z
    have a := (p4Q2PZ37BCI_adjoint U o m ct ad x y).mp h _ _ (res z)
    rw [inner_sub_left] at a
    rw [← ContinuousLinearMap.adjoint_inner_left,sa,inner_sub_right]
    linarith
  · intro h
    have a := res (x-y)
    rwa [h,sub_sub_cancel] at a

theorem p4Q2PZ37BDQ_domain {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : ℝ≥0 → (E →L[ℝ] E)) (R : E →L[ℝ] E)
    (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (gr : ∀ x y, (∃ u : V, u.val = x ∧ L u = y) ↔ R (x+y) = x)
    (gen : ∀ x y, RG(U,x,y) ↔ R (x-y) = x) :
    (∀ x y, RG(U,x,y) ↔ ∃ u : V, u.val = x ∧ L u = -y) ∧
    (∀ u : V, RG(U,u.val,-L u)) ∧ {x : E | ∃ y : E, RG(U,x,y)} = (V : Set E) := by
  have eq (x y : E) : RG(U,x,y) ↔ ∃ u : V, u.val = x ∧ L u = -y := by
    rw [gen,gr,sub_eq_add_neg]
  have diff (u : V) : RG(U,u.val,-L u) := (eq _ _).mpr ⟨u,rfl,(neg_neg _).symm⟩
  refine ⟨eq,diff,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨u,rfl,_⟩ := (eq x y).mp hy
    exact u.property
  · intro h
    exact ⟨_,diff ⟨x,h⟩⟩

theorem p4Q2PZ37BDQ_lift {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : (ℝ × E) ≃L[ℝ] H) (U : ℝ≥0 → (E →L[ℝ] E))
    (S : ℝ≥0 → (H →L[ℝ] H)) (act : ∀ t x, S t (J x) = J (x.1,U t x.2))
    (x y : ℝ × E) : RG(S,J x,J y) ↔ y.1 = 0 ∧ RG(U,x.2,y.2) := by
  let d := fun h : ℝ => h⁻¹ • (U h.toNNReal x.2 - x.2)
  have eq (h : ℝ) : h⁻¹ • (S h.toNNReal (J x) - J x) = J (0,d h) := by
    rw [act,← map_sub,← map_smul]
    apply congrArg J
    exact Prod.ext (by simp) rfl
  simp only [eq]
  constructor
  · intro a
    have b : Tendsto (fun h : ℝ => ((0:ℝ),d h)) (𝓝[>] (0:ℝ)) (𝓝 y) := by
      simpa only [Function.comp_def,J.symm_apply_apply] using (J.symm.continuous.tendsto _).comp a
    have fstlim : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 y.1) :=
      (continuous_fst.tendsto y).comp b
    have sndlim : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 y.2) := (continuous_snd.tendsto y).comp b
    exact ⟨tendsto_nhds_unique fstlim tendsto_const_nhds,sndlim⟩
  · rintro ⟨a,b⟩
    have h : Tendsto (fun r : ℝ => ((0:ℝ),d r)) (𝓝[>] (0:ℝ)) (𝓝 y) := by
      have e : ((0:ℝ),y.2) = y := Prod.ext a.symm rfl
      exact e ▸ (show Tendsto (fun r : ℝ => ((0:ℝ),d r)) (𝓝[>] (0:ℝ)) (𝓝 ((0:ℝ),y.2))
        from tendsto_const_nhds.prodMk_nhds b)
    exact (J.continuous.tendsto _).comp h

theorem p4Q2PZ37BDQ_graph {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : (ℝ × E) ≃L[ℝ] H) (U : ℝ≥0 → (E →L[ℝ] E))
    (S : ℝ≥0 → (H →L[ℝ] H)) (act : ∀ t x, S t (J x) = J (x.1,U t x.2))
    (o : S 0 = 1) (m : ∀ s t, S (s+t) = S s * S t)
    (ct : ∀ x, Continuous (fun t => S t x)) (ad : ∀ t, (S t).adjoint = S t)
    (V : Submodule ℝ E) (L : V →ₗ[ℝ] E)
    (gen : ∀ x y, RG(U,x,y) ↔ ∃ u : V, u.val = x ∧ L u = -y) :
    HamiltonOS(H,J,S,V,L) := by
  obtain ⟨W,cl,eq,un,dn,sa⟩ := p4Q2PZ37BCI_graph S o m ct ad
  have h (x y : ℝ × E) : (J x,J y) ∈ W ↔ Full(V,L) x (-y) := by
    rw [eq,p4Q2PZ37BDQ_lift J U S act,gen]
    simp only [Prod.fst_neg,Prod.snd_neg,neg_eq_zero]
  refine ⟨W,cl,eq,un,dn,sa,h,?_⟩
  intro x y
  rw [← eq,← map_neg,h,neg_neg]

theorem p4Q2PZ37BDQ_joint (beta : ℝ) (hn : beta ≠ 0) (hb : |beta| ≤ 1/6912) :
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
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,hvac,fix,mem,act,ad,b,
    pos,hk,strict,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,V,L,hv,dv,hl,ex,gap,
    Φ,gf,poly,hg,graphG,I,form,closedRange,cp,J,jval,jip,vac,normI,U,hf,z,two,law,ua,up,bd,ct,dec,
    S,move,sz,sl,ss,sp,sb,sc,sv,sd,recov⟩ := p4Q2PZ37BDP_joint beta hn hb
  letI : IsProbabilityMeasure μ := hp
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : CompleteSpace K := ck
  letI : Nontrivial K := nt
  letI : Nontrivial (B^2).kerᗮ := ns
  letI : CompleteSpace (LinearMap.range I) := cp
  have step (x : (B^2).kerᗮ) : ‖T x‖^2 + ‖x-T x‖^2 ≤ ‖x‖^2 := by
    change ‖(T x).val‖^2 + ‖x.val-(T x).val‖^2 ≤ ‖x.val‖^2
    rw [atT]
    exact p4Q2PZ37BDH_step B ad (b.trans (Real.exp_le_one_iff.mpr (by norm_num))) x.val
  obtain ⟨o,ti,m,adΦ⟩ := p4Q2PZ37BDQ_calculus T sa step Φ poly
  obtain ⟨F,hF,hU⟩ := hf
  have orbit := p4Q2PZ37BDQ_orbit T inj Φ o ti m gf hg U ct F hF hU
  have res := p4Q2PZ37BDQ_resolvent U z ct (Φ gf) orbit
  have gen := p4Q2PZ37BDQ_generator U z law ct ua (Φ gf) (adΦ gf) res
  obtain ⟨eq,diff,dom⟩ := p4Q2PZ37BDQ_domain U (Φ gf) V L graphG gen
  have full := p4Q2PZ37BDQ_graph J U S move sz sl sc ss V L eq
  exact ⟨μ,hp,D,H,g,i,c,j,A,a,K,ck,nt,B,f,hi,hd,dj,adj,ha,hvac,fix,mem,act,ad,b,
    pos,hk,strict,ns,T,atT,sa,pt,kt,inj,dr,nz,ub,V,L,hv,dv,hl,ex,gap,Φ,gf,poly,hg,
    graphG,I,form,closedRange,cp,J,jval,jip,vac,normI,U,⟨F,hF,hU⟩,z,two,law,ua,up,bd,
    ct,dec,S,move,sz,sl,ss,sp,sb,sc,sv,sd,recov,eq,diff,dom,full⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_scalar
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_integral
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_calculus
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_resolvent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_generator
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_domain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_lift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_graph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDQ_joint
