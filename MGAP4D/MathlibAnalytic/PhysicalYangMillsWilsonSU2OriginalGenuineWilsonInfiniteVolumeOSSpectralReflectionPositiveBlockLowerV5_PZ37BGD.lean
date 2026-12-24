import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSpectralSpatialMixingTimeSmoothingV5_PZ37BGC
import Mathlib.Analysis.InnerProductSpace.Calculus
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
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000

theorem p4Q2PZ37BGD_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω)
    {ι : Type*} (t : Finset ι) (z : ι → ℝ) (p : ι → E)
    (K : ℕ → ι → ι → ℝ)
    (raw : ∀ j i l, K j i l = ⟪p i,((U^2)^j) (p l)⟫_ℝ - ⟪Ω,p i⟫_ℝ * ⟪Ω,p l⟫_ℝ) (q : ℕ) :
    0 ≤ ∑ i ∈ t, ∑ l ∈ t, z i * (z l * K q i l) := by
  rw [← (p4Q2PZ37BGB_average U ad Ω unit fix t z p K raw).2 q]
  exact sq_nonneg _

theorem p4Q2PZ37BGD_mixed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω)
    {ι : Type*} (t s : Finset ι) (z w : ι → ℝ) (p : ι → E)
    (K : ℕ → ι → ι → ℝ)
    (raw : ∀ j i l, K j i l = ⟪p i,((U^2)^j) (p l)⟫_ℝ - ⟪Ω,p i⟫_ℝ * ⟪Ω,p l⟫_ℝ) (j : ℕ) :
    ⟪∑ i ∈ t, z i • (p i - ⟪Ω,p i⟫_ℝ • Ω),((U^2)^j) (∑ i ∈ s, w i • (p i - ⟪Ω,p i⟫_ℝ • Ω))⟫_ℝ =
      ∑ i ∈ t, ∑ l ∈ s, z i * (w l * K j i l) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,map_sum,inner_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul,real_inner_smul_right,p4Q2PZ37BGB_kernel U ad Ω unit fix,raw]

theorem p4Q2PZ37BGD_rows
    (t s : Finset (Fin 3 → ℤ)) (z w : (Fin 3 → ℤ) → ℝ)
    (K : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (g : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (a A m ε η : ℝ) (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (he : 0 ≤ ε)
    (hz : ∀ i ∈ t, 0 ≤ z i)
    (env : ∀ i ∈ t, ∀ l ∈ s, g i l - w l * K 0 i l ≤
      ε * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (margin : η ≤ ∑ i ∈ t, z i * ((∑ l ∈ s, g i l) - ε * (A + 2/m)^3)) :
    η ≤ ∑ i ∈ t, ∑ l ∈ s, z i * (w l * K 0 i l) := by
  refine margin.trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hz i hi)
  have h := p4Q2PZ37BGC_row s a A m ha haA hm i (fun l => g i l - w l * K 0 i l) ε he (env i hi)
  rw [Finset.sum_sub_distrib] at h
  linarith only [h]

theorem p4Q2PZ37BGD_near {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (Ω : E) (unit : ⟪Ω,Ω⟫_ℝ = 1) (fix : U Ω = Ω)
    (p : (Fin 3 → ℤ) → E)
    (t s : Finset (Fin 3 → ℤ)) (z w : (Fin 3 → ℤ) → ℝ)
    (K : ℕ → (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (g : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ)
    (a A m ε η : ℝ) (ha : 0 < a) (haA : a ≤ A) (hm : 0 < m) (he : 0 ≤ ε)
    (hz : ∀ i ∈ t, 0 ≤ z i)
    (env : ∀ i ∈ t, ∀ l ∈ s, g i l - w l * K 0 i l ≤
      ε * (a^3 * Real.exp (-(m*a) * (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))))
    (margin : η ≤ ∑ i ∈ t, z i * ((∑ l ∈ s, g i l) - ε * (A + 2/m)^3))
    (raw : ∀ j i l, K j i l = ⟪p i,((U^2)^j) (p l)⟫_ℝ - ⟪Ω,p i⟫_ℝ * ⟪Ω,p l⟫_ℝ) :
    η ≤ ⟪∑ i ∈ t, z i • (p i - ⟪Ω,p i⟫_ℝ • Ω),∑ i ∈ s, w i • (p i - ⟪Ω,p i⟫_ℝ • Ω)⟫_ℝ := by
  have h := p4Q2PZ37BGD_rows t s z w K g a A m ε η ha haA hm he hz env margin
  rw [← p4Q2PZ37BGD_mixed U ad Ω unit fix t s z w p K raw 0,pow_zero,
    ContinuousLinearMap.one_apply] at h
  exact h

theorem p4Q2PZ37BGD_cs {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x v : E) : ⟪x,v⟫_ℝ ^ 2 ≤ ‖x‖^2 * ‖v‖^2 := by
  have h := norm_inner_le_norm (𝕜 := ℝ) x v
  rw [Real.norm_eq_abs] at h
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem p4Q2PZ37BGD_decay {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (x : E) (C : ℕ → ℝ) (curve : ∀ j, C j = ‖(U^j) x‖^2)
    (q : ℕ) : C 0 - C q ≤ (q : ℝ) * (C 0 - C 1) := by
  have convex (n : ℕ) : C (n+1) - C (n+2) ≤ C n - C (n+1) := by
    have h := p4Q2PZ37BGB_moments U ad x C curve n
    have pos : 0 ≤ C n := by rw [curve]; exact sq_nonneg _
    have pos' : 0 ≤ C (n+2) := by rw [curve]; exact sq_nonneg _
    by_contra! bad
    have hp : 0 < 2*C (n+1) - (C n+C (n+2)) := by linarith
    have hq : 0 < 2*C (n+1) + (C n+C (n+2)) := by linarith
    nlinarith only [h,sq_nonneg (C n - C (n+2)),mul_pos hp hq]
  have step (n : ℕ) : C n - C (n+1) ≤ C 0 - C 1 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (convex n).trans ih
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ]
    linarith only [ih,step q]

theorem p4Q2PZ37BGD_defect {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (hn : ‖U‖ ≤ 1) (x : E) (q : ℕ) (a D : ℝ)
    (loss : ‖x‖^2 - ‖U x‖^2 ≤ a*D) :
    ‖x - (U^(q+q)) x‖^2 ≤ 2*(q : ℝ)*(a*D) := by
  let C := fun j : ℕ => ‖(U^j) x‖^2
  have dec := (p4Q2PZ37BGC_time U ad hn x C (fun _ => rfl)).1
  have sym (y z : E) : ⟪U y,z⟫_ℝ = ⟪y,U z⟫_ℝ := by
    have e := ContinuousLinearMap.adjoint_inner_left U z y
    rwa [ad] at e
  have h0 : C 0 = ‖x‖^2 := by simp [C]
  have h1 : C 1 = ‖U x‖^2 := by simp [C]
  have d := p4Q2PZ37BGD_decay U ad x C (fun _ => rfl) q
  have e : C q = ⟪x,(U^(q+q)) x⟫_ℝ := p4Q2PZ37BDG_even U sym x q
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← real_inner_comm ((U^(q+q)) x) x]
  have up : ‖(U^(q+q)) x‖^2 ≤ C 0 := dec (Nat.zero_le _)
  rw [h0,h1] at d
  linarith only [d,e,up,h0,mul_le_mul_of_nonneg_left loss (Nat.cast_nonneg q : (0:ℝ) ≤ q)]

theorem p4Q2PZ37BGD_transfer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (hn : ‖U‖ ≤ 1) (x v : E) (q : ℕ) (a D B η ρ : ℝ)
    (near : η ≤ ⟪x,v⟫_ℝ) (hi : ‖v‖^2 ≤ B)
    (loss : ‖x‖^2 - ‖U x‖^2 ≤ a*D)
    (hr : 0 ≤ ρ) (budget : 2*(q : ℝ)*(a*D)*B ≤ ρ^2) :
    η - ρ ≤ ⟪x,(U^(q+q)) v⟫_ℝ := by
  have d := p4Q2PZ37BGD_defect U ad hn x q a D loss
  have h := (p4Q2PZ37BGD_cs (x - (U^(q+q)) x) v).trans
    ((mul_le_mul d hi (sq_nonneg _) ((sq_nonneg _).trans d)).trans budget)
  have move (n : ℕ) (y : E) : ⟪(U^n) x,y⟫_ℝ = ⟪x,(U^n) y⟫_ℝ := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      have e := ContinuousLinearMap.adjoint_inner_left U y ((U^n) x)
      rw [ad] at e
      calc
        _ = ⟪U ((U^n) x),y⟫_ℝ := by rw [pow_succ',ContinuousLinearMap.mul_apply]
        _ = ⟪x,(U^n) (U y)⟫_ℝ := e.trans (ih (U y))
        _ = _ := by rw [pow_succ,ContinuousLinearMap.mul_apply]
  rw [inner_sub_left,move] at h
  have bound := (sq_le_sq₀ (abs_nonneg (⟪x,v⟫_ℝ - ⟪x,(U^(q+q)) v⟫_ℝ)) hr).mp
    (by rw [sq_abs]; exact h)
  linarith only [near,(le_abs_self _).trans bound]

theorem p4Q2PZ37BGD_lower {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (hn : ‖U‖ ≤ 1) (x v : E) (q : ℕ) (a D B η ρ : ℝ)
    (near : η ≤ ⟪x,v⟫_ℝ) (hi : ‖v‖^2 ≤ B)
    (loss : ‖x‖^2 - ‖U x‖^2 ≤ a*D)
    (hr : 0 ≤ ρ) (budget : 2*(q : ℝ)*(a*D)*B ≤ ρ^2)
    (gap : ρ < η) (M : ℝ) (hM : 0 < M) (test : ‖x‖^2 ≤ M) :
    0 < (η-ρ)^2/M ∧ (η-ρ)^2/M ≤ ‖(U^q) v‖^2 := by
  have t := p4Q2PZ37BGD_transfer U ad hn x v q a D B η ρ near hi loss hr budget
  have pos := sub_pos.mpr gap
  refine ⟨div_pos (pow_pos pos 2) hM,?_⟩
  rw [div_le_iff₀ hM,mul_comm]
  have dec := (p4Q2PZ37BGC_time U ad hn v (fun n => ‖(U^n) v‖^2) (fun _ => rfl)).1
  exact (pow_le_pow_left₀ pos.le t 2).trans ((p4Q2PZ37BGD_cs x ((U^(q+q)) v)).trans
    (mul_le_mul test (dec (Nat.le_add_right q q)) (sq_nonneg _) hM.le))

theorem p4Q2PZ37BGD_survive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E →L[ℝ] E) (ad : U.adjoint = U)
    (hn : ‖U‖ ≤ 1) (x v : E) (q : ℕ) (a D B η ρ : ℝ)
    (near : η ≤ ⟪x,v⟫_ℝ) (hi : ‖v‖^2 ≤ B)
    (loss : ‖x‖^2 - ‖U x‖^2 ≤ a*D)
    (hr : 0 ≤ ρ) (budget : 2*(q : ℝ)*(a*D)*B ≤ ρ^2)
    (gap : ρ < η) (M : ℝ) (hM : 0 < M) (test : ‖x‖^2 ≤ M)
    (δ L : ℝ) (ha : 0 < a) (hd : 0 < δ) (depth : δ ≤ a*((q : ℝ)+1))
    (hL : 0 ≤ L) (small : 2*a*L ≤ 1) (rate : B/δ ≤ L*((η-ρ)^2/M)) :
    let b := (η-ρ)^2/M
    let C := fun j : ℕ => ‖(U^j) v‖^2
    0 < b ∧ b ≤ C q ∧ C q ≤ B ∧ 0 ≤ C q - C (q+1) ∧ C q - C (q+1) ≤ a*(B/δ) ∧
      ∀ k : ℕ, Real.exp (-L*(2*a*k))*b ≤ C (q+k) := by
  let C := fun j : ℕ => ‖(U^j) v‖^2
  obtain ⟨hb,lo⟩ := p4Q2PZ37BGD_lower U ad hn x v q a D B η ρ near hi loss hr budget gap M hM test
  obtain ⟨up,pos,err⟩ := p4Q2PZ37BGC_loss U ad hn v C (fun _ => rfl) q a δ B ha hd depth (by simpa [C] using hi)
  have curve (k : ℕ) : C (q+k) = ‖(U^k) ((U^q) v)‖^2 := by
    unfold C
    rw [Nat.add_comm q k,pow_add,ContinuousLinearMap.mul_apply]
  refine ⟨hb,lo,up,pos,err,p4Q2PZ37BGB_propagate U ad ((U^q) v) (fun k => C (q+k)) curve
    a L _ hb ha hL small lo ?_⟩
  exact err.trans ((mul_le_mul_of_nonneg_left rate ha.le).trans_eq (mul_assoc a L _).symm)


section
set_option maxRecDepth 6000
local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Site" => IntegerHypercubicVertex
local notation "Obs" => C(Cfg, ℝ)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
set_option quotPrecheck false
local notation "ShiftE" => (fun (a : Site) (e : IE) =>
  ((Prod.fst e + a, Prod.snd e) : IE))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
local notation "Axis" => (fun (i : Fin 4) (n : ℕ) =>
  (fun j : Fin 4 => if j = i then (n : ℤ) else 0 : Site))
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
local notation "Theta" => (Field IdAxes TimeBit)
local notation "PathOS(" μ "," f "," g "," n ")" =>
  (∫ U, f (Theta U) * g (Tr (-Axis 0 n) U) ∂μ)
local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "WilsonX" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))
local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopY" => WilsonX (Face SqFace)
local notation "Spatial" => (Field (Equiv.swap (0 : Fin 4) 2) (fun _ => false))
set_option quotPrecheck true

theorem p4Q2PZ37BGD_wilson {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H)
    (a : D) (one : a.val = 1)
    (mat : ∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ = PathOS(μ,f.val,g.val,n))
    (ad : A.adjoint = A) (unit : ⟪j a,j a⟫_ℝ = 1) (fix : A (j a) = j a)
    (p : Site → D) (shape : ∀ i U, (p i).val U = LoopY (Spatial (Tr i U)))
    (t : Finset Site) (z : Site → ℝ) (k : ℕ) :
    0 ≤ ∑ i ∈ t, ∑ l ∈ t, z i * (z l * (
      (∫ U, LoopY (Spatial (Tr i (Theta U))) * LoopY (Spatial (Tr l (Tr (-Axis 0 (2*k)) U))) ∂μ) -
      (∫ U, LoopY (Spatial (Tr i U)) ∂μ) * (∫ U, LoopY (Spatial (Tr l U)) ∂μ))) := by
  let K := fun (n : ℕ) (i l : Site) =>
    ⟪j (p i),((A^2)^n) (j (p l))⟫_ℝ - ⟪j a,j (p i)⟫_ℝ * ⟪j a,j (p l)⟫_ℝ
  refine (p4Q2PZ37BGD_gram A ad (j a) unit fix t z (fun i => j (p i)) K
    (fun _ _ _ => rfl) k).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  unfold K
  rw [p4Q2PZ37BGB_wilson μ D j A a one mat i l p (fun u _ => shape u) k]

end
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_gram
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_mixed
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_rows
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_near
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_cs
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_decay
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_defect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_lower
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_survive
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BGD_wilson
