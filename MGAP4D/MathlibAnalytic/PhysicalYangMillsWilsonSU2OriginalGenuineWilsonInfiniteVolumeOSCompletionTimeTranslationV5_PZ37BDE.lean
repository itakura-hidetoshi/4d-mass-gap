import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSPositiveQuotientV5_PZ37BDD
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
import Mathlib.Tactic

namespace MGAP4D.MathlibAnalytic
open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped Classical BigOperators Topology ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Cfg" => (IE → G)
local notation "Single" => p4Q2PZ37AYY_single
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance bdeProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
    IsProbabilityMeasure (Single beta S A) := p4Q2PZ37AYY_single_probability beta S A
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/- Signed permutations act on the stored positive links by pullback.
A reversed axis changes both the initial point and the group letter. -/
local notation "Site" => IntegerHypercubicVertex
local notation "AP" => PeriodicHypercubicAxisPair
local notation "IP" => IntegerHypercubicPlaquette
local notation "Perm4" => Equiv.Perm (Fin 4)
local notation "Bits" => (Fin 4 → Bool)
local notation "Un" => integerHypercubicUnit
local notation "IR" => integerHypercubicPlaquetteBoundaryEdge
local notation "Inc" => p4Q2PZ37AYE_incident
local notation "IH" => p4Q2PZ37AYE_holonomy
local notation "Energy" => specialUnitaryWilsonPlaquetteEnergy 2
local notation "DH" => p4Q2PZ37AYF_haar
local notation "Patch" => p4Q2PZ37AYF_patch
local notation "Av" => p4Q2PZ37AYF_average
local notation "Wt" => p4Q2PZ37AYF_weight
local notation "Haar" => normalizedCompactHaar G
local notation "Obs" => C(Cfg, ℝ)
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G

local notation "Position" => (fun (σ : Perm4) (b : Bits) (x : Site) =>
  (fun j => ite (b (Equiv.symm σ j) = true) (-x (Equiv.symm σ j)) (x (Equiv.symm σ j)) : Site))
local notation "Offset" => (fun (σ : Perm4) (b : Bits) (i : Fin 4) =>
  ite (b i = true) (-Un (σ i)) (0 : Site))
local notation "Move" => (fun (σ : Perm4) (b : Bits) (e : IE) =>
  ((Position σ b (Prod.fst e) + Offset σ b (Prod.snd e), σ (Prod.snd e)) : IE))
local notation "Field" => (fun (σ : Perm4) (b : Bits) (U : Cfg) (e : IE) =>
  ite (b (Prod.snd e) = true) ((U (Move σ b e))⁻¹) (U (Move σ b e)))
local notation "K" => p4Q2PZ37AYF_conditional
local notation "Local" => p4Q2PZ37AXY_local
local notation "IdAxes" => (Equiv.refl (Fin 4))
local notation "TimeBit" => (fun i : Fin 4 => decide (i = 0))
local notation "FlipE" => (Move IdAxes TimeBit)
local notation "Theta" => (Field IdAxes TimeBit)
local notation "Pos" => (fun e : IE =>
  0 < Prod.fst e 0 ∨ (Prod.fst e 0 = 0 ∧ Prod.snd e = 0))
local notation "Front" => (fun e : IE => 0 ≤ Prod.fst e 0)
local notation "Mirror" => (fun S : Finset IE => Finset.image FlipE S)


local notation "Link" => (IE × Bool)
local notation "Walk" => List Link
local notation "Val" => (fun (U : Cfg) (s : Link) => ite (Prod.snd s = true) (U (Prod.fst s)) ((U (Prod.fst s))⁻¹))
local notation "Hol" => (fun (U : Cfg) (p : Walk) => List.prod (List.map (Val U) p))
local notation "chi" => p4Q2PZ35C_originalOneLinkCharacter
local notation "W" => (fun (p : Walk) (U : Cfg) => chi (Hol U p))
local notation "Supp" => (fun p : Walk => List.toFinset (List.map Prod.fst p))
local notation "Face" => (fun p : IntegerHypercubicPlaquette =>
  ([(IR p 0,true),(IR p 1,true),(IR p 2,false),(IR p 3,false)] : Walk))
local notation "SqFace" => ((0, ⟨(0,1), by decide⟩) : IntegerHypercubicPlaquette)
local notation "LoopF" => W (Face SqFace)
local notation "Cent(" μ ")" => (fun U : Cfg => LoopF U - (∫ X, LoopF X ∂μ))

local notation "Spatial" => (Field (Equiv.swap (0 : Fin 4) 2) (fun _ => false))
local notation "OS" => (fun (μ : Measure Cfg) (f g : Obs) =>
  ∫ U, f (Theta U) * g U ∂μ)

local notation "ShiftE" => (fun (a : Site) (e : IE) =>
  ((Prod.fst e + a, Prod.snd e) : IE))
local notation "Tr" => (fun (a : Site) (U : Cfg) (e : IE) => U (ShiftE (-a) e))
local notation "Up" => (Tr (-(Un 0)))

theorem p4Q2PZ37BDE_time :
    Continuous Up ∧ ∀ U : Cfg, Up (Theta (Up U)) = Theta U := by
  refine ⟨(p4Q2PZ37BCX_shift (-(Un 0))).1,?_⟩
  intro U
  funext e
  let s := ShiftE (-(-(Un 0)))
  have he : s (FlipE (s e)) = FlipE e := by
    refine Prod.ext ?_ rfl
    funext j
    by_cases hj : j = 0 <;> by_cases hi : e.2 = 0 <;>
      simp [s,hj,hi,integerHypercubicUnit]
    omega
  change (if TimeBit e.2 = true then (U (s (FlipE (s e))))⁻¹ else U (s (FlipE (s e)))) = _
  rw [he]

theorem p4Q2PZ37BDE_move (D : Submodule ℝ Obs)
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f) :
    ∃ S : D →ₗ[ℝ] D, ∀ x : D, ∀ U, (S x).val U = x.val (Up U) := by
  let A (x : D) : Obs := ContinuousMap.mk (fun U => x.val (Up U))
    (x.val.continuous.comp p4Q2PZ37BDE_time.1)
  have mem (x : D) : A x ∈ D := by
    obtain ⟨E,hE,hl⟩ := (hd x.val).mp x.property
    let s := ShiftE (-(-(Un 0)))
    refine (hd _).mpr ⟨E.image s,?_,?_⟩
    · intro e he
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he
      have h : 0 ≤ u.1 0 := hE u hu
      change 0 ≤ (s u).1 0
      simp [s,integerHypercubicUnit]
      omega
    · intro U V h
      refine hl (Up U) (Up V) ?_
      intro e he
      exact h _ (Finset.mem_image_of_mem s he)
  exact ⟨{ toFun := fun x => ⟨A x,mem x⟩
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl },fun _ _ => rfl⟩

theorem p4Q2PZ37BDE_symmetric (μ : Measure Cfg) (hm : MeasurePreserving Up μ μ)
    (D : Submodule ℝ Obs) (B : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    (eq : ∀ x y : D, B x y = OS μ x.val y.val)
    (S : D →ₗ[ℝ] D) (hs : ∀ x : D, ∀ U, (S x).val U = x.val (Up U)) :
    ∀ x y, B (S x) y = B x (S y) := by
  intro x y
  rw [eq,eq]
  have hc : Continuous (fun U => (S x).val (Theta U) * y.val U) :=
    ((S x).val.continuous.comp p4Q2PZ37BDC_reflect.2.2).mul y.val.continuous
  have h := integral_map_of_stronglyMeasurable (μ := μ) hm.measurable hc.stronglyMeasurable
  rw [hm.map_eq] at h
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards [] with U
  change (S x).val (Theta (Up U)) * y.val (Up U) = x.val (Theta U) * (S y).val U
  rw [hs,hs,p4Q2PZ37BDE_time.2 U]

/- Bounded orbits and symmetry imply contraction by doubling the shift.
The midpoint bound needs only positivity of the squared difference. -/
theorem p4Q2PZ37BDE_contract (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (D : Submodule ℝ Obs) (B : D →ₗ[ℝ] D →ₗ[ℝ] ℝ)
    (eq : ∀ x y : D, B x y = OS μ x.val y.val)
    (sym : ∀ x y, B x y = B y x) (pos : ∀ x, 0 ≤ B x x)
    (S : D →ₗ[ℝ] D) (hs : ∀ x : D, ∀ U, (S x).val U = x.val (Up U))
    (adj : ∀ x y, B (S x) y = B x (S y)) (x : D) : B (S x) (S x) ≤ B x x := by
  let A : D → D := fun z => S z
  let m (n : ℕ) := B (A^[n] x) (A^[n] x)
  have bound (n : ℕ) (U : Cfg) : |(A^[n] x).val U| ≤ ‖x.val‖ := by
    induction n generalizing U with
    | zero => exact (Real.norm_eq_abs _).symm.le.trans (x.val.norm_coe_le_norm U)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change |(S _).val U| ≤ _
      rw [hs]
      exact ih _
  have bdd : BddAbove (Set.range m) := by
    refine ⟨‖x.val‖ * ‖x.val‖,?_⟩
    rintro _ ⟨n,rfl⟩
    dsimp only [m]
    rw [eq]
    let y := A^[n] x
    have hc : Continuous (fun U => y.val (Theta U) * y.val U) :=
      (y.val.continuous.comp p4Q2PZ37BDC_reflect.2.2).mul y.val.continuous
    have hi : Integrable (fun U => y.val (Theta U) * y.val U) μ :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ _ : Cfg, ‖x.val‖ * ‖x.val‖ ∂μ := by
        refine integral_mono hi (integrable_const _) (fun U => ?_)
        exact (le_abs_self _).trans ((abs_mul _ _).le.trans
          (mul_le_mul (bound n (Theta U)) (bound n U) (abs_nonneg _) (norm_nonneg _)))
      _ = _ := by simp
  have move (n : ℕ) (y : D) : B (A^[n] x) y = B x (A^[n] y) := by
    induction n generalizing y with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply' A n x,Function.iterate_succ_apply A n y]
      exact (adj _ _).trans (ih (S y))
  let c := sSup (Set.range m)
  have top (n : ℕ) : m n ≤ c := le_csSup bdd (Set.mem_range_self n)
  have half : c ≤ (B x x + c) / 2 := by
    refine csSup_le (Set.range_nonempty m) ?_
    rintro _ ⟨n,rfl⟩
    let y := A^[n+n] x
    have hm : m n = B x y := by
      dsimp only [m,y]
      rw [move,Function.iterate_add_apply]
    have h := pos (x - y)
    simp only [map_sub, LinearMap.sub_apply] at h
    rw [sym y x] at h
    have hy : B y y ≤ c := top (n+n)
    linarith
  have h : m 1 ≤ B x x := by linarith [top 1]
  exact h

theorem p4Q2PZ37BDE_descend {X : Type} [AddCommGroup X] [Module ℝ X]
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (N : Submodule ℝ X) (hn : N = LinearMap.ker B)
    (Q : (X ⧸ N) →ₗ[ℝ] (X ⧸ N) →ₗ[ℝ] ℝ)
    (hq : ∀ x y, Q (N.mkQ x) (N.mkQ y) = B x y)
    (S : X →ₗ[ℝ] X) (adj : ∀ x y, B (S x) y = B x (S y))
    (con : ∀ x, B (S x) (S x) ≤ B x x) :
    (∀ x ∈ N, S x ∈ N) ∧ ∃ T : (X ⧸ N) →ₗ[ℝ] (X ⧸ N),
      (∀ x, T (N.mkQ x) = N.mkQ (S x)) ∧ (∀ u v, Q (T u) v = Q u (T v)) ∧
      ∀ u, Q (T u) (T u) ≤ Q u u := by
  have stable : ∀ x ∈ N, S x ∈ N := by
    rw [hn]
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    rw [adj,LinearMap.mem_ker.mp hx]
    rfl
  let T := N.mapQ N S (fun {x} hx => stable x hx)
  have lift (x : X) : T (N.mkQ x) = N.mkQ (S x) := rfl
  refine ⟨stable,T,lift,?_,?_⟩
  · intro u v
    obtain ⟨x,rfl⟩ := N.mkQ_surjective u
    obtain ⟨y,rfl⟩ := N.mkQ_surjective v
    rw [lift,lift,hq,hq,adj]
  · intro u
    obtain ⟨x,rfl⟩ := N.mkQ_surjective u
    rw [lift,hq,hq]
    exact con x

open UniformSpace

theorem p4Q2PZ37BDE_completion {X : Type} [AddCommGroup X] [Module ℝ X]
    (Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (sym : ∀ x y, Q x y = Q y x)
    (pos : ∀ x, 0 ≤ Q x x) (defin : ∀ x, Q x x = 0 ↔ x = 0) :
    ∃ (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H)
      (_c : CompleteSpace H) (J : X →ₗ[ℝ] H), DenseRange J ∧ Function.Injective J ∧
      ∀ x y, ⟪J x,J y⟫_ℝ = Q x y := by
  letI core : InnerProductSpace.Core ℝ X := {
    inner := fun x y => Q x y
    conj_inner_symm := fun x y => sym y x
    re_inner_nonneg := pos
    add_left := fun x y z => by rw [map_add]; rfl
    smul_left := fun x y r => by rw [map_smul]; rfl
    definite := fun x => (defin x).mp }
  letI : NormedAddCommGroup X := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ X := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ X)
  let J : X →ₗᵢ[ℝ] Completion X := Completion.toComplₗᵢ
  exact ⟨Completion X,inferInstance,inferInstance,inferInstance,J.toLinearMap,
    Completion.denseRange_coe,J.injective,fun x y => Completion.inner_coe (𝕜 := ℝ) x y⟩

theorem p4Q2PZ37BDE_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (B : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) (N : Submodule ℝ D)
      (Q : (D ⧸ N) →ₗ[ℝ] (D ⧸ N) →ₗ[ℝ] ℝ) (S : D →ₗ[ℝ] D)
      (T : (D ⧸ N) →ₗ[ℝ] (D ⧸ N)) (H : Type) (_g : NormedAddCommGroup H)
      (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H) (J : (D ⧸ N) →ₗ[ℝ] H),
      (∀ F : Finset IE, p4Q2PZ37AYY_singleKernel beta F ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f) ∧
      (∀ x y : D, B x y = OS μ x.val y.val) ∧ N = LinearMap.ker B ∧
      (∀ x, x ∈ N ↔ B x x = 0) ∧ (∀ x y, Q (N.mkQ x) (N.mkQ y) = B x y) ∧
      (∀ u, Q u u = 0 ↔ u = 0) ∧ (∀ x : D, ∀ U, (S x).val U = x.val (Up U)) ∧
      (∀ x ∈ N, S x ∈ N) ∧ (∀ x, T (N.mkQ x) = N.mkQ (S x)) ∧
      (∀ u v, Q (T u) v = Q u (T v)) ∧ (∀ u, Q (T u) (T u) ≤ Q u u) ∧
      DenseRange J ∧ Function.Injective J ∧ (∀ u v, ⟪J u,J v⟫_ℝ = Q u v) ∧
      ∃ a x : D, a.val = 1 ∧ (∀ U, x.val U = Cent(μ) (Spatial U)) ∧
        T (N.mkQ a) = N.mkQ a ∧ ⟪J (N.mkQ a),J (N.mkQ a)⟫_ℝ = 1 ∧
        ⟪J (N.mkQ a),J (N.mkQ x)⟫_ℝ = 0 ∧ 0 < ⟪J (N.mkQ x),J (N.mkQ x)⟫_ℝ ∧
        J (N.mkQ x) ≠ 0 := by
  obtain ⟨μ,hp,D,B,N,Q,hi,hd,eq,sym,pos,_,hn,rad,hq,qs,qp,qd,_,a,x,ha,hx,h1,h0,hpX,hne⟩ :=
    p4Q2PZ37BDD_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨S,hs⟩ := p4Q2PZ37BDE_move D hd
  have hm := p4Q2PZ37BCX_invariant beta hb μ hi (-(Un 0))
  have adj := p4Q2PZ37BDE_symmetric μ hm D B eq S hs
  have con := p4Q2PZ37BDE_contract μ D B eq sym pos S hs adj
  obtain ⟨stable,T,lift,tadj,tcon⟩ := p4Q2PZ37BDE_descend B N hn Q hq S adj con
  obtain ⟨H,g,i,c,J,dense,inj,ip⟩ := p4Q2PZ37BDE_completion Q qs qp qd
  have fix : S a = a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro U
    rw [hs,ha]
    rfl
  refine ⟨μ,hp,D,B,N,Q,S,T,H,g,i,c,J,hi,hd,eq,hn,rad,hq,qd,hs,stable,lift,tadj,tcon,
    dense,inj,ip,a,x,ha,hx,?_,(ip _ _).trans h1,(ip _ _).trans h0,?_,?_⟩
  · rw [lift,fix]
  · rw [ip]
    exact hpX
  · exact fun h => hne (inj (h.trans (map_zero J).symm))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDE_time
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDE_move
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDE_symmetric
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDE_contract
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDE_descend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDE_completion
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDE_joint
