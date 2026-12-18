import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeSiteReflectionPositivityV5_PZ37BDC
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
local instance bddProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BDD_domain :
    ∃ D : Submodule ℝ Obs, (1 : Obs) ∈ D ∧
      ∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f := by
  let D : Submodule ℝ Obs := {
    carrier := {f | ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f}
    zero_mem' := ⟨∅,by simp,fun _ _ _ => rfl⟩
    add_mem' := by
      rintro f g ⟨E,hE,hf⟩ ⟨F,hF,hg⟩
      refine ⟨E ∪ F,fun e h => (Finset.mem_union.mp h).elim (hE e) (hF e),?_⟩
      intro U V h
      exact congrArg₂ (· + ·) (hf U V (fun e he => h e (Finset.mem_union_left _ he)))
        (hg U V (fun e he => h e (Finset.mem_union_right _ he)))
    smul_mem' := by
      rintro c f ⟨E,hE,hf⟩
      exact ⟨E,hE,fun U V h => congrArg (fun t : ℝ => c * t) (hf U V h)⟩ }
  exact ⟨D,⟨∅,by simp,fun _ _ _ => rfl⟩,fun _ => Iff.rfl⟩

theorem p4Q2PZ37BDD_form (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ)
    (D : Submodule ℝ Obs)
    (hd : ∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f) :
    ∃ B : D →ₗ[ℝ] D →ₗ[ℝ] ℝ, (∀ x y : D, B x y = OS μ x.val y.val) ∧
      (∀ x y, B x y = B y x) ∧ ∀ x, 0 ≤ B x x := by
  obtain ⟨hm,hp⟩ := p4Q2PZ37BDC_site beta hb μ hi
  obtain ⟨_,hinv,hc⟩ := p4Q2PZ37BDC_reflect
  let A (x y : D) := OS μ x.val y.val
  have cont (x y : D) : Continuous (fun U => x.val (Theta U) * y.val U) :=
    (x.val.continuous.comp hc).mul y.val.continuous
  have integ (x y : D) : Integrable (fun U => x.val (Theta U) * y.val U) μ :=
    (cont x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sym (x y : D) : A x y = A y x := by
    have h := integral_map_of_stronglyMeasurable (μ := μ) hm.measurable
      (cont x y).stronglyMeasurable
    rw [hm.map_eq] at h
    refine h.trans ?_
    apply integral_congr_ae
    filter_upwards [] with U
    change x.val (Theta (Theta U)) * y.val (Theta U) = y.val (Theta U) * x.val U
    rw [hinv U,mul_comm]
  have add (x y z : D) : A (x+y) z = A x z + A y z := by
    change (∫ U, (x.val (Theta U) + y.val (Theta U)) * z.val U ∂μ) = _
    simp_rw [add_mul]
    exact integral_add (integ x z) (integ y z)
  have mul (c : ℝ) (x y : D) : A (c • x) y = c • A x y := by
    change (∫ U, c * x.val (Theta U) * y.val U ∂μ) = c * A x y
    simp_rw [mul_assoc,integral_const_mul]
    rfl
  let B := LinearMap.mk₂ ℝ A add mul
    (fun x y z => by rw [sym,add,sym y x,sym z x])
    (fun c x y => by rw [sym,mul,sym y x])
  refine ⟨B,fun _ _ => rfl,sym,?_⟩
  intro x
  obtain ⟨E,hE,hx⟩ := (hd x.val).mp x.property
  change 0 ≤ ∫ U, x.val (Theta U) * x.val U ∂μ
  simpa only [mul_comm] using hp E hE x.val x.val.continuous hx

theorem p4Q2PZ37BDD_schwarz {X : Type} [AddCommGroup X] [Module ℝ X]
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (x y : X) : (B x y)^2 ≤ B x x * B y y := by
  have h (t : ℝ) : 0 ≤ B x x * (t*t) + (2 * B x y)*t + B y y := by
    have h' := hp (t • x + y)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hs y x] at h'
    linarith only [h']
  have h' := discrim_le_zero h
  unfold discrim at h'
  linarith only [h']

theorem p4Q2PZ37BDD_radical {X : Type} [AddCommGroup X] [Module ℝ X]
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (x : X) : x ∈ LinearMap.ker B ↔ B x x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    rw [h]
    rfl
  intro h
  apply LinearMap.ext
  intro y
  have q := p4Q2PZ37BDD_schwarz B hs hp x y
  rw [h,zero_mul] at q
  exact sq_eq_zero_iff.mp (le_antisymm q (sq_nonneg _))

theorem p4Q2PZ37BDD_quotient {X : Type} [AddCommGroup X] [Module ℝ X]
    (B : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x) :
    ∃ Q : (X ⧸ LinearMap.ker B) →ₗ[ℝ] (X ⧸ LinearMap.ker B) →ₗ[ℝ] ℝ,
      (∀ x y, Q ((LinearMap.ker B).mkQ x) ((LinearMap.ker B).mkQ y) = B x y) ∧
      (∀ u v, Q u v = Q v u) ∧ (∀ u, 0 ≤ Q u u) ∧
      (∀ u, Q u u = 0 ↔ u = 0) ∧ ∀ u v, (Q u v)^2 ≤ Q u u * Q v v := by
  let N := LinearMap.ker B
  let L := N.liftQ B (le_refl _)
  have hN : N ≤ LinearMap.ker L.flip := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    obtain ⟨y,rfl⟩ := N.mkQ_surjective u
    change B y x = 0
    rw [hs y x,LinearMap.mem_ker.mp hx]
    rfl
  let Q := (N.liftQ L.flip hN).flip
  have sym (u v : X ⧸ N) : Q u v = Q v u := by
    obtain ⟨x,rfl⟩ := N.mkQ_surjective u
    obtain ⟨y,rfl⟩ := N.mkQ_surjective v
    exact hs x y
  have pos (u : X ⧸ N) : 0 ≤ Q u u := by
    obtain ⟨x,rfl⟩ := N.mkQ_surjective u
    exact hp x
  refine ⟨Q,fun _ _ => rfl,sym,pos,?_,p4Q2PZ37BDD_schwarz Q sym pos⟩
  intro u
  obtain ⟨x,rfl⟩ := N.mkQ_surjective u
  change B x x = 0 ↔ (Submodule.Quotient.mk x : X ⧸ N) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact (p4Q2PZ37BDD_radical B hs hp x).symm

set_option maxHeartbeats 1200000 in
theorem p4Q2PZ37BDD_spatial (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ)
    (hv : 0 < ∫ U, (Cent(μ) U)^2 ∂μ) :
    ∃ f : Obs, (∀ U, f U = Cent(μ) (Spatial U)) ∧
      (∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f) ∧
      (∀ U, f (Theta U) = f U) ∧ OS μ 1 f = 0 ∧ 0 < OS μ f f := by
  let σ : Perm4 := Equiv.swap 0 2
  let b : Bits := fun _ => false
  have hm := p4Q2PZ37BDB_invariant beta hb μ hi σ b
  have hc := (p4Q2PZ37BDB_geometry σ b).1
  obtain ⟨hw,hl,_⟩ := p4Q2PZ37BCO_observable (Face SqFace)
  have hcent : Continuous (Cent(μ)) := hw.sub continuous_const
  let f : Obs := ContinuousMap.mk _ (hcent.comp hc)
  let E := (Supp (Face SqFace)).image (Move σ b)
  have fixed (e : IE) (he : e ∈ E) : e.1 0 = 0 ∧ e.2 ≠ 0 := by
    obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp he
    change v ∈ ([(IR SqFace 0),(IR SqFace 1),(IR SqFace 2),(IR SqFace 3)] : List IE).toFinset at hv'
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hv'
    rcases hv' with rfl|rfl|rfl|rfl <;> unfold σ b <;> decide
  have front (e : IE) (he : e ∈ E) : Front e := (fixed e he).1.ge
  have loc : Local E f := by
    intro U V h
    have eq : LoopF (Spatial U) = LoopF (Spatial V) := by
      refine hl (Spatial U) (Spatial V) ?_
      intro e he
      change U (Move σ b e) = V (Move σ b e)
      exact h _ (Finset.mem_image_of_mem (Move σ b) he)
    exact congrArg (fun t : ℝ => t - (∫ X, LoopF X ∂μ)) eq
  have refl (U : Cfg) : f (Theta U) = f U := by
    refine loc (Theta U) U ?_
    intro e he
    obtain ⟨ht,ha⟩ := fixed e he
    have hn : ¬Pos e := fun h => h.elim (not_lt_of_ge ht.le) (fun k => ha k.2)
    exact ((p4Q2PZ37BDC_half e).2 (front e he) hn).2 U
  have avg (g : Cfg → ℝ) (hg : Continuous g) :
      (∫ U, g (Spatial U) ∂μ) = ∫ U, g U ∂μ := by
    have h := integral_map_of_stronglyMeasurable (μ := μ) hm.measurable hg.stronglyMeasurable
    rw [hm.map_eq] at h
    exact h.symm
  refine ⟨f,fun _ => rfl,⟨E,front,loc⟩,refl,?_,?_⟩
  · change (∫ U, (1 : ℝ) * Cent(μ) (Spatial U) ∂μ) = 0
    simp only [one_mul]
    refine (avg (Cent(μ)) hcent).trans ?_
    have hw' : Integrable LoopF μ := hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ U, LoopF U - (∫ X, LoopF X ∂μ) ∂μ) = 0
    rw [integral_sub hw' (integrable_const _)]
    simp
  · change 0 < ∫ U, f (Theta U) * f U ∂μ
    simp only [refl,← pow_two]
    have heq : (∫ U, (f U)^2 ∂μ) = ∫ U, (Cent(μ) U)^2 ∂μ := avg (fun U => (Cent(μ) U)^2) (hcent.pow 2)
    rw [heq]
    exact hv

theorem p4Q2PZ37BDD_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (B : D →ₗ[ℝ] D →ₗ[ℝ] ℝ) (N : Submodule ℝ D)
      (Q : (D ⧸ N) →ₗ[ℝ] (D ⧸ N) →ₗ[ℝ] ℝ),
      (∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f) ∧
      (∀ x y : D, B x y = OS μ x.val y.val) ∧ (∀ x y, B x y = B y x) ∧
      (∀ x, 0 ≤ B x x) ∧ (∀ x y, (B x y)^2 ≤ B x x * B y y) ∧
      N = LinearMap.ker B ∧ (∀ x, x ∈ N ↔ B x x = 0) ∧
      (∀ x y, Q (N.mkQ x) (N.mkQ y) = B x y) ∧ (∀ u v, Q u v = Q v u) ∧
      (∀ u, 0 ≤ Q u u) ∧ (∀ u, Q u u = 0 ↔ u = 0) ∧
      (∀ u v, (Q u v)^2 ≤ Q u u * Q v v) ∧
      ∃ a x : D, a.val = 1 ∧ (∀ U, x.val U = Cent(μ) (Spatial U)) ∧
        Q (N.mkQ a) (N.mkQ a) = 1 ∧ Q (N.mkQ a) (N.mkQ x) = 0 ∧
        0 < Q (N.mkQ x) (N.mkQ x) ∧ N.mkQ x ≠ 0 := by
  obtain ⟨μ,hp,_,_,hi,_,_,_,_,_,_,_,_,center,_⟩ := p4Q2PZ37BDA_joint beta hb
  letI : IsProbabilityMeasure μ := hp
  obtain ⟨_,⟨_,hv,_⟩,_⟩ := center
  obtain ⟨D,h1,hd⟩ := p4Q2PZ37BDD_domain
  obtain ⟨B,eq,hs,hp'⟩ := p4Q2PZ37BDD_form beta hb μ hi D hd
  obtain ⟨Q,hq,sym,pos,defin,cs⟩ := p4Q2PZ37BDD_quotient B hs hp'
  obtain ⟨f,hf,hl,_,h0,hpos⟩ := p4Q2PZ37BDD_spatial beta hb μ hi hv
  let a : D := ⟨1,h1⟩
  let x : D := ⟨f,(hd f).mpr hl⟩
  refine ⟨μ,hp,D,B,LinearMap.ker B,Q,hi,hd,eq,hs,hp',p4Q2PZ37BDD_schwarz B hs hp',
    rfl,p4Q2PZ37BDD_radical B hs hp',hq,sym,pos,defin,cs,a,x,rfl,hf,?_,?_,?_,?_⟩
  · rw [hq,eq]
    change (∫ _ : Cfg, (1 : ℝ) * 1 ∂μ) = 1
    simp
  · rw [hq,eq]
    exact h0
  · rw [hq,eq]
    exact hpos
  · intro h
    have hz := (defin _).mpr h
    rw [hq,eq] at hz
    exact (ne_of_gt hpos) hz

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDD_domain
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDD_form
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDD_schwarz
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDD_radical
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDD_quotient
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDD_spatial
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDD_joint
