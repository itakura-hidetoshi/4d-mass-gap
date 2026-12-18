import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSCompletionTimeTranslationV5_PZ37BDE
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
local instance bdfProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

theorem p4Q2PZ37BDF_norm {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (T : X →ₗ[ℝ] X) (J : X →ₗ[ℝ] H)
    (ip : ∀ u v, ⟪J u,J v⟫_ℝ = Q u v)
    (con : ∀ u, Q (T u) (T u) ≤ Q u u) (u : X) : ‖J (T u)‖ ≤ ‖J u‖ := by
  have h := con u
  rw [← ip,← ip,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (J u)]

theorem p4Q2PZ37BDF_extend {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : X →ₗ[ℝ] X) (J : X →ₗ[ℝ] H) (hd : DenseRange J)
    (hc : ∀ u, ‖J (T u)‖ ≤ ‖J u‖) :
    ∃ A : H →L[ℝ] H, (∀ u, A (J u) = J (T u)) ∧ ‖A‖ ≤ 1 := by
  let f := J.comp T
  have h : ∀ u, ‖f u‖ ≤ (1 : ℝ) * ‖J u‖ := fun u => by
    rw [one_mul]
    exact hc u
  exact ⟨f.extendOfNorm J,fun u => LinearMap.extendOfNorm_eq (f := f) hd ⟨1,h⟩ u,
    LinearMap.opNorm_extendOfNorm_le hd zero_le_one h⟩

theorem p4Q2PZ37BDF_unique {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : X →ₗ[ℝ] X) (J : X →ₗ[ℝ] H) (hd : DenseRange J)
    (A L : H →L[ℝ] H) (ha : ∀ u, A (J u) = J (T u))
    (hl : ∀ u, L (J u) = J (T u)) : L = A := by
  refine p4Q2PZ37BCB_unique J hd L A ?_
  intro u v
  rw [hl,ha]

theorem p4Q2PZ37BDF_adjoint {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Q : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) (T : X →ₗ[ℝ] X) (J : X →ₗ[ℝ] H)
    (hd : DenseRange J) (ip : ∀ u v, ⟪J u,J v⟫_ℝ = Q u v)
    (hs : ∀ u v, Q (T u) v = Q u (T v))
    (A : H →L[ℝ] H) (ha : ∀ u, A (J u) = J (T u)) : A.adjoint = A := by
  refine p4Q2PZ37BCB_unique J hd A.adjoint A ?_
  intro u v
  rw [ContinuousLinearMap.adjoint_inner_right,ha,ha,ip,ip,hs]

theorem p4Q2PZ37BDF_vacuum {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H)
    (had : A.adjoint = A) (hn : ‖A‖ ≤ 1) (v x : H) (hf : A v = v)
    (hv : ⟪v,v⟫_ℝ = 1) (ho : ⟪v,x⟫_ℝ = 0) (hx : x ≠ 0) :
    ‖A‖ = 1 ∧ ∃ K : Submodule ℝ H, (∀ y, y ∈ K ↔ ⟪v,y⟫_ℝ = 0) ∧
      IsClosed (K : Set H) ∧ (∀ y ∈ K, A y ∈ K) ∧ Nontrivial K := by
  let K := LinearMap.ker (innerSL ℝ v).toLinearMap
  have mem : ∀ y, y ∈ K ↔ ⟪v,y⟫_ℝ = 0 := fun _ => Iff.rfl
  have closed : IsClosed {y : H | ⟪v,y⟫_ℝ = 0} := isClosed_eq (by fun_prop) continuous_const
  refine ⟨le_antisymm hn ?_,K,mem,closed,?_,?_⟩
  · rw [real_inner_self_eq_norm_sq] at hv
    have nv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
    have h := A.le_opNorm v
    rwa [hf,nv,mul_one] at h
  · intro y hy
    apply (mem _).mpr
    calc
      ⟪v,A y⟫_ℝ = ⟪A.adjoint v,y⟫_ℝ := (ContinuousLinearMap.adjoint_inner_left A y v).symm
      _ = 0 := by rw [had,hf]; exact (mem y).mp hy
  · exact ⟨⟨⟨x,(mem x).mpr ho⟩,0,fun h => hx (congrArg Subtype.val h)⟩⟩

theorem p4Q2PZ37BDF_square {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H)
    (had : A.adjoint = A) (y : H) :
    ⟪y,A (A y)⟫_ℝ = ‖A y‖ ^ 2 ∧ 0 ≤ ⟪y,A (A y)⟫_ℝ := by
  have h := ContinuousLinearMap.adjoint_inner_left A (A y) y
  rw [had,real_inner_self_eq_norm_sq] at h
  exact ⟨h.symm,by rw [← h]; exact sq_nonneg _⟩

theorem p4Q2PZ37BDF_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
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
        J (N.mkQ x) ≠ 0 ∧
        ∃ A : H →L[ℝ] H, (∀ u, A (J u) = J (T u)) ∧ ‖A‖ ≤ 1 ∧ A.adjoint = A ∧
          (∀ L : H →L[ℝ] H, (∀ u, L (J u) = J (T u)) → L = A) ∧
          A (J (N.mkQ a)) = J (N.mkQ a) ∧ ‖A‖ = 1 ∧
          (∀ y, ⟪y,A (A y)⟫_ℝ = ‖A y‖ ^ 2 ∧ 0 ≤ ⟪y,A (A y)⟫_ℝ) ∧
          ∃ K : Submodule ℝ H, (∀ y, y ∈ K ↔ ⟪J (N.mkQ a),y⟫_ℝ = 0) ∧
            IsClosed (K : Set H) ∧ (∀ y ∈ K, A y ∈ K) ∧ Nontrivial K := by
  obtain ⟨μ,hp,D,B,N,Q,S,T,H,g,i,c,J,hi,hd,eq,hn,rad,hq,qd,hs,stable,lift,tadj,tcon,
    dense,inj,ip,a,x,ha,hx,fix,h1,h0,hpos,hne⟩ := p4Q2PZ37BDE_joint beta hb
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  obtain ⟨A,act,bound⟩ := p4Q2PZ37BDF_extend T J dense (p4Q2PZ37BDF_norm Q T J ip tcon)
  have adj := p4Q2PZ37BDF_adjoint Q T J dense ip tadj A act
  have hf : A (J (N.mkQ a)) = J (N.mkQ a) := by rw [act,fix]
  obtain ⟨one,K⟩ := p4Q2PZ37BDF_vacuum A adj bound _ _ hf h1 h0 hne
  exact ⟨μ,hp,D,B,N,Q,S,T,H,g,i,c,J,hi,hd,eq,hn,rad,hq,qd,hs,stable,lift,tadj,tcon,
    dense,inj,ip,a,x,ha,hx,fix,h1,h0,hpos,hne,A,act,bound,adj,
    fun L => p4Q2PZ37BDF_unique T J dense A L act,hf,one,p4Q2PZ37BDF_square A adj,K⟩

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDF_norm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDF_extend
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDF_unique
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDF_adjoint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDF_vacuum
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDF_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDF_joint
