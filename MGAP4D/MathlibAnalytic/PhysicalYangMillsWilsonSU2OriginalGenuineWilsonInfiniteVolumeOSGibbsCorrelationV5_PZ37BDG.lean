import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeOSSelfAdjointTimeTranslationV5_PZ37BDF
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
local instance bdgProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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

local notation "I2[" μ "]" => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℝ)
local notation "Hil[" μ "]" => (Lp ℝ (2 : ℝ≥0∞) μ)
local notation "Tpb" => (fun (h : Site) (f : Obs) =>
  (ContinuousMap.mk (fun U => f (Tr h U)) (Continuous.comp (ContinuousMap.continuous f) (And.left (p4Q2PZ37BCX_shift h))) : Obs))
local notation "Vtr" => (fun (h : Site) {μ ν : Measure Cfg}
    (m : MeasurePreserving (Tr h) μ ν) =>
  (Lp.compMeasurePreservingₗᵢ ℝ (Tr h) m : Hil[ν] →ₗᵢ[ℝ] Hil[μ]))

set_option quotPrecheck false
local notation "Axis" => (fun (i : Fin 4) (n : ℕ) =>
  (fun j : Fin 4 => if j = i then (n : ℤ) else 0 : Site))
set_option quotPrecheck true

theorem p4Q2PZ37BDG_measure (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ ν : Measure Cfg) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hi : ∀ F : Finset IE, p4Q2PZ37AYY_singleKernel beta F ∘ₘ μ = μ)
    (hj : ∀ F : Finset IE, p4Q2PZ37AYY_singleKernel beta F ∘ₘ ν = ν) : μ = ν := by
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let A : ℕ → Cfg := fun _ => 1
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  exact tendsto_nhds_unique (p4Q2PZ37BCE_static beta hb μ hi g.toContinuousMap S A hs)
    (p4Q2PZ37BCE_static beta hb ν hj g.toContinuousMap S A hs)

theorem p4Q2PZ37BDG_static (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ F : Finset IE, p4Q2PZ37AYY_singleKernel beta F ∘ₘ μ = μ)
    (J F : Finset IE) (f g : Obs) (hf : Local J f) (hg : Local F g) :
    ∃ C : ℝ, ∀ n : ℕ, |(∫ U, f U * g (Tr (-Axis 0 n) U) ∂μ) -
      (∫ U, f U ∂μ) * (∫ U, g U ∂μ)| ≤ C * Real.exp (-(7/23040 : ℝ)*(n : ℝ)) := by
  obtain ⟨ν,hp,_,_,hj,ht,_,est,_⟩ := p4Q2PZ37BCZ_joint beta hb
  letI : IsProbabilityMeasure ν := hp
  have he := p4Q2PZ37BDG_measure beta hb μ ν hi hj
  subst ν
  have bound (w : Obs) (U : Cfg) : |w U| ≤ ‖w‖ := by
    rw [← Real.norm_eq_abs]
    exact w.norm_coe_le_norm U
  have h := (est J F f g hf hg (‖f‖+1) ‖g‖ (by positivity) (norm_nonneg _)
    (fun U => (bound f U).trans (le_add_of_nonneg_right zero_le_one)) (bound g) 0).2.2
  have pair (a : Site) : ⟪Vtr a (ht a) (I2[μ] g),I2[μ] f⟫_ℝ =
      ∫ U, f U * g (Tr a U) ∂μ := by
    rw [p4Q2PZ37BCY_pull,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) (Tpb a g),
      ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (μ := μ) (𝕜 := ℝ) f] with U h₁ h₂
    exact congrArg₂ (fun a b : ℝ => b * a) h₁ h₂
  simp only [pair] at h
  exact ⟨_,h⟩

theorem p4Q2PZ37BDG_reflected (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ F : Finset IE, p4Q2PZ37AYY_singleKernel beta F ∘ₘ μ = μ)
    (J F : Finset IE) (f g : Obs) (hf : Local J f) (hg : Local F g) :
    ∃ C : ℝ, ∀ n : ℕ, |(∫ U, f (Theta U) * g (Tr (-Axis 0 n) U) ∂μ) -
      (∫ U, f U ∂μ) * (∫ U, g U ∂μ)| ≤ C * Real.exp (-(7/23040 : ℝ)*(n : ℝ)) := by
  let u : Obs := ⟨fun U => f (Theta U),f.continuous.comp p4Q2PZ37BDC_reflect.2.2⟩
  have hu : Local (J.image FlipE) u := by
    intro U V h
    refine hf (Theta U) (Theta V) ?_
    intro e he
    have hh := h _ (Finset.mem_image_of_mem FlipE he)
    change (if TimeBit e.2 = true then (U (FlipE e))⁻¹ else U (FlipE e)) =
      (if TimeBit e.2 = true then (V (FlipE e))⁻¹ else V (FlipE e))
    rw [hh]
  have hm := p4Q2PZ37BDB_invariant beta hb μ hi IdAxes TimeBit
  have he : (∫ U, f U ∂μ) = ∫ U, u U ∂μ := by
    have h := integral_map_of_stronglyMeasurable (μ := μ) hm.measurable f.continuous.stronglyMeasurable
    rw [hm.map_eq] at h
    exact h
  rw [he]
  exact p4Q2PZ37BDG_static beta hb μ hi _ _ u g hu hg

theorem p4Q2PZ37BDG_shift (D : Submodule ℝ Obs) (S : D →ₗ[ℝ] D)
    (hs : ∀ x : D, ∀ U, (S x).val U = x.val (Up U)) (g : D) (n : ℕ) (U : Cfg) :
    (((S : D → D)^[n]) g).val U = g.val (Tr (-Axis 0 n) U) := by
  induction n generalizing U with
  | zero =>
    have h : -Axis 0 0 = (0 : Site) := by ext j; simp
    change g.val U = _
    rw [h,(p4Q2PZ37BCX_shift 0).2.2.2.2.1]
  | succ n ih =>
    have h : -Axis 0 n + -(Un 0) = -Axis 0 (n+1) := by
      ext j
      by_cases hj : j = 0
      · subst j
        simp only [Pi.add_apply,Pi.neg_apply,integerHypercubicUnit,if_true,Nat.cast_add,Nat.cast_one]
        ring
      · simp [hj,integerHypercubicUnit]
    rw [Function.iterate_succ_apply',hs,ih,(p4Q2PZ37BCX_shift (-Axis 0 n)).2.2.2.2.2,h]

theorem p4Q2PZ37BDG_matrix {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (S : D →ₗ[ℝ] D)
    (hs : ∀ x : D, ∀ U, (S x).val U = x.val (Up U))
    (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (act : ∀ x, A (j x) = j (S x))
    (pair : ∀ x y, ⟪j x,j y⟫_ℝ = OS μ x.val y.val) (f g : D) (n : ℕ) :
    ⟪j f,(A^n) (j g)⟫_ℝ = ∫ U, f.val (Theta U) * g.val (Tr (-Axis 0 n) U) ∂μ := by
  have h : (A^n) (j g) = j (((S : D → D)^[n]) g) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,ih,act,Function.iterate_succ_apply']
  rw [h,pair]
  apply integral_congr_ae
  filter_upwards [] with U
  rw [p4Q2PZ37BDG_shift D S hs g n U]

theorem p4Q2PZ37BDG_mean {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure Cfg) (D : Submodule ℝ Obs) (j : D →ₗ[ℝ] H)
    (pair : ∀ x y, ⟪j x,j y⟫_ℝ = OS μ x.val y.val) (a : D) (ha : a.val = 1) (f : D) :
    ⟪j a,j f⟫_ℝ = ∫ U, f.val U ∂μ := by
  rw [pair]
  simp [ha]

theorem p4Q2PZ37BDG_joint (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a x : D) (K : Submodule ℝ H),
      (∀ F : Finset IE, p4Q2PZ37AYY_singleKernel beta F ∘ₘ μ = μ) ∧
      (∀ f : Obs, f ∈ D ↔ ∃ E : Finset IE, (∀ e ∈ E, Front e) ∧ Local E f) ∧
      DenseRange j ∧ ‖A‖ = 1 ∧ A.adjoint = A ∧ a.val = 1 ∧ A (j a) = j a ∧
      ⟪j a,j a⟫_ℝ = 1 ∧ j x ≠ 0 ∧ j x ∈ K ∧ (∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) ∧
      IsClosed (K : Set H) ∧ (∀ y ∈ K, A y ∈ K) ∧ Nontrivial K ∧
      (∀ f : D, ⟪j a,j f⟫_ℝ = ∫ U, f.val U ∂μ) ∧
      (∀ (f g : D) (n : ℕ), ⟪j f,(A^n) (j g)⟫_ℝ =
        ∫ U, f.val (Theta U) * g.val (Tr (-Axis 0 n) U) ∂μ) ∧
      ∀ f g : D, ∃ C : ℝ, ∀ n : ℕ, |⟪j f,(A^n) (j g)⟫_ℝ -
        (∫ U, f.val U ∂μ) * (∫ U, g.val U ∂μ)| ≤ C * Real.exp (-(7/23040 : ℝ)*(n : ℝ)) := by
  obtain ⟨μ,hp,D,B,N,Q,S,T,H,g,i,c,J,hi,hd,eq,_,_,hq,_,hs,_,lift,_,_,dense,_,ip,
    a,x,ha,_,_,h1,h0,_,hne,A,act,_,adj,_,fix,one,_,K,mem,closed,stable,nt⟩ :=
    p4Q2PZ37BDF_joint beta hb
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : IsProbabilityMeasure μ := hp
  let j := J.comp N.mkQ
  have dj : DenseRange j := by
    refine (show Dense (Set.range J) from dense).mono ?_
    rintro _ ⟨u,rfl⟩
    obtain ⟨f,rfl⟩ := N.mkQ_surjective u
    exact ⟨f,rfl⟩
  have pair (f w : D) : ⟪j f,j w⟫_ℝ = OS μ f.val w.val :=
    (ip _ _).trans ((hq f w).trans (eq f w))
  have mov (f : D) : A (j f) = j (S f) := (act _).trans (congrArg J (lift f))
  have mat := p4Q2PZ37BDG_matrix μ D S hs j A mov pair
  refine ⟨μ,hp,D,H,g,i,c,j,A,a,x,K,hi,hd,dj,one,adj,ha,fix,h1,hne,(mem _).mpr h0,
    mem,closed,stable,nt,p4Q2PZ37BDG_mean μ D j pair a ha,mat,?_⟩
  intro f w
  obtain ⟨E,_,hf⟩ := (hd _).mp f.property
  obtain ⟨F,_,hw⟩ := (hd _).mp w.property
  obtain ⟨C,h⟩ := p4Q2PZ37BDG_reflected beta hb μ hi E F f.val w.val hf hw
  exact ⟨C,fun n => by rw [mat]; exact h n⟩

theorem p4Q2PZ37BDG_even {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H →L[ℝ] H) (sym : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ) (x : H) (n : ℕ) :
    ‖(R^n) x‖ ^ 2 = ⟪x,(R^(n+n)) x⟫_ℝ := by
  have move (k : ℕ) (y : H) : ⟪(R^k) x,y⟫_ℝ = ⟪x,(R^k) y⟫_ℝ := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      calc
        _ = ⟪R ((R^k) x),y⟫_ℝ := by rw [pow_succ',ContinuousLinearMap.mul_apply]
        _ = ⟪x,(R^k) (R y)⟫_ℝ := (sym _ _).trans (ih (R y))
        _ = _ := by rw [pow_succ,ContinuousLinearMap.mul_apply]
  rw [← real_inner_self_eq_norm_sq,move,pow_add,ContinuousLinearMap.mul_apply]

theorem p4Q2PZ37BDG_orbit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H →L[ℝ] H) (sym : ∀ x y, ⟪R x,y⟫_ℝ = ⟪x,R y⟫_ℝ) (x : H)
    (bdd : BddAbove (Set.range fun n : ℕ => ‖(R^n) x‖ ^ 2)) : ‖R x‖ ≤ ‖x‖ := by
  let m (n : ℕ) := ‖(R^n) x‖ ^ 2
  let c := sSup (Set.range m)
  have top (n : ℕ) : m n ≤ c := le_csSup bdd (Set.mem_range_self n)
  have half : c ≤ (‖x‖ ^ 2 + c) / 2 := by
    refine csSup_le (Set.range_nonempty m) ?_
    rintro _ ⟨n,rfl⟩
    let y := (R^(n+n)) x
    have hm : m n = ⟪x,y⟫_ℝ := p4Q2PZ37BDG_even R sym x n
    have hy : ‖y‖ ^ 2 ≤ c := top (n+n)
    have h : 0 ≤ ⟪x-y,x-y⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; positivity
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm y x,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    rw [real_inner_comm y x] at hm
    linarith
  have h : ‖(R^1) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    change m 1 ≤ _
    linarith [top 1]
  rw [pow_one] at h
  nlinarith [norm_nonneg x]

theorem p4Q2PZ37BDG_rescale {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (A : H →L[ℝ] H) (adj : A.adjoint = A) (x : H) (c C : ℝ)
    (h : ∀ n : ℕ, |⟪x,(A^n) x⟫_ℝ| ≤ C * Real.exp (-c*(n : ℝ))) :
    ‖A x‖ ≤ Real.exp (-c) * ‖x‖ := by
  let R := Real.exp c • A
  have sym (u v : H) : ⟪R u,v⟫_ℝ = ⟪u,R v⟫_ℝ := by
    have he := ContinuousLinearMap.adjoint_inner_left A v u
    rw [adj] at he
    simp only [R,ContinuousLinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,he]
  have bdd : BddAbove (Set.range fun n : ℕ => ‖(R^n) x‖ ^ 2) := by
    refine ⟨C,?_⟩
    rintro _ ⟨n,rfl⟩
    change ‖(R^n) x‖ ^ 2 ≤ C
    rw [p4Q2PZ37BDG_even R sym]
    generalize n+n = k
    dsimp only [R]
    rw [smul_pow,ContinuousLinearMap.smul_apply,real_inner_smul_right,← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h k)) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm,← Real.exp_add,show (k : ℝ)*c + -c*(k : ℝ) = 0 by ring,Real.exp_zero,mul_one]
  have b := p4Q2PZ37BDG_orbit R sym x bdd
  change ‖Real.exp c • A x‖ ≤ ‖x‖ at b
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at b
  rw [Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)]
  exact b

theorem p4Q2PZ37BDG_dense {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (j : X →ₗ[ℝ] H) (dj : DenseRange j)
    (a : X) (hv : ⟪j a,j a⟫_ℝ = 1) (K : Submodule ℝ H)
    (mem : ∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) :
    Dense {z : K | ∃ f : X, j f = z.val ∧ ⟪j a,j f⟫_ℝ = 0} := by
  let P (y : H) := y - ⟪j a,y⟫_ℝ • j a
  have hp (y : H) : P y ∈ K := by
    rw [mem]
    simp only [P,inner_sub_right,real_inner_smul_right,hv,mul_one,sub_self]
  let p : H → K := fun y => ⟨P y,hp y⟩
  have hc : Continuous p := (show Continuous P by unfold P; fun_prop).subtype_mk hp
  have hs : Function.Surjective p := by
    intro z
    refine ⟨z.val,Subtype.ext ?_⟩
    change P z.val = z.val
    simp [P,(mem _).mp z.property]
  have hd : DenseRange (p ∘ j) := hs.denseRange.comp dj hc
  refine (show Dense (Set.range (p ∘ j)) from hd).mono ?_
  rintro _ ⟨f,rfl⟩
  have he : j (f - ⟪j a,j f⟫_ℝ • a) = P (j f) := by simp only [map_sub,map_smul,P]
  exact ⟨_,he,by rw [he]; exact (mem _).mp (hp (j f))⟩

theorem p4Q2PZ37BDG_restrict {X H : Type} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (j : X →ₗ[ℝ] H) (dj : DenseRange j) (a : X) (hv : ⟪j a,j a⟫_ℝ = 1)
    (K : Submodule ℝ H) [CompleteSpace K] (mem : ∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0)
    (A : H →L[ℝ] H) (adj : A.adjoint = A) (stable : ∀ y ∈ K, A y ∈ K)
    (c : ℝ) (est : ∀ f, ⟪j a,j f⟫_ℝ = 0 → ∃ C : ℝ, ∀ n : ℕ,
      |⟪j f,(A^n) (j f)⟫_ℝ| ≤ C * Real.exp (-c*(n : ℝ))) :
    ∃ B : K →L[ℝ] K, (∀ z : K, (B z).val = A z.val) ∧ B.adjoint = B ∧
      ‖B‖ ≤ Real.exp (-c) := by
  let B := (A.comp K.subtypeL).codRestrict K (fun z => stable z.val z.property)
  refine ⟨B,fun _ => rfl,p4Q2PZ37BCS_adjoint B ?_,?_⟩
  · intro x y
    change ⟪A x.val,y.val⟫_ℝ = ⟪x.val,A y.val⟫_ℝ
    have h := ContinuousLinearMap.adjoint_inner_left A y.val x.val
    rwa [adj] at h
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
    have hd := p4Q2PZ37BDG_dense j dj a hv K mem
    have closed : IsClosed {z : K | ‖B z‖ ≤ Real.exp (-c) * ‖z‖} :=
      isClosed_le B.continuous.norm (continuous_const.mul continuous_id.norm)
    intro z
    refine closure_minimal ?_ closed (hd z)
    rintro w ⟨f,he,hf⟩
    change ‖A w.val‖ ≤ Real.exp (-c) * ‖w.val‖
    rw [← he]
    obtain ⟨C,h⟩ := est f hf
    exact p4Q2PZ37BDG_rescale A adj _ c C h

theorem p4Q2PZ37BDG_transfer {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] (B : E →L[ℝ] E) (adj : B.adjoint = B)
    (c : ℝ) (h : ‖B‖ ≤ Real.exp (-c)) :
    (B^2).IsPositive ∧ ‖B^2‖ ≤ Real.exp (-2*c) ∧
      ∀ t ∈ spectrum ℝ (B^2), |t| ≤ Real.exp (-2*c) := by
  have hp := ContinuousLinearMap.isPositive_adjoint_comp_self B
  rw [adj] at hp
  have hn : ‖B^2‖ ≤ Real.exp (-2*c) := by
    rw [pow_two,show -2*c = -c + -c by ring,Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_self_le_mul_self (norm_nonneg _) h)
  refine ⟨by rw [pow_two]; exact hp,hn,?_⟩
  intro t ht
  rw [← Real.norm_eq_abs]
  exact (spectrum.norm_le_norm_of_mem ht).trans hn

theorem p4Q2PZ37BDG_bound (beta : ℝ) (hb : |beta| ≤ 1/6912) :
    ∃ (μ : Measure Cfg) (_hp : IsProbabilityMeasure μ) (D : Submodule ℝ Obs)
      (H : Type) (_g : NormedAddCommGroup H) (_i : InnerProductSpace ℝ H) (_c : CompleteSpace H)
      (j : D →ₗ[ℝ] H) (A : H →L[ℝ] H) (a x : D) (K : Submodule ℝ H)
      (_ck : CompleteSpace K) (_nt : Nontrivial K) (B : K →L[ℝ] K),
      (∀ F : Finset IE, p4Q2PZ37AYY_singleKernel beta F ∘ₘ μ = μ) ∧
      DenseRange j ∧ ‖A‖ = 1 ∧ A.adjoint = A ∧ a.val = 1 ∧ A (j a) = j a ∧
      ⟪j a,j a⟫_ℝ = 1 ∧ j x ≠ 0 ∧ j x ∈ K ∧ (∀ y, y ∈ K ↔ ⟪j a,y⟫_ℝ = 0) ∧
      IsClosed (K : Set H) ∧ (∀ y ∈ K, A y ∈ K) ∧
      (∀ f : D, ⟪j a,j f⟫_ℝ = ∫ U, f.val U ∂μ) ∧
      Dense {z : K | ∃ f : D, j f = z.val ∧ ⟪j a,j f⟫_ℝ = 0} ∧
      (∀ z : K, (B z).val = A z.val) ∧ B.adjoint = B ∧
      ‖B‖ ≤ Real.exp (-(7/23040 : ℝ)) ∧ Real.exp (-(7/23040 : ℝ)) < 1 ∧
      (B^2).IsPositive ∧ ‖B^2‖ ≤ Real.exp (-2*(7/23040 : ℝ)) ∧
      ∀ t ∈ spectrum ℝ (B^2), |t| ≤ Real.exp (-2*(7/23040 : ℝ)) := by
  obtain ⟨μ,hp,D,H,g,i,c,j,A,a,x,K,hi,_,dj,hn,adj,ha,fix,hv,hx,hk,mem,closed,stable,
    nt,avg,_,est⟩ := p4Q2PZ37BDG_joint beta hb
  letI : NormedAddCommGroup H := g
  letI : InnerProductSpace ℝ H := i
  letI : CompleteSpace H := c
  letI : CompleteSpace K := closed.completeSpace_coe
  letI : Nontrivial K := nt
  obtain ⟨B,act,ad,b⟩ := p4Q2PZ37BDG_restrict j dj a hv K mem A adj stable (7/23040) (by
    intro f hf
    rw [avg] at hf
    obtain ⟨C,h⟩ := est f f
    exact ⟨C,fun n => by simpa only [hf,zero_mul,sub_zero] using h n⟩)
  refine ⟨μ,hp,D,H,g,i,c,j,A,a,x,K,inferInstance,nt,B,hi,dj,hn,adj,ha,fix,hv,hx,hk,mem,
    closed,stable,avg,p4Q2PZ37BDG_dense j dj a hv K mem,act,ad,b,?_,
    p4Q2PZ37BDG_transfer B ad _ b⟩
  rw [← Real.exp_zero,Real.exp_lt_exp]
  norm_num

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_measure
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_static
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_reflected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_shift
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_matrix
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_mean
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_joint
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_even
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_orbit
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_rescale
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_dense
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_restrict
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDG_bound
