import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineWilsonInfiniteVolumeSignedLatticeSymmetryV5_PZ37BDB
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
local instance bdcProbability (beta : ℝ) (S : Finset IE) (A : Cfg) :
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


theorem p4Q2PZ37BDC_reflect :
    Function.Involutive FlipE ∧ Function.Involutive Theta ∧ Continuous Theta := by
  have coord (e : IE) (j : Fin 4) : (FlipE e).1 j =
      if j = 0 then -e.1 j + (if e.2 = 0 then -1 else 0) else e.1 j := by
    by_cases hj : j = 0 <;> by_cases he : e.2 = 0 <;>
      simp [hj,he,integerHypercubicUnit]
  have hi : Function.Involutive FlipE := by
    intro e
    refine Prod.ext ?_ rfl
    funext j
    rw [coord (FlipE e) j,coord e j]
    by_cases hj : j = 0
    · simp only [if_pos hj]
      change -(-e.1 j + (if e.2 = 0 then -1 else 0)) +
        (if e.2 = 0 then -1 else 0) = e.1 j
      abel
    · simp only [if_neg hj]
  refine ⟨hi,?_,(p4Q2PZ37BDB_geometry IdAxes TimeBit).1⟩
  intro U
  funext e
  let turn : G → G := fun u => if TimeBit e.2 = true then u⁻¹ else u
  change turn (turn (U (FlipE (FlipE e)))) = U e
  rw [hi e]
  by_cases h : TimeBit e.2 = true
  · simp only [turn,if_pos h,inv_inv]
  · simp only [turn,if_neg h]

theorem p4Q2PZ37BDC_half (e : IE) :
    (Pos e → ¬Front (FlipE e)) ∧
    (Front e → ¬Pos e → FlipE e = e ∧ ∀ U : Cfg, Theta U e = U e) := by
  constructor
  · intro hp
    change 0 < e.1 0 ∨ (e.1 0 = 0 ∧ e.2 = 0) at hp
    change ¬ (0 ≤ (FlipE e).1 0)
    have ht : (FlipE e).1 0 = -e.1 0 + (if e.2 = 0 then -1 else 0) := by
      by_cases h : e.2 = 0 <;> simp [h,integerHypercubicUnit]
    rw [ht]
    split <;> omega
  intro hf hp
  change 0 ≤ e.1 0 at hf
  change ¬(0 < e.1 0 ∨ (e.1 0 = 0 ∧ e.2 = 0)) at hp
  have hz : e.1 0 = 0 := by omega
  have hs : e.2 ≠ 0 := fun h => hp (Or.inr ⟨hz,h⟩)
  have he : FlipE e = e := by
    refine Prod.ext ?_ rfl
    funext j
    by_cases hj : j = 0
    · subst j
      simp [hs,hz]
    · simp [hs,hj]
  refine ⟨he,fun U => ?_⟩
  change (if decide (e.2 = 0) = true then (U (FlipE e))⁻¹ else U (FlipE e)) = U e
  rw [he]
  simp [hs]

theorem p4Q2PZ37BDC_faces (D : Finset IE) (hd : ∀ e ∈ D, Pos e) :
    ∀ e ∈ p4Q2PZ37AYE_support (Inc D), Front e := by
  intro e he
  obtain ⟨p,hp,hb⟩ := Finset.mem_biUnion.mp he
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hb
  obtain ⟨v,hv,j,hj⟩ := (p4Q2PZ37AYE_incident_mem D p).mp hp
  have time (u : Fin 4) (hu : (IR p u).2 = 0) : (IR p u).1 0 = p.1 0 := by
    have haxis : p.2.1.1 < p.2.1.2 := p.2.2
    have hn : (0 : Fin 4) ≠ p.2.1.2 := ne_of_lt (lt_of_le_of_lt (show (0 : Fin 4) ≤ p.2.1.1 from Nat.zero_le _) haxis)
    fin_cases u
    · rfl
    · exact False.elim (hn hu.symm)
    · change p.1 0 + (if (0 : Fin 4) = p.2.1.2 then 1 else 0) = p.1 0
      rw [if_neg hn,add_zero]
    · rfl
  have hpos := hd v hv
  rw [← hj] at hpos
  have hbase : 0 ≤ p.1 0 := by
    rcases hpos with ht|⟨hz,hu⟩
    · have hbound := (p4Q2PZ37AZG_boundary_coordinate p j 0).2
      omega
    · exact (hz.symm.trans (time j hu)).le
  change 0 ≤ e.1 0
  rw [← hk]
  exact hbase.trans (p4Q2PZ37AZG_boundary_coordinate p k 0).1


theorem p4Q2PZ37BDC_factor (beta : ℝ) (D : Finset IE) (f g : Cfg → ℝ) (A : Cfg)
    (h : ∀ U : Cfg, ∀ x : D → G, g (Patch D U x) = g U) :
    K beta D (fun U => f U * g U) A = K beta D f A * g A := by
  have hmul (x : D → G) : f (Patch D A x) * g (Patch D A x) * Wt beta D (Patch D A x) =
      f (Patch D A x) * Wt beta D (Patch D A x) * g A := by
    rw [h A x,mul_right_comm]
  unfold p4Q2PZ37AYF_conditional p4Q2PZ37AYF_average
  simp_rw [hmul,integral_mul_const]
  ring


/-- At the identity exterior, the two half-volumes give identical conditional
averages once their common time-zero links have been fixed. -/
theorem p4Q2PZ37BDC_square (beta : ℝ) (S : Finset IE) (hs : Mirror S = S)
    (E : Finset IE) (he : ∀ e ∈ E, Front e) (f : Cfg → ℝ)
    (hf : Continuous f) (hl : Local E f) :
    K beta S (fun U => f U * f (Theta U)) 1 =
      K beta S (fun U => (K beta (S.filter Pos) f U)^2) 1 := by
  let D := S.filter Pos
  let g : Cfg → ℝ := fun U => f (Theta U)
  let v := K beta D f
  obtain ⟨hi,_,ht⟩ := p4Q2PZ37BDC_reflect
  have hg : Continuous g := hf.comp ht
  have hv : Continuous v := p4Q2PZ37AYF_conditional_cont beta D f hf
  have hD : D ⊆ S := fun _ h => (Finset.mem_filter.mp h).1
  have hp : ∀ e ∈ D, Pos e := fun _ h => (Finset.mem_filter.mp h).2
  have hm (e : IE) (h : e ∈ S) : FlipE e ∈ S := by
    have h' : FlipE e ∈ Mirror S := Finset.mem_image_of_mem FlipE h
    rw [hs] at h'
    exact h'
  have hM : Mirror D ⊆ S := by
    intro e h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact hm a (hD ha)
  have same (U V : Cfg) (e : IE) (h : U (FlipE e) = V (FlipE e)) :
      Theta U e = Theta V e :=
    congrArg (fun t : G => if TimeBit e.2 = true then t⁻¹ else t) h
  have stableG (U : Cfg) (x : D → G) : g (Patch D U x) = g U := by
    apply hl (Theta (Patch D U x)) (Theta U)
    intro e hx
    have hn : FlipE e ∉ D := by
      intro h
      have hn' := (p4Q2PZ37BDC_half (FlipE e)).1 (hp _ h)
      rw [hi e] at hn'
      exact hn' (he e hx)
    apply same (Patch D U x) U e
    simp only [p4Q2PZ37AYF_patch,dif_neg hn]
  have front (e : IE) (h : e ∈ E ∪ p4Q2PZ37AYE_support (Inc D)) : Front e :=
    (Finset.mem_union.mp h).elim (he e) (p4Q2PZ37BDC_faces D hp e)
  have loc := p4Q2PZ37AYG_conditional_local beta D E f hl
  have stableV (U : Cfg) (x : (Mirror D) → G) : v (Patch (Mirror D) U x) = v U := by
    apply loc (Patch (Mirror D) U x) U
    intro e hx
    have hfront := front e (Finset.mem_sdiff.mp hx).1
    have hn : e ∉ Mirror D := by
      intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact (p4Q2PZ37BDC_half a).1 (hp a ha) hfront
    simp only [p4Q2PZ37AYF_patch,dif_neg hn]
  have reflectV (x : S → G) : v (Theta (Patch S 1 x)) = v (Patch S 1 x) := by
    apply loc (Theta (Patch S 1 x)) (Patch S 1 x)
    intro e hx
    obtain ⟨h,hd⟩ := Finset.mem_sdiff.mp hx
    by_cases hS : e ∈ S
    · have hn : ¬Pos e := fun hpos => hd (Finset.mem_filter.mpr ⟨hS,hpos⟩)
      exact ((p4Q2PZ37BDC_half e).2 (front e h) hn).2 _
    · have hn : FlipE e ∉ S := by
        intro h'
        have hm' := hm _ h'
        rw [hi e] at hm'
        exact hS hm'
      calc
        Theta (Patch S 1 x) e = Theta (1 : Cfg) e := by
          apply same (Patch S 1 x) (1 : Cfg) e
          simp only [p4Q2PZ37AYF_patch,dif_neg hn]
        _ = (1 : Cfg) e := by
          change (if TimeBit e.2 = true then (1 : G)⁻¹ else (1 : G)) = 1
          split <;> simp
        _ = Patch S 1 x e := by simp only [p4Q2PZ37AYF_patch,dif_neg hS]
  have cov (U : Cfg) : K beta (Mirror D) g U = v (Theta U) := by
    calc
      _ = ∫ V, g V ∂Single beta (Mirror D) U :=
        (p4Q2PZ37AYY_single_expectation beta (Mirror D) U g hg).symm
      _ = ∫ V, f V ∂Single beta D (Theta U) := by
        rw [← (p4Q2PZ37BDB_finite beta D IdAxes TimeBit U).map_eq,
          integral_map_of_stronglyMeasurable ht.measurable hf.stronglyMeasurable]
      _ = _ := p4Q2PZ37AYY_single_expectation beta D (Theta U) f hf
  have onS (j k : Cfg → ℝ) (h : ∀ x : S → G, j (Patch S 1 x) = k (Patch S 1 x)) :
      K beta S j 1 = K beta S k 1 := by
    unfold p4Q2PZ37AYF_conditional
    congr 1
    unfold p4Q2PZ37AYF_average
    apply integral_congr_ae
    filter_upwards [] with x
    exact congrArg (fun t : ℝ => t * Wt beta S (Patch S 1 x)) (h x)
  calc
    _ = K beta S (K beta D (fun U => f U * g U)) 1 :=
      (p4Q2PZ37AYY_finite_invariance beta D S hD 1 _ (hf.mul hg)).symm
    _ = K beta S (fun U => g U * v U) 1 := by
      apply onS
      intro x
      exact (p4Q2PZ37BDC_factor beta D f g (Patch S 1 x) stableG).trans (mul_comm _ _)
    _ = K beta S (K beta (Mirror D) (fun U => g U * v U)) 1 :=
      (p4Q2PZ37AYY_finite_invariance beta (Mirror D) S hM 1 _ (hg.mul hv)).symm
    _ = K beta S (fun U => (v U)^2) 1 := by
      apply onS
      intro x
      rw [p4Q2PZ37BDC_factor beta (Mirror D) g v (Patch S 1 x) stableV,
        cov,reflectV x,pow_two]

theorem p4Q2PZ37BDC_finite (beta : ℝ) (S : Finset IE) (hs : Mirror S = S)
    (E : Finset IE) (he : ∀ e ∈ E, Front e) (f : Cfg → ℝ)
    (hf : Continuous f) (hl : Local E f) :
    0 ≤ ∫ U, f U * f (Theta U) ∂Single beta S 1 := by
  have hc : Continuous (fun U => f U * f (Theta U)) :=
    hf.mul (hf.comp p4Q2PZ37BDC_reflect.2.2)
  rw [p4Q2PZ37AYY_single_expectation beta S 1 _ hc,
    p4Q2PZ37BDC_square beta S hs E he f hf hl]
  exact p4Q2PZ37AYG_conditional_nonneg beta S _ (fun _ => sq_nonneg _) 1

/-- Site reflection through the time-zero lattice vertices. The spatial boundary
links are retained. This statement concerns real continuous cylinder functions. -/
theorem p4Q2PZ37BDC_site (beta : ℝ) (hb : |beta| ≤ 1/6912)
    (μ : Measure Cfg) [IsProbabilityMeasure μ]
    (hi : ∀ S : Finset IE, p4Q2PZ37AYY_singleKernel beta S ∘ₘ μ = μ) :
    MeasurePreserving Theta μ μ ∧
    ∀ (E : Finset IE), (∀ e ∈ E, Front e) → ∀ f : Cfg → ℝ, Continuous f → Local E f →
      0 ≤ ∫ U, f U * f (Theta U) ∂μ := by
  refine ⟨p4Q2PZ37BDB_invariant beta hb μ hi IdAxes TimeBit,?_⟩
  intro E he f hf hl
  obtain ⟨S,_,hs⟩ := p4Q2PZ37BBV_exhaust
  let V (n : ℕ) : Finset IE := S n ∪ Mirror (S n)
  have symmV (n : ℕ) : Mirror (V n) = V n := by
    let m : IE → IE := FlipE
    have inv (e : IE) : m (m e) = e := p4Q2PZ37BDC_reflect.1 e
    have h : ((S n).image m).image m = S n := by
      ext e
      constructor
      · intro he'
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp he'
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
        rw [inv v]
        exact hv
      · intro he'
        exact Finset.mem_image.mpr ⟨m e,Finset.mem_image_of_mem m he',inv e⟩
    change (S n ∪ (S n).image m).image m = S n ∪ (S n).image m
    rw [Finset.image_union,h,Finset.union_comm]
  have hV (F : Finset IE) : ∀ᶠ n in atTop, F ⊆ V n := by
    filter_upwards [hs F] with n hn
    exact fun e he' => Finset.mem_union_left _ (hn he')
  let g : Obs := ⟨fun U => f U * f (Theta U),hf.mul (hf.comp p4Q2PZ37BDC_reflect.2.2)⟩
  have ht := p4Q2PZ37BCE_static beta hb μ hi g V (fun _ => 1) hV
  exact ge_of_tendsto ht (Eventually.of_forall (fun n =>
    p4Q2PZ37BDC_finite beta (V n) (symmV n) E he f hf hl))

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDC_reflect
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDC_half
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDC_faces
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDC_factor
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDC_square
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDC_finite
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37BDC_site
