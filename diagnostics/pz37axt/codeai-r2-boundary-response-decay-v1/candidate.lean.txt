import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineInfinitePolymerAlphabetExponentialDescentV5_PZ37AXS
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! Local boundary response of the genuine Wilson log partition.
All Haar/Dirac boundary data are transported from a common product Haar
measure. A cluster only depends on its actual edge support. A mixed
boundary difference vanishes unless it meets both perturbation regions
and the genuine incompatibility graph is connected. The positive support
size margin bounds the sum of such terms exponentially in plaquette
graph separation. The prefactor here is volume dependent; no uniform
covariance estimate, thermodynamic or continuum limit is asserted. -/
namespace MGAP4D.MathlibAnalytic
open MeasureTheory Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 6000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "Haar" => normalizedCompactHaar G
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Mu" => p4Q2PZ37AWH_measure
local notation "LinkMu" => p4Q2PZ37AWH_linkMeasure
local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity
local notation "Supp" => p4Q2PZ37AWN_support
local notation "Edges" => p4Q2PZ37AWN_edgeSupport
local notation "Conn" => p4Q2PZ37AWN_connected
local notation "Poly" => p4Q2PZ37AWQ_isPolymer
local notation "Restr" => p4Q2PZ37AWN_restrict
local notation "F" => p4Q2PZ37AWO_integrand
local notation "Depends" => p4Q2PZ37AWO_depends
local notation "MM" => p4Q2PZ37AWK_moment
local notation "Activity" => p4Q2PZ37AWM_term
local notation "Signed" => p4Q2PZ37AXK_signedActivity
local notation "FI" => p4Q2PZ37AXL_FullIndex
local notation "FullTerm" => p4Q2PZ37AXL_fullTerm
local notation "Graph" => p4Q2PZ37AWY_graph
local notation "Incompat" => p4Q2PZ37AWW_incompatible
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "Cap" => p4Q2PZ37AWX_capacity

local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2
local instance : CompactSpace G := specialUnitaryGroupCompactSpace 2
local instance : SecondCountableTopology G := specialUnitaryGroupSecondCountableTopology 2
local instance : MeasurableSpace G := specialUnitaryGroupMeasurableSpace 2
local instance : BorelSpace G := specialUnitaryGroupBorelSpace 2
local instance : IsProbabilityMeasure Haar := normalizedCompactHaar_isProbabilityMeasure G
attribute [local instance] p4Q2PZ37AWH_link_probability p4Q2PZ37AWH_measure_probability

variable {n : ℕ} [NeZero n]

section Locality

def p4Q2PZ37AXT_freeze (S : Finset (Edge n)) (A U : Edge n → G) : Edge n → G :=
  fun e => if e ∈ S then U e else A e
local notation "Freeze" => p4Q2PZ37AXT_freeze

theorem p4Q2PZ37AXT_freeze_preserving (S : Finset (Edge n)) (A : Edge n → G) :
    MeasurePreserving (Freeze S A) (Measure.pi (fun _ : Edge n => Haar)) (Mu S A) := by
  unfold p4Q2PZ37AXT_freeze p4Q2PZ37AWH_measure
  apply measurePreserving_pi (fun _ : Edge n => Haar) (LinkMu S A)
    (f := fun e g => if e ∈ S then g else A e)
  intro e
  by_cases he : e ∈ S
  · simp only [p4Q2PZ37AWH_linkMeasure,if_pos he]
    exact ⟨measurable_id,Measure.map_id⟩
  · simp only [p4Q2PZ37AWH_linkMeasure,if_neg he]
    exact ⟨measurable_const,by rw [Measure.map_const,measure_univ,one_smul]⟩

theorem p4Q2PZ37AXT_integral_freeze (S : Finset (Edge n)) (A : Edge n → G)
    (f : (Edge n → G) → ℝ) (hf : Continuous f) :
    (∫ U, f U ∂Mu S A) =
      ∫ U, f (Freeze S A U) ∂(Measure.pi (fun _ : Edge n => Haar)) := by
  have h := p4Q2PZ37AXT_freeze_preserving S A
  rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable hf.aestronglyMeasurable

theorem p4Q2PZ37AXT_integral_local_congr (S E : Finset (Edge n))
    (A B : Edge n → G) (f : (Edge n → G) → ℝ) (hf : Continuous f)
    (hd : Depends E f) (h : ∀ e ∈ E, e ∉ S → A e = B e) :
    (∫ U, f U ∂Mu S A) = ∫ U, f U ∂Mu S B := by
  rw [p4Q2PZ37AXT_integral_freeze S A f hf,p4Q2PZ37AXT_integral_freeze S B f hf]
  apply integral_congr_ae
  filter_upwards [] with U
  apply hd
  intro e he
  by_cases hs : e ∈ S
  · simp only [p4Q2PZ37AXT_freeze,if_pos hs]
  · simp only [p4Q2PZ37AXT_freeze,if_neg hs,h e he hs]

theorem p4Q2PZ37AXT_restrict_self (m : Plaquette n → ℕ) :
    Restr m (Supp m) = m := by
  funext p
  by_cases hp : p ∈ Supp m
  · simp only [p4Q2PZ37AWN_restrict,if_pos hp]
  · have hm : m p = 0 := by
      have h : ¬ 0 < m p := fun hpos => hp ((p4Q2PZ37AWN_mem_support m p).2 hpos)
      exact Nat.eq_zero_of_not_pos h
    simp only [p4Q2PZ37AWN_restrict,if_neg hp,hm]

theorem p4Q2PZ37AXT_integrand_depends (m : Plaquette n → ℕ) :
    Depends (Edges (Supp m)) (F m) := by
  have h := p4Q2PZ37AWO_component_depends m (Supp m)
  rw [p4Q2PZ37AXT_restrict_self] at h
  exact h

theorem p4Q2PZ37AXT_moment_local (m : Plaquette n → ℕ) (S : Finset (Edge n))
    (A B : Edge n → G) (h : ∀ e ∈ Edges (Supp m), e ∉ S → A e = B e) :
    MM m S A = MM m S B := by
  change (∫ U, F m U ∂Mu S A) = ∫ U, F m U ∂Mu S B
  exact p4Q2PZ37AXT_integral_local_congr S (Edges (Supp m)) A B (F m)
    (p4Q2PZ37AWO_integrand_cont m) (p4Q2PZ37AXT_integrand_depends m) h

theorem p4Q2PZ37AXT_activity_local (beta : ℝ) (m : Plaquette n → ℕ)
    (S : Finset (Edge n)) (A B : Edge n → G)
    (h : ∀ e ∈ Edges (Supp m), e ∉ S → A e = B e) :
    Activity beta m S A = Activity beta m S B := by
  unfold p4Q2PZ37AWM_term
  rw [p4Q2PZ37AXT_moment_local m S A B h]

end Locality

section Geometry

def p4Q2PZ37AXT_faces (y : FI n) : Finset (Plaquette n) :=
  (Finset.univ : Finset (Fin (y.1+1))).biUnion (fun i => Supp (y.2 i).1)
local notation "Faces" => p4Q2PZ37AXT_faces

def p4Q2PZ37AXT_edges (y : FI n) : Finset (Edge n) := Edges (Faces y)
local notation "CE" => p4Q2PZ37AXT_edges

def p4Q2PZ37AXT_cost (y : FI n) : ℕ := ∑ i : Fin (y.1+1), (Supp (y.2 i).1).card
local notation "Cost" => p4Q2PZ37AXT_cost

theorem p4Q2PZ37AXT_face_mem (y : FI n) (i : Fin (y.1+1))
    (p : Plaquette n) (hp : p ∈ Supp (y.2 i).1) : p ∈ Faces y :=
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩

theorem p4Q2PZ37AXT_edge_mem (y : FI n) (i : Fin (y.1+1))
    (e : Edge n) (he : e ∈ Edges (Supp (y.2 i).1)) : e ∈ CE y := by
  obtain ⟨p,hp,hpe⟩ := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,p4Q2PZ37AXT_face_mem y i p hp,hpe⟩

theorem p4Q2PZ37AXT_faces_card_le (y : FI n) : (Faces y).card ≤ Cost y :=
  Finset.card_biUnion_le

def p4Q2PZ37AXT_faceGraph (n : ℕ) [NeZero n] : SimpleGraph (Plaquette n) where
  Adj p q := p ≠ q ∧ ∃ e : Edge n, 0 < BM p e ∧ 0 < BM q e
  symm := by
    rintro p q ⟨hne,e,hp,hq⟩
    exact ⟨hne.symm,e,hq,hp⟩
  loopless := ⟨fun p h => h.1 rfl⟩
local notation "FG" => p4Q2PZ37AXT_faceGraph

def p4Q2PZ37AXT_localGraph (c : Finset (Plaquette n)) : SimpleGraph c :=
  (FG n).induce (↑c : Set (Plaquette n))
local notation "LG" => p4Q2PZ37AXT_localGraph

theorem p4Q2PZ37AXT_shared_edge_reachable (c : Finset (Plaquette n))
    (p q : c) (e : Edge n) (hp : 0 < BM p.1 e) (hq : 0 < BM q.1 e) :
    (LG c).Reachable p q := by
  by_cases h : p = q
  · subst q
    exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    change p.1 ≠ q.1 ∧ ∃ e : Edge n, 0 < BM p.1 e ∧ 0 < BM q.1 e
    exact ⟨fun he => h (Subtype.ext he),e,hp,hq⟩

theorem p4Q2PZ37AXT_connected_transfer (c : Finset (Plaquette n))
    (m : Plaquette n → ℕ) (hc : Supp m ⊆ c) (p q : Plaquette n) (h : Conn m p q) :
    (∀ hp : p ∈ c, ∃ hq : q ∈ c, (LG c).Reachable ⟨p,hp⟩ ⟨q,hq⟩) ∧
    (∀ hq : q ∈ c, ∃ hp : p ∈ c, (LG c).Reachable ⟨p,hp⟩ ⟨q,hq⟩) := by
  unfold p4Q2PZ37AWN_connected at h
  induction h with
  | rel p q h =>
    obtain ⟨hp,hq,e,hpe,hqe⟩ := h
    have hp' := hc ((p4Q2PZ37AWN_mem_support m p).2 hp)
    have hq' := hc ((p4Q2PZ37AWN_mem_support m q).2 hq)
    exact ⟨fun hpc => ⟨hq',p4Q2PZ37AXT_shared_edge_reachable c ⟨p,hpc⟩ ⟨q,hq'⟩ e hpe hqe⟩,
      fun hqc => ⟨hp',p4Q2PZ37AXT_shared_edge_reachable c ⟨p,hp'⟩ ⟨q,hqc⟩ e hpe hqe⟩⟩
  | refl p =>
    exact ⟨fun hp => ⟨hp,SimpleGraph.Reachable.rfl⟩,fun hp => ⟨hp,SimpleGraph.Reachable.rfl⟩⟩
  | symm p q _ ih =>
    constructor
    · intro hq
      obtain ⟨hp,hpq⟩ := ih.2 hq
      exact ⟨hp,hpq.symm⟩
    · intro hp
      obtain ⟨hq,hpq⟩ := ih.1 hp
      exact ⟨hq,hpq.symm⟩
  | trans p q t _ _ ihpq ihqt =>
    constructor
    · intro hp
      obtain ⟨hq,hpq⟩ := ihpq.1 hp
      obtain ⟨ht,hqt⟩ := ihqt.1 hq
      exact ⟨ht,hpq.trans hqt⟩
    · intro ht
      obtain ⟨hq,hqt⟩ := ihqt.2 ht
      obtain ⟨hp,hpq⟩ := ihpq.2 hq
      exact ⟨hp,hpq.trans hqt⟩

def p4Q2PZ37AXT_rootFace (y : FI n) (i : Fin (y.1+1)) : Plaquette n :=
  Classical.choose (y.2 i).2.1
local notation "Root" => p4Q2PZ37AXT_rootFace

theorem p4Q2PZ37AXT_root_mem (y : FI n) (i : Fin (y.1+1)) :
    Root y i ∈ Supp (y.2 i).1 := Classical.choose_spec (y.2 i).2.1

def p4Q2PZ37AXT_rootVertex (y : FI n) (i : Fin (y.1+1)) : Faces y :=
  ⟨Root y i,p4Q2PZ37AXT_face_mem y i _ (p4Q2PZ37AXT_root_mem y i)⟩
local notation "RV" => p4Q2PZ37AXT_rootVertex

theorem p4Q2PZ37AXT_root_reaches_face (y : FI n) (i : Fin (y.1+1))
    (p : Plaquette n) (hp : p ∈ Supp (y.2 i).1) :
    (LG (Faces y)).Reachable (RV y i) ⟨p,p4Q2PZ37AXT_face_mem y i p hp⟩ := by
  have hconn := (y.2 i).2.2 (Root y i) (p4Q2PZ37AXT_root_mem y i) p hp
  have h := (p4Q2PZ37AXT_connected_transfer (Faces y) (y.2 i).1
    (fun p hp => p4Q2PZ37AXT_face_mem y i p hp) (Root y i) p hconn).1 (RV y i).2
  obtain ⟨_,hpath⟩ := h
  exact hpath

theorem p4Q2PZ37AXT_roots_adjacent (y : FI n) (i j : Fin (y.1+1))
    (h : (Graph (fun v => (y.2 v).1)).Adj i j) :
    (LG (Faces y)).Reachable (RV y i) (RV y j) := by
  have hinc := ((p4Q2PZ37AWY_graph_adj (fun v => (y.2 v).1) i j).1 h).2
  have hcommon : ∃ e, e ∈ Edges (Supp (y.2 i).1) ∧ e ∈ Edges (Supp (y.2 j).1) := by
    by_contra hn
    apply hinc
    exact Finset.disjoint_left.mpr fun e he hf => hn ⟨e,he,hf⟩
  obtain ⟨e,hei,hej⟩ := hcommon
  obtain ⟨p,hp,hpe⟩ := (Finset.mem_filter.mp hei).2
  obtain ⟨q,hq,hqe⟩ := (Finset.mem_filter.mp hej).2
  exact (p4Q2PZ37AXT_root_reaches_face y i p hp).trans
    ((p4Q2PZ37AXT_shared_edge_reachable (Faces y)
      ⟨p,p4Q2PZ37AXT_face_mem y i p hp⟩ ⟨q,p4Q2PZ37AXT_face_mem y j q hq⟩ e hpe hqe).trans
      (p4Q2PZ37AXT_root_reaches_face y j q hq).symm)

theorem p4Q2PZ37AXT_roots_reachable (y : FI n)
    (h : (Graph (fun v => (y.2 v).1)).Connected) (i j : Fin (y.1+1)) :
    (LG (Faces y)).Reachable (RV y i) (RV y j) := by
  have hp := (SimpleGraph.reachable_iff_reflTransGen i j).mp (h i j)
  induction hp with
  | refl => exact SimpleGraph.Reachable.rfl
  | tail _ ha ih => exact ih.trans (p4Q2PZ37AXT_roots_adjacent y _ _ ha)

theorem p4Q2PZ37AXT_faces_reachable (y : FI n)
    (h : (Graph (fun v => (y.2 v).1)).Connected) (p q : Faces y) :
    (LG (Faces y)).Reachable p q := by
  obtain ⟨i,_,hp⟩ := Finset.mem_biUnion.mp p.2
  obtain ⟨j,_,hq⟩ := Finset.mem_biUnion.mp q.2
  exact (p4Q2PZ37AXT_root_reaches_face y i p.1 hp).symm.trans
    ((p4Q2PZ37AXT_roots_reachable y h i j).trans (p4Q2PZ37AXT_root_reaches_face y j q.1 hq))

theorem p4Q2PZ37AXT_distance_le_cost (y : FI n)
    (h : (Graph (fun v => (y.2 v).1)).Connected) (p q : Faces y) :
    (FG n).Reachable p.1 q.1 ∧ (FG n).dist p.1 q.1 ≤ Cost y := by
  obtain ⟨w,hw⟩ := (p4Q2PZ37AXT_faces_reachable y h p q).exists_isPath
  let incl : SimpleGraph.Hom (LG (Faces y)) (FG n) := ⟨Subtype.val,fun h => h⟩
  have hdist : (FG n).dist p.1 q.1 ≤ w.length := by
    simpa only [SimpleGraph.Walk.length_map] using SimpleGraph.dist_le (w.map incl)
  have hcard : w.length < (Faces y).card := by
    simpa only [Fintype.card_coe] using hw.length_lt
  exact ⟨⟨w.map incl⟩,hdist.trans ((Nat.le_of_lt hcard).trans (p4Q2PZ37AXT_faces_card_le y))⟩

def p4Q2PZ37AXT_separated (D E : Finset (Edge n)) (d : ℕ) : Prop :=
  ∀ p q : Plaquette n, (∃ e ∈ D, 0 < BM p e) → (∃ e ∈ E, 0 < BM q e) →
    (FG n).Reachable p q → d ≤ (FG n).dist p q
local notation "Sep" => p4Q2PZ37AXT_separated

theorem p4Q2PZ37AXT_meets_cost (y : FI n)
    (h : (Graph (fun v => (y.2 v).1)).Connected) (D E : Finset (Edge n))
    (d : ℕ) (hsep : Sep D E d)
    (hD : ¬ Disjoint (CE y) D) (hE : ¬ Disjoint (CE y) E) : d ≤ Cost y := by
  have hd : ∃ e, e ∈ CE y ∧ e ∈ D := by
    by_contra hn
    exact hD (Finset.disjoint_left.mpr fun e he hf => hn ⟨e,he,hf⟩)
  have he : ∃ e, e ∈ CE y ∧ e ∈ E := by
    by_contra hn
    exact hE (Finset.disjoint_left.mpr fun e he hf => hn ⟨e,he,hf⟩)
  obtain ⟨a,ha,haD⟩ := hd
  obtain ⟨b,hb,hbE⟩ := he
  obtain ⟨p,hp,hpa⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨q,hq,hqb⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨hr,hl⟩ := p4Q2PZ37AXT_distance_le_cost y h ⟨p,hp⟩ ⟨q,hq⟩
  exact (hsep p q ⟨a,haD,hpa⟩ ⟨b,hbE,hqb⟩ hr).trans hl

end Geometry

section Response
local notation "Faces" => p4Q2PZ37AXT_faces
local notation "CE" => p4Q2PZ37AXT_edges
local notation "Cost" => p4Q2PZ37AXT_cost
local notation "Sep" => p4Q2PZ37AXT_separated

theorem p4Q2PZ37AXT_full_local (beta eta : ℝ) (S : Finset (Edge n))
    (A B : Edge n → G) (y : FI n)
    (h : ∀ e ∈ CE y, e ∉ S → A e = B e) :
    FullTerm beta eta S A y = FullTerm beta eta S B y := by
  unfold p4Q2PZ37AXL_fullTerm
  have hp : (∏ i : Fin (y.1+1), Signed beta eta S A (y.2 i).1) =
      ∏ i : Fin (y.1+1), Signed beta eta S B (y.2 i).1 := by
    apply Finset.prod_congr rfl
    intro i _
    unfold p4Q2PZ37AXK_signedActivity
    rw [p4Q2PZ37AXT_activity_local beta (y.2 i).1 S A B
      (fun e he hs => h e (p4Q2PZ37AXT_edge_mem y i e he) hs)]
  rw [hp]

theorem p4Q2PZ37AXT_full_disconnected (beta eta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (y : FI n) (h : ¬ (Graph (fun v => (y.2 v).1)).Connected) :
    FullTerm beta eta S A y = 0 := by
  unfold p4Q2PZ37AXL_fullTerm
  rw [p4Q2PZ37AWY_cluster_disconnected _ h,zero_mul,zero_div]

theorem p4Q2PZ37AXT_weight_identity (beta eta : ℝ) (S : Finset (Edge n))
    (A : Edge n → G) (y : FI n) :
    FullTerm beta eta S A y = FullTerm beta 0 S A y * Real.exp (eta * (Cost y : ℝ)) := by
  have hp : (∏ i : Fin (y.1+1), Real.exp eta ^ (Supp (y.2 i).1).card) =
      Real.exp (eta * (Cost y : ℝ)) := by
    calc
      _ = Real.exp eta ^ Cost y := Finset.prod_pow_eq_pow_sum Finset.univ
        (fun i : Fin (y.1+1) => (Supp (y.2 i).1).card) (Real.exp eta)
      _ = _ := by rw [← Real.exp_nat_mul,mul_comm]
  unfold p4Q2PZ37AXL_fullTerm p4Q2PZ37AXK_signedActivity
  simp only [Real.exp_zero,one_pow,mul_one,Finset.prod_mul_distrib,hp]
  ring

theorem p4Q2PZ37AXT_weight_tail (beta eta : ℝ) (he : 0 ≤ eta)
    (S : Finset (Edge n)) (A : Edge n → G) (y : FI n) (d : ℕ) (hd : d ≤ Cost y) :
    |FullTerm beta 0 S A y| ≤ Real.exp (-eta * (d : ℝ)) * |FullTerm beta eta S A y| := by
  rw [p4Q2PZ37AXT_weight_identity beta eta S A y,abs_mul,abs_of_pos (Real.exp_pos _)]
  have hd' : (d : ℝ) ≤ (Cost y : ℝ) := by exact_mod_cast hd
  have hm : 0 ≤ -eta * (d : ℝ) + eta * (Cost y : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hd' he]
  calc
    _ = |FullTerm beta 0 S A y| * 1 := by ring
    _ ≤ |FullTerm beta 0 S A y| * Real.exp (-eta * (d : ℝ) + eta * (Cost y : ℝ)) :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hm) (abs_nonneg _)
    _ = _ := by rw [Real.exp_add]; ring

theorem p4Q2PZ37AXT_threshold_le (alpha eta : ℝ) (ha : 0 < alpha) (he : 0 ≤ eta) :
    Threshold (alpha+eta) alpha ≤ Threshold (alpha+0) alpha := by
  have hc := p4Q2PZ37AWX_capacity_pos alpha ha
  have he' : Real.exp (-(alpha+eta)) ≤ Real.exp (-(alpha+0)) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold p4Q2PZ37AWX_threshold
  apply Real.log_le_log (by positivity)
  exact add_le_add_right (mul_le_mul_of_nonneg_left he' hc.le) 1

def p4Q2PZ37AXT_patch (D : Finset (Edge n)) (A B : Edge n → G) : Edge n → G :=
  fun e => if e ∈ D then B e else A e
local notation "Patch" => p4Q2PZ37AXT_patch

def p4Q2PZ37AXT_mixedTerm (beta : ℝ) (S D E : Finset (Edge n))
    (A B C : Edge n → G) (y : FI n) : ℝ :=
  FullTerm beta 0 S (Patch E (Patch D A B) C) y -
  FullTerm beta 0 S (Patch D A B) y -
  FullTerm beta 0 S (Patch E A C) y + FullTerm beta 0 S A y
local notation "Mix" => p4Q2PZ37AXT_mixedTerm

theorem p4Q2PZ37AXT_mixed_zero_left (beta : ℝ) (S D E : Finset (Edge n))
    (A B C : Edge n → G) (y : FI n) (h : Disjoint (CE y) D) : Mix beta S D E A B C y = 0 := by
  have h1 : FullTerm beta 0 S (Patch E (Patch D A B) C) y =
      FullTerm beta 0 S (Patch E A C) y := by
    apply p4Q2PZ37AXT_full_local
    intro e he _
    have hd : e ∉ D := fun hm => Finset.disjoint_left.mp h he hm
    by_cases ht : e ∈ E
    · simp only [p4Q2PZ37AXT_patch,if_pos ht]
    · simp only [p4Q2PZ37AXT_patch,if_neg ht,if_neg hd]
  have h2 : FullTerm beta 0 S (Patch D A B) y = FullTerm beta 0 S A y := by
    apply p4Q2PZ37AXT_full_local
    intro e he _
    have hd : e ∉ D := fun hm => Finset.disjoint_left.mp h he hm
    simp only [p4Q2PZ37AXT_patch,if_neg hd]
  unfold p4Q2PZ37AXT_mixedTerm
  rw [h1,h2]
  ring

theorem p4Q2PZ37AXT_mixed_zero_right (beta : ℝ) (S D E : Finset (Edge n))
    (A B C : Edge n → G) (y : FI n) (h : Disjoint (CE y) E) : Mix beta S D E A B C y = 0 := by
  have h1 : FullTerm beta 0 S (Patch E (Patch D A B) C) y =
      FullTerm beta 0 S (Patch D A B) y := by
    apply p4Q2PZ37AXT_full_local
    intro e he _
    have hd : e ∉ E := fun hm => Finset.disjoint_left.mp h he hm
    simp only [p4Q2PZ37AXT_patch,if_neg hd]
  have h2 : FullTerm beta 0 S (Patch E A C) y = FullTerm beta 0 S A y := by
    apply p4Q2PZ37AXT_full_local
    intro e he _
    have hd : e ∉ E := fun hm => Finset.disjoint_left.mp h he hm
    simp only [p4Q2PZ37AXT_patch,if_neg hd]
  unfold p4Q2PZ37AXT_mixedTerm
  rw [h1,h2]
  ring

theorem p4Q2PZ37AXT_mixed_nonzero_cost (beta : ℝ) (S D E : Finset (Edge n))
    (A B C : Edge n → G) (y : FI n) (d : ℕ) (hsep : Sep D E d)
    (hn : Mix beta S D E A B C y ≠ 0) : d ≤ Cost y := by
  have hD : ¬ Disjoint (CE y) D := fun h => hn (p4Q2PZ37AXT_mixed_zero_left beta S D E A B C y h)
  have hE : ¬ Disjoint (CE y) E := fun h => hn (p4Q2PZ37AXT_mixed_zero_right beta S D E A B C y h)
  have hc : (Graph (fun v => (y.2 v).1)).Connected := by
    by_contra hh
    apply hn
    simp only [p4Q2PZ37AXT_mixedTerm,p4Q2PZ37AXT_full_disconnected beta 0 S _ y hh,sub_zero,add_zero]
  exact p4Q2PZ37AXT_meets_cost y hc D E d hsep hD hE

theorem p4Q2PZ37AXT_abs_mixed_le (a b c d : ℝ) :
    |a-b-c+d| ≤ |a|+|b|+|c|+|d| := by
  have h1 := abs_add_le (a + -b + -c) d
  have h2 := abs_add_le (a + -b) (-c)
  have h3 := abs_add_le a (-b)
  simp only [abs_neg] at h2 h3
  simp only [sub_eq_add_neg]
  linarith

def p4Q2PZ37AXT_envelope (beta eta : ℝ) (S D E : Finset (Edge n))
    (A B C : Edge n → G) (y : FI n) : ℝ :=
  |FullTerm beta eta S (Patch E (Patch D A B) C) y| +
  |FullTerm beta eta S (Patch D A B) y| +
  |FullTerm beta eta S (Patch E A C) y| + |FullTerm beta eta S A y|
local notation "Env" => p4Q2PZ37AXT_envelope

theorem p4Q2PZ37AXT_mixed_bound (beta eta : ℝ) (he : 0 ≤ eta)
    (S D E : Finset (Edge n)) (A B C : Edge n → G) (y : FI n)
    (d : ℕ) (hsep : Sep D E d) :
    |Mix beta S D E A B C y| ≤ Real.exp (-eta * (d : ℝ)) * Env beta eta S D E A B C y := by
  by_cases h : Mix beta S D E A B C y = 0
  · rw [h,abs_zero]
    unfold p4Q2PZ37AXT_envelope
    positivity
  · have hc := p4Q2PZ37AXT_mixed_nonzero_cost beta S D E A B C y d hsep h
    have h0 := p4Q2PZ37AXT_weight_tail beta eta he S A y d hc
    have h1 := p4Q2PZ37AXT_weight_tail beta eta he S (Patch D A B) y d hc
    have h2 := p4Q2PZ37AXT_weight_tail beta eta he S (Patch E A C) y d hc
    have h3 := p4Q2PZ37AXT_weight_tail beta eta he S (Patch E (Patch D A B) C) y d hc
    unfold p4Q2PZ37AXT_mixedTerm p4Q2PZ37AXT_envelope
    have ht := p4Q2PZ37AXT_abs_mixed_le
      (FullTerm beta 0 S (Patch E (Patch D A B) C) y) (FullTerm beta 0 S (Patch D A B) y)
      (FullTerm beta 0 S (Patch E A C) y) (FullTerm beta 0 S A y)
    rw [mul_add,mul_add,mul_add]
    linarith

theorem p4Q2PZ37AXT_envelope_bound (beta eta alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (S D E : Finset (Edge n)) (A B C : Edge n → G) :
    Summable (Env beta eta S D E A B C) ∧
      (∑' y : FI n, Env beta eta S D E A B C y) ≤ 4 * ((Fintype.card (Plaquette n) : ℝ) * (alpha/21)) := by
  let A11 := Patch E (Patch D A B) C
  let A10 := Patch D A B
  let A01 := Patch E A C
  have hs (X : Edge n → G) := p4Q2PZ37AXL_full_abs_summable beta eta S X alpha ha hb
  have ht (X : Edge n → G) := p4Q2PZ37AXL_full_abs_tsum_bound beta eta S X alpha ha hb
  have h01 := (hs A11).add (hs A10)
  have h012 := h01.add (hs A01)
  have hsum : Summable (Env beta eta S D E A B C) := h012.add (hs A)
  refine ⟨hsum,?_⟩
  change (∑' y : FI n, (|FullTerm beta eta S A11 y| + |FullTerm beta eta S A10 y| +
      |FullTerm beta eta S A01 y| + |FullTerm beta eta S A y|)) ≤ _
  rw [h012.tsum_add (hs A),h01.tsum_add (hs A01),(hs A11).tsum_add (hs A10)]
  linarith [ht A11,ht A10,ht A01,ht A]

def p4Q2PZ37AXT_logPartition (beta : ℝ) (S : Finset (Edge n)) (A : Edge n → G) : ℝ :=
  Real.log (∫ U : Edge n → G, Real.exp (-beta * p4Q2PZ37AWJ_action U) ∂Mu S A)
local notation "LP" => p4Q2PZ37AXT_logPartition

def p4Q2PZ37AXT_mixedLog (beta : ℝ) (S D E : Finset (Edge n)) (A B C : Edge n → G) : ℝ :=
  LP beta S (Patch E (Patch D A B) C) - LP beta S (Patch D A B) -
    LP beta S (Patch E A C) + LP beta S A
local notation "ML" => p4Q2PZ37AXT_mixedLog

theorem p4Q2PZ37AXT_mixed_log_series (beta alpha : ℝ) (ha : 0 < alpha)
    (hb : |beta| ≤ Threshold (alpha+0) alpha)
    (S D E : Finset (Edge n)) (A B C : Edge n → G) :
    ML beta S D E A B C = ∑' y : FI n, Mix beta S D E A B C y := by
  let A11 := Patch E (Patch D A B) C
  let A10 := Patch D A B
  let A01 := Patch E A C
  have hs (X : Edge n → G) := p4Q2PZ37AXL_full_summable beta 0 S X alpha ha hb
  have hlog (X : Edge n → G) :
      LP beta S X = -beta * (Fintype.card (Plaquette n) : ℝ) + ∑' y : FI n, FullTerm beta 0 S X y :=
    p4Q2PZ37AXS_wilson_log_partition beta S X alpha ha hb
  change LP beta S A11 - LP beta S A10 - LP beta S A01 + LP beta S A =
    ∑' y : FI n, (FullTerm beta 0 S A11 y - FullTerm beta 0 S A10 y -
      FullTerm beta 0 S A01 y + FullTerm beta 0 S A y)
  rw [hlog A11,hlog A10,hlog A01,hlog A,
    (((hs A11).sub (hs A10)).sub (hs A01)).tsum_add (hs A),
    ((hs A11).sub (hs A10)).tsum_sub (hs A01),(hs A11).tsum_sub (hs A10)]
  ring

theorem p4Q2PZ37AXT_mixed_log_exponential_bound (beta eta alpha : ℝ)
    (ha : 0 < alpha) (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (S D E : Finset (Edge n)) (A B C : Edge n → G) (d : ℕ) (hsep : Sep D E d) :
    |ML beta S D E A B C| ≤
      (4 * ((Fintype.card (Plaquette n) : ℝ) * (alpha/21))) * Real.exp (-eta * (d : ℝ)) := by
  have hb0 := hb.trans (p4Q2PZ37AXT_threshold_le alpha eta ha he.le)
  obtain ⟨hs,hsum⟩ := p4Q2PZ37AXT_envelope_bound beta eta alpha ha hb S D E A B C
  rw [p4Q2PZ37AXT_mixed_log_series beta alpha ha hb0 S D E A B C]
  have hdom : ∀ y : FI n, ‖Mix beta S D E A B C y‖ ≤
      Real.exp (-eta * (d : ℝ)) * Env beta eta S D E A B C y := by
    intro y
    rw [Real.norm_eq_abs]
    exact p4Q2PZ37AXT_mixed_bound beta eta he.le S D E A B C y d hsep
  calc
    _ = ‖∑' y : FI n, Mix beta S D E A B C y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' y : FI n, Real.exp (-eta * (d : ℝ)) * Env beta eta S D E A B C y :=
      tsum_of_norm_bounded (hs.mul_left _).hasSum hdom
    _ = Real.exp (-eta * (d : ℝ)) * (∑' y : FI n, Env beta eta S D E A B C y) := tsum_mul_left
    _ ≤ _ := by
      rw [mul_comm (4 * ((Fintype.card (Plaquette n) : ℝ) * (alpha/21)))]
      exact mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)

end Response
end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_freeze
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_freeze_preserving
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_integral_freeze
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_integral_local_congr
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_restrict_self
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_integrand_depends
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_moment_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_activity_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_faces
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_edges
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_face_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_edge_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_faces_card_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_faceGraph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_localGraph
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_shared_edge_reachable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_connected_transfer
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_rootFace
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_root_mem
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_rootVertex
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_root_reaches_face
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_roots_adjacent
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_roots_reachable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_faces_reachable
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_distance_le_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_separated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_meets_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_full_local
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_full_disconnected
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_weight_identity
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_weight_tail
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_threshold_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_patch
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_mixedTerm
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_mixed_zero_left
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_mixed_zero_right
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_mixed_nonzero_cost
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_abs_mixed_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_envelope
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_mixed_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_envelope_bound
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_logPartition
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_mixedLog
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_mixed_log_series
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXT_mixed_log_exponential_bound
