import MGAP4D.MathlibAnalytic.PhysicalYangMillsWilsonSU2OriginalGenuineIntegerLatticeLocalObservableTransportV5_PZ37AXY
import MGAP4D.MathlibAnalytic.PeriodicHypercubicPlaquetteBaseL1SpatialCovariance
import Mathlib.Tactic

/-! Genuine cofinal separation for fixed integer-lattice physical edge supports.
Use the exact shared-positive-boundary-link graph of AXT and the shortest
periodic coordinate representatives, not a different interaction graph.
A conservative L1 lower bound controls the graph distance. The full
integer graph-distance equality and weak-limit existence are separate. -/
namespace MGAP4D.MathlibAnalytic
open Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

local notation "G" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "IE" => IntegerHypercubicEdge
local notation "Edge" => PeriodicHypercubicEdge
local notation "Plaquette" => PeriodicHypercubicPlaquette
local notation "Red" => integerHypercubicEdgeToPeriodic
local notation "Width" => p4Q2PZ37AXY_width
local notation "Step" => periodicHypercubicBoundaryStep
local notation "BM" => p4Q2PZ37AWK_boundaryMultiplicity
local notation "FG" => p4Q2PZ37AXT_faceGraph
local notation "Sep" => p4Q2PZ37AXT_separated
local notation "L1" => periodicHypercubicVertexL1Distance
local notation "EL1" => periodicHypercubicEdgeBaseL1Distance
local notation "Local" => p4Q2PZ37AXY_local
local notation "Pull" => p4Q2PZ37AXY_pullback
local notation "Ex" => p4Q2PZ37AXV_expectation
local notation "Threshold" => p4Q2PZ37AWX_threshold
local notation "InfCfg" => (IE → G)
local instance : IsTopologicalGroup G := specialUnitaryGroupIsTopologicalGroup 2

def p4Q2PZ37AXZ_integerL1 (e f : IE) : ℕ :=
  ∑ i : Fin 4, (f.1 i-e.1 i).natAbs
local notation "IL1" => p4Q2PZ37AXZ_integerL1

theorem p4Q2PZ37AXZ_minAbs_no_wrap (n : ℕ) [NeZero n] (a : ℤ)
    (ha : 2*a.natAbs < n) : (a : ZMod n).valMinAbs = a := by
  apply (ZMod.valMinAbs_spec _ _).2
  refine ⟨rfl, ?_⟩
  change -(n : ℤ) < a*2 ∧ a*2 ≤ (n : ℤ)
  have h : (2 : ℤ)*(a.natAbs : ℤ) < (n : ℤ) := by exact_mod_cast ha
  rcases a.natAbs_eq with hpos | hneg <;> omega

theorem p4Q2PZ37AXZ_reduction_L1 (n : ℕ) [NeZero n] (S : Finset IE)
    (hn : 2*Width S < n) (e f : IE) (he : e ∈ S) (hf : f ∈ S) :
    EL1 n (Red n e) (Red n f) = IL1 e f := by
  unfold periodicHypercubicEdgeBaseL1Distance periodicHypercubicVertexL1Distance
    p4Q2PZ37AXZ_integerL1
  apply Finset.sum_congr rfl
  intro i _
  change (((f.1 i : ℤ) : ZMod n)-((e.1 i : ℤ) : ZMod n)).valMinAbs.natAbs =
    (f.1 i-e.1 i).natAbs
  rw [← Int.cast_sub, p4Q2PZ37AXZ_minAbs_no_wrap]
  have hw := p4Q2PZ37AXY_width_bound S e f he hf i
  omega

theorem p4Q2PZ37AXZ_boundary_radius (n : ℕ) [NeZero n]
    (p : Plaquette n) (e : Edge n) (he : 0 < BM p e) :
    L1 n p.1 e.1 ≤ 1 := by
  obtain ⟨j,hj⟩ := p4Q2PZ37AWT_positive_slot p e he
  rw [← hj]
  fin_cases j
  · simp
  · exact periodicHypercubicVertexL1Distance_shift_le_one n p.1
      (periodicHypercubicPlaquetteFirstAxis p)
  · exact periodicHypercubicVertexL1Distance_shift_le_one n p.1
      (periodicHypercubicPlaquetteSecondAxis p)
  · simp

theorem p4Q2PZ37AXZ_adj_radius (n : ℕ) [NeZero n] (p q : Plaquette n)
    (h : (FG n).Adj p q) : L1 n p.1 q.1 ≤ 2 := by
  obtain ⟨_,e,hp,hq⟩ := h
  have h1 := p4Q2PZ37AXZ_boundary_radius n p e hp
  have h2 := p4Q2PZ37AXZ_boundary_radius n q e hq
  have ht := periodicHypercubicVertexL1Distance_triangle n p.1 e.1 q.1
  rw [periodicHypercubicVertexL1Distance_symm n e.1 q.1] at ht
  omega

theorem p4Q2PZ37AXZ_walk_radius (n : ℕ) [NeZero n] {p q : Plaquette n}
    (w : (FG n).Walk p q) : L1 n p.1 q.1 ≤ 2*w.length := by
  induction w with
  | nil => simp
  | @cons a b c h w ih =>
    have hstep := p4Q2PZ37AXZ_adj_radius n a b h
    have ht := periodicHypercubicVertexL1Distance_triangle n a.1 b.1 c.1
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem p4Q2PZ37AXZ_edge_distance_le (n : ℕ) [NeZero n]
    (p q : Plaquette n) (e f : Edge n) (hp : 0 < BM p e) (hq : 0 < BM q f)
    (hr : (FG n).Reachable p q) :
    EL1 n e f ≤ 2*(FG n).dist p q+2 := by
  obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_dist
  have h1 := p4Q2PZ37AXZ_boundary_radius n p e hp
  have h2 := p4Q2PZ37AXZ_boundary_radius n q f hq
  have h3 := p4Q2PZ37AXZ_walk_radius n w
  rw [hw] at h3
  have ht := periodicHypercubicVertexL1Distance_triangle n e.1 p.1 f.1
  rw [periodicHypercubicVertexL1Distance_symm n e.1 p.1] at ht
  have ht' := periodicHypercubicVertexL1Distance_triangle n p.1 q.1 f.1
  change L1 n e.1 f.1 ≤ _
  omega

theorem p4Q2PZ37AXZ_separated (n : ℕ) [NeZero n] (D E : Finset IE)
    (hn : 2*Width (D ∪ E) < n) (d : ℕ)
    (hsep : ∀ e ∈ D, ∀ f ∈ E, 2*d+2 ≤ IL1 e f) :
    Sep (D.image (Red n)) (E.image (Red n)) d := by
  intro p q hp hq hr
  obtain ⟨u,hu,hpu⟩ := hp
  obtain ⟨v,hv,hqv⟩ := hq
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
  have h := p4Q2PZ37AXZ_edge_distance_le n p q (Red n e) (Red n f) hpu hqv hr
  rw [p4Q2PZ37AXZ_reduction_L1 n (D ∪ E) hn e f
    (Finset.mem_union_left E he) (Finset.mem_union_right D hf)] at h
  have hl := hsep e he f hf
  omega

theorem p4Q2PZ37AXZ_eventually_separated (D E : Finset IE) (d : ℕ)
    (hsep : ∀ e ∈ D, ∀ f ∈ E, 2*d+2 ≤ IL1 e f) :
    ∀ᶠ k : ℕ in atTop, Sep (D.image (Red (k+1))) (E.image (Red (k+1))) d := by
  apply eventually_atTop.2
  refine ⟨2*Width (D ∪ E), ?_⟩
  intro k hk
  exact p4Q2PZ37AXZ_separated (k+1) D E (by omega) d hsep

theorem p4Q2PZ37AXZ_cofinal_covariance (beta eta alpha : ℝ) (ha : 0 < alpha)
    (he : 0 < eta) (hb : |beta| ≤ Threshold (alpha+eta) alpha)
    (D E : Finset IE) (hDE : Disjoint D E) (d : ℕ)
    (hsep : ∀ e ∈ D, ∀ f ∈ E, 2*d+2 ≤ IL1 e f)
    (f g : InfCfg → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfd : Local D f) (hge : Local E g)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hfB : ∀ U, |f U| ≤ M) (hgB : ∀ U, |g U| ≤ N) :
    ∀ᶠ k : ℕ in atTop,
      |Ex beta (Pull (k+1) (fun U => f U*g U))-
        Ex beta (Pull (k+1) f)*Ex beta (Pull (k+1) g)| ≤
        M*N*(24*(D.card : ℝ)*(alpha/21))*Real.exp (24*(D.card : ℝ)*(alpha/21))*
          Real.exp (-eta*(d : ℝ)) := by
  apply eventually_atTop.2
  refine ⟨2*Width (D ∪ E), ?_⟩
  intro k hk
  have hn : 2*Width (D ∪ E) < k+1 := by omega
  exact p4Q2PZ37AXY_local_covariance (k+1) beta eta alpha ha he hb D E hDE
    (by omega) d (p4Q2PZ37AXZ_separated (k+1) D E hn d hsep)
    f g hf hg hfd hge M N hM hN hfB hgB

end
end MGAP4D.MathlibAnalytic

#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_integerL1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_minAbs_no_wrap
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_reduction_L1
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_boundary_radius
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_adj_radius
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_walk_radius
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_edge_distance_le
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_separated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_eventually_separated
#print axioms MGAP4D.MathlibAnalytic.p4Q2PZ37AXZ_cofinal_covariance
